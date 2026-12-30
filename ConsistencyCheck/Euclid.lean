/- A model of the axioms in `AxiomaticGeometry/Euclid.lean`: the points are the complex numbers,
with the usual distance. Since the model is built from Mathlib alone, the axioms are consistent.

The structures are copies of the ones in `Euclid.lean`. `#check_model` (at the end) fails if a
copy or a proof no longer matches. -/
import AxiomaticGeometry.Euclid
import ConsistencyCheck.Check
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

open Classical

namespace EuclidModel

abbrev Point : Type := ℂ
abbrev Line : Type := Set ℂ
def lies_on (p : Point) (l : Line) : Prop := p ∈ l
def distance (a b : Point) : ℝ := dist a b
def between (a b c : Point) : Prop := distance a b + distance b c = distance a c

structure Segment : Type where
  (p1 p2 : Point)

structure Circle : Type where
  (center outer : Point)

structure Ray : Type where
  (base ext : Point)

/-- Segments are congruent when they have the same length. Anything else is only congruent to
itself. -/
def congruent {A : Type} (x y : A) : Prop :=
  if h : A = Segment then
    distance (cast h x).p1 (cast h x).p2 = distance (cast h y).p1 (cast h y).p2
  else x = y

theorem congruent_segment (s t : Segment) :
    congruent s t ↔ distance s.p1 s.p2 = distance t.p1 t.p2 := by
  simp [congruent]

theorem distance_not_neg {p1 p2 : Point} : 0 ≤ distance p1 p2 := dist_nonneg
theorem distance_pos {p1 p2 : Point} : p1 ≠ p2 ↔ 0 < distance p1 p2 := dist_pos.symm
theorem distance_is_symm_op : IsSymmOp distance := ⟨dist_comm⟩
theorem distance_zero_segment {p : Point} : distance p p = 0 := dist_self p
theorem distance_between {a b c : Point} :
    between a b c ↔ distance a b + distance b c = distance a c := Iff.rfl
theorem between_refl_left (a b : Point) : between a a b := by simp [between, distance]
theorem between_refl_right (a b : Point) : between a b b := by simp [between, distance]
theorem between_symm {x y z : Point} : between x y z → between z y x := by
  unfold between distance
  rw [dist_comm z y, dist_comm y x, dist_comm z x, add_comm]
  exact id

theorem cong_is_equiv {A : Type} : IsEquiv A congruent := by
  by_cases h : A = Segment
  · subst h
    exact
      { refl := fun _ => by simp [congruent_segment]
        symm := fun _ _ hab => by
          rw [congruent_segment] at *; exact hab.symm
        trans := fun _ _ _ hab hbc => by
          rw [congruent_segment] at *; exact hab.trans hbc }
  · have : (congruent : A → A → Prop) = Eq := by
      funext x y; simp [congruent, h]
    rw [this]
    exact { refl := Eq.refl, symm := fun _ _ => Eq.symm, trans := fun _ _ _ => Eq.trans }

def line_of_points (p₁ p₂ : Point) : p₁ ≠ p₂ → Line :=
  fun _ => Set.range fun t : ℝ => p₁ + t * (p₂ - p₁)

theorem line_exists (p₁ p₂ : Point) (h : p₁ ≠ p₂) :
    let l : Line := line_of_points p₁ p₂ h
    lies_on p₁ l ∧ lies_on p₂ l :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

theorem distance_congruent {a b c d : Point} :
    congruent (Segment.mk a b) (Segment.mk c d) ↔ distance a b = distance c d :=
  congruent_segment _ _

theorem zero_segment {s : Segment} {p : Point} :
    congruent s (Segment.mk p p) → s.p1 = s.p2 := by
  simp [congruent_segment, distance]

/-- How far to go past `ab.p2`, as a multiple of the length of `ab`. -/
def ratio (ab cd : Segment) : ℝ := distance cd.p1 cd.p2 / distance ab.p1 ab.p2

def extended_segment (ab cd : Segment) : ab.p1 ≠ ab.p2 → Point :=
  fun _ => ab.p2 + ratio ab cd * (ab.p2 - ab.p1)

theorem extend (ab cd : Segment) (h : ab.p1 ≠ ab.p2) :
    let p : Point := extended_segment ab cd h
    lies_on p (line_of_points ab.p1 ab.p2 h)
    ∧ between ab.p1 ab.p2 p
    ∧ congruent cd (Segment.mk ab.p2 p) := by
  intro p
  have hr : 0 ≤ ratio ab cd := div_nonneg dist_nonneg dist_nonneg
  have h₁ : distance ab.p2 p = ratio ab cd * distance ab.p1 ab.p2 := by
    have e : ab.p2 - p = ratio ab cd * (ab.p1 - ab.p2) := by
      simp only [p, extended_segment]; ring
    rw [distance, distance, dist_eq_norm, dist_eq_norm, e, norm_mul, Complex.norm_of_nonneg hr]
  have h₂ : distance ab.p1 p = (1 + ratio ab cd) * distance ab.p1 ab.p2 := by
    have e : ab.p1 - p = (1 + ratio ab cd : ℝ) * (ab.p1 - ab.p2) := by
      simp only [p, extended_segment]; push_cast; ring
    rw [distance, distance, dist_eq_norm, dist_eq_norm, e, norm_mul,
      Complex.norm_of_nonneg (by linarith)]
  refine ⟨⟨1 + ratio ab cd, ?_⟩, ?_, ?_⟩
  · simp only [p, extended_segment]; push_cast; ring
  · unfold between
    rw [h₁, h₂]; ring
  · have hne : distance ab.p1 ab.p2 ≠ 0 := dist_ne_zero.2 h
    rw [congruent_segment]
    change _ = distance ab.p2 p
    rw [h₁, ratio, div_mul_cancel₀ _ hne]

/-- Two circles in the plane meet if neither the sum nor the difference of their radii rules it
out. -/
theorem exists_intersection_point (o₁ o₂ : ℂ) (r₁ r₂ : ℝ) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hsum : dist o₁ o₂ ≤ r₁ + r₂) (hdiff : |r₁ - r₂| ≤ dist o₁ o₂) :
    ∃ p, dist o₁ p = r₁ ∧ dist o₂ p = r₂ := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.1 hdiff
  by_cases hd : dist o₁ o₂ = 0
  · have hr : r₁ = r₂ := by linarith
    obtain rfl := dist_eq_zero.1 hd
    refine ⟨o₁ + r₁, ?_, ?_⟩ <;> simp [abs_of_nonneg h₁, ← hr]
  set d := dist o₁ o₂ with hd_def
  have dpos : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
  -- `x` and `y` are the coordinates of the intersection, along and across the line of centers.
  set x := (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d) with hx
  have hxd : 2 * d * x = d ^ 2 + r₁ ^ 2 - r₂ ^ 2 := by rw [hx]; field_simp
  have hx_le : x ≤ r₁ := by
    rw [hx, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ r₂ - (d - r₁)) (by linarith : 0 ≤ r₂ + (d - r₁))]
  have le_hx : -r₁ ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ d + r₁ - r₂) (by linarith : 0 ≤ d + r₁ + r₂)]
  set y := Real.sqrt (r₁ ^ 2 - x ^ 2) with hy
  have hy2 : y ^ 2 = r₁ ^ 2 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  set u : ℂ := (o₂ - o₁) / d with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_of_nonneg dpos.le, ← dist_eq_norm, dist_comm, ← hd_def,
      div_self hd]
  have ho₂ : o₂ = o₁ + d * u := by
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    rw [hu]; field_simp; ring
  have len : ∀ a b r : ℝ, 0 ≤ r → a ^ 2 + b ^ 2 = r ^ 2 → ‖(a + b * Complex.I) * u‖ = r := by
    intro a b r hr e
    rw [norm_mul, hu1, mul_one, Complex.norm_add_mul_I, e, Real.sqrt_sq hr]
  refine ⟨o₁ + (x + y * Complex.I) * u, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact len x y r₁ h₁ (by linarith)
  · have e : o₁ + (x + y * Complex.I) * u - o₂ = ((x - d : ℝ) + y * Complex.I) * u := by
      rw [ho₂]; push_cast; ring
    rw [dist_comm, dist_eq_norm, e]
    exact len _ y r₂ h₂ (by nlinarith)

theorem circles_meet (c₁ c₂ : Circle)
    (hsum : distance c₁.center c₂.center
      ≤ distance c₁.center c₁.outer + distance c₂.center c₂.outer)
    (hdiff : |distance c₁.center c₁.outer - distance c₂.center c₂.outer|
      ≤ distance c₁.center c₂.center) :
    ∃ p, distance c₁.center p = distance c₁.center c₁.outer
      ∧ distance c₂.center p = distance c₂.center c₂.outer :=
  exists_intersection_point _ _ _ _ dist_nonneg dist_nonneg hsum hdiff

def circles_intersect {c₁ c₂ : Circle}
    (hsum : distance c₁.center c₂.center
      ≤ distance c₁.center c₁.outer + distance c₂.center c₂.outer)
    (hdiff : |distance c₁.center c₁.outer - distance c₂.center c₂.outer|
      ≤ distance c₁.center c₂.center) : Point :=
  (circles_meet c₁ c₂ hsum hdiff).choose

theorem circles_intersect' {c₁ c₂ : Circle}
    (h₁ : distance c₁.center c₁.outer + distance c₂.center c₂.outer
      ≥ distance c₁.center c₂.center)
    (h₂ : |distance c₁.center c₁.outer - distance c₂.center c₂.outer|
      ≤ distance c₁.center c₂.center) :
    let p : Point := circles_intersect h₁ h₂
    congruent (Segment.mk c₁.center c₁.outer) (Segment.mk c₁.center p)
    ∧ congruent (Segment.mk c₂.center c₂.outer) (Segment.mk c₂.center p) := by
  intro p
  obtain ⟨a, b⟩ := (circles_meet c₁ c₂ h₁ h₂).choose_spec
  exact ⟨(congruent_segment _ _).2 a.symm, (congruent_segment _ _).2 b.symm⟩

structure Angle : Type where
  (r1 r2 : Ray)
  (eq_base : r1.base = r2.base)
  (not_opposite (h1 : r1.base ≠ r1.ext) (h2 : r2.base ≠ r2.ext) :
    ¬ (r1.base = r2.base ∧ r1 ≠ r2
      ∧ line_of_points r1.base r1.ext h1 = line_of_points r2.base r2.ext h2))

-- `Euclid.lean` leaves these three undefined, so the model may choose what they mean.
def is_right_angle : Angle → Prop := fun _ => False
def exists_intersection (l1 l2 : Line) : Prop := ∃ p, p ∈ l1 ∧ p ∈ l2
def is_parallel (l1 l2 : Line) : Prop := ¬ exists_intersection l1 l2

theorem right_angle (a1 a2 : Angle) :
    is_right_angle a1 ∧ is_right_angle a2 → congruent a1 a2 :=
  fun h => h.1.elim
theorem parallel (l1 l2 : Line) : ¬ exists_intersection l1 l2 → is_parallel l1 l2 := id

end EuclidModel

#check_model Euclid EuclidModel
