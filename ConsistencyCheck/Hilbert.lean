import AxiomaticGeometry.Hilbert
import AxiomaticGeometry.HilbertProps
import AxiomaticGeometry.Propositions
import ConsistencyCheck.Check
import ConsistencyCheck.Copy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The Cartesian plane is a model of Hilbert's axioms

Every axiom in the `Hilbert` namespace is proved here for the plane `ℝ × ℝ`, so the axioms do
not contradict each other (as long as Lean and Mathlib do not).

`C` is one axiom for every type, but the Hilbert files only use it for Segments and Angles.
Segments are congruent when they have the same length, and Angles when they have the same cosine.
Lean cannot tell from their definitions that `Segment` and `Angle` are different types, so this
check treats `C` at each of them as its own relation.
-/

noncomputable section

namespace HilbertModel

abbrev Point : Type := ℝ × ℝ

def cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1
def dot (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

/-- A Line is the set of Points on the line through two distinct Points. -/
def Line : Type :=
  {s : Set Point // ∃ p q : Point, p ≠ q ∧ s = {x | cross (q - p) (x - p) = 0}}

def line_through (p q : Point) (ne : p ≠ q) : Line := ⟨_, p, q, ne, rfl⟩

def lies_on_line (x : Point) (l : Line) : Prop := x ∈ l.1

def B (a b c : Point) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ b = a + t • (c - a) ∧ a ≠ c

/-! ## Facts about the plane -/

lemma sub_ne {p q : Point} (ne : p ≠ q) : (q - p).1 ≠ 0 ∨ (q - p).2 ≠ 0 := by
  by_contra h
  push Not at h
  exact ne (sub_eq_zero.1 (Prod.ext h.1 h.2 : q - p = 0)).symm

lemma parallel {d e : Point} (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) (h : cross d e = 0) :
    ∃ k : ℝ, e = k • d := by
  unfold cross at h
  rcases hd with hd | hd
  · refine ⟨e.1 / d.1, Prod.ext ?_ ?_⟩ <;> simp <;> field_simp
    linear_combination h
  · refine ⟨e.2 / d.2, Prod.ext ?_ ?_⟩ <;> simp <;> field_simp
    linear_combination -h

lemma on_line_through {p q x : Point} (ne : p ≠ q) :
    lies_on_line x (line_through p q ne) ↔ cross (q - p) (x - p) = 0 := Iff.rfl

lemma left_on {p q : Point} (ne : p ≠ q) : lies_on_line p (line_through p q ne) := by
  rw [on_line_through]; simp [cross]

lemma right_on {p q : Point} (ne : p ≠ q) : lies_on_line q (line_through p q ne) := by
  rw [on_line_through]; simp [cross]; ring

/-! ## I. Incidence -/

theorem line_exists (p₁ p₂ : Point) (ne : p₁ ≠ p₂) (l : Line) :
    lies_on_line p₁ l ∧ lies_on_line p₂ l ↔ l = line_through p₁ p₂ ne := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨s, p, q, pq, rfl⟩ := l
    change cross (q - p) (p₁ - p) = 0 at h₁
    change cross (q - p) (p₂ - p) = 0 at h₂
    obtain ⟨j, hj⟩ := parallel (sub_ne pq) h₁
    obtain ⟨k, hk⟩ := parallel (sub_ne pq) h₂
    have hjk : k - j ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h] at hk
      exact ne (sub_left_injective (hj.trans hk.symm))
    apply Subtype.ext
    ext x
    have key : cross (p₂ - p₁) (x - p₁) = (k - j) * cross (q - p) (x - p) := by
      have e₁ : p₁ = p + j • (q - p) := by rw [← hj]; abel
      have e₂ : p₂ = p + k • (q - p) := by rw [← hk]; abel
      rw [e₁, e₂]
      simp [cross]
      ring
    change cross (q - p) (x - p) = 0 ↔ cross (p₂ - p₁) (x - p₁) = 0
    rw [key, mul_eq_zero, or_iff_right hjk]
  · rintro rfl
    exact ⟨left_on ne, right_on ne⟩

theorem two_points_on_line (l : Line) :
    ∃ a b : Point, a ≠ b ∧ lies_on_line a l ∧ lies_on_line b l := by
  obtain ⟨s, p, q, ne, rfl⟩ := l
  exact ⟨p, q, ne, left_on ne, right_on ne⟩

theorem no_line_on_three_points : ∃ a b c : Point, ¬ ∃ l : Line,
    lies_on_line a l ∧ lies_on_line b l ∧ lies_on_line c l := by
  refine ⟨(0, 0), (1, 0), (0, 1), ?_⟩
  rintro ⟨l, ha, hb, hc⟩
  have ne : ((0, 0) : Point) ≠ (1, 0) := by simp [Prod.ext_iff]
  rw [(line_exists _ _ ne l).1 ⟨ha, hb⟩, on_line_through] at hc
  simp [cross] at hc

copy_to_model Hilbert HilbertModel Segment Angle Triangle

/-! ## Lengths and angles, which give the two congruence relations -/

def len (a b : Point) : ℝ := Real.sqrt (dot (b - a) (b - a))

lemma dot_self_nonneg (u : Point) : 0 ≤ dot u u :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma len_nonneg (a b : Point) : 0 ≤ len a b := Real.sqrt_nonneg _

lemma len_sq (a b : Point) : len a b ^ 2 = dot (b - a) (b - a) :=
  Real.sq_sqrt (dot_self_nonneg _)

lemma len_comm (a b : Point) : len a b = len b a := by
  unfold len dot; congr 1; simp; ring

lemma len_eq_zero {a b : Point} : len a b = 0 ↔ a = b := by
  rw [len, Real.sqrt_eq_zero (dot_self_nonneg _)]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ :=
      (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 h
    exact (sub_eq_zero.1 (Prod.ext (mul_self_eq_zero.1 h₁) (mul_self_eq_zero.1 h₂) :
      b - a = 0)).symm
  · rintro rfl; simp [dot]

lemma len_pos {a b : Point} (ne : a ≠ b) : 0 < len a b :=
  lt_of_le_of_ne (len_nonneg _ _) (Ne.symm (mt len_eq_zero.1 ne))

/-- Moving `k` times the vector `v` away from `a`. -/
lemma len_add_smul (a v : Point) (k : ℝ) : len a (a + k • v) = |k| * len 0 v := by
  unfold len
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; simp [dot]; ring

lemma len_zero_sub (a b : Point) : len 0 (b - a) = len a b := by
  unfold len; rw [sub_zero]

/-- Segments are congruent when they have the same length. -/
def C_Segment (s t : Segment) : Prop := len s.p₁ s.p₂ = len t.p₁ t.p₂

/-- The cosine of an Angle. It is `0` when one side of the Angle has no length. -/
def cos (α : Angle) : ℝ :=
  dot (α.ext₁ - α.base) (α.ext₂ - α.base) / (len α.base α.ext₁ * len α.base α.ext₂)

/-- Angles are congruent when they have the same cosine. -/
def C_Angle (α β : Angle) : Prop := cos α = cos β

copy_to_model Hilbert HilbertModel Measure collinear_points parallel_lines intersect_line_segment
  angles_of_triangle

instance : CoeFun Measure (fun _ => Segment → ℝ) := ⟨Measure.length⟩

/-! ## II. Order -/

theorem B_symm (a b c : Point) : B a b c → B c b a := by
  rintro ⟨t, t0, t1, rfl, ne⟩
  refine ⟨1 - t, by linarith, by linarith, ?_, ne.symm⟩
  ext <;> simp <;> ring

theorem B_distinct (a b c : Point) : B a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  rintro ⟨t, t0, t1, rfl, ne⟩
  have hd : c - a ≠ 0 := sub_ne_zero.2 ne.symm
  refine ⟨fun h => ?_, fun h => ?_, ne⟩
  · exact smul_ne_zero t0.ne' hd (left_eq_add.1 h)
  · have : (1 - t) • (c - a) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact (eq_sub_of_add_eq' h).symm
    exact smul_ne_zero (by linarith) hd this

/-- A point is on the line through `a` and `c` exactly when it is `a + s • (c - a)`. -/
lemma on_line_iff {a c x : Point} (ne : a ≠ c) :
    lies_on_line x (line_through a c ne) ↔ ∃ s : ℝ, x = a + s • (c - a) := by
  rw [on_line_through]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := parallel (sub_ne ne) h
    exact ⟨s, by rw [← hs]; abel⟩
  · rintro ⟨s, rfl⟩
    simp [cross]; ring

theorem B_implies_collinear (a b c : Point) : B a b c → collinear_points a b c := by
  rintro ⟨t, -, -, h, ne⟩
  exact ⟨line_through a c ne, left_on ne, (on_line_iff ne).2 ⟨t, h⟩, right_on ne⟩

theorem line_continuity (a c : Point) (ne : a ≠ c) :
    let l : Line := line_through a c ne
    ∃ b : Point, lies_on_line b l ∧ B a b c :=
  ⟨a + (1 / 2 : ℝ) • (c - a), (on_line_iff ne).2 ⟨_, rfl⟩,
    1 / 2, by norm_num, by norm_num, rfl, ne⟩

lemma eq_zero_of_smul_self {k : ℝ} {v : Point} (h : v = k • v) (hk : k ≠ 1) : v = 0 := by
  have : (1 - k) • v = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact h
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hk.symm)

theorem max_one_between (a b c : Point) (ne_ab : a ≠ b) (ne_bc : b ≠ c) (ne_ac : a ≠ c) :
    collinear_points a b c →
        (B a b c ∨ B a c b ∨ B c a b)
      ∧ ¬(B a b c ∧ B a c b)
      ∧ ¬(B a b c ∧ B c a b)
      ∧ ¬(B a c b ∧ B c a b) := by
  rintro ⟨l, ha, hb, hc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(line_exists a c ne_ac l).1 ⟨ha, hc⟩, on_line_iff] at hb
    obtain ⟨s, hs⟩ := hb
    have s0 : s ≠ 0 := by rintro rfl; exact ne_ab (by simpa using hs.symm)
    have s1 : s ≠ 1 := by rintro rfl; exact ne_bc (by simpa using hs)
    rcases lt_or_gt_of_ne s0 with h0 | h0
    · refine Or.inr (Or.inr ⟨1 / (1 - s), ?_, ?_, ?_, ne_bc.symm⟩)
      · exact div_pos one_pos (by linarith)
      · rw [div_lt_one (by linarith)]; linarith
      · have : 1 - s ≠ 0 := by linarith
        rw [hs]; ext <;> simp <;> field_simp <;> ring
    rcases lt_or_gt_of_ne s1 with h1 | h1
    · exact Or.inl ⟨s, h0, h1, hs, ne_ac⟩
    · refine Or.inr (Or.inl ⟨1 / s, div_pos one_pos h0, ?_, ?_, ne_ab⟩)
      · rw [div_lt_one h0]; exact h1
      · rw [hs]; ext <;> simp <;> field_simp <;> ring
  · rintro ⟨⟨t, t0, t1, ht, -⟩, ⟨u, u0, u1, hu, -⟩⟩
    have e : b - a = (t * u) • (b - a) := by
      rw [mul_smul, show u • (b - a) = c - a by rw [hu]; abel]
      rw [ht]; abel
    exact ne_ab (sub_eq_zero.1 (eq_zero_of_smul_self e (by nlinarith))).symm
  · rintro ⟨⟨t, t0, t1, ht, -⟩, ⟨u, u0, u1, hu, -⟩⟩
    have e : a - c = (u * (1 - t)) • (a - c) := by
      rw [mul_smul, show (1 - t) • (a - c) = b - c by rw [ht]; ext <;> simp <;> ring]
      rw [show u • (b - c) = a - c by rw [hu]; abel]
    exact ne_ac (sub_eq_zero.1 (eq_zero_of_smul_self e (by nlinarith)))
  · rintro ⟨⟨t, t0, t1, ht, -⟩, ⟨u, u0, u1, hu, -⟩⟩
    have e : b - a = (-(u * (1 - t) / t)) • (b - a) := by
      have h₁ : b - c = (1 - t) • (b - a) := by rw [ht]; ext <;> simp <;> ring
      have h₂ : a - c = u • (b - c) := by rw [hu]; abel
      have h₃ : c - a = t • (b - a) := by rw [ht]; abel
      have h₄ : t • (b - a) = -(u • (1 - t) • (b - a)) := by
        rw [← h₃, ← h₁, ← h₂]; abel
      calc b - a = t⁻¹ • t • (b - a) := (inv_smul_smul₀ t0.ne' _).symm
        _ = (-(u * (1 - t) / t)) • (b - a) := by
          rw [h₄, smul_neg, smul_smul, smul_smul, neg_smul]
          congr 2; ring
    have : 0 < u * (1 - t) / t := div_pos (mul_pos u0 (by linarith)) t0
    exact ne_ab (sub_eq_zero.1 (eq_zero_of_smul_self e (by linarith))).symm

/-- A Line misses `a` and `b`. It crosses the segment between them exactly when they are on
opposite sides of it. -/
lemma crosses {p q a b : Point} (pq : p ≠ q) (ne : a ≠ b)
    (ha : ¬ lies_on_line a (line_through p q pq)) (hb : ¬ lies_on_line b (line_through p q pq)) :
    intersect_line_segment (line_through p q pq) ⟨a, b⟩ ne ↔
      cross (q - p) (a - p) * cross (q - p) (b - p) < 0 := by
  rw [on_line_through] at ha hb
  have affine : ∀ t : ℝ, cross (q - p) (a + t • (b - a) - p)
      = (1 - t) * cross (q - p) (a - p) + t * cross (q - p) (b - p) := by
    intro t; simp [cross]; ring
  generalize hfa : cross (q - p) (a - p) = fa at *
  generalize hfb : cross (q - p) (b - p) = fb at *
  constructor
  · rintro ⟨x, hx, ⟨t, t0, t1, rfl, -⟩, -⟩
    rw [on_line_through] at hx
    change cross (q - p) (a + t • (b - a) - p) = 0 at hx
    rw [affine] at hx
    have h1 : 0 < 1 - t := by linarith
    rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
    · nlinarith [mul_neg_of_pos_of_neg h1 h, mul_neg_of_pos_of_neg t0 h']
    · exact mul_neg_of_neg_of_pos h h'
    · exact mul_neg_of_pos_of_neg h h'
    · nlinarith [mul_pos h1 h, mul_pos t0 h']
  · intro h
    have hd : fa - fb ≠ 0 := by
      intro h0
      rw [sub_eq_zero.1 h0] at h
      exact absurd h (not_lt.2 (mul_self_nonneg _))
    have ht : 0 < fa / (fa - fb) ∧ fa / (fa - fb) < 1 := by
      rcases lt_or_gt_of_ne ha with h' | h'
      · have : 0 < fb := pos_of_mul_neg_right h h'.le
        refine ⟨div_pos_of_neg_of_neg h' (by linarith), ?_⟩
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have : fb < 0 := neg_of_mul_neg_right h h'.le
        refine ⟨div_pos h' (by linarith), ?_⟩
        rw [div_lt_one (by linarith)]; linarith
    have hB : B a (a + (fa / (fa - fb)) • (b - a)) b := ⟨_, ht.1, ht.2, rfl, ne⟩
    refine ⟨a + (fa / (fa - fb)) • (b - a), ?_, hB, (on_line_iff ne).2 ⟨_, rfl⟩⟩
    rw [on_line_through, affine]
    field_simp
    ring_nf

theorem pasch (a b c : Point) (l : Line) (ne_ab : a ≠ b) (ne_bc : b ≠ c) (ne_ac : a ≠ c) :
       ¬ collinear_points a b c
    → ¬ lies_on_line a l
    → ¬ lies_on_line b l
    → ¬ lies_on_line c l
    → intersect_line_segment l ⟨a, b⟩ ne_ab
    → intersect_line_segment l ⟨a, c⟩ ne_ac ∨ intersect_line_segment l ⟨b, c⟩ ne_bc := by
  intro _ ha hb hc h
  obtain ⟨s, p, q, pq, rfl⟩ := l
  change ¬ lies_on_line a (line_through p q pq) at ha
  change ¬ lies_on_line b (line_through p q pq) at hb
  change ¬ lies_on_line c (line_through p q pq) at hc
  change intersect_line_segment (line_through p q pq) ⟨a, b⟩ ne_ab at h
  change intersect_line_segment (line_through p q pq) ⟨a, c⟩ ne_ac ∨
    intersect_line_segment (line_through p q pq) ⟨b, c⟩ ne_bc
  rw [crosses pq ne_ab ha hb] at h
  rw [crosses pq ne_ac ha hc, crosses pq ne_bc hb hc]
  rw [on_line_through] at hc
  rcases lt_or_gt_of_ne hc with h' | h'
  · rcases mul_neg_iff.1 h with ⟨x, -⟩ | ⟨-, y⟩
    · exact Or.inl (mul_neg_of_pos_of_neg x h')
    · exact Or.inr (mul_neg_of_pos_of_neg y h')
  · rcases mul_neg_iff.1 h with ⟨-, y⟩ | ⟨x, -⟩
    · exact Or.inr (mul_neg_of_neg_of_pos y h')
    · exact Or.inl (mul_neg_of_neg_of_pos x h')

/-! ## III. Congruence -/

def segment_copy {a b p marker : Point} (_ : a ≠ b) (_ : p ≠ marker) : Point :=
  p + (len a b / len p marker) • (marker - p)

theorem segment_copy' (a b p marker : Point) (ne_a_b : a ≠ b) (ne_p_mark : p ≠ marker) :
    let q : Point := segment_copy ne_a_b ne_p_mark
    let pm : Line := line_through p marker ne_p_mark
    lies_on_line q pm ∧ C_Segment ⟨a, b⟩ ⟨p, q⟩ := by
  refine ⟨(on_line_iff ne_p_mark).2 ⟨_, rfl⟩, ?_⟩
  change len a b = len p (p + (len a b / len p marker) • (marker - p))
  rw [len_add_smul, len_zero_sub,
    abs_of_nonneg (div_nonneg (len_nonneg _ _) (len_nonneg _ _)),
    div_mul_cancel₀ _ (len_pos ne_p_mark).ne']

theorem C_segment_symm {s₁ s₂ : Segment} : C_Segment s₁ s₂ → C_Segment s₂ s₁ := Eq.symm

theorem segment_swap {x y : Point} : C_Segment ⟨x, y⟩ ⟨y, x⟩ := len_comm x y

theorem C_segment_trans {u v w x y z : Point} :
    C_Segment ⟨u, v⟩ ⟨z, w⟩ → C_Segment ⟨u, v⟩ ⟨x, y⟩ → C_Segment ⟨z, w⟩ ⟨x, y⟩ :=
  fun h h' => h.symm.trans h'

lemma len_between {a b c : Point} : B a b c → len a b + len b c = len a c := by
  rintro ⟨t, t0, t1, rfl, -⟩
  have h : c = (a + t • (c - a)) + (1 - t) • (c - a) := by ext <;> simp <;> ring
  have e : len (a + t • (c - a)) c = (1 - t) * len a c := by
    conv_lhs => arg 2; rw [h]
    rw [len_add_smul, len_zero_sub, abs_of_pos (by linarith)]
  rw [e, len_add_smul, len_zero_sub, abs_of_pos t0]; ring

theorem C_segment_add_trans (a b c a' b' c' : Point) :
       B a b c
    → B a' b' c'
    → C_Segment ⟨a, b⟩ ⟨a', b'⟩
    → C_Segment ⟨b, c⟩ ⟨b', c'⟩
    → C_Segment ⟨a, c⟩ ⟨a', c'⟩ := by
  intro h h' e₁ e₂
  change len a c = len a' c'
  rw [← len_between h, ← len_between h']
  exact congrArg₂ (· + ·) e₁ e₂

lemma cos_sq_le (α : Angle) : cos α ^ 2 ≤ 1 := by
  unfold cos
  rw [div_pow, mul_pow, len_sq, len_sq]
  refine div_le_one_of_le₀ ?_ (mul_nonneg (dot_self_nonneg _) (dot_self_nonneg _))
  unfold dot
  nlinarith [sq_nonneg ((α.ext₁ - α.base).1 * (α.ext₂ - α.base).2
    - (α.ext₁ - α.base).2 * (α.ext₂ - α.base).1)]

/-- Turn the Segment from `base` to `p1` around `base`, by the Angle `α`. -/
def angle_copy (α : Angle) (base p1 _marker : Point) : Point :=
  base + cos α • (p1 - base)
    + Real.sqrt (1 - cos α ^ 2) • (-(p1 - base).2, (p1 - base).1)

theorem angle_copy' (α : Angle) (base p1 marker : Point) (ne : base ≠ p1) :
    let p2 : Point := angle_copy α base p1 marker
    let α' : Angle := ⟨p1, base, p2⟩
    C_Angle α α' := by
  intro p2 α'
  have hs : Real.sqrt (1 - cos α ^ 2) ^ 2 = 1 - cos α ^ 2 :=
    Real.sq_sqrt (by linarith [cos_sq_le α])
  have hlen : len base p2 = len base p1 := by
    refine congrArg Real.sqrt ?_
    simp only [p2, angle_copy, dot]
    simp
    linear_combination ((p1.1 - base.1) ^ 2 + (p1.2 - base.2) ^ 2) * hs
  have hdot : dot (p1 - base) (p2 - base) = cos α * len base p1 ^ 2 := by
    rw [len_sq]
    simp only [p2, angle_copy, dot]
    simp
    ring
  change cos α = dot (p1 - base) (p2 - base) / (len base p1 * len base p2)
  rw [hlen, hdot, ← sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 (len_pos ne).ne')]

theorem C_angle_trans (α β γ : Angle) : C_Angle α β → C_Angle α γ → C_Angle β γ :=
  fun h h' => h.symm.trans h'

theorem angle_symm (a b c : Point) : C_Angle ⟨a, b, c⟩ ⟨c, b, a⟩ := by
  change dot (a - b) (c - b) / (len b a * len b c) = dot (c - b) (a - b) / (len b c * len b a)
  rw [mul_comm (len b c)]
  congr 1; simp only [dot]; simp; ring

/-- The law of cosines. -/
lemma law_of_cosines (a b c : Point) :
    len b c ^ 2 = len a b ^ 2 + len a c ^ 2 - 2 * dot (b - a) (c - a) := by
  simp only [len_sq, dot]; simp; ring

/-- The cosine at `b` of the triangle `abc` only depends on the lengths of its sides. -/
lemma cos_of_sides (a b c : Point) :
    cos ⟨a, b, c⟩ = (len b a ^ 2 + len b c ^ 2 - len a c ^ 2) / 2 / (len b a * len b c) := by
  unfold cos
  congr 1
  change dot (a - b) (c - b) = _
  rw [law_of_cosines b a c]; ring

theorem congruent_triangle_SAS (a b c x y z : Point) :
    let abc : Triangle := ⟨a, b, c⟩
    let xyz : Triangle := ⟨x, y, z⟩
    let ang_abc := angles_of_triangle abc
    let ang_xyz := angles_of_triangle xyz
    C_Segment ⟨a, b⟩ ⟨x, y⟩
    → C_Segment ⟨a, c⟩ ⟨x, z⟩
    → C_Angle ang_abc[0] ang_xyz[0]
    → C_Angle ang_abc[1] ang_xyz[1] ∧ C_Angle ang_abc[2] ang_xyz[2] := by
  intro _ _ _ _ hab hac hA
  change len a b = len x y at hab
  change len a c = len x z at hac
  change cos ⟨b, a, c⟩ = cos ⟨y, x, z⟩ at hA
  change cos ⟨a, b, c⟩ = cos ⟨x, y, z⟩ ∧ cos ⟨b, c, a⟩ = cos ⟨y, z, x⟩
  have hdot : dot (b - a) (c - a) = dot (y - x) (z - x) := by
    by_cases h : len a b * len a c = 0
    · rcases mul_eq_zero.1 h with h | h
      · have h' := hab ▸ h
        rw [len_eq_zero] at h h'
        subst h h'; simp [dot]
      · have h' := hac ▸ h
        rw [len_eq_zero] at h h'
        subst h h'; simp [dot]
    · change dot (b - a) (c - a) / (len a b * len a c)
        = dot (y - x) (z - x) / (len x y * len x z) at hA
      rw [← hab, ← hac, div_left_inj₀ h] at hA
      exact hA
  have hbc : len b c = len y z := by
    rw [← sq_eq_sq₀ (len_nonneg _ _) (len_nonneg _ _),
      law_of_cosines a b c, law_of_cosines x y z, hab, hac, hdot]
  simp only [cos_of_sides]
  simp only [len_comm b a, len_comm y x, len_comm c a, len_comm z x, len_comm c b, len_comm z y,
    hab, hac, hbc]
  exact ⟨trivial, trivial⟩

/-! ## IV. Parallels -/

/-- A Point on a Line, and the direction of the Line. -/
def origin (l : Line) : Point := l.2.choose
def direction (l : Line) : Point := l.2.choose_spec.choose - l.2.choose

lemma line_eq (l : Line) :
    direction l ≠ 0 ∧ l.1 = {x | cross (direction l) (x - origin l) = 0} :=
  ⟨sub_ne_zero.2 l.2.choose_spec.choose_spec.1.symm, l.2.choose_spec.choose_spec.2⟩

def mk_parallel (p : Point) (l : Line) (_ : ¬ lies_on_line p l) : Line :=
  line_through p (p + direction l) (fun h => (line_eq l).1 (left_eq_add.1 h))

theorem parallel_postulate (a : Point) (l : Line) (h : ¬ lies_on_line a l) :
    let l' : Line := mk_parallel a l h
    parallel_lines l l' ∧ lies_on_line a l' := by
  refine ⟨?_, left_on _⟩
  rintro ⟨x, hx, hx'⟩
  apply h
  have hl := (line_eq l).2
  unfold lies_on_line at hx ⊢
  rw [hl] at hx ⊢
  change cross (direction l) (x - origin l) = 0 at hx
  change cross (a + direction l - a) (x - a) = 0 at hx'
  change cross (direction l) (a - origin l) = 0
  rw [add_sub_cancel_left] at hx'
  have : cross (direction l) (a - origin l)
      = cross (direction l) (x - origin l) - cross (direction l) (x - a) := by
    simp [cross]; ring
  rw [this, hx, hx', sub_zero]

/-- Two Lines with different directions meet. -/
lemma meet (o d p e : Point) (h : cross d e ≠ 0) :
    ∃ x : Point, cross d (x - o) = 0 ∧ cross e (x - p) = 0 := by
  refine ⟨o + (cross (p - o) e / cross d e) • d, by simp [cross]; ring, ?_⟩
  have key : ∀ t : ℝ, cross e (o + t • d - p) = cross (p - o) e - t * cross d e := by
    intro t; simp [cross]; ring
  rw [key, div_mul_cancel₀ _ h, sub_self]

theorem parallel_unique (a : Point) (l : Line) (h : ¬ lies_on_line a l) (l' : Line) :
    parallel_lines l l' → lies_on_line a l' → l' = mk_parallel a l h := by
  intro par ha
  have hd := (line_eq l).1
  have ne : a ≠ a + direction l := fun e => hd (left_eq_add.1 e)
  refine (line_exists a (a + direction l) ne l').1 ⟨ha, ?_⟩
  have same : cross (direction l) (direction l') = 0 := by
    by_contra hc
    obtain ⟨x, hx, hx'⟩ := meet (origin l) _ (origin l') _ hc
    refine par ⟨x, ?_, ?_⟩
    · unfold lies_on_line; rw [(line_eq l).2]; exact hx
    · unfold lies_on_line; rw [(line_eq l').2]; exact hx'
  unfold lies_on_line at ha ⊢
  rw [(line_eq l').2] at ha ⊢
  change cross (direction l') (a - origin l') = 0 at ha
  change cross (direction l') (a + direction l - origin l') = 0
  have split : cross (direction l') (a + direction l - origin l')
      = cross (direction l') (a - origin l') - cross (direction l) (direction l') := by
    simp [cross]; ring
  rw [split, ha, same, sub_zero]

/-! ## Continuity -/

theorem Archimedes (s₁ s₂ : Segment) (μ : Measure)
    (ne₁ : s₁.p₁ ≠ s₁.p₂) (ne₂ : s₂.p₁ ≠ s₂.p₂) :
    ∃ (n : ℕ) (q : Point), μ ⟨s₁.p₁, q⟩ = n * μ s₂ ∧ B s₁.p₁ s₁.p₂ q := by
  generalize s₁.p₁ = p, s₁.p₂ = p' at ne₁ ⊢
  have L₁ := len_pos ne₁
  have L₂ : 0 < len s₂.p₁ s₂.p₂ := len_pos ne₂
  obtain ⟨n, hn⟩ := exists_nat_gt (len p p' / len s₂.p₁ s₂.p₂)
  have n0 : (0 : ℝ) < n := lt_trans (div_pos L₁ L₂) hn
  -- `v` points from `p` to `p'`, and is as long as `s₂`.
  set v : Point := (len s₂.p₁ s₂.p₂ / len p p') • (p' - p) with hv
  have lv : len 0 v = len s₂.p₁ s₂.p₂ := by
    have := len_add_smul 0 (p' - p) (len s₂.p₁ s₂.p₂ / len p p')
    rw [zero_add, len_zero_sub, abs_of_pos (div_pos L₂ L₁), div_mul_cancel₀ _ L₁.ne'] at this
    exact this
  have step : ∀ a : Point, μ.length ⟨a, a + v⟩ = μ.length s₂ := by
    intro a
    refine (μ.distance_congruent _ _).1 ?_
    change len a (a + v) = len s₂.p₁ s₂.p₂
    have := len_add_smul a v 1
    rwa [one_smul, abs_one, one_mul, lv] at this
  have v0 : v ≠ 0 := by
    intro h
    rw [h] at lv
    exact L₂.ne' (lv.symm.trans (len_eq_zero.2 rfl))
  have steps : ∀ k : ℕ,
      μ.length ⟨p, p + ((k + 1 : ℕ) : ℝ) • v⟩ = (k + 1 : ℕ) * μ.length s₂ := by
    intro k
    induction k with
    | zero => simpa using step p
    | succ k ih =>
      have k1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have k2 : (0 : ℝ) < (k + 1 + 1 : ℕ) := by positivity
      have e : p + ((k + 1 + 1 : ℕ) : ℝ) • v = (p + ((k + 1 : ℕ) : ℝ) • v) + v := by
        push_cast; module
      have between : B p (p + ((k + 1 : ℕ) : ℝ) • v) (p + ((k + 1 + 1 : ℕ) : ℝ) • v) := by
        refine ⟨(k + 1 : ℕ) / (k + 1 + 1 : ℕ), div_pos k1 k2, ?_, ?_, ?_⟩
        · rw [div_lt_one k2]; exact_mod_cast Nat.lt_succ_self _
        · rw [add_sub_cancel_left,
          smul_smul (((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ)) ((k + 1 + 1 : ℕ) : ℝ) v,
          div_mul_cancel₀ _ k2.ne']
        · intro h
          exact smul_ne_zero k2.ne' v0 (left_eq_add.1 h)
      have := μ.distance_between _ _ _ between
      rw [← this, ih, e, step]
      push_cast; ring
  refine ⟨n, p + (n : ℝ) • v, ?_, len p p' / (n * len s₂.p₁ s₂.p₂), ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by rintro rfl; simp at n0 : n ≠ 0)
    exact steps k
  · exact div_pos L₁ (mul_pos n0 L₂)
  · rw [div_lt_one (mul_pos n0 L₂)]
    exact (div_lt_iff₀ L₂).1 hn
  · rw [add_sub_cancel_left, hv, smul_smul, smul_smul]
    have : len p p' / (↑n * len s₂.p₁ s₂.p₂) * ↑n * (len s₂.p₁ s₂.p₂ / len p p') = 1 := by
      have := n0.ne'; have := L₁.ne'; have := L₂.ne'; field_simp
    rw [this, one_smul]; abel
  · intro h
    exact smul_ne_zero n0.ne' v0 (left_eq_add.1 h)

/-- There is a `Measure`, so `Archimedes` is not true merely because there is nothing to check. -/
def lengthMeasure : Measure :=
  ⟨fun s => len s.p₁ s.p₂,
    fun _ => ⟨len_pos, fun h e => h.ne' (len_eq_zero.2 e)⟩,
    fun _ _ => Iff.rfl,
    fun _ _ _ => len_between⟩

#check_model Hilbert HilbertModel

end HilbertModel
