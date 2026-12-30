/- A model of the axioms in `AxiomaticGeometry/Tarski.lean`: the points are the complex numbers,
betweenness is `Wbtw ℝ`, and segments are congruent when they have the same length. Since the model
is built from Mathlib alone, the axioms are consistent.

`Segment` is a copy of the one in `Tarski.lean`. `#check_model` (at the end) fails if the copy or a
proof no longer matches. -/
import AxiomaticGeometry.Tarski
import ConsistencyCheck.Check
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

noncomputable section

open AffineMap

namespace TarskiModel

abbrev Point : Type := ℂ
def B (x y z : Point) : Prop := Wbtw ℝ x y z

structure Segment : Type where
  (p1 p2 : Point)

def C (s1 s2 : Segment) : Prop := dist s1.p1 s1.p2 = dist s2.p1 s2.p2

lemma param {x y z : Point} (h : B x y z) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = x + t • (z - x) := by
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨t, h0, h1, by rw [lineMap_apply_module', add_comm]⟩

theorem B_includes_end1 (x z : Point) : B x x z := wbtw_self_left ℝ x z
theorem B_includes_end2 (x z : Point) : B x z z := wbtw_self_right ℝ x z
theorem C_swap (x y : Point) : C (.mk x y) (.mk y x) := dist_comm x y
theorem C_iden (x y z : Point) : C (.mk x y) (.mk z z) → x = y := by simp [C]
theorem C_trans (u v w x y z : Point) :
    C (.mk u v) (.mk z w) → C (.mk u v) (.mk x y) → C (.mk z w) (.mk x y) :=
  fun h h' => h.symm.trans h'
theorem B_id (x y : Point) (h : B x y x) : x = y := ((wbtw_self_iff ℝ).1 h).symm

theorem pasch (u v x y z : Point) (hu : B x u z) (hv : B y v z) : ∃ a, B u a y ∧ B v a x := by
  obtain ⟨s, s0, s1, hu⟩ := param hu
  obtain ⟨t, t0, t1, hv⟩ := param hv
  by_cases hD : s + t - s * t = 0
  · have hs : s = 0 := by nlinarith [mul_nonneg t0 (sub_nonneg.2 s1)]
    have ht : t = 0 := by rw [hs] at hD; linarith
    simp [hs, ht] at hu hv
    subst u v
    exact ⟨x, B_includes_end1 _ _, B_includes_end2 _ _⟩
  · have hD' : 0 < s + t - s * t :=
      lt_of_le_of_ne (by nlinarith [mul_nonneg t0 (sub_nonneg.2 s1)]) (Ne.symm hD)
    have key : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → p + q - p * q = s + t - s * t →
        p * (1 - q) / (s + t - s * t) ∈ Set.Icc (0 : ℝ) 1 := by
      intro p q p0 p1 q0 q1 h
      refine ⟨div_nonneg (mul_nonneg p0 (by linarith)) hD'.le, (div_le_one hD').2 ?_⟩
      rw [← h]; nlinarith
    refine ⟨u + (s * (1 - t) / (s + t - s * t)) • (y - u), ?_, ?_⟩
    · exact ⟨_, key s t s0 s1 t0 t1 rfl, by rw [lineMap_apply_module', add_comm]⟩
    · refine ⟨_, key t s t0 t1 s0 s1 (by ring), ?_⟩
      rw [lineMap_apply_module', add_comm]
      apply smul_right_injective ℂ hD
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hD]
      rw [hu, hv]
      module

theorem dedekind_cut (φ ψ : Point → Prop) (h : ∃ a, ∀ x y, φ x ∧ ψ y → B a x y) :
    ∃ b, ∀ x y, φ x ∧ ψ y → B x b y := by
  obtain ⟨a, h⟩ := h
  by_cases hx : ∃ x0, φ x0 ∧ x0 ≠ a
  swap
  · refine ⟨a, fun x y hxy => ?_⟩
    have : x = a := by_contra fun c => hx ⟨x, hxy.1, c⟩
    subst this; exact B_includes_end1 _ _
  by_cases hy : ∃ y0, ψ y0
  swap
  · exact ⟨a, fun x y hxy => (hy ⟨y, hxy.2⟩).elim⟩
  obtain ⟨x0, hx0, hne⟩ := hx
  obtain ⟨y0, hy0⟩ := hy
  -- every point of ψ lies on the ray from a through x0
  have ray : ∀ y, ψ y → ∃ l : ℝ, 0 < l ∧ y - a = l • (x0 - a) := by
    intro y hy
    obtain ⟨m, m0, _, e⟩ := param (h x0 y ⟨hx0, hy⟩)
    have hm : m ≠ 0 := by rintro rfl; simp at e; exact hne e
    refine ⟨m⁻¹, inv_pos.2 (lt_of_le_of_ne m0 hm.symm), ?_⟩
    rw [e, add_sub_cancel_left, inv_smul_smul₀ hm]
  set d := x0 - a with hd
  have d0 : d ≠ 0 := sub_ne_zero.2 hne
  let f := lineMap (k := ℝ) a x0
  have fdef : ∀ r : ℝ, f r = a + r • d := fun r => by
    simp only [f, lineMap_apply_module', add_comm, hd]
  have onψ : ∀ y, ψ y → ∃ r : ℝ, 0 < r ∧ y = f r := fun y hy => by
    obtain ⟨l, l0, e⟩ := ray y hy
    exact ⟨l, l0, by rw [fdef, ← e]; ring⟩
  have le : ∀ t r : ℝ, φ (f t) → 0 < r → ψ (f r) → t ≤ r := by
    intro t r ht r0 hr
    obtain ⟨m, _, m1, e⟩ := param (h _ _ ⟨ht, hr⟩)
    rw [fdef, fdef, add_sub_cancel_left, smul_smul] at e
    have := smul_left_injective ℝ d0 (add_left_cancel e)
    nlinarith
  have onφ : ∀ x, φ x → ∃ t : ℝ, x = f t := fun x hx => by
    obtain ⟨r, _, e⟩ := onψ y0 hy0
    obtain ⟨m, _, _, e'⟩ := param (h _ _ ⟨hx, hy0⟩)
    refine ⟨m * r, ?_⟩
    rw [e', e, fdef, fdef, add_sub_cancel_left, smul_smul]
  let T : Set ℝ := {t | φ (f t)}
  have Tne : T.Nonempty := ⟨1, by simpa [T, f] using hx0⟩
  refine ⟨f (sSup T), fun x y hxy => ?_⟩
  obtain ⟨t, rfl⟩ := onφ x hxy.1
  obtain ⟨r, r0, rfl⟩ := onψ y hxy.2
  have bdd : BddAbove T := ⟨r, fun t ht => le t r ht r0 hxy.2⟩
  have h1 : t ≤ sSup T := le_csSup bdd hxy.1
  have h2 : sSup T ≤ r := csSup_le Tne fun t ht => le t r ht r0 hxy.2
  exact Wbtw.map ((wbtw_iff_of_le (h1.trans h2)).2 ⟨h1, h2⟩) f

theorem plane_geom1 : ∃ a b c : Point, ¬ B a b c ∧ ¬ B b c a ∧ ¬ B c a b := by
  refine ⟨0, 1, Complex.I, ?_, ?_, ?_⟩ <;>
  · intro h
    obtain ⟨t, _, _, e⟩ := param h
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp at h1 h2
    try linarith

lemma three_reals (s t : ℝ) : Wbtw ℝ 0 s t ∨ Wbtw ℝ s t 0 ∨ Wbtw ℝ t 0 s := by
  rcases le_total 0 s with a | a <;> rcases le_total 0 t with b | b <;>
    rcases le_total s t with c | c <;>
    first
    | (left; exact (wbtw_iff_of_le (by linarith)).2 ⟨by linarith, by linarith⟩)
    | (left; exact ((wbtw_iff_of_le (show t ≤ 0 by linarith)).2
        ⟨by linarith, by linarith⟩).symm)
    | (right; left; exact (wbtw_iff_of_le (by linarith)).2 ⟨by linarith, by linarith⟩)
    | (right; left; exact ((wbtw_iff_of_le (show (0:ℝ) ≤ s by linarith)).2
        ⟨by linarith, by linarith⟩).symm)
    | (right; right; exact (wbtw_iff_of_le (by linarith)).2 ⟨by linarith, by linarith⟩)
    | (right; right; exact ((wbtw_iff_of_le (show s ≤ t by linarith)).2
        ⟨by linarith, by linarith⟩).symm)

theorem plane_geom2 (u v x y z : Point) (hx : dist x u = dist x v) (hy : dist y u = dist y v)
    (hz : dist z u = dist z v) (huv : u ≠ v) : B x y z ∨ B y z x ∨ B z x y := by
  have lin : ∀ p : Point, dist p u = dist p v →
      2 * (p.re * (v.re - u.re) + p.im * (v.im - u.im))
        = v.re ^ 2 + v.im ^ 2 - u.re ^ 2 - u.im ^ 2 := by
    intro p h
    have := congrArg (· ^ 2) h
    simp only [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im] at this
    linear_combination this
  set d := v - u with hd
  have d0 : Complex.normSq d ≠ 0 := by
    simpa [Complex.normSq_eq_zero, hd, sub_eq_zero] using huv.symm
  have onLine : ∀ p : Point, dist p u = dist p v →
      ∃ s : ℝ, p = lineMap (k := ℝ) x (x + Complex.I * d) s := by
    intro p hp
    have o : (p.re - x.re) * d.re + (p.im - x.im) * d.im = 0 := by
      have e1 := lin p hp
      have e2 := lin x hx
      simp only [hd, Complex.sub_re, Complex.sub_im]
      linear_combination (e1 - e2) / 2
    have n : d.re * d.re + d.im * d.im ≠ 0 := by rwa [← Complex.normSq_apply]
    set q := ((p.im - x.im) * d.re - (p.re - x.re) * d.im) / (d.re * d.re + d.im * d.im) with hq
    have h1 : p.re - x.re = -(q * d.im) := by
      rw [hq, div_mul_eq_mul_div, ← neg_div, eq_div_iff n]; linear_combination d.re * o
    have h2 : p.im - x.im = q * d.re := by
      rw [hq, div_mul_eq_mul_div, eq_div_iff n]; linear_combination d.im * o
    refine ⟨q, ?_⟩
    rw [lineMap_apply_module', add_sub_cancel_left]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        sub_zero, zero_sub, add_zero, zero_add]
    · linear_combination h1
    · linear_combination h2
  obtain ⟨s, rfl⟩ := onLine y hy
  obtain ⟨t, rfl⟩ := onLine z hz
  have x0 : lineMap (k := ℝ) x (x + Complex.I * d) (0 : ℝ) = x := lineMap_apply_zero _ _
  rcases three_reals s t with h | h | h <;>
    have := h.map (lineMap (k := ℝ) x (x + Complex.I * d)) <;> rw [x0] at this
  · exact Or.inl this
  · exact Or.inr (Or.inl this)
  · exact Or.inr (Or.inr this)

lemma mid {x y w : Point} (h : B x y w) (e : dist x y = dist y w) : y - x = w - y := by
  obtain ⟨t, t0, t1, rfl⟩ := param h
  have a : w - (x + t • (w - x)) = (1 - t) • (w - x) := by module
  rw [dist_comm, dist_comm _ w, dist_eq_norm, dist_eq_norm, a, add_sub_cancel_left,
    norm_smul, norm_smul, Real.norm_of_nonneg t0, Real.norm_of_nonneg (sub_nonneg.2 t1)] at e
  rcases mul_eq_mul_right_iff.1 e with ht | hw
  · have : t = 1 / 2 := by linarith
    subst this; rw [a, add_sub_cancel_left]; norm_num
  · rw [norm_eq_zero, sub_eq_zero] at hw; subst hw; simp

theorem euclid_a (u v w x y z : Point) (h1 : B x y w) (e1 : C (.mk x y) (.mk y w)) (h2 : B x u v)
    (e2 : C (.mk x u) (.mk u v)) (h3 : B y u z) (e3 : C (.mk y u) (.mk z u)) :
    C (.mk y z) (.mk v w) := by
  have a := mid h1 e1
  have b := mid h2 e2
  have c := mid h3 (e3.trans (dist_comm _ _))
  have : y - z = w - v := by linear_combination a - b + c
  show dist y z = dist v w
  rw [dist_eq_norm, this, dist_comm, dist_eq_norm]

lemma beyond {x y z : Point} (h : B x y z) (ne : x ≠ y) : ∃ k : ℝ, 0 ≤ k ∧ z - y = k • (y - x) := by
  obtain ⟨t, t0, t1, e⟩ := param h
  have ht : t ≠ 0 := by rintro rfl; simp at e; exact ne e.symm
  refine ⟨t⁻¹ - 1, sub_nonneg.2 ((one_le_inv₀ (lt_of_le_of_ne t0 ht.symm)).2 t1), ?_⟩
  have : y - x = t • (z - x) := by rw [e]; module
  rw [this, sub_smul, one_smul, inv_smul_smul₀ ht, e]; module

theorem five_segments (x y z u x' y' z' u' : Point) (ne : x ≠ y) (h : B x y z) (h' : B x' y' z')
    (a : C (.mk x y) (.mk x' y')) (b : C (.mk y z) (.mk y' z')) (c : C (.mk x u) (.mk x' u'))
    (d : C (.mk y u) (.mk y' u')) : C (.mk z u) (.mk z' u') := by
  simp only [C] at a b c d ⊢
  have ne' : x' ≠ y' := by rw [← dist_ne_zero, ← a, dist_ne_zero]; exact ne
  obtain ⟨k, k0, hk⟩ := beyond h ne
  obtain ⟨k', k0', hk'⟩ := beyond h' ne'
  rw [dist_eq_norm', dist_eq_norm'] at a b c d
  rw [dist_eq_norm, dist_eq_norm]
  have kk : k = k' := by
    rw [hk, hk', norm_smul, norm_smul, ← a, Real.norm_of_nonneg k0,
      Real.norm_of_nonneg k0'] at b
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 ne.symm)) b
  subst kk
  have e1 : u - x = (u - y) + (y - x) := by ring
  have e2 : u' - x' = (u' - y') + (y' - x') := by ring
  have f1 : z - u = k • (y - x) - (u - y) := by rw [← hk]; ring
  have f2 : z' - u' = k • (y' - x') - (u' - y') := by rw [← hk']; ring
  rw [e1, e2] at c
  have c2 := congrArg (· ^ 2) c
  simp only [norm_add_sq_real] at c2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), f1, f2, norm_sub_sq_real (k • (y - x)), norm_sub_sq_real (k • (y' - x')),
    real_inner_smul_left, real_inner_smul_left, norm_smul, norm_smul,
    real_inner_comm (u - y), real_inner_comm (u' - y'), ← a, ← d]
  rw [← a, ← d] at c2
  linear_combination -k * c2

theorem segment_construct (x y a b : Point) : ∃ z, B x y z ∧ C (.mk y z) (.mk a b) := by
  unfold C
  by_cases h : x = y
  · subst h
    exact ⟨x + (b - a), B_includes_end1 _ _, by rw [dist_self_add_right, ← dist_eq_norm, dist_comm]⟩
  have n : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm h))
  set k := dist a b / ‖y - x‖ with hk
  have k0 : 0 ≤ k := div_nonneg dist_nonneg (norm_nonneg _)
  have k1 : (0 : ℝ) < 1 + k := by linarith
  refine ⟨y + k • (y - x), ?_, ?_⟩
  · refine ⟨(1 + k)⁻¹, ⟨(inv_pos.2 k1).le, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
    have : y + k • (y - x) - x = (1 + k) • (y - x) := by module
    rw [lineMap_apply_module', this, inv_smul_smul₀ k1.ne']; ring
  · rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg k0, hk, div_mul_cancel₀ _ n]

end TarskiModel

#check_model Tarski TarskiModel
