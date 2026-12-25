module

public import AxiomaticGeometry.Euclid
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Set

@[expose] public section

namespace Euclid


-- Redo the local notation
--------------------------
local infix:55 " ≅ " => congruent  -- typed as \cong
local infix:56 " ⬝ " => Segment.mk  -- typed as \cdot


-- Lemma needed for Proposition 1
lemma hypothesis1_about_circles_radius (s : Segment) :
  let c₁ : Circle := ⟨s.p1, s.p2⟩
  let c₂ : Circle := ⟨s.p2, s.p1⟩
  distance c₁.center c₂.center ≤ radius c₁ + radius c₂ := by
  simp [radius, radius_segment, distance_not_neg]


-- Another lemma needed for Proposition 1
lemma hypothesis2_about_circles_radius (s : Segment) :
  let c₁ : Circle := ⟨s.p1, s.p2⟩
  let c₂ : Circle := ⟨s.p2, s.p1⟩
  |radius c₁ - radius c₂| ≤ distance c₁.center c₂.center := by
  simp [radius, radius_segment, distance_is_symm, distance_not_neg]



-- # Proposition 1
------------------
theorem construct_equilateral (a b : Point) :
  ∃ (c : Point),
  let abc : Triangle := ⟨a, b, c⟩
  is_equilateral abc := by
  set c₁ : Circle := ⟨a, b⟩
  set c₂ : Circle := ⟨b, a⟩
  have h₁ := hypothesis1_about_circles_radius (a⬝b)
  have h₂ := hypothesis2_about_circles_radius (a⬝b)
  set c := circles_intersect h₁ h₂
  use c
  have hp₁ := (circles_intersect' h₁ h₂).1
  have hp₂ := (circles_intersect' h₁ h₂).2
  -- Cleaning up the context.
  dsimp only [circumference, radius_segment, Set.mem_ofPred_eq] at hp₁ hp₂
  constructor <;> dsimp only [sides_of_triangle]
  · rwa [segment_symm (p1 := b) (p2 := a)] at hp₂
  · trans a⬝b
    · apply cong_symm
      rwa [segment_symm (p1 := b) (p2 := a)] at hp₂
    · rw [segment_symm (p1 := c) (p2 := a)]
      exact hp₁


-- Lemma needed for proposition 2
lemma line_circle_intersect {a b : Point} (ne : a ≠ b) {C : Circle} :
     circle_interior a C
  → ∃ x : Point, lies_on x (line_of_points a b ne)
                ∧ x ∈ circumference C
                ∧ between x a b := sorry


-- Use *have* for introducing new facts. Follow it up with a proof of
-- said fact.
-- have x_pos : x > 0, .....

-- Use *let* for introducing new terms (of a given type). Follow it up
-- with a definition of the term.
-- Ex: let x : ℕ := 5

-- Use *set* is similar to *let*, but it additionally replaces every term
-- in the context with the new definition.
-- Ex: set x : ℕ := 5, -> replace x with 5 everywhere

-- Lemma needed for Proposition 2
lemma equilateral_triangle_nonzero_sides {a b c : Point} :
     a ≠ b
  → is_equilateral ⟨a, b, c⟩
  → b ≠ c ∧ c ≠ a := by
  rintro ne_a_b ⟨h₁, h₂⟩
  change a⬝b ≅ b⬝c at h₁
  change b⬝c ≅ c⬝a at h₂
  constructor
  · intro eq_b_c
    subst eq_b_c
    have eq_a_b : a = b := zero_segment h₁
    exact ne_a_b eq_a_b
  · intro eq_c_a
    subst eq_c_a
    have eq_b_c : b = c := zero_segment h₂
    exact ne_a_b eq_b_c.symm


lemma radii_equal {c : Circle} {a b : Point} :
     a ∈ circumference c
  → b ∈ circumference c
  → c.center⬝a ≅ c.center⬝b := by
  intro h₁ h₂
  exact cong_trans _ _ _ (cong_symm _ _ h₁) h₂



-- # Proposition 2
------------------
theorem segment_copy {a b c : Point} :
     a ≠ b
  → b ≠ c
  → ∃ (l : Point), (a⬝l) ≅ (b⬝c) := by
  intro ne_a_b ne_b_c
  obtain ⟨d, h⟩ := construct_equilateral a b
  set c₁ : Circle := ⟨b, c⟩

  have ne_d_b : d ≠ b := by
    symm
    exact (equilateral_triangle_nonzero_sides ne_a_b h).1
  have b_in_c₁ : circle_interior b c₁ := center_in_circle ne_b_c

  have db_intersect_c₁ := line_circle_intersect ne_d_b.symm b_in_c₁
  rcases db_intersect_c₁ with ⟨g, g_on_bd, g_on_c₁, bet_g_b_d⟩

  set c₂ : Circle := ⟨d, g⟩
  have ne_d_a : d ≠ a := (equilateral_triangle_nonzero_sides ne_a_b h).2
  have ne_d_g : d ≠ g := by
    rw [distance_pos, distance_is_symm, ← distance_between.1 bet_g_b_d]
    have h₁ : distance b d > 0 := distance_pos.1 ne_d_b.symm
    have h₂ : distance g b ≥ 0 := distance_not_neg
    linarith
  have d_in_c₂ : circle_interior d c₂ := center_in_circle ne_d_g
  have c_on_c₁ : c ∈ circumference c₁ := radius_on_circumference _ _

  rcases h with ⟨h₁, h₂⟩
  change a⬝b ≅ b⬝d at h₁
  change b⬝d ≅ d⬝a at h₂

  have a_in_c₂ : circle_interior a c₂ := by
    dsimp only [circle_interior, radius, radius_segment, c₂]
    rw [distance_is_symm d g, ← distance_between.1 bet_g_b_d]
    have eq_ad_bd : distance d a = distance b d := by
      rw [← distance_congruent]
      apply cong_symm
      assumption
    simp only [eq_ad_bd, lt_add_iff_pos_left]
    have re := radii_equal g_on_c₁ c_on_c₁
    simp only [distance_congruent, c₁] at re
    rwa [distance_is_symm, re, ← distance_pos]

  have da_intersect_c₂ := line_circle_intersect ne_d_a.symm a_in_c₂
  rcases da_intersect_c₂ with ⟨l, l_on_ad, l_on_c₂, bet_l_a_d⟩

  have dl_eq_da_al : distance d l = distance d a + distance a l := by
    replace bet_l_a_d := between_symm bet_l_a_d
    rw [distance_between.1 bet_l_a_d]
  have dg_eq_db_bg : distance d g = distance d b + distance b g := by
    replace bet_g_b_d := between_symm bet_g_b_d
    rw [distance_between.1 bet_g_b_d]
  have g_on_c₂ : g ∈ circumference c₂ := radius_on_circumference _ _

  use l
  rw [distance_congruent]
  calc distance a l = distance d l - distance d a := by simp only [dl_eq_da_al, add_sub_cancel_left]
       _ = distance d l - distance b d := by rw [distance_congruent.1 h₂]
       _ = distance d g - distance b d := by rw [distance_congruent.1 (radii_equal l_on_c₂ g_on_c₂)]
       _ = distance d g - distance d b := by rw [distance_is_symm b d]
       _ = distance b g := by simp only [dg_eq_db_bg, add_sub_cancel_left]
       _ = distance b c := by rw [distance_congruent.1 (radii_equal g_on_c₁ c_on_c₁)]

-- # Proposition 3
------------------
-- To cut off from the greater of two given unequal straight lines a
-- straight line equal to the less.
lemma prop3 (a b c c' : Point) :
     a ≠ c
  → c ≠ c'
  → a ≠ b
  → length (c⬝c') ≤ length (a⬝b)
  → ∃ (e : Point), length (a⬝e) = length (c⬝c') := by
  intro ne_a_c ne_c_c' ne_a_b le_cc'_ab
  obtain ⟨d, eq_ad_cc'⟩ := segment_copy ne_a_c ne_c_c'
  set c₁ : Circle := ⟨a, d⟩
  have ne_a_d : a ≠ d := by
    intro eq_a_d
    subst eq_a_d
    have eq_c_c' : c = c' := zero_segment (cong_symm _ _ eq_ad_cc')
    exact ne_c_c' eq_c_c'
  have a_in_c₁ : circle_interior a c₁ := center_in_circle ne_a_d
  obtain ⟨e, e_on_ab, e_on_c₁, bet_e_a_b⟩ := line_circle_intersect ne_a_b a_in_c₁

  use e
  dsimp only [length]
  have d_on_c₁ : d ∈ circumference c₁ := radius_on_circumference _ _
  have eq_ae_ad : distance a e = distance a d := by
    apply distance_congruent.1
    exact radii_equal e_on_c₁ d_on_c₁
  rw [eq_ae_ad]
  apply distance_congruent.1
  assumption

end Euclid

/-
Everything below came after an `#exit` in the original file, so Lean never checked it.
It is kept as it was written, in Lean 3.

-- # Proposition 4
------------------
-- If two triangles have two sides equal to two sides respectively,
-- and have the angles contained by the equal straight lines equal,
-- then they also have the base equal to the base, the triangle equals
-- the triangle, and the remaining angles equal the remaining angles
-- respectively, namely those opposite the equal sides.
-- SAS congruency.
lemma prop4 (a b c d e f : Point) :
     a⬝b ≃ d⬝e
  → a⬝c ≃ d⬝f
  →
begin
  sorry
end



-- # Proposition 5
-- # Proposition 7
-- # Proposition 8
-- # Proposition 10
-- # Proposition 11
-- # Proposition 13
-- # Proposition 14
-- # Proposition 15
-- # Proposition 16
-- # Proposition 18
-- # Proposition 19
-- # Proposition 20
-- # Proposition 22
-- # Proposition 26
-- # Proposition 29
-- # Proposition 31
-- # Proposition 34
-- # Proposition 37
-- # Proposition 41
-- # Proposition 46
-- # Proposition 47
-- # Proposition 48
-/
