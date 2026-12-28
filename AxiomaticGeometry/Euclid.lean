/- Formalizing Euclid's Axioms.-/
module

public import Mathlib.Basic.Real.Basic  -- imports ℝ
public import Mathlib.Logic.OpClass
public import Mathlib.Order.Defs.Unbundled

@[expose] public noncomputable section

namespace Euclid


-- # Postulated types and relations
----------------------------------
axiom Point : Type
axiom Line : Type
axiom lies_on : Point → Line → Prop
axiom between : Point → Point → Point → Prop  -- (between a b c) means "b is in between a and c"
axiom congruent {A : Type} : A → A → Prop  -- variable A is implicit. Lean will figure it out.
-- Missing definition that Euclid needed but did not include:
axiom distance : Point → Point → ℝ


-- Notation
-----------
local infix:55 " ≅ " => congruent  -- typed as \cong


-- Missing Axiom(s)
-------------------
axiom distance_not_neg {p1 p2 : Point} : 0 ≤ distance p1 p2
axiom distance_pos {p1 p2 : Point} : p1 ≠ p2 ↔ 0 < distance p1 p2
@[instance] axiom distance_is_symm_op : IsSymmOp distance
@[simp] axiom distance_zero_segment {p : Point} : distance p p = 0

lemma distance_is_symm : ∀ (p1 p2 : Point),
  distance p1 p2 = distance p2 p1 := distance_is_symm_op.symm_op
axiom distance_between {a b c : Point} : between a b c ↔ distance a b + distance b c = distance a c
axiom between_refl_left (a b : Point) : between a a b
axiom between_refl_right (a b : Point) : between a b b
@[symm] axiom between_symm {x y z : Point} : between x y z → between z y x


-- Congruence is an equivalence relation.
@[instance] axiom cong_is_equiv {A : Type} : IsEquiv A congruent


-- TODO: The proof for the following lemmas follows from cong_is_equiv.
@[refl] lemma cong_refl {A : Type} : ∀ a : A, a ≅ a :=
  cong_is_equiv.refl
lemma cong_symm {A : Type} : ∀ (a b : A), a ≅ b → b ≅ a :=
  cong_is_equiv.symm
@[trans] lemma cong_trans {A : Type} : ∀ (a b c : A), a ≅ b → b ≅ c → a ≅ c :=
  cong_is_equiv.trans
lemma cong_equiv {A : Type} : Equivalence (@congruent A) :=
  -- The @ makes implicit arguments explicit.
  ⟨cong_refl, cong_symm _ _, cong_trans _ _ _⟩


-- #Postulate I
---------------
-- Given two distinct Points, we can construct a unique Line passing
-- through them.
axiom line_of_points (p₁ p₂ : Point) : p₁ ≠ p₂ → Line
axiom line_exists (p₁ p₂ : Point) (h : p₁ ≠ p₂) :
  let l : Line := line_of_points p₁ p₂ h
  lies_on p₁ l ∧ lies_on p₂ l


structure Segment : Type where
  (p1 p2 : Point)

local infix:56 " ⬝ " => Segment.mk  -- typed as \cdot

-- # Helper functions
---------------------
-- condition for 3 terms being distict.
def distinct {A : Type} (a b c : A) := a ≠ b ∧ b ≠ c ∧ c ≠ a


-- length of a segment
def length (a : Segment) := distance a.p1 a.p2
lemma distinct_swap (a b c : Point) : distinct a b c → distinct b c a := by
  rintro ⟨h₁, h₂, h₃⟩
  exact ⟨h₂, h₃, h₁⟩

axiom distance_congruent {a b c d : Point} :
  a⬝b ≅ c⬝d ↔ distance a b = distance c d

-- Swapping the end points of a segment gives a congruent segment. The two segments are not
-- equal: that would make their end points equal.
lemma segment_symm {p1 p2 : Point} : p1⬝p2 ≅ p2⬝p1 :=
  distance_congruent.2 (distance_is_symm p1 p2)

-- Missing axiom:
-----------------
axiom zero_segment {s : Segment} {p : Point} : s ≅ p⬝p → s.p1 = s.p2


def line_of_segment (s : Segment) : s.p1 ≠ s.p2 → Line := line_of_points s.p1 s.p2
def points_of_segment (s : Segment) : Set Point := {c : Point | between s.p1 c s.p2}

-- Postulate II
---------------
-- Given two segments, we can find a Point to extend the first Segment
-- by the lenth of the Second.
axiom extended_segment (ab cd : Segment) : ab.p1 ≠ ab.p2 → Point
axiom extend (ab cd : Segment) (h : ab.p1 ≠ ab.p2) :
    let p : Point := extended_segment ab cd h
    lies_on p (line_of_segment ab h)
    ∧ between ab.p1 ab.p2 p
    ∧ cd ≅ ⟨ab.p2, p⟩


-- A Circle is constructed by specifying two Points.
-- Note: Euclid says that the two points should be distinct. But we choose not to make this
-- a strict requirement for defining a Circle.
structure Circle : Type where
  (center outer : Point)


def radius_segment (c : Circle) : Segment := { p1 := c.center, p2 := c.outer }
def radius (c : Circle) : ℝ :=
  let r := radius_segment c
  distance r.1 r.2
def circumference (c : Circle) : Set Point := {x : Point | radius_segment c ≅ ⟨c.center, x⟩}


-- A Ray is constructed by specifying two Points.
structure Ray : Type where
  (base ext : Point)

def line_of_ray (r : Ray) : r.base ≠ r.ext → Line := line_of_points r.base r.ext
def points_of_ray (r : Ray) (ne : r.base ≠ r.ext) : Set Point :=
     points_of_segment ⟨r.base, r.ext⟩ ∪ {c | lies_on c (line_of_ray r ne) ∧ between r.base r.ext c}

-- Two Rays are opposite if they are distict, have the same base Point
-- and the same Line.
def opposite_rays (r1 r2 : Ray) (h1 : r1.base ≠ r1.ext) (h2 : r2.base ≠ r2.ext) : Prop :=
  (r1.base = r2.base) ∧ (r1 ≠ r2) ∧ (line_of_ray r1 h1 = line_of_ray r2 h2)


-- An Angle is constructed by specifying two Rays based at a common
-- Point and a proof that the Rays are not opposite.
structure Angle : Type where
  (r1 r2 : Ray)
  (eq_base : r1.base = r2.base)
  (not_opposite (h1 : r1.base ≠ r1.ext) (h2 : r2.base ≠ r2.ext) :
    ¬ opposite_rays r1 r2 h1 h2)

-- A Triangle is constructed by specifying three Points.
structure Triangle : Type where
  (p1 p2 p3 : Point)

def angle_of_points (a b c : Point) (different : distinct a b c) : Angle :=
  let r1 := Ray.mk b a
  let r2 := Ray.mk b a
  let same_base : r1.base = r2.base := rfl
  let not_opposite : ∀ (h1 : r1.base ≠ r1.ext) (h2 : r2.base ≠ r2.ext),
    ¬opposite_rays r1 r2 h1 h2 := sorry
  ⟨r1, r2, same_base, not_opposite⟩

-- For every triangle, we get can define three Segments (its sides).
def sides_of_triangle (t : Triangle) : Segment × Segment × Segment :=
  (⟨t.p1, t.p2⟩, ⟨t.p2, t.p3⟩, ⟨t.p3, t.p1⟩)


def angles_of_triangle (t : Triangle) (different : distinct t.p1 t.p2 t.p3) : Vector Angle 3 :=
  let a123 := angle_of_points t.p1 t.p2 t.p3 different
  let dif2 : distinct t.p2 t.p3 t.p1 := by
    apply distinct_swap; exact different
  let a231 := angle_of_points t.p2 t.p3 t.p1 dif2
  let dif3 : distinct t.p3 t.p1 t.p2 := by
    apply distinct_swap; exact dif2
  let a312 := angle_of_points t.p3 t.p1 t.p2 dif3
  #v[a123, a231, a312]


def is_equilateral (t : Triangle) : Prop :=
  let sides := sides_of_triangle t
  sides.1 ≅ sides.2.1 ∧ sides.2.1 ≅ sides.2.2


lemma equilateral_triangle_all_sides_equal (t : Triangle) :
  let sides := sides_of_triangle t
  is_equilateral t → sides.1 ≅ sides.2.2 := by
  intro sides ⟨h₁, h₂⟩
  exact cong_trans _ _ _ h₁ h₂


def is_right_angle : Angle → Prop := sorry
def exists_intersection : Line → Line → Prop := sorry
def is_parallel : Line → Line → Prop := sorry

axiom right_angle (a1 a2 : Angle) : is_right_angle a1 ∧ is_right_angle a2 → a1 ≅ a2
axiom parallel (l1 l2 : Line) : ¬ exists_intersection l1 l2 → is_parallel l1 l2
-- does not mean equadistant
-- constant lies_on : Point → Line → Prop

-- axiom intersect (l1 l2 l3: Line) :
--   ((make_angle l1 l3) + (make_angle l2 l3)) < (rAngle + rAngle)
--   → on_side (Sides_of_line l3).2 (intersection l1 l2)
-- if the angle beteween two lines is less than 2 right angles, the lines meet on that side

-- # Euclid's missing axiom(s)
------------------------------

-- If the sum of the radii of two circles is greater than the line joining
-- their centers, then the two circles intersect
-- https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI1.html
-- TODO: Find a reference for this. Or find a justification using Coordinate geometry.
axiom circles_intersect {c₁ c₂ : Circle} :
     distance c₁.center c₂.center ≤ radius c₁ + radius c₂
  → (|radius c₁ - radius c₂| ≤ distance c₁.center c₂.center)
  → Point

axiom circles_intersect' {c₁ c₂ : Circle}
  (h₁ : radius c₁ + radius c₂ ≥ distance c₁.center c₂.center)
  (h₂ : (|radius c₁ - radius c₂| ≤ distance c₁.center c₂.center)) :
  let p : Point := circles_intersect h₁ h₂
  p ∈ circumference c₁ ∧ p ∈ circumference c₂


def circle_interior (p : Point) (c : Circle) : Prop :=
  distance c.center p < radius c

def circle_exterior (p : Point) (c : Circle) : Prop :=
  radius c < distance c.center p


lemma center_in_circle {a b : Point} (ne : a ≠ b) :
  let c : Circle := ⟨a, b⟩
  circle_interior a c := by
  intro c
  rwa [circle_interior, radius, radius_segment, distance_zero_segment, ← distance_pos]


lemma radius_on_circumference (a b : Point) :
  let c : Circle := ⟨a, b⟩
  b ∈ circumference c := by
  intro c
  rw [circumference, radius_segment]
  exact cong_refl _

end Euclid
