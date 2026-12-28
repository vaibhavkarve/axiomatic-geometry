-- Hilbert's Axioms Formalized
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Set

@[expose] public noncomputable section

namespace Hilbert

/- Hilbert uses three undefined types: Points, Lines and Planes.

   We declare Point and Line as undefined types.  We do not define Planes
   since here, we restrict our attention to planar geometry, ignoring solid
   geometry.-/

axiom Point : Type

/- A Segment is constructed by specifying two points. The subscripts
   are written as \1 and \2. -/

structure Segment : Type where
  (p₁ p₂ : Point)


/- This is the Betweenness relation.  It says the Point "y" is in
   between Point "x" and "z".-/

axiom B (x y z : Point) : Prop

/- Polymorphism ⇒ make it work for multiple types at the same time.  For every
   type A, we assume there is a congruence relation C.  Here, "A" is an implicit
   argument. Lean will figure it out by reading the type signatures of other
   arguments.  In other languages this is called over-loading.-/

axiom C {A : Type} : A → A → Prop

/- We define our own operators here. \cong is used to denote
   congruence.  \cdot is used for making Segments.-/

local infix:55 " ≅ " => C
local infix:56 " ⬝ " => Segment.mk


/- # I. Incidence Axioms
   =====================

   I.1 and I.2
   -----------

   Hilbert declares that Line is an independent type and then in
   Axioms I.1 and I.2 he provides a necessary and sufficient condition
   for constructing a Line from two distinct Points.  `line_through`
   constructs that Line.  It is not a structure holding the two Points,
   because the same Line passes through many pairs of Points. -/

axiom Line : Type

axiom line_through (p₁ p₂ : Point) (ne : p₁ ≠ p₂) : Line

/- There are two "lies-on" relations.  We specify lies_on_line here as
   a constant.  lies_on_segment is defined later.-/

axiom lies_on_line (p : Point) (l : Line) : Prop

/- I.1 and I.2: a Line contains two distinct Points exactly when it is
   the Line through them. -/
axiom line_exists (p₁ p₂ : Point) (ne : p₁ ≠ p₂) (l : Line) :
     lies_on_line p₁ l ∧ lies_on_line p₂ l ↔ l = line_through p₁ p₂ ne


-- I.3 (part 1)
axiom two_points_on_line (l : Line) :
  ∃ (a b : Point), a ≠ b ∧ lies_on_line a l ∧ lies_on_line b l
-- I.3 (part 2)
axiom no_line_on_three_points : ∃ (a b c : Point), ¬ ∃ (l : Line),
  (lies_on_line a l) ∧ (lies_on_line b l) ∧ (lies_on_line c l)

-- A Ray is constructed by specifying two Points.
structure Ray : Type where
  (base ext : Point)

-- For each Ray, we can define a corresponding Line.
def line_of_ray (r : Ray) (ne : r.base ≠ r.ext) : Line :=
  line_through r.base r.ext ne


-- An Angle is constructed by specifying three Points.
-- Angle ⟨a, b, c, _, _⟩ reperesents the angle ∠abc.
structure Angle : Type where
  (ext₁ base ext₂ : Point)


-- For each Angle, we can define two corresponding Rays.
def rays_of_angle (α : Angle) : Ray × Ray :=
  (⟨α.base, α.ext₁⟩, ⟨α.base, α.ext₂⟩)


-- A Triangle is constructed by specifying three Points.
structure Triangle : Type where
  (p₁ p₂ p₃ : Point)


-- For every Triangle, we get three Segments (its sides).
def sides_of_triangle (t : Triangle) : Vector Segment 3 :=
  #v[t.p₁⬝t.p₂, t.p₂⬝t.p₃, t.p₁⬝t.p₃]

-- For every Triangle, we can define get three Segment Angles.
def angles_of_triangle (t : Triangle) : Vector Angle 3 :=
  #v[⟨t.p₂, t.p₁, t.p₃⟩, ⟨t.p₁, t.p₂, t.p₃⟩, ⟨t.p₂, t.p₃, t.p₁⟩]
-- Note that elements of a vector v can be accessed as v[0] etc.
-- Lean checks that the index is less than the length of the vector.


def equilateral (abc : Triangle) : Prop :=
  let sides := sides_of_triangle abc
  let ab := sides[0]
  let bc := sides[1]
  let ac := sides[2]
  ab ≅ bc ∧ bc ≅ ac

-- # II. Order Axioms
---------------------
def collinear_points (a b c : Point) : Prop :=
  ∃ (l : Line), lies_on_line a l ∧ lies_on_line b l ∧ lies_on_line c l

/- Note:
   ----- I.1 and I.2 guarantee that a Line exists between each pair of
   points, but it does not guarantee that the Lines corresponding to
   ab, ac, and bc are all the same. For that, we need another axiom
   (II.1).  -/

-- II.1 (part 1)
axiom B_symm (a b c : Point) : B a b c → B c b a
-- II.1 (part 2)
axiom B_distinct (a b c : Point) : B a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c
-- II.1 (part 3)
axiom B_implies_collinear (a b c : Point) : B a b c → collinear_points a b c

-- II.2
axiom line_continuity (a c : Point) (ne : a ≠ c) :
  let l : Line := line_through a c ne
  ∃ (b : Point), lies_on_line b l ∧ B a b c

-- II.3
-- Of three distinct collinear Points, exactly one is between the other two.
-- The first part says at least one is, and the rest say no two are.
axiom max_one_between (a b c : Point) (ne_ab : a ≠ b) (ne_bc : b ≠ c) (ne_ac : a ≠ c) :
  collinear_points a b c →
      (B a b c ∨ B a c b ∨ B c a b)
    ∧ ¬(B a b c ∧ B a c b)
    ∧ ¬(B a b c ∧ B c a b)
    ∧ ¬(B a c b ∧ B c a b)

-- ## Helpful definitions
-------------------------

-- Lies-on relation between Point and Segment.
def lies_on_segment (x : Point) (s : Segment) (ne : s.p₁ ≠ s.p₂) : Prop :=
  B s.p₁ x s.p₂ ∧ lies_on_line x (line_through s.p₁ s.p₂ ne)

-- Criterion for two Segments intersecting at a Point.
def intersect_segment (s₁ s₂ : Segment) (ne1 : s₁.p₁ ≠ s₁.p₂) (ne2 : s₂.p₁ ≠ s₂.p₂) : Prop :=
  ∃ x : Point, lies_on_segment x s₁ ne1 ∧ lies_on_segment x s₂ ne2

-- Criterion for two Lines intersecting at a Point.
def intersect_line (l₁ l₂ : Line) : Prop :=
  ∃ x : Point, lies_on_line x l₁ ∧ lies_on_line x l₂

-- Criterion for a Segment intersecting with a Line.
def intersect_line_segment (l : Line) (s : Segment) (ne : s.p₁ ≠ s.p₂) : Prop :=
  ∃ x : Point, lies_on_line x l ∧ lies_on_segment x s ne

-- Condition for a Segment to be a part of a given Line.
def segment_of_line (s : Segment) (l : Line) : Prop :=
  lies_on_line s.p₁ l ∧ lies_on_line s.p₂ l

-- Condition for two segments to have only one point in common.  We
-- can think of these segments as being end-to-end (forming an angle).
def segments_hinge (s₁ s₂ : Segment) (ne₁ : s₁.p₁ ≠ s₁.p₂) (ne₂ : s₂.p₁ ≠ s₂.p₂) : Prop :=
  ∀ x : Point, lies_on_segment x s₁ ne₁ ∧ lies_on_segment x s₂ ne₂ → x = s₁.p₂ ∧ x = s₂.p₁

-- Dinifinition of parallel Lines.
def parallel_lines (l₁ l₂ : Line) : Prop :=
  ¬∃ (a : Point), lies_on_line a l₁ ∧ lies_on_line a l₂

-- Condition for two Points to lie on the same side of a Line.
open scoped Classical in
def lie_on_same_side (a b : Point) (l : Line) : Prop :=
  if h : a = b then True else ¬ intersect_line_segment l (a⬝b) h

-- Condition for two Points to lie on opposite sides of a Line.
def lie_on_opposite_sides (a b : Point) (l : Line) : Prop :=
   ¬ lie_on_same_side a b l

-- Define a particular side of a Line (using a Point `marker` to mark
-- our choice of side).
def side_of_line (l : Line) (marker : Point) (x : Point) : Prop :=
  lie_on_same_side x marker l

-- Define a particular side of a Point `p` on the Line through `p` and `marker`
-- (using a Point `marker` to mark our choice of side).
def side_of_point (p marker : Point) (_ne : p ≠ marker) : Set Point :=
  {x : Point | B p marker x ∨ B p x marker}

-- Interior points of an Angle
def is_in_interior_of_angle (α : Angle) (p : Point)
    (ne1 : α.base ≠ α.ext₁) (ne2 : α.base ≠ α.ext₂) : Prop :=
    side_of_line (line_through α.base α.ext₁ ne1) α.ext₂ p
  ∧ side_of_line (line_through α.base α.ext₂ ne2) α.ext₁ p

-- II.4 Pasch's axiom
-- This can be interpreted as saying "a line that enters a triangle
-- from one side, must leave the triangle from one of the reamining
-- two sides."
axiom pasch (a b c : Point) (l : Line) (ne_ab : a ≠ b) (ne_bc : b ≠ c) (ne_ac : a ≠ c) :
     ¬ collinear_points a b c
  → ¬ lies_on_line a l
  → ¬ lies_on_line b l
  → ¬ lies_on_line c l
  → intersect_line_segment l (a⬝b) ne_ab
  → intersect_line_segment l (a⬝c) ne_ac ∨ intersect_line_segment l (b⬝c) ne_bc

-- # III. Congruence Axioms
---------------------------
-- III.1 Part 1 This says that we can extend a given Segment `a⬝b` in
-- only two ways: one for each side of `p`.
axiom segment_copy {a b p marker : Point} : a ≠ b → p ≠ marker → Point

axiom segment_copy' (a b p marker : Point) (ne_a_b : a ≠ b) (ne_p_mark : p ≠ marker) :
  let q : Point :=  segment_copy ne_a_b ne_p_mark
  let pm : Line := line_through p marker ne_p_mark
  lies_on_line q pm ∧ a⬝b ≅ p⬝q

-- III.1 Part 2
@[symm] axiom C_segment_symm {s₁ s₂ : Segment} : s₁ ≅ s₂ → s₂ ≅ s₁
axiom segment_swap {x y : Point} : x⬝y ≅ y⬝x


-- III.2
axiom C_segment_trans {u v w x y z : Point} : (u⬝v ≅ z⬝w) → (u⬝v ≅ x⬝y) → z⬝w ≅ x⬝y


-- Congruence of segments is reflexive
lemma C_segment_refl (a b : Point) : a⬝b ≅ a⬝b := by
  apply C_segment_trans
  repeat apply segment_swap



-- III.3
axiom C_segment_add_trans (a b c a' b' c' : Point)
  (ne_ab : a ≠ b) (ne_bc : b ≠ c) (ne_a'b' : a' ≠ b') (ne_b'c' : b' ≠ c') :
     segments_hinge (a⬝b) (b⬝c) ne_ab ne_bc
  → segments_hinge (a'⬝b') (b'⬝c') ne_a'b' ne_b'c'
  → a⬝b ≅ a'⬝b'
  → b⬝c ≅ b'⬝c'
  → a⬝c ≅ a'⬝c'


-- III.4 This axiom says that a given angle can be copied over to a
-- new location (the point base) in a unique manner (unique as long as
-- we keep track of which side of the Line through `base` and `p1` we are
-- on). We keep track of the side using `marker`.
axiom angle_copy (α : Angle) (base p1 marker : Point) : Point

-- Lean 4 port: the Lean 3 version of this axiom was unfinished and did not type-check:
--   decidable.by_cases
--   α ≃ α' ∧ ∀ x : Point, is_in_interior_of_angle α' x ne1
-- We state only the first half, which did make sense.
-- TODO: say which side of the Line through `base` and `p1` the new Point is on,
-- using `marker`.
axiom angle_copy' (α : Angle) (base p1 marker : Point) (_ne1 : base ≠ p1) :
  let p2 : Point := angle_copy α base p1 marker
  let α' : Angle := ⟨p1, base, p2⟩
  α ≅ α'


-- III.5 (wikipedia)
axiom C_angle_trans (α β γ : Angle) : α ≅ β → α ≅ γ → β ≅ γ
axiom angle_symm (a b c : Point) : (⟨a, b, c⟩ : Angle) ≅ ⟨c, b, a⟩


--- III.5 (from Paper) / III.6 (from wikipedia)
axiom congruent_triangle_SAS (a b c x y z : Point) :
  let abc : Triangle := ⟨a, b, c⟩
  let xyz : Triangle := ⟨x, y, z⟩
  let ang_abc := angles_of_triangle abc
  let ang_xyz := angles_of_triangle xyz
  a⬝b ≅ x⬝y
  → a⬝c ≅ x⬝z
  → ang_abc[0] ≅ ang_xyz[0]
  → ang_abc[1] ≅ ang_xyz[1] ∧ ang_abc[2] ≅ ang_xyz[2]


-- Definition of Congruent Triangles. All sides must be congruent.
def congruent_triangle (a b c x y z : Point) : Prop :=
    a⬝b ≅ x⬝y
  ∧ b⬝c ≅ y⬝z
  ∧ a⬝c ≅ x⬝z
  ∧ (⟨b, a, c⟩ : Angle) ≅ ⟨y, x, z⟩
  ∧ (⟨a, b, c⟩ : Angle) ≅ ⟨x, y, z⟩
  ∧ (⟨b, c, a⟩ : Angle) ≅ ⟨y, z, x⟩


-- First theorem of congruence for triangles. If, for the two
-- triangles ABC and A′B′C′, the congruences AB≡A′B′, AC≡A′C′, ∠A≡∠A′
-- hold, then the two triangles are congruent to each other.
lemma first_congruence (a b c x y z : Point) :
     a⬝b ≅ x⬝y
  → a⬝c ≅ x⬝z
  → (⟨b, a, c⟩ : Angle) ≅ ⟨y, x, z⟩
  → congruent_triangle a b c x y z := by
  intro a_1 a_2 a_3
  unfold congruent_triangle
  have ne_b_c : b ≠ c := sorry
  have ne_y_z : y ≠ z := sorry
  set bc : Line := line_through b c ne_b_c
  set yz : Line := line_through y z ne_y_z
  have b_on_bc : lies_on_line b bc := sorry
  have c_on_bc : lies_on_line c bc := sorry
  have y_on_yz : lies_on_line y yz := sorry
  have SAS := congruent_triangle_SAS a b c x y z a_1 a_2 a_3

  refine ⟨a_1, ?_, a_2, a_3, SAS.1, SAS.2⟩
  by_contra h
  -- Lean 4 port: the steps that led up to this `sorry` in Lean 3 used older versions of
  -- `segment_copy'` and `angle_copy'`, and no longer type-checked. The idea was to copy
  -- `b⬝c` along `yz` to get a Point `z₁`, and then to compare the Angles `⟨y, x, z⟩` and
  -- `⟨y, x, z₁⟩` using `congruent_triangle_SAS` and `C_angle_trans`.
  sorry


-- # IV. Parallel Axiom
-----------------------

-- Euclid's parallel postulate. This axioms puts us in a Euclidean geometry
-- and rules out Elliptical/Spherical/Hyperbolic geometry.
axiom mk_parallel (p : Point) (l : Line) : ¬lies_on_line p l → Line

axiom parallel_postulate (a : Point) (l : Line) (h : ¬lies_on_line a l) :
  let l' : Line := mk_parallel a l h
  parallel_lines l l' ∧ lies_on_line a l'

-- # V. Angles
--------------
-- Two angles having the same vertex and one side in common, whilethe
-- sides not common form a straight line, are called supplementary
-- angles. Two angleshaving a common vertex and whose sides form
-- straight lines are calledvertical angles.  An angle which is
-- congruent to its supplementary angle is called a right angle.

def supplementary_angles (α₁ α₂ : Angle)
  (h₁ : α₁.base ≠ α₁.ext₁) (h₂ : α₂.base ≠ α₂.ext₁) : Prop :=
  α₁.base = α₂.base
  ∧ line_through α₁.base α₁.ext₁ h₁ = line_through α₂.base α₂.ext₁ h₂
  ∧ collinear_points α₁.base α₁.ext₂ α₂.ext₂

-- LZ,AD : How to define this rigorously when the point can basically be
-- anywhere?
-- VK : use *segment_copy*.

-- Lean 4 port: Lean 3 rejected this definition because it called an older version of
-- `segment_copy`. We now call the current version. As before, nothing says on which side of
-- `α.base` the new Point `P` lies.
def mk_supplementary_angle (α : Angle) (h : α.base ≠ α.ext₂) : Angle :=
  let P : Point := segment_copy h h
  ⟨α.ext₁, α.base, P⟩

lemma mk_supp_angle_condition (α : Angle) (h : α.base ≠ α.ext₂) :
  (mk_supplementary_angle α h).base ≠ (mk_supplementary_angle α h).ext₁ := by
  unfold mk_supplementary_angle
  simp only
  sorry

-- Lean 4 port: `mk_supplementary_angle` needs a proof of `α.base ≠ α.ext₂`. The Lean 3 versions
-- of this lemma and of `is_right` left it out (so they did not type-check). We ask for it here.
lemma mk_supplementary_angle_is_supplementary (α : Angle)
  (h₁ : α.base ≠ α.ext₁) (h₂ : α.base ≠ α.ext₂) :
  supplementary_angles α (mk_supplementary_angle α h₂) h₁ (mk_supp_angle_condition α h₂) := sorry

-- This specifies a Predicate on the type Angle
def is_right (α : Angle) (h : α.base ≠ α.ext₂) : Prop := α ≅ mk_supplementary_angle α h


structure Circle : Type where
  (center outer : Point)


def radius_segment (c : Circle) : Segment := ⟨c.center, c.outer⟩
def circumference (c : Circle) : Set Point := {x : Point | radius_segment c ≅ ⟨c.center, x⟩}


-- # Notion of Distance in Hilbert
----------------------------------
-- may be necessary to properly state and prove pythagorean theorem in
-- Lean).  We start by defining a `measure` on Segments.
-- A `Measure` is a function from Segments to ℝ that satisfies the distance
-- axioms below. The axioms are part of the structure, so they only apply to
-- measures and not to every function `Segment → ℝ`.
structure Measure : Type where
  length : Segment → ℝ
  distance_nonzero (s : Segment) : s.p₁ ≠ s.p₂ ↔ length s > 0
  distance_congruent (s₁ s₂ : Segment) : s₁ ≅ s₂ ↔ length s₁ = length s₂
  distance_between (a b c : Point) :
    B a b c → length (a⬝b) + length (b⬝c) = length (a⬝c)

-- Lets us write `μ s` for `μ.length s`.
instance : CoeFun Measure (fun _ => Segment → ℝ) := ⟨Measure.length⟩


-- Theorems that can be proved in "Foundations of geometry" by Borsuk
-- and Szmielew.
theorem distance_scale (μ₁ μ₂ : Measure) (s : Segment) (ne : s.p₁ ≠ s.p₂) :
  ∃ k : ℝ, k > 0 ∧ μ₁ s = k * μ₂ s := by
  sorry

theorem exists_measure (s : Segment) (ne : s.p₁ ≠ s.p₂) (x : ℝ) (pos : x > 0) :
  ∃ (μ : Measure), μ s = x := by
  sorry



-- # Continuity Axioms

----------------------

-- Using a combo of the version here and Wikipedia :
-- https://www.math.ust.hk/~mabfchen/Math4221/Hilbert%20Axioms.pdf

axiom Archimedes (s₁ s₂ : Segment) (μ : Measure)
  (ne₁ : s₁.p₁ ≠ s₁.p₂) (ne₂ : s₂.p₁ ≠ s₂.p₂) :
  ∃ (n : ℕ) (q : Point), μ (s₁.p₁ ⬝ q) = n * μ s₂ ∧ B s₁.p₁ s₁.p₂ q

-- Continuity axiom 2
---------------------
-- Axiom of Completeness (Vollständigkeit) : To a system of points,
-- straight lines,and planes, it is impossible to add other elements
-- in such a manner that the systemthus generalized shall form a new
-- geometry obeying all of the five groups of axioms.In other words,
-- the elements of geometry form a system which is not susceptible
-- ofextension, if we regard the five groups of axioms as valid.

-- This axiom talks about completeness in a way that we are unsure can
-- be actually implemented.

-- axiom line_completeness (l : Line) (X : Set Point) : ¬ ∃ l' : Line,
--   order_preserved X l l' ∧ cong_preserved X l l'

end Hilbert
