# The axioms and their published sources

This project is a historical record as well as a formalization. This file records where the Lean
axioms differ from the published ones: what is missing, what was added, what was corrected, and why.
Where no reason was written down at the time, it says so.

It describes `AxiomaticGeometry/` as of 31 December 2026 UTC (commit `b333cf7`).
**When you add or change an axiom, update this file in the same pull request.**

`Area.lean` (the area method of Chou, Gao and Zhang) has not been compared with its source.

## Sources, and how much of each was read

| System | Source used | How it was read |
|---|---|---|
| Euclid | *Elements*, Book I. [Heath's postulates (1908)](https://www.maths.tcd.ie/~dwilkins/Euclid/Elements_Heath1908/BookI/EuclidElementsBk01Postulates_Heath1908.php); [definitions, postulates and common notions](https://bioinfo.uib.es/~joemiro/teach/material/histmath/ElemDPCN.pdf) in a handout whose wording appears to be Joyce's (it names no translator) | Through a tool that summarizes pages, not the full text |
| Hilbert | *The Foundations of Geometry*, tr. E. J. Townsend (1902; [1950 reprint](https://rexresearch1.com/GeometryLibrary/FoundationsGeometryHilbert.pdf), the edition our 2020 report cites; [Project Gutenberg](https://www.gutenberg.org/files/17384/17384-pdf.pdf)) | Through the same tool, with short quotations for II.2, III, IV.1, IV.4 and I.7 |
| Tarski | [Tarski and Givant, "Tarski's system of geometry" (1999)](https://scispace.com/pdf/tarski-s-system-of-geometry-3rt8pjqj19.pdf) | Through the same tool |
| Tarski | The Schwabhäuser–Szmielew–Tarski (1983) axioms as quoted by [Makarios (2013)](https://arxiv.org/abs/1306.0066) and [Wikipedia](https://en.wikipedia.org/wiki/Tarski%27s_axioms) | Text read directly |

Not read: Hilbert's German original of 1899 and the later editions, the 1983 book itself, and the
other works our report cites (Borsuk and Szmielew; Braun and Narboux; Greenberg). Tarski's
"What is elementary geometry?" (1959) was seen only as a paraphrase of a poor scan.

## Euclid (`Euclid.lean`)

Euclid states definitions, five postulates and five common notions. He has no undefined terms in
the modern sense.

### Postulates

| Euclid | Lean | Difference |
|---|---|---|
| 1. A straight line from any point to any point | `line_of_points`, `line_exists` | Asks for distinct points. `Line` is a separate type with `lies_on`, not a finite segment. The comment says the line is unique, but no axiom says so (nor does the postulate). |
| 2. Extend a finite straight line | `extended_segment`, `extend` | **Stronger.** It extends by a length equal to any given segment. Euclid earns this in Propositions 2 and 3, which become nearly immediate here. No reason recorded. |
| 3. A circle with any centre and distance | `Circle` (a structure) | No axiom needed. The radius is given by a second point. A circle of radius zero is allowed (stated in a comment, to avoid a side condition). |
| 4. All right angles are equal | `right_angle` | **Empty in effect:** `is_right_angle` is defined as `sorry`, so Definition 10 is not formalized. |
| 5. The parallel postulate | none | **Missing.** `parallel` says that lines which do not meet are parallel, which is Definition 23, and both of its terms are `sorry`. A draft of Postulate 5 is commented out. Our 2020 report says all of Euclid's axioms were formalized; this one was not. |

### Common notions

| Euclid | Lean |
|---|---|
| 1. Things equal to the same thing are equal | `cong_is_equiv`, which also states reflexivity and symmetry, for every type |
| 2 and 3. Adding or subtracting equals | Missing as general axioms. For segments on a line they follow from `distance_between` and `distance_congruent`. Nothing covers angles or areas. |
| 4. Things that coincide are equal | Only reflexivity. No superposition. |
| 5. The whole is greater than the part | Missing |

### Assumptions Euclid did not state

Our 2020 report gives the general reason: a computer needs assumptions that Euclid took from the
diagram.

| Lean | What it assumes |
|---|---|
| `distance`, `distance_not_neg`, `distance_pos`, `distance_is_symm_op`, `distance_zero_segment` | Lengths are real numbers. Euclid compares magnitudes and never assigns numbers. |
| `distance_between` | Betweenness is defined by lengths adding up |
| `distance_congruent` | Segments are congruent exactly when their lengths are equal |
| `between_refl_left`, `between_refl_right`, `between_symm` | A point is between itself and any other; order can be reversed. These follow from the distance axioms. |
| `zero_segment` | A segment congruent to a point is a point. The code calls it a missing axiom; it follows from `distance_congruent` and `distance_pos`. |
| `circles_intersect`, `circles_intersect'` | Two suitably placed circles meet. This fills the well-known gap in Proposition 1. A comment asks for a reference. |

### Still missing

- Side-angle-side. Euclid proves it (Proposition 4) by superposition, which is not formalized.
- The triangle inequality, and any axiom about the sides of a line or the dimension of the plane.
- A line meeting a circle: `line_circle_intersect` in `EuclidProps.lean` is a `sorry` lemma.

### Definitions that do not say what Euclid says

- `angle_of_points a b c` builds both rays from `b` to `a`. The point `c` is never used.
- `opposite_rays` is true of any two different rays on one line from one point, including two that
  point the same way.
- `Angle` allows two identical rays. Definition 8 is about lines that are not in one straight line.

## Hilbert (`Hilbert.lean`)

The code numbers the groups as later editions and Wikipedia do (III congruence, IV parallels).
Townsend has III parallels, IV congruence, V continuity. The numbers below are Townsend's.

### I. Connection

| Townsend | Lean | Difference |
|---|---|---|
| I.1, I.2 | `line_through`, `line_exists` | Same content |
| I.3–I.6, and the parts of I.7 about planes and space | none | Deliberate: plane geometry only |
| I.7, two points on every line | `two_points_on_line` | Same |
| I.7, three points not on one line | `no_line_on_three_points` | **Weaker.** It says no line holds `a`, `b`, `c`, not that the points are different. With no lines at all it holds trivially. |

Because of the last row, **a geometry with a single point and no lines satisfies every Hilbert
axiom in the file** (checked in Lean: take betweenness never true and everything congruent). The `ℝ × ℝ` model in `ConsistencyCheck`
shows the axioms do not contradict each other; it does not show that they force any geometry.

### II. Order

| Townsend | Lean | Difference |
|---|---|---|
| II.1 | `B_symm`, `B_implies_collinear`, `B_distinct` | `B_distinct` makes explicit that the three points differ |
| II.2: a point between `A` and `C`, **and** a point `D` with `C` between `A` and `D` | `line_continuity` | **Half missing.** Only the point between is asserted; no axiom extends a segment. (`Archimedes` does, but only if a `Measure` exists, and no axiom says one does.) No reason recorded. |
| II.3: exactly one of three points is between the others | `max_one_between` | Same |
| II.4: ordering of four points | none | Missing. No reason recorded. It was later shown to follow from the other axioms (E. H. Moore, as Wikipedia reports). |
| II.5 (Pasch) | `pasch` | Same. The code calls it II.4. |

### III. Parallels

`mk_parallel`, `parallel_postulate` and `parallel_unique` together say "one and only one", as the
source does.

### IV. Congruence

| Townsend | Lean | Difference |
|---|---|---|
| IV.1: on a **given side**, **one and only one** point | `segment_copy`, `segment_copy'` | **Weaker.** The point is on the line, but on neither side in particular, and need not be unique. The comment above it describes the two sides. |
| IV.1: every segment is congruent to itself | `segment_swap`, lemma `C_segment_refl` | Same |
| IV.2 | `C_segment_trans` | Same. `C_segment_symm` is an extra axiom that follows from it. |
| IV.3 | `C_segment_add_trans` | Same content, stated with betweenness |
| IV.4: on a **given side**, **one and only one** half-ray | `angle_copy`, `angle_copy'` | **Weaker.** Only that the new angle is congruent to the old. `marker` is unused in the conclusion. See [issue #5](https://github.com/vaibhavkarve/axiomatic-geometry/issues/5). |
| IV.4: every angle is congruent to itself | follows from `angle_symm` and `C_angle_trans` | Same |
| IV.5 | `C_angle_trans` | Same |
| IV.6 (side-angle-side) | `congruent_triangle_SAS` | Does not ask that the three points form a triangle |

Also: `C` is a single relation for every type, where Hilbert has one for segments and one for
angles. `Angle` is any three points, where Hilbert's sides are half-rays on different lines.

### V. Continuity

| Townsend | Lean | Difference |
|---|---|---|
| V (Archimedes) | `Archimedes` | Stated with a numerical `Measure` instead of a chain of congruent segments |
| Completeness (added by Hilbert in the French translation; not in the 1899 original) | none | Missing. A comment says the authors were unsure how to state it. |

### Added, and definitions

- `Measure` is not in Hilbert. A comment says it may be needed to state the Pythagorean theorem.
  `distance_scale` and `exists_measure` are claimed about it but not proved.
- `supplementary_angles` does not ask the two outer sides to point opposite ways, so every angle
  counts as its own supplement. This affects `is_right`.
- `mk_supplementary_angle` puts the new point on the line but not on a particular side.

## Tarski (`Tarski.lean`)

The file follows the later, shortened system (Tarski and Givant; Schwabhäuser, Szmielew and Tarski),
not the 1959 paper our report dates it to.

| Tarski and Givant | Lean | Difference |
|---|---|---|
| Ax. 1, 2, 3 | `C_swap`, `C_trans`, `C_iden` | Same |
| Ax. 4, 5 | `segment_construct`, `five_segments` | Same |
| Ax. 6, 7 | `B_id`, `pasch` | Same |
| Ax. 8, 9 (dimension two) | `plane_geom1`, `plane_geom2` | Same, after the corrections below |
| Ax. 10 (Euclid) | `euclid_a` | Uses the third form, 10₃ (midpoints of two sides of a triangle), instead of the usual first form. The sources give the forms as equivalent given the other axioms. No reason recorded. |
| Ax. 11 (continuity) | `dedekind_cut` | This is the **second-order** axiom, over any sets of points. Tarski's elementary geometry uses a first-order schema, so his completeness and decidability results do not apply to the Lean system. No reason recorded. |
| not in the final system | `B_includes_end1`, `B_includes_end2` | Extra. Both follow from the other axioms (checked in Lean); they were dropped from Tarski's list in 1956–57. The comment says "Tarski asked us to include" them. |

`euclid_b` and `euclid_c` state the other forms of Euclid's axiom as lemmas, not yet proved.

## Corrections made to the code

| Date (UTC) | Change | Why |
|---|---|---|
| 25 Dec 2026, [#1](https://github.com/vaibhavkarve/axiomatic-geometry/pull/1) | Port from Lean 3 to Lean 4. Comments starting `Lean 4 port:` mark statements that never compiled. | Among them, `angle_copy'` was unfinished, and only its first half could be kept. |
| 28 Dec, [#6](https://github.com/vaibhavkarve/axiomatic-geometry/pull/6) | Euclid: `segment_symm` changed from equality to congruence | As an equality it made all points equal ([#4](https://github.com/vaibhavkarve/axiomatic-geometry/issues/4)) |
| 28 Dec, [#7](https://github.com/vaibhavkarve/axiomatic-geometry/pull/7) | Hilbert: `Measure` became a structure | The distance axioms applied to every function, which proved `False` ([#2](https://github.com/vaibhavkarve/axiomatic-geometry/issues/2)) |
| 28 Dec, [#8](https://github.com/vaibhavkarve/axiomatic-geometry/pull/8) | Tarski: fixed `plane_geom1`, `plane_geom2`, `dedekind_cut` | Typing errors; the axioms were contradictory ([#3](https://github.com/vaibhavkarve/axiomatic-geometry/issues/3)) |
| 28 Dec, [#10](https://github.com/vaibhavkarve/axiomatic-geometry/pull/10) | Hilbert: `Line` became an undefined type (as in Hilbert); added `two_points_on_line` | A line made of two ordered points made all points equal ([#9](https://github.com/vaibhavkarve/axiomatic-geometry/issues/9)) |
| 28 Dec, [#12](https://github.com/vaibhavkarve/axiomatic-geometry/pull/12) | Hilbert: order axioms and `Archimedes` ask for distinct points | No `Measure` could exist ([#11](https://github.com/vaibhavkarve/axiomatic-geometry/issues/11)) |
| 28 Dec, [#14](https://github.com/vaibhavkarve/axiomatic-geometry/pull/14) | Hilbert: segment addition asks for betweenness | It was false for two sides of a triangle ([#13](https://github.com/vaibhavkarve/axiomatic-geometry/issues/13)) |
| 31 Dec, [#19](https://github.com/vaibhavkarve/axiomatic-geometry/pull/19) | Hilbert: added `parallel_unique` | The hyperbolic plane satisfied the axioms ([#18](https://github.com/vaibhavkarve/axiomatic-geometry/issues/18)) |
