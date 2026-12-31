# Axiomatic Geometry #
[![CI](https://github.com/vaibhavkarve/axiomatic-geometry/actions/workflows/ci.yml/badge.svg)](https://github.com/vaibhavkarve/axiomatic-geometry/actions/workflows/ci.yml)

*Formerly LeanTeach2020*

*Summer 2020 Illinois Geometry Lab (University of Illinois at Urbana-Champaign) + Uni-High research project*

Interactive theorem proving in Lean : teaching mathematics to a computer

## Formalizing Euclid's and Hilbert's axioms in Lean ##

The code is written in Lean 4 and uses [Mathlib](https://github.com/leanprover-community/mathlib4).
It lives in the `AxiomaticGeometry` folder.

- `Euclid.lean` : Euclid's axioms
- `EuclidProps.lean` : Euclid's propositions using Euclid's axioms
- `Hilbert.lean` : Hilbert's axioms
- `HilbertProps.lean` : Euclid's propositions using Hilbert's axioms
- `Propositions.lean` : statements of Euclid's propositions, to be proved using Hilbert's axioms
- `Tarski.lean` : Tarski's axioms
- `Area.lean` : axioms for the area method of Chou, Gao and Zhang
- `Sio2.lean` : notes on propositions as types

Each set of axioms has its own namespace (`Euclid`, `Hilbert`, `Tarski` and `Area`),
because they all define their own `Point`.

This is a work in progress, and many of the proofs are still `sorry`.
Comments that start with `Lean 4 port:` mark the places where the original Lean 3 code did not
compile and had to be changed.

## Sources ##

[docs/axioms-and-sources.md](docs/axioms-and-sources.md) compares the axioms with the published
ones and records every known difference and correction, with the reason. Update it when you change
an axiom.

## Consistency checks ##

The `ConsistencyCheck` folder shows that sets of axioms do not contradict each other, by proving
them for a model (for Hilbert's, the plane `ℝ × ℝ`). `#check_model` fails if an axiom is added or
changed without updating the model. CI runs these checks with `lake build ConsistencyCheck`.

## Building ##

Install [Lean](https://lean-lang.org/install/), then run these in the project folder:

```
lake exe cache get
lake build
```

The first command downloads a compiled copy of Mathlib, so that you don't have to build it yourself.
If you add a new file, run `lake exe mk_all` to add it to `AxiomaticGeometry.lean`.

More mathematical details available at the wiki:
[IllioisWiki for LeanTeach](https://wiki.illinois.edu/wiki/display/LT2020) 


## Project Goals: ##

### Goal 0 : Teach Lean to Humans. ###
Humans involved : **Alex Dolcos, Edward Kong, Lawrence Zhao, Nicholas
Phillips, Vaibhav Karve**.

We meet 9 hours per week to discuss math, philosophy and programming
as it relates to formalizing mathematics in a theorem prover. We will
be using Microsoft Research's Lean Theorem Prover and its Mathematical
Library (mathlib) as our proof assistant for this. Each of us has
experience programming in Python before this. We will explore how
things work differently in a purely functional language. We will also
learn about tactics in Lean. We will use Slack for text-based
communication, Zoom for video meetings and CoCalc for sharing and
collaboratively editing code.


### Goal 1 : Teach Math to a Computer. ###

The idea is that we can take a piece of familiar mathematics and
translate it into code that is acceptable to Lean. Lean already
understands basic logic and does not accept incorrect mathematics as
input.

We wanted to choose a topic in mathematics that,

- is known to us with a high degree of familiarity – because intuition
  comes in handy when we are stuck in a Math → Lean translation,
- is preferably already in an axiomatized form – we wanted to follow
  the workflow of Definitions → Axioms/Postulates →
  Propositions/Theorems,
- is not already in mathlib – this ruled out group theory, number
  theory, category theory ...

We settled on formalizing Axiomatic Geometry of three types:

- Euclid's axioms
- Hilbert's axioms
- Tarski's axioms (partial progress)
