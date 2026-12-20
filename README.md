Modal Mu-Calculus Proofs
========================

This repository contains definitions and proofs for the modal μ-calculus in
Lean 4.

The formalization uses a nameless representation (de Bruijn indices) for
propositional variables. Formulas are defined in positive normal form as in
"The mu-calculus and Model-Checking" [Bradfield2018]. This avoids the need for
a separate well-formedness condition, but restricts syntactic negation to
propositional constants.

Main Theorems
-------------

  * Positivity implies monotonicity (`MC/Semantics.lean`)
  * Fixpoint properties (`MC/Fix.lean`)

Requirements
------------

  * Lake 5.0.0
  * Lean 4.24.0
  * [mathlib](https://github.com/leanprover-community/mathlib4)

To build:

	lake build

References
----------

* [Bradfield2018] Julian Bradfield and Igor Walukiewicz. "The mu-calculus and
  Model Checking." *Handbook of Model Checking* 871-919, 2018.
  [DOI](https://doi.org/10.1007/978-3-319-10575-8_26)

See `references.bib` for complete reference information.
