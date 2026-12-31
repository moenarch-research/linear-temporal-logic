# linear-temporal-logic

[![CI](https://github.com/moenarch-research/linear-temporal-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/linear-temporal-logic/actions/workflows/ci.yml)

Propositional linear temporal logic (LTL) on infinite traces, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/linear-temporal-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/linear-temporal-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`LinearTemporalLogic.Formula`](LinearTemporalLogic/Formula.lean) | formulas, truth at a position of a trace `ℕ → Set Atom`, the suffix lemma, equivalence and entailment |
| [`LinearTemporalLogic.Laws`](LinearTemporalLogic/Laws.lean) | dualities; expansion laws, with “until” as least and “release” and “weak until” as greatest fixed point; distribution and absorption; `F G` and `G F` |
| [`LinearTemporalLogic.NormalForm`](LinearTemporalLogic/NormalForm.lean) | negation normal form, equivalent to the formula and of the same size |
| [`LinearTemporalLogic.Stutter`](LinearTemporalLogic/Stutter.lean) | stutter equivalence is an equivalence relation; formulas without “next” are invariant under it; “next” is not definable |
| [`LinearTemporalLogic.Safety`](LinearTemporalLogic/Safety.lean) | safety and liveness properties, the Alpern–Schneider decomposition, closed and dense sets, a syntactic criterion for safety |
| [`LinearTemporalLogic.Lasso`](LinearTemporalLogic/Lasso.lean) | ultimately periodic traces, and a decision procedure for truth on them that is proved correct |

“Until” is reflexive: `φ U ψ` holds at once where `ψ` holds. On a concrete lasso, `decide` settles whether a formula is true.

For example:

```lean
theorem exists_isSafety_inter_isLiveness (P : Set (ℕ → α)) :
    ∃ S L : Set (ℕ → α), IsSafety S ∧ IsLiveness L ∧ P = S ∩ L
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "LinearTemporalLogic"
git = "https://github.com/moenarch-research/linear-temporal-logic"
rev = "v0.1.0"
```

Then `import LinearTemporalLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Time is `ℕ`, and there are no past operators. Missing are:

* a decision procedure for satisfiability and validity, and the translation to automata. `decide` only settles truth on one given ultimately periodic trace;
* a proof calculus;
* the converse of stutter invariance (Peled and Wilke): a stutter invariant formula is equivalent to one without “next”;
* a characterisation of the formulas that express safety properties. Only one direction is proved: a negation normal form without “until” is enough.

## Related work

* [verse-lab/Lasso](https://github.com/verse-lab/Lasso) has what is missing here: a verified translation of formulas to automata, model checking of systems, and a decision procedure for satisfiability. A translation to Büchi automata is also proved correct in [formal-papers](https://github.com/google-deepmind/formal-papers) and in [kuruczgy/lean-model-checking](https://github.com/kuruczgy/lean-model-checking).
* [verse-lab/Lentil](https://github.com/verse-lab/Lentil) is a proof mode for carrying out proofs in temporal logic, and [LeanLTL](https://github.com/UCSCFormalMethods/LeanLTL) a framework that also covers finite traces.
* [floatshadow/mepy](https://github.com/floatshadow/mepy) proves the laws of the operators and their fixed points as well, and also treats finite traces and the translation to the modal μ-calculus. The documentation is in Chinese.
* The decomposition into safety and liveness is also proved in [cslib](https://github.com/leanprover/cslib), with the topological reading, and in kuruczgy/lean-model-checking.
* Stutter invariance of formulas without “next” is also proved in [formal-papers-2021](https://github.com/google-deepmind/formal-papers-2021), for *A case study on parametric verification of failure detectors* (arXiv 2112.08826).

This library collects the laws of the logic, normal forms, stuttering and safety in one place, and links them: “next” is shown not to be definable, and safety is read off the normal form. Its decision procedure is small and only checks a given lasso.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* A. Pnueli, *The temporal logic of programs*, FOCS 1977
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008
* L. Lamport, *What good is temporal logic?*, IFIP 1983
* D. Peled and T. Wilke, *Stutter-invariant temporal properties are expressible without the next-time operator*, Information Processing Letters 63, 1997
* B. Alpern and F. B. Schneider, *Defining liveness*, Information Processing Letters 21, 1985
* A. P. Sistla, *Safety, liveness and fairness in temporal logic*, Formal Aspects of Computing 6, 1994
* A. P. Sistla and E. M. Clarke, *The complexity of propositional linear temporal logics*, Journal of the ACM 32, 1985

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
