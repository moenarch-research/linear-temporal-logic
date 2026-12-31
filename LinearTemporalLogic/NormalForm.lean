/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearTemporalLogic.Formula
public import Mathlib.Tactic.Tauto

/-!
# Negation normal form

In negation normal form, negation occurs only in front of atoms. The connectives then come in dual
pairs, and "release" is needed as the dual of "until". Formulas in this form are a type of their
own, `NNF Atom`, so that the shape does not have to be carried around as a side condition.

## Main definitions

* `LinearTemporalLogic.NNF`: formulas in negation normal form.
* `LinearTemporalLogic.NNF.toFormula`: such a formula as an ordinary formula.
* `LinearTemporalLogic.Formula.nnf`: the normal form of a formula.

## Main statements

* `LinearTemporalLogic.Formula.equivalent_nnf`: every formula is equivalent to its normal form.
* `LinearTemporalLogic.Formula.size_nnf`: the normal form has the same size.

## References

* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, section 5.1.5
-/

@[expose] public section

namespace LinearTemporalLogic

/-- Formulas of linear temporal logic in negation normal form. -/
inductive NNF (Atom : Type*) where
  /-- An atom. -/
  | pos : Atom → NNF Atom
  /-- A negated atom. -/
  | neg : Atom → NNF Atom
  /-- Truth. -/
  | verum : NNF Atom
  /-- Falsity. -/
  | falsum : NNF Atom
  /-- Conjunction. -/
  | conj : NNF Atom → NNF Atom → NNF Atom
  /-- Disjunction. -/
  | disj : NNF Atom → NNF Atom → NNF Atom
  /-- "Next". -/
  | next : NNF Atom → NNF Atom
  /-- "Until". -/
  | untl : NNF Atom → NNF Atom → NNF Atom
  /-- "Release". -/
  | release : NNF Atom → NNF Atom → NNF Atom
  deriving Repr, DecidableEq

variable {Atom : Type*}

namespace NNF

/-- A formula in negation normal form as an ordinary formula. -/
def toFormula : NNF Atom → Formula Atom
  | .pos a => .atom a
  | .neg a => .neg (.atom a)
  | .verum => .verum
  | .falsum => .falsum
  | .conj α β => .conj α.toFormula β.toFormula
  | .disj α β => .disj α.toFormula β.toFormula
  | .next α => .next α.toFormula
  | .untl α β => .untl α.toFormula β.toFormula
  | .release α β => .release α.toFormula β.toFormula

/-- The number of connectives and literals. A negated atom counts once. -/
def size : NNF Atom → ℕ
  | .pos _ | .neg _ | .verum | .falsum => 1
  | .next α => α.size + 1
  | .conj α β | .disj α β | .untl α β | .release α β => α.size + β.size + 1

/-- The dual formula: atoms are negated and every connective is replaced by its dual. -/
def dual : NNF Atom → NNF Atom
  | .pos a => .neg a
  | .neg a => .pos a
  | .verum => .falsum
  | .falsum => .verum
  | .conj α β => .disj α.dual β.dual
  | .disj α β => .conj α.dual β.dual
  | .next α => .next α.dual
  | .untl α β => .release α.dual β.dual
  | .release α β => .untl α.dual β.dual

@[simp] theorem dual_dual (α : NNF Atom) : α.dual.dual = α := by
  induction α <;> simp_all [dual]

@[simp] theorem size_dual (α : NNF Atom) : α.dual.size = α.size := by
  induction α <;> simp_all [dual, size]

/-- The dual is the negation. -/
theorem holds_toFormula_dual (α : NNF Atom) (σ : Trace Atom) (i : ℕ) :
    Holds σ i α.dual.toFormula ↔ ¬ Holds σ i α.toFormula := by
  induction α generalizing i with
  | pos | neg | verum | falsum => simp [dual, toFormula]
  | conj α β ihα ihβ => simp only [dual, toFormula, holds_conj, holds_disj, ihα, ihβ]; tauto
  | disj α β ihα ihβ => simp only [dual, toFormula, holds_conj, holds_disj, ihα, ihβ]; tauto
  | next α ih => simp [dual, toFormula, ih]
  | untl α β ihα ihβ =>
    simp [dual, toFormula, Formula.release, holds_untl, ihα, ihβ]
  | release α β ihα ihβ => simp [dual, toFormula, Formula.release, holds_untl, ihα, ihβ]

end NNF

/-- The negation normal form of a formula. An implication `φ → ψ` becomes `¬φ ∨ ψ`. -/
def Formula.nnf : Formula Atom → NNF Atom
  | .atom a => .pos a
  | .falsum => .falsum
  | .imp φ ψ => .disj φ.nnf.dual ψ.nnf
  | .next φ => .next φ.nnf
  | .untl φ ψ => .untl φ.nnf ψ.nnf

/-- The negation normal form is true at the same positions as the formula. -/
theorem Formula.holds_nnf (φ : Formula Atom) (σ : Trace Atom) (i : ℕ) :
    Holds σ i φ.nnf.toFormula ↔ Holds σ i φ := by
  induction φ generalizing i with
  | atom | falsum => rfl
  | imp φ ψ ihφ ihψ =>
    simp only [nnf, NNF.toFormula, holds_disj, NNF.holds_toFormula_dual, ihφ, ihψ, holds_imp]
    tauto
  | next φ ih => simp [nnf, NNF.toFormula, ih]
  | untl φ ψ ihφ ihψ => simp [nnf, NNF.toFormula, holds_untl, ihφ, ihψ]

/-- Every formula is equivalent to its negation normal form. -/
theorem Formula.equivalent_nnf (φ : Formula Atom) : Equivalent φ.nnf.toFormula φ :=
  equivalent_iff.mpr fun σ i => φ.holds_nnf σ i

/-- The negation normal form is as large as the formula. -/
theorem Formula.size_nnf (φ : Formula Atom) : φ.nnf.size = φ.size := by
  induction φ <;> simp_all [nnf, NNF.size, size]

end LinearTemporalLogic
