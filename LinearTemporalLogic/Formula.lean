/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Operations

/-!
# Linear temporal logic: formulas and truth on infinite traces

A trace is an infinite sequence of sets of atoms: `σ n` is the set of atoms that are true at time
`n`. This file defines the formulas of propositional linear temporal logic (LTL) and their truth at
a position of a trace, and proves the suffix lemma.

`next` and `untl` are the primitive temporal operators. "Until" is reflexive: `φ U ψ` holds at once
where `ψ` holds, and the present position counts. There are no past operators.

## Main definitions

* `LinearTemporalLogic.Formula`: formulas over a type of atoms.
* `LinearTemporalLogic.Holds`: truth of a formula at a position of a trace.
* `LinearTemporalLogic.language`: the traces at whose first position a formula is true.
* `LinearTemporalLogic.Equivalent`, `LinearTemporalLogic.Entails`, `LinearTemporalLogic.Valid`.

## Main statements

* `LinearTemporalLogic.holds_suffix`: a formula is true at position `i` of the suffix from `n` if
  and only if it is true at position `n + i` of the trace.
* `LinearTemporalLogic.equivalent_iff`: equivalent formulas agree at every position, not only at
  the first one.

## References

* A. Pnueli, *The temporal logic of programs*, FOCS 1977
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, chapter 5
-/

@[expose] public section

namespace LinearTemporalLogic

/-- Formulas of linear temporal logic over the atoms `Atom`. -/
inductive Formula (Atom : Type*) where
  /-- An atomic formula. -/
  | atom : Atom → Formula Atom
  /-- Falsity. -/
  | falsum : Formula Atom
  /-- Implication. -/
  | imp : Formula Atom → Formula Atom → Formula Atom
  /-- `X φ`: `φ` holds at the next position. -/
  | next : Formula Atom → Formula Atom
  /-- `φ U ψ`: `ψ` holds now or later, and `φ` holds until then. -/
  | untl : Formula Atom → Formula Atom → Formula Atom
  deriving Repr, DecidableEq

/-- A trace says which atoms are true at each time. -/
abbrev Trace (Atom : Type*) := ℕ → Set Atom

/-- The part of a sequence from position `n` on. -/
def suffix {α : Type*} (σ : ℕ → α) (n : ℕ) : ℕ → α := fun k => σ (n + k)

section suffix

variable {α : Type*} (σ : ℕ → α)

@[simp] theorem suffix_apply (n k : ℕ) : suffix σ n k = σ (n + k) := rfl

@[simp] theorem suffix_zero : suffix σ 0 = σ := funext fun k => by simp

@[simp] theorem suffix_suffix (m n : ℕ) : suffix (suffix σ m) n = suffix σ (m + n) :=
  funext fun k => by simp [Nat.add_assoc]

end suffix

variable {Atom : Type*}

namespace Formula

/-- Negation: `φ → ⊥`. -/
def neg (φ : Formula Atom) : Formula Atom := .imp φ .falsum

/-- Truth: `⊥ → ⊥`. -/
def verum : Formula Atom := .imp .falsum .falsum

/-- Conjunction: `¬(φ → ¬ψ)`. -/
def conj (φ ψ : Formula Atom) : Formula Atom := neg (.imp φ (neg ψ))

/-- Disjunction: `¬φ → ψ`. -/
def disj (φ ψ : Formula Atom) : Formula Atom := .imp (neg φ) ψ

/-- `F φ`, "eventually `φ`": `⊤ U φ`. -/
def eventually (φ : Formula Atom) : Formula Atom := .untl verum φ

/-- `G φ`, "always `φ`": `¬F¬φ`. -/
def always (φ : Formula Atom) : Formula Atom := neg (eventually (neg φ))

/-- `φ R ψ`, "`φ` releases `ψ`": `¬(¬φ U ¬ψ)`. -/
def release (φ ψ : Formula Atom) : Formula Atom := neg (.untl (neg φ) (neg ψ))

/-- `φ W ψ`, "weak until": `(φ U ψ) ∨ G φ`. -/
def weakUntil (φ ψ : Formula Atom) : Formula Atom := disj (.untl φ ψ) (always φ)

/-- The number of connectives and atoms. -/
def size : Formula Atom → ℕ
  | .atom _ => 1
  | .falsum => 1
  | .imp φ ψ => size φ + size ψ + 1
  | .next φ => size φ + 1
  | .untl φ ψ => size φ + size ψ + 1

end Formula

open Formula

/-- `Holds σ i φ`: the formula `φ` is true at position `i` of the trace `σ`. -/
def Holds (σ : Trace Atom) (i : ℕ) : Formula Atom → Prop
  | .atom a => a ∈ σ i
  | .falsum => False
  | .imp φ ψ => Holds σ i φ → Holds σ i ψ
  | .next φ => Holds σ (i + 1) φ
  | .untl φ ψ => ∃ k, i ≤ k ∧ Holds σ k ψ ∧ ∀ j, i ≤ j → j < k → Holds σ j φ

section Holds

variable {σ : Trace Atom} {i : ℕ} {φ ψ : Formula Atom}

@[simp] theorem holds_atom {a : Atom} : Holds σ i (.atom a) ↔ a ∈ σ i := Iff.rfl

@[simp] theorem holds_falsum : Holds σ i .falsum ↔ False := Iff.rfl

@[simp] theorem holds_imp : Holds σ i (.imp φ ψ) ↔ (Holds σ i φ → Holds σ i ψ) := Iff.rfl

@[simp] theorem holds_next : Holds σ i (.next φ) ↔ Holds σ (i + 1) φ := Iff.rfl

/-- The truth condition of `φ U ψ`: `ψ` holds at some position from `i` on, and `φ` at all positions
from `i` until then. -/
theorem holds_untl :
    Holds σ i (.untl φ ψ) ↔ ∃ k, i ≤ k ∧ Holds σ k ψ ∧ ∀ j, i ≤ j → j < k → Holds σ j φ :=
  Iff.rfl

@[simp] theorem holds_neg : Holds σ i φ.neg ↔ ¬ Holds σ i φ := Iff.rfl

@[simp] theorem holds_verum : Holds σ i verum := id

@[simp] theorem holds_conj : Holds σ i (φ.conj ψ) ↔ Holds σ i φ ∧ Holds σ i ψ := by
  simp [conj]

@[simp] theorem holds_disj : Holds σ i (φ.disj ψ) ↔ Holds σ i φ ∨ Holds σ i ψ := by
  simp [disj, or_iff_not_imp_left]

@[simp] theorem holds_eventually : Holds σ i φ.eventually ↔ ∃ k, i ≤ k ∧ Holds σ k φ := by
  simp [eventually, holds_untl]

@[simp] theorem holds_always : Holds σ i φ.always ↔ ∀ k, i ≤ k → Holds σ k φ := by
  simp [always]

/-- `φ R ψ`: `ψ` holds at every position that is not strictly after a position where `φ` holds. -/
theorem holds_release :
    Holds σ i (φ.release ψ) ↔ ∀ k, i ≤ k → Holds σ k ψ ∨ ∃ j, i ≤ j ∧ j < k ∧ Holds σ j φ := by
  simp only [release, holds_neg, holds_untl, not_exists, not_and, not_forall, not_not]
  exact forall₂_congr fun k _ => by rw [or_iff_not_imp_left]; simp [and_left_comm]

/-- `φ W ψ` holds if and only if `φ U ψ` does or `φ` holds from `i` on for ever. -/
theorem holds_weakUntil :
    Holds σ i (φ.weakUntil ψ) ↔ Holds σ i (.untl φ ψ) ∨ ∀ k, i ≤ k → Holds σ k φ := by
  simp [weakUntil]

end Holds

/-- The suffix lemma: truth at a position depends only on the trace from that position on. -/
theorem holds_suffix {σ : Trace Atom} {n i : ℕ} {φ : Formula Atom} :
    Holds (suffix σ n) i φ ↔ Holds σ (n + i) φ := by
  induction φ generalizing i with
  | atom a => rfl
  | falsum => rfl
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | next φ ih => simp [ih, Nat.add_assoc]
  | untl φ ψ ihφ ihψ =>
    simp only [holds_untl, ihφ, ihψ]
    constructor
    · rintro ⟨k, hik, hk, h⟩
      refine ⟨n + k, by omega, hk, fun j hj hjk => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
      exact h j (by omega) (by omega)
    · rintro ⟨k, hik, hk, h⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
      exact ⟨k, by omega, hk, fun j hj hjk => h _ (by omega) (by omega)⟩

/-- The language of a formula: the traces that satisfy it, that is, at whose first position it is
true. -/
def language (φ : Formula Atom) : Set (Trace Atom) := {σ | Holds σ 0 φ}

@[simp] theorem mem_language {σ : Trace Atom} {φ : Formula Atom} :
    σ ∈ language φ ↔ Holds σ 0 φ := Iff.rfl

/-- A formula is true at position `n` of a trace if and only if the suffix from `n` on belongs to
its language. -/
theorem suffix_mem_language {σ : Trace Atom} {n : ℕ} {φ : Formula Atom} :
    suffix σ n ∈ language φ ↔ Holds σ n φ := holds_suffix

/-- Two formulas are equivalent when the same traces satisfy them. -/
def Equivalent (φ ψ : Formula Atom) : Prop := language φ = language ψ

/-- `φ` entails `ψ` when every trace that satisfies `φ` satisfies `ψ`. -/
def Entails (φ ψ : Formula Atom) : Prop := language φ ⊆ language ψ

/-- A formula is valid when every trace satisfies it. -/
def Valid (φ : Formula Atom) : Prop := ∀ σ, σ ∈ language φ

variable {φ ψ χ : Formula Atom}

/-- Entailment can be read at every position. -/
theorem entails_iff : Entails φ ψ ↔ ∀ σ i, Holds σ i φ → Holds σ i ψ :=
  ⟨fun h _ _ hφ => suffix_mem_language.mp (h (suffix_mem_language.mpr hφ)), fun h σ => h σ 0⟩

/-- Equivalent formulas agree at every position. -/
theorem equivalent_iff : Equivalent φ ψ ↔ ∀ σ i, Holds σ i φ ↔ Holds σ i ψ := by
  refine ⟨fun h σ i => ?_, fun h => Set.ext fun σ => h σ 0⟩
  rw [← suffix_mem_language, ← suffix_mem_language, h]

/-- Valid formulas are true at every position. -/
theorem valid_iff : Valid φ ↔ ∀ σ i, Holds σ i φ :=
  ⟨fun h _ _ => suffix_mem_language.mp (h _), fun h σ => h σ 0⟩

theorem Equivalent.refl (φ : Formula Atom) : Equivalent φ φ := rfl

theorem Equivalent.symm (h : Equivalent φ ψ) : Equivalent ψ φ := Eq.symm h

theorem Equivalent.trans (h : Equivalent φ ψ) (h' : Equivalent ψ χ) : Equivalent φ χ :=
  Eq.trans h h'

/-- Two formulas are equivalent if and only if each entails the other. -/
theorem equivalent_iff_entails : Equivalent φ ψ ↔ Entails φ ψ ∧ Entails ψ φ :=
  Set.Subset.antisymm_iff

/-- Generalisation: if `φ` is valid, so is `G φ`. -/
theorem Valid.always (h : Valid φ) : Valid φ.always :=
  valid_iff.mpr fun σ _ => holds_always.mpr fun k _ => valid_iff.mp h σ k

/-- A valid formula stays valid at the next position. -/
theorem Valid.next (h : Valid φ) : Valid φ.next :=
  valid_iff.mpr fun σ i => valid_iff.mp h σ (i + 1)

end LinearTemporalLogic
