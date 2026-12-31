/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearTemporalLogic.Formula
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Tauto

/-!
# Ultimately periodic traces

A lasso is a finite list of letters, the stem, followed by a nonempty list of letters, the loop,
which is repeated for ever. The traces of this form are exactly the ultimately periodic traces with
finite letters. This file gives a decision procedure for truth on them and proves it correct, so
that `decide` settles whether a given formula holds.

The procedure labels the finitely many positions of the lasso with the truth value of every
subformula, from the inside out. For "until" it looks ahead as many steps as the lasso has
positions, which is enough.

This decides truth on one given trace. It does not decide satisfiability or validity.

## Main definitions

* `LinearTemporalLogic.Lasso`: a stem and a nonempty loop.
* `LinearTemporalLogic.Lasso.trace`: the trace `stem · loop · loop · …`.
* `LinearTemporalLogic.Lasso.eval`: the decision procedure.

## Main statements

* `LinearTemporalLogic.Lasso.eval_eq_true_iff`: the procedure is correct.
* `LinearTemporalLogic.Lasso.decidableHolds`: the resulting `Decidable` instance.
* `LinearTemporalLogic.exists_lasso_iff`: which traces are given by a lasso.

## References

* A. P. Sistla and E. M. Clarke, *The complexity of propositional linear temporal logics*, Journal
  of the ACM 32, 1985
-/

@[expose] public section

namespace LinearTemporalLogic

/-- A finite description of an ultimately periodic trace. -/
structure Lasso (Atom : Type*) where
  /-- The letters before the loop. -/
  stem : List (Finset Atom)
  /-- The letters that are repeated for ever. -/
  loop : List (Finset Atom)
  /-- The loop is not empty. -/
  loop_ne_nil : loop ≠ []

namespace Lasso

variable {Atom : Type*} (L : Lasso Atom)

/-- The number of positions of the lasso. -/
def length : ℕ := L.stem.length + L.loop.length

/-- The position of the lasso that is read at time `n`. -/
def fold (n : ℕ) : ℕ :=
  if n < L.stem.length then n else L.stem.length + (n - L.stem.length) % L.loop.length

/-- The trace `stem · loop · loop · …`. -/
def trace : Trace Atom := fun n => ((L.stem ++ L.loop).getD (L.fold n) ∅ : Finset Atom)

theorem loop_length_pos : 0 < L.loop.length := List.length_pos_iff.mpr L.loop_ne_nil

theorem fold_lt (n : ℕ) : L.fold n < L.length := by
  have := Nat.mod_lt (n - L.stem.length) L.loop_length_pos
  unfold fold length
  split <;> omega

theorem fold_of_lt {n : ℕ} (h : n < L.length) : L.fold n = n := by
  unfold fold
  unfold length at h
  split
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- After the stem, the position that is read repeats with the length of the loop. -/
theorem fold_add_loop {n : ℕ} (h : L.stem.length ≤ n) :
    L.fold (n + L.loop.length) = L.fold n := by
  unfold fold
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_add_comm h, Nat.add_mod_right]

/-- From the end of the stem on, the trace is periodic. -/
theorem trace_add_loop {n : ℕ} (h : L.stem.length ≤ n) :
    L.trace (n + L.loop.length) = L.trace n := by
  rw [trace, trace, fold_add_loop L h]

/-- From the end of the stem on, truth is periodic. -/
theorem holds_add_loop {n : ℕ} (h : L.stem.length ≤ n) (φ : Formula Atom) :
    Holds L.trace (n + L.loop.length) φ ↔ Holds L.trace n φ := by
  rw [← suffix_mem_language, ← suffix_mem_language]
  have : suffix L.trace (n + L.loop.length) = suffix L.trace n := funext fun k => by
    rw [suffix_apply, suffix_apply, Nat.add_right_comm, L.trace_add_loop (by omega)]
  rw [this]

/-- Truth at a time is truth at the position of the lasso that is read then. -/
theorem holds_fold (n : ℕ) (φ : Formula Atom) :
    Holds L.trace (L.fold n) φ ↔ Holds L.trace n φ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < L.length
    · rw [L.fold_of_lt h]
    · have hpos := L.loop_length_pos
      unfold length at h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show L.loop.length ≤ n by omega)
      rw [L.fold_add_loop (by omega), L.holds_add_loop (by omega)]
      exact ih m (by omega)

/-- If `φ U ψ` holds, `ψ` is reached in fewer steps than the lasso has
positions. -/
theorem holds_untl_iff_bounded (i : ℕ) (φ ψ : Formula Atom) :
    Holds L.trace i (.untl φ ψ) ↔
      ∃ d < L.length, Holds L.trace (i + d) ψ ∧ ∀ e < d, Holds L.trace (i + e) φ := by
  constructor
  · rintro ⟨k, hik, hk, h⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
    have hpos := L.loop_length_pos
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hd : d < L.length
      · exact ⟨d, hd, hk, fun e he => h _ (by omega) (by omega)⟩
      · unfold length at hd
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show L.loop.length ≤ d by omega)
        rw [← Nat.add_assoc] at hk
        exact ih c (by omega) (by omega) ((L.holds_add_loop (by omega) ψ).mp hk)
          fun j hj hj' => h j hj (by omega)
  · rintro ⟨d, -, hd, h⟩
    refine ⟨i + d, by omega, hd, fun j hj hj' => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact h e (by omega)

/-- The table entry for time `n`. -/
def lookup (t : List Bool) (n : ℕ) : Bool := t.getD (L.fold n) false

variable [DecidableEq Atom]

/-- The truth values of a formula at the positions of the lasso. -/
def table : Formula Atom → List Bool
  | .atom a => (List.range L.length).map fun i => decide (a ∈ (L.stem ++ L.loop).getD i ∅)
  | .falsum => (List.range L.length).map fun _ => false
  | .imp φ ψ =>
    let s := table φ
    let t := table ψ
    (List.range L.length).map fun i => !L.lookup s i || L.lookup t i
  | .next φ =>
    let s := table φ
    (List.range L.length).map fun i => L.lookup s (i + 1)
  | .untl φ ψ =>
    let s := table φ
    let t := table ψ
    (List.range L.length).map fun i => (List.range L.length).any fun d =>
      L.lookup t (i + d) && (List.range d).all fun e => L.lookup s (i + e)

omit [DecidableEq Atom] in
theorem lookup_map (f : ℕ → Bool) (n : ℕ) :
    L.lookup ((List.range L.length).map f) n = f (L.fold n) := by
  simp [lookup, List.getD_eq_getElem?_getD, L.fold_lt n]

/-- The tables contain the truth values. -/
theorem lookup_table (φ : Formula Atom) (n : ℕ) :
    L.lookup (L.table φ) n = true ↔ Holds L.trace n φ := by
  induction φ generalizing n with
  | atom a => simp [table, lookup_map, trace]
  | falsum => rw [table, lookup_map]; simp
  | imp φ ψ ihφ ihψ =>
    simp only [table, lookup_map, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ihφ, ihψ,
      holds_fold, holds_imp]
    tauto
  | next φ ih =>
    rw [table, lookup_map, ih, ← holds_next, holds_fold]
  | untl φ ψ ihφ ihψ =>
    rw [← L.holds_fold n, L.holds_untl_iff_bounded]
    simp only [table, lookup_map, List.any_eq_true, List.all_eq_true, List.mem_range,
      Bool.and_eq_true, ihφ, ihψ]

/-- The decision procedure: is the formula true at time `n`? -/
def eval (n : ℕ) (φ : Formula Atom) : Bool := L.lookup (L.table φ) n

/-- The decision procedure is correct. -/
theorem eval_eq_true_iff (n : ℕ) (φ : Formula Atom) :
    L.eval n φ = true ↔ Holds L.trace n φ :=
  L.lookup_table φ n

/-- Truth on an ultimately periodic trace is decidable. -/
instance decidableHolds (n : ℕ) (φ : Formula Atom) : Decidable (Holds L.trace n φ) :=
  decidable_of_iff _ (L.eval_eq_true_iff n φ)

instance decidableMemLanguage (φ : Formula Atom) : Decidable (L.trace ∈ language φ) :=
  L.decidableHolds 0 φ

end Lasso

/-- A trace is given by a lasso if and only if its letters are finite and it is periodic from some
position on. -/
theorem exists_lasso_iff {Atom : Type*} {σ : Trace Atom} :
    (∃ L : Lasso Atom, L.trace = σ) ↔
      (∀ n, (σ n).Finite) ∧ ∃ m p, 0 < p ∧ ∀ n, m ≤ n → σ (n + p) = σ n := by
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨fun n => Finset.finite_toSet _, _, _, L.loop_length_pos, fun n => L.trace_add_loop⟩
  · rintro ⟨hfin, m, p, hp, hper⟩
    let w : ℕ → Finset Atom := fun n => (hfin n).toFinset
    let L : Lasso Atom := ⟨(List.range m).map w, (List.range p).map fun k => w (m + k), by
      simp [Nat.pos_iff_ne_zero.mp hp]⟩
    have hs : L.stem.length = m := by simp [L]
    have hl : L.loop.length = p := by simp [L]
    have hσ : ∀ n, σ (L.fold n) = σ n := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases h : n < L.length
        · rw [L.fold_of_lt h]
        · unfold Lasso.length at h
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show L.loop.length ≤ n by omega)
          rw [L.fold_add_loop (by omega), hl, hper k (by omega)]
          exact ih k (by omega)
    refine ⟨L, funext fun n => ?_⟩
    rw [← hσ n]
    have hlt := L.fold_lt n
    unfold Lasso.length at hlt
    have : (L.stem ++ L.loop).getD (L.fold n) ∅ = w (L.fold n) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append]
      split
      · next h => simp [L, show L.fold n < m by omega]
      · next h =>
        have h₁ : L.fold n - m < p := by omega
        have h₂ : m + (L.fold n - m) = L.fold n := by omega
        rw [hs]
        simp [L, h₁, h₂]
    rw [Lasso.trace, this]
    simp [w]

end LinearTemporalLogic
