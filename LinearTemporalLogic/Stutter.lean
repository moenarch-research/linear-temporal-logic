/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearTemporalLogic.Formula
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.ByContra

/-!
# Stuttering

Two sequences are stutter equivalent when they can be cut into finite nonempty blocks such that
corresponding blocks repeat the same letter. Repeating a state or removing a repetition does not
lead out of an equivalence class, but an infinite repetition stays infinite.

Formulas without "next" cannot distinguish stutter equivalent traces. Lamport proposed this as the
reason to leave "next" out of specifications. The converse, that every stutter invariant formula is
equivalent to one without "next" (Peled and Wilke 1997), is not proved here.

## Main definitions

* `LinearTemporalLogic.StutterEquiv`: stutter equivalence of sequences over any alphabet.
* `LinearTemporalLogic.destutter`: the canonical representative of a class, without finite
  repetitions.
* `LinearTemporalLogic.Formula.NextFree`: the formulas without "next".

## Main statements

* `LinearTemporalLogic.stutterEquiv_iff_destutter_eq`: two sequences are stutter equivalent if and
  only if they have the same canonical representative. So stutter equivalence is an equivalence
  relation.
* `LinearTemporalLogic.StutterEquiv.mem_language_iff`: stutter invariance of next-free formulas.
* `LinearTemporalLogic.not_exists_nextFree_equivalent_next`: `X a` is not equivalent to any
  next-free formula.

## References

* L. Lamport, *What good is temporal logic?*, IFIP 1983
* D. Peled and T. Wilke, *Stutter-invariant temporal properties are expressible without the
  next-time operator*, Information Processing Letters 63, 1997
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, chapter 7
-/

@[expose] public section

namespace LinearTemporalLogic

variable {α : Type*}

/-- `σ` and `τ` are stutter equivalent: both can be cut into nonempty finite blocks, the `n`-th
ones beginning at `f n` and at `g n`, such that `σ` on its `n`-th block and `τ` on its `n`-th block
have one and the same constant value. -/
def StutterEquiv (σ τ : ℕ → α) : Prop :=
  ∃ f g : ℕ → ℕ, StrictMono f ∧ StrictMono g ∧ f 0 = 0 ∧ g 0 = 0 ∧
    ∀ n k l, f n ≤ k → k < f (n + 1) → g n ≤ l → l < g (n + 1) → σ k = τ l

variable {σ τ υ : ℕ → α}

/-- Every position lies in a block. -/
theorem exists_block {f : ℕ → ℕ} (hf : StrictMono f) (h0 : f 0 = 0) (k : ℕ) :
    ∃ n, f n ≤ k ∧ k < f (n + 1) := by
  classical
  have h : ∃ n, k < f (n + 1) := ⟨k, hf.le_apply (x := k + 1)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases hn : Nat.find h with _ | n
  · omega
  · exact not_lt.mp (Nat.find_min h (m := n) (by omega))

/-! ### The canonical representative -/

open Classical in
/-- The first position after `i` with another letter than at `i`, or `i + 1` if there is none. -/
noncomputable def nextChange (σ : ℕ → α) (i : ℕ) : ℕ :=
  if h : ∃ j, i < j ∧ σ j ≠ σ i then Nat.find h else i + 1

theorem lt_nextChange (σ : ℕ → α) (i : ℕ) : i < nextChange σ i := by
  classical
  unfold nextChange
  split
  · next h => exact (Nat.find_spec h).1
  · exact i.lt_succ_self

theorem eq_of_lt_nextChange {i k : ℕ} (hik : i ≤ k) (hk : k < nextChange σ i) : σ k = σ i := by
  classical
  by_contra hne
  have hlt : i < k := lt_of_le_of_ne hik (by rintro rfl; exact hne rfl)
  have h : ∃ j, i < j ∧ σ j ≠ σ i := ⟨k, hlt, hne⟩
  rw [nextChange, dite_eq_left h] at hk
  exact Nat.find_min h hk ⟨hlt, hne⟩

/-- The next change after `i` is at `j`, if the letter at `j` is different and all letters from `i`
until then are the same. -/
theorem nextChange_eq {i j : ℕ} (hij : i < j) (hj : σ j ≠ σ i)
    (h : ∀ k, i ≤ k → k < j → σ k = σ i) : nextChange σ i = j := by
  apply le_antisymm
  · by_contra! hlt
    exact hj (eq_of_lt_nextChange hij.le hlt)
  · classical
    have hex : ∃ j, i < j ∧ σ j ≠ σ i := ⟨j, hij, hj⟩
    rw [nextChange, dite_eq_left hex]
    by_contra! hlt
    exact (Nat.find_spec hex).2 (h _ (Nat.find_spec hex).1.le hlt)

/-- The positions that remain when finite repetitions are removed. -/
noncomputable def changePos (σ : ℕ → α) (n : ℕ) : ℕ := (nextChange σ)^[n] 0

theorem changePos_succ (σ : ℕ → α) (n : ℕ) :
    changePos σ (n + 1) = nextChange σ (changePos σ n) :=
  Function.iterate_succ_apply' ..

theorem strictMono_changePos (σ : ℕ → α) : StrictMono (changePos σ) :=
  strictMono_nat_of_lt_succ fun n => by rw [changePos_succ]; exact lt_nextChange σ _

/-- `σ` without finite repetitions. If `σ` is eventually constant, the last letter is repeated for
ever. -/
noncomputable def destutter (σ : ℕ → α) (n : ℕ) : α := σ (changePos σ n)

/-- The positions of `σ` and `τ` at which the canonical representatives read their `n`-th letters
either begin blocks with the same number, or both sequences are constant from there on. -/
theorem changePos_aligned {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0)
    (h : ∀ n k l, f n ≤ k → k < f (n + 1) → g n ≤ l → l < g (n + 1) → σ k = τ l) (n : ℕ) :
    (∃ m, changePos σ n = f m ∧ changePos τ n = g m) ∨
      ∃ x, (∀ k, changePos σ n ≤ k → σ k = x) ∧ ∀ l, changePos τ n ≤ l → τ l = x := by
  classical
  have hfg (m : ℕ) : σ (f m) = τ (g m) :=
    h m _ _ le_rfl (hf m.lt_succ_self) le_rfl (hg m.lt_succ_self)
  have hσ {m k : ℕ} (h₁ : f m ≤ k) (h₂ : k < f (m + 1)) : σ k = σ (f m) :=
    (h m k _ h₁ h₂ le_rfl (hg m.lt_succ_self)).trans (hfg m).symm
  have hτ {m l : ℕ} (h₁ : g m ≤ l) (h₂ : l < g (m + 1)) : τ l = σ (f m) :=
    (h m _ l le_rfl (hf m.lt_succ_self) h₁ h₂).symm
  induction n with
  | zero => exact .inl ⟨0, hf0.symm, hg0.symm⟩
  | succ n ih =>
    rw [changePos_succ, changePos_succ]
    rcases ih with ⟨m, hm, hm'⟩ | ⟨x, hx, hx'⟩
    · rw [hm, hm']
      by_cases hch : ∃ m', m < m' ∧ σ (f m') ≠ σ (f m)
      · -- the next change is at the beginning of the first later block with another letter
        have hlt := (Nat.find_spec hch).1
        have hne := (Nat.find_spec hch).2
        have hsame : ∀ j, m ≤ j → j < Nat.find hch → σ (f j) = σ (f m) := fun j hj hj' => by
          rcases hj.eq_or_lt with rfl | hj
          · rfl
          · by_contra hc
            exact Nat.find_min hch hj' ⟨hj, hc⟩
        refine .inl ⟨Nat.find hch, nextChange_eq (hf hlt) hne fun k hk hk' => ?_,
          nextChange_eq (hg hlt) (by rwa [← hfg, ← hfg]) fun l hl hl' => ?_⟩
        · obtain ⟨j, hj, hj'⟩ := exists_block hf hf0 k
          have h₁ : m < j + 1 := hf.lt_iff_lt.mp (hk.trans_lt hj')
          have h₂ : j < Nat.find hch := hf.lt_iff_lt.mp (hj.trans_lt hk')
          rw [hσ hj hj', hsame j (by omega) h₂]
        · obtain ⟨j, hj, hj'⟩ := exists_block hg hg0 l
          have h₁ : m < j + 1 := hg.lt_iff_lt.mp (hl.trans_lt hj')
          have h₂ : j < Nat.find hch := hg.lt_iff_lt.mp (hj.trans_lt hl')
          rw [hτ hj hj', hsame j (by omega) h₂, hfg]
      · have hsame : ∀ j, m ≤ j → σ (f j) = σ (f m) := fun j hj => by
          rcases hj.eq_or_lt with rfl | hj
          · rfl
          · by_contra hc
            exact hch ⟨j, hj, hc⟩
        refine .inr ⟨σ (f m), fun k hk => ?_, fun l hl => ?_⟩
        · have hk := (lt_nextChange σ (f m)).le.trans hk
          obtain ⟨j, hj, hj'⟩ := exists_block hf hf0 k
          have : m < j + 1 := hf.lt_iff_lt.mp (hk.trans_lt hj')
          rw [hσ hj hj', hsame j (by omega)]
        · have hl := (lt_nextChange τ (g m)).le.trans hl
          obtain ⟨j, hj, hj'⟩ := exists_block hg hg0 l
          have : m < j + 1 := hg.lt_iff_lt.mp (hl.trans_lt hj')
          rw [hτ hj hj', hsame j (by omega)]
    · exact .inr ⟨x, fun k hk => hx k ((lt_nextChange σ _).le.trans hk),
        fun l hl => hx' l ((lt_nextChange τ _).le.trans hl)⟩

/-- Stutter equivalent sequences are the ones that agree when finite repetitions are removed. -/
theorem stutterEquiv_iff_destutter_eq : StutterEquiv σ τ ↔ destutter σ = destutter τ := by
  constructor
  · rintro ⟨f, g, hf, hg, hf0, hg0, h⟩
    funext n
    rcases changePos_aligned hf hg hf0 hg0 h n with ⟨m, hm, hm'⟩ | ⟨x, hx, hx'⟩
    · rw [destutter, destutter, hm, hm']
      exact h m _ _ le_rfl (hf m.lt_succ_self) le_rfl (hg m.lt_succ_self)
    · exact (hx _ le_rfl).trans (hx' _ le_rfl).symm
  · refine fun h => ⟨changePos σ, changePos τ, strictMono_changePos σ, strictMono_changePos τ,
      rfl, rfl, fun n k l hk hk' hl hl' => ?_⟩
    rw [changePos_succ] at hk' hl'
    rw [eq_of_lt_nextChange hk hk', eq_of_lt_nextChange hl hl']
    exact congrFun h n

/-- Stutter equivalence is reflexive. -/
theorem StutterEquiv.refl (σ : ℕ → α) : StutterEquiv σ σ :=
  stutterEquiv_iff_destutter_eq.mpr rfl

/-- Stutter equivalence is symmetric. -/
theorem StutterEquiv.symm (h : StutterEquiv σ τ) : StutterEquiv τ σ :=
  stutterEquiv_iff_destutter_eq.mpr (stutterEquiv_iff_destutter_eq.mp h).symm

/-- Stutter equivalence is transitive. -/
theorem StutterEquiv.trans (h : StutterEquiv σ τ) (h' : StutterEquiv τ υ) : StutterEquiv σ υ :=
  stutterEquiv_iff_destutter_eq.mpr
    ((stutterEquiv_iff_destutter_eq.mp h).trans (stutterEquiv_iff_destutter_eq.mp h'))

/-- Stutter equivalence is an equivalence relation. -/
theorem stutterEquiv_equivalence : Equivalence (StutterEquiv (α := α)) :=
  ⟨.refl, .symm, .trans⟩

/-- Repeating the letter at position `n` once gives a stutter equivalent sequence. -/
theorem stutterEquiv_repeat (σ : ℕ → α) (n : ℕ) :
    StutterEquiv σ fun k => if k ≤ n then σ k else σ (k - 1) := by
  refine ⟨id, fun k => if k ≤ n then k else k + 1, strictMono_id, ?_, rfl, by simp, ?_⟩
  · intro a b hab
    dsimp only
    split <;> split <;> omega
  · intro m k l hk hk' hl hl'
    obtain rfl : k = m := le_antisymm (Nat.lt_succ_iff.mp hk') hk
    dsimp only at hl hl' ⊢
    split at hl <;> split at hl' <;> split <;> first | omega | (congr 1; omega)

/-! ### Formulas without "next" -/

/-- The formula does not contain "next". -/
def Formula.NextFree {Atom : Type*} : Formula Atom → Prop
  | .atom _ => True
  | .falsum => True
  | .imp φ ψ => φ.NextFree ∧ ψ.NextFree
  | .next _ => False
  | .untl φ ψ => φ.NextFree ∧ ψ.NextFree

variable {Atom : Type*} {φ : Formula Atom}

/-- Whether a formula is next-free can be computed. -/
instance Formula.decidableNextFree : (φ : Formula Atom) → Decidable φ.NextFree
  | .atom _ => .isTrue trivial
  | .falsum => .isTrue trivial
  | .imp φ ψ => @instDecidableAnd _ _ φ.decidableNextFree ψ.decidableNextFree
  | .next _ => .isFalse id
  | .untl φ ψ => @instDecidableAnd _ _ φ.decidableNextFree ψ.decidableNextFree

/-- A next-free formula has the same truth value throughout corresponding blocks. -/
theorem Formula.NextFree.holds_iff_of_blocks (hφ : φ.NextFree) {σ τ : Trace Atom} {f g : ℕ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (h : ∀ n k l, f n ≤ k → k < f (n + 1) → g n ≤ l → l < g (n + 1) → σ k = τ l)
    {n k l : ℕ} (hk : f n ≤ k) (hk' : k < f (n + 1)) (hl : g n ≤ l) (hl' : l < g (n + 1)) :
    Holds σ k φ ↔ Holds τ l φ := by
  induction φ generalizing σ τ f g n k l with
  | atom a => rw [holds_atom, holds_atom, h n k l hk hk' hl hl']
  | falsum => rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ hφ.1 hf hg hf0 hg0 h hk hk' hl hl')
      (ihψ hφ.2 hf hg hf0 hg0 h hk hk' hl hl')
  | next => exact hφ.elim
  | untl φ ψ ihφ ihψ =>
    -- by symmetry one direction suffices
    have key : ∀ {σ τ : Trace Atom} {f g : ℕ → ℕ}, StrictMono f → StrictMono g → f 0 = 0 →
        g 0 = 0 →
        (∀ n k l, f n ≤ k → k < f (n + 1) → g n ≤ l → l < g (n + 1) → σ k = τ l) →
        ∀ {n k l : ℕ}, f n ≤ k → k < f (n + 1) → g n ≤ l → l < g (n + 1) →
        Holds σ k (.untl φ ψ) → Holds τ l (.untl φ ψ) := by
      rintro σ τ f g hf hg hf0 hg0 h n k l hk hk' hl hl' ⟨k₁, hkk₁, hψ, hbefore⟩
      obtain ⟨m, hm, hm'⟩ := exists_block hf hf0 k₁
      have hnm : n < m + 1 := hf.lt_iff_lt.mp (hk.trans_lt (hkk₁.trans_lt hm'))
      refine ⟨max l (g m), le_max_left .., ?_, fun j hj hj' => ?_⟩
      · refine (ihψ hφ.2 hf hg hf0 hg0 h hm hm' (le_max_right ..) (max_lt ?_ ?_)).mp hψ
        · exact hl'.trans_le (hg.monotone hnm)
        · exact hg m.lt_succ_self
      · obtain ⟨i, hi, hi'⟩ := exists_block hg hg0 j
        have hjm : j < g m := (lt_max_iff.mp hj').resolve_left (not_lt.mpr hj)
        have him : i < m := hg.lt_iff_lt.mp (hi.trans_lt hjm)
        have hni : n < i + 1 := hg.lt_iff_lt.mp ((hl.trans hj).trans_lt hi')
        have hfi : f (i + 1) ≤ f m := hf.monotone him
        refine (ihφ hφ.1 hf hg hf0 hg0 h (le_max_right k (f i)) (max_lt ?_ (hf i.lt_succ_self))
          hi hi').mp (hbefore _ (le_max_left ..) (max_lt ?_ ?_))
        · exact hk'.trans_le (hf.monotone hni)
        · exact (hk'.trans_le (hf.monotone hni)).trans_le (hfi.trans hm)
        · exact (hf i.lt_succ_self).trans_le (hfi.trans hm)
    exact ⟨key hf hg hf0 hg0 h hk hk' hl hl',
      key hg hf hg0 hf0 (fun n k l a b c d => (h n l k c d a b).symm) hl hl' hk hk'⟩

/-- Lamport: a formula without "next" cannot tell stutter equivalent traces apart. -/
theorem StutterEquiv.mem_language_iff {σ τ : Trace Atom} (h : StutterEquiv σ τ)
    (hφ : φ.NextFree) : σ ∈ language φ ↔ τ ∈ language φ := by
  obtain ⟨f, g, hf, hg, hf0, hg0, h⟩ := h
  have h₁ : 0 < f (0 + 1) := by simpa [hf0] using hf Nat.zero_lt_one
  have h₂ : 0 < g (0 + 1) := by simpa [hg0] using hg Nat.zero_lt_one
  exact hφ.holds_iff_of_blocks hf hg hf0 hg0 h hf0.le h₁ hg0.le h₂

/-- "Next" is not definable from the other operators: no next-free formula is equivalent to
`X a`. -/
theorem not_exists_nextFree_equivalent_next (a : Atom) :
    ¬ ∃ φ : Formula Atom, φ.NextFree ∧ Equivalent φ (.next (.atom a)) := by
  rintro ⟨φ, hφ, h⟩
  let σ : Trace Atom := fun k => {_b | 1 ≤ k}
  have key := (stutterEquiv_repeat σ 0).mem_language_iff hφ
  rw [h] at key
  have : a ∈ σ 0 := key.mp (show 1 ≤ 1 from le_rfl)
  exact absurd (show 1 ≤ 0 from this) (by omega)

end LinearTemporalLogic
