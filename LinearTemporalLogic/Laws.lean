/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearTemporalLogic.Formula
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Laws of linear temporal logic

The dualities, the expansion laws, the absorption and distribution laws, and the relation between
`F G` and `G F`.

The expansion law `φ U ψ ≡ ψ ∨ (φ ∧ X (φ U ψ))` does not determine "until": "weak until" satisfies
the same equation. "Until" is the least solution and "weak until" the greatest one. Likewise
"release" is the greatest solution of its own expansion law. These facts are proved for the sets of
positions at which the formulas are true, with Mathlib's `OrderHom.lfp` and `OrderHom.gfp`, and for
entailment between formulas.

## Main statements

* `LinearTemporalLogic.truthSet_untl`, `LinearTemporalLogic.truthSet_weakUntil`,
  `LinearTemporalLogic.truthSet_release`: the fixed point characterisations.
* `LinearTemporalLogic.untl_entails_of_expansion`,
  `LinearTemporalLogic.entails_release_of_expansion`: the same inside the logic.
* `LinearTemporalLogic.eventually_always_entails_always_eventually`: `F G φ` entails `G F φ`.

## References

* C. Baier and J.-P. Katoen, *Principles of Model Checking*, 2008, section 5.1
-/

@[expose] public section

namespace LinearTemporalLogic

open Formula

variable {Atom : Type*} (φ ψ χ : Formula Atom)

/-! ### Dualities -/

/-- `X` is its own dual: there is exactly one next position. -/
theorem neg_next : Equivalent (neg (.next φ)) (.next φ.neg) := rfl

/-- `¬F φ` is equivalent to `G ¬φ`. -/
theorem neg_eventually : Equivalent φ.eventually.neg φ.neg.always := by
  simp [equivalent_iff]

/-- `¬G φ` is equivalent to `F ¬φ`. -/
theorem neg_always : Equivalent φ.always.neg φ.neg.eventually := by
  simp [equivalent_iff]

/-- `¬(φ U ψ)` is equivalent to `¬φ R ¬ψ`. -/
theorem neg_untl : Equivalent (neg (.untl φ ψ)) (φ.neg.release ψ.neg) := by
  simp [equivalent_iff, release, holds_untl]

/-- `¬(φ R ψ)` is equivalent to `¬φ U ¬ψ`. -/
theorem neg_release : Equivalent (φ.release ψ).neg (.untl φ.neg ψ.neg) := by
  simp [equivalent_iff, release]

/-- `¬(φ U ψ)` in terms of "weak until". -/
theorem neg_untl_weakUntil :
    Equivalent (neg (.untl φ ψ)) ((φ.conj ψ.neg).weakUntil (φ.neg.conj ψ.neg)) := by
  classical
  refine equivalent_iff.mpr fun σ i => ?_
  rw [holds_neg, holds_weakUntil]
  constructor
  · intro h
    by_cases hall : ∀ k, i ≤ k → Holds σ k (φ.conj ψ.neg)
    · exact .inr hall
    · simp only [not_forall] at hall
      obtain ⟨hk, hnot⟩ := Nat.find_spec hall
      have hbefore : ∀ j, i ≤ j → j < Nat.find hall → Holds σ j (φ.conj ψ.neg) :=
        fun j hij hj => by simpa [hij] using Nat.find_min hall hj
      have hψ : ¬ Holds σ (Nat.find hall) ψ := fun hψ =>
        h ⟨_, hk, hψ, fun j hij hj => (holds_conj.mp (hbefore j hij hj)).1⟩
      exact .inl ⟨_, hk, by simp_all, hbefore⟩
  · rintro (⟨k, hk, hkk, hbefore⟩ | hall) ⟨l, hl, hψ, hl'⟩
    · rcases lt_trichotomy l k with hlt | rfl | hlt
      · exact (holds_conj.mp (hbefore l hl hlt)).2 hψ
      · exact (holds_conj.mp hkk).2 hψ
      · exact (holds_conj.mp hkk).1 (hl' k hk hlt)
    · exact (holds_conj.mp (hall l hl)).2 hψ

/-! ### Expansion laws -/

/-- The expansion law of "until" at a position: `ψ` holds now, or `φ` holds now and `φ U ψ` at the
next position. -/
theorem holds_untl_iff_expansion {σ : Trace Atom} {i : ℕ} :
    Holds σ i (.untl φ ψ) ↔ Holds σ i ψ ∨ Holds σ i φ ∧ Holds σ (i + 1) (.untl φ ψ) := by
  constructor
  · rintro ⟨k, hik, hk, h⟩
    rcases hik.eq_or_lt with rfl | hlt
    · exact .inl hk
    · exact .inr ⟨h i le_rfl hlt, k, hlt, hk, fun j hj => h j (by omega)⟩
  · rintro (h | ⟨hi, k, hik, hk, h⟩)
    · exact ⟨i, le_rfl, h, fun j hij hji => by omega⟩
    · refine ⟨k, by omega, hk, fun j hij hjk => ?_⟩
      rcases hij.eq_or_lt with rfl | hlt
      · exact hi
      · exact h j hlt hjk

/-- `φ U ψ ≡ ψ ∨ (φ ∧ X (φ U ψ))`. -/
theorem untl_expansion : Equivalent (.untl φ ψ) (ψ.disj (φ.conj (.next (.untl φ ψ)))) :=
  equivalent_iff.mpr fun σ i => by
    rw [holds_disj, holds_conj, holds_next]; exact holds_untl_iff_expansion φ ψ

/-- `φ R ψ ≡ ψ ∧ (φ ∨ X (φ R ψ))`. -/
theorem release_expansion :
    Equivalent (φ.release ψ) (ψ.conj (φ.disj (.next (φ.release ψ)))) :=
  equivalent_iff.mpr fun σ i => by
    simp only [release, holds_neg, holds_conj, holds_disj, holds_next]
    rw [holds_untl_iff_expansion]
    simp only [holds_neg]
    tauto

/-- `φ W ψ ≡ ψ ∨ (φ ∧ X (φ W ψ))`, the same equation as for "until". -/
theorem weakUntil_expansion :
    Equivalent (φ.weakUntil ψ) (ψ.disj (φ.conj (.next (φ.weakUntil ψ)))) :=
  equivalent_iff.mpr fun σ i => by
    have : (∀ k, i ≤ k → Holds σ k φ) ↔ Holds σ i φ ∧ ∀ k, i + 1 ≤ k → Holds σ k φ := by
      refine ⟨fun h => ⟨h i le_rfl, fun k hk => h k (by omega)⟩, fun h k hk => ?_⟩
      rcases hk.eq_or_lt with rfl | hlt
      exacts [h.1, h.2 k hlt]
    rw [holds_weakUntil, holds_untl_iff_expansion, this]
    simp only [holds_disj, holds_conj, holds_next, holds_weakUntil]
    tauto

/-- `F φ ≡ φ ∨ X F φ`. -/
theorem eventually_expansion : Equivalent φ.eventually (φ.disj (.next φ.eventually)) :=
  equivalent_iff.mpr fun σ i => by
    have := holds_untl_iff_expansion verum φ (σ := σ) (i := i)
    simpa only [eventually, holds_verum, true_and, holds_disj, holds_next] using this

/-- `G φ ≡ φ ∧ X G φ`. -/
theorem always_expansion : Equivalent φ.always (φ.conj (.next φ.always)) :=
  equivalent_iff.mpr fun σ i => by
    have := equivalent_iff.mp (eventually_expansion φ.neg) σ i
    simp only [always, holds_neg, holds_conj, holds_disj, holds_next] at this ⊢
    tauto

/-! ### Fixed points -/

/-- The positions of `σ` at which `φ` is true. -/
def truthSet (σ : Trace Atom) (φ : Formula Atom) : Set ℕ := {i | Holds σ i φ}

@[simp] theorem mem_truthSet {σ : Trace Atom} {i : ℕ} : i ∈ truthSet σ φ ↔ Holds σ i φ := Iff.rfl

/-- One step of the expansion law of "until": `X ↦ B ∪ (A ∩ {i | i + 1 ∈ X})`. -/
def untilStep (A B : Set ℕ) : Set ℕ →o Set ℕ where
  toFun X := {i | i ∈ B ∨ i ∈ A ∧ i + 1 ∈ X}
  monotone' _ _ h _ := Or.imp_right (And.imp_right (@h _))

/-- One step of the expansion law of "release": `X ↦ B ∩ (A ∪ {i | i + 1 ∈ X})`. -/
def releaseStep (A B : Set ℕ) : Set ℕ →o Set ℕ where
  toFun X := {i | i ∈ B ∧ (i ∈ A ∨ i + 1 ∈ X)}
  monotone' _ _ h _ := And.imp_right (Or.imp_right (@h _))

@[simp] theorem mem_untilStep {A B X : Set ℕ} {i : ℕ} :
    i ∈ untilStep A B X ↔ i ∈ B ∨ i ∈ A ∧ i + 1 ∈ X := Iff.rfl

@[simp] theorem mem_releaseStep {A B X : Set ℕ} {i : ℕ} :
    i ∈ releaseStep A B X ↔ i ∈ B ∧ (i ∈ A ∨ i + 1 ∈ X) := Iff.rfl

variable {φ ψ χ}

/-- What contains `ψ` and is reached from `φ` backwards contains `φ U ψ`. -/
theorem Holds.untl_induction {σ : Trace Atom} {i : ℕ} {S : Set ℕ} (h : Holds σ i (.untl φ ψ))
    (hψ : ∀ k, i ≤ k → Holds σ k ψ → k ∈ S)
    (hφ : ∀ k, i ≤ k → Holds σ k φ → k + 1 ∈ S → k ∈ S) : i ∈ S := by
  obtain ⟨k, hik, hk, h⟩ := h
  exact Nat.decreasingInduction' (motive := (· ∈ S))
    (fun j hjk hij hj => hφ j hij (h j hij hjk) hj) hik (hψ k hik hk)

/-- What implies `ψ` now, or else `φ` now and itself next, implies `φ W ψ`. -/
theorem holds_weakUntil_of_invariant {σ : Trace Atom} {i : ℕ} {S : Set ℕ} (hi : i ∈ S)
    (hS : ∀ k ∈ S, Holds σ k ψ ∨ Holds σ k φ ∧ k + 1 ∈ S) : Holds σ i (φ.weakUntil ψ) := by
  classical
  by_cases h : ∃ k, i ≤ k ∧ Holds σ k ψ
  · have key : ∀ j, i ≤ j → j ≤ Nat.find h → j ∈ S := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => exact fun _ => hi
      | succ j hij ih =>
        intro hj
        exact ((hS j (ih (by omega))).resolve_left
          fun hψ => Nat.find_min h (by omega) ⟨hij, hψ⟩).2
    refine holds_weakUntil.mpr (.inl ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
      fun j hij hj => ?_⟩)
    exact ((hS j (key j hij hj.le)).resolve_left fun hψ => Nat.find_min h hj ⟨hij, hψ⟩).1
  · have hno : ∀ k, i ≤ k → ¬ Holds σ k ψ := fun k hk hψ => h ⟨k, hk, hψ⟩
    have key : ∀ j, i ≤ j → j ∈ S := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => exact hi
      | succ j hij ih => exact ((hS j ih).resolve_left (hno j hij)).2
    exact holds_weakUntil.mpr (.inr fun k hk => ((hS k (key k hk)).resolve_left (hno k hk)).1)

/-- What implies `ψ` now, and `φ` now or itself next, implies `φ R ψ`. -/
theorem holds_release_of_invariant {σ : Trace Atom} {i : ℕ} {S : Set ℕ} (hi : i ∈ S)
    (hS : ∀ k ∈ S, Holds σ k ψ ∧ (Holds σ k φ ∨ k + 1 ∈ S)) : Holds σ i (φ.release ψ) := by
  refine holds_neg.mpr fun h => h.untl_induction (S := Sᶜ) (fun k _ hψ hk => hψ (hS k hk).1)
    (fun k _ hφ hk1 hk => ((hS k hk).2.elim hφ hk1)) hi

variable (φ ψ)

/-- "Until" is the least solution of its expansion law. -/
theorem truthSet_untl (σ : Trace Atom) :
    truthSet σ (.untl φ ψ) = (untilStep (truthSet σ φ) (truthSet σ ψ)).lfp := by
  refine Set.Subset.antisymm (fun i hi => ?_) (OrderHom.lfp_le _ fun i hi => ?_)
  · refine Holds.untl_induction hi (fun k _ hψ => ?_) (fun k _ hφ hk => ?_) <;>
      rw [← OrderHom.map_lfp]
    exacts [.inl hψ, .inr ⟨hφ, hk⟩]
  · exact (holds_untl_iff_expansion φ ψ).mpr hi

/-- "Weak until" is the greatest solution of the expansion law of "until". -/
theorem truthSet_weakUntil (σ : Trace Atom) :
    truthSet σ (φ.weakUntil ψ) = (untilStep (truthSet σ φ) (truthSet σ ψ)).gfp := by
  refine Set.Subset.antisymm (OrderHom.le_gfp _ fun i hi => ?_) (fun i hi => ?_)
  · simpa using (equivalent_iff.mp (weakUntil_expansion φ ψ) σ i).mp hi
  · refine holds_weakUntil_of_invariant hi fun k hk => ?_
    rwa [← OrderHom.map_gfp] at hk

/-- "Release" is the greatest solution of its expansion law. -/
theorem truthSet_release (σ : Trace Atom) :
    truthSet σ (φ.release ψ) = (releaseStep (truthSet σ φ) (truthSet σ ψ)).gfp := by
  refine Set.Subset.antisymm (OrderHom.le_gfp _ fun i hi => ?_) (fun i hi => ?_)
  · simpa using (equivalent_iff.mp (release_expansion φ ψ) σ i).mp hi
  · refine holds_release_of_invariant hi fun k hk => ?_
    rwa [← OrderHom.map_gfp] at hk

variable {φ ψ}

/-- `φ U ψ` entails every `χ` that follows from `ψ ∨ (φ ∧ X χ)`. -/
theorem untl_entails_of_expansion (h : Entails (ψ.disj (φ.conj (.next χ))) χ) :
    Entails (.untl φ ψ) χ :=
  entails_iff.mpr fun σ _ hU => hU.untl_induction (S := truthSet σ χ)
    (fun k _ hψ => entails_iff.mp h σ k (by simp [hψ]))
    (fun k _ hφ hk => entails_iff.mp h σ k (by simp_all))

/-- Every `χ` that entails `ψ ∨ (φ ∧ X χ)` entails `φ W ψ`. -/
theorem entails_weakUntil_of_expansion (h : Entails χ (ψ.disj (φ.conj (.next χ)))) :
    Entails χ (φ.weakUntil ψ) :=
  entails_iff.mpr fun σ _ hχ => holds_weakUntil_of_invariant (S := truthSet σ χ) hχ
    fun k hk => by simpa using entails_iff.mp h σ k hk

/-- Every `χ` that entails `ψ ∧ (φ ∨ X χ)` entails `φ R ψ`. -/
theorem entails_release_of_expansion (h : Entails χ (ψ.conj (φ.disj (.next χ)))) :
    Entails χ (φ.release ψ) :=
  entails_iff.mpr fun σ _ hχ => holds_release_of_invariant (S := truthSet σ χ) hχ
    fun k hk => by simpa using entails_iff.mp h σ k hk

variable (φ ψ)

/-- Induction over time: `φ ∧ G (φ → X φ)` entails `G φ`. -/
theorem always_induction : Entails (φ.conj (always (.imp φ (.next φ)))) φ.always := by
  refine entails_iff.mpr fun σ i h => ?_
  simp only [holds_conj, holds_always, holds_imp, holds_next] at h ⊢
  exact fun k hk => Nat.le_induction h.1 (fun j hj hφ => h.2 j hj hφ) k hk

/-! ### Relations between the operators -/

/-- `φ U ψ ≡ (φ W ψ) ∧ F ψ`: "until" is "weak until" together with an eventuality. -/
theorem untl_equivalent_weakUntil :
    Equivalent (.untl φ ψ) ((φ.weakUntil ψ).conj ψ.eventually) := by
  classical
  refine equivalent_iff.mpr fun σ i => ?_
  rw [holds_conj, holds_weakUntil, holds_eventually]
  constructor
  · exact fun h => ⟨.inl h, h.imp fun k hk => ⟨hk.1, hk.2.1⟩⟩
  · rintro ⟨h | h, k, hik, hk⟩
    · exact h
    · exact ⟨k, hik, hk, fun j hij _ => h j hij⟩

/-- `φ W ψ ≡ ψ R (φ ∨ ψ)`. -/
theorem weakUntil_equivalent_release :
    Equivalent (φ.weakUntil ψ) (ψ.release (φ.disj ψ)) := by
  refine equivalent_iff.mpr fun σ i => ?_
  constructor
  · refine fun h => holds_release_of_invariant (S := truthSet σ (φ.weakUntil ψ)) h fun k hk => ?_
    have := (equivalent_iff.mp (weakUntil_expansion φ ψ) σ k).mp hk
    simp only [holds_disj, holds_conj, holds_next, mem_truthSet] at this ⊢
    tauto
  · refine fun h => holds_weakUntil_of_invariant (S := truthSet σ (ψ.release (φ.disj ψ))) h
      fun k hk => ?_
    have := (equivalent_iff.mp (release_expansion ψ (φ.disj ψ)) σ k).mp hk
    simp only [holds_disj, holds_conj, holds_next, mem_truthSet] at this ⊢
    tauto

/-- `G φ ≡ ⊥ R φ`. -/
theorem always_equivalent_release : Equivalent φ.always (release .falsum φ) :=
  equivalent_iff.mpr fun σ i => by simp [holds_release]

/-! ### Absorption and distribution -/

/-- `F F φ` is equivalent to `F φ`. -/
theorem eventually_eventually : Equivalent φ.eventually.eventually φ.eventually :=
  equivalent_iff.mpr fun σ i => by
    simp only [holds_eventually]
    exact ⟨fun ⟨_, hk, l, hl, h⟩ => ⟨l, hk.trans hl, h⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, k, le_rfl, h⟩⟩

/-- `G G φ` is equivalent to `G φ`. -/
theorem always_always : Equivalent φ.always.always φ.always :=
  equivalent_iff.mpr fun σ i => by
    simp only [holds_always]
    exact ⟨fun h k hk => h k hk k le_rfl, fun h k hk l hl => h l (hk.trans hl)⟩

/-- `φ U (φ U ψ) ≡ φ U ψ`. -/
theorem untl_untl : Equivalent (.untl φ (.untl φ ψ)) (.untl φ ψ) := by
  refine equivalent_iff_entails.mpr ⟨untl_entails_of_expansion ?_, ?_⟩
  · refine entails_iff.mpr fun σ i h => ?_
    simp only [holds_disj, holds_conj, holds_next] at h
    exact h.elim id fun h => (holds_untl_iff_expansion φ ψ).mpr (.inr h)
  · exact entails_iff.mpr fun σ i h => ⟨i, le_rfl, h, fun j _ _ => by omega⟩

/-- "Next" distributes over "until". -/
theorem next_untl : Equivalent (.next (.untl φ ψ)) (.untl (.next φ) (.next ψ)) :=
  equivalent_iff.mpr fun σ i => by
    simp only [holds_next, holds_untl]
    constructor
    · rintro ⟨k, hik, hk, h⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      exact ⟨k, by omega, hk, fun j hj hjk => h (j + 1) (by omega) (by omega)⟩
    · rintro ⟨k, hik, hk, h⟩
      refine ⟨k + 1, by omega, hk, fun j hj hjk => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      exact h j (by omega) (by omega)

/-- `F` distributes over disjunction. -/
theorem eventually_disj : Equivalent (φ.disj ψ).eventually (φ.eventually.disj ψ.eventually) :=
  equivalent_iff.mpr fun σ i => by simp [and_or_left, exists_or]

/-- `G` distributes over conjunction. -/
theorem always_conj : Equivalent (φ.conj ψ).always (φ.always.conj ψ.always) :=
  equivalent_iff.mpr fun σ i => by simp [imp_and, forall_and]

/-- "Until" distributes over a disjunction of its goals. -/
theorem untl_disj : Equivalent (.untl φ (ψ.disj χ)) (disj (.untl φ ψ) (.untl φ χ)) :=
  equivalent_iff.mpr fun σ i => by
    simp only [holds_disj, holds_untl]
    simp only [or_and_right, and_or_left, exists_or]

/-- "Until" distributes over a conjunction of its guards, since time is linear. -/
theorem conj_untl : Equivalent (.untl (φ.conj ψ) χ) (conj (.untl φ χ) (.untl ψ χ)) :=
  equivalent_iff.mpr fun σ i => by
    simp only [holds_conj, holds_untl]
    constructor
    · rintro ⟨k, hik, hk, h⟩
      exact ⟨⟨k, hik, hk, fun j hj hjk => (h j hj hjk).1⟩, k, hik, hk,
        fun j hj hjk => (h j hj hjk).2⟩
    · rintro ⟨⟨k, hik, hk, h⟩, l, hil, hl, h'⟩
      rcases le_total k l with hkl | hlk
      · exact ⟨k, hik, hk, fun j hj hjk => ⟨h j hj hjk, h' j hj (by omega)⟩⟩
      · exact ⟨l, hil, hl, fun j hj hjk => ⟨h j hj (by omega), h' j hj hjk⟩⟩

/-! ### Infinitely often and almost always -/

/-- `G F φ`: `φ` holds at infinitely many positions. -/
theorem holds_always_eventually_iff_infinite {σ : Trace Atom} {i : ℕ} :
    Holds σ i φ.eventually.always ↔ (truthSet σ φ).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  simp only [holds_always, holds_eventually, mem_truthSet]
  constructor
  · intro h a
    obtain ⟨l, hl, hφ⟩ := h (max i (a + 1)) (le_max_left ..)
    exact ⟨l, hφ, by omega⟩
  · intro h k _
    obtain ⟨l, hφ, hl⟩ := h k
    exact ⟨l, hl.le, hφ⟩

/-- `F G φ`: `φ` fails at finitely many positions only. -/
theorem holds_eventually_always_iff_finite {σ : Trace Atom} {i : ℕ} :
    Holds σ i φ.always.eventually ↔ (truthSet σ φ)ᶜ.Finite := by
  have h : (truthSet σ φ)ᶜ = truthSet σ φ.neg := rfl
  rw [h, ← Set.not_infinite, ← holds_always_eventually_iff_infinite φ.neg (i := i)]
  simp

/-- What holds from some time on holds infinitely often. The converse fails; see
`LinearTemporalLogicTest.Sanity`. -/
theorem eventually_always_entails_always_eventually :
    Entails φ.always.eventually φ.eventually.always :=
  entails_iff.mpr fun σ i => by
    simp only [holds_always, holds_eventually]
    exact fun ⟨k, _, h⟩ l _ => ⟨max k l, le_max_right .., h _ (le_max_left ..)⟩

/-- `F G F φ ≡ G F φ`. -/
theorem eventually_always_eventually :
    Equivalent φ.eventually.always.eventually φ.eventually.always :=
  equivalent_iff.mpr fun σ i => by
    rw [holds_eventually]
    simp only [holds_always_eventually_iff_infinite, exists_and_right, and_iff_right_iff_imp]
    exact fun _ => ⟨i, le_rfl⟩

/-- `G F G φ ≡ F G φ`. -/
theorem always_eventually_always :
    Equivalent φ.always.eventually.always φ.always.eventually :=
  equivalent_iff.mpr fun σ i => by
    rw [holds_always]
    simp only [holds_eventually_always_iff_finite]
    exact ⟨fun h => h i le_rfl, fun h _ _ => h⟩

/-- `G F` distributes over disjunction. -/
theorem always_eventually_disj : Equivalent (φ.disj ψ).eventually.always
    (φ.eventually.always.disj ψ.eventually.always) :=
  equivalent_iff.mpr fun σ i => by
    simp only [holds_disj, holds_always_eventually_iff_infinite, ← Set.infinite_union]
    exact iff_of_eq (congrArg _ (Set.ext fun k => holds_disj))

/-- `F G` distributes over conjunction. -/
theorem eventually_always_conj : Equivalent (φ.conj ψ).always.eventually
    (φ.always.eventually.conj ψ.always.eventually) :=
  equivalent_iff.mpr fun σ i => by
    simp only [holds_conj, holds_eventually_always_iff_finite, ← Set.finite_union,
      ← Set.compl_inter]
    exact iff_of_eq (congrArg (fun S : Set ℕ => Sᶜ.Finite) (Set.ext fun k => holds_conj))

end LinearTemporalLogic
