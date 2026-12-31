/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LinearTemporalLogic

/-! The definitions mean what they should: positive and negative instances, and countertraces to
the laws that fail. -/

namespace LinearTemporalLogicTest.Sanity

open LinearTemporalLogic Formula

/-- The atoms `p` and `q` are `0` and `1`. -/
abbrev Atoms := Fin 2

/-- The atom `p`. -/
abbrev p : Formula Atoms := .atom 0

/-- The atom `q`. -/
abbrev q : Formula Atoms := .atom 1

/-- `p` and `q` in turn. -/
def turns : Lasso Atoms := ⟨[], [{0}, {1}], by simp⟩

/-- `p` for ever. -/
def constant : Lasso Atoms := ⟨[], [{0}], by simp⟩

/-- `p` once. -/
def once : Lasso Atoms := ⟨[{0}], [∅], by simp⟩

/-- One countertrace refutes an entailment. -/
theorem not_entails {φ ψ : Formula Atoms} (L : Lasso Atoms)
    (h : L.trace ∈ language φ ∧ L.trace ∉ language ψ) : ¬ Entails φ ψ :=
  fun hφψ => h.2 (hφψ h.1)

/-! ### Truth -/

example : Holds turns.trace 0 p ∧ ¬ Holds turns.trace 1 p := by decide

example : ¬ Valid p := fun h => absurd (h (fun _ => ∅)) (by simp)

example : Valid (disj p p.neg) := fun σ => by simp [Classical.em]

example : Valid (always (disj p p.neg)) := Valid.always fun σ => by simp [Classical.em]

/-- The suffix lemma on a trace whose suffix differs from it. -/
example : suffix turns.trace 1 ∈ language q ∧ turns.trace ∉ language q :=
  ⟨suffix_mem_language.mpr (by decide), by decide⟩

/-! ### What does not follow -/

/-- `G F p` does not entail `F G p`. -/
example : ¬ Entails p.eventually.always p.always.eventually := not_entails turns (by decide)

/-- So the converse of `eventually_always_entails_always_eventually` fails. -/
example : ¬ Equivalent p.eventually.always p.always.eventually := fun h =>
  absurd (h ▸ show turns.trace ∈ language p.eventually.always by decide) (by decide)

/-- `F p` does not entail `G F p`. -/
example : ¬ Entails p.eventually p.eventually.always := not_entails once (by decide)

/-- `F G p` does not entail `G p`. -/
example : ¬ Entails p.always.eventually p.always :=
  not_entails ⟨[∅], [{0}], by simp⟩ (by decide)

/-- `F` does not distribute over conjunction. -/
example : ¬ Entails (conj p.eventually q.eventually) (p.conj q).eventually :=
  not_entails turns (by decide)

/-- `G` does not distribute over disjunction. -/
example : ¬ Entails (p.disj q).always (disj p.always q.always) := not_entails turns (by decide)

/-- `G F` does not distribute over conjunction, unlike `F G`. -/
example : ¬ Entails (conj p.eventually.always q.eventually.always) (p.conj q).eventually.always :=
  not_entails turns (by decide)

/-- `F G` does not distribute over disjunction, unlike `G F`. -/
example : ¬ Entails (p.disj q).always.eventually (disj p.always.eventually q.always.eventually) :=
  not_entails turns (by decide)

/-- "Until" does not distribute over a disjunction of its guards. -/
example : ¬ Entails (.untl (p.disj q) (p.conj q))
    (disj (.untl p (p.conj q)) (.untl q (p.conj q))) :=
  not_entails ⟨[{0}, {1}], [{0, 1}], by simp⟩ (by decide)

/-- "Until" does not distribute over a conjunction of its goals. -/
example : ¬ Entails (conj (.untl p q) (.untl p (.next p))) (.untl p (q.conj (.next p))) :=
  not_entails ⟨[{0}, {0}, {1}], [∅], by simp⟩ (by decide)

/-- "Until" is not associative: `p U (q U r)` does not entail `(p U q) U r`, here with
`r = ¬(p ∨ q)`. -/
example : ¬ Entails (.untl p (.untl q (p.disj q).neg)) (.untl (.untl p q) (p.disj q).neg) :=
  not_entails once (by decide)

/-- "Next" is not idempotent. -/
example : ¬ Entails (.next p) (.next (.next p)) := not_entails ⟨[∅, {0}], [∅], by simp⟩ (by decide)

/-- "Until" promises its goal, "weak until" does not. -/
example : ¬ Entails (p.weakUntil q) (.untl p q) := not_entails constant (by decide)

/-- `F p ∧ G (p → X p)` entails `F G p`, but `p` need not hold at the beginning. -/
example : ¬ Entails (conj p.eventually (always (.imp p (.next p)))) p.always :=
  not_entails ⟨[∅], [{0}], by simp⟩ (by decide)

/-! ### Fixed points -/

/-- The expansion law of "until" has several solutions: on `p` for ever and never `q`, the least
one is empty and the greatest one is everything. -/
example : (untilStep (truthSet constant.trace p) (truthSet constant.trace q)).lfp = ∅ ∧
    (untilStep (truthSet constant.trace p) (truthSet constant.trace q)).gfp = Set.univ := by
  have hp : ∀ k, Holds constant.trace k p := fun k => by
    simpa using holds_always.mp (show Holds constant.trace 0 p.always by decide) k k.zero_le
  have hq : ∀ k, ¬ Holds constant.trace k q := fun k => by
    simpa using holds_always.mp (show Holds constant.trace 0 q.neg.always by decide) k k.zero_le
  rw [← truthSet_untl, ← truthSet_weakUntil]
  constructor
  · exact Set.eq_empty_iff_forall_notMem.mpr fun i ⟨k, _, hk, _⟩ => hq k hk
  · exact Set.eq_univ_iff_forall.mpr fun i => holds_weakUntil.mpr (.inr fun k _ => hp k)

/-- The hypothesis of `untl_entails_of_expansion` is satisfiable by something that is weaker than
"until": `χ = p W q`. -/
example : Entails (.untl p q) (p.weakUntil q) :=
  untl_entails_of_expansion (equivalent_iff_entails.mp (weakUntil_expansion p q)).2

/-- One application of the expansion laws. With the goal `{0, 1, 2, 3}`, the releasing set `{2}` and
the later positions `{5}`, "release" keeps 2 only. "Until" adds what can wait for a later
position. -/
example (i : ℕ) : (i ∈ releaseStep {2} {0, 1, 2, 3} {5} ↔ i = 2) ∧
    (i ∈ releaseStep ∅ {0, 1, 2, 3} {1, 3, 9} ↔ i = 0 ∨ i = 2) ∧
    (i ∈ untilStep {1, 7} {4} {2, 9} ↔ i = 1 ∨ i = 4) := by
  simp only [mem_releaseStep, mem_untilStep, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, false_or]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The two expansion laws are dual, as "release" and "until" are. -/
theorem releaseStep_eq_compl (A B X : Set ℕ) : releaseStep A B X = (untilStep Aᶜ Bᶜ Xᶜ)ᶜ := by
  ext i
  simp only [mem_releaseStep, Set.mem_compl_iff, mem_untilStep]
  tauto

/-- The expansion law of "release" has several solutions as well. "Release" is the greatest one:
with `p` for ever and never released, everything against nothing. -/
example : (releaseStep (truthSet constant.trace q) (truthSet constant.trace p)).lfp = ∅ ∧
    (releaseStep (truthSet constant.trace q) (truthSet constant.trace p)).gfp = Set.univ := by
  have hp : ∀ k, Holds constant.trace k p := fun k => by
    simpa using holds_always.mp (show Holds constant.trace 0 p.always by decide) k k.zero_le
  have hq : ∀ k, ¬ Holds constant.trace k q := fun k => by
    simpa using holds_always.mp (show Holds constant.trace 0 q.neg.always by decide) k k.zero_le
  constructor
  · refine Set.subset_empty_iff.mp (OrderHom.lfp_le _ fun i hi => ?_)
    exact hi.2.elim (fun h => hq i h) id
  · exact Set.univ_subset_iff.mp (OrderHom.le_gfp _ fun i _ => ⟨hp i, .inr trivial⟩)

/-! ### Size -/

/-- The size counts connectives and atoms with repetition. The abbreviations are counted as they are
written out: `p ∧ q` is `(p → (q → ⊥)) → ⊥`. -/
example : (Formula.untl p (.next q)).size = 4 ∧ (Formula.imp p p).size = 3 ∧
    (p.conj q).size = 7 := by decide

/-- In a normal form a negated atom counts once, and so does a conjunction. -/
example : (NNF.conj (.pos 0) (.neg 1) : NNF Atoms).size = 3 ∧
    (NNF.release (.neg 0) (.next .verum) : NNF Atoms).size = 4 := by decide

/-! ### Stuttering -/

/-- "Next" is needed for the difference: these stutter equivalent traces disagree on `X q`. -/
example : ∃ σ τ : Trace Atoms, StutterEquiv σ τ ∧ σ ∈ language (.next q) ∧ τ ∉ language (.next q) :=
  ⟨turns.trace, _, stutterEquiv_repeat turns.trace 0, by decide, by
    simpa using show ¬ Holds turns.trace 0 q by decide⟩

/-- An infinite repetition is not a finite one: `aaa…` is not stutter equivalent to `abbb…`. -/
example : ¬ StutterEquiv (fun _ => 0) (fun k : ℕ => if k = 0 then 0 else 1) := by
  rintro ⟨f, g, hf, hg, hf0, hg0, h⟩
  have h₁ := h 1 (f 1) (g 1) le_rfl (hf (by omega)) le_rfl (hg (by omega))
  have : g 0 < g 1 := hg (by omega)
  simp [show g 1 ≠ 0 by omega] at h₁

/-- The sequence `0 0 1 1 1 0 0 0 …`: two blocks and then zeros for ever. -/
def blocks (n : ℕ) : ℕ := if 2 ≤ n ∧ n < 5 then 1 else 0

/-- The next change is the beginning of the next block, from everywhere inside a block. After the
last change it is the next position. -/
theorem nextChange_blocks : nextChange blocks 0 = 2 ∧ nextChange blocks 1 = 2 ∧
    nextChange blocks 2 = 5 ∧ ∀ i, 5 ≤ i → nextChange blocks i = i + 1 := by
  refine ⟨nextChange_eq (by decide) (by decide) fun k _ hk => ?_,
    nextChange_eq (by decide) (by decide) fun k _ hk => ?_,
    nextChange_eq (by decide) (by decide) fun k hk hk' => ?_, fun i hi => ?_⟩
  · simp [blocks, show ¬ 2 ≤ k by omega]
  · simp [blocks, show ¬ 2 ≤ k by omega]
  · simp [blocks, hk, hk']
  · refine dite_eq_right ?_
    rintro ⟨j, hj, h⟩
    simp [blocks, show ¬ j < 5 by omega, show ¬ i < 5 by omega] at h

/-- The positions that remain are the beginnings of the blocks, and then every position. -/
theorem changePos_blocks : changePos blocks 0 = 0 ∧ changePos blocks 1 = 2 ∧
    ∀ n, changePos blocks (n + 2) = n + 5 := by
  obtain ⟨h₀, -, h₂, h₅⟩ := nextChange_blocks
  have h1 : changePos blocks 1 = 2 := (changePos_succ _ 0).trans h₀
  refine ⟨rfl, h1, fun n => ?_⟩
  induction n with
  | zero => rw [changePos_succ, h1, h₂]
  | succ n ih => rw [changePos_succ, ih, h₅ _ (by omega)]

/-- Without repetitions the sequence is `0 1 0 0 0 …`. -/
example : destutter blocks = fun n => if n = 1 then 1 else 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := changePos_blocks
  funext n
  rcases n with _ | _ | n
  · rw [destutter, h₀]; rfl
  · rw [destutter, h₁]; rfl
  · rw [destutter, h₂]
    simp [blocks]

/-- **What `destutter` is for**: the result is stutter equivalent to the sequence … -/
theorem stutterEquiv_destutter {α : Type*} (σ : ℕ → α) : StutterEquiv σ (destutter σ) :=
  ⟨changePos σ, id, strictMono_changePos σ, strictMono_id, rfl, rfl, fun n k l h₁ h₂ h₃ h₄ => by
    obtain rfl : l = n := Nat.le_antisymm (Nat.lt_succ_iff.mp h₄) h₃
    exact eq_of_lt_nextChange h₁ (changePos_succ σ l ▸ h₂)⟩

/-- … and has two equal letters in a row only if the sequence is constant from there on. -/
theorem eq_of_destutter_eq {α : Type*} (σ : ℕ → α) (n : ℕ)
    (h : destutter σ (n + 1) = destutter σ n) : ∀ j, changePos σ n ≤ j → σ j = destutter σ n := by
  intro j hj
  by_contra hne
  have hex : ∃ j, changePos σ n < j ∧ σ j ≠ σ (changePos σ n) :=
    ⟨j, lt_of_le_of_ne hj (by rintro rfl; exact hne rfl), hne⟩
  classical
  rw [destutter, changePos_succ, nextChange, dite_eq_left hex] at h
  exact (Nat.find_spec hex).2 h

/-- Removing repetitions twice is the same as once. -/
example (σ : ℕ → ℕ) : destutter (destutter σ) = destutter σ :=
  (stutterEquiv_iff_destutter_eq.mp (stutterEquiv_destutter σ)).symm

example : p.NextFree ∧ ¬ (p.disj (.next q)).NextFree := by decide

/-! ### Safety and liveness -/

/-- The syntactic criterion looks at the normal form: a negated "until" passes, "until" does not. -/
example : IsSafety (language (neg (.untl p q))) ∧ ¬ (Formula.untl p q).nnf.UntilFree := by
  refine ⟨?_, id⟩
  rw [show language (neg (.untl p q)) = _ from (equivalent_nnf (neg (.untl p q))).symm]
  exact NNF.UntilFree.isSafety (by simp [neg, nnf, NNF.dual, NNF.UntilFree])

/-- A property that is neither safety nor liveness: `p U q`. -/
example : ¬ IsSafety (language (.untl p q)) ∧ ¬ IsLiveness (language (.untl p q)) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h constant.trace (by decide)
    refine hn (fun k => if k < n then constant.trace k else {1}) (fun i hi => by simp [hi])
      ⟨n, n.zero_le, by simp, fun j _ hj => ?_⟩
    have : Holds constant.trace j p :=
      holds_always.mp (show Holds constant.trace 0 p.always by decide) j j.zero_le
    simpa [hj] using this
  · intro h
    obtain ⟨τ, ⟨k, -, hk, hbefore⟩, hτ⟩ := h (fun _ => ∅) 1
    have h0 : τ 0 = ∅ := hτ 0 (by omega)
    rcases k with _ | k
    · simp [h0] at hk
    · simpa [h0] using hbefore 0 le_rfl (by omega)

/-- `G p` is not a liveness property: the bad prefix `¬p` cannot be repaired. -/
example : ¬ IsLiveness (language p.always) := by
  intro h
  obtain ⟨τ, hτ, hag⟩ := h (fun _ => ∅) 1
  have h0 : τ 0 = ∅ := hag 0 (by omega)
  simpa [h0] using holds_always.mp hτ 0 le_rfl

/-- `F p` is not a safety property, since it is a liveness property and not everything. -/
example : ¬ IsSafety (language p.eventually) := fun h => by
  have := h.eq_univ_of_isLiveness (isLiveness_eventually ⟨constant.trace, by decide⟩)
  exact absurd (this ▸ Set.mem_univ (fun _ => ∅) : (fun _ => ∅) ∈ language p.eventually) (by simp)

/-- `F ⊥` shows that `isLiveness_eventually` needs satisfiability. -/
example : ¬ IsLiveness (language (eventually (Atom := Atoms) .falsum)) := fun h => by
  obtain ⟨τ, hτ, -⟩ := h (fun _ => ∅) 0
  simp at hτ

/-- **The safety closure of "until" is "weak until"**: what is lost is the promise that the goal is
reached at some time. -/
theorem safetyClosure_untl :
    safetyClosure (language (.untl p q)) = language (p.weakUntil q) := by
  ext σ
  change _ ↔ Holds σ 0 _
  rw [holds_weakUntil]
  constructor
  · intro h
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hU, hG⟩ := hcon
    refine hG fun k _ => ?_
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨τ, ⟨m, -, hm, hbefore⟩, hτ⟩ := h (k + 1)
      by_cases hmk : m ≤ k
      · refine (hU ⟨m, m.zero_le, ?_, fun j _ hj => ih j (by omega) j.zero_le⟩).elim
        have := hτ m (by omega)
        rwa [holds_atom, this] at hm
      · have h₁ := hbefore k k.zero_le (by omega)
        have h₂ := hτ k (by omega)
        rwa [holds_atom, h₂] at h₁
  · rintro (h | h) n
    · exact ⟨σ, h, fun _ _ => rfl⟩
    · refine ⟨fun i => if i < n then σ i else {1}, ⟨n, n.zero_le, by simp, fun j _ hj => ?_⟩,
        fun i hi => by simp [hi]⟩
      simpa [hj] using h j j.zero_le

/-- The closure of a liveness property is everything, and that of a safety property is itself. -/
example : safetyClosure (language p.eventually) = Set.univ ∧
    safetyClosure (language (p.weakUntil q)) = language (p.weakUntil q) := by
  refine ⟨isLiveness_iff_safetyClosure_eq_univ.mp
    (isLiveness_eventually ⟨constant.trace, by decide⟩), ?_⟩
  exact (isSafety_iff_safetyClosure_subset.mp
    (safetyClosure_untl ▸ isSafety_safetyClosure _)).antisymm subset_safetyClosure

/-! ### Lassos -/

/-- The trace of a lasso, letter by letter. -/
example : (List.range 7).map (Lasso.fold (Atom := Atoms) ⟨[∅, ∅], [∅, ∅, ∅], by simp⟩) =
    [0, 1, 2, 3, 4, 2, 3] := by decide

/-- Not every trace is a lasso: here `p` is true exactly at the powers of two. -/
example : ¬ ∃ L : Lasso Atoms, L.trace = fun n => {a | a = 0 ∧ ∃ k, n = 2 ^ k} := by
  rw [exists_lasso_iff]
  rintro ⟨-, m, d, hd, h⟩
  have hlt : m + d < 2 ^ (m + d) := Nat.lt_two_pow_self
  have hmem : (0 : Atoms) ∈ {a : Atoms | a = 0 ∧ ∃ k, 2 ^ (m + d) = 2 ^ k} := ⟨rfl, _, rfl⟩
  rw [← h _ (by omega)] at hmem
  obtain ⟨-, k, hk⟩ := hmem
  have h₁ : 2 ^ (m + d) < 2 ^ k := by omega
  have h₂ : 2 ^ k < 2 ^ (m + d + 1) := by rw [pow_succ]; omega
  rw [Nat.pow_lt_pow_iff_right (by omega)] at h₁ h₂
  omega

end LinearTemporalLogicTest.Sanity
