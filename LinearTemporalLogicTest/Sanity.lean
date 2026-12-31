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
