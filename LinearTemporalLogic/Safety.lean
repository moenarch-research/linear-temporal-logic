/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearTemporalLogic.NormalForm
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Safety and liveness

A property of sequences is a set of sequences. A safety property is one whose violations are
irreparable: a sequence outside it has a finite prefix none of whose continuations is inside. A
liveness property is one that every finite prefix can still reach. Alpern and Schneider proved that
every property is the intersection of a safety and a liveness property.

The alphabet is an arbitrary type `α`. For traces of linear temporal logic it is `Set Atom`. If `α`
carries the discrete topology and `ℕ → α` the product topology, the safety properties are the closed
sets and the liveness properties the dense ones.

## Main definitions

* `LinearTemporalLogic.IsSafety`, `LinearTemporalLogic.IsLiveness`.
* `LinearTemporalLogic.safetyClosure`: the sequences all of whose finite prefixes can be continued
  into the property.
* `LinearTemporalLogic.NNF.UntilFree`: normal forms without "until".

## Main statements

* `LinearTemporalLogic.exists_isSafety_inter_isLiveness`: the Alpern–Schneider decomposition.
* `LinearTemporalLogic.isSafety_iff_isClosed`, `LinearTemporalLogic.isLiveness_iff_dense`.
* `LinearTemporalLogic.NNF.UntilFree.isSafety`: a formula whose negation normal form has no "until"
  expresses a safety property.

## References

* B. Alpern and F. B. Schneider, *Defining liveness*, Information Processing Letters 21, 1985
* A. P. Sistla, *Safety, liveness and fairness in temporal logic*, Formal Aspects of Computing 6,
  1994
-/

@[expose] public section

namespace LinearTemporalLogic

variable {α : Type*} {P Q : Set (ℕ → α)}

/-- `σ` and `τ` agree before position `n`: they have the same prefix of length `n`. -/
def AgreeBefore (n : ℕ) (σ τ : ℕ → α) : Prop := ∀ i < n, τ i = σ i

/-- A safety property: every sequence outside `P` has a finite prefix without a continuation in
`P`. -/
def IsSafety (P : Set (ℕ → α)) : Prop :=
  ∀ σ ∉ P, ∃ n, ∀ τ, AgreeBefore n σ τ → τ ∉ P

/-- A liveness property: every finite prefix of a sequence has a continuation in `P`. -/
def IsLiveness (P : Set (ℕ → α)) : Prop :=
  ∀ σ n, ∃ τ ∈ P, AgreeBefore n σ τ

/-- Liveness in terms of finite words. The alphabet must be nonempty, for otherwise the empty word
has no infinite continuation, but there are no sequences either. -/
theorem isLiveness_iff_forall_list [Nonempty α] :
    IsLiveness P ↔ ∀ w : List α, ∃ τ ∈ P, ∀ (i : ℕ) (hi : i < w.length), τ i = w[i] := by
  constructor
  · intro h w
    obtain ⟨τ, hτ, hw⟩ := h (fun i => w.getD i (Classical.arbitrary α)) w.length
    exact ⟨τ, hτ, fun i hi => by simp [hw i hi, hi]⟩
  · intro h σ n
    obtain ⟨τ, hτ, hw⟩ := h (List.ofFn fun i : Fin n => σ i)
    exact ⟨τ, hτ, fun i hi => by
      rw [hw i (by simpa using hi), List.getElem_ofFn]⟩

/-- The sequences all of whose finite prefixes have a continuation in `P`. -/
def safetyClosure (P : Set (ℕ → α)) : Set (ℕ → α) :=
  {σ | ∀ n, ∃ τ ∈ P, AgreeBefore n σ τ}

/-- A property is contained in its safety closure. -/
theorem subset_safetyClosure : P ⊆ safetyClosure P :=
  fun σ hσ _ => ⟨σ, hσ, fun _ _ => rfl⟩

/-- The safety closure is monotone. -/
theorem safetyClosure_mono (h : P ⊆ Q) : safetyClosure P ⊆ safetyClosure Q :=
  fun _ hσ n => (hσ n).imp fun _ hτ => ⟨h hτ.1, hτ.2⟩

/-- `P` is a safety property if and only if it contains its safety closure. -/
theorem isSafety_iff_safetyClosure_subset : IsSafety P ↔ safetyClosure P ⊆ P := by
  constructor
  · intro h σ hσ
    by_contra hσP
    obtain ⟨n, hn⟩ := h σ hσP
    obtain ⟨τ, hτ, hστ⟩ := hσ n
    exact hn τ hστ hτ
  · intro h σ hσ
    by_contra! hcon
    exact hσ (h fun n => (hcon n).imp fun _ => And.symm)

/-- `P` is a liveness property if and only if its safety closure contains every sequence. -/
theorem isLiveness_iff_safetyClosure_eq_univ : IsLiveness P ↔ safetyClosure P = Set.univ := by
  rw [Set.eq_univ_iff_forall]; rfl

/-- The safety closure is a safety property. -/
theorem isSafety_safetyClosure (P : Set (ℕ → α)) : IsSafety (safetyClosure P) := by
  refine isSafety_iff_safetyClosure_subset.mpr fun σ hσ n => ?_
  obtain ⟨τ, hτ, hστ⟩ := hσ n
  obtain ⟨υ, hυ, hτυ⟩ := hτ n
  exact ⟨υ, hυ, fun i hi => (hτυ i hi).trans (hστ i hi)⟩

/-- The safety closure is the least safety property that contains `P`. -/
theorem safetyClosure_subset_of_isSafety (hQ : IsSafety Q) (h : P ⊆ Q) : safetyClosure P ⊆ Q :=
  (safetyClosure_mono h).trans (isSafety_iff_safetyClosure_subset.mp hQ)

/-- Allowing everything outside the safety closure of `P` turns `P` into a liveness property. -/
theorem isLiveness_union_compl_safetyClosure (P : Set (ℕ → α)) :
    IsLiveness (P ∪ (safetyClosure P)ᶜ) := by
  intro σ n
  by_cases hσ : σ ∈ safetyClosure P
  · obtain ⟨τ, hτ, h⟩ := hσ n
    exact ⟨τ, .inl hτ, h⟩
  · exact ⟨σ, .inr hσ, fun _ _ => rfl⟩

/-- Alpern and Schneider: every property is the intersection of a safety property and a liveness
property. -/
theorem exists_isSafety_inter_isLiveness (P : Set (ℕ → α)) :
    ∃ S L : Set (ℕ → α), IsSafety S ∧ IsLiveness L ∧ P = S ∩ L := by
  refine ⟨safetyClosure P, P ∪ (safetyClosure P)ᶜ, isSafety_safetyClosure P,
    isLiveness_union_compl_safetyClosure P, ?_⟩
  rw [Set.inter_union_distrib_left, Set.inter_compl_self, Set.union_empty,
    Set.inter_eq_self_of_subset_right subset_safetyClosure]

/-- Only the trivial property is both a safety and a liveness property. -/
theorem IsSafety.eq_univ_of_isLiveness (hs : IsSafety P) (hl : IsLiveness P) : P = Set.univ :=
  Set.univ_subset_iff.mp <|
    isLiveness_iff_safetyClosure_eq_univ.mp hl ▸ isSafety_iff_safetyClosure_subset.mp hs

/-- The intersection of two safety properties is a safety property. -/
theorem IsSafety.inter (hP : IsSafety P) (hQ : IsSafety Q) : IsSafety (P ∩ Q) := by
  intro σ hσ
  by_cases h : σ ∈ P
  · obtain ⟨n, hn⟩ := hQ σ fun hQ => hσ ⟨h, hQ⟩
    exact ⟨n, fun τ hτ hτ' => hn τ hτ hτ'.2⟩
  · obtain ⟨n, hn⟩ := hP σ h
    exact ⟨n, fun τ hτ hτ' => hn τ hτ hτ'.1⟩

/-- Whatever contains a liveness property is a liveness property. -/
theorem IsLiveness.mono (hP : IsLiveness P) (h : P ⊆ Q) : IsLiveness Q :=
  fun σ n => (hP σ n).imp fun _ hτ => ⟨h hτ.1, hτ.2⟩

/-! ### The topological reading -/

section Topology

variable [TopologicalSpace α] [DiscreteTopology α]

/-- The safety closure is the closure in the product of discrete spaces. -/
theorem safetyClosure_eq_closure (P : Set (ℕ → α)) : safetyClosure P = closure P := by
  ext σ
  rw [(PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => α)).mem_closure_iff]
  constructor
  · rintro h _ ⟨τ, n, rfl⟩ hσ
    obtain ⟨υ, hυ, hag⟩ := h n
    exact ⟨υ, fun i hi => (hag i hi).trans (hσ i hi), hυ⟩
  · intro h n
    obtain ⟨τ, hτ, hτP⟩ := h _ ⟨σ, n, rfl⟩ (PiNat.self_mem_cylinder σ n)
    exact ⟨τ, hτP, fun i hi => hτ i hi⟩

/-- The safety properties are the closed sets. -/
theorem isSafety_iff_isClosed : IsSafety P ↔ IsClosed P := by
  rw [isSafety_iff_safetyClosure_subset, safetyClosure_eq_closure, closure_subset_iff_isClosed]

/-- The liveness properties are the dense sets. -/
theorem isLiveness_iff_dense : IsLiveness P ↔ Dense P := by
  rw [isLiveness_iff_safetyClosure_eq_univ, safetyClosure_eq_closure, dense_iff_closure_eq]

end Topology

/-! ### Safety formulas -/

/-- The normal form does not contain "until". "Next" and "release" are allowed. -/
def NNF.UntilFree {Atom : Type*} : NNF Atom → Prop
  | .pos _ | .neg _ | .verum | .falsum => True
  | .conj α β | .disj α β | .release α β => α.UntilFree ∧ β.UntilFree
  | .next α => α.UntilFree
  | .untl _ _ => False

variable {Atom : Type*}

/-- For a formula without "until" in negation normal form, the traces at whose position `i` it is
true form a closed set. -/
theorem NNF.UntilFree.isClosed [TopologicalSpace (Set Atom)] [DiscreteTopology (Set Atom)]
    {β : NNF Atom} (h : β.UntilFree) (i : ℕ) :
    IsClosed {σ : Trace Atom | Holds σ i β.toFormula} := by
  induction β generalizing i with
  | pos a =>
    exact (isClosed_discrete {s : Set Atom | a ∈ s}).preimage
      (continuous_apply (A := fun _ : ℕ => Set Atom) i)
  | neg a =>
    exact (isClosed_discrete {s : Set Atom | a ∉ s}).preimage
      (continuous_apply (A := fun _ : ℕ => Set Atom) i)
  | verum => simp [toFormula]
  | falsum => simp [toFormula]
  | conj α β ihα ihβ =>
    convert (ihα h.1 i).inter (ihβ h.2 i) using 1
    ext σ
    simp [toFormula]
  | disj α β ihα ihβ =>
    convert (ihα h.1 i).union (ihβ h.2 i) using 1
    ext σ
    simp [toFormula]
  | next α ih => exact ih h (i + 1)
  | untl => exact h.elim
  | release α β ihα ihβ =>
    have : {σ : Trace Atom | Holds σ i (NNF.release α β).toFormula} =
        ⋂ k ∈ Set.Ici i, ({σ | Holds σ k β.toFormula} ∪
          ⋃ j ∈ Set.Ico i k, {σ | Holds σ j α.toFormula}) := by
      ext σ
      simp [toFormula, holds_release, and_assoc]
    rw [this]
    exact isClosed_biInter fun k _ => (ihβ h.2 k).union <|
      (Set.finite_Ico i k).isClosed_biUnion fun j _ => ihα h.1 j

/-- A formula without "until" in negation normal form expresses a safety property. -/
theorem NNF.UntilFree.isSafety {β : NNF Atom} (h : β.UntilFree) :
    IsSafety (language β.toFormula) := by
  let _ : TopologicalSpace (Set Atom) := ⊥
  have : DiscreteTopology (Set Atom) := ⟨rfl⟩
  exact isSafety_iff_isClosed.mpr (h.isClosed 0)

/-- `G φ` is a safety property if `φ` has a negation normal form without "until". -/
theorem isSafety_always {φ : Formula Atom} (h : φ.nnf.UntilFree) :
    IsSafety (language φ.always) := by
  have : language φ.always = language (NNF.release .falsum φ.nnf).toFormula := by
    ext σ
    simp [NNF.toFormula, holds_release, Formula.holds_nnf]
  rw [this]
  exact NNF.UntilFree.isSafety ⟨trivial, h⟩

/-- `F φ` is a liveness property if `φ` is satisfiable. -/
theorem isLiveness_eventually {φ : Formula Atom} (h : (language φ).Nonempty) :
    IsLiveness (language φ.eventually) := by
  obtain ⟨υ, hυ⟩ := h
  intro σ n
  let τ : Trace Atom := fun k => if k < n then σ k else υ (k - n)
  have hτ : suffix τ n = υ := funext fun k => by simp [τ]
  refine ⟨τ, holds_eventually.mpr ⟨n, n.zero_le, ?_⟩, fun i hi => by simp [τ, hi]⟩
  rwa [← suffix_mem_language, hτ]

/-- `G F φ` is a liveness property if some trace satisfies it. -/
theorem isLiveness_always_eventually {φ : Formula Atom}
    (h : (language φ.eventually.always).Nonempty) :
    IsLiveness (language φ.eventually.always) := by
  refine (isLiveness_eventually h).mono fun σ hσ => ?_
  simp only [mem_language, holds_always, holds_eventually] at hσ ⊢
  obtain ⟨k, _, hk⟩ := hσ
  intro l _
  obtain ⟨m, hm, hφ⟩ := hk (max k l) (le_max_left ..)
  exact ⟨m, (le_max_right ..).trans hm, hφ⟩

end LinearTemporalLogic
