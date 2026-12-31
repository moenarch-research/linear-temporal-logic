/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LinearTemporalLogic

/-! Worked examples: a traffic light, requests and grants, a mutual exclusion protocol, stuttering,
and the decomposition of "until" into a safety and a liveness part. -/

namespace LinearTemporalLogicTest

open LinearTemporalLogic Formula

/-! ### A traffic light -/

/-- The colours of a traffic light. -/
inductive Light
  | red
  | green
  | yellow
  deriving DecidableEq

open Light

/-- Red, green, yellow, for ever. -/
def light : Lasso Light := ⟨[], [{red}, {green}, {yellow}], by simp⟩

/-- The light is green infinitely often. -/
example : light.trace ∈ language (atom green).eventually.always := by decide

/-- But it is never green for good. -/
example : light.trace ∉ language (atom green).always.eventually := by decide

/-- Red is followed by green, not by yellow. -/
example : light.trace ∈ language (always (.imp (.atom red) (.next (.atom green)))) := by decide

example : light.trace ∉ language (always (.imp (.atom red) (.next (.atom yellow)))) := by decide

/-- Once red, the light stays not yellow until it is green. -/
example : light.trace ∈
    language (always (.imp (.atom red) (.untl (neg (.atom yellow)) (.atom green)))) := by decide

/-- It never shows two colours. -/
example : light.trace ∈ language (always (neg ((atom red).conj (.atom green)))) := by decide

/-! ### Requests and grants -/

/-- A server that receives requests and gives grants. -/
inductive Server
  | request
  | grant
  deriving DecidableEq

open Server

/-- Every request is granted sooner or later. -/
def response : Formula Server := always (.imp (.atom request) (eventually (.atom grant)))

/-- One grant answers two requests, and this repeats. -/
def good : Lasso Server := ⟨[∅], [{request}, {request}, ∅, {grant}], by simp⟩

/-- The last request is never granted. -/
def bad : Lasso Server := ⟨[{request}, {grant}, {request}], [∅], by simp⟩

example : good.trace ∈ language response := by decide

example : bad.trace ∉ language response := by decide

/-- The response property fails on `bad` although every finite prefix can be repaired: it is not a
safety property. -/
example : ¬ IsSafety (language response) := by
  intro h
  obtain ⟨n, hn⟩ := h bad.trace (by decide)
  refine hn (fun k => if k < n then bad.trace k else {grant}) (fun i hi => by simp [hi]) ?_
  simp only [response, mem_language, holds_always, holds_imp, holds_eventually]
  exact fun k _ _ => ⟨max k n, le_max_left .., by simp⟩

/-! ### Mutual exclusion -/

/-- Two processes in their critical sections. -/
abbrev Critical := Fin 2

/-- The processes are never both in their critical sections. -/
def mutex : Formula Critical := always (neg ((atom 0).conj (.atom 1)))

/-- Mutual exclusion is a safety property. -/
example : IsSafety (language mutex) := isSafety_always (by simp [neg, conj, nnf, NNF.dual,
  NNF.UntilFree])

/-- "Process 0 enters infinitely often" is a liveness property. -/
example : IsLiveness (language (atom (0 : Critical)).eventually.always) :=
  isLiveness_always_eventually
    ⟨(⟨[], [{0}], by simp⟩ : Lasso Critical).trace, by decide⟩

/-! ### Until -/

/-- `p` holds three times and then `q`. -/
def threeThenQ : Lasso (Fin 2) := ⟨[{0}, {0}, {0}, {1}], [∅], by simp⟩

example : threeThenQ.trace ∈ language (.untl (.atom 0) (.atom 1)) := by decide

/-- At time 4 it is too late. -/
example : ¬ Holds threeThenQ.trace 4 (.untl (.atom 0) (.atom 1)) := by decide

/-- "Until" holds at once where its goal holds, whatever the guard. -/
example : Holds threeThenQ.trace 3 (.untl .falsum (.atom 1)) := by decide

/-- `q` releases `p`, but `p` is needed up to and including the position of `q`. -/
example : (⟨[{0}, {0, 1}], [∅], by simp⟩ : Lasso (Fin 2)).trace ∈
      language (release (.atom 1) (.atom 0)) ∧
    (⟨[{0}, {1}], [∅], by simp⟩ : Lasso (Fin 2)).trace ∉
      language (release (.atom 1) (.atom 0)) := by decide

/-- `p U q` is the intersection of the safety property `p W q` and the liveness property `F q`. -/
example (p q : ℕ) :
    IsSafety (language (weakUntil (.atom p) (.atom q))) ∧
    IsLiveness (language (atom q).eventually) ∧
    language (.untl (.atom p) (.atom q)) =
      language (weakUntil (.atom p) (.atom q)) ∩ language (atom q).eventually := by
  refine ⟨?_, isLiveness_eventually ⟨fun _ => {q}, by simp⟩, ?_⟩
  · rw [show language (weakUntil (.atom p) (.atom q)) =
      language (NNF.release (.pos q) (.disj (.pos p) (.pos q))).toFormula from
        weakUntil_equivalent_release _ _]
    exact NNF.UntilFree.isSafety ⟨trivial, trivial, trivial⟩
  · rw [show language (.untl (.atom p) (.atom q)) = _ from untl_equivalent_weakUntil _ _]
    ext σ
    simp

/-! ### Stuttering -/

/-- A trace that stays at its first letter for one more step satisfies the same next-free formulas,
for example every formula `p U q`. -/
example (σ : Trace ℕ) (p q : ℕ) :
    σ ∈ language (.untl (.atom p) (.atom q)) ↔
      (fun k => if k ≤ 0 then σ k else σ (k - 1)) ∈ language (.untl (.atom p) (.atom q)) :=
  (stutterEquiv_repeat σ 0).mem_language_iff ⟨trivial, trivial⟩

/-- Removing infinitely many repetitions is allowed as well: `aabbaabb…` and `abab…`. -/
example : StutterEquiv (fun k => k / 2 % 2) (fun k => k % 2) :=
  ⟨(2 * ·), id, fun a b h => by dsimp only; omega, strictMono_id, rfl, rfl,
    fun n k l h₁ h₂ h₃ h₄ => by dsimp only [id] at *; omega⟩

/-! ### Normal form -/

/-- `¬(p U Xq)` becomes `¬p R X¬q`. -/
example : (neg (.untl (.atom 0) (.next (.atom 1)))).nnf =
    .disj (.release (.neg 0) (.next (.neg 1))) .falsum := rfl

end LinearTemporalLogicTest
