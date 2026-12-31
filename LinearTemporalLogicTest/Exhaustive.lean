/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LinearTemporalLogic

/-! Exhaustive runs of the decision procedure over small lassos and small formulas.

The kernel checks the examples. The larger runs use `#guard`, which only evaluates them: they are
tests, not proofs. -/

namespace LinearTemporalLogicTest.Exhaustive

open LinearTemporalLogic Formula

/-- All lists of the given length over the given letters. -/
def words {α : Type} (letters : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => (words letters n).flatMap fun w => letters.map (· :: w)

/-- All lassos with a stem of length at most `m` and a loop of length at most `n + 1`. -/
def lassos {Atom : Type} (letters : List (Finset Atom)) (m n : ℕ) : List (Lasso Atom) :=
  (List.range (m + 1)).flatMap fun i => (words letters i).flatMap fun stem =>
    (List.range (n + 1)).flatMap fun j => (words letters j).flatMap fun rest =>
      letters.map fun a => ⟨stem, a :: rest, by simp⟩

/-- All formulas over one atom whose connectives are nested at most `n` deep, some several times. -/
def formulas : ℕ → List (Formula Unit)
  | 0 => [.atom (), .falsum]
  | n + 1 => let s := formulas n
    s ++ s.map .next ++ s.flatMap (fun φ => s.map (.imp φ)) ++ s.flatMap fun φ => s.map (.untl φ)

/-- One atom: stems up to length 2, loops up to length 2. -/
def small : List (Lasso Unit) := lassos [∅, {()}] 2 1

/-- Two atoms: stems up to length 1, loops up to length 2. -/
def small₂ : List (Lasso Bool) := lassos [∅, {false}, {true}, {false, true}] 1 1

example : small.length = 42 ∧ small₂.length = 100 := by decide

/-- The formulas agree at time 0 on every lasso of the list. -/
def agree {Atom : Type} [DecidableEq Atom] (Ls : List (Lasso Atom)) (φ ψ : Formula Atom) : Bool :=
  Ls.all fun L => L.eval 0 φ == L.eval 0 ψ

/-! ### The laws of the library, instance by instance -/

/-- Expansion laws over all small lassos and all formulas of depth at most one. -/
example : ((formulas 0).all fun φ => (formulas 0).all fun ψ =>
    agree small (.untl φ ψ) (ψ.disj (φ.conj (.next (.untl φ ψ)))) &&
    agree small (φ.release ψ) (ψ.conj (φ.disj (.next (φ.release ψ))))) = true := by decide +kernel

#guard (formulas 1).all fun φ => (formulas 1).all fun ψ =>
  agree small (.untl φ ψ) (ψ.disj (φ.conj (.next (.untl φ ψ)))) &&
  agree small (φ.release ψ) (ψ.conj (φ.disj (.next (φ.release ψ)))) &&
  agree small (φ.weakUntil ψ) (ψ.release (φ.disj ψ))

/-- Negation normal form over all formulas of depth at most one. -/
example : ((formulas 1).all fun φ => agree small φ.nnf.toFormula φ) = true := by decide +kernel

#guard (formulas 2).length = 312

#guard (formulas 2).all fun φ => agree small φ.nnf.toFormula φ

/-- The nodes of the syntax tree, as the list of the formulas at them. -/
def occurrences : Formula Unit → List (Formula Unit)
  | .atom a => [.atom a]
  | .falsum => [.falsum]
  | .imp φ ψ => .imp φ ψ :: (occurrences φ ++ occurrences ψ)
  | .next φ => .next φ :: occurrences φ
  | .untl φ ψ => .untl φ ψ :: (occurrences φ ++ occurrences ψ)

/-- The size is the number of nodes, and the normal form has the same size. -/
example : ((formulas 1).all fun φ => φ.size == (occurrences φ).length && φ.nnf.size == φ.size) =
    true := by decide +kernel

#guard (formulas 2).all fun φ => φ.size == (occurrences φ).length && φ.nnf.size == φ.size

/-- `p` and `q` over two atoms. -/
abbrev p : Formula Bool := .atom false

/-- The second atom. -/
abbrev q : Formula Bool := .atom true

/-- `F G` entails `G F` on all lassos, and the converse fails on exactly those whose loop contains
both a position with `p` and one without. -/
example : (small.all fun L =>
    (!L.eval 0 (atom ()).always.eventually || L.eval 0 (atom ()).eventually.always) &&
    ((L.eval 0 (atom ()).eventually.always && !L.eval 0 (atom ()).always.eventually) ==
      (L.loop.any (() ∈ ·) && L.loop.any (() ∉ ·)))) = true := by decide +kernel

/-- Dualities and distribution laws over two atoms. -/
example : (agree small₂ (neg (.untl p q)) (p.neg.release q.neg) &&
    agree small₂ (p.disj q).eventually.always (p.eventually.always.disj q.eventually.always) &&
    agree small₂ (p.conj q).always.eventually (p.always.eventually.conj q.always.eventually) &&
    agree small₂ (.untl p q) ((p.weakUntil q).conj q.eventually)) = true := by decide +kernel

/-- The search also finds the failures. -/
example : (agree small₂ (p.conj q).eventually (p.eventually.conj q.eventually) ||
    agree small₂ (p.disj q).always (p.always.disj q.always) ||
    agree small₂ (.untl p q) (.untl q p) ||
    agree small₂ (.untl p q) (p.weakUntil q) ||
    agree small₂ (.next p) p) = false := by decide +kernel

/-! ### Stuttering -/

/-- Repeat the first letter of the loop, and the last letter of the stem if there is one. -/
def stutter (L : Lasso Unit) : Lasso Unit :=
  ⟨L.stem ++ L.stem.getLast?.toList, L.loop.head L.loop_ne_nil :: L.loop, by simp⟩

/-- Next-free formulas of depth at most two do not notice the repetition. -/
example : ((formulas 1).all fun φ => !decide φ.NextFree ||
    small.all fun L => L.eval 0 φ == (stutter L).eval 0 φ) = true := by decide +kernel

#guard (formulas 2).all fun φ => !decide φ.NextFree ||
  small.all fun L => L.eval 0 φ == (stutter L).eval 0 φ

/-- `X p` does. -/
example : (small.all fun L => L.eval 0 (.next (.atom ())) ==
    (stutter L).eval 0 (.next (.atom ()))) = false := by decide +kernel

end LinearTemporalLogicTest.Exhaustive
