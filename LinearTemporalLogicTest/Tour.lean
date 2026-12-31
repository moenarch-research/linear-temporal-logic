/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LinearTemporalLogic

/-!
# Waiting at the crossing

You stand at a pedestrian crossing, press the button and wait. You want two things from the
lights. You must never get the walk signal while the cars have green. And whoever presses the
button must get the walk signal at some time.

Suppose that somebody films the crossing. If the first wish is violated, the film shows it. The
second is different. However long you have waited in vain, the signal may still come.

**Linear temporal logic** (LTL) is a language for such wishes. It speaks about one course of
events that never ends, picture after picture, and is used to say what programs and circuits must
do.
-/

namespace LinearTemporalLogicTest.Tour

open LinearTemporalLogic Formula

/-- What can be seen in a picture. -/
inductive Sight | cars | press | walk
  deriving DecidableEq

open Sight

/-!
# Two wishes as formulas

`always φ` says that `φ` is true from now on in every picture, and `eventually φ` that it is true
now or later in at least one.
-/

/-- Never the walk signal together with green for the cars. -/
def safe : Formula Sight := always (neg (conj (.atom walk) (.atom cars)))

/-- Every press is followed by the walk signal. -/
def served : Formula Sight := always (.imp (.atom press) (eventually (.atom walk)))

/-!
A film without end can still be written down if it repeats itself. It then has a beginning and a
loop, and is called a **lasso**.

```figure
a (0,0) "cars"
b (1.4,0) "cars" "button pressed" .accent
c (2.8,0) "cars"
d (4.2,0) "walk"
a -> b
b -> c
c -> d
d -> b "again" .curve
caption: The film `good`: one picture as the beginning, and three that are repeated for ever.
```

For a lasso the library can compute whether a formula is true. `decide` uses this, and the result
is a proof.
-/

def good : Lasso Sight :=
  ⟨[{cars}], [{cars, press}, {cars}, {walk}], by simp⟩

/-- Here the button works once, and never again. -/
def broken : Lasso Sight :=
  ⟨[{cars, press}, {walk}], [{cars, press}, {cars}], by simp⟩

example : good.trace ∈ language safe ∧ good.trace ∈ language served := by decide

example : broken.trace ∈ language safe ∧ broken.trace ∉ language served := by decide

/-!
# Again and again, or for good

The two words can be nested, and their order matters. `always (eventually walk)` says that there
is always another walk signal to come: it comes again and again. `eventually (always walk)` says
that from some time on it stays. In the film `good` the first is true and the second is false.
-/

example : good.trace ∈ language (atom walk).eventually.always ∧
    good.trace ∉ language (atom walk).always.eventually := by decide

/-- Whatever stays for good also comes again and again. -/
example (φ : Formula Sight) : Entails φ.always.eventually φ.eventually.always :=
  eventually_always_entails_always_eventually φ

/-!
# What a film can refute

A property of films is a **safety** property if every violation shows after finitely many
pictures: whatever comes then, the damage is done. It is a **liveness** property if no finite
beginning decides against it: every beginning can be continued so that the property holds.

The first wish is of the first kind. This can be read off the formula: negations can be moved
inwards to the single facts, and no “until” or “eventually” is left.
-/

example : IsSafety (language safe) :=
  isSafety_always (by simp [neg, conj, nnf, NNF.dual, NNF.UntilFree])

/-- The second wish is of the second kind: after any beginning, always show “walk”. -/
theorem isLiveness_served : IsLiveness (language served) := by
  intro film n
  refine ⟨fun k => if k < n then film k else {walk}, ?_, fun i hi => by simp [hi]⟩
  simp only [served, mem_language, holds_always, holds_imp, holds_eventually]
  exact fun k _ _ => ⟨max k n, le_max_left .., by simp⟩

/-- So no finite film can refute it: it is not a safety property. -/
example : ¬ IsSafety (language served) := fun h =>
  absurd (h.eq_univ_of_isLiveness isLiveness_served ▸ Set.mem_univ broken.trace)
    (by decide : broken.trace ∉ language served)

/-!
Many wishes are mixtures. “The cars drive *until* the walk signal comes” demands two things: that
the cars do not stop earlier, and that the signal does come. Without the second demand one speaks
of “weak until”.
-/

example : Equivalent (.untl (.atom cars) (.atom walk))
    (conj (weakUntil (.atom cars) (.atom walk)) (eventually (.atom walk))) :=
  untl_equivalent_weakUntil _ _

/-!
Alpern and Schneider proved in 1985 that it is always like this. Every property of infinite
sequences, whether or not a formula expresses it, is a safety property and a liveness property
together.
-/

example {α : Type} (P : Set (ℕ → α)) :
    ∃ S L : Set (ℕ → α), IsSafety S ∧ IsLiveness L ∧ P = S ∩ L :=
  exists_isSafety_inter_isLiveness P

/-!
# The same film in slow motion

Show every picture twice. Nothing else happens at the crossing, it only looks slower. Do the
wishes notice? Two films are **stutter equivalent** if they differ only in how often each picture
is repeated, a finite number of times.
-/

theorem slow_motion (film : Trace Sight) :
    StutterEquiv (fun k => film (k / 2)) film :=
  ⟨(2 * ·), id, fun a b h => by dsimp only; omega, strictMono_id, rfl, rfl,
    fun n k l _ _ _ _ => congrArg film (by dsimp only [id] at *; omega)⟩

/-- Neither wish can tell the difference. -/
example (film : Trace Sight) :
    ((fun k => film (k / 2)) ∈ language safe ↔ film ∈ language safe) ∧
      ((fun k => film (k / 2)) ∈ language served ↔ film ∈ language served) :=
  ⟨(slow_motion film).mem_language_iff (by decide),
    (slow_motion film).mem_language_iff (by decide)⟩

/-!
LTL has one more basic word, `next`: in the next picture. It does notice. In this film the walk
signal comes in the picture after the press. In slow motion it does not.
-/

def quick : Lasso Sight := ⟨[{press}, {walk}], [∅], by simp⟩

def quickSlow : Lasso Sight := ⟨[{press}, {press}, {walk}, {walk}], [∅], by simp⟩

example : quick.trace ∈ language (.next (.atom walk)) ∧
    quickSlow.trace ∉ language (.next (.atom walk)) := by decide

/-!
The theorem is that only `next` can notice. A formula without it has the same truth value in
stutter equivalent films. Hence `next` cannot be expressed by the other words. Leslie Lamport
argued in 1983 that one should do without it, because a specification should not depend on how
finely time is cut into steps.
-/

example {film film' : Trace Sight} {φ : Formula Sight} (h : StutterEquiv film film')
    (noNext : φ.NextFree) : film ∈ language φ ↔ film' ∈ language φ :=
  h.mem_language_iff noNext

example : ¬ ∃ φ : Formula Sight, φ.NextFree ∧ Equivalent φ (.next (.atom walk)) :=
  not_exists_nextFree_equivalent_next walk

end LinearTemporalLogicTest.Tour
