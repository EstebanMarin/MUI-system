import Std.Data.HashSet
import MIU.Basic
import MIU.Impossible  -- for countI

/-!
# Exploring the system: computation, experiments, exercises

Hofstadter suggests "working within the system" by just generating theorems.
These functions do that mechanically, so you can `#eval` them. The second half
of the file is the playground: experiments and exercises.
-/

namespace MIU

/-- All the ways rule I applies to `s`. -/
def rule1? (s : Str) : List Str :=
  if s.getLast? = some I then [s ++ [U]] else []

/-- All the ways rule II applies to `s`. -/
def rule2? : Str → List Str
  | M :: x => [M :: (x ++ x)]
  | _ => []

#eval rule2? [M,I,I,I,I,I]

/-- Replace a `pat` occurring at each position `i` of `s` with `rep`. -/
def replaceAt (pat rep : Str) (s : Str) : List Str :=
  (List.range s.length).filterMap
    fun i =>
      if (s.drop i).take pat.length = pat then
        some (s.take i ++ rep ++ s.drop (i + pat.length))
      else
        none

/-- All the ways rule III applies to `s`. -/
def rule3? (s : Str) : List Str := replaceAt [I, I, I] [U] s

#eval rule3? [M, I, I, I, I, U]


/-- All the ways rule IV applies to `s`. -/
def rule4? (s : Str) : List Str := replaceAt [U, U] [] s

/-- Every string reachable from `s` in exactly one step. -/
def next (s : Str) : List Str :=
  (rule1? s ++ rule2? s ++ rule3? s ++ rule4? s).eraseDups

/-- All theorems producible in at most `n` steps (breadth-first). -/
def theoremsUpTo : Nat → List Str
  | 0 => [[M, I]]
  | n + 1 =>
      let prev := theoremsUpTo n
      (prev ++ prev.flatMap next).eraseDups

/-- Theorems from `MI` in ≤ `n` steps, shortest first, as readable strings. -/
def showTheorems (n : Nat) : List String :=
  ((theoremsUpTo n).mergeSort (fun a b => a.length ≤ b.length)).map Str.show

/-- A decision procedure for the MIU system: a test that always finishes.
`s` passes when it starts with `M`, has no other `M`, and its number of `I`s is
not divisible by 3.

Unlike `theoremsUpTo`, which never stops when asked about a non-theorem such as
`MU`, this reads the string once and always answers.

* "false" is correct for the I-count part by `Derivable.invariant`
  (the `M` parts are exercises in the playground below).
* "true" is correct too (every passing string is derivable), but that half is
  not proved in this repo; see Mathlib's `Archive/MiuLanguage`. -/
def isTheorem (s : Str) : Bool :=
  match s with
  | M :: rest => !rest.contains M && countI rest % 3 != 0
  | _ => false

/-! # Playground

Everything below is for experimenting. Open this file in Emacs (lean4-mode):
`C-c C-i` toggles the goal view. Replace each `sorry` with a proof.
-/

-- Generate theorems mechanically ("working within the system"):
#eval showTheorems 3
#eval (Str.parse "MIIII").map next   -- some [...]
#eval Str.parse "MIXU"                -- none: X is not a letter of the system

-- Decision procedure: always answers, even for MU
#eval (Str.parse "MU").map isTheorem    -- some false
#eval (Str.parse "MUI").map isTheorem   -- some true

-- The answer to the puzzle (see MIU/Impossible.lean for the proof):
#check MU_not_derivable

/-! ## Build it yourself: the `Step` type with only rule I

This is your own copy. It lives in namespace `Mine`, so it doesn't clash with
`MIU.Step` from the library. `Str` (a list of letters) and `M I U` come from `MIU`.
-/

namespace Mine

/-- `Step s t` means: one rule turns string `s` into string `t`.
For now there is only one rule. -/
inductive Step : Str → Str → Prop where
  /-- Rule I: `xI → xIU`. If a string ends in `I`, you may add a `U`. -/
  | rule1 (x : Str) : Step (x ++ [I]) (x ++ [I, U])
  -- TODO: add rule2, rule3, rule4 here (see MIU/Basic.lean once you've tried).

-- MI → MIU   (x = [M])
example : Step [M, I] [M, I, U] := .rule1 [M]

-- MIII → MIIIU   (x = [M, I, I])
example : Step [M, I, I, I] [M, I, I, I, U] := .rule1 [M, I, I]

-- Uncomment one of these to see Lean reject it:
-- example : Step [M, I] [M, I, U] := .rule1 [M, U]   -- wrong x
-- example : Step [M, U] [M, U, U] := .rule1 [M]      -- MU doesn't end in I

end Mine

/-! ## Experiment: the gray zone

Two kinds of knowledge, pushing toward each other:
* **From below:** strings we have actually derived (found by search).
* **From above:** strings that pass our invariants (`isTheorem`).

The *gray zone* is the strings that pass the invariants but haven't been derived
yet. We are done when it is empty: that is the completeness theorem. Search alone
can never prove that, but it shows the gap closing (or not). -/

-- Lets strings go in a hash set, for a fast search.
deriving instance Hashable for Letter

/-- Every string over `M`, `I`, `U` of length at most `n` (364 of them for `n = 5`). -/
def allStrings : Nat → List Str
  | 0 => [[]]
  | n + 1 => ([] :: (allStrings n).flatMap fun s => [M :: s, I :: s, U :: s]).eraseDups

/-- Theorems found by breadth-first search from `MI` in at most `steps` steps,
skipping strings longer than `cap`. (Like `theoremsUpTo`, but much faster.)
A small `cap` can hide derivations that need a long detour. -/
def reachable (steps cap : Nat) : Std.HashSet Str :=
  Id.run do
    let mut seen : Std.HashSet Str := ({} : Std.HashSet Str).insert [M, I]
    let mut frontier : List Str := [[M, I]]
    for _ in [0:steps] do
      let mut fresh : List Str := []
      for s in frontier do
        for t in next s do
          if t.length ≤ cap && !seen.contains t then
            seen := seen.insert t
            fresh := t :: fresh
      frontier := fresh
    return seen

/-- Strings up to `maxLen` that pass `test` but were not found by the search. -/
def grayZone (test : Str → Bool) (maxLen steps cap : Nat) : List String :=
  let found := reachable steps cap
  ((allStrings maxLen).filter fun s => test s && !found.contains s).map Str.show

-- With a short search, some strings that pass `isTheorem` haven't been derived yet:
#eval grayZone isTheorem 5 6 8
-- ["MUII", "MIUI", "MUUI", "MUUII", "MUUUI", "MUUIU", "MUIUU", "MIUUU"]

-- Size of the gray zone (strings up to length 5) as the search runs longer:
#eval (List.range 11).map fun n => (n, (grayZone isTheorem 5 n 10).length)
-- [(0, 20), (1, 18), …, (8, 1), (9, 1), (10, 0)]   it closes

-- Longer strings: still closes.
#eval grayZone isTheorem 6 30 14 -- []

/-- A test with a missing invariant: it forgets "no other `M`". -/
def weakTest (s : Str) : Bool :=
  match s with
  | M :: rest => countI rest % 3 != 0
  | _ => false

-- Its gray zone never closes, however long you search: every leftover has a second `M`.
-- That pattern is the clue to the missing invariant ("no rule ever creates an M").
#eval grayZone weakTest 4 30 14
-- ["MIM", "MMI", "MIMM", "MMIM", …]
#eval (grayZone weakTest 4 60 18).length -- still 14

/-! Try it:
* Write your own `test` that drops the mod-3 condition instead. What lands in the
  gray zone, and what pattern do you see?
* Push `maxLen` to 7 or 8. Does the gray zone for `isTheorem` still close? You may
  need more `steps` and a bigger `cap`.
* An empty gray zone up to some length is evidence, not a proof. Only the
  completeness theorem covers *every* length. -/

/-! ## Exercises -/

/-- Warm-up: `MIIU`. -/
example : Derivable [M, I, I, U] := by
  sorry

/-- `MUI`: you'll need rule III. Hint: `#eval (Str.parse "...").map next`. -/
example : Derivable [M, U, I] := by
  sorry

/-- Every theorem starts with `M`. (Induction on `h`, then `cases` on the step.) -/
example (s : Str) (h : Derivable s) : s.head? = some M := by
  sorry

/-- No theorem is empty. -/
example (s : Str) (h : Derivable s) : s ≠ [] := by
  sorry

/-- Is `MIU`'s cousin `MUU` derivable? Prove it isn't — reuse the invariant. -/
example : ¬ Derivable [M, U, U] := by
  sorry

/-! ## Soundness: does the program agree with the rules?

`MIU/Explore.lean` computes next strings with ordinary functions; `MIU/Basic.lean`
defines the rules as `Step`. Nothing yet says they agree. Each theorem below says
"anything the program produces is a real step", so a bug in `Explore.lean` would
make one of them unprovable. They go from easy to hard; later ones can use earlier
ones by name, even while those still contain `sorry`. -/

/-- Rule I. Plan: `unfold rule1? at h`, then `split at h` (one case per branch of the
`if`). In the `then` case: `rename_i hl`, `simp at h`, `subst h`. The fact
`hl : s.getLast? = some I` becomes `s = ys ++ [I]` via
`obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl`; finish with
`simpa using Step.rule1 ys`. In the `else` case, `simp at h` (nothing is in `[]`). -/
theorem rule1?_sound {s t : Str} (h : t ∈ rule1? s) : Step s t := by
  sorry

/-- Rule II. Plan: `match s, h with | M :: x, h => ...` (Lean sees the other shapes
give `[]`, so they need no case). Then `simp [rule2?] at h`, `subst h`,
`exact .rule2 x`. -/
theorem rule2?_sound {s t : Str} (h : t ∈ rule2? s) : Step s t := by
  sorry

/-- The hard one: `replaceAt` really cuts `s` into `x ++ pat ++ y`.
Plan: `simp [replaceAt] at h` gives a position `i`; get it with
`obtain ⟨i, _, hpat, rfl⟩ := h`. Choose `x = s.take i` and
`y = s.drop (i + pat.length)`. Useful lemmas: `List.take_append_drop`
(`l.take n ++ l.drop n = l`) and `List.drop_drop` (`(l.drop a).drop b = l.drop (a + b)`
— check the argument order Lean shows you). A `calc` block keeps the string
rewriting readable. -/
theorem replaceAt_sound {pat rep s t : Str} (h : t ∈ replaceAt pat rep s)
    : ∃ x y, s = x ++ pat ++ y ∧ t = x ++ rep ++ y := by
  sorry

/-- Rule III, using `replaceAt_sound`:
`obtain ⟨x, y, rfl, rfl⟩ := replaceAt_sound h`, then `exact .rule3 x y`. -/
theorem rule3?_sound {s t : Str} (h : t ∈ rule3? s) : Step s t := by
  sorry

/-- Rule IV: same as rule III, but the replacement is `[]`, so `x ++ [] ++ y` must be
simplified to `x ++ y`: `simpa using Step.rule4 x y`. -/
theorem rule4?_sound {s t : Str} (h : t ∈ rule4? s) : Step s t := by
  sorry

/-- All four together. Plan: `simp only [next, List.mem_eraseDups, List.mem_append] at h`,
then `rcases h with ((h | h) | h) | h` and use the four theorems above. -/
theorem next_sound {s t : Str} (h : t ∈ next s) : Step s t := by
  sorry

/-- The payoff: everything `theoremsUpTo` lists really is a theorem.
Plan: `induction n generalizing t with`.
* `zero`: `simp [theoremsUpTo] at h`, `subst h`, `exact .mi`.
* `succ n ih`: `simp only [theoremsUpTo, List.mem_eraseDups, List.mem_append,
  List.mem_flatMap] at h`, then `rcases h with h | ⟨s, hs, ht⟩`. Either `t` was
  already there (`ih h`) or it is one `next` step from an earlier theorem:
  `.step (ih hs) (next_sound ht)`. -/
theorem theoremsUpTo_sound {n : Nat} {t : Str} (h : t ∈ theoremsUpTo n)
    : Derivable t := by
  sorry

end MIU
