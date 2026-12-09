import MIU.Basic
import MIU.Impossible  -- for countI

/-!
# Exploring the system by computation

Hofstadter suggests "working within the system" by just generating theorems.
These functions do that mechanically, so you can `#eval` them.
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
  (the `M` parts are exercises in `Playground.lean`).
* "true" is correct too (every passing string is derivable), but that half is
  not proved in this repo; see Mathlib's `Archive/MiuLanguage`. -/
def isTheorem (s : Str) : Bool :=
  match s with
  | M :: rest => !rest.contains M && countI rest % 3 != 0
  | _ => false

end MIU
