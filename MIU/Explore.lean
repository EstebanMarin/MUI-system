import MIU.Basic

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
  | _      => []

/-- Replace a `pat` occurring at each position `i` of `s` with `rep`. -/
def replaceAt (pat rep : Str) (s : Str) : List Str :=
  (List.range s.length).filterMap fun i =>
    if (s.drop i).take pat.length = pat
    then some (s.take i ++ rep ++ s.drop (i + pat.length))
    else none

/-- All the ways rule III applies to `s`. -/
def rule3? (s : Str) : List Str := replaceAt [I, I, I] [U] s

/-- All the ways rule IV applies to `s`. -/
def rule4? (s : Str) : List Str := replaceAt [U, U] [] s

/-- Every string reachable from `s` in exactly one step. -/
def next (s : Str) : List Str :=
  (rule1? s ++ rule2? s ++ rule3? s ++ rule4? s).eraseDups

/-- All theorems producible in at most `n` steps (breadth-first). -/
def theoremsUpTo : Nat → List Str
  | 0     => [[M, I]]
  | n + 1 =>
    let prev := theoremsUpTo n
    (prev ++ prev.flatMap next).eraseDups

/-- Theorems from `MI` in ≤ `n` steps, shortest first, as readable strings. -/
def showTheorems (n : Nat) : List String :=
  ((theoremsUpTo n).mergeSort (fun a b => a.length ≤ b.length)).map Str.show

end MIU
