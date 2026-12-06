import MIU

/-!
# Your playground

Open this file in Emacs (lean4-mode). `C-c C-i` toggles the goal view; look at the
infoview. Replace each `sorry` with a proof.
-/

open MIU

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
