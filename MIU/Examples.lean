import MIU.Basic

/-!
# Example derivations

Each `.step h (.ruleN ...)` says: "from theorem `h`, apply rule N".
Lean checks that the rule really produces the claimed string.
-/

namespace MIU

/-- `MI → MII` by rule II with `x = I`. -/
theorem derive_MII : Derivable [M, I, I] :=
  .step .mi (.rule2 [I])

/-- `MII → MIIII` by rule II with `x = II`. -/
theorem derive_MIIII : Derivable [M, I, I, I, I] :=
  .step derive_MII (.rule2 [I, I])

/-- `MI → MIU` by rule I with `x = M`. -/
theorem derive_MIU : Derivable [M, I, U] :=
  .step .mi (.rule1 [M])

/-- Hofstadter's sample derivation from the book:
`MI → MII → MIIII → MIIIIU → MUIU` -/
theorem derive_MUIU : Derivable [M, U, I, U] :=
  have h1 : Derivable [M, I, I]             := .step .mi (.rule2 [I])
  have h2 : Derivable [M, I, I, I, I]       := .step h1  (.rule2 [I, I])
  have h3 : Derivable [M, I, I, I, I, U]    := .step h2  (.rule1 [M, I, I, I])
  have h4 : Derivable [M, U, I, U]          := .step h3  (.rule3 [M] [I, U])
  h4

/-- Same thing in tactic mode, working *backwards* from the goal. -/
example : Derivable [M, U, I, U] := by
  apply Derivable.step (s := [M, I, I, I, I, U]) _ (.rule3 [M] [I, U])
  apply Derivable.step (s := [M, I, I, I, I])    _ (.rule1 [M, I, I, I])
  apply Derivable.step (s := [M, I, I])          _ (.rule2 [I, I])
  apply Derivable.step (s := [M, I])             _ (.rule2 [I])
  exact .mi

/-- A long detour that uses rules II, III and IV:
`MI → MII → MIIII → MIIIIIIII → MUIIIII → MUUII → MII`. -/
theorem derive_MII_via_UU : Derivable [M, I, I] :=
  have h1 : Derivable [M, I, I]                         := .step .mi (.rule2 [I])
  have h2 : Derivable [M, I, I, I, I]                   := .step h1 (.rule2 [I, I])
  have h3 : Derivable [M, I, I, I, I, I, I, I, I]       := .step h2 (.rule2 [I, I, I, I])
  have h4 : Derivable [M, U, I, I, I, I, I]             := .step h3 (.rule3 [M] [I, I, I, I, I])
  have h5 : Derivable [M, U, U, I, I]                   := .step h4 (.rule3 [M, U] [I, I])
  have h6 : Derivable [M, I, I]                         := .step h5 (.rule4 [M] [I, I])
  h6

end MIU
