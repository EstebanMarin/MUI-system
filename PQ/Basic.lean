/-!
# The pq-system (Hofstadter, *Gödel, Escher, Bach*, Chapter II)

Built with the same four layers as `MIU/` (see `recipe.html`).

* **Symbols:** `p`, `q`, `-`
* **Axiom schema:** `xp-qx-` is an axiom whenever `x` is a string of hyphens.
* **Rule:** if `xpyqz` is a theorem, so is `xpy-qz-`
  (`x`, `y`, `z` strings of hyphens).

Hofstadter's point: read `--p-q---` as "2 plus 1 equals 3".
-/

namespace PQ

/-! ## Layer 1: syntax -/

/-- The three symbols. `H` is the hyphen `-`. -/
inductive Sym where
  | P
  | Q
  | H
deriving DecidableEq, Repr

export Sym (P Q H)

abbrev Str := List Sym

/-- `n` hyphens in a row. The book's `x`, `y`, `z` become numbers. -/
def hy (n : Nat) : Str := List.replicate n H

def Sym.toChar : Sym → Char
  | P => 'p'
  | Q => 'q'
  | H => '-'

/-- Pretty-print `[H, H, P, H, Q, H, H, H]` as `"--p-q---"`. -/
def Str.show (s : Str) : String := String.ofList (s.map Sym.toChar)

#eval Str.show (hy 2 ++ [P, H, Q] ++ hy 2 ++ [H]) -- "--p-q---"

/-! ## Layer 2: one move -/

/-- The single rule: `xpyqz → xpy-qz-`. -/
inductive Step : Str → Str → Prop where
  | rule (x y z : Nat)
    : Step (hy x ++ [P] ++ hy y ++ [Q] ++ hy z)
        (hy x ++ [P] ++ hy y ++ [H, Q] ++ hy z ++ [H])

/-! ## Layer 3: theorems -/

/-- Theorems: the axioms (one for each number of hyphens `n`), closed under `Step`. -/
inductive Derivable : Str → Prop where
  /-- Axiom schema: `xp-qx-` with `x = n` hyphens. -/
  | ax (n : Nat) : Derivable (hy n ++ [P, H, Q] ++ hy n ++ [H])
  | step {s t : Str} : Derivable s → Step s t → Derivable t

/-- `--p-q---` (2 + 1 = 3) is an axiom. -/
example : Derivable [H, H, P, H, Q, H, H, H] := .ax 2

/-- `--p--q----` (2 + 2 = 4): the axiom for `n = 2`, then the rule once. -/
example : Derivable [H, H, P, H, H, Q, H, H, H, H] :=
  .step (.ax 2) (.rule 2 1 3)

/-! ## Helper lemmas (given)

The rule and the invariant are stated with `hy` and `++`, so layer 4 needs a few
facts about them. They are proved for you; read them, then use them. -/

theorem hy_succ (n : Nat) : hy (n + 1) = H :: hy n := rfl

theorem hy_succ' (n : Nat) : hy (n + 1) = hy n ++ [H] := List.replicate_succ' ..

theorem hy_length (n : Nat) : (hy n).length = n := List.length_replicate ..

/-- If two strings agree after their leading hyphens up to a non-hyphen `c`,
they had the same number of leading hyphens and the same rest. -/
theorem hy_cancel {a b : Nat} {c : Sym} (hc : c ≠ H) {r r' : Str}
    (h : hy a ++ c :: r = hy b ++ c :: r')
    : a = b ∧ r = r' := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa [hy] using h
      | succ b => simp [hy_succ] at h; simp [hy] at h; exact absurd h.1 hc
  | succ a ih =>
      cases b with
      | zero => simp [hy_succ] at h; simp [hy] at h; exact absurd h.1.symm hc
      | succ b =>
          simp [hy_succ] at h
          exact ⟨by have := (ih h).1; omega, (ih h).2⟩

/-- A string `x p y q z` determines its three hyphen counts. -/
theorem shape_inj {x y z x' y' z' : Nat}
    (h : hy x ++ [P] ++ hy y ++ [Q] ++ hy z = hy x' ++ [P] ++ hy y' ++ [Q] ++ hy z')
    : x = x' ∧ y = y' ∧ z = z' := by
  simp only [List.append_assoc, List.singleton_append] at h
  obtain ⟨hx, h⟩ := hy_cancel (by decide) h
  obtain ⟨hy', h⟩ := hy_cancel (by decide) h
  exact ⟨hx, hy', by simpa [hy_length] using congrArg List.length h⟩

/-! ## Layer 4: exercises -/

/-- Warm-up: derive `-p--q---` (1 + 2 = 3). Which axiom, then how many rule steps? -/
example : Derivable [H, P, H, H, Q, H, H, H] := by
  sorry

/-- **The invariant: the pq-system is addition.**
Every theorem has the shape `x p y q z` with `x + y = z`.

Plan (same as the MU proof):
* `induction h with`
* `ax n`: choose `x = n`, `y = 1`, `z = n + 1`. For the string equality try
  `simp [hy, List.replicate_succ']`; for the sum, `omega`.
* `step _ st ih`: `cases st with | rule x y z => ...`. From `ih` you get some
  `x' y' z'` with an equation between two `x p y q z` strings: `shape_inj` turns
  it into `x = x'`, `y = y'`, `z = z'` (try `obtain ⟨rfl, rfl, rfl⟩ := shape_inj heq`).
  Then choose `x`, `y + 1`, `z + 1`; `simp [hy_succ']` and `omega` finish. -/
theorem Derivable.adds {s : Str} (h : Derivable s)
    : ∃ x y z, s = hy x ++ [P] ++ hy y ++ [Q] ++ hy z ∧ x + y = z := by
  sorry

/-- Use the invariant: `-p-q---` would say 1 + 1 = 3, so it is not a theorem.
Hint: `intro h`, then `obtain ⟨x, y, z, heq, hsum⟩ := h.adds`, then `have := shape_inj heq`,
then `omega`. -/
example : ¬ Derivable (hy 1 ++ [P] ++ hy 1 ++ [Q] ++ hy 3) := by
  sorry

end PQ
