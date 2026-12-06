import MIU.Basic

/-!
# Solution to the MU puzzle: `MU` is **not** a theorem

Spoiler for the end of Chapter I / the "Aria with Diverse Variations" discussion.

Idea (thinking *about* the system, not *in* it): look at the number of `I`s.
* Rule I and rule IV don't change it.
* Rule II doubles it.
* Rule III subtracts 3.

Start: `MI` has 1 `I`. Neither doubling nor subtracting 3 can turn a number that
is *not* a multiple of 3 into one that is. But `MU` has 0 `I`s, and 3 ∣ 0.
-/

namespace MIU

/-- Number of `I`s in a string. -/
def countI : Str → Nat
  | []      => 0
  | I :: s  => countI s + 1
  | M :: s  => countI s
  | U :: s  => countI s

@[simp] theorem countI_nil : countI [] = 0 := rfl
@[simp] theorem countI_cons_M (s : Str) : countI (M :: s) = countI s := rfl
@[simp] theorem countI_cons_I (s : Str) : countI (I :: s) = countI s + 1 := rfl
@[simp] theorem countI_cons_U (s : Str) : countI (U :: s) = countI s := rfl

@[simp] theorem countI_append (s t : Str) : countI (s ++ t) = countI s + countI t := by
  induction s with
  | nil => simp
  | cons a s ih => cases a <;> simp [ih] <;> omega

/-- Each rule preserves "number of `I`s is not a multiple of 3". -/
theorem Step.preserves {s t : Str} (h : Step s t) (hs : countI s % 3 ≠ 0) :
    countI t % 3 ≠ 0 := by
  cases h <;> simp at hs ⊢ <;> omega

/-- **The invariant**: every theorem has a number of `I`s not divisible by 3. -/
theorem Derivable.invariant {s : Str} (h : Derivable s) : countI s % 3 ≠ 0 := by
  induction h with
  | mi => decide
  | step _ st ih => exact st.preserves ih

/-- **The MU puzzle has no solution.** -/
theorem MU_not_derivable : ¬ Derivable [M, U] :=
  fun h => h.invariant rfl

end MIU
