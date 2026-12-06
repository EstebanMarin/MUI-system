/-!
# The MIU system (Hofstadter, *Gödel, Escher, Bach*, Chapter I)

A formal system over the alphabet `{M, I, U}`.

* **Axiom:** `MI`
* **Rule I:**   `xI  → xIU`     (if a string ends in `I`, you may append `U`)
* **Rule II:**  `Mx  → Mxx`     (double everything after the `M`)
* **Rule III:** `xIIIy → xUy`   (replace any `III` with `U`)
* **Rule IV:**  `xUUy → xy`     (delete any `UU`)

**The MU puzzle:** can you produce `MU`?
-/

namespace MIU

/-- The three symbols of the system. -/
inductive Letter where
  | M
  | I
  | U
deriving DecidableEq, Repr, Inhabited

export Letter (M I U)

/-- A string of the MIU system is just a list of letters, e.g. `[M, I, U]`. -/
abbrev Str := List Letter

def Letter.toChar : Letter → Char
  | M => 'M'
  | I => 'I'
  | U => 'U'

/-- Pretty-print `[M, I, U]` as `"MIU"`. -/
def Str.show (s : Str) : String := String.ofList (s.map Letter.toChar)

instance (priority := high) : ToString Str := ⟨Str.show⟩
instance (priority := high) : Repr Str := ⟨fun s _ => Str.show s⟩

/-- Parse `"MIU"` into `some [M, I, U]`. Any character other than M/I/U makes
the whole parse fail with `none`, e.g. `Str.parse "MIXU" = none`. -/
def Str.parse (s : String) : Option Str :=
  s.toList.mapM
    fun
    | 'M' => some M
    | 'I' => some I
    | 'U' => some U
    | _ => none

/-- One application of one of the four rules turns `s` into `t`. -/
inductive Step : Str → Str → Prop where
  /-- Rule I: `xI → xIU` -/
  | rule1 (x : Str) : Step (x ++ [I]) (x ++ [I, U])
  /-- Rule II: `Mx → Mxx` -/
  | rule2 (x : Str) : Step (M :: x) (M :: (x ++ x))
  /-- Rule III: `xIIIy → xUy` -/
  | rule3 (x y : Str) : Step (x ++ [I, I, I] ++ y) (x ++ [U] ++ y)
  /-- Rule IV: `xUUy → xy` -/
  | rule4 (x y : Str) : Step (x ++ [U, U] ++ y) (x ++ y)

#check Step [M,I] [M, I, U]

#check (Step.rule1 [M] : Step [M, I] [M, I, U])  -- a proof of it

/-- The *theorems* of the MIU system: everything reachable from the axiom `MI`. -/
inductive Derivable : Str → Prop where
  /-- The axiom. -/
  | mi : Derivable [M, I]
  /-- If `s` is a theorem and a rule turns `s` into `t`, then `t` is a theorem. -/
  | step {s t : Str} : Derivable s → Step s t → Derivable t

end MIU
