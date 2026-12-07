# MIU system in Lean 4

The MIU formal system from Chapter I of Hofstadter's *Gödel, Escher, Bach*, written in Lean 4.

- **Axiom:** `MI`
- **Rule I:** `xI → xIU`
- **Rule II:** `Mx → Mxx`
- **Rule III:** `xIIIy → xUy`
- **Rule IV:** `xUUy → xy`

Can you derive `MU`?

## Layout

| File | Contents |
|---|---|
| `MIU/Basic.lean` | Letters, strings, the `Step` rules, `Derivable` |
| `MIU/Examples.lean` | Worked derivations (e.g. `MI → … → MUIU`) |
| `MIU/Explore.lean` | `next`, `showTheorems`: generate theorems by computation; `isTheorem`: a decision procedure |
| `MIU/Impossible.lean` | **Spoiler:** proof that `MU` is not derivable |
| `Playground.lean` | Scratch area and exercises |
| `PQ/Basic.lean` | The pq-system (GEB ch. II), same recipe; exercise: prove it is addition |
| `explainer.html`, `recipe.html` | Diagram explainers: the MIU system, and the general recipe |

## Build

Requires [elan](https://github.com/leanprover/elan). No Mathlib.

```sh
lake build
```

## How this code was built, step by step

The path from the book's description to the Lean code.

### 1. List the book's concepts and pick a Lean feature for each

| Book | Question | Lean |
|---|---|---|
| letters M, I, U | fixed, closed set of options? | `inductive` with 3 constructors |
| strings like `MIUUI` | sequence of letters? | `List Letter` |
| rules | turn one string into another, maybe in several ways? | relation `Str → Str → Prop` |
| axiom `MI` + theorems | everything reachable from `MI`? | `inductive`: "start here, then take steps" |

### 2. The alphabet

```lean
inductive Letter where
  | M | I | U
  deriving DecidableEq, Repr
```

Exactly three values, so no other characters can ever appear.

### 3. Strings

```lean
abbrev Str := List Letter
```

### 4. First rule, as a test of the design

A rule is a **relation**, not a function: rule III can apply at several places in `MIIIIII`.
The book's `xI` ("some string `x`, then `I`") becomes `x ++ [I]`, with `x` as a parameter.

```lean
inductive Step : Str → Str → Prop where
  | rule1 (x : Str) : Step (x ++ [I]) (x ++ [I, U])

example : Step [M, I] [M, I, U] := .rule1 [M]   -- test immediately
```

### 5. The other three rules

| Book | Lean |
|---|---|
| `Mx → Mxx` | `Step (M :: x) (M :: (x ++ x))` |
| `xIIIy → xUy` | `Step (x ++ [I,I,I] ++ y) (x ++ [U] ++ y)` |
| `xUUy → xy` | `Step (x ++ [U,U] ++ y) (x ++ y)` |

### 6. Axiom and theorems

"MI is a theorem; a rule applied to a theorem gives a theorem" is a recursive definition:

```lean
inductive Derivable : Str → Prop where
  | mi : Derivable [M, I]
  | step {s t} : Derivable s → Step s t → Derivable t
```

### 7. Check against the book

Reproduce `MI → MII → MIIII → MIIIIU → MUIU` (see `MIU/Examples.lean`).
If it compiles, the definitions match the book.

### 8. Make it computable

`Step` can check a step but can't list them. Ordinary functions (`rule1?` … `rule4?`, `next`,
`theoremsUpTo`) generate theorems for `#eval` (see `MIU/Explore.lean`).

### 9. Solve the puzzle by reasoning about the system

1. Experiment: `#eval showTheorems 5`.
2. Spot the pattern: the number of `I`s is never a multiple of 3. `MU` has 0.
3. Check each rule: I and IV keep the count, II doubles it, III subtracts 3. None makes a multiple of 3.
4. Prove it: `countI`, a lemma for `++`, preservation per `Step` (`cases` + `omega`),
   induction on `Derivable`, contradiction for `MU` (see `MIU/Impossible.lean`).

Diagrams of all this: open `explainer.html` in a browser.
The general recipe (for MIU, the pq-system, or any formal system): open `recipe.html`.
