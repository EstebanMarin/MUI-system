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
| `MIU/Explore.lean` | `next`, `showTheorems`: generate theorems by computation |
| `MIU/Impossible.lean` | **Spoiler:** proof that `MU` is not derivable |
| `Playground.lean` | Scratch area and exercises |

## Build

Requires [elan](https://github.com/leanprover/elan). No Mathlib.

```sh
lake build
```
