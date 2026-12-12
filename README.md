# The Lou–Yu conjecture for k = 4, in Lean 4

A connected graph on at least `2k + 2` vertices is `k`-extendable if it has a matching of size `k` and every matching of size `k` extends to a perfect matching. It is minimally `k`-extendable if deleting any edge destroys this property. Lou and Yu conjectured in 2004 that a minimally `k`-extendable graph on at most `4k` vertices has minimum degree `k + 1`, `2k` or `2k + 1`.

This repository proves the conjecture for `k = 4`. The paper is [`paper/lou_yu_k4.pdf`](paper/lou_yu_k4.pdf) (6 pages).

## What is proved

| Theorem | Statement |
| --- | --- |
| `exists_degree_le` | A minimally `k`-extendable graph on at most `min(4k, 2k + 8)` vertices has a vertex of degree at most `2k + 1`. |
| `lou_yu_k4` | A connected minimally 4-extendable graph on at most 16 vertices has minimum degree 5, 8 or 9. |
| `lou_yu_k4_sharp` | The values 5, 8 and 9 all occur. |

`lou_yu_k4` has one hypothesis that is not proved here. It is the published theorem of Lou and Yu (2004) that a non-bipartite 4-extendable graph on at most 16 vertices has minimum degree at least 8:

```lean
(hLouYu2004 : ¬ IsBipartite G → ∀ v, 8 ≤ G.degree v)
```

The other two theorems have no extra hypotheses.

In Lean, `IsKExtendable` does not include connectedness or the bound `2k + 2`. The theorems assume connectedness where they need it. For connected graphs on at least `2k + 2` vertices with `k ≥ 1` the two versions of minimality agree, because Plummer's theorem implies that deleting one edge leaves the graph connected.

## What is new

The conjecture was known for `k = 2` and `k = 3` (Gan and Huang, 2026). For `k = 4`, published results cover graphs on at most 14 vertices and part of the case of 16 vertices. The rest of that case is new here. The paper gives the references.

The first version of this repository is from 25 November 2026 and used a longer proof. On 30 November 2026, A. Wadhawan announced a computer-assisted proof for `k ≤ 6` in [another repository](https://github.com/SoulSniper-V2/lou-yu-conjecture-k-le-6).

## Reading the proof

The new argument is in three files, which follow the paper closely.

| File | Contents |
| --- | --- |
| `LouYuK4/Codegree.lean` | Counting common neighbours in the complement (Section 3) |
| `LouYuK4/CriticalPair.lean` | Which pairs of vertices can be critical (Lemma 5) |
| `LouYuK4/UpperBound.lean` | Lemma 4 and the upper bound `2k + 1` (Theorem 3) |

The other files are supporting material.

| File | Contents |
| --- | --- |
| `LouYuK4/Defs.lean`, `LouYuK4/Basic.lean`, `LouYuK4/Tutte.lean` | Definitions, elementary lemmas, and Tutte's theorem in the form used here |
| `LouYuK4/KnownBounds.lean` | Plummer's lower bound `k + 1` (1980), and the case `k = 4`, at most 16 vertices, of Lou's theorem (1999) that the minimum degree is `k + 1` for bipartite graphs |
| `LouYuK4/Examples.lean` | The graphs that attain 5, 8 and 9 |
| `LouYuK4/Main.lean` | The main theorems |

## Checking it

Install Lean with `elan`, then run:

```sh
./verify.sh
```

The script builds the project, replays it through `leanchecker`, and checks that every declaration uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Use of AI

The proof, the Lean code and the paper were produced largely with AI systems (Claude and Gemini) under the author's direction. No expert in graph theory has reviewed them yet.
