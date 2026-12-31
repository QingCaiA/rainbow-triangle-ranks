# Loose triangle paths and rainbow disjoint unions

[中文](README.zh-CN.md)

Loose triangle paths give infinitely many distinct growth rates for rainbow quota thresholds. The extensions consider mixed targets. A rainbow copy must use distinct edge colours across all components.

| Study | Result and scope |
| --- | --- |
| [Paired growth rates](#base-results) | For each fixed integer r ≥ 2, loose paths with 2r and 2r + 1 triangles have the same threshold order. |
| [Mixed loose paths](MixedChains/README.md) | The mixed formula covers bounded lengths of at least three triangles under the stated budget limits. It excludes a single three-triangle path with no colour exclusions, for every vertex budget. |
| [A path and a book](ChainsAndBooks/README.md) | The disjoint union of a five-triangle loose path and a three-page book has threshold of order $k^{6/5}$. |
| [Bridged triangles and books](BridgeBooks/README.md) | Two disjoint copies of the specified eight-vertex graph have threshold of order $(k^4/\ln k)^{1/3}$, both alone and with one additional disjoint three-page book. |

<details>
<summary>Study notes, verification scope and version history</summary>

## [Rainbow avoidance for disjoint copies of a bridged triangle graph and books](BridgeBooks/README.md)

两份桥接三角形图与三页书不交并的彩虹配额阈值阶

Let D have eight vertices and exactly the edges of triangles 012, 034 and 567 together with edge 05. Let B_t consist of t triangles sharing a common edge with distinct third vertices. Both two disjoint copies of D and their disjoint union with B_3 have threshold of order (k^4/ln k)^(1/3). More generally, for fixed m ≥ 2 and t ≥ 1, the disjoint union of m copies of D and r copies of B_t has threshold of order min{(k^4/ln k)^(1/3), (k³/r)^(1/2)}, uniformly for sufficiently large k and 1 ≤ r ≤ εk for some ε > 0 depending on m and t.

The threshold is the least nonnegative integer N such that for every n ≥ N every labelled nonnegative integer k-vector summing to n choose two can be realized as exact edge-colour counts on the complete graph of order n while avoiding a non-induced copy with all its edges pairwise different in colour, including across components.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

[Report and source](BridgeBooks/README.md) · [Previous snapshot](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/70cb594f1b5072a38a031e71a19ff4efe3af138e)

---

## [Rainbow quota thresholds for a loose triangle path and disjoint books](ChainsAndBooks/README.md)

三角形松链与书图点不交并的全局彩虹配额阈值

For the disjoint union of a five-triangle loose path and a three-page book, consider the least N such that for every n ≥ N each list of k labelled nonnegative integers summing to n(n−1)/2 admits an edge-colouring of the complete graph on n vertices with those counts and no rainbow copy. All 22 target edges must be distinct in colour for a copy to count. The threshold is Θ(k^(6/5)) as k grows. The lower bound uses one realizable list for each sufficiently large k. The threshold theorem is formalized in Lean.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

[Report and source](ChainsAndBooks/README.md) · [Previous snapshot](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/04cd7ed93515a7ad71e5d5ead9dccead1574d04e)

---

## [Rainbow quota thresholds for mixed packings of loose triangle paths](MixedChains/README.md)

三角形松链的配额阈值与异长打包

For a given list of m target loose triangle paths (m ≥ 1, taking m copies of one path in the uniform case) and integers k ≥ 1, t ≥ 0 and f ≥ 0, with k labelled colours, consider the least nonnegative integer N for which, at every n ≥ N, every list of k nonnegative integer edge counts summing to n(n−1)/2 admits an exact edge colouring of the complete graph on n vertices for which one can delete at most t vertices and exclude at most f colours so that, using only the remaining vertices and colours, no vertex-disjoint packing containing one copy of each listed path remains with all edges of the packing mutually distinct in colour. For loose paths of five triangles at t = 0, the threshold has order k^(6/5) for (m, f) = (1, 0) and k^(8/7) for (2, 0) or (1, 1), as k → ∞. We also give an asymptotic order formula for lists of m loose triangle paths of bounded, possibly unequal lengths (each with at least three triangles), uniformly for sufficiently large k and max(m + f, t) ≤ c k with c > 0 sufficiently small depending on the length bound. This mixed formula excludes the case of a single three-triangle path with f = 0, for every t.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[数学报告](MixedChains/研究结论.md) · [Verification](MixedChains/复核与验收.md) · [Previous snapshot](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a)

</details>

## Base results

**Infinitely many rainbow quota thresholds**

[中文成果说明](README.zh-CN.md) · [Full proof in Chinese](PAPER.md) · [Claim index](CLAIMS.md) · [Literature comparison](PRIORITY.md) · [Lean log](verification/check.txt)

**Loose chains of triangles give infinitely many strictly separated growth rates among fixed graphs of degeneracy two.** Write $T_m$ for the graph on $0,\ldots,2m$ with all three edges on $\{2i,2i+1,2i+2\}$ for each $0\le i<m$. For each fixed integer $r\ge2$ we prove

$$
 g(T_{2r},k)=\Theta_r(k^{1+1/(2r+1)}),\qquad
 g(T_{2r+1},k)=\Theta_r(k^{1+1/(2r+1)}).
$$

For any fixed $r<s$, either threshold from pair $s$ divided by either threshold from pair $r$ tends to zero. See [fixed and infinite](Rainbow/Results92.lean) and [spectrum](Rainbow/Law92.lean).

We use [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2). Fix $H$ first. The threshold is the least $N$ such that for every $n\ge N$ and every ordered vector of $k$ nonnegative integers totalling $\binom n2$, some edge colouring of $K_n$ realizes each count and avoids a rainbow $H$. Extra host edges are allowed. All edges in a copy must have distinct colours, even across components. The Lean development allows start zero. All thresholds appearing in the ratios exist for positive $k$.

## What changes at odd lengths

[Earlier work](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6) gives the upper bound $(16r+11)k^{1+1/(2r+1)}$ for every $m\ge 2r$ and settles lengths seven and eight. The first previously undetermined single length addressed here is nine. Our lower bound works at arbitrary depth.

One feasible distribution forces all the positive extension ranks from one to $r$. Each rank class contains a large set of rows. Even after choosing half of two such sets, we can link two rows while respecting individual lists of forbidden vertices and colours at the receiving end. We descend from rank $r$, recording a different actual rainbow path for each reachable row and keeping a common anchor in reserve. At its rank $s$ the path can go to the anchor. Its endpoints can now supply $r$ and $s$ further triangles. This gives at least $(r-s)+1+r+s=2r+1$ triangles in every realization of the distribution.

## A finite graph test

Mark a vertex if its triangles have no common incident edge. Keep triangle edges whose two ends are marked. Each round simultaneously removes vertices of current degree at most one. If two distinct undirected edges survive $r-2$ rounds, we get the same [upper bound](Rainbow/Upper92.lean) on the true threshold for any fixed target. Separately, a nonempty minimum-degree-two subgraph induced on a subset of marked vertices gives [linear growth](Rainbow/Linear92.lean), even if its edges belong to no triangles.

![A single seven-triangle chain, an eight-triangle chain and two disjoint seven-triangle chains after two simultaneous leaf-removal rounds](rank.svg)

For a disjoint union of chains, take the largest $r\ge2$ such that some component has at least $2r$ triangles or two components each have at least $2r-1$. **Whenever this index exists, it gives the exact growth rate.** In particular two copies of $T_7$ drop from the single-copy exponent $8/7$ to $10/9$. See [classification](Rainbow/Results92.lean) and [recognize](Rainbow/Compute92.lean). We do not classify all graphs of degeneracy two or determine optimal leading constants.

## Verification

Use Lean 4.19.0 (commit 6caaee842e94), Python 3.12 and the nine package revisions in [lake-manifest.json](lake-manifest.json). For an existing populated Lake package directory with compiled dependencies, run

~~~sh
python verify.py --packages /path/to/packages
python inspect_rank.py --check
python inspect_rank.py --chains 9 9
~~~

Alternatively, inside a fresh checkout with the pinned toolchain available, obtain the listed dependencies and their build files with `lake exe cache get`, then run `python verify.py`. No project build products are needed at entry. `--record` writes a new log on success. The optional `--await-final` flag is for development. It allows a pause after building a fixed prefix in the same fresh directory and verifies that its exact sources still match before proceeding. Normal verification runs both stages consecutively.

[verify.py](verify.py) checks committed package revisions, tracked changes, source exclusions and audit coverage. All 130 project modules compile one at a time with warnings fatal. [Audit.lean](Audit.lean) prints the main definitions and proofs, checks 549 public named results and collects transitive axioms across all 2,502 distinct declarations. The only axioms used are `propext`, `Quot.sound` and `Classical.choice`. [Replay.lean](Replay.lean) replays all project declarations, including 2,001 theorem declarations, in a fresh environment with only external imports. Three duplicate generated theorems were checked for identical statements and proof terms. [Verification inputs and results](verification/check.txt) · [Finite diagnostics](REGRESSION.md). No external computation supplies a proof.

The finite Boolean tests are mathematical definitions marked `noncomputable` to avoid compiler-generated auxiliary code in kernel replay. They have proved equivalences. The Python companion is a separate implementation for diagnostics.

QingCaiA · 13 December 2026. OpenAI Codex contributed to research, proofs, formalization, verification and writing. No independent peer review or global priority claim. [MIT for code, CC BY 4.0 for the paper and exposition](NOTICE.md).
