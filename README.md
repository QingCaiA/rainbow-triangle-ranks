# Infinitely many rainbow quota thresholds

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
