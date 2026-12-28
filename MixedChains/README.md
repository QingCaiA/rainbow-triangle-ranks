# Rainbow quota thresholds for mixed packings of loose triangle paths

三角形松链的配额阈值与异长打包

For a given list of m target loose triangle paths (m ≥ 1, taking m copies of one path in the uniform case) and integers k ≥ 1, t ≥ 0 and f ≥ 0, with k labelled colours, consider the least nonnegative integer N for which, at every n ≥ N, every list of k nonnegative integer edge counts summing to n(n−1)/2 admits an exact edge colouring of the complete graph on n vertices for which one can delete at most t vertices and exclude at most f colours so that, using only the remaining vertices and colours, no vertex-disjoint packing containing one copy of each listed path remains with all edges of the packing mutually distinct in colour. For loose paths of five triangles at t = 0, the threshold has order k^(6/5) for (m, f) = (1, 0) and k^(8/7) for (2, 0) or (1, 1), as k → ∞. We also give an asymptotic order formula for lists of m loose triangle paths of bounded, possibly unequal lengths (each with at least three triangles), uniformly for sufficiently large k and max(m + f, t) ≤ c k with c > 0 sufficiently small depending on the length bound. This mixed formula excludes the case of a single three-triangle path with f = 0, for every t.

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

See [Wu and Yan](https://arxiv.org/pdf/2309.05606#page=2) and [the earlier budget framework](https://zenodo.org/records/25681083).

[数学报告](研究结论.md) · [复现和验收](复核与验收.md) · [Previous archive](https://zenodo.org/records/25142833)

Extract into a clean directory with file bytes preserved. The Lean sources match the checked versions. Public packaging omits private correspondence and local records. Paths, notes, checksums and offline packaging checks have been adapted for distribution. Historical module names identify earlier work. Existing notices are retained.
