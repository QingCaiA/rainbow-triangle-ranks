# Rainbow quota thresholds for a loose triangle path and disjoint books

三角形松链与书图点不交并的全局彩虹配额阈值

For the disjoint union of a five-triangle loose path and a three-page book, consider the least N such that for every n ≥ N each list of k labelled nonnegative integers summing to n(n−1)/2 admits an edge-colouring of the complete graph on n vertices with those counts and no rainbow copy. All 22 target edges must be distinct in colour for a copy to count. The threshold is Θ(k^(6/5)) as k grows. The lower bound uses one realizable list for each sufficiently large k. The threshold theorem is formalized in Lean.

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

QingCaiA · [Previous archive](https://zenodo.org/records/25711330)

## Reading guide

The quota model follows [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606#page=2). Requiring different colours even between components matters. The single list is chosen before the edge colouring.

### 五片松链与三页书

[Report](研究结论.md) · [Lean](Lean/Rainbow.lean) · [Verification or companion evidence](验收与复验.md)

From the release directory with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 复验.py
~~~

## Scope and reuse

This archive contains the new module or modules of the series. The links above point to the relevant verification instructions and inherited inputs. Archived Lean checks refer to the supplied formal statements and their assumptions. Rechecking the archive does not rerun every Lean build. Where used, LEAN_BIN denotes the selected distribution’s bin directory and LEAN_PACKAGES the directory of prebuilt Lake packages. Paths in the verification guides have been made portable. The original Lean files are unchanged.

Earlier and third-party materials retain their notices. See the associated Zenodo record for licensing.
