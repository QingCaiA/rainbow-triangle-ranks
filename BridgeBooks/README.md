# Rainbow avoidance for disjoint copies of a bridged triangle graph and books

两份桥接三角形图与三页书不交并的彩虹配额阈值阶

Let D have eight vertices and exactly the edges of triangles 012, 034 and 567 together with edge 05. Let B_t consist of t triangles sharing a common edge with distinct third vertices. Both two disjoint copies of D and their disjoint union with B_3 have threshold of order (k^4/ln k)^(1/3). More generally, for fixed m ≥ 2 and t ≥ 1, the disjoint union of m copies of D and r copies of B_t has threshold of order min{(k^4/ln k)^(1/3), (k³/r)^(1/2)}, uniformly for sufficiently large k and 1 ≤ r ≤ εk for some ε > 0 depending on m and t.

The threshold is the least nonnegative integer N such that for every n ≥ N every labelled nonnegative integer k-vector summing to n choose two can be realized as exact edge-colour counts on the complete graph of order n while avoiding a non-induced copy with all its edges pairwise different in colour, including across components.

Research software and technical report. The verification notes specify the scope of formal proofs, finite checks and written arguments. AI systems assisted with research, drafting and review. This record makes no claim of priority or human peer review.

QingCaiA · [Previous version](https://zenodo.org/records/25748770)

For the definition of the threshold, see [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606#page=2).

## 报告与复算

每个目录可单独阅读。进入对应目录后运行表中的命令。软件包保留各阶段的记号，后续章节更新的结论优先。

|专题|正文|核验范围|离线检查|
|---|---|---|---|
|桥接三角形和书图|[正文](Bridges/研究结论.md)|[核验](Bridges/验收.md)|`python -B -X utf8 复验.py`|

表中命令复算有限数据或检查随附记录。完整 Lean 重编请按核验章节操作。原始报告内的验收次数指研究阶段。此版逐文件核对所附 Lean 源码，未重新执行全部内核重放。原始验收日志中的本机路径已作替换。涉及脚本默认值与日志路径变动时，PublicNormalization.json 给出变更前后的散列。内部审查对话不随包分发。

Upstream notices and licences are retained in their respective directories. See also the licence information in the associated Zenodo record.
