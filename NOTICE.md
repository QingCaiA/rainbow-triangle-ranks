# 许可、归属与依赖

QingCaiA，2026 年 12 月 13 日。OpenAI Codex 参与数学研究、证明、Lean 形式化、代码、实验、核验、文献比较和文稿编写。未经独立同行评审。

* 本仓库代码、验证工具和配置按 [MIT](LICENSE) 发布。所复用的 QingCaiA 代码均有相同的 MIT 许可证，已保留原始版权与许可全文。
* 论文、插图、说明及报告由 QingCaiA 按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 授权，见[法律文本](https://creativecommons.org/licenses/by/4.0/legalcode.zh-hans)。再用时请署名、链接[本仓库](https://github.com/QingCaiA/rainbow-triangle-ranks)和许可证，并说明改动。旧成果的说明和证明沿用同一署名许可，本文使用新符号组织，增加任意深度下界和结构定理。
* 外部论文和软件包各按原作者条款授权。没有随库分发 Lean 工具链、第三方依赖源码、编译缓存或外部论文全文。下表给出外部依赖及许可证，精确版本见 [manifest](lake-manifest.json)。

## 代码来源

[上游文件及 SHA-256](verification/upstream.tsv) 覆盖 106 个文件，[两组星证明摘录](verification/stripe.tsv) 另列逐段行号。[主张对照](CLAIMS.md) 区分本次的数学结论与继承部分。

* [rainbow-long-chains，0877003](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) 提供基础定义、计数、松链归纳路和嵌入、清单、内核重放等。其 [NOTICE](https://github.com/QingCaiA/rainbow-long-chains/blob/0877003a3e5f5ca456f42eb518d28d2305a2a0be/NOTICE.md) 记录更早的 MIT 来源。本次去掉 Run 的一个无用导入，调整核验脚本以支持同进程两阶段编译及逐文件摘要检查。
* [rainbow-chain-recursion，8c17040](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6) 的 Ledger、Batches、Indices、Layers、Widths、Trim、Recursive、Targets 八个 Lean 模块逐字节复用。Upper92 的构造部分改自 Recursive。本文沿用该上界和关于单链目标的刻画。
* [rainbow-defect，b2be428](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3) 提供 LinearLower 和 Stripe66 用到的支付、排序、染色引理。后者保留必要片段并重命名部分命名空间。
* [rainbow-coherent-cores，556e2ba](https://github.com/QingCaiA/rainbow-coherent-cores/tree/556e2bab3cccbe0bee821fff1ee0ef7c1fad3c63) 的 Triangle88、Double88、Applications88 是 Peel92、Upper92、Linear92 中定义和三角形局部论证的来源。图实验部分借用其 inspect_graph.py 的输入及样例生成函数。
* 带 92 后缀的模块包含本次证明及改写。Sample、Scan、Compare、Direct、Mass 泛化第 86 轮的 Register 至 Dense。Window、Relay、Pairs、AnchorPorts、Extra 泛化同一来源的窗口、双侧计数、超额及第三组论证。Board 使用 Run、Depth 的延伸与预算方法，Walk、Summit 发展实际路径倒序接合。Funds、Quota、Round、Law 改写以前的整数分配、舍入、最小起点和幂次比较。此前固定高度、锚点和分档的方法另见 [查新](PRIORITY.md)。原有方法、已有阈值和直接推论均未主张独立首创。

## 外部依赖

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
