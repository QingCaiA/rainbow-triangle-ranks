# 查新、归属和失效边界

核对日为 2026 年 12 月 13 日。日期按预印本首版、讲义署期或公开仓库固定版本区分。同一研究系列中的不同提交不算独立验证。

## 结论

可核对的外部文献中，未找到在 Wu 与 Yan 所用逐色配额模型下给出任意深度松链成对定律、固定退化度二图无穷严格谱、松链不交并的冲突判据或这里的强制点线性判据的同题或更强结果。英文署名见 [Zhuo Wu 和 Jun Yan 的原文](https://arxiv.org/abs/2309.05606)。前作已有任意深度的上界和到八片为止的精确阶，因此本次单链新增的精确阶从九片起。本文对无穷谱和成对猜想给出肯定答案，两者都是本研究系列在母问题之内提出的具体目标。没有证据说原论文逐字提出了这两个猜想。

本次检索无法确立全球研究优先权、首次形式化或外部同行评审。以下分别比较结论、方法和形式化。本文也没有解决一般图的精确增长阶问题。

## 原始问题及前向来源

| 时间和原始来源 | 已有工作及量词 |
|---|---|
| 2019-03-11，[Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) | 逐色规定边数，要求无彩虹三角形的 Gallai 实现。最早的母题之一 |
| 2019-10-30，[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) | 改进三角形的上下界，多种大小混用的困难配额已有先例 |
| 2023-03-19，[Yan 单作预印本](https://arxiv.org/abs/2303.10748) | 三角形阶，页面记录后来撤回并并入合著稿 |
| 署期 2023-05-19，[Yan 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) | 末页问退化度二图的增长阶。前部讲义定义限连通图，不能据此否定合著稿一般简单图的范围。署期无法证明首次上线日 |
| 2023-09-11 16:41 UTC，[Wu、Yan 合著稿](https://arxiv.org/abs/2309.05606)，[定义 1.3 与问题 1.5](https://arxiv.org/pdf/2309.05606v1#page=2) | 一般简单图，固定正整数颜色数。每个足够大的完整阶数、每个有序非负整数配额、存在一次实现。第 1 页的彩虹要求全部目标边异色。引理 1.4 给子图反单调性，定理 1.9 的退化度二通界从线性到三角形阶。单靠反单调性不能把短链下界传给长链 |

## 本系列逐项比较

下列都是 QingCaiA 的 2026 年 12 月 13 日系列版本。检查了 66、78、86、88、91 的提交和检查日志，对照了源文件摘要。与本文直接共用的代码另有 [输入清单](verification/upstream.tsv) 和 [条带分配清单](verification/stripe.tsv)。

| 前作与定位 | 和本次结论的关系 |
|---|---|
| [七点链](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) | 单份三片链是有对数修正的 $4/3$ 次幂。成对式只从 $r=2$ 开始 |
| [第 78 轮](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c)，[第 86 轮](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) | 四、五片 $6/5$，六片 $8/7$。逐层标记、双端计数、低度抽样、颜色表、带禁集的接片和共同锚点均有前身。固定禁集常数不能随意外推 |
| [第 91 轮固定版](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6)，[递归上界](https://github.com/QingCaiA/rainbow-chain-recursion/blob/8c1704040448424f5b90110119cc6fc97934f4d6/Rainbow/Recursive.lean)，[临界长度](https://github.com/QingCaiA/rainbow-chain-recursion/blob/8c1704040448424f5b90110119cc6fc97934f4d6/Rainbow/Critical.lean) | 已有任意 $r$ 的单链上界，第七片 $8/7$、第八片 $10/9$ 的精确阶。直接使用其支付及上界。下界从有限层数推进到任意层数，需要随深度变化的预算、多个尺度的统一排除估计，以及可在任意排列的秩之间延伸的路径。单独的上界指数趋于一无法推出谱分离 |
| [第 88 轮](https://github.com/QingCaiA/rainbow-coherent-cores/tree/556e2bab3cccbe0bee821fff1ee0ef7c1fad3c63) | 已定义三角形强制点和两种边集，给出一层、两层的任意图限制。本文把它们推广到任意轮次，给出持久性、松链不交并的充要条件，解决三个强制点形成三角形的线性阶 |
| [第 66 轮](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3)，[第 69 轮](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16) | 第 66 轮已提供 $2k$ 两组星的实现。本文线性上界是对该实现的结构推论。第 69 轮关于多片花瓣的结论已有相关线性例。这里额外使用左侧顶点的固定副色，能处理仅有两片私有三角形的圈和每点另挂一片的三角形 |
| [第 90 轮](https://github.com/QingCaiA/rainbow-interface-stability/tree/1dbd70a7e80ab86d42fc76e1207bafc56f634d1d) | 单一向量、删点后找根和避开已用颜色的递归强迫在其他接合问题上有先例。此处让同一配额支持奇长链和可重复接出的双臂 |
| [第 77、80、81、84、88 轮的回归](REGRESSION.md) | 重复分量、桥端点、共同邻点和缺边扩张会使只观察局部信息的规则失效。本次没有把删叶深度当作一般图的完整不变量 |

**新增结论与方法的边界。** 以所有固定深度的下界为主要贡献。抽样框架来自短链证明，新增的是保持尺度的任意表长版本、按第一次失败建立全秩序列、额外小色组的锚点、倒序实际路径延伸，以及一次实现中的不交分量拼装。比值极限是这些界的直接推论。线性判据由先前实现推导。有限计算和内核验证单独记录。

## 相近术语和更强形式

* [Sudakov、Volec，2015-04-23](https://arxiv.org/abs/1504.06176) 研究小色类下强迫彩虹图。其按全局最大色类线性限制的充分条件不直接适用于这里 $n$ 超线性于 $k$ 时的平均色类大小。
* [友谊图反 Ramsey 数，2024-11-13](https://arxiv.org/abs/2411.08475)和[不交三角形反 Ramsey 数，2025-06-08](https://arxiv.org/abs/2506.07115)指定恰用多少种颜色。这里给出每一种颜色的边数，且允许零。
* [顶点不交彩虹三角形，2025-10-02](https://arxiv.org/abs/2510.01880)与[指定长度不交彩虹奇圈，2026-12-01](https://arxiv.org/abs/2612.12595)涉及最小颜色度。后一篇也研究整个并全局彩虹。其颜色度条件随顶点数线性增长，本问题的困难实现只有次线性于顶点数的颜色总量。
* 并行删叶属于经典核分解，参见 [Batagelj、Zaveršnik](https://arxiv.org/abs/cs/0202039) 和 [Jiang、Mitzenmacher、Thaler，2013-02-27](https://arxiv.org/abs/1302.7014)。本次需要的是选哪一组边、每轮幸存边的配额含义以及何时有匹配下界。
* [Google DeepMind 公开形式化](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606)已有原题定义、三角形阶、退化度二上界和一般下界。仅作比较，未引入其源码。本文不认领母问题首次形式化。

## 检索记录与限制

按标题、作者、arXiv 号和题中定义回查，并在证明完成后再次组合检索。网页、arXiv 题名及全文检索用过下列词组的不同拼写或交叉组合。

* colour distribution sequence、prescribed colour class sizes、rainbow H-free、Gallai、g(H,k)、2-degenerate、infinite spectrum、power threshold
* loose triangle chains、triangular snake、cactus、disjoint union、prescribed multiplicities、rainbow odd cycles、anti-Ramsey、peeling、hub、minimum colour degree
* 逐色配额、彩虹图、松链、指定边数、颜色分布、阈值

对照 [Wu 的主页](https://warwick.ac.uk/fac/sci/maths/people/staff/wu/) 与 [Yan 的主页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/)。检索 [DataCite](https://api.datacite.org/dois/10.48550/arXiv.2309.05606?include=citations) 和 [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2309.05606) 时没有获得有效的后向引文列表。OpenAlex 标识未充分核实，Semantic Scholar 遇到 429，Crossref 题名检索前十项未匹配。不能据此断言没有引用。GitHub 匿名仓库检索使用 rainbow quota、rainbow threshold、2309.05606 与 language:Lean 等条件，仓库元数据检索漏掉了已知正例，所以也按固定路径核对公开代码。新近上传、未索引、付费、不同语言、不同命名和未公开结果仍可能遗漏。未进行期刊投稿或联系作者。
