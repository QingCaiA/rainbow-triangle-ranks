# 彩虹松链的成对律和无穷增长阶

[论文与完整中文证明](PAPER.md)　[定理到 Lean 对照](CLAIMS.md)　[查新](PRIORITY.md)　[核验日志](verification/check.txt)　[English](README.md)

**固定图的真实逐色配额阈值有无穷多种严格分离的增长阶。** 取 $T_m$ 的点为 $0,\ldots,2m$，每个三元组 $\{2i,2i+1,2i+2\}$ 构成一片三角形，$0\le i<m$。我们证明对每个固定整数 $r\ge2$，

$$
g(T_{2r},k)=\Theta_r\!\left(k^{1+1/(2r+1)}\right),\qquad
g(T_{2r+1},k)=\Theta_r\!\left(k^{1+1/(2r+1)}\right).
$$

[fixed](Rainbow/Results92.lean) 给出常数及所有充分大整数 $k$ 的量词。[spectrum](Rainbow/Law92.lean) 证明任取两个固定档位 $r<s$，后一档任选一图的最小起点除以前一档任选一图的最小起点，极限为零。[infinite](Rainbow/Results92.lean) 同时核实偶链含三角形、退化度二、增益为正且趋于零。每个档位内只断言同阶。

| 片数 | 增长阶 | 与本系列前作的关系 |
|---|---|---|
| 4、5 | $k^{6/5}$ | [四片](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c)、[五片](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) 已知 |
| 6、7 | $k^{8/7}$ | [六片](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be)、[七片](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6) 已知 |
| 8、9 | $k^{10/9}$ | [八片精确阶和普遍上界](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6) 已有，九片下界由本文补足 |
| 10、11 | $k^{12/11}$ | 两项均由本次一般下界补足 |
| 任意更高固定档位 | $k^{1+1/(2r+1)}$ | 同一个参数化证明，排除改变阶的对数修正 |

## 实际问题

采用 [Wu 与 Yan 的定义 1.3 和问题 1.5](https://arxiv.org/pdf/2309.05606v1#page=2)。先固定目标图。所求是最小起点 $N$，使每个 $n\ge N$、每份合计为 $\binom n2$ 的有序非负整数配额，都有一次逐色吻合的完全图边染色避开彩虹目标。允许零配额和额外边。所有目标边必须全局异色，包括跨分量的边。

## 为什么两片一档

一点参与的所有三角形若没有一条公共入射边，就将它标为强制点。保留位于三角形内且两端都强制的边。每轮同步去掉度数至多一的点。若 $r-2$ 轮后还剩两条不同边，就有 [$(16r+11)k^{1+1/(2r+1)}$ 上界](Rainbow/Upper92.lean)。在构造的染色里，彩虹副本中的所有这些边都会被迫使用同一个颜色。

![同步删叶两轮。七片只留一边，八片或两份七片都留两边。](rank.svg)

**不交并也有精确规则。** 如果某段至少四片或至少两段各有三片，取满足下列任一条件的最大 $r\ge2$。某段至少 $2r$ 片，或者有两段各至少 $2r-1$ 片。这个 $r$ 就给出上式的精确阶。例如单份七片的指数是 $8/7$，两份全局异色的七片的指数是 $10/9$。[分类与第二列无穷谱](Rainbow/Results92.lean)　[有限反向判定](Rainbow/Compute92.lean)

**一般图还要看其他边。** 全体强制点诱导图只要含有非空最小度至少二的子图，阈值即为线性阶。该检验允许用不在三角形内的边。第 88 轮每点各挂一片的三角形由此得到线性阶。[证明与反例](Rainbow/Linear92.lean)　[旧例回归](REGRESSION.md)

## 为什么任意染色都躲不开

[困难向量](Rainbow/Law92.lean) 对每个充分大的 $k$ 在一个阶数上一次选定。即使删去固定数量的点，每种实现仍有足够多的小色边。[秩](Rainbow/Board92.lean) 记录在逐级缩小的禁集预算下仍能接出多长的链。分档计数迫使各组正秩不同，故得到从一到 $r$ 的全部秩。额外的小色组提供一个共同锚点。

从最高秩往下走，每个高点单独记录走到它时已经用掉的所有点和颜色。[跨组计数](Rainbow/Bridge92.lean) 在这些限制下仍能接到下一组至少一半的点。一直保留锚点颜色表，到与锚点同秩时才使用。若该秩是 $s$，中段有至少 $r-s+1$ 片，两端分别再接 $r,s$ 片，正好达到奇数目标。[路径归纳](Rainbow/Walk92.lean)　[两端闭合](Rainbow/Summit92.lean)

## 验证和边界

Lean 4.19.0，九个依赖锁定。130 个模块在空目录逐个构建，逐条打印 549 个公开具名定理及引理。2,502 项不同声明均经传递公理审计与内核重放，含 2,001 项定理声明。仅用 propext、Quot.sound 和 Classical.choice。三项同名自动定理的类型和证明相同。[复核命令](README.md#verification)

一般退化度二图的完整分类、未触发初始冲突的不交并的统一判据和最优常数均未解决。没有确认全球首证、首次形式化或外部同行评审。QingCaiA，2026 年 12 月 13 日。OpenAI Codex 参与研究、证明、形式化、检查和写作。[代码 MIT，论文与说明 CC BY 4.0](NOTICE.md)。
