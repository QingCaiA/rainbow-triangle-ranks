# 数学命题和形式化对照

[中文证明](PAPER.md)　[逐条声明与公理日志](verification/check.txt)　[审计入口](Audit.lean)　[重放入口](Replay.lean)

下表默认用 `Rainbow.Ranks`，结构判据用 `Rainbow.PruneRank`。下文所列 `92` 文件中的全部 166 个公开具名定理、引理均有源码行号链接。计数按文件归属，包含参数化改写和辅助引理。不能把这个数字解释为 166 个独立研究突破。

## 一般量词

* [Basic.mass](Rainbow/Basic.lean) 只数非对角有向点对，所以每种颜色对应两倍配额。[Matches](Rainbow/Simultaneous.lean) 同时给对称性与逐项相等。
* [Graph.Copy、Graph.Universal](Rainbow/Graph.lean) 将无向边的两个方向视为同一条边。固定目标的点集是有限集，映射只在此集要求单射。副本无诱导假设。所有跨分量边也一起比较颜色。起点要求从该数起每阶每向量存在一次实现。
* [Start、Law、start、g](Rainbow/Law92.lean) 明示最小性与最终双侧界。`start` 在起点不存在时的 0 是内部总函数占位。本次取比值的范围有单独的存在性证明。`exact_g` 对单链在所有正整数 $k$ 上确定最小性，`chains_upper` 对触发的不交并提供存在性。
* [loose](Rainbow/Separation.lean) 输入 `range (2*m+1)`。每个三角形从 $2i$ 开始。`Long.Run` 的归纳定义、反转及拼接见 [Run](Rainbow/Run.lean)，[Labels](Rainbow/Labels.lean) 用 `label` 和 `copy` 转回全局异色的原目标。`Cascade.targets` 见 [Targets](Rainbow/Targets.lean)。

## 主结论

| 论文 | 形式化 | 关键点 |
|---|---|---|
| A，精确阶 | [paired_order](Rainbow/Law92.lean#L69)、[fixed](Rainbow/Results92.lean#L51)、[curve](Rainbow/Law92.lean#L74) | 固定 $r$ 后取极限。`fixed` 写出正实数常数和自然数起点，`curve` 覆盖所有 $m\ge4$ |
| A，无穷谱 | [Law.ratio](Rainbow/Law92.lean#L106)、[spectrum](Rainbow/Law92.lean#L136)、[infinite](Rainbow/Results92.lean#L64) | 比较的是两个最小起点本身。偶链有三角形，退化度恰二，增益正且趋于零 |
| B，不交并 | [chains_peels](Rainbow/Union92.lean#L152)、[chains_cutoff](Rainbow/Union92.lean#L204)、[union_order](Rainbow/Results92.lean#L10)、[classification](Rainbow/Results92.lean#L27) | 有一段 $\ge2r$ 或至少两段 $\ge2r-1$。`classification` 以首次触发为假设，输出唯一档位及真实阶 |
| B，反向识别 | [Law.only](Rainbow/Compute92.lean#L8)、[recognize](Rainbow/Compute92.lean#L20)、[detect_iff](Rainbow/Compute92.lean#L39)、[evaluate](Rainbow/Compute92.lean#L45) | 在适用域内，指定增长阶等价于当前冲突、下一层无冲突。取有限范围内最大触发档即可 |
| B，独立图列 | [copies](Rainbow/Results92.lean#L33)、[repeat_spectrum](Rainbow/Results92.lean#L41)、[copy_drop](Rainbow/Results92.lean#L45) | 每档的分量数可分别固定。第三条只适用于 $r\ge3$ |
| C，全图上界 | [Peels.lift](Rainbow/Peel92.lean#L68)、[Compute.check_iff](Rainbow/Peel92.lean#L200)、[Packed.lock](Rainbow/Upper92.lean#L57)、[realize](Rainbow/Upper92.lean#L102)、[upper](Rainbow/Upper92.lean#L147) | 删叶按强制点边集，并从同一染色推出全图至多一条幸存边 |
| C，持久情况 | [persistent_iff](Rainbow/Peel92.lean#L103)、[persistent_all](Rainbow/Peel92.lean#L135)、[infinite_rank_linear](Rainbow/Linear92.lean#L127) | 有限停机界及线性阶推论 |
| C，全部强制点诱导图 | [testCore_iff](Rainbow/Linear92.lean#L154)、[stripe_realization](Rainbow/Linear92.lean#L96)、[HubCore.linear](Rainbow/Linear92.lean#L118)、[HubCore.subpower](Rainbow/Linear92.lean#L130) | 允许非三角形边。度数条件在目标内部的某个非空子集上检验 |
| C，具体边界 | [nine](Rainbow/Linear92.lean#L184)、[Garland.cycles](Rainbow/Linear92.lean#L279) | 三点各挂一片的九点图。任意圈长至少四且每点挂两片的整族，初始边图为空仍线性 |

## 下界证明的依赖

| 步骤 | 声明 | 需要保持的条件 |
|---|---|---|
| 3，秩 | [makeBoard](Rainbow/Board92.lean#L60)、[delay](Rainbow/Board92.lean#L45)、[Board.lists](Rainbow/Board92.lean#L94) | 连续通过，预算每级少六，每个点各有失败见证 |
| 3.1，低度 | [thin](Rainbow/Sample92.lean#L31)、[scan](Rainbow/Scan92.lean#L16)、[compareAt](Rainbow/Compare92.lean#L23)、[excluded](Rainbow/Compare92.lean#L59)、[fixedRanks](Rainbow/Direct92.lean#L49)、[bounded](Rainbow/Mass92.lean#L72) | 同一样本先后处理两坐标，适用于任意正表长和秩数 |
| 3.2，可连接性 | [window](Rainbow/Window92.lean#L99)、[bottleneck](Rainbow/Relay92.lean#L57)、[limited](Rainbow/Relay92.lean#L104)、[paired](Rainbow/Pairs92.lean#L18)、[near](Rainbow/AnchorPorts92.lean#L28) | 保留色仅豁免一种，另有禁点预算。细上限与粗上限分开 |
| 4，分档 | [anchor](Rainbow/Extra92.lean#L131)、[crowd](Rainbow/Count92.lean#L48)、[thinUnion](Rainbow/Count92.lean#L83)、[extra](Rainbow/Teams92.lean#L13)、[plentiful](Rainbow/Teams92.lean#L49) | 额外色组只要求一个锚点，其可补全列避开高负载行 |
| 4，重排 | [Group.link](Rainbow/Bridge92.lean#L47)、[Linked.diff](Rainbow/Bridge92.lean#L31)、[arrange](Rainbow/Teams92.lean#L99)、[stages](Rainbow/Teams92.lean#L144) | 原配额次序自由，取大子组后按正秩重新编号 |
| 5，路径 | [records](Rainbow/Walk92.lean#L28)、[descend](Rainbow/Walk92.lean#L42)、[arrive](Rainbow/Summit92.lean#L13)、[connect](Rainbow/Summit92.lean#L60) | 对每个高端点分别保留一条真实路径的点、色禁表，最后释放锚点保留色 |
| 5，有限强迫 | [arms](Rainbow/Summit92.lean#L83)、[odd](Rainbow/Summit92.lean#L96) | 任意给定预算下的 $r$ 片供应。预算至少 $6r+1$ 时强迫至少 $2r+1$ 片 |
| 6，合法向量 | [allocate](Rainbow/Funds92.lean#L31)、[retained_stock](Rainbow/Quota92.lean#L35)、[stock_vector](Rainbow/Quota92.lean#L64)、[round_order](Rainbow/Round92.lean#L26)、[stocks](Rainbow/Round92.lean#L73) | 所有充分大整数 $k$，向量先于染色，任意指定数量的删点同时成立 |
| 6，合成 | [vector](Rainbow/Law92.lean#L27)、[Store.packClear](Rainbow/Pack92.lean#L46)、[Store.mixed_copy](Rainbow/Union92.lean#L173)、[transfer](Rainbow/Law92.lean#L45) | 同一份向量有实现且强迫所有实现。先保留唯一可能的奇长超出段，再接其余全局异色分量 |

程序 `inspect_rank.py` 是独立的图诊断实现，未证明它和 Lean 代码逐指令等价。用于陈述有限布尔判据的定义在 Lean 中采用 `noncomputable`，避免编译器产生与数学证明无关的未重放辅助项。有限量词和等价证明全部保留。审计入口对所有项目声明求传递公理并集，重放入口拒绝自设公理、部分定义及不安全声明。

## 逐项源码索引



### AnchorPorts92.lean

[Fans.firm](Rainbow/AnchorPorts92.lean#L13)　[near](Rainbow/AnchorPorts92.lean#L28)

### Board92.lean

[continueAt](Rainbow/Board92.lean#L26)　[cutFirst](Rainbow/Board92.lean#L35)　[delay](Rainbow/Board92.lean#L45)　[makeBoard](Rainbow/Board92.lean#L60)　[Board.lists](Rainbow/Board92.lean#L94)

### Bridge92.lean

[Linked.symm](Rainbow/Bridge92.lean#L19)　[Board.hit](Rainbow/Bridge92.lean#L24)　[Linked.diff](Rainbow/Bridge92.lean#L31)　[Group.link](Rainbow/Bridge92.lean#L47)

### Compare92.lean

[compareAt](Rainbow/Compare92.lean#L23)　[excluded](Rainbow/Compare92.lean#L59)

### Compute92.lean

[Law.only](Rainbow/Compute92.lean#L8)　[recognize](Rainbow/Compute92.lean#L20)　[detect_iff](Rainbow/Compute92.lean#L39)　[evaluate](Rainbow/Compute92.lean#L45)

### Count92.lean

[labels_pos](Rainbow/Count92.lean#L23)　[inflated](Rainbow/Count92.lean#L28)　[counted](Rainbow/Count92.lean#L32)　[qle](Rainbow/Count92.lean#L40)　[rowsWide](Rainbow/Count92.lean#L43)　[crowd](Rainbow/Count92.lean#L48)　[thinUnion](Rainbow/Count92.lean#L83)

### Depth92.lean

[Peels.flip](Rainbow/Depth92.lean#L13)　[loose_sym](Rainbow/Depth92.lean#L23)　[joint](Rainbow/Depth92.lean#L27)　[Hub.other](Rainbow/Depth92.lean#L42)　[joint_only](Rainbow/Depth92.lean#L47)　[along](Rainbow/Depth92.lean#L57)　[span](Rainbow/Depth92.lean#L74)　[loose_exact](Rainbow/Depth92.lean#L96)　[loose_cutoff](Rainbow/Depth92.lean#L108)　[center](Rainbow/Depth92.lean#L123)　[center_map](Rainbow/Depth92.lean#L127)

### Direct92.lean

[direct](Rainbow/Direct92.lean#L16)　[fixedRanks](Rainbow/Direct92.lean#L49)

### Extra92.lean

[paid](Rainbow/Extra92.lean#L20)　[listed](Rainbow/Extra92.lean#L40)　[overflow](Rainbow/Extra92.lean#L67)　[leftover](Rainbow/Extra92.lean#L100)　[anchor](Rainbow/Extra92.lean#L131)

### Funds92.lean

[allocate](Rainbow/Funds92.lean#L31)

### Law92.lean

[vector](Rainbow/Law92.lean#L27)　[transfer](Rainbow/Law92.lean#L45)　[chain](Rainbow/Law92.lean#L62)　[paired_order](Rainbow/Law92.lean#L69)　[curve](Rainbow/Law92.lean#L74)　[Start.eq](Rainbow/Law92.lean#L82)　[Law.bounds](Rainbow/Law92.lean#L89)　[powers](Rainbow/Law92.lean#L100)　[Law.ratio](Rainbow/Law92.lean#L106)　[exact_g](Rainbow/Law92.lean#L131)　[spectrum](Rainbow/Law92.lean#L136)

### Linear92.lean

[Persistent.core](Rainbow/Linear92.lean#L28)　[left_mark](Rainbow/Linear92.lean#L39)　[no_hub_core](Rainbow/Linear92.lean#L67)　[stripe_realization](Rainbow/Linear92.lean#L96)　[HubCore.bound](Rainbow/Linear92.lean#L112)　[HubCore.linear](Rainbow/Linear92.lean#L118)　[infinite_rank_linear](Rainbow/Linear92.lean#L127)　[HubCore.subpower](Rainbow/Linear92.lean#L130)　[testCore_iff](Rainbow/Linear92.lean#L154)　[hub_triangle](Rainbow/Linear92.lean#L159)　[nine](Rainbow/Linear92.lean#L184)　[Garland.loop](Rainbow/Linear92.lean#L213)　[Garland.sym](Rainbow/Linear92.lean#L218)　[Garland.hub_iff](Rainbow/Linear92.lean#L223)　[Garland.no_edges](Rainbow/Linear92.lean#L246)　[Garland.core](Rainbow/Linear92.lean#L263)　[Garland.cycles](Rainbow/Linear92.lean#L279)

### Mass92.lean

[restrict_gate](Rainbow/Mass92.lean#L17)　[blockCost](Rainbow/Mass92.lean#L22)　[bounded](Rainbow/Mass92.lean#L72)

### Pack92.lean

[Store.next](Rainbow/Pack92.lean#L20)　[extend_disjoint](Rainbow/Pack92.lean#L29)　[Store.packClear](Rainbow/Pack92.lean#L46)　[suffix_run](Rainbow/Pack92.lean#L98)

### Pairs92.lean

[singletonMap](Rainbow/Pairs92.lean#L13)　[paired](Rainbow/Pairs92.lean#L18)

### Peel92.lean

[step](Rainbow/Peel92.lean#L31)　[Peels.earlier](Rainbow/Peel92.lean#L34)　[Peels.start](Rainbow/Peel92.lean#L39)　[Peels.edge](Rainbow/Peel92.lean#L42)　[Unique.later](Rainbow/Peel92.lean#L45)　[Triangle.lift](Rainbow/Peel92.lean#L48)　[Hub.lift](Rainbow/Peel92.lean#L53)　[Peels.lift](Rainbow/Peel92.lean#L68)　[Persistent.many](Rainbow/Peel92.lean#L87)　[persistent_iff](Rainbow/Peel92.lean#L103)　[persistent_all](Rainbow/Peel92.lean#L135)　[Compute.hub_iff](Rainbow/Peel92.lean#L165)　[Compute.initial_iff](Rainbow/Peel92.lean#L177)　[Compute.scan_iff](Rainbow/Peel92.lean#L185)　[Compute.check_iff](Rainbow/Peel92.lean#L200)

### Quota92.lean

[cap_room](Rainbow/Quota92.lean#L10)　[charge_room](Rainbow/Quota92.lean#L24)　[retained_stock](Rainbow/Quota92.lean#L35)　[stock_vector](Rainbow/Quota92.lean#L64)

### Relay92.lean

[width_pos](Rainbow/Relay92.lean#L16)　[width_floor](Rainbow/Relay92.lean#L19)　[fan](Rainbow/Relay92.lean#L27)　[firm](Rainbow/Relay92.lean#L42)　[bottleneck](Rainbow/Relay92.lean#L57)　[limited](Rainbow/Relay92.lean#L104)

### Results92.lean

[union_order](Rainbow/Results92.lean#L10)　[structural](Rainbow/Results92.lean#L17)　[classification](Rainbow/Results92.lean#L27)　[copies](Rainbow/Results92.lean#L33)　[repeat_spectrum](Rainbow/Results92.lean#L41)　[copy_drop](Rainbow/Results92.lean#L45)　[fixed](Rainbow/Results92.lean#L51)　[infinite](Rainbow/Results92.lean#L64)

### Round92.lean

[baseRoot_pow](Rainbow/Round92.lean#L12)　[baseRoot_order](Rainbow/Round92.lean#L16)　[round_order](Rainbow/Round92.lean#L26)　[stocks](Rainbow/Round92.lean#L73)

### Sample92.lean

[Cheap.rest](Rainbow/Sample92.lean#L25)　[thin](Rainbow/Sample92.lean#L31)

### Scan92.lean

[scan](Rainbow/Scan92.lean#L16)

### Summit92.lean

[arrive](Rainbow/Summit92.lean#L13)　[closeEnds](Rainbow/Summit92.lean#L47)　[connect](Rainbow/Summit92.lean#L60)　[mult_pos](Rainbow/Summit92.lean#L81)　[arms](Rainbow/Summit92.lean#L83)　[odd](Rainbow/Summit92.lean#L96)

### Teams92.lean

[reduceBudget](Rainbow/Teams92.lean#L10)　[extra](Rainbow/Teams92.lean#L13)　[plentiful](Rainbow/Teams92.lean#L49)　[arrange](Rainbow/Teams92.lean#L99)　[stages](Rainbow/Teams92.lean#L144)

### Union92.lean

[mem_chainSet](Rainbow/Union92.lean#L20)　[chains_loop](Rainbow/Union92.lean#L23)　[chains_sym](Rainbow/Union92.lean#L25)　[assemble](Rainbow/Union92.lean#L30)　[Store.union_copy](Rainbow/Union92.lean#L94)　[replace_disjoint](Rainbow/Union92.lean#L103)　[chains_hub](Rainbow/Union92.lean#L115)　[chains_project](Rainbow/Union92.lean#L130)　[chains_peels](Rainbow/Union92.lean#L152)　[Store.mixed_copy](Rainbow/Union92.lean#L173)　[chains_cutoff](Rainbow/Union92.lean#L204)　[chains_upper](Rainbow/Union92.lean#L238)　[repeated_hit](Rainbow/Union92.lean#L243)　[Collision.lower](Rainbow/Union92.lean#L246)　[collision_depth](Rainbow/Union92.lean#L252)

### Upper92.lean

[Colours.blade](Rainbow/Upper92.lean#L21)　[Colours.clash](Rainbow/Upper92.lean#L34)　[Packed.lock](Rainbow/Upper92.lean#L57)　[Packed.central](Rainbow/Upper92.lean#L90)　[Packed.unique](Rainbow/Upper92.lean#L94)　[realize](Rainbow/Upper92.lean#L102)　[upper_if](Rainbow/Upper92.lean#L119)　[upper_of](Rainbow/Upper92.lean#L140)　[upper](Rainbow/Upper92.lean#L147)

### Walk92.lean

[begins](Rainbow/Walk92.lean#L10)　[supplied](Rainbow/Walk92.lean#L15)　[records](Rainbow/Walk92.lean#L28)　[descend](Rainbow/Walk92.lean#L42)

### Window92.lean

[Port.reverse](Rainbow/Window92.lean#L18)　[shade](Rainbow/Window92.lean#L24)　[leaf](Rainbow/Window92.lean#L34)　[twoSteps](Rainbow/Window92.lean#L45)　[SparseSide.cut](Rainbow/Window92.lean#L69)　[reflected](Rainbow/Window92.lean#L73)　[window](Rainbow/Window92.lean#L99)
