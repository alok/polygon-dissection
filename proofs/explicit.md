# 正多边形全等分割的显式充分条件与分段几何证明

本文给出正多边形全等分割四个显式充分条件的主证明与分段接合推导, 随附的十三组技术附录据各阶段原稿整理并沿用各自的局部记号, 阅读时应与相应的订正及复核分稿合读. 设正整数 $`n \geqslant 3`$, $`k \geqslant 2`$. 称闭正 $`n`$ 边形 $`P_n`$ 可分割为 $`k`$ 个全等部分, 是指平面上存在一个由有限个非空闭实心多边形并成的原型集 $`Q`$ 以及 $`k`$ 个平面保距变换 $`g_1, \dots, g_k`$, 使得每个部分 $`g_r(Q)`$ 由同一次整体平面保距运动作用于整个 $`Q`$ 得到 (允许 $`Q`$ 不连通, 允许整份反射, 但同一份的不同连通分支不能分别施加不同的运动), 全体像的并集 $`\bigcup_{r=1}^k g_r(Q)`$ 精确覆盖原闭正多边形 $`P_n`$, 且任意两份 $`g_r(Q)`$ 与 $`g_s(Q)`$ ($`r \neq s`$) 的内部互不相交.

本文是对 Libra (`yingqi-z20`, [固定版本 `6268c958`](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/6268c958b1847d7534e9d963d622cc59166c8469)) 公开研究稿的显式定量推进, 全程沿用其有号方程框架与等变整数化引理 E (见 [`families/整数化.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/整数化.md) 及附录复核 [附录 20](estimates/symmetry-2.md#positive-libra-e)). 具体而言, 定理 1 与定理 3 沿用 [`decidability/大边数的无条件区间.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/decidability/大边数的无条件区间.md) 与 [`octagon/flow/立方常数.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/octagon/flow/立方常数.md) 的路线将有效范围化为显式数值门槛 (原稿渐近立方系数可趋近 $`4 / \pi^2`$, 此处取 $`1 / 3`$ 等显式系数以定出起点). 定理 2 推进自 [`families/任意有理比例.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/任意有理比例.md) 与 [`families/任意有理比例的素数幂.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/任意有理比例的素数幂.md) 中的定理 5, 该定理仅用保向旋转与平移且放大门槛同时依赖 $`n`$ 与 $`k`$, 本稿允许整份反射并借助两组二面体运动给出统一适用于所有 $`n`$ 的显式上界. 定理 4 的下端 $`2d`$ 来自 [`families/无比例界的推论.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/无比例界的推论.md) 中的定理 13 (原定理在 $`n`$ 与 $`d`$ 充分大时达 $`n + n^3 / 16`$), 此处给出与上端 $`n^2`$ 相配的显式门槛. 本稿为 AI 证明稿, 各段有分段复核, 未经人工通篇独审, 亦尚未完成整篇 Lean 形式化.

## 1. 主要构造与公共记号

为与各技术附录的记号保持一致, 下文在定理陈述中保留网站变量 $`n, k, t, d`$, 在证明中亦记边数 $`N = n \geqslant 3`$ 与份数 $`K = k \geqslant 2`$, 并记 $`x_+ = \max(x, 0)`$. 附录引文中的公式编号如 `(11)`, `(17)`, `(24)`, `(30)` 等均为对应分稿内部的局部编号. 当 $`N \mid 2K`$ 或 $`K \mid 4N`$ 时, 正 $`N`$ 边形可分成 $`K`$ 个全等部分, 直接引用本仓库已有的基本整除 [Lean 证明](../RegularPolygon/Positive.lean), 故下文只需处理 $`N \nmid 2K`$ 且 $`K \nmid 4N`$ 的情形.

对非整除情形, 各段将总份数 $`K`$ 拆为两批对称运动的阶之和, 记较小阶为 $`a`$, 较大阶为 $`b`$ ($`a < b`$). 实流中大批 $`b`$ 始终作为源 $`L`$, 小批 $`a`$ 始终作为目标 $`R`$, 可互换的是哪一批充当内批或外批. 将母图 $`P_N`$ 划分为内域 $`X`$ 与外域 $`Y = P_N \setminus X`$, 外批旋转阶记为 $`d`$ 且满足 $`d \mid N`$, 内批旋转阶记为 $`c`$, 故 $`\{c, d\} = \{a, b\}`$. 以 [附录 1](estimates/symmetry.md#higher-one-order) §2 处理偶数份 $`K = 2(a + b)`$ 的两组二面体图为例, 置 $`m = \operatorname{lcm}(N, c)`$, $`U = \mathrm{e}^{2\pi\mathrm{i}/m}`$, $`J`$ 为实轴反射, $`l = m / b < k_1 = m / a`$. 源域按模 $`l`$ 分为源层 $`L_j = U^j L_0`$, 目标域按模 $`k_1`$ 分为目标层 $`R_j = U^j R_0`$. 设 $`\varepsilon`$ 为 $`X`$ 属于源 $`L`$ 时的指示量, 复步长 $`z = t_0 \mathrm{e}^{-\pi\mathrm{i}\varepsilon/m}`$ (模长记为 $`\ell = |z|`$), 对每个 $`j \bmod m`$ 设正号边 $`(+, j)`$ 从 $`L_j`$ 指向 $`R_j`$, 负号边 $`(-, j)`$ 从 $`L_j`$ 指向 $`R_{j-1}`$, 两边位移均为 $`v_j = z U^j`$, 两端点皆落在各自真实区域内时边合法, 二面体群 $`D_m`$ 在 $`2m`$ 个标号上自由传递. 保向两批旋转图 $`K = a + b`$ 以及各分段专用的偶数倍率图 ([附录 5](estimates/symmetry.md#restart28-even)) 或反向单图 ([附录 2](estimates/symmetry.md#higher-reverse-integer) 与 [附录 17](estimates/symmetry.md#crystal-reverse-disk)) 则按各自附录分稿定义层数与位移.

在代数与面积配平阶段, 对所选带标号图取相应的辅助平移群 $`\Gamma`$, 在模 $`\Gamma`$ 平移差与对称群作用差的意义下求解内域基本角代表的有号整系数关系. 两组二面体图 $`K = 2(a + b)`$, 保向两批旋转图 $`K = a + b`$ (当 $`a, b`$ 不分别为不同素数的幂且避开 $`a \mid b`$ 奇倍数时) 以及外框整阶 $`a = N`$ 时的有号整数解与步长条件, 均严格按所引附录分稿的算术前提使用 (见 [附录 1](estimates/symmetry.md#higher-one-order), [附录 5](estimates/symmetry.md#restart28-even) 及 Libra 原稿 [`decidability/大边数的无条件区间.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/decidability/大边数的无条件区间.md)). 随后按 [附录 3](estimates/symmetry.md#positive-disk-region), [附录 16](estimates/symmetry.md#fresh-fold-disk-region-audit) 与 [附录 21](estimates/symmetry-2.md#positive-libra-region) 的适用条件在基本角直边内点处作振幅任意小的保同余多边形改片, 在保持有号同余关系的前提下使源域与目标域的真实面积之比精确等于 $`b / a`$.

在解析实权阶段, 按各分稿的单圆盘, 单圆环或双圆环几何给合法边 $`(x, i)`$ 赋予初始正实权 $`w_i > 0`$, 使源端各点出权之和为 $`1`$, 目标端各点的入权和减 $`1`$ 记为初始列差 $`E`$ (各分稿中诸如角步长 $`h = 2\pi / a`$, 有向面积模 $`H_i = |x \wedge v_i|`$ 及各类分母与辅助函数的记号均从各篇局部定义, 不对全篇强加统一字母). 随后的定量估计在局部零均值的扇区或角块内沿四步允许边交错拼成的平行四边形短弦平移逐轮校正流量, 低位在二维斜格基本域内借分圆单位差收缩并折回, 高位用小转角接头在远角处指数级收敛, 最后一次残余流量由有限环面方格平均精确消去 ([附录 14](estimates/symmetry.md#torus-grid27)). 固定实际边与归一化位移样本后反查该边在各轮可能命中的格心与展开位置数, 只要历轮权值改动的绝对值总和严格小于该边初始权并留有一致正下界, 即得取值严格远离 $`0`$ 与 $`1`$ 且处处散度配平的等变正实权流.

在连通性与全局回读阶段, 带标号图在一般位置点上的分量刻画以及有限种指定允许位移的有界字长路径实接, 均据各段所引的局部连接引理逐段核验 (参见 [附录 15](estimates/symmetry.md#freeforms-common-integer), [附录 1](estimates/symmetry.md#higher-one-order), [附录 5](estimates/symmetry.md#restart28-even) 及 [附录 11](estimates/symmetry.md#deform-uniform-28)). 在同一张图上备齐有号整数流, 分量路径与严格有余量的等变正实权流后, 调用 Libra 的等变整数化引理 E ([`families/整数化.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/整数化.md) 与 [附录 20](estimates/symmetry-2.md#positive-libra-e)), 先在除去可数条临界直线的稠密一般位置点集上获得由有限条直线分割定义的群等变完美匹配. 取出匹配中指定零号边选中的实际源点集及其单次平移像 (外域一侧按该图预旋转还原), 它们在两侧稳定子作用下不重不漏地覆盖全部一般位置点. 最后对有限条直线切出的每个二维室取闭包, 即还原出内部两两不交且精确覆盖闭正多边形 $`P_N`$ 的 $`K`$ 个全等多边形并, 每份均由同一次整体平面保距运动给出.

## 2. 公因数门槛与高倍率立方界

**定理 1 (`ex-gcd-range`).** 设整数 $`n \geqslant 3`$, $`k \geqslant 2`$, 且 $`32(k - 2n) \leqslant n^3`$. 若 $`\gcd(n, k) \geqslant 32768`$, 则正 $`n`$ 边形可以分成 $`k`$ 个全等部分. 若 $`n \geqslant 98304`$ 且 $`k / \gcd(2, k) \geqslant 11n`$, 则无需公因数条件, 正 $`n`$ 边形可以分成 $`k`$ 个全等部分. 当 $`n \geqslant 2^{28}`$ 时, 上述两种情形的上界均可放宽到 $`3(k - 2n) \leqslant n^3`$.

我们将定理 1 整理为非循环的两部分直接证明. 第一部分先在完全不要求公因数的条件下证明高段 $`K / \gcd(2, K) \geqslant 11N`$ 的全部分段, 并完整列出立方分母从 $`8192`$ 经 $`4096`$, $`1024`$, $`256`$ 推进至 $`32`$ 与 $`3`$ 的适用范围. 第二部分在 $`\gcd(N, K) \geqslant 32768`$ 下利用已证的高段消去 $`K / \gcd(2, K) \geqslant 11N`$, 从而只需在 $`K < 22N`$ 的低段内完成 $`32768 \leqslant \gcd(N, K) < 65536`$ 与 $`\gcd(N, K) \geqslant 65536`$ 的逐段接合.

### 2.1 高段无公因数范围与分母 8192, 256, 32, 3 的递进

设整数 $`N \geqslant 65536`$, 记 $`e = \gcd(2, K)`$, $`J = K / e`$, 假设 $`J \geqslant 11N`$ (对偶数 $`K`$ 即 $`K \geqslant 22N`$, 对奇数 $`K`$ 即 $`K \geqslant 11N`$). 取整个真实外框作第一批对称阶 $`a = N`$, 第二批取 $`b = J - N \geqslant 10N`$, 记倍率 $`u = b / a \geqslant 10`$ 及二次比例 $`\lambda = b / a^2`$.

**基础单环段 `(11)`.** 由 [附录 76](estimates/ratios.md#restart28-arithmetic-high) 及审查 [附录 80](estimates/ratios.md#restart28-high-review), 在 $`10 \leqslant u \leqslant 32`$ 调用小倍率错开扇区 [附录 74](estimates/ratios.md#restart28-arithmetic-bridge) ([附录 78](estimates/ratios.md#restart28-bridge-review)), 在 $`32 < u \leqslant 500`$ 调用 [附录 73](estimates/ratios.md#restart28-arithmetic-uniform) ([附录 77](estimates/ratios.md#fresh-fold-uniform-audit)), 在 $`u > 500`$ 调用长扇区单环 [附录 75](estimates/ratios.md#restart28-arithmetic-long) ([附录 79](estimates/ratios.md#fresh-fold-long-audit)). 当 $`N \geqslant 65536`$ 且

$$
11N \leqslant \frac{K}{\gcd(2, K)} \leqslant N + N^2\left(\frac{\sqrt{N}}{90} - \frac{5}{2}\right)
$$

时, 正 $`N`$ 边形可分成 $`K`$ 个全等部分, 其中偶数 $`K`$ 的两组二面体整图回读以及奇数 $`K`$ 在外框整阶 $`a = N`$ 下的有号关系与等变整数化均直接引用 [附录 76](estimates/ratios.md#restart28-arithmetic-high) §3 及审查 [附录 80](estimates/ratios.md#restart28-high-review) 的整阶结论 (结合 [附录 1](estimates/symmetry.md#higher-one-order), [附录 38](estimates/motion.md#crystal-square-centres) 与 Libra 原稿 [`decidability/大边数的无条件区间.md`](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/decidability/大边数的无条件区间.md) §§2–3).

**随边数递进的基础双环阶梯表.** 在 $`N \geqslant 98304`$ 且 $`J \geqslant 11N`$ 下, 从上述单环 `(11)` 向上接入双环立方段的基础分档如下.

第一档 $`98304 \leqslant N < 196608`$, 基础立方上界为 $`K \leqslant 2N + \lfloor N^3 / 8192 \rfloor`$ (分母 $`8192`$). 因 $`\sqrt{98304} > 313`$ 给出 $`\sqrt{N}/90 - 5/2 > 0.96 + 1/98304`$, 当 $`K \leqslant 2N + 0.96 N^2`$ 时已由单环 `(11)` 覆盖. 在 $`2N + 0.96 N^2 < K \leqslant 2N + 4N^2`$ 上, 采用扣掉整孔时不再把相反号费用相加的单双环重叠接合 [附录 158](estimates/middle.md#restart28-arithmetic-overlap) 及独审 [附录 165](estimates/middle.md#threefigures-overlap-audit). 在 $`2N + 4N^2 < K \leqslant 2N + \lfloor N^3 / 8192 \rfloor`$ 上, 若 $`N \leqslant 131072`$ 则调用联合计圆盘弦长积分与格内列数的双环 [附录 157](estimates/middle.md#restart28-arithmetic-chord) 及独审 [附录 164](estimates/middle.md#threefigures-chord-audit), 若 $`131072 < N < 196608`$ 则调用周期折点同向以避开最大移动斜率的双环 [附录 156](estimates/middle.md#restart28-arithmetic-slope) 及独审 [附录 163](estimates/middle.md#threefigures-slope-audit).

第二档 $`196608 \leqslant N < 294912`$, 基础立方上界提升至 $`K \leqslant 2N + \lfloor N^3 / 4096 \rfloor`$ (分母 $`4096`$). 当 $`K \leqslant 2N + 4N^2`$ 时有 $`11N \leqslant J \leqslant 2N + 4N^2`$, 调用分开计数入格位移与格内位移并将放大后半径上界订正为 $`r + 1.07 \times 10^{-6}/r`$ 的单环 [附录 166](estimates/junction.md#restart28-vertex-local) 及独审 [附录 167](estimates/junction.md#restart28-review-vertex-local-review). 当 $`2N + 4N^2 < K \leqslant 2N + \lfloor N^3 / 4096 \rfloor`$ 时接入仅对两道孔逐号计费而其余边只算端点的双环 [附录 155](estimates/middle.md#restart28-arithmetic-endpoints) 及独审 [附录 162](estimates/middle.md#higher-endpoints28-audit).

第三档 $`294912 \leqslant N < 393216`$, 基础立方上界提升至 $`K \leqslant 2N + \lfloor N^3 / 1024 \rfloor`$ (分母 $`1024`$). 当 $`K \leqslant 2N + 5N^2`$ 时, 因 $`533^2 = 284089 \leqslant N`$, 恒有

$$
76(J - N)_+ + 152 N^2 \leqslant 76 N + 532 N^2 \leqslant 533 N^2 \leqslant N^2\sqrt N,
$$

故由仅向靠近顶点的每周期 $`0.22`$ 短弧收取最大误差且上下两向合用周期的单环 [附录 168](estimates/junction.md#restart28-vertex-phase), 改式 [附录 169](estimates/junction.md#restart28-vertex-short) 及增量复核 [附录 170](estimates/junction.md#restart28-review-vertex-phase-review) 与 [附录 171](estimates/junction.md#restart28-review-vertex-short-review) 覆盖至接点 $`2N + 5N^2`$. 当 $`2N + 5N^2 < K \leqslant 2N + \lfloor N^3 / 1024 \rfloor`$ 时接入利用两环改变量均值抵消的双环 [附录 154](estimates/middle.md#restart28-arithmetic-mean) 及独审 [附录 161](estimates/middle.md#threefigures-mean-audit).

第四档 $`393216 \leqslant N < 983040`$, 基础立方上界提升至 $`K \leqslant 2N + \lfloor N^3 / 256 \rfloor`$ (分母 $`256`$). 当 $`393216 \leqslant N \leqslant 589824`$ 时单环 `(11)` 已覆盖至 $`2N + 4N^2`$ 以上, 直接在其严格下端 $`2N + 4N^2`$ 处接仅用圆周近似估计角块平均变差的双环 [附录 153](estimates/middle.md#restart28-arithmetic-circular) 及独审 [附录 160](estimates/middle.md#threefigures-circular-audit). 当 $`589824 < N < 983040`$ 时单环 `(11)` 已覆盖至 $`2N + 5N^2`$ 以上, 直接在 $`2N + 5N^2`$ 处接两对短步采用矩形基本域的双环 [附录 152](estimates/middle.md#restart28-arithmetic-rectangle) 及独审 [附录 159](estimates/middle.md#threefigures-rectangle-audit).

第五档 $`983040 \leqslant N < 2^{28}`$, 立方上界达到 $`K \leqslant 2N + \lfloor N^3 / 32 \rfloor`$ (分母 $`32`$). 单环 `(11)` 向上接入按角区间分配两环转移量的宽步双环立方段 [附录 131](estimates/cubic.md#restart28-arithmetic-wide) 及 $`983040`$ 边起的独审 [附录 133](estimates/cubic.md#higher-wide28-audit), 配合大角度双环格 [附录 130](estimates/cubic.md#restart28-arithmetic-sector) ([附录 132](estimates/cubic.md#higher-sector28-audit)), 低频带与一格转角进位衔接 [附录 172](estimates/junction.md#restart28-arithmetic-bands), [附录 175](estimates/junction.md#restart28-arithmetic-joined), [附录 176](estimates/junction.md#restart28-arithmetic-turns) 及向上接齐 $`1/32`$ 立方段的 [附录 187](estimates/sharp.md#restart28-arithmetic-broader).

第六档 $`N \geqslant 2^{28}`$, 立方上界放宽至 $`K \leqslant 2N + \lfloor N^3 / 3 \rfloor`$ (分母 $`3`$). 此时单环 `(11)` 的右端已超过 $`2N + N^2 / 2`$ (亦可由真实外框 [附录 191](estimates/interval.md#true-frame28) 与 [附录 86](estimates/annuli.md#short-union28) 覆盖中低端), 从 $`2N + N^2 / 2`$ 直至 $`2N + \lfloor N^3 / 3 \rfloor`$ 直接由等宽双环与两种外框取向的 $`1/3`$ 立方上段覆盖, 见 [附录 8](estimates/symmetry.md#third-root28), [附录 7](estimates/symmetry.md#fresh-fold-third-graph), [附录 9](estimates/symmetry.md#higher-cubic28-audit) 以及立方下端衔接 [附录 124](estimates/cubic.md#positive-uniform-cubic), [附录 126](estimates/cubic.md#deform-cubic-lower) 与 [附录 127](estimates/cubic.md#higher-cubic-lower-review).

**将 $`98304 \leqslant N < 983040`$ 的分母由 $`8192`$ 推进至 $`256`$ 再统一推进至 $`32`$.** 在上述阶梯表的基础上, 分两步压平中等边数的立方分母.

第一步在 $`98304 \leqslant N \leqslant 393216`$ 上处理 $`N^3 / 8192 < K - 2N \leqslant N^3 / 256`$. 记环带半宽为 $`D`$, 采用 [附录 173](estimates/junction.md#restart28-blocks8) 及独审 [附录 174](estimates/junction.md#threefigures-blocks8-audit), 取宽度至多 $`8D / N`$ 的常值角块控制块平均误差的总变差, 换盘心的附加开销仍留在实边初权余量之内, 且两条环带各自按块宽切分后沿同一平移搬运盘核. 结合第四档已有的 $`393216 < N < 983040`$ 结论, 整个 $`98304 \leqslant N < 983040`$ 区间在 $`J \geqslant 11N`$ 下的上界已统一达到 $`256(K - 2N) \leqslant N^3`$.

第二步在 $`98304 \leqslant N \leqslant 983040`$ 上处理 $`N^3 / 256 < K - 2N \leqslant N^3 / 32`$. 采用 [附录 182](estimates/sharp.md#restart28-blocks32) 及实际边几何独审 [附录 186](estimates/sharp.md#higher-blocks32-audit), 取宽度至多 $`2D / N`$ 的常值角块, 将跨环外送权定为同支可用出号个数的倒数, 先在中线处保留误差正负号消去振荡再沿目标环半径平均. 该段的三个定量输入分别由双环圆周近似的径向变差 ([附录 177](estimates/sharp.md#restart28-arithmetic-radial), 单调短证 [附录 178](estimates/sharp.md#restart28-radial-short) 与复核 [附录 183](estimates/sharp.md#restart28-review-radial-review)), 加宽连续 $`H`$ 后的平均导数与角求和 ([附录 179](estimates/sharp.md#restart28-arithmetic-average) 与复核 [附录 184](estimates/sharp.md#restart28-review-average-review)), 以及连同本身出号个数倒数的精确积分补齐 $`1/32`$ ([附录 180](estimates/sharp.md#restart28-arithmetic-reciprocal), [附录 181](estimates/sharp.md#restart28-arithmetic-lower32) 与复核 [附录 185](estimates/sharp.md#restart28-review-reciprocal-review)) 给出. 沿用同一斜格, 同一盘核与 $`33`$ 位展开后, 首轮相对费用小于 $`0.885`$, 后续近角合计小于 $`0.087`$, 连同远角仍留严格正余量. 至此定理 1 中 $`N \geqslant 98304`$ 且 $`K / \gcd(2, K) \geqslant 11N`$ 的无公因数结论在 $`98304 \leqslant N < 2^{28}`$ (分母 $`32`$) 与 $`N \geqslant 2^{28}`$ (分母 $`3`$) 上全部获证.

### 2.2 低段公因数 $`32768 \leqslant a < 65536`$ 的接合

现在设 $`a = \gcd(N, K) \geqslant 32768`$, 且 $`N, K`$ 满足定理 1 的份数上界. 记 $`n_0 = N / a`$, $`k_0 = K / a`$, $`j = k_0 / \gcd(2, k_0)`$, $`u = j - 1`$, $`b = u a`$ (注意当 $`a`$ 偶 $`k_0`$ 奇时 $`j = k_0`$, 不可与 $`K / \gcd(2, K) = a k_0 / 2`$ 混用). 若 $`N \mid 2K`$ 或 $`K \mid 4N`$ (包含 $`n_0 \in \{1, 2\}`$, $`k_0 \in \{1, 2, 4\}`$ 及 $`u = 0`$), 直接由基本整除结论完成. 其余情形必有 $`n_0 \geqslant 3`$ (从而 $`N = n_0 a \geqslant 3 \times 32768 = 98304`$) 且 $`u \geqslant 1`$. 若 $`K / \gcd(2, K) \geqslant 11N`$, 因 $`N \geqslant 98304`$, 直接调用第 2.1 节已证的无公因数高段即可. 因此以下只需处理 $`K / \gcd(2, K) < 11N`$, 此时必有 $`K < 22N`$ 且 $`b < K < 22N`$. 当 $`k_0`$ 为奇数时 $`K = a + b`$, $`u = b / a`$ 为正偶数且 $`\gcd(a, b) = a \geqslant 32768`$ (故 $`a, b`$ 不为不同素数幂), 采用保向两批旋转. 当 $`k_0`$ 为偶数时 $`K = 2(a + b)`$, 采用两组二面体运动 ([附录 1](estimates/symmetry.md#higher-one-order)).

本小节先处理 $`32768 \leqslant a < 65536`$ (见 [附录 123](estimates/small.md#restart28-join32)), 按 $`u = j - 1`$ 分为四段.

当 $`1 \leqslant u \leqslant 9`$ 时, 若 $`u \leqslant 4`$ 则 $`7000 u \leqslant 28000 < a`$, 直接由小倍率环上格平移的 $`7000(j - 1)`$ 界 ([附录 64](estimates/multiples.md#restart28-arithmetic-result), 独审 [附录 65](estimates/multiples.md#higher-arith7000-audit), 偶数二面体支 [附录 5](estimates/symmetry.md#restart28-even), [附录 6](estimates/symmetry.md#restart28-even-review) 及两轴联合舍入 [附录 67](estimates/multiples.md#restart28-two-axis-rounding)) 覆盖. 若 $`5 \leqslant u \leqslant 9`$, 对同一余量独立选取不同方向的小弦角度并按五档计费, 由 [附录 69](estimates/multiples.md#restart28-small-angle) 及独审 [附录 70](estimates/multiples.md#threefigures-small-angle-audit) 在 $`a \geqslant 32768`$ 下成立.

当 $`10 \leqslant u \leqslant 32`$ 时, 令斜格本身随小弦角度变化以在不同格上分摊同一扇区的列差, 仅对实际有贡献的角度证分离并将首版脚本常数按正文订正为 $`2.60`$, 由 [附录 71](estimates/multiples.md#restart28-moving-grid) 及独审 [附录 72](estimates/multiples.md#threefigures-moving-grid-audit) 在 $`a \geqslant 32768 \geqslant 1024 u`$ 下覆盖.

当 $`32 \leqslant u \leqslant 16000`$ 时, 因 $`16000 < 0.49 \times 32768 \leqslant 0.49 a`$ 且 $`360 b < 360 \times 22N = 7920 N < N^2`$, 直接由单环中倍率统一覆盖 $`32 \leqslant b / a \leqslant 0.49 a`$ 的 [附录 82](estimates/ratios.md#restart28-transport-middle32) 及两侧接合独审 [附录 83](estimates/ratios.md#restart28-review-middle32-review) 解决.

当 $`u > 16000`$ 时, 有 $`b > 16000 a`$, 故

$$
N > \frac{b}{22} > \frac{16000 \times 32768}{22} > 2^{24}.
$$

若 $`K \geqslant 2N`$, 将两批旋转阶改取为 $`N`$ 与 $`K - N`$, 此时 $`\gcd(N, K - N) = a \geqslant 32768`$, $`N > 2^{24}`$ 且 $`N \leqslant K - N < 21N < N^2 / 1600`$, 直接满足 [附录 36](estimates/motion.md#higher-power-range) §2 的两阶和旋转推论 (配合单盘初权与路径复核 [附录 52](estimates/motion-2.md#threefigures-power-range-audit)). 若 $`K < 2N`$, 则严格有 $`b < K < 2N`$, 从而 $`2^{14} b < 32768 N \leqslant a N`$ 且轮廓误差 $`\epsilon \leqslant 100 / b^2 + 8 / N^2 < 132 / b^2`$. 此处采用小角反向配对双环 ([附录 116](estimates/small.md#restart28-transport-narrow), [附录 118](estimates/small.md#restart28-transport-narrow32) 及独审 [附录 121](estimates/small.md#restart28-review-narrow32-review)) 的两向统一简化版 [附录 119](estimates/small.md#restart28-transport-narrow-both) 与独审 [附录 122](estimates/small.md#restart28-review-narrow-both-review), 将两根修正轴按相反次序配对使夹角正弦大于 $`0.82`$ 且保持各自边际概率分布, 并利用中间号移动时目标曲线 $`Y(t) = x + \mathrm{e}^{\mathrm{i}t} v_i`$ 与步向同向转动 ($`|\arg Y(\Delta) - \arg Y(0) - \Delta| \leqslant \Delta`$) 避免两项绝对值重复相加, 无需在 $`43691`$ 处另设分档即可用统一接点 $`b = 16000 a`$ 覆盖全部 $`32768 \leqslant a < 65536`$ 且 $`16000 a < b < 2N`$ 的正向双环.

### 2.3 低段大公因数 $`a \geqslant 65536`$ 的分段接力与定理 1 的合并

继续在 $`K < 22N`$ 且 $`n_0 = N / a \geqslant 3`$ 下考察 $`a = \gcd(N, K) \geqslant 65536`$, 仍记 $`b = u a < K < 22N`$.

首先, 当 $`b \leqslant a^3 / 65536`$ 时, 因 $`360 b < 7920 N < N^2`$, 小倍率 $`1 \leqslant u \leqslant 32`$ 已由 $`7000 u`$ 界, 独立小弦角及 [附录 74](estimates/ratios.md#restart28-arithmetic-bridge) ([附录 78](estimates/ratios.md#restart28-bridge-review)) 覆盖, 中倍率 $`32 < u \leqslant 500`$ 由错开扇区单环 [附录 73](estimates/ratios.md#restart28-arithmetic-uniform) ([附录 77](estimates/ratios.md#fresh-fold-uniform-audit)) 覆盖, 长扇区 $`500 < u \leqslant a^2 / 65536`$ 则直接由入格仅向同侧更远点计费的长扇区单环 [附录 75](estimates/ratios.md#restart28-arithmetic-long) 及归回独审 [附录 79](estimates/ratios.md#fresh-fold-long-audit) 完整覆盖.

其次, 当 $`b > a^3 / 65536`$ 时, 由 $`a \geqslant 65536`$ 与 $`b < K < 22N`$ 得

$$
N > \frac{b}{22} > \frac{65536^2}{22} > 2^{24}.
$$

若 $`K \geqslant 2N`$, 同样将两批旋转阶改取为 $`N`$ 与 $`K - N`$, 因 $`\gcd(N, K - N) = a \geqslant 65536`$, $`N > 2^{24}`$ 且 $`N \leqslant K - N < 21N < N^2 / 1600`$, 直接由 [附录 36](estimates/motion.md#higher-power-range) §2 的旋转推论 ([附录 52](estimates/motion-2.md#threefigures-power-range-audit)) 给出分割.

余下情形满足 $`b > a^3 / 65536`$ 且 $`K < 2N`$, 故自动有严格不等式 $`b < 2N`$ (从而 $`2^{14} b < 2^{15} N < a N`$ 且 $`b > 2^{16} a > 2^{14} a`$). 此时正向双环按公因数 $`a`$ 从 $`65536`$ 到百万及更大的范围逐段接力如下.

在 $`65536 \leqslant a < 98304`$ 上, 采用前三轮长格步双环 [附录 110](estimates/transport.md#restart28-transport-long-step) 及独审 [附录 115](estimates/transport.md#restart28-review-long-step-review), 入格与前三次平移保留按块分配的半角, 后续轮次仍在原格上折回而仅在实际命中的位置借用固定半角, 格面积由 $`X > 0.310`$ 与 $`Y > 0.2319 X`$ 保证 $`2XY > 0.044`$, 近角三项与远角相对费用合计小于 $`0.73 + 0.124 + 0.04 + 0.008 / 0.50 < 0.92`$.

在 $`98304 \leqslant a < 131072`$ 上, 采用扁矩形代表域双环 [附录 109](estimates/transport.md#restart28-transport-flat) 及独审 [附录 114](estimates/transport.md#higher-flat28-audit), 在代表域内按 $`1024`$ 种错开角块起点取平均, 对固定实边由有向角识别格轴并只向能越过该边的起点计费, 首轮与后续近角费用分别小于 $`0.811`$ 与 $`0.092`$, 远角普通项与改片项按收缩率 $`\rho < 1 / 243`$ 分开求尾和使总额乘 $`a`$ 小于 $`0.01`$.

在 $`131072 \leqslant a < 196608`$ 上, 采用保留原块分摊权的双环 [附录 108](estimates/transport.md#restart28-transport-weighted) 及独审 [附录 113](estimates/transport.md#restart28-review-weighted-review), 结合固定两号行列式乘积凹性 [附录 106](estimates/transport.md#restart28-transport-determinant) 与各近角轮降序两次折回 [附录 107](estimates/transport.md#restart28-transport-all-pairs), 反查原角块后保留相邻两中心的线性分摊权而不取整块最坏值.

在 $`196608 \leqslant a < 262144`$ 上, 采用放宽源半径的双环 [附录 105](estimates/transport.md#restart28-transport-outer) 及独审 [附录 112](estimates/transport.md#restart28-review-outer-review), 为内外两环分别选取方向权重表并将第四位一并纳入合并折回以压低首轮反查次数.

在 $`262144 \leqslant a < 393216`$ 上, 采用盘帽分摊取整双环 [附录 104](estimates/transport.md#restart28-transport-caps) 及独立纸审 [附录 111](estimates/transport.md#restart28-review-caps-review) (含 $`327680`$ 处投影免搬常数的 [附录 103](estimates/transport.md#restart28-transport-centered) 与 [附录 100](estimates/annuli.md#threefigures-centered-audit)), 仅对盘帽内真正能越过实边的初始点区域计费.

在 $`393216 \leqslant a < 524288`$ 上, 采用保留各方向精确行列式平方矩 $`M_t, M_s`$ 估计列差上确界的双环 [附录 95](estimates/annuli.md#restart28-moment) 及独审 [附录 96](estimates/annuli.md#threefigures-moment-audit).

在 $`524288 \leqslant a < 750\,000`$ 上, 利用正向双环中真实外框在目标端因而源端只需两段光滑半径求积的特点, 由 [附录 93](estimates/annuli.md#restart28-forward) 及独审 [附录 94](estimates/annuli.md#fresh-fold-forward-audit) 覆盖.

在 $`750\,000 \leqslant a < 1\,000\,000`$ 上, 对同排格点作交错计数并将直接入环支撑与跨环转移支撑分开核计纵向范围, 由 [附录 91](estimates/annuli.md#restart28-low) 及独审 [附录 92](estimates/annuli.md#fresh-fold-low75-audit) 覆盖.

在 $`1\,000\,000 \leqslant a < 1\,500\,000`$ 上, 采用主步整批只占一轴的双环 [附录 89](estimates/annuli.md#million-low28) 及独审 [附录 90](estimates/annuli.md#fresh-fold-million-low28-audit), 第二轴取整改用 $`Y = P(x + y - X)`$ 直接控制两斜坐标之和并将临时转角由 $`94h`$ 缩至 $`54h`$ (角偏差小于 $`0.014`$, $`\theta \in [0.36, 0.78]`$, $`\beta \leqslant 0.22801`$), 使四个有向角区间完全分离, 首轮反查位置数从 $`46`$ 降至 $`32`$, 第 $`41`$ 轮换角时对剩余密度重新作平移平均, 两环相对总费用分别小于 $`0.949`$ 与 $`0.899`$.

最后在 $`a \geqslant 1\,500\,000`$ 的全部范围上, 因 $`2^{14} a < b`$ 且 $`2^{14} b < a N`$, 由前三位展开重排后合并两次折回且从真实块心 $`O`$ 减去累计净位移恢复初相位的双环 [附录 87](estimates/annuli.md#paired28) 及独审 [附录 88](estimates/annuli.md#fresh-fold-paired28-audit) (基于同弦入格 [附录 101](estimates/annuli.md#six-digits28) 并涵盖 $`a \geqslant 2^{21}`$ 的共同放大双环 [附录 12](estimates/symmetry.md#common-scale28) 与 [附录 13](estimates/symmetry.md#fresh-fold-common-scale-audit)) 无上界地一致覆盖. 合并第 2.1 节至第 2.3 节, 定理 1 证毕.

## 3. 共同放大倍数的显式上界

**定理 2 (`ex-scale`).** 设 $`A(k)`$ 为满足下述条件的最小正整数, 即对任意正整数 $`n, t`$, 只要 $`nt \geqslant 3`$ 且 $`t \geqslant A(k)`$, 正 $`nt`$ 边形就能分成 $`kt`$ 个全等部分. 对每个整数 $`k \geqslant 3`$, 有

$$
A(k) \leqslant \max\left\{32768, \left\lceil\sqrt{\frac{32\max(k - 6, 0)}{27}}\right\rceil\right\}.
$$

因而当 $`3 \leqslant k \leqslant 905\,969\,670`$ 时可统一取 $`t \geqslant 32768`$. 另有 $`A(k) \leqslant 7000(k / \gcd(2, k) - 1)`$, 且 $`A(3) \leqslant 11000`$, $`A(6) \leqslant 11000`$.

(注记 $`k \in \{1, 2, 4\}`$ 时对任意正整数 $`n, t`$ 均有 $`kt \mid 4nt`$, 由基本整除结论立得 $`A(1) = A(2) = A(4) = 1`$). 关于根式上界及利用 $`k`$ 的因子的算术化归亦可参见 [根式界的算术推导和 Lean 源码](scale.md), 该页所依赖的低段与高段几何分割前提已在本文第 2 节给出分段纸笔证明, 而 `scale.md` 中的 Lean 代码仍然只在假定这些几何前提成立的条件下完成算术推导, 并非无条件的全定理形式化.

**根式上界与统一门槛的证明.** 固定整数 $`k \geqslant 3`$, 任取正整数 $`n, t`$ 满足 $`nt \geqslant 3`$ 及

$$
t \geqslant \max\left\{32768, \left\lceil\sqrt{\frac{32(k - 6)_+}{27}}\right\rceil\right\}.
$$

置 $`N = nt \geqslant 3`$, $`K = kt \geqslant 3t \geqslant 2`$. 若 $`n \in \{1, 2\}`$, 则 $`N = nt \mid 2kt = 2K`$, 由基本整除结论得正 $`N`$ 边形可分成 $`K`$ 份. 若 $`n \geqslant 3`$, 则 $`\gcd(N, K) = t\gcd(n, k) \geqslant t \geqslant 32768`$, 且由 $`t`$ 的下界有 $`32(k - 6)_+ \leqslant 27 t^2`$, 从而

$$
32(K - 2N) \leqslant 32(k - 2n)_+ t \leqslant 32(k - 6)_+ t \leqslant 27 t^3 \leqslant (nt)^3 = N^3.
$$

故对每个满足下界的整数 $`t`$, 数对 $`(N, K) = (nt, kt)`$ 直接满足定理 1 的公因数充分条件 (此处对每个 $`t`$ 独立代入成对条件, 未假定单个已有分割可任意倍增). 令根式项不超过 $`32768`$, 解不等式 $`32(k - 6)_+ \leqslant 27 \times 32768^2`$, 得

$$
k \leqslant 6 + \frac{27 \times 32768^2}{32} = 905\,969\,670,
$$

因此对 $`3 \leqslant k \leqslant 905\,969\,670`$ 可统一取 $`t \geqslant 32768`$. 更一般地, 若记 $`\nu`$ 为首个不整除 $`2k`$ 的正整数, 对 $`n < \nu`$ 直接用 $`nt \mid 2kt`$, 对 $`n \geqslant \nu`$ 代入定理 1 中 $`(B, d_0) = (98304, 32)`$ 或 $`(2^{28}, 3)`$ 的门槛, 同法可得 $`A(k) \leqslant \max\{32768, \lceil B / \nu \rceil, \lceil\sqrt{d_0(k - 2\nu)_+ / \nu^3}\rceil\}`$.

**线性界 $`A(k) \leqslant 7000(k / \gcd(2, k) - 1)`$ 的证明.** 设整数 $`k \geqslant 3`$, 记 $`j = k / \gcd(2, k)`$. 当 $`k = 4`$ 时 $`j = 2`$, 已由 $`4t \mid 4nt`$ 得 $`A(4) = 1 \leqslant 7000`$. 其余情形均有 $`j \geqslant 3`$, 置 $`u = j - 1 \geqslant 2`$. 任取正整数 $`n, t`$ 满足 $`nt \geqslant 3`$ 且 $`a = t \geqslant 7000 u`$, 记 $`N = na`$, $`b = u a`$. 若 $`n \in \{1, 2\}`$ 仍用 $`N \mid 2kt`$, 余下 $`N \geqslant 3a`$. 当 $`k`$ 为奇数时 $`k = j = u + 1`$, 单环整数倍率构造 ([附录 62](estimates/multiples.md#deform-triple-disk), 真实计数权交叉审核 [附录 63](estimates/multiples.md#deform-reverse-review), 环上格平移费用 [附录 64](estimates/multiples.md#restart28-arithmetic-result) 及独审 [附录 65](estimates/multiples.md#higher-arith7000-audit), 配合两轴长度与方向联合舍入顶点界 [附录 67](estimates/multiples.md#restart28-two-axis-rounding)) 在 $`a \geqslant 7000 u`$ 下给出严格有余量的正实权与 $`a + b = kt`$ 份保向分割. 当 $`k = 2j`$ 为偶数 ($`j \geqslant 3`$) 时, 由 [附录 5](estimates/symmetry.md#restart28-even) 及其独审 [附录 6](estimates/symmetry.md#restart28-even-review), 取 $`m = \operatorname{lcm}(N, b)`$, $`l = m / b`$, $`q = m / a = u l`$, 在二面体群 $`D_m`$ 作用的整图上由 $`q > l`$ ($`u \geqslant 2`$) 用单个严格对角占优整矩阵直接求有号解而无需对边数 $`nt`$ 作奇偶限制. 实权仅在下标为 $`l`$ 倍数的单套子图上复用上述 $`7000 u`$ 估计, 经 $`U`$ 旋转展开与共轭镜像各取半权合成全图等变实权, 并在中心盘内交替走正 $`i`$ 与逆负 $`i + 1`$ 步连接 $`\Gamma = (1 - U^l) z\mathbb{Z}[U]`$ 的分圆整基 (中间源点模长不超过 $`80 / a < D / 4`$), 经一次等变整数化即得 $`2(a + b) = 2jt = kt`$ 份分割.

**小倍率改进界 $`A(3), A(6) \leqslant 11000`$ 的证明.** 对 $`k \in \{3, 6\}`$, 有 $`j = 3`$, $`u = 2`$, $`b = 2a`$, 取 $`a = t \geqslant 11000`$ 及 $`n \geqslant 3`$ ($`n = 1, 2`$ 用 $`nt \mid 2kt`$). 依 [附录 66](estimates/multiples.md#restart28-paired-load) 及审查 [附录 68](estimates/multiples.md#restart28-transport-paired-load-review), 保留 $`u = 2`$ 的单环几何 ($`R = \sqrt{3/2}`$, $`D = (R - 1)/2`$) 而将第二位起两根短弦轴的中角由 $`\pm 0.706`$ 调至 $`\pm 0.725`$. 每个轴上的同一系数用分居理想轴两侧的一对短弦实现. 在乘 $`(1 - \mathrm{e}^{5\mathrm{i}h})^r`$ ($`r \leqslant 2`$) 展开的同一副本内, 两条短弦的端角同步平移, 故必有一条较大角短弦使其两个端号相对扇区中心 $`v_j`$ 的角模均不小于 $`0.725 - 13h > 0.717`$. 利用菱形基本域 $`F`$ 四个顶点的支撑函数估计可得, 该较大角短弦用到的两条实边必满足 $`H_i > 0.718`$, 因而自动享有更高的初权下界 $`a w_i > 4.28`$. 反之, 对只满足 $`r > 0.49, H_i > 0.53`$ 且 $`H_i \leqslant 0.718`$ (初权下界为 $`a w_i > 3.12`$) 的实边, 先固定归一化取整字再反查位置时, 较大角短弦已不可能命中, 同一副本在该边上至多只付 $`2`$ 个位置而非旧证的 $`4`$ 个, 使首轮三位反查总数由 $`58`$ 降至 $`40`$. 将两轴长度与旋转舍入误差投影到同一单位方向合并估计得后续余差系数小于 $`\cos(0.725) + 0.094 < 0.86`$ (或直接调用 [附录 67](estimates/multiples.md#restart28-two-axis-rounding)), 两类直接边的总费用乘 $`a`$ 分别小于 $`4.273 < 4.28`$ 与 $`3.033 < 3.12`$, 在 $`3a`$ 单套旋转与 $`6a`$ 两组二面体下均获通过, 定理 2 证毕.

## 4. 大边数无公因数限制的连续份数区间

**定理 3 (`ex-interval`).** 设整数 $`n \geqslant 2^{30}`$. 对满足 $`n + 32768 \leqslant k \leqslant 2n + \lfloor n^3 / 3 \rfloor`$ 的每个整数 $`k`$, 正 $`n`$ 边形均可分割为 $`k`$ 份全等图形, 对 $`n`$ 与 $`k`$ 的公因数无限制.

设整数 $`N = n \geqslant 2^{30}`$, $`K = k`$ 满足 $`N + 32768 \leqslant K \leqslant 2N + \lfloor N^3 / 3 \rfloor`$. 证明按份数高低分为三段覆盖, 最后在第四步统一补掉前两段留下的两个不同奇素数高次幂例外.

**第一段 $`22N \leqslant K \leqslant 2N + \lfloor N^3 / 3 \rfloor`$.** 此时 $`K / \gcd(2, K) \geqslant K / 2 \geqslant 11N`$, 且 $`N \geqslant 2^{30} > 2^{28}`$, $`3(K - 2N) \leqslant N^3`$, 直接由定理 1 的无公因数高段完全覆盖, 不留任何素数幂例外.

**第二段 $`N + 2^{28} \leqslant K < 22N`$.** 置 $`C = 2^{28}`$, 取外框整阶分解 $`K = d_1 + w`$, 其中 $`d_1 = N \geqslant C`$, $`w = K - N \geqslant C`$. 因 $`N \geqslant 2^{30}`$, 有 $`22N < N + \lfloor N^3 / 2^{27} \rfloor = V_N`$, 直接落入真实外框统一配平 [附录 191](estimates/interval.md#true-frame28) 的适用范围 (该构造在真实外边上对两种取向建立共同实权, 见 [附录 34](estimates/motion.md#positive-uniform-disk), [附录 46](estimates/motion.md#reversefour-uniform-review28), [附录 11](estimates/symmetry.md#deform-uniform-28) 以及约数区间与混合两批 [附录 194](estimates/interval.md#unified-interval28), [附录 192](estimates/interval.md#odd-factor28), [附录 193](estimates/interval.md#higher-third-quarter)). 当 $`K`$ 为偶数且 $`K \geqslant 2(N + C)`$ 时由两组二面体直接无例外覆盖, 故在 $`d_1 = N`$ 下本段至多仅留下 $`N = P^i`$ 与 $`K - N = Q^j`$ 分别为两个不同奇素数的高次幂 ($`i, j \geqslant 2`$) 且 $`K < 2(N + 2^{28})`$ 的偶数份例外.

**第三段 $`N + 32768 \leqslant K < N + 2^{28}`$.** 置 $`a = K - N`$, $`b = N`$, 则 $`32768 \leqslant a < 2^{28}`$, $`b \geqslant 2^{30}`$, 比值 $`b / a > 4`$. 采用母图真实外框位于源端 ($`b = N`$ 侧) 的反向图 ([附录 2](estimates/symmetry.md#higher-reverse-integer), [附录 17](estimates/symmetry.md#crystal-reverse-disk), [附录 84](estimates/annuli.md#positive-small-reverse) 及 [附录 85](estimates/annuli.md#threefigures-small-reverse-audit)), 保持外框预转在原外框一侧, 令 $`m_0 = \operatorname{lcm}(a, b)`$, $`p = m_0 / b`$, $`q = m_0 / a`$, $`U = \mathrm{e}^{2\pi\mathrm{i}/m_0}`$, 第 $`i`$ 号边以 $`v_i = z U^i`$ ($`|\ell - 1| \leqslant b^{-10}`$) 从源层 $`i \bmod p`$ 指向目标层 $`i \bmod q`$, 使得源端每点有 $`b`$ 个候选号而目标端每点有 $`a`$ 个候选号. 有号代数关系同样只留下 $`N = P^i`$ 与 $`a = Q^j`$ ($`i, j \geqslant 2`$) 为两个不同奇素数高次幂的偶数份例外. 反向正实权按 $`a`$ 与 $`b / a`$ 的大小分四档无缝衔接 (基于 [附录 195](estimates/interval.md#restart28-transport-interval32), [附录 197](estimates/interval.md#restart28-review-interval32-review), [附录 196](estimates/interval.md#restart28-transport-interval30), [附录 198](estimates/interval.md#restart28-review-interval30-review) 及小角统一双环 [附录 119](estimates/small.md#restart28-transport-narrow-both)).

第一档为 $`32768 \leqslant a < 65536`$. 因 $`b = N \geqslant 2^{30} > 16000 \times 65536 > 16000 a`$, 且 $`\epsilon = 100 / b^2 \leqslant 132 / b^2`$, 直接落入两向统一双环 [附录 119](estimates/small.md#restart28-transport-narrow-both) 及独审 [附录 122](estimates/small.md#restart28-review-narrow-both-review) 的反向范围 ($`b \geqslant 16000 a`$). 此时 $`D / h < 0.114`$, $`x = 2D / h < 0.228`$, 反向两端初权误差上界分别小于 $`1.37`$ 与 $`1.91`$, 中间号与真实目标角变动同向保证四个实际位置分摊系数小于 $`2.10`$, 保持 [附录 118](estimates/small.md#restart28-transport-narrow32) (及 $`43691`$ 以上的 [附录 117](estimates/small.md#restart28-transport-narrow43), [附录 120](estimates/small.md#restart28-review-narrow43-review)) 的总相对费用严格小于 $`1`$.

第二档为 $`65536 \leqslant a \leqslant b / 2048`$. 采用反向长格步双环. 当 $`65536 \leqslant a < 98304`$ 时, 按 [附录 196](estimates/interval.md#restart28-transport-interval30) §1 与独审 [附录 198](estimates/interval.md#restart28-review-interval30-review) §2 代入反向两端矩估计 ([附录 97](estimates/annuli.md#restart28-moment-reverse) 与 [附录 98](estimates/annuli.md#fresh-fold-moment-reverse-audit)), 取 $`\alpha = a / b < 10^{-4}`$, $`u_0 = 0.000017 > D + \epsilon`$, 平方矩 $`M_t < 0.078, M_s < 0.1165`$, 由关于 $`a`$ 的凸性在两端点 $`65536`$ 与 $`98304`$ 验算仍得 $`65536\|E_R\|_\infty < 26.5`$, 换心二次余量 $`bD > 11370`$ 充足. 当 $`98304 \leqslant a \leqslant b / 2048`$ 时, 因 $`b\epsilon = 100 / b < 10^{-7}`$ 且 $`bD > 17000`$, 直接沿用 [附录 195](estimates/interval.md#restart28-transport-interval32) §2 的三段源半径求积与 $`h + 0.30 D`$ 候选中心角距界 (总宽小于 $`0.122`$), 同样保持 $`65536\|E_R\|_\infty < 26.5`$ 及 [附录 110](estimates/transport.md#restart28-transport-long-step) 的费用界.

第三档为 $`b / 2048 < a \leqslant b / 16`$ (即 $`16 \leqslant b / a < 2048`$). 此时 $`a > 2^{30} / 2048 = 2^{19}`$, 环宽比 $`T = D / h > 9.8`$, 采用源为内盘连同外框最外窄带的反向单环 ([附录 202](estimates/interval.md#reversefour-short-source28) 与 [附录 205](estimates/interval.md#positive-short-source-audit)). 因窄带上 $`|dr / d\theta| = H / r > 0.7`$, 每列至多额外增加两个实际入号, 活跃行初权列差 $`a\|E\|_\infty < 42`$, 局部实边初权 $`a w_i > 1.4`$. 依 [附录 196](estimates/interval.md#restart28-transport-interval30) §2 与独审 [附录 198](estimates/interval.md#restart28-review-interval30-review) §3, 取 $`L = \lceil 0.25 T \rceil`$ 及扁矩形代表域 $`[-X, X) \times [-Y/2, Y/2)`$, 结合联合取整 ([附录 89](estimates/annuli.md#million-low28)) 与前四十位 $`\kappa = U^{-17q} - U^{17q}`$ ($`\rho = 214 / a`$) 的降序两折, 实角偏差小于 $`0.023`$ 足以分离两轴, 入格连首三位费用乘 $`a`$ 小于 $`0.89`$, 第 $`4`$ 至 $`40`$ 位小于 $`0.04`$, 第 $`41`$ 位起按八步接头与 $`72`$ 个物理位置收敛且总远角费低于 $`0.01 / b`$.

第四档为 $`b / 16 < a < 2^{28}`$ (即 $`4 < b / a < 16`$). 此时 $`a > 2^{26}`$, $`\alpha < 0.25`$, $`D < 0.056`$, $`T > 2000`$. 按 [附录 196](estimates/interval.md#restart28-transport-interval30) §3 调用短界单环初权与反向振幅 ([附录 199](estimates/interval.md#deform-short-bound), [附录 203](estimates/interval.md#reversefour-short-bound-review28), [附录 200](estimates/interval.md#deform-short-reverse), [附录 201](estimates/interval.md#short-join28) 及 [附录 204](estimates/interval.md#deform-short-join-review)). 外源窄带上 $`H > 0.70`$, 每列同样至多增加两个入号, 活跃行 $`0.129 < Q < 0.160`$, $`a\|E\|_\infty < 51`$, 局部实边初权 $`a w_i > 0.21`$. 首三位连入格费用乘 $`a`$ 小于 $`0.07`$, 振幅整体系数放大至 $`150\,000`$ 后第 $`4`$ 至 $`40`$ 位费用乘 $`a`$ 小于 $`0.067`$, 第 $`41`$ 位起取 $`\xi = U^{p\operatorname{round}(300b/a)}`$ ($`1870 < a|1 - \xi| < 1900`$) 沿居中斜格八步收敛, 总费用乘 $`a`$ 小于 $`0.21`$. (这同时覆盖了此前从 $`N + 2^{30}`$ 起的 [附录 206](estimates/interval.md#higher-balanced-range)).

**第四步 奇素数幂例外的统一消除.** 第二段与第三段留下的全部例外均满足 $`N = P^i`$ ($`P`$ 为奇素数, $`i \geqslant 2`$), $`K`$ 为偶数且 $`N + 32768 \leqslant K < 2(N + 2^{28})`$. 利用偶数份允许反射的两组二面体运动 ([附录 1](estimates/symmetry.md#higher-one-order)), 改取外批与内批阶为

$$
f = P^{\lceil i / 2 \rceil}, \qquad g = \frac{K}{2} - f,
$$

使得 $`f \mid N`$ 且总份数为 $`2(f + g) = K`$. 因 $`i \geqslant 2`$ 且 $`N \geqslant 2^{30}`$, 有 $`32768 \leqslant \sqrt{N} \leqslant f \leqslant N^{2/3}`$, $`g / f > N^{1/3}/2 - 1 \geqslant 511 > 500`$, $`g < N + 2^{28} \leqslant 1.25 N`$ 且 $`360 g < N^2`$.

若 $`f \geqslant 65536`$, 当 $`g \leqslant f^3 / 65536`$ 时直接代入正向长扇区单环 [附录 75](estimates/ratios.md#restart28-arithmetic-long), 当 $`g > f^3 / 65536`$ 时因 $`g < 1.25 f^2`$ 故 $`f < 81920 < 98304`$, $`g > 2^{32}`$ 且 $`g < 1.25 N < 2N`$, $`2^{14} g < f N`$, 直接以 $`(a, b) = (f, g)`$ 代入正向长格步双环 [附录 110](estimates/transport.md#restart28-transport-long-step) (只需两层数几何而不要求 $`g / f`$ 为整数).

若 $`32768 \leqslant f < 65536`$, 因 $`P`$ 为奇素数且 $`f^2 / N = P^{2\lceil i/2\rceil - i} < 65536^2 / 2^{30} = 4`$, 必有 $`f^2 / N \in \{1, 3\}`$. 按 [附录 196](estimates/interval.md#restart28-transport-interval30) §4 与独审 [附录 198](estimates/interval.md#restart28-review-interval30-review) §§1, 4, 当 $`f^2 / N = 1`$ 时 $`\lambda = g / f^2 \in (0.49, 1.25)`$, 直接由成对长扇区 [附录 81](estimates/ratios.md#restart28-transport-paired-strip) 覆盖 (其中次序无关性按独审限定于整对走完及换代表时刻). 当 $`f^2 / N = 3`$ 时, $`f \geqslant \sqrt{3 \cdot 2^{30}} > 56000`$, $`\lambda = g / f^2 \in (0.16, 1.25 / 3)`$, 按独审放宽小参数辅助界为 $`\alpha = f / g < 1 / 8960`$ 与 $`g\epsilon < 0.0167`$ 后有 $`4 < W < 10.5`$, 同一成对长扇区构造的首轮费用小于 $`2.1 < 6.15`$ 同样成立. 在整图 $`m = \operatorname{lcm}(N, g)`$ 上正负两套共轭各取半权并作一次等变整数化, 即读出 $`2(f + g) = K`$ 个整份, 定理 3 证毕.

## 5. 给定边数合因数时的无公因数区间

**定理 4 (`ex-divisor-range`).** 设整数 $`n \geqslant 4\,500\,000`$, 且正整数 $`d \mid n`$ 至少有两个不同素因子. 若 $`d \geqslant 1\,500\,000`$ 且 $`2d \leqslant k \leqslant n^2`$, 或 $`d \geqslant 1\,000\,000`$ 且 $`25d \leqslant k \leqslant n^2`$, 则对满足相应范围的每个整数 $`k`$, 正 $`n`$ 边形均可分成 $`k`$ 个全等部分, 其中不要求 $`d \mid k`$.

设整数 $`N = n \geqslant 4\,500\,000`$, $`K = k \leqslant N^2`$, 正整数 $`d \mid N`$ 至少含有两个不同素因子.

首先利用定理 1 消去高份数段与整除情形. 因 $`N \geqslant 4\,500\,000`$, 对所有 $`K \leqslant N^2`$ 均有

$$
32(K - 2N) < 32 N^2 < 4\,500\,000 N^2 \leqslant N^3
$$

(当 $`N \geqslant 2^{28}`$ 时更有 $`3(K - 2N) < 3 N^2 \leqslant N^3`$), 故 $`K \leqslant N^2`$ 完全包含在定理 1 的立方上端之内. 若 $`K \geqslant 22N`$, 则 $`K / \gcd(2, K) \geqslant 11N`$ 且 $`N > 98304`$, 直接由定理 1 的无公因数高段给出分割. 若 $`d \mid K`$, 则 $`\gcd(N, K) \geqslant d \geqslant 1\,000\,000 > 32768`$, 同样直接由定理 1 的公因数分支给出分割.

因此以下只需处理 $`K < 22N`$ 且 $`d \nmid K`$ 的情形, 该范围严格包含在附录合因数稿 [附录 215](estimates/divisors.md#conclusion28) 与 [附录 216](estimates/divisors.md#million28) 的低段条件 $`K < 50N`$ 之内. 取保向两批旋转阶为 $`a = d \mid N`$ 与 $`b = K - d`$. 因 $`K \geqslant 2d`$ 且 $`d \nmid K`$, 必有 $`b > a`$ 且 $`a \nmid b`$. 又因 $`a = d`$ 自身至少有两个不同素因子, 数对 $`(a, b)`$ 绝不可能分别为两个不同素数的正幂, 故 [附录 1](estimates/symmetry.md#higher-one-order) §4 的保向两批旋转有号方程与同图等变整数化 ([附录 12](estimates/symmetry.md#common-scale28) 及复核 [附录 13](estimates/symmetry.md#fresh-fold-common-scale-audit)) 对奇偶全部 $`K`$ 无条件适用, 只需核验 $`(a, b) = (d, K - d)`$ 的正实权流覆盖以下两类分支.

**第一分支 $`d \geqslant 1\,500\,000`$ 且 $`2d < K < 22N`$ (即 $`a < b < 22N`$).** 按 $`b`$ 的大小分三段衔接.

当 $`a < b \leqslant 24a`$ 时, 由将份数下端从 $`25d`$ 经 $`3d`$ 推进至 $`2d`$ 的单环构造 [附录 213](estimates/divisors.md#twice28) 及独审 [附录 214](estimates/divisors.md#threefigures-twice-audit) 覆盖 (建立在三倍下端单环 [附录 210](estimates/divisors.md#three-divisor28), 复核 [附录 211](estimates/divisors.md#reversefour-three-divisor-review28), 短界初权审查 [附录 203](estimates/interval.md#reversefour-short-bound-review28) 与首轮四位十四对合并折回独审 [附录 212](estimates/divisors.md#reversefour-paired-ring-review28) 之上). 该段取 $`t_0 = Hh \in [0.38, 0.58]`$, 斜轴偏角 $`\beta \simeq 0.101`$, $`\delta \simeq 0.37 D`$, 扇区半宽 $`L = \lceil 0.29 T \rceil`$ 与小转角 $`U^{184q}`$, 不对全角取初权最小值, 改按随方向递增的下界 $`W(t_0) = 4.45(0.827\sin(t_0 - 0.1131) - 0.0641) - 0.0065 < a w_i`$ 分配扇区权重 $`p_H = f_H W(t_0) / Z`$ ($`Z > 0.000794 a`$), 并对扇区所有横向档的正切截长作等差数列平均以将陪集起点数压至 $`f_H P < 0.925`$. 在 $`a \geqslant 1\,500\,000`$ 时首轮连入格相对费用不超过 $`34 \times 0.925(2 \times 1.44 + 64 \times 0.502) / (0.000794 a) < 0.925`$, 后四轮小于 $`0.0034`$, 远角尾项亦远小于基础权 $`1 / (24a)`$.

当 $`24a < b \leqslant 2^{14} a`$ 时, 因 $`b < 22N`$, $`N \geqslant 4\,500\,000`$ 且 $`a \geqslant 1\,500\,000`$, 有 $`1024 b < 22528 N < N^2`$ 且 $`2^{17} b \leqslant 2^{31} a < a^3`$, 直接满足单盘构造 [附录 38](estimates/motion.md#crystal-square-centres) (及共同放大格心独审 [附录 39](estimates/motion.md#higher-square-centres-audit) 与 [附录 51](estimates/motion-2.md#crystal-square-review-audit)).

当 $`2^{14} a < b < 22N`$ 时, 有 $`2^{14} b < 22 \times 16384 N = 360\,448 N < a N`$, 直接由前三位合并折回的正向双环 [附录 87](estimates/annuli.md#paired28) §§1–2 及独审 [附录 88](estimates/annuli.md#fresh-fold-paired28-audit) 覆盖 (见 [附录 215](estimates/divisors.md#conclusion28) §2).

**第二分支 $`d \geqslant 1\,000\,000`$ 且 $`25d < K < 22N`$ (即 $`24a < b < 22N`$).** 此处下端从 $`25d`$ 开始因而满足 $`b > 24a`$, 避开了上文中首轮预算要求 $`a \geqslant 1\,500\,000`$ 的单环段 $`a < b \leqslant 24a`$ (这也是百万门槛只能从 $`25d`$ 起而一百五十万门槛可从 $`2d`$ 起的原因, 见 [附录 216](estimates/divisors.md#million28) §4). 在 $`24a < b \leqslant 2^{14} a`$ 上, 因 $`a \geqslant 10^6 > 2^{15.5}`$ 仍有 $`2^{17} b \leqslant 2^{31} a < a^3`$ 及 $`1024 b < 22528 N < N^2`$, 同样由单盘构造 [附录 38](estimates/motion.md#crystal-square-centres) 覆盖. 在 $`2^{14} a < b < 22N`$ 上, 因 $`a \geqslant 1\,000\,000 > 360\,448`$, 依然满足 $`2^{14} b < a N`$, 故当 $`1\,000\,000 \leqslant a < 1\,500\,000`$ 时由有向角定轴 $`32`$ 类计数的正向双环 [附录 89](estimates/annuli.md#million-low28) 及独审 [附录 90](estimates/annuli.md#fresh-fold-million-low28-audit) §5 覆盖, 当 $`a \geqslant 1\,500\,000`$ 时接回上述 [附录 87](estimates/annuli.md#paired28). 定理 4 证毕.
