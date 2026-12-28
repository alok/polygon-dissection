# 欧拉函数界下正多边形全等分割的联合证明

本文是 AI 证明稿, 尚未完成全定理的 Lean 形式化.

## 基本约定与主定理

设平面上给定实心闭正 $n$ 边形 $P_n$, 其中整数 $n \geqslant 3$. 本文称平面点集为实心闭多边形, 是指其为内部非空且等于自身内部闭包的紧多边形. 给定整数 $k \geqslant 2$, 称 $P_n$ 可分割为 $k$ 个全等部分, 是指存在由有限个实心闭多边形并成的平面紧集 $F$ 作为共同原型, 以及平面上的 $k$ 个单次等距变换 $g_1, \dots, g_k$, 使得令 $F_j = g_j(F)$ 后满足

$$
\bigcup_{j=1}^k F_j = P_n, \qquad \operatorname{int}(F_j) \cap \operatorname{int}(F_{j'}) = \emptyset \quad (1 \leqslant j < j' \leqslant k).
$$

这里每个 $g_j$ 允许为旋转, 平移或含整体反射的平面保距变换, 原型 $F$ 允许不连通, $\operatorname{int}(X)$ 表示平面点集 $X$ 的拓扑内部. 对任意正整数 $d$, 记欧拉函数 $\varphi(d)$ 为 $1$ 至 $d$ 中与 $d$ 互素的整数个数, 并记 $g = \gcd(n, k)$ 为 $n$ 与 $k$ 的最大公因数.

**定理.** 设整数 $n \geqslant 3$, $k \geqslant 2$, 记 $g = \gcd(n, k)$. 若同时满足 $g \geqslant 3$, $4 \nmid (k / g)$, 欧拉函数不等式

$$
\varphi(n) \leqslant 2\varphi(2g),
$$

且 $g$ 含有奇素因子或 $k / g$ 为偶数, 则实心闭正 $n$ 边形 $P_n$ 可分割为 $k$ 个全等部分.

当 $\varphi(n) = 2\varphi(2g) = 8$ 时, 上述定理包含 $(n, k)$ 取 $(15, 25)$, $(20, 25)$, $(24, 18)$, $(24, 30)$, $(30, 18)$ 和 $(30, 25)$ 六例. 对于这六个具体情形, [Libra (yingqi-z20)](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/%E8%AF%81%E6%98%8E%E7%9B%AE%E5%BD%95.md) 已于 2026 年 12 月 27 日先行公开逐例证明稿, 本文对上述六例不主张首解.

定理假设只约束输入参数 $(n, k)$, 不依赖未定大常数, 也不构成可分性的必要条件. 由此可直接推出两条常用判据. 第一, 若 $n \mid 4k$ 且 $n$ 不为二的幂, 则当 $n \mid 2k$ 时可由既有整除条件分割, 当 $n \nmid 2k$ 时必有 $n / g = 4$ 且 $k / g$ 为奇数, 由 $n = 4g$ 非二的幂知 $g \geqslant 3$ 且含有奇素因子, 同时 $\varphi(4g) = 2\varphi(2g)$, 故由本定理可分. 第二, 若 $n \geqslant 11$ 且 $k / g \equiv 2 \pmod 4$, 则互素关系迫使 $n / g$ 为奇数, 而 $g = 1$ 与 $g = 2$ 在 $\varphi(n) \leqslant 2\varphi(2g)$ 下分别迫使 $n \leqslant 3$ 与 $n \leqslant 10$, 故此时仅凭 $\varphi(n) \leqslant 2\varphi(2g)$ 即满足定理全部前提.

## 欧拉函数不等式的商值分类

记 $q = n / g$, $m = k / g$, 则 $q \geqslant 1$ 与 $m \geqslant 1$ 为互素整数, $\gcd(q, m) = 1$. 我们先确定不等式 $\varphi(qg) \leqslant 2\varphi(2g)$ 对商 $q$ 与公因数 $g$ 的[全部算术限制](../RegularDissection/United27.lean).

**引理.** 设正整数 $g \geqslant 1$, $q \geqslant 1$. 不等式 $\varphi(qg) \leqslant 2\varphi(2g)$ 成立, 当且仅当 $q \in \{1, 2, 3, 4, 5, 6\}$, 且在 $q = 3$ 时满足 $2 \mid g$ 或 $3 \nmid g$, 在 $q = 5$ 时满足 $2 \mid g$ 且 $5 \nmid g$, 在 $q = 6$ 时满足 $3 \nmid g$.

**证明.** 将 $q$ 唯一写为 $q = 2^e q_1$, 其中整数 $e \geqslant 0$, $q_1 \geqslant 1$ 为奇数, 并设 $q_1 = \prod_{p \mid q_1} p^{\alpha_p}$ 为标准素因数分解. 由欧拉函数乘积公式 $\varphi(N) = N \prod_{p \mid N} (1 - 1 / p)$, 对奇数 $q_1$ 恒有

$$
\frac{\varphi(q_1 g)}{\varphi(g)} = \prod_{\substack{p \mid q_1 \\ p \mid g}} p^{\alpha_p} \cdot \prod_{\substack{p \mid q_1 \\ p \nmid g}} p^{\alpha_p - 1}(p - 1).
$$

上式右端每个奇素数 $p \geqslant 3$ 贡献的因子在 $p \mid g$ 时至少为 $p \geqslant 3$, 在 $p \nmid g$ 时至少为 $p - 1 \geqslant 2$.

当 $g$ 为奇数时, $\varphi(2g) = \varphi(g)$ 且 $\varphi(2^e q_1 g) = \varphi(2^e)\varphi(q_1 g)$, 原不等式等价于 $\varphi(2^e)\varphi(q_1 g) / \varphi(g) \leqslant 2$. 若 $q_1 = 1$, 则 $\varphi(2^e) \leqslant 2$ 当且仅当 $e \in \{0, 1, 2\}$, 即 $q \in \{1, 2, 4\}$. 若 $q_1 > 1$, 为使乘积不超过 $2$, $q_1$ 不能含整除 $g$ 的奇素因子, 也不能含大于 $3$ 的素因子或 $3^2$, 故必有 $q_1 = 3$ 且 $3 \nmid g$, 此时 $\varphi(3g) / \varphi(g) = 2$, 再由 $\varphi(2^e) = 1$ 得 $e \in \{0, 1\}$, 对应 $q \in \{3, 6\}$ 且 $3 \nmid g$.

当 $g$ 为偶数时, $2 \mid g$ 使 $\varphi(2g) = 2\varphi(g)$ 且 $\varphi(2^e q_1 g) = 2^e \varphi(q_1 g)$, 原不等式等价于 $2^e \varphi(q_1 g) / \varphi(g) \leqslant 4$. 若 $q_1 = 1$, 则 $2^e \leqslant 4$ 当且仅当 $q \in \{1, 2, 4\}$. 若 $q_1 > 1$ 且存在奇素数 $p \mid \gcd(q_1, g)$, 则乘积不超过 $4$ 迫使 $q_1 = 3$ 且 $e = 0$, 即 $q = 3$. 若 $q_1 > 1$ 且 $\gcd(q_1, g) = 1$, 则比值化为 $2^e \varphi(q_1) \leqslant 4$. 对任意奇数 $q_1 \geqslant 7$, 若含素因子 $p \geqslant 7$ 则 $\varphi(q_1) \geqslant 6$, 若仅含素因子 $3$ 与 $5$ 则 $q_1$ 至少被 $9$, $15$ 或 $25$ 之一整除从而仍有 $\varphi(q_1) \geqslant 6$. 因此只能取 $q_1 = 3$ 且 $3 \nmid g$ 配 $e \in \{0, 1\}$, 或取 $q_1 = 5$ 且 $5 \nmid g$ 配 $e = 0$, 分别给出 $q \in \{3, 6\}$ 且 $3 \nmid g$, 以及 $q = 5$ 且 $5 \nmid g$. 合并奇偶两类即得引理.

## 按商值穷尽与各几何分支的衔接

下面按 $q \in \{1, 2, 3, 4, 5, 6\}$ 逐一核验定理结论. 先分离基础整除情形. 当 $q \in \{1, 2\}$ 时, $n = qg$ 整除 $2g$, 进而整除 $2mg = 2k$, 即 $n \mid 2k$. 当 $m \in \{1, 2\}$ 时, 对任意 $q \geqslant 1$ 均有 $k = mg$ 整除 $2g$, 进而整除 $2qg = 2n$ 及 $4n$, 即 $k \mid 4n$. 几何上连接 $P_n$ 中心与各顶点及各边中点可将 $P_n$ 切成沿周向依次排列的 $2n$ 个全等直角三角形, $k \mid 2n$ 时沿周向将每连续 $2n / k$ 个基本直角三角形并成一份, 份间跨偶数个基本三角形时由绕中心的旋转对齐, 跨奇数个时借对称半径上的镜面反射对齐, 由此即得全等分割. 凡满足 $n \mid 2k$ 或 $k \mid 4n$ 的情形均由[已形式化的整除条件](../RegularPolygon/Positive.lean)给出证明. 以下只需考察 $q \in \{3, 4, 5, 6\}$ 且 $m \geqslant 3$, 同时恒有 $\gcd(q, m) = 1$ 与 $4 \nmid m$.

### 商 $q = 3$ 的分支

引理给出 $2 \mid g$ 或 $3 \nmid g$. 若 $g$ 为奇数, 则必有 $3 \nmid g$, 结合 $g \geqslant 3$ 知 $a = g \geqslant 5$ 为奇数且 $3 \nmid a$, 边数 $n = 3a$ 为奇数. 因 $4 \nmid m$ 且 $m \geqslant 3$, $m$ 只能是不小于 $3$ 的奇数, 或形如 $m = 2s$ 且 $s \geqslant 3$ 为奇数的偶数. 当 $m \geqslant 3$ 为奇数时, 正 $3a$ 奇数边形分 $am$ 份由 [common.md](common.md) 证明, 其构造在两层斜格的每个方向用相邻两个窗口代换一个位置, 借同一平段为后续各区间预留可借部分, 再经整数分摊逐步改变各区间内实际取用的位置. 当 $m = 2s$ 且 $s \geqslant 3$ 为奇数时, 正 $3a$ 奇数边形分 $2as$ 份由 [odd-sides.md](odd-sides.md) 证明, 例如 $(15, 50)$ 与 $(21, 70)$. 该单层整图取消每根线仅带单一离散色号的限制, 允许线端留出任意有限多孔以衔接跨区间的大步跳移.

若 $g$ 为偶数, 写 $g = 2t$, 由 $g \geqslant 3$ 得整数 $t \geqslant 2$, 所求为正 $6t$ 边形分 $2mt$ 份. 当 $3 \nmid t$ 时, 对任意正整数 $m$ 均由 [six-bars.md](six-bars.md) 借平行短条的周期分摊给出分割. 当 $3 \mid t$ 时, 结合前提 $4 \nmid m$, 正 $6t$ 边形分 $2mt$ 份满足 [diagonal.md](diagonal.md) 的输入条件, 沿对角方向作斜向分层与余数配平即可完成分割.

### 商 $q = 4$ 与 $q = 6$ 的分支

因 $q$ 为偶数且 $\gcd(q, m) = 1$, 此时 $m \geqslant 3$ 必为奇数. 定理中 $g$ 含奇素因子或 $m$ 为偶数的假设随之迫使 $g$ 含有奇素因子. 当 $q = 6$ 时, 引理还保证 $3 \nmid g$.

若 $g$ 为奇数, 记 $a = g$, 则 $a \geqslant 3$ 为奇数, 且在 $q = 6$ 时满足 $3 \nmid a$ 从而 $a \geqslant 5$. 正 $4a$ 边形分 $am$ 份及 $3 \nmid a$ 时正 $6a$ 边形分 $am$ 份均满足 $m$ 为奇数, 由 [rotations.md](rotations.md) 借两层同向旋转斜格上的窗口平移代换统一证明.

若 $g$ 为偶数, 记 $g = 2b$, 则 $b$ 含有奇素因子, 且在 $q = 6$ 时满足 $3 \nmid b$, 此时 $n = 2bq$, $k = 2bm$ 且 $m$ 为奇数. 当 $b$ 为奇数时, 因含奇素因子必有 $b \geqslant 3$, 满足 [mirrors.md](mirrors.md) 在 $q = 4$ 与 $q = 6$ 下的全部条件. 该构造用两张方向不同的斜格图作镜面交换, 在半菱形区域内对相邻两列轮流读数且每行只挪动一格, 使中途连续 $m$ 个位置恰好拼成一份完整原型. 当 $b$ 为偶数时, 写 $b = u d$, 其中 $u \geqslant 2$ 为二的幂, $d \geqslant 3$ 为奇数, 且在 $q = 6$ 时 $3 \nmid b$, 由 [quarter-turn.md](quarter-turn.md) 在 $q = 4$ 与 $q = 6$ 下证明. 该构造取内区与旋转直角的外区两张表, 将同一高度物理点的两层同时交给同一张表, 并在扣减两组时借一小段镜边调换代表元, 使实际列上刚移出的位置不再重入, 从而避开将两层各自折过不保层号的镜轴.

### 商 $q = 5$ 的分支与二的幂情形

当 $q = 5$ 时, 引理迫使 $2 \mid g$ 且 $5 \nmid g$. 写 $g = 2b$, 由 $g \geqslant 3$ 与 $5 \nmid g$ 得整数 $b \geqslant 2$ 且 $5 \nmid b$, 此时 $n = 10b$, $k = 2bm$, $\gcd(5, m) = 1$. 若 $m \geqslant 3$ 为奇数, 定理前提迫使 $g$ 进而 $b$ 含有奇素因子. 其中 $b$ 为奇数时有 $b \geqslant 3$ 且 $5 \nmid b$, 由 [mirrors.md](mirrors.md) 的 $q = 5$ 分支证明. $b$ 为偶数时 $b$ 含奇素因子且 $5 \nmid b$, 由 [quarter-turn.md](quarter-turn.md) 的 $q = 5$ 分支证明.

若 $m$ 为偶数, 由 $4 \nmid m$ 知 $m = 2s$, 其中 $s$ 为正奇数. 此时所求为正 $10b$ 边形分 $4bs$ 份, 输入仅需 $b \geqslant 2$, $5 \nmid b$ 及 $s$ 为正奇数, 不要求 $b$ 含奇素因子, 由整图 [ten.md](ten.md) 统一证明, 例如 $(30, 36)$ 与 $(60, 72)$. 该构造在成对交错串的两条实线上各取一半位置, 横向工作区采用两倍周期步长 $2\Delta_B$ 预留宽度, 在相位回折至标准范围时将色号同步平移. 当 $b$ 为偶数时, 设内表基向量为 $A$ 与 $B$, 外表在复平面上乘 $\mathrm{e}^{-\pi \mathrm{i} / 2} = -\mathrm{i}$ 与 $\mathrm{e}^{\pi \mathrm{i} / 2} = \mathrm{i}$ 作直角转向, 取 $T = -\mathrm{i} A$ 与 $V = \mathrm{i} B$, 横向相位转移取 $2\Delta_V = -2\mathrm{i}\Delta_B$, 以同一镜轴兼顾两张表的半格而另一轴仅走折线, 并由两列真实换位与非竖直周期的有理张成消去对 $b$ 含奇素因子的依赖.

由此可完整确定二的幂分支的分类. 当 $g$ 不含奇素因子时, $g \geqslant 3$ 等价于 $g = 2^r$, 其中整数 $r \geqslant 2$. 定理中 $g$ 含奇素因子或 $m$ 为偶数的假设结合 $4 \nmid m$ 迫使 $m = 2s$ 且 $s$ 为正奇数, 互素关系 $\gcd(q, m) = 1$ 迫使 $q$ 为奇数, 引理在偶数 $g = 2^r$ 下将奇数 $q$ 限定为 $1$, $3$ 或 $5$. 其中 $q = 1$ 满足 $n \mid 2k$ 而落入[已形式化的整除条件](../RegularPolygon/Positive.lean), $q = 3$ 对应 $t = 2^{r-1} \geqslant 2$ 且 $3 \nmid t$ 而落入 [six-bars.md](six-bars.md), $q = 5$ 对应 $b = 2^{r-1} \geqslant 2$ 且 $5 \nmid b$ 而落入 [ten.md](ten.md). 具体而言, $(n, k) = (20, 56)$ 的最大公因数为 $g = 4 = 2^2$, 商为 $q = 5$ 与 $m = 14 = 2 \times 7$, 满足 $\varphi(20) = 8 = 2\varphi(8)$, 对应参数 $b = 2$ 与 $s = 7$, 恰好落入二的幂分支中 $q = 5$ 偶商对应的 [ten.md](ten.md).

## 有限多边形并的闭覆盖

上述各分篇已分别验证各自参数下的无重数覆盖. 其中已直接给出有限个实心闭多边形闭覆盖的分篇无需再作转化, 其余分篇均在除去平面上可忽略的有限条例外直线的一般点集上建立单重覆盖, 即给出由有限个开多边形小片并成的非空共同开原型 $U$ 与单次平面等距变换 $g_1, \dots, g_k$, 使得各像 $U_j = g_j(U)$ 在一般点集上两两不交, 均落在 $P_n$ 内且并集盖满 $P_n$ 的全部一般点. 以下对此给出收回闭覆盖的一般闭包论证.

最后给出从一般点划分回到有限个实心闭多边形之并的严格理由. 用 $g_1(U)$ 替换 $U$ 并用 $g_j g_1^{-1}$ 替换 $g_j$ 将 $g_1$ 化为恒等变换, 则开原型 $U$ 在一般点上含于紧集 $P_n$, 故 $U \subset P_n$ 为有界开集. 记 $\mathcal{L}$ 为 $P_n$ 各边所在直线, 上述有限条例外直线, $U$ 自身全部边界所在直线以及全部等距像 $g_1(U), \dots, g_k(U)$ 边界所在直线的总并集. 因例外直线与分片边界均有限, $\mathcal{L}$ 仅为平面上有限条直线的并集, 其补集 $G = \mathbb{R}^2 \setminus \mathcal{L}$ 为稠密开集, 并被 $\mathcal{L}$ 切分为有限个开凸多边形胞腔与无界开区域. 有界开集 $U \cap G$ 恰由其中有限个非空有界开凸多边形胞腔 $W_1, \dots, W_M$ 组成. 定义紧集

$$
F = \overline{\operatorname{int}(U)} = \bigcup_{l=1}^M \overline{W_l}, \qquad F_j = g_j(F) \quad (1 \leqslant j \leqslant k).
$$

每个闭包 $\overline{W_l}$ 均为内部非空且等于自身内部闭包的紧凸多边形, 故 $F$ 是有限个实心闭多边形之并. 平面等距同胚 $g_j$ 保内部与闭包, 故 $F_j = \overline{\operatorname{int}(g_j(U))}$ 严格为 $F$ 的单次平面等距像. 对 $G$ 的任一连通开胞腔 $W$, 因 $W \cap \mathcal{L} = \emptyset$, $W$ 对每个 $g_j(U)$ 要么完全含于其中要么与之不交, 故对任意一般点 $x \in G$, $x \in F_j$ 当且仅当 $x \in g_j(U) \cap G$. 若存在 $1 \leqslant j < j' \leqslant k$ 使开集 $V = \operatorname{int}(F_j) \cap \operatorname{int}(F_{j'})$ 非空, 由 $G$ 在 $\mathbb{R}^2$ 中稠密必存在 $x \in V \cap G \subset F_j \cap F_{j'} \cap G$, 从而 $x \in g_j(U) \cap g_{j'}(U) \cap G$, 与一般点上的无重数性矛盾, 故 $\operatorname{int}(F_j) \cap \operatorname{int}(F_{j'}) = \emptyset$. 另一方面, 对每个 $j$ 有 $g_j(U) \cap G \subset P_n$, 因 $P_n$ 为闭集且 $\operatorname{int}(g_j(U)) \cap G$ 在开集 $\operatorname{int}(g_j(U))$ 中稠密, 取闭包得 $F_j \subset P_n$. 反之一般点满覆盖给出 $\operatorname{int}(P_n) \cap G \subset \bigcup_{j=1}^k (g_j(U) \cap G) \subset \bigcup_{j=1}^k F_j$. 因有限条直线之并 $\mathcal{L}$ 无内点, $\operatorname{int}(P_n) \cap G$ 在 $\operatorname{int}(P_n)$ 中稠密, 实心闭正 $n$ 边形满足 $\overline{\operatorname{int}(P_n)} = P_n$, 且有限个闭集之并 $\bigcup_{j=1}^k F_j$ 仍为闭集, 两边取闭包即得

$$
P_n = \overline{\operatorname{int}(P_n) \cap G} \subset \bigcup_{j=1}^k F_j.
$$

于是 $\bigcup_{j=1}^k F_j = P_n$, 定理证毕.
