# 从两个几何条件推出正多边形等分的一致放大上界

本文是一篇 AI 证明稿, 将低比值与高比值两项几何输入作为假设, 已由 Lean 形式化的是从这两项假设出发的条件性推导.

本页的 Lean 源码仅在假定分段几何分割命题成立的前提下推导 $`A(k)`$ 的算术上界, 这些几何前提的分段复核纸笔证明见 [显式界的几何证明](explicit.md).

对正整数 $`N \geqslant 3`$ 与 $`K \geqslant 2`$, 称正 $`N`$ 边形可分成 $`K`$ 份, 在源码中记作 `CanDissect N K`, 是指存在由有限个实心闭多边形组成的同一原型, 各作一次允许整份反射的平面保距变换后, 所得 $`K`$ 份内部两两不交且闭覆盖该正 $`N`$ 边形, 其中原型允许不连通. 对任意正整数 $`n, k, t`$, 本文允许三者之间不互素, 在 $`nt \geqslant 3`$ 下约定 $`kt = 1`$ 的情形分割平凡成立. 给定正整数 $`k`$ 与正整数 $`a`$, [Threshold.lean](../RegularDissection/Threshold.lean) 中的谓词 `Scale k a` 表示对每个正整数 $`n`$ 和每个正整数 $`t`$, 只要 $`nt \geqslant 3`$, $`kt \geqslant 2`$ 且 $`t \geqslant a`$, 正 $`nt`$ 边形都能分成 $`kt`$ 份. 若存在使该性质成立的正整数 $`a`$, 则记其中最小的正整数为 $`A(k)`$, 对应源码中的 `Sharp k (A k)`.

## 两项几何输入与边数整除约化

记 $`x_+ = \max(x, 0)`$ 以对应自然数截断减法, 对任意正整数 $`N, K`$ 记 $`g = \gcd(N, K)`$. 本文以 [BurstScale28.lean](../RegularDissection/BurstScale28.lean) 与 [CurrentRange28.lean](../RegularDissection/CurrentRange28.lean) 中的两项几何条件作为输入假设. 第一项假设 `lowerBand 32768` 为对任意正整数 $`N, K`$, 若 $`3 \leqslant N`$, $`2 \leqslant K`$, $`3g \leqslant N`$, $`32768 \leqslant g`$ 且 $`K / \gcd(2, K) < 11N`$, 则正 $`N`$ 边形可分成 $`K`$ 份. 第二项假设 `upperBand 98304 32` 为对任意正整数 $`N, K`$, 若 $`98304 \leqslant N`$, $`3 \leqslant N`$, $`2 \leqslant K`$, $`11N \leqslant K / \gcd(2, K)`$, $`3g \leqslant N`$ 且 $`32(K - 2N)_+ \leqslant N^3`$, 则正 $`N`$ 边形可分成 $`K`$ 份.

两项假设均只需限定 $`3g \leqslant N`$. 事实上, 对任意满足 $`N \geqslant 3`$ 与 $`K \geqslant 2`$ 的正整数 $`N, K`$, 因 $`g`$ 整除 $`N`$, 商 $`N / g`$ 为正整数. 若 $`3g \leqslant N`$ 不成立, 则 $`N < 3g`$, 故 $`N / g`$ 只能取 $`1`$ 或 $`2`$. 当 $`N = g`$ 时由 $`g \mid K`$ 得 $`N \mid 2K`$, 当 $`N = 2g`$ 时由 $`g \mid K`$ 亦得 $`N \mid 2K`$. 而在 $`N \geqslant 3`$, $`K \geqslant 2`$ 且 $`N \mid 2K`$ 时, 直接应用 [Positive.lean](../RegularPolygon/Positive.lean) 中的既有整除定理 `sides_divide_twice` 即知正 $`N`$ 边形可分成 $`K`$ 份. 反之当 $`N \nmid 2K`$ 时必有 $`3g \leqslant N`$.

## 公共因数判据与一致放大上界

联立两项假设可得 [CurrentRange28.lean](../RegularDissection/CurrentRange28.lean) 中的公共因数判据 `common32`. 对任意满足 $`N \geqslant 3`$ 与 $`K \geqslant 2`$ 的正整数 $`N, K`$, 若 $`g \geqslant 32768`$ 或者同时有 $`N \geqslant 98304`$ 与 $`11N \leqslant K / \gcd(2, K)`$, 且在这两种情形下都满足共同上界 $`32(K - 2N)_+ \leqslant N^3`$, 则正 $`N`$ 边形可分成 $`K`$ 份. 证明时若 $`N \mid 2K`$ 则由既有整除定理得证, 若 $`N \nmid 2K`$ 则有 $`3g \leqslant N`$. 当 $`K / \gcd(2, K) < 11N`$ 时后一分支不成立, 必有 $`g \geqslant 32768`$, 由 `lowerBand 32768` 得证. 当 $`11N \leqslant K / \gcd(2, K)`$ 时, 若处于 $`g \geqslant 32768`$ 分支亦有 $`N \geqslant 3g \geqslant 98304`$, 故两分支均满足 $`N \geqslant 98304`$, 结合共同条件 $`32(K - 2N)_+ \leqslant N^3`$ 由 `upperBand 98304 32` 得证.

若仅假定 `upperBand 98304 32` 成立, 则无需低比值输入即可由 `high32` 得到不要求公因数的大份数区间. 对任意满足 $`N \geqslant 98304`$ 的正整数 $`N`$ 与满足 $`K \leqslant 2N + \lfloor N^3 / 32 \rfloor`$ 的正整数 $`K`$, 若 $`K \geqslant 22N`$, 或者 $`K`$ 为奇数且 $`K \geqslant 11N`$, 则正 $`N`$ 边形可分成 $`K`$ 份. 证明时由上下界知 $`N \geqslant 3`$, $`K \geqslant 2`$ 且 $`32(K - 2N)_+ \leqslant N^3`$. 因 $`\gcd(2, K)`$ 同时整除 $`2`$ 与 $`K`$, 恒有 $`K = \gcd(2, K) \cdot (K / \gcd(2, K)) \leqslant 2(K / \gcd(2, K))`$, 对应 [BurstScale28.lean](../RegularDissection/BurstScale28.lean) 的 `half_lower`, 故 $`K \geqslant 22N`$ 蕴涵 $`11N \leqslant K / \gcd(2, K)`$. 当 $`K`$ 为奇数且 $`K \geqslant 11N`$ 时 $`\gcd(2, K) = 1`$, 同样有 $`11N \leqslant K / \gcd(2, K)`$. 再按 $`N \mid 2K`$ 是否成立分别应用整除定理与 `upperBand 98304 32` 即得结论.

由此可统一推出 $`A(k)`$ 的上界. 在 [BurstScale28.lean](../RegularDissection/BurstScale28.lean) 的定理 `scaled` 中取参数 $`32768`$, $`98304`$ 与 $`32`$. 设正整数 $`k, a, r`$ 满足对一切 $`1 \leqslant n < r`$ 的整数 $`n`$ 均有 $`n \mid 2k`$, 且 $`a \geqslant 32768`$, $`ra \geqslant 98304`$ 及 $`32(k - 2r)_+ \leqslant r^3 a^2`$. 任取满足 $`nt \geqslant 3`$, $`kt \geqslant 2`$ 且 $`t \geqslant a`$ 的正整数 $`n, t`$. 若 $`nt \mid 2kt`$, 由整除定理可分. 若 $`nt \nmid 2kt`$, 则必有 $`n \geqslant r`$, 否则由 $`1 \leqslant n < r`$ 得 $`n \mid 2k`$ 进而 $`nt \mid 2kt`$, 矛盾. 同时由 $`nt \nmid 2kt`$ 知 $`3\gcd(nt, kt) \leqslant nt`$. 当 $`kt / \gcd(2, kt) < 11nt`$ 时, 因 $`t`$ 整除 $`\gcd(nt, kt)`$, 有 $`\gcd(nt, kt) \geqslant t \geqslant a \geqslant 32768`$, 由 `lowerBand 32768` 可分. 当 $`11nt \leqslant kt / \gcd(2, kt)`$ 时, 有 $`nt \geqslant ra \geqslant 98304`$, 且由引理 `grow` 得

$$
32(kt - 2nt)_+ \leqslant 32(k - 2r)_+ t \leqslant r^3 a^2 t \leqslant n^3 t^2 t = (nt)^3,
$$

故由 `upperBand 98304 32` 可分, 即 `Scale k a` 成立.

对任意正整数 $`k`$, 因 $`1`$ 与 $`2`$ 恒整除 $`2k`$, 取 $`r = 3`$ 即得 `all_scales`. 此时 $`a \geqslant 32768`$ 已保证 $`3a \geqslant 98304`$. 按 [CurrentScale28.lean](../RegularDissection/CurrentScale28.lean) 中的 `scale32` 与 `sharp32`, 令 $`a = \max\{32768, \lceil \sqrt{32(k - 6)_+ / 27} \rceil\}`$, 平方后满足 $`32(k - 6)_+ \leqslant 27a^2`$, 故最小正整数 $`A(k)`$ 存在且满足

$$
A(k) \leqslant \max\bigl\{32768, \lceil \sqrt{32(k - 6)_+ / 27} \rceil\bigr\}.
$$

当正整数 $`k`$ 满足 $`1 \leqslant k \leqslant 6 + 27 \cdot 32768^2 / 32 = 905969670`$ 时, 上式右端等于 $`32768`$, 故 `Scale k 32768` 统一成立且 $`A(k) \leqslant 32768`$, 对应 [CurrentRange28.lean](../RegularDissection/CurrentRange28.lean) 的 `uniform905`. 进一步, 对任意正整数 $`k`$, 记首个不整除 $`2k`$ 的正整数为 $`\nu`$, 则 $`\nu \geqslant 3`$ 且对所有满足 $`1 \leqslant n < \nu`$ 的正整数 $`n`$ 均有 $`n \mid 2k`$. 在 `scaled` 中取 $`r = \nu`$, 即得 [CurrentScale28.lean](../RegularDissection/CurrentScale28.lean) 中 `scale_factor` 在参数 $`98304`$ 与 $`32`$ 下的改进上界

$$
A(k) \leqslant \max\bigl\{32768, \lceil 98304 / \nu \rceil, \lceil \sqrt{32(k - 2\nu)_+ / \nu^3} \rceil\bigr\},
$$

其中因 $`\nu \geqslant 3`$ 亦有 $`\lceil 98304 / \nu \rceil \leqslant 32768`$.

## 整除倍数的精确门槛推论

以下对应 [Threshold.lean](../RegularDissection/Threshold.lean) 的推论与等价刻画完全不依赖前文的两项几何假设, 仅假定对给定正整数 $`L`$ 的每个正因数 $`k \mid L`$, 使 `Scale k a` 成立的最小正整数 $`A(k)`$ 存在.

**推论.** 给定正整数 $`L`$, 设每个正因数 $`k \mid L`$ 对应的最小正整数 $`A(k)`$ 均存在, 令 $`K_0 = 1 + \max_{k \mid L} k(A(k) - 1)`$, 其中最大值取遍 $`L`$ 的全体正因数 $`k`$. 则对任意满足 $`N \geqslant 3`$, $`M \geqslant 2`$, $`M \mid LN`$ 且 $`M \geqslant K_0`$ 的正整数 $`N, M`$, 正 $`N`$ 边形都能分成 $`M`$ 份. 进一步, 使该性质对每个正整数 $`N \geqslant 3`$ 与 $`M \geqslant 2`$ 成立的最小正整数门槛 $`K(L)`$ 恰等于 $`K_0`$.

先证 $`K_0`$ 为充分门槛, 对应 `normalize` 与 `of_scales`. 任取满足条件的正整数 $`N, M`$, 令 $`t = \gcd(N, M) \geqslant 1`$, 记正整数 $`n = N / t`$ 与 $`k = M / t`$, 则 $`N = nt`$, $`M = kt`$ 且 $`\gcd(n, k) = 1`$. 由 $`M \mid LN`$ 得 $`kt \mid Lnt`$, 约去正整数 $`t`$ 得 $`k \mid Ln`$, 结合 $`\gcd(k, n) = 1`$ 即知 $`k \mid L`$. 由 $`K_0`$ 的定义有严格不等式 $`k(A(k) - 1) < K_0`$, 结合 $`K_0 \leqslant M = kt`$ 得严格不等式 $`k(A(k) - 1) < kt`$. 两边同除以正整数 $`k`$ 得整数间的严格不等式 $`A(k) - 1 < t`$, 故 $`t \geqslant A(k)`$. 再由 $`nt \geqslant 3`$, $`kt \geqslant 2`$ 及 $`A(k)`$ 的定义知正 $`N`$ 边形可分成 $`M`$ 份.

再按 `sharp_iff` 逆向证明 $`K(L) = K_0`$. 由充分性及 $`K_0 \geqslant 1`$ 知 $`K(L) \leqslant K_0`$. 反设某正整数门槛 $`K \geqslant 1`$ 使上述性质对所有 $`N \geqslant 3`$ 与 $`M \geqslant 2`$ 成立, 但存在正因数 $`k \mid L`$ 使得 $`k(A(k) - 1) \geqslant K`$. 若 $`A(k) - 1 = 0`$, 则 $`0 \geqslant K`$, 与 $`K \geqslant 1`$ 矛盾, 故 $`A(k) - 1 \geqslant 1`$. 现对任意满足 $`nt \geqslant 3`$, $`kt \geqslant 2`$ 且 $`t \geqslant A(k) - 1`$ 的正整数 $`n, t`$, 令 $`N = nt`$ 与 $`M = kt`$. 由 $`k \mid L`$ 知 $`kt \mid Lnt`$, 即 $`M \mid LN`$, 对应源码 `lift`, 同时由 $`t \geqslant A(k) - 1`$ 得 $`M = kt \geqslant k(A(k) - 1) \geqslant K`$, 故由门槛 $`K`$ 的性质知正 $`nt`$ 边形可分成 $`kt`$ 份. 这表明正整数 $`A(k) - 1`$ 已满足 `Scale k (A(k) - 1)`, 与 $`A(k)`$ 的最小性矛盾. 因此对每个正因数 $`k \mid L`$ 必有 $`k(A(k) - 1) < K`$, 即 $`K \geqslant K_0`$, 从而

$$
K(L) = 1 + \max_{k \mid L} k(A(k) - 1).
$$

上式是用各因数对应的 $`A(k)`$ 表示 $`K(L)`$ 的精确式, 并不代表其中全部 $`A(k)`$ 已算得具体数值. 作为无条件特例, 当正整数 $`k \mid 4`$ 时, 对任意满足 $`nt \geqslant 3`$ 与 $`kt \geqslant 2`$ 的正整数 $`n, t`$ 均有 $`kt \mid 4nt`$, 引用整除四倍边数的既有定理, 见 [Positive.lean](../RegularPolygon/Positive.lean) 与 [Threshold.lean](../RegularDissection/Threshold.lean) 中的 `sharp_of_dvd_four`, 即得 $`A(k) = 1`$.

## 可复用的中间证明与编译说明

同目录下另有四项中间证明可供独立复用, 此处仅概述用途作为简短索引, 具体前提均以各链接源码中的假设为准. [StrictFlow28.lean](../RegularDissection/StrictFlow28.lean) 中的 `strict_flow` 在该定理全部几何条件及源层误差的振幅界与误差估计下, 修正初值得到有效边实权落在 $`[\varepsilon, 1 - 1039\varepsilon]`$ 内的可积单位流, 当 $`\varepsilon > 0`$ 时给出严格正下界. [CenterPolygon28.lean](../RegularDissection/CenterPolygon28.lean) 中的 `polygon_paths` 对固定位移一致地从每个可达点对的多条可行路径中按有限次仿射判断选出一条. [StrictRectangles28.lean](../RegularDissection/StrictRectangles28.lean) 中的 `flow_rectangles` 在基本域闭包紧等条件下, 用有限族守恒周期函数的差分一致逼近旋转对称化实流与旋转不变权之差的周期和, 并给出一致绝对值总和界. [CurrentCircles28.lean](../RegularDissection/CurrentCircles28.lean) 中的 `Has.circles` 构造满足轨道重数平衡的旋转协变有号整数权及相应的周期逼近, 该有号整数权可取负值或大于 $`1`$ 的整数, 绝不等同于 $`\{0, 1\}`$ 匹配, 本文亦不声称已无条件证明前文两项几何输入. 纸面证明的整数化方法归于 [Libra (yingqi-z20)](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/整数化.md), 相关有理比例构造见其 [任意有理比例](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/任意有理比例.md).

上述源码使用 Lean 4.37.1, 目前仅各源文件在 Colab 留有编译记录. 公开库的 `OddFour/Rules.lean` 与编译时保留的旧版存在导出方式与一处证明写法差异, 本文不声称已在公开仓库全量重编. 如需按模块构建, 可在仓库根目录分别执行 `lake build RegularDissection.CurrentScale28` 与 `lake build RegularDissection.CurrentCircles28`.
