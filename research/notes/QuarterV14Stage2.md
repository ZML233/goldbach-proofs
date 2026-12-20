# V14.0 第二阶段　重数上界与候选集合密度

取 X=⌊N^0.410000001⌋，W=total N (canonical12 N X)，D=candidates14 N。

## 六个顶点的配对

QuarterMatch14.sharpCap14 将上一阶段的 15 降至 10。六个顶点的 15 条边分成五组，每组三条互不相交的边。Lean 内核检查这五组的大小和互斥性。若某一组全是有效对，三个越界乘积相乘后再取 100 次方，至少为 N^123。六个不同素因子的乘积整除 v，故上界严格小于 N^118。于是每组至少有一条缺边，五条缺边互异。

sharpMass14 给出 W≤10|D|。sharpBudget14 取代第一阶段的预算系数 60.075，在显式 GRH 假设下给出系数 40.05 的充分条件。上一阶段的十对样例仍由整数脚本验证。

## 倒数和及对数权

QuarterDensity14 令 B=⌈N^0.06⌉−1，S 为 1 至 N 中所有素因子大于 B 的整数，含 1。D⊆S。设 R=∑_{m∈S}1/m。product14 对 (m,a)∈S×[1,B] 使用乘积单射。由 m 与任意这样的 a 互素，ma=m′a′ 推出 m∣m′ 且 m′∣m。因此

    R H_B ≤ H_{NB} ≤ 1+log(NB).

当 log N≥100，H_B≥log(B+1)≥0.06 log N，log B≤0.06 log N，故 R≤18。

logWeight14 用 log n=∑_{d∣n}Λ(d)。对 n∈S，m=n/d 仍在 S。映射 (n,d)↦(m,d) 为单射，放宽 d 的条件后可用 Mathlib 的 Chebyshev.psi_le_const_mul_self。

    ∑_{n∈S}log n ≤ ∑_{m∈S}ψ(N/m) ≤ (log 4+4) N R.

每个 n∈D 满足 log n≥log(N/4)≥0.98 log N。结合 5.4×18<0.98×100 得到 density14 和 total14 的无条件界

    |D| ≤ 100 N/log N，W ≤ 1000 N/log N.

split14 另将 W 按最小素因子 s 精确分解，保留 N³<s⁵⁰、s¹⁰⁰<N⁹ 和原来的重数。

## 预算含义

结合 V13，在 GRH 下最终 P≤4005 S(N)N/log² N + C N/log⁸ N，其中 S(N) 指 V13 的 singular13。这个推论是上述定理的代入。常数 4005 尚不足以验证最终预算。密度估计放宽到了整个 S，未利用上端点、两个大因子和具体的越界区域。后续应逐段估计 split14 的内和及相应模型主项。

依次编译 QuarterPool14、QuarterMatch14、QuarterDensity14。公理检查见 density14_check.txt。
