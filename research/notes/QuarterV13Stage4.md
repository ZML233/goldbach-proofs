# V13.0 第四阶段　中央窗口的素数补项上界

令 c=canonical12 N X，W=∑_{1≤n≤N} c(n)。每个有效父因子对都计入重数。记 P 为 N−n 是素数的项的质量，R(z) 为 N−n 的所有素因子均不小于 z 的项的质量。本文只处理 gate 中 N³<s⁵⁰ 且 s¹⁰⁰<N⁹ 的区间，并保留 allowed 的全部条件。

## 有限比较

由 active12 和 allowed，c(n) 非零蕴含 N≤4n≤3N。若 4z≤N，则 N−n≥z，素数补项全部计入 R(z)，包括 N−n=z 的情形。若 z≥2，在 R(z) 内，任何 d∈D 且 d∣N−n 都只能是 1，否则 d 的一个素因子小于 z。λ(1)=1，其余位置的平方非负。因此

    P ≤ R(z) ≤ sieveSquare13 N X z.

这里不需要把 2 或整除 N 的素数加入 D。R(z) 使用所有素数，只有上界方向用到 D。没有假设 c(n) 为指示函数。

## 主项估计

取 z=⌊N^0.2499⌋。radiusSpec13 证明最终 4z≤N，z²≤level12 N，log z≥0.2498 log N。记

    S(N) = 2 C₂ ∏_{p∣N, p>2} (p−1)/(p−2).

由 QuarterGRH 中 G1_asymp_lower 和 G1_le_mul_Gset，取 η=0.0001 后，最终 S(N)G(N,z)≥(1−η)² log z。因 4.005 × 0.2498 × (1−η)² > 1，第三阶段的 grhSquare13 给出

    P ≤ R(z) ≤ 4.005 S(N) W / log N + C N / log⁸ N.

grhSift13 假设 Goldbach.GRH。C>0 与充分大起点独立于 X，均未数值化。4.005 为方便核验取的上界。

## 预算检查

budget13 证明对任意固定 ε>0，最终只要可用量 A 扣除其他费用 H 后满足

    A − H ≥ 4.005 S(N) W / log N + ε N / log² N,

就有 A−H−P>0。严格性来自 C N/log⁸ N < ε N/log² N。此条件只充分，不满足它不能推出实际预算为负。

目前未建立实际 A−H 与本段 W 的比较。V10 第一阶段的两种三因子额度分别覆盖 t≤0.045 和 t≤0.049，其中 t=log s/log N。当前 0.06<t<0.09，两者均不适用。本段上界针对原始非负质量，若账目扣除模型主项，还需对齐模型、重数与归一化。下一步应先在实际 X 下估计 W，再对同一区间计算净费用。

## 复核

按 QuarterGRH、QuarterSelberg13、QuarterSift13 的次序编译，另需第二阶段的 QuarterMoment13 及其依赖。公理检查见 sift13_check.txt。
