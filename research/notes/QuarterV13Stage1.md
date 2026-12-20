# V13 第一阶段　从分布估计到加权误差

沿用 QuarterLimit12 的 canonical12、level12 和全质量 W。当前对象仅为 0.06<log_N s<0.09 且满足 allowed 的序列。设 Δ(q) 为 n≡N (mod q) 的质量减 W/φ(q)。T 是 [1,level12 N] 中与 N 互素的模数的任意子集。ω 只数不同素因子。

## 已验证

- countAP13 将同余项写作 N−jq，故至多 ⌊N/q⌋+1 项。point13 使用非负性和系数上界 105，得到 |Δ(q)|≤210N/φ(q)，无需 GRH。
- cauchy13 对每项应用柯西不等式，得到 (∑ 3^ω(q)|Δ(q)|)² ≤ (∑ |Δ(q)|) 210N M(T)，其中 M(T)=∑ 9^ω(q)/φ(q)。
- weightedGRH13 将 grhBV12 代入，右侧至多 K N² M(T)/log²⁵ N，K 已吸收 210。该定理只取 Goldbach.GRH 为解析前提。
- signed13 与 conditional13 允许任意实系数 |b(q)|≤3^ω(q)。另给定固定 M>0，若 M(T)≤M log⁹ N，则 |∑ b(q)Δ(q)|≤C N/log⁸ N。常数 C 与阈值独立于 X、T、b。指数 8 来自 (25−9)/2。

## 待证

对实际 Selberg 平方权，需证明按最小公倍数分组后的系数界及平方自由支撑。另须独立证明二次矩界。对平方自由 q 可从 ∏_{p≤Q}(1+9/(p−1)) 出发，用 (1+x)^9≥1+9x 和 Mertens 乘积估计。此处未将该估计视为已验证，也未改动最终亏损预算。

编译时将 V12.1 模块的 olean 目录加入 LEAN_PATH，使用 Lean 4.36.0 检查 QuarterWeighted13.lean。
