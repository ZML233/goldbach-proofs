# V12 补充四　当前三因子区间的条件 BV 型估计

## 定理与范围

QuarterLimit12.grhBV12 假设 Goldbach.GRH。令 Q=⌊N^(2499/5000)⌋，B=⌈N^(3/50)⌉，R=⌈log(N)^30⌉。对所有充分大的自然数 N，所有自然数 X，所有 T⊆[1,Q] 且每个 q∈T 与 N 互素，存在统一的 K>0（先于 N、X、T 选定）使

    ∑_{q∈T} |∑_{n≡N mod q} c(n) − W/φ(q)| ≤ K N / log(N)^25.

内和及 W 都限 1≤n≤N。c=canonical12 N X 在完整方框 [1,N]² 上按 sv=n 聚合 V11 的 triples，保留所有父因子对的重数。grhSaving12 给出任意 ε>0 下最终的 εN/log(N)^24 界。没有数值化充分大起点。

gate 要求 N³<s⁵⁰ 且 s¹⁰⁰<N⁹。allowed 保留中央窗口、首次越界、N^4999<s^22000(∏P)^10000 等限制。定理适用于这组精确定义。V9 第二阶段采用 s≥N^τ，τ≥0.410000001/3，范围不同。V9 的任意固定对数指数结论、加权筛余项及最终亏损预算未由本定理推出。

## 证明检查点

1. shells12 保留 S=2^i B 且 S²<N 的层。all12 由 gate 和 coverage12 证明不漏项。canonical_eq12 证明聚合系数与完整方框相同。
2. geometry12 由 S²<N 得 k=⌊(N−1)/S⌋≥S，由除法余数得 Sk≥N/2。R⁶≤B 和 2(QR)²≤N 保证各层 valid。
3. window12 控制素数区间和。single12 利用 R³≤√S 和 Sk≤N，将每段成本压至常数乘 N log⁴(N)/R。sumCost12 合并区间并只收一次全质量转换损失。finiteBV12 应用 grhUnion12。
4. parameters12 用 log(N)^30=o(N^(1/5000))，最终 R≤N^(1/5000)/2。Q 的指数与该指数之和为 1/2。取整条件同时得到验证。最后使用 R≥log(N)^30。

## 复核

以 V12 标签的上游依赖和 V11、V12 模块为基础，按 QuarterMass12、QuarterCoeff12、QuarterUnion12、QuarterBudget12、QuarterLimit12 的次序生成同名 olean。最终两个模块的 #print axioms 输出见 budget12_check.txt 和 limit12_check.txt。GRH 在定理前提中显式出现。
