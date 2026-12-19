# V12 补充三　多区间合并与全质量误差

QuarterUnion12.lean 导入 QuarterFinish12 和 QuarterCoeff12。沿用补充一 QuarterMass12 与补充二的定义。以 I 表示有限个互不重叠的矩形 [m,m+l) × [1,1+k)，D 为并集，c(n) 为 D 上按 sv=n 聚合的权，W 为 1≤n≤N 的总质量。

## 有限结论

grhUnion12 显式假设 Goldbach.GRH。在 N>0，(B−1)^50≤N³≤B^50，1≤R≤Q，且每个矩形满足 Strip12.valid 时，对任意 T⊆[1,Q] 且每个 q∈T 与 N 互素，有统一 C>0 使

    ∑_{q∈T} |∑_{1≤n≤N, n≡N mod q} c(n) − W/φ(q)|
      ≤ ∑_{d∈I} stripCost12(C,N,Q,R,d)
        + 105 ⌊N/B⌋ (1+log Q)² ⌊log₂ Q⌋.

每个 stripCost12 是第四阶段单区间的小导子与大导子两项之和。无需 T 中的模数平方自由。union_identity12 先对剩余类和互素指示函数使用 collapse12，再在并集上拆分。对 T 之外的模数取合法剩余类，利用非负性限制求和。最后对整个 D 调用一次 triples_transfer12。omega_total12 用 2^ω(q)≤q 控制权重。全质量转换的代价不乘区间数。

## 具体覆盖

family12 取 S=2^i B，0≤i<t，m=l=S，k=⌊(N−1)/S⌋，J=⌊log₂(2S)⌋+1。separated12 证明不交。coverage12 在 B>0、N>0、(B−1)^50≤N³、N⁹≤(2^t B)^100 下证明所有非零项都在并集中。严格条件 4sv≤3N 保证 Sv≤N−1，即使 S 整除 N 也不漏项。

double_valid12 处理整数取整与端点。下一步要对目标参数证明每段的三个平方根条件，并对成本和作渐近估计。这里没有形式化大 O 结论，也没有推出最终筛预算。
