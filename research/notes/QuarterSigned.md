# V3 第二阶段 · 三个统计量能给出多强的素数对下界

本文件直接使用 QuarterSharpStandalone 的 clean 和 pairs。clean 保留中央闭区间中满足 N < minFac(N−p)^5、N−p > 1 且补数无平方因子的素数 p。记 k = Ω(N−p)，其范围是 1 到 4。R、S、T、U 分别为四层的基数。S 包含全部二因子项。

令 C 为 clean 的基数，A 为 k 之和，L 为 (−1)^k 之和。下表给出每个候选对线性组合的贡献。

| k | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| 5−2k−(−1)^k | 4 | 0 | 0 | −4 |

因此 (5C−2A−L)/4 = R−U。对非负的四层计数，若 R ≥ U，将 (R,S,T,U) 改为 (R−U,S+U,T+U,0) 不改变 C,A,L。这说明仅依赖三个量的普适下界在实数分层模型里最多达到 R−U。Lean 的 optimal 直接验证了对应线性权重的上限。真实整数还满足额外约束。

## 条件及限制

若 C ≥ 2.60 Θ、A ≤ 1.80 C、L ≤ 0.04 Θ 同时成立，target 给出 R ≥ 0.90 Θ。三项估计均未证明。联合条件 5C−2A−L ≥ 3.60 Θ 更宽松，但它等价于 R−U ≥ 0.90 Θ，不能用它循环证明原目标。

以 Θ 为单位，假设 C ≥ m ≥ 0，A ≤ 1.8 C，L = 0。balanced_threshold 证明仅靠这些约束对所有非负实数分层保证 R ≥ 0.90 的充要条件是 m ≥ 18/7。最坏分布为 (7m/20,m/2,3m/20,0)。取 m = 1.62186 得 R = 0.567651。这是放松模型的例子，不是哥德巴赫反例。下一步需要引入额外算术约束，或加强候选下界。

## 复核

在 lean 目录且 V2 上游依赖准备好后运行

```powershell
lake env lean -R ../research/notes -o .lake/build/lib/lean/QuarterSharpStandalone.olean ../research/notes/QuarterSharpStandalone.lean
lake env lean ../research/notes/QuarterSigned.lean
```

在 research/notes 下用 C++17 编译 check_signed.cpp。程序遍历 N = 6 floor(1000000 j/6)，1 ≤ j ≤ 120。独立用素数筛计算 R，直接分解补数计算三个统计量，整数核验恒等式，输出到标准输出。signed.csv 中 C_theta、L_theta、lower_theta、R_theta 分别以 Θ 归一化，A_C 为 A/C。Θ 使用双精度近似。样本全部满足三个充分条件，无法据此推断所有充分大的偶数。未使用 GRH。
