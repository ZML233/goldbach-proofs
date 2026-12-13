# V4 第一阶段 · 整除密度模型与截断

本增量依赖 research-v3.0 的 QuarterThreshold，新增定理不依赖 GRH。约定 S 是 BoundingSieve，P 是无平方因子的筛素数乘积，H 是区间长度，ν(p) 是局部整除密度。以下乘积只对素数取值。

## 精确模型

对 d | P，定义 b(d) = H ∏_{p|d} ν(p) ∏_{p|P, p∤d} (1−ν(p))。
用素因子集合的幂集展开乘积，规定 e 的所有素因子必须被选中，剩余素数各自贡献 ν(p)+(1−ν(p))=1，得到 ∑_{e|d,d|P} b(d) = Hν(e)。在中央筛中 ν(p)=1/(p−1)，b(1) 是 H 乘以原筛密度。H>0 时每行均为正。若两个模型在某些行不同，取最大的不同下标，整除和中其余倍数项必然相同，矛盾。唯一性限于 P 的约数。

V3 的 Accurate 对充分大偶数等价于固定模型的单侧误差 E ≤ 0.0289 B。这里 B 是所有模型行乘以 Rosser 损失系数后的总和，E 的定义见 QuarterExchange。若 B=0，直接使用不等式，不做除法。这个等价关系并不证明误差小。

## 两种截断

设 U 为保留的正损失行，Bᵤ、Eᵤ 为相应部分和。被舍弃的模型质量为 B−Bᵤ。

1. QuarterTail 给出 E ≤ Eᵤ + B−Bᵤ，再使用 V3 误差条件。
2. QuarterHead 只对 U 使用单侧平方误差估计。若 Eᵤ ≤ δ² Bᵤ、δ>0 且 (1−δ)Bᵤ ≥ 0.83 B，便能得到原条件下界。此处直接舍弃其余非负贡献，不需要证明整个 E 的上界。U 可以随 N 变化。只取 U 时也需估计被保留的模型质量。

第二种方法仍须证明对所有充分大偶数存在满足条件的 U 和 δ。即使 d ≤ √N，W(d) 仍含 gcd(P/d,m)=1 的条件，不能直接套用通常的素数等差数列分布估计。两条路线在推出 0.90 Θ 前仍需第一因子矩与奇偶差估计。

## 数值复核

在 research/notes 里用 g++ -O3 -std=c++17 check_tail.cpp -o check_tail 编译，运行后将标准输出以 UTF-8 存为 tail.csv。执行 python summarize_tail.py 统计。CSV 前 12 列与 V3 exchange.csv 一致。tail_mass_XX 和 tail_energy_XX 是 d>N^(XX/100) 各行的模型权重和单侧误差分别除以 B 的值。120 个测试点为 N = 6 floor(j·10⁶/6)，j 从 1 到 120，所有数值均为浮点诊断。U 取 d≤√N 时，直接截断通过 6 组，先对 U 估计再舍去其余贡献通过 120 组。后者的最小折后比例约为 0.89522。有限结果不能用于证明渐近前提。

## Lean 复核

先按 QuarterExchange.md 在 lean 目录生成 V3 依赖，再执行以下 PowerShell 命令。

```powershell
foreach ($name in 'QuarterModel','QuarterUnique','QuarterTail','QuarterHead') {
    lake env lean -R ../research/notes -o ".lake/build/lib/lean/$name.olean" "../research/notes/$name.lean"
    if ($LASTEXITCODE -ne 0) { break }
}
```
