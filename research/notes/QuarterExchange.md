# 中央区间筛第四阶段 · 对全部 Rosser 差额交换求和

## 精确分解

沿用第三阶段的 P、D 和截断。对 n = N−p，令 d = gcd(P,n)，m = n/d。则 gcd(P/d,m) = 1。反过来，若 d | P 且 gcd(P/d,m) = 1，则 gcd(P,dm) = d。不能改成 gcd(P,m) = 1，后者会漏掉 d 与 m 共有素因子的情形。

令 w 为 Rosser 下界权重，ℓ(d) = 1_{d=1} − ∑_{e|d} w(e)。令 W(d) 为上述互素条件及中央素数条件下 log p 的和。exchange 证明 G log N = ∑ ℓ(d) W(d)。这里覆盖所有 d，含三个及更多筛素因子的情形。该式是有限重排，尚未证明 Type II 分布估计。

## 模型与单侧误差

写 H = floor(3N/4) − floor((N−1)/4)。实验模型按每个筛素数的同余密度独立相乘。

    b(d) = H · ∏_{l|d} 1/(l−1) · ∏_{l|P/d} (l−2)/(l−1)     (l 为素数)
    B = ∑ ℓ(d)b(d)
    E = ∑_{ℓ(d)>0} ℓ(d) max(b(d)−W(d),0)² / b(d)
    δ = sqrt(E/B)     (B > 0)

Lean 的 Accurate 要求存在满足 b(1) = H · sieveDensity、∑_{e|d,d|P} b(d) = H · ν(e)、非零损失行正性和 E ≤ 0.17² B 的模型。Lean 对模型使用显式条件。上式乘积在实验中通过子集求和逐个核对整除条件，未在 Lean 内构造通用乘积实例。只控制不足的行即可得到 ∑ ℓ(d)W(d) ≥ (1−δ)B。model_sum 消去重复主项，combined 得到有限下界

    siftedSum ≥ (1−δ)b(1) + δ H mainSum(w) − lowerErrSum.

结合原有素数分布和密度极限，clean_blend 对每个 ε > 0、充分大偶数，在 Accurate 条件下给出

    C/Θ ≥ 0.83 · 5 exp(−γ) + 0.17 · (10/s) log(s−1) − ε，s = 2.4999999。

主系数约 2.605773。17% 是选定的充分门槛，未证明一般成立。样本并未进入可保证主项近似的显式范围。无条件统一下界仍保留第三阶段的 1.62186 Θ + G。

## 实验

exchange.csv 与修订后的 recovery.csv 使用相同的 120 个 N。actual 是 G/Θ，model 是 B/(Θ log N)，lower 是 (1−δ)model。pair 列只统计 d 含两个素因子的行。repeated 是 m 与 d 不互素的贡献，已包含在 actual 中。two_sided_delta 使用全部平方偏差。两程序分别按 d,m 与 p 枚举，共用 Rosser 权重计算。两套结果的总量及双素因子行相差小于 6×10⁻¹⁰（CSV 舍入）。δ 平均为 0.032545，最大为 0.049216。双侧误差均值为 0.057397。有限数据不能推断逐个充分大偶数的误差界。

## 复核

从仓库根目录解压。依赖 V2 的 QuarterSharpStandalone 及前两个阶段的 QuarterSigned、QuarterRecovery、QuarterBoundary。在 lean 目录备齐上游依赖后执行

```powershell
foreach ($name in 'QuarterSharpStandalone','QuarterSigned','QuarterRecovery','QuarterBoundary','QuarterExchange','QuarterBlend','QuarterThreshold') {
    lake env lean -R ../research/notes -o ".lake/build/lib/lean/$name.olean" "../research/notes/$name.lean"
    if ($LASTEXITCODE -ne 0) { break }
}
```

两份实验程序用 C++17 编译，保留 assert，运行时把标准输出分别保存为 CSV。

## 数值常数与目标

QuarterThreshold 由 γ < H₂₅₆ − log 256 及对数级数证明 exp(−γ) > 0.5602。取 ε = 0.0005，主系数下界扣除 ε 后仍大于 2.60。conditional_mass 所需的 Accurate 仍是条件。conditional_pairs 还需第二阶段的 A ≤ 1.80 C 与 L ≤ 0.04 Θ。两个条件定理均未使用 GRH。对所有充分大偶数证明这些前提仍是开放的研究任务。
