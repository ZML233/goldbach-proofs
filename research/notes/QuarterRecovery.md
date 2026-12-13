# 中央区间筛第三阶段 · 回收 Rosser 下界差额

依赖 V2 的 QuarterSharpStandalone 和第二阶段的 QuarterSigned。分析沿用仓库里的第五根截断与素数分布估计，无需 GRH。源码采用上游 RoughFifthMass 的逐项展开和 QuarterFifth 的极限证明。

## 无条件结果

令 z = floor(N^(1/5))+1，s = 2.4999999，D = floor(z^s)，P 为小于 z 且不整除 N 的素数之积。对中央闭半窗内每个素数 p，令 g = gcd(P,N−p)。记 λ 为该层级的下界 Rosser 权重，定义

    G = Σ_p log(p)/log(N) · [1_{g=1} − Σ_{d|g} λ(d)].

当 D 超过全部筛素数时，方括号逐项非负。g = 1 时为零。exact_gap 在有限和中精确保留差额，count_gain 在任一固定 2 < s < 5/2 下传递到渐近下界，再用原有非平方自由项估计清理。clean_gain 对充分大的偶数得到

    C ≥ 1.62186 Θ + G，G ≥ 0.

其中 C 是清理后的候选数。s 对应的主项系数 10 log(s−1)/s 约为 1.62186023064。尚无 G ≥ c Θ（固定 c > 0）的证明。保留差额没有给出新的统一常数，也不能把旧主项和 G 当作相互独立的估计。

## 可单独估计的部分

若 g = qr，q < r 为两个不同素数且 r < D ≤ rq³，则四个除数的权重依次为 1,−1,−1,0，方括号恰为 1。这里限制的是 g 的因子，不要求 N−p 本身是半素数。pair_loss 与 subset_gain 允许对任意满足这些条件的补数子集累加。若只考虑数目，其每项权重至少为 log(N/4)/log(N)。

固定 qr 后，D ≤ (qr)q²。若另起线性筛仍筛到 N^(1/5)，以 a,b 表示 q,r 对 N 的对数指数，采用 a ≤ b、s/5 ≤ b+3a、a+b+2/5 < σ 的理想化模型，必有 σ > 0.64999999。fresh_level 仅证明这条代数蕴含。实际 D 有取整，不能直接把有限 N 的边界替换成上述无误差条件。改用交换变量或其他权重不受此结论直接约束。

## 实验与限制

check_recovery.cpp 对 N = 6 floor(1000000 j/6)，1 ≤ j ≤ 120 枚举中央素数，按 g 的不同素因子子集计算权重。列 two、three、more 分别来自 2、3、至少 4 个不同筛素因子。net 为 (C−G)/Θ。浮点归一化仅供观察。全部 C 均与前一阶段独立程序一致。G/Θ 的最小、平均、最大值约为 0.05646、0.32810、0.48177。其中两个筛素因子贡献的平均值约为 0.26163。没有样本达到 0.97814。渐近定理没有给出可用于这些样本的显式起点。

transfer 仍需 G ≥ 0.97814 Θ、A ≤ 1.80 C、L ≤ 0.04 Θ，才能推出 R ≥ 0.90 Θ。三项均待证明。下一步可把 g=qr 写成 N = p + qrm，检验按 m 交换变量后的筛选范围及误差。

## 复核

在 lean 目录准备 V2 上游依赖后，按下列顺序运行 PowerShell。

```powershell
foreach ($name in 'QuarterSharpStandalone','QuarterSigned','QuarterRecovery','QuarterBoundary') {
    lake env lean -R ../research/notes -o ".lake/build/lib/lean/$name.olean" "../research/notes/$name.lean"
    if ($LASTEXITCODE -ne 0) { break }
}
```

在 research/notes 目录用 C++17 编译 check_recovery.cpp，程序向标准输出写入 CSV。编译时保留 assert。

第四阶段复核修订。原枚举中若除去若干因子后最后留下一个仍低于截断的素数，最小素因子表的零标记会使程序过早退出。已更新 check_recovery.cpp、recovery.csv 和上面的统计。120 行中 119 行的总回收量变化，clean 列没有变化。此处仅修正有限实验。
