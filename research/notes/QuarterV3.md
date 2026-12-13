# 中央区间筛 V3 研究索引

增量基于 V2 的 QuarterSharpStandalone.lean。仓库保留 V1、V2 文件。本阶段没有证明哥德巴赫猜想。

1. QuarterV3 在显式 DirichletHypothesis 条件下将 small 的上界收紧至 0.31293 Θ。QuarterWeight 无条件证明 E = P₃ + 2P₄，其中 E 是去掉最小素因子后余因子的超额因子数之和。五组样本可由 check_v3.cpp 重现。
2. QuarterSigned 用候选总数、因子总数、奇偶差得到下界，证明线性模型的限制。
3. QuarterRecovery 与 QuarterBoundary 保留 Rosser 下界差额 G。无条件得到充分大偶数的 C ≥ 1.62186 Θ + G，G ≥ 0。实验已修正最后一个小素因子遗漏。
4. QuarterExchange、QuarterBlend、QuarterThreshold 对回收项交换求和。条件性推导仍需 Accurate、第一因子矩上界及奇偶差上界。详情见 QuarterExchange.md。第一阶段的 GRH 分支不参与这一推导。

## 复核

在 lean 目录准备 V2 所需的上游依赖后运行

```powershell
foreach ($name in 'QuarterSharpStandalone','QuarterV3','QuarterWeight','QuarterSigned','QuarterRecovery','QuarterBoundary','QuarterExchange','QuarterBlend','QuarterThreshold') {
    lake env lean -R ../research/notes -o ".lake/build/lib/lean/$name.olean" "../research/notes/$name.lean"
    if ($LASTEXITCODE -ne 0) { break }
}
```

各实验独立使用 C++17 编译并保留 assert。CSV 是有限样本的输出，浮点归一化只供观察。
