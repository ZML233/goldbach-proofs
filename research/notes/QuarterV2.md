# 中央区间筛 V2 研究记录

基于上游 44c0881bd41223e506a4127f347bfa32abb25066。保留原有 QuarterFifth.lean。独立核验优先用 QuarterSharpStandalone.lean，它已合并基础定义，勿与分模块版本同时导入。

对充分大的偶数 N，在文件声明的 DirichletHypothesis 前提下，sharp_upper 将 small 的上界压至 0.314 Θ。sharp_residual 给出 1.30786 Θ ≤ 素数对数 + outside + 三因子层 + 四因子层。后三项仍待控制，不能直接推出素数对下界。

在 lean 目录中，准备好上游依赖后运行

```powershell
lake build Conjectures.Goldbach.BlueRoughFifthExplicitMass Conjectures.Goldbach.RoughFifthBridge Conjectures.Goldbach.GrhProgressionError
lake env lean ../research/notes/QuarterSharpStandalone.lean
```

独立版在研究环境已通过 Lean 4.36.0 检查。四条 #print axioms 的输出仅含 propext、Classical.choice、Quot.sound。定理的显式前提仍然存在。QuarterSharpOfficial.lean 是可选接入文件，尚未完成 import Main 的端到端编译。三个 C++ 程序仅供数值实验。
