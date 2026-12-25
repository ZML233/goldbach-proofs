# 结论的证据与适用范围

[返回入口](README.md) · 本次交接核对了远端文本和定理签名，未重新编译 Lean 或运行数值脚本。

## 直接可核查

[正负部分拆](MathematicalDefinitions.md) 是有限求和恒等式。下表列出基线中已有的 Lean 源码及其覆盖范围，引用前请读完整前提。

| 源文件 | 可以核查的内容 | 仍需提供 |
|---|---|---|
| [QuarterAudit19.lean](../notes/QuarterAudit19.lean) | uniformAP、intervalAP 显式接受 Goldbach.GRH；powerFloor 等检查调参下限 | GRH 前提及在具体窗口的应用 |
| [QuarterArc19.lean](../notes/QuarterArc19.lean) | approxCost、outerMain、separate、countCost 的实数不等式 | 弧覆盖、解析估计和计数输入 |
| [QuarterPoint19.lean](../notes/QuarterPoint19.lean) | transfer、sandwich、exponents | 从具体权导出所需界 |
| [QuarterBlind19.lean](../notes/QuarterBlind19.lean) | 有限权变动、容量及数值比较 | 渐近容量和原权的解析性质 |

## 有条件的纸笔结果

1. [V19 异常集](../notes/QuarterV19Arc.md) 在 GRH、模型极限和固定窗口输入下提出，对固定 ε>0，区间 [Y,2Y) 内 |X−c|≥ε 的偶数个数为 O_ε(√Y log⁵Y)。依赖 BWA.getApprox 及内弧估计。
2. [V19 逐点主弧](../notes/QuarterV19Point.md) 使用 GRH 逼近、V17 矩形卷积 BV 与模型极限，将逐点问题归到弧外系数 Z。仍缺 Z 的单侧界。
3. [V19 对照权](../notes/QuarterV19Blind.md) 在所列输入下展示同余数据的局限。结论只涉及允许改变的权类。

## 不可据此宣称

没有据此得到所有充分大偶数的局部界或整个中央窗口下界。有限脚本只检验其输入范围。检查公理依赖时也要读定理参数，显式假设不会因没有 sorryAx 而消失。V20–V21 数值见[待核记录](CurrentBottleneck.md)。
