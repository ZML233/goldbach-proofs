# 恢复步骤与下一项研究

[返回入口](README.md)

## 1. 确认实际工作区

在仓库根目录只读检查。若使用独立工作树或云端副本，另一个工作区未提交的文件可能不可见。

```sh
git status --short --branch --untracked-files=all -- research
git log -1 --oneline
git log -5 --oneline -- research/notes
```

同时查看 research/notes 下含 20、21 的文件。V21 应优先查找下列原件。缺失时记录缺口，保留本地未跟踪内容。

| 阶段 | 纸笔与 Lean | 有限检查 |
|---|---|---|
| 合数质量 | QuarterV21Composite.md、QuarterComposite21.lean | verify_composite21.py、composite21_check.txt |
| 联合偏差 | QuarterV21Joint.md、QuarterJoint21.lean | verify_joint21.py、joint21_check.txt |

## 2. V21 第三阶段候选任务

1. 从第二阶段原文抄出 Δlow、Δhigh 的精确定义，逐项还原到 X，重算失败阈值。若符号或口径不合，先修正[缺口页](CurrentBottleneck.md)。
2. 检查最小素因子指数 0.249 至 0.49999999 的区间。若所分解的整数 m≤N 且每个素因子至少 N^0.249，五个因子按重数相乘至少为 N^1.245>N，因此至多四个。另从实际 Selberg 权的支撑核实平方权是否恒为 1，不能只由因子数推出。
3. 按二、三、四因子拆分，写明每项的符号、重数、区间重叠和模型扣除。优先测试所用信息在 V19 对照权下是否保持不变。若不变，先找额外的真实权约束。
4. 若联合阈值已核实，直接控制两段之和，或分别给出相加不超过 0.00706 的上界。高段单独通过时清楚写出低段剩余额度。失败时记录最小反例或障碍，无需凑满固定阶段数。

## 3. 验证与交接

遵循仓库根目录 AGENTS.md 的锁定工具链。在 lean 目录用 `lake env lean --version` 核对版本，按实际文件运行 `lake env lean ../research/notes/QuarterJoint21.lean`。检查定理参数、公理依赖及脚本的输入范围。记录本次运行结果与未运行项。

收尾时写明本次消除了哪一项假设、旧界与新界的共同口径、尚缺的最小命题及下次停止条件。若未恢复 V21，先复核 V19 的弧外输入，避免按摘要重建未经核实的定理。
