# V11 第一阶段 · 本原特征大筛接口和清理后的极限下界

## 1. 结论

使用研究分支 V10 提交 1ce582f30 上的 BuchstabSharpPrimitiveCharacterBilinearBound，直接证明 QuarterFifth.Dyadic11.scale。另由 V1 的 count_lower 和 V2 的 Switch.negligible 推出对每个固定实数 c<4 log(3/2)，充分大偶数均有 Signed.mass N ≥ c θ(N)。特别可取 1.62186043。此推论不使用 GRH，也没有提高极限常数 4 log(3/2)≈1.6218604324326575。不能把严格不等式推到端点，充分大阈值可依赖 c。V3 的额外 credit 项不包含在新小数界中。

## 2. 对接 V9 第二阶段

对整数 D>0，weight 在 D≤r<2D 时取 1/φ(r)，其余取零。上游要求 (φ(r)/r)|weight(r)|≤C，取 C=1/D 即可。区间端点 2D 的权为零，连续二进分组不会重复。block 是逐个本原特征计算两个特征和的模再相乘，对特征和导子加权求和。未假定系数非负。

每个区间块 i 的系数 aᵢ,bᵢ 在两个固定整数区间上定义，长度分别 l,k。可用零延拓处理不同子区间。若所有块的两个平方模总和分别至多 A,B，则

    ∑ᵢ blockᵢ ≤ (√l+2D)(√k+2D)√A√B / D。

single 调用上游定理，grouped 对块使用 Cauchy，factor_bound 放宽平方根，scale 合并能量前提。没有额外的块数因子。取 V9 的 l≈S、k≈N/S、A≪S、B≪N/S，得到同一尺度的量级

    N/D + N/√S + √(NS) + D√N。

这一步只估计绝对值，不能给出有符号负相关。V9 的实际分解如何构造这些系数、逐尺度能量上界、诱导特征与小导子处理、主特征修正及全局 BV 求和仍未在此证明。V10 方案 B 的剩余额度仍为 0.00129099 b₁。下一步优先把每个 v 的区间重数上界转为 B 的有限平方和界。

## 3. 验证

研究环境使用 Lean 4.36.0，依次从研究分支取出并编译 SelbergSharpLargeSieve、SharpMultiplicativeLargeSieve、BuchstabSharpPrimitiveCharacterBilinearBound，其他依赖使用已有缓存。行内记录的版本不意味着整个上游仓库已经重新构建。两份研究文件均通过，公理记录见 stage11_check.txt。

仓库 lean 目录中，按 QuarterV3.md 先准备好 QuarterRecovery.olean，并构建上游目标后执行

    lake build Conjectures.EmberEdisonNumberTheory.BuchstabSharpPrimitiveCharacterBilinearBound
    lake env lean ../research/notes/QuarterDecimal11.lean
    lake env lean ../research/notes/QuarterDyadic11.lean
