# V12 第四阶段　GRH 条件下的单区间分布误差

## Lean 结论

QuarterFinish12.grhStrip12 以 Goldbach.GRH 为显式前提。沿用前三阶段符号，M=m+l，ω(N) 为不同素因子个数。存在统一 C>0，令

    H = 2 [C√M log²(2QM) + 2√M log M] / log 2 + ω(N).

对满足第三阶段有限条件及 N>0、N³≤B⁵⁰、存在 s₀ 使 ks₀<N 且 N³≤s₀⁵⁰、M<2^J 的参数，有

    ∑_{1≤n≤Q} |Δ(n,a(n))|
      ≤ 105 (1+log Q)² R² k H + 149 L² J (10+4t) N/R.

- QuarterTwist12 从 GrhProgressionError 的 uniform_smoothed_dirichlet_estimate 和平滑误差界提取非主特征估计。powers12 用 Chebyshev.psi_sub_theta_le 剔除高次素数幂。abel12 对 1/log(max(2,j)) 离散分部求和，grhPrefix12 得无权素数前缀和界。直接使用原模数 n，可覆盖非本原特征。
- gate12 把两端幂条件及区间限制取交，两个前缀相减，删除整除 N 的素数至多损失 ω(N)。
- QuarterSmall12.small_strip12 用 V11 的 span_iff 处理每个父因子对，至多有 105 对。count12 按导子逐个估计，每个模数最多 R² 个相关非主特征。combined12 仅要求区间界。grhStrip12 以 GRH 推出的 H 代入，不需要额外假设素数和界。

## 渐近核算（纸笔）

按第三阶段取参，H≪√S log² N，因 ω(N)≤log₂ N。每段小导子项≪N S^(−1/2) log⁶⁴ N。用 S≥N^0.06 及区间数 O(log N)，合计 O(N^0.97 log⁶⁵ N)=o(N/log²⁵ N)。这与大导子界相容，常数和充分大起点未数值化。

Lean 结论针对单个 s 区间与互素平均。仍需形式化多区间拼接、渐近参数及将互素平均改为全质量平均的损失，核对 V9 目标系数。未证明无条件 BV，亦未解决最终筛预算。

## 复核

Lean 4.36.0，先构建相同版本的上游大筛、GrhProgressionError 与 V11 依赖。将输出目录加入 LEAN_PATH，按 Modulus、Progression、Scale、Small、Twist、Finish 顺序逐个对 Quarter*12.lean 调用 lean -o 输出同名 olean。四份 stage12 日志记录 #print axioms 的输出。GRH 是定理参数，因此不会列入公理清单。
