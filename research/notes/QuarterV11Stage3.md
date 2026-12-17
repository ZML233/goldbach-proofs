# V11 第三阶段 · 唯一覆盖与原始双线性和

## 1. 已形式化的部分

QuarterCover11.lean 导入 QuarterIncidence11。对半开整数区间 [L,U)，full 在尺度 j 判断包含 s 的整个宽 2^j 的块是否落在区间内。step 证明最大块指示量等于相邻尺度的 full 之差。cover 对 0≤j<J 望远镜求和，U<2^J 时最粗层为零。unique_scale 得到区间内恰好一个合格尺度，cover 也处理空区间和区间外的点。注意 U=2^J 时要再增大 J。

令 c(s,v) 是 ok(s) 成立时满足 L(v,p)≤s<U(v,p) 的父因子集合 p∈T(v) 的个数，否则为零。kernel 证明 c 恰为左、右块系数乘积之和，保留不同 p 的全部重数。rearrange 对任意复权 f,g 证明

    ∑ₛ∑ᵥ c(s,v) f(s)g(v)
      = ∑ⱼ∑ᵢ (∑ₛ αⱼᵢ(s) f(s))(∑ᵥ βⱼᵢ(v) g(v))。

这一步没有取绝对值。对于固定 s，块号 s/2^j 小于任意严格大于 s 的统一上限，故不会漏掉末块。

## 2. 跨尺度特征和

strip_total 对 s∈[m,m+l)、1≤v≤k，令 f=g=ψ，先对每个本原特征的完整双线性和取模，再按 D≤r<2D 的导子与 1/φ(r) 权求和。在第二阶段 strip_scale 的素因子、区间上端和正性条件下得到

    ∑ᵣ 1/φ(r) ∑_{ψ primitive mod r} |∑ₛ∑ᵥ c(s,v) ψ(s)ψ(v)|
      ≤ J (√l+2D)(√k+2D) √l √(22050k) / D。

这里 T(v) 是 v 的不小于 B 的不同素因子所组成的二元子集族，允许取其任意子族；B^50≥N³，N>0，存在 s₀ 满足 ks₀<N 且 s₀^50≥N³。所有区间的 U<2^J。可先把端点截到 s 的求和区间，再取 2^J>m+l，因此尺度代价至多对数级。最后这项参数选择是纸笔说明。

这给出 V9 大导子论证在 V10 指定三因子区间上的有限求和接口。还要把真实算术条件编码为 ok、T、L、U，并证明该编码等价于原始计数。非本原特征还需处理互素条件和导子分组，小导子、主特征修正及渐近误差求和未完成。此处的绝对值估计不能提供负相关。

## 3. 核对 GRH 输入

检查研究分支 1ce582f30 的 lean/Conjectures/EmberEdisonNumberTheory/VisioPrimeRoughChowlaEndToEndGrh.lean。第一项估计的形状为 μ(m)λ(H−mp) 或 μ(m)μ(H−mp)，p 在二倍区间内为素数；第二项对两个粗糙变量都加 μ 权。粗糙阈值为 exp((log H)^(3/4))。即使假设 GRH，仍有两个缺口。

- 取 H=N、p=s、m=v 时，目标的 N−sv 需要素数指示及 log 权。Liouville 或 Möbius 不能直接识别素数，例如素数与三个不同素数的乘积两者的函数值均为 −1。
- 全区间相关和中的正负抵消不保证在中央窗口及带有父因子重数 c(s,v) 的子和上仍成立。还需适合此权重的局部估计。

因此没有把上述 GRH 结论当作 V10 剩余亏损的上界。本阶段没有增加 GRH 假设，预算不变。

## 4. 复核

在前两阶段依赖就绪后于 lean 目录执行

    lake env lean -R ../research/notes -o .lake/build/lib/lean/QuarterIncidence11.olean ../research/notes/QuarterIncidence11.lean
    lake env lean ../research/notes/QuarterCover11.lean

公理检查见 stage11_3_check.txt。下一步优先核验实际三因子计数与 raw 的等价性。
