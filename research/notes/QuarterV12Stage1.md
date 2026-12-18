# V12 第一阶段　从固定商到全部模数

沿用 V11 的三因子区间与 induced_strip 的参数。对 T(n,χ)=∑ c(s,v)χ(s)χ(v)，c 为 triples，s∈[m,m+l)，1≤v≤k。QuarterModulus12.modulus_strip12 证明

    ∑_{1≤n≤Q} φ(n)⁻¹ ∑_{D≤cond χ<2D} |T(n,χ)|
    ≤ (1+log ⌊Q/D⌋)² J (√l+2D)(√k+2D) √l √(22050k) / D.

D 为正整数，Q<D 时左侧无贡献。Lean 采用 log 0=0。

fiber12 用提升的单射性、导子不变性与本原特征恢复证明每个 r|n 上的精确等式。regroup12 按导子分组，无重数损失。
multiples12 将 r 的倍数一一换成 n=rq，保留 rq≤Q。phi_split 用 φ(rq)≥φ(r)φ(q)，允许 r 和 q 有公共因子。
aggregate12 只在非负项上取消 rq≤Q 的限制，然后调用 V11 的固定 q 界及 SelbergSharpLargeSieve 的 sum_inv_totient_le。平方对数来自后者。
