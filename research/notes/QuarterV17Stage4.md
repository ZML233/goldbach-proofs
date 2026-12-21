# V17 第四阶段　平方权总量的双侧估计与合数贡献

## 结论（纸笔）

沿用第三阶段的统一最大素因子分组、去掉互素限制的扩展、P=(O−E)₊、R=(E−O)₊。令 L=log N，S=S(N)，固定 0<g<1/4，H_g 为 RoughVariablePrimeRowsSieve 的平方权。对 f=P,R 定义

    T_f=(L/S)∑_n f(n)H_g(N−n)， W_f=∑_n f(n)。

则 T_f=W_f/g+o(N/L)。下界来自上游内部的绝对余项估计，不是将已经发布的单侧结论反向使用。以下依赖上游的矩形卷积分布估计和 Selberg 主项公式，不另行使用 V17 第一阶段的窄弧推导。这里不声明整个上游依赖链已经过本次公理审计。

## 1. 固定矩形

源码基准 a2c7eedf8c，路径相对于 lean/Conjectures/Goldbach。取 N=2x，r=⌊N^g⌋，Z=selbergG N r，price=L/S。对 RoughFixedRadiusSieveRectangle 中的合格矩形 B（素数区间与行集的笛卡尔积），令 t(B) 为矩形中 price H_g(N−bq) 的和。对中央窗口 bq<N，整除与上游的同余表示相同。

ChenG3SwitchedUpper.lean 的 selberg_upper_sieve 内部 hexp、hsplit、selberg_main_form 在取上界之前给出

    t(B)−price |B|/Z
      = price ∑_{d,e} λ_d λ_e pairRem(B,N,lcm(d,e))。

由 abs_lambda_le_one，取整个和的绝对值再按最小公倍数分组。平方自由 m 每个素因子有三种分配，因此每个 m 的重数至多 3^ω(m)。故左侧绝对值≤price bill(x,r,B)，bill 与 FixedEvenRoughFactorMarkerOneSidedBoundaryDebit/FSPay.lean 相同。

RoughFixedRadiusSieveRectangle.lean 的 fixed_radius_rectangular 在调用 square_upper 之前已由 rectangular_conv_bv、bill_bound 和 residual_size 得到 hfee。对固定 a=0.05 和 g，任选 2g<σ<1/2，沿用该证明对 box 矩形的转换，误差一致为 O(N/L^12)。另由 RoughUniformSelbergDenominator，Z=gL/S+O((1+log L)²)，S≪1+log L，故 price/Z=1/g+o(1)。注意主项相对误差乘矩形大小后再汇总。

## 2. 移动区间的内逼近

第三阶段给出每行至多常数个不交素数区间及有界非负整数权重。分为固定数目的 0/1 层并按区间序号分开。端点可以取实际最小最大素数，单点也保留。全局以比率 1+L⁻² 划分 [N^0.10,N^0.21]，共 O(L³) 个网格段，段内整数写成 (l,h]。对每段收集整段整数均包含在某行指定区间内的 b，空集跳过。取 K 为这些 b 的最大值。b 的最小素因子>N^0.06，b 在 [N^0.8/4,N^0.8934]，K、l、h 满足 box，且 Kh≤3N/4。故上述矩形界适用。取整端点要保持各段互不重叠。

每行每区间至多遗漏两端两个网格段，长度 O(N/(bL²)+1)，因为端点 q≤3N/(4b)。由 ∑_b 1/b≪1 和行数≤N^0.8934，漏掉的无权总质量 O(N/L²+N^0.8934)=o(N/L)。由于 H_g≥0，下界不需要对漏掉的平方权估计。每个矩形的绝对误差累加仅 O(N/L⁹)。用 W_f≪N/L 即得 T_f≥W_f/g−o(N/L)。上界沿用第三阶段，固定 g 后让 ε→0。

## 3. 将剩余损失分成四项

以下量均按 b₁ 归一化。设 w_f=S W_f/b₁，s_f=S T_f/b₁，a_f=A(f)/b₁。令

    C_f=(L/b₁)∑_{N−n 合数} f(n)H_g(N−n)，
    p_f=(1/b₁)∑_{N−n 素数} f(n)(L−log(N−n))。

中央补数大于 1，若为素数则 H_g=1，因此 s_f=a_f+C_f+p_f。逐项恒等式为

    4w_f−a_f=(4−1/g)w_f+(w_f/g−s_f)+C_f+p_f。

第二项为 o(1)。由中央区间和 s_f=O(1)，0≤p_f≤(log 4/L)s_f=o(1)。因此取 G=(M₄−M₃)/b₁，d=w_R−w_P 得

    X=G−d/g+(C_R−C_P)+o(1)。

这里合数项本身依赖 g。不能拿不同 g 下的合数界混用，也不能把 C_P 丢掉以后仍声称等价。

## 4. 固定 g=0.249 的条件判据

沿用第三阶段的 G≤0.04634、d≥0.044787。若能独立证明最终 C_R−C_P≤0.14088，且合并余项≤0.00001，则

    X ≤ 0.04634−0.044787/0.249+0.14088+0.00001
      < 0.00736254 < 0.00736699。

这只是单段、单侧的充分条件，余项没有显式起点。新门槛大于上阶段的 0.14016 是因计量对象不同，不能据此断言难度下降。把合数项写回 s_f−a_f−p_f 会回到原问题。下一步须独立估计合数项，建议先按最小素因子切分，分别处理小因子泄漏及粗糙合数，并保留 P 层的负贡献。

## 验证边界

QuarterRecover17.lean 验证抽象绝对余项转移、内覆盖下界、四项分解、符号和常数。矩形接口、网格覆盖及解析极限尚未完整形式化。verify_recover17.py 对 120 个小矩形用精确有理数核对平方权主项、带符号余项和素合分解；小例子不验证渐近估计。
