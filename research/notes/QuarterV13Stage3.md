# V13.0 第三阶段　实际 Selberg 平方和

在 lean/ 的 Lake 环境中把研究模块的 olean 目录加入 LEAN_PATH，依次编译 QuarterGRH、QuarterMoment13 及其前置模块，再编译 QuarterSelberg13。QuarterGRH 文件末尾新增公开接口，沿用原有的 Dset、selbergLam 和 Gset。记支撑集为 D，权重为 λ，正规化因子为 G。

## 无条件的有限恒等式

D 包含所有小于 z、奇、平方自由且与 N 互素的自然数。对 d,e∈D，q=lcm(d,e) 平方自由、与 N 互素，且 1≤q≤z²。对每个 p∣q 的素数 p，记录它只整除 e、只整除 d 或同时整除二者。平方自由性保证这些记录唯一决定有序对 (d,e)。q=1 对应空记录，至多一对。于是 countFiber13 给出每组至多 3^ω(q) 对。z≥2 时由 |λ|≤1，coeffBound13 给出

    |b(q)| = |∑_{lcm(d,e)=q} λ(d)λ(e)| ≤ 3^ω(q).

令 c=canonical12 N X，W=total N c。squareEq13 用 n≤N 时的同余条件 q∣N−n 展开平方。main13 按 q 分组，并用原来的 selberg_quad_eq 精确计算主项。两式合并得到

    ∑_{1≤n≤N} c(n) (∑_{d∈D, d∣N−n} λ(d))² − W/G = ∑_q b(q) Δ(q).

## 条件估计

grhSquare13 在显式假设 Goldbach.GRH 下应用第二阶段 grhWeightedSF13。存在统一常数 C>0，对充分大的 N、任意自然数 X 和满足 2≤z、z²≤⌊N^(2499/5000)⌋ 的自然数 z，上述差的绝对值至多 C N / log⁸ N。常数和起点均未数值化。

下一步是将平方和用于目标筛余集合，核对小素数、端点和三因子区间，再把 W/G 与剩余误差代入最终预算。本阶段没有证明预算为正，也没有消除 GRH。
