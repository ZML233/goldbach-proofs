# V20 第三次研究　固定规范素数后的跨行分布

## 结论和量词

以 c5f800024a 为源码基线。N 为充分大偶数，L=log N。沿用前两阶段的去互素限制扩展和唯一坐标 n=bq，q 是不超过 N^0.2 的最大素因子，b 可再含 q。令 f_q(b) 为规范位置上的 O、E、O−E、(O−E)₊ 或 (E−O)₊，其他位置为零。定义

    W_q = ∑_b f_q(b)，
    r_q(d) = ∑_{b: d|N−qb} f_q(b) − W_q/φ(d)。

对任意固定 θ<0.4、非负整数 j 和 A>0，按下述矩形 BV 输入，纸笔推导给出

    ∑_q ∑_{d≤N^θ,(d,N)=1} τ(d)^j |r_q(d)| ≪_{θ,j,A} N/L^A。  (1)

非平凡情形取 θ>0。这里 q 遍历可能活跃的规范素数。与先合并 q 再取绝对值的版本相比，允许每个 q 独立选取模数系数，代价是可用的分布范围缩小。这是对多行同一 q 的联合估计，尚未控制素数指示函数。没有使用 GRH。

## 1. 本次上游更新给出的协方差

新模块 RoughCenteredUnitCovarianceAtOverlappingModuli 中，令 D,E 为模数，u,w 为两个行号，N 与两模数互素，(u,D)=(w,E)=1。记 d=(D,E)，M=[D,E]。完整整数周期上，两个中心化同余指示的乘积和为

    1_{u≡w mod d} − 1/φ(d)。

对固定 D,E，若所有行与两模数互素，系数相同且为实数 k_b，令 K_a 为模 d 的单位类 a 中行系数之和，K=∑k_b。按有序行对汇总（包括对角）恰为

    ∑_a K_a² − K²/φ(d) = ∑_a (K_a−K/φ(d))² ≥ 0。

因此不能只取不相容行对的负项。互素模数时完整周期为零。若改为两个不同系数族，右端是双线性内积，不再保证非负。实际 q 限制为素数且每行区间不同，不能直接使用完整周期结论。该模块的区间版还保留双同余交集项，不能把余项界当成整个乘积的界。

RoughManyComparisonsInABilinearSum 要求事先给出任意有界分离系数下的双线性上界；它可加比较条件，但不产生这个上界。RoughJointDivisorAndGcdMeanForCoupledFrequencies 只估计非零频率的非负代价；本次没有从它推出带符号素数下界。

## 2. 为何固定 q 后仍有自由素数

只需 N^0.1066<q≤N^0.2。固定 q，设 X=N/q，x=⌊X⌋，写 b=sc，其中 s=minFac(b)，s 严格小于 q。规范位置必有 N^0.06<s<N^0.09，X/4≤sc≤3X/4，且 s≤minFac(c)。c>1。对固定 q,c，先要求 c 不含 (q,N^0.2] 中的素因子。余下候选父素数全由 c 和 q 决定，父集合不得含 s，即使 s|c 也须排除 s。将 s=minFac(c) 作为单点另处理。q|c 时只计一个不同父素数。所有有效 b 的不同素因子数有绝对常数界。

固定其余数据后，在 s<minFac(c) 上，V14、V15 的每个父集合只给 log s 的线性条件。与中央窗口取交后，按所有端点切开，保留严格端点的单点。因而每个 c 上的五类权都可写为常数个有界整数权的素数区间。负权拆成两层，每层再按高度和区间序号分解成有限个 0/1 集合。这样计数不会按重复素因子放大。

## 3. 矩形 BV 的尺度及移动端点

取 θ/0.8<σ<1/2，故 N^θ≤x^σ 最终对所有 q 同时成立。例如 θ=0.39 可用 σ=0.49。对 s 采用公比 1+L^(−B) 的公共整数网格，B 为大于 A+2^(j+1)+4 的固定整数。每层用完全包含的格子内覆盖、相交的格子外覆盖。每格收集相应 c 组成行集，按整个格子的素数与行集作笛卡尔积。两者计数差

    G_q ≪ ∑_{c≤X/N^0.06} (X/(cL^B)+1) ≪ X L^(1−B)+X/N^0.06。

网格 O(L^(B+1)) 格。行集上限 K 取最大 c，格右端 M，格左端 M₁。非空时 M₁、M、K≥x^0.02，M、K≤2x^0.98，MK≤2x。最后一点来自外扩至多一格和整数取整。格内素数及所有 c 的素因子均超过 x^0.02。

使用 lean/Conjectures/Goldbach/FixedEvenRoughFactorMarkerOneSidedBoundaryDebit 下 JBConvBV.lean 的 rectangular_conv_bv，尺度 x，η=0.02，C_len=2，C_b=1，行系数为 0/1，节省指数 A+B+5。对于 (d,Nq)=1，目标类为 Nq⁻¹ mod d。这里不能直接把 x 代进目标为 2x 的 ap_error。使用 FSError.lean 证明中的 abs_conv_sub_main_le_convAPError，选上述互素代表，先得到以矩形中与 d 互素的点数为分子的主项。

把主项分子改为全部矩形点数：只有 p|d 且 p>x^0.02 可能造成差异，每个 p 至多 MK/p+MK/p 对。每格加权代价至多

    O(x^0.98) ∑_{d≤x} τ(d)^(j+1)/φ(d) ≪ x^0.98 (1+L)^(2^(j+2))。

这里用了 d/φ(d)≤τ(d) 和 τ^k≤τ_{2^k}。按 V19 第三阶段的非负内外夹逼，加权端点代价至多 G_q∑τ(d)^j/φ(d)≪G_q(1+L)^(2^(j+1))。汇总格子再合并符号，每 q 总费用 ≪X/L^A，一致性来自 log x≍L 且 x 趋于无穷的下界与 q 无关。

## 4. 不能求逆的模数和剩余接口

若 q|d 且 (d,N)=1，真实计数必为零。写 d=qk，利用 φ(qk)≥φ(q)φ(k)，τ(qk)≤2τ(k)，其费用 ≪X(1+L)^(2^(j+1))/q。因 q>N^0.1066 可吸收。若 q|N 且 (d,N)=1，仍可正常求逆。最后 ∑_q X≪N，由固定指数区间的素数倒数和即得 (1)。

由 (1)，任意系数 |a(q,d)|≤τ(d)^j 均满足 ∑_q |∑_d a(q,d) r_q(d)|≪N/L^A。具体取 θ=0.39，对每个 q 可独立选半径 ≤N^0.194 的平方筛及模不超过 1、仅支撑平方自由且与 N 互素的系数。按最小公倍数分组后，重数≤3^ω(d)≤τ(d)²，故平方筛主项替换在逐 q 取绝对值后仍成立。

## 5. 停止条件

以上可以处理逐 q 选择的平方筛误差，却没有给出对应的素数下界。V20 第二阶段的 0.03752301 必要净贡献仍待证明。若下一步只把该式用于同一非负平方筛上界，零向量障碍仍然存在。需找能约束实际素数贡献的独立下界或有符号比较。没有声称原 V19 对照权重也保持逐 q 数据。

verify_column20.py 检查完整周期与人工列数据。QuarterColumn20.lean 只涉及互素周期、有限误差转移和指数余量。本文的矩形应用、区间表示、渐近求和未端到端形式化。

### 单独复核 Lean

在仓库根目录的 PowerShell 运行下列命令。临时编译目录在 lean/.lake 内，避免覆盖已有上游构建产物。

```powershell
Set-Location lean
$out = Join-Path $PWD '.lake/build/v20audit'
New-Item -ItemType Directory -Force -Path "$out/Conjectures/Goldbach" | Out-Null
$env:LEAN_PATH = "$out;" + ((Get-ChildItem .lake/packages -Directory | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" }) -join ';')
$m = 'Conjectures/Goldbach/RoughCenteredUnitCovarianceAtOverlappingModuli'
lean -o "$out/$m.olean" "$m.lean"
if ($LASTEXITCODE -ne 0) { throw 'Upstream module failed' }
lean ../research/notes/QuarterColumn20.lean
```
