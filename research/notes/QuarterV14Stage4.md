# V14.0 第四阶段　同一区间的模型与净费用

## 结论与适用范围

对充分大的偶数 N，记 L=log N，H=N/2，z=N^0.2，b₁=HV(z)。H 换成中央窗口的整数点数只产生相对 o(1)。W 是 canonical12 的总质量，S(N) 是 singular13。仅研究 gate 和 allowed 规定的三因子区间。

令 M 为本段模型质量，A 为实际对数质量，T=S(N)W。按 V13 全额计入主项的净费用为 C=4.005T−M。下文纸笔推导给出

    0.07858 < C/b₁ < 0.09466    （充分大时）。

V10 两种方案的剩余额度为 0.01203679 和 0.00736699，包含其他未处理区间。即使只核算当前子段，全额计入上述主项且其余部分不提供负贡献也无法闭合。对 A−M 只得到上界，没有正下界。上述结论不能排除不同估计或其他区间的负贡献。

## 已通过 Lean 检查的部分

- QuarterBoxes14 的 ordered14 用 (s,P,a)↦(s,a,∏P/a) 单射保留两个方向。boxes14 对任意有限覆盖和单箱倒数和乘积上界证明 WL≤11.55 N∑w_i。允许不同箱重叠，父因子同箱也保留两个方向。
- QuarterPrimeBox14 的 primeBox14 对 1≤a≤b 证明 log a ∑_{a≤p≤b}1/p≤log 4 (1+log b−log a)。这是用 θ 的上界和离散分部求和得到的。第三阶段实数箱可取最小和最大整数端点，空箱单独取零。具体网格覆盖和大整数计算尚未整体移入 Lean。
- QuarterCharge14 的 grhCharge14 取 A=logPrime14 N，对任意实数 M，在 Goldbach.GRH 下最终 A−M≤4.005T−M+O(N/L⁷)。localMono14 和 modelFloor14 证明有限模型下界 M≥HV(z)∑1/d，其中 Lean 截止点取 ⌈z⌉。costInterval14 在给定 M/b₁ 和 T/M 的区间前提下证明上述净费用比较。经典渐近输入、积分到区间前提的连接均在下文纸笔论证中。

## 同一组索引与权重

设 β=0.410000001。取素数 s,a,b 与 N 互素，a<b，d=sab，且 t=log_N s，x=log_N a，y=log_N b 满足

    0.06<t<0.09，0.12<x,y≤0.2，
    t+x+y>β，2.2t+x+y>0.4999。

这就是当前 gate 与 allowed 的指数区域。整数 d>⌊N^β⌋ 等价于 d>N^β。每个父因子都大于 N^0.12，且 ab≤N^0.4。定义模型时包含全部合格三元组，不因某个三元组缺少实际余因子而删除。令

    V(r)=∏_{2<p<r,p∤N}(1−1/(p−1))，
    M=H∑ V(s)/((s−1)(a−1)(b−1))。

端点 z 为素数时纳入局部乘积与否只改变相对 o(1)。实际余因子 m 满足 N/(4d)≤m≤3N/(4d)，无小于 s 的素因子。反向从 (s,a,b,m) 取 v=abm 即恢复有效事件，P={a,b}，保留重复因子。故 W 为上述余因子数之和。对 p=N−dm 为中央素数的项，若 q<s 同时整除 N 和 m，则 q∣p，与 p≥N/4>s 矛盾。因此在这些项上排除所有小素因子与排除筛素因子等价。A 使用 log p，不能直接从无权素数个数中扣除 M。三素数的 −μ(d)=1。

## 模型积分及余因子估计（纸笔）

Mertens 乘积定理与恒等式 (1−1/(p−1))/(1−1/p)=1−1/(p−1)² 给出
V(r)=(1+o(1))S(N)e^(−γ)/log r，在 r=s,z 上一致成立。补上整除 N 且 ≥s 的奇素数修正因子只引入 O(L/N^0.06) 相对误差，因其个数≤L/log 2，双素数乘积尾部也一致趋于 1。因此 b₁∼5S(N)e^(−γ)H/L，V(s)/V(z)∼0.2/t。

记 Ω 为上文允许 x,y 交换的区域。Mertens 素数倒数和定理给出固定指数区间 (u,v] 上的质量 log(v/u)+o(1)。排除 N 的素因子和重复父素数均为 o(1)，后者由 ∑_{a>N^0.12}1/a² 控制。先在固定长方体上求积，再用上下和夹逼，边界是有限个平面，且 t,x,y 远离零。因交换对称性取 1/2，得到

    M/b₁ → I = 0.1 ∫_Ω dt dx dy /(t²xy)。

令 u=(1−t−x−y)/t。因 d≤N^0.49，两端点至少 N^0.51/4，均大于 s²，u 在 [0.51/0.09,0.59/0.06] 内。对两端点应用 Fan (2024) 公式 (1.3)，取筛界 s−1。端点平移 O(1/L) 由 Buchstab 函数在紧区间的一致连续性处理。含等号的下端点最多产生 1 的计数误差，相对 N/(d log s) 一致趋于零。于是逐组余因子数为

    (ω(u)+o(1)) H/(d log s)。

用相同的固定分箱夹逼，定义 J=0.1∫_Ω ω(u) dt dx dy/(t²xy)。得到 WL/N→2.5J，T/b₁→e^γ J。Fan 文中给出 u≥2 时 0.5≤ω(u)≤0.57，因此 0.5I≤J≤0.57I。用 0.5602<e^(−γ)<0.562 可得最终 0.889M≤T≤1.018M。

## 数值证书和预算

certify_model14.py 使用 G=100000，按 i,j,k 划分边长 1/G 的立方体。下和只取左下角严格通过两道门槛的箱，权重取右上角值向下舍入。上和取右上角严格通过的箱，权重取左下角值向上舍入。每个坐标权按 10^18 缩放，分别为 G/i²、1/j、1/k。程序用后缀和消去 k。check_model14.py 独立按 j+k 用整数乘法卷积，按有理数门槛二分，两端完全一致。运行时保留 Python 断言。

    0.030699489 ≤ I ≤ 0.030750939
    lim WL/N ≤ 0.043820088
    lim C/b₁ ≤ 0.094561059

最后一行是主项的极限上界。在 GRH 下，N/L⁷=o(b₁)，故实际净费用满足 limsup (A−M)/b₁≤0.094561059。常数是渐近结果，未给出充分大起点。特别是不能把这套极限估计当作第三阶段 L≥500 的有限界。

## 复核和下一步

在 QuarterJoint14 基础上依次编译 QuarterBoxes14、QuarterPrimeBox14、QuarterCharge14。公理输出见 charge14_check.txt。执行 python certify_model14.py 和 python check_model14.py。下一阶段应直接控制 A−M 或联合奇偶项，优先检查能否在相同索引上给出抵扣。在当前固定费率下，细化积分网格本身不能消除差距。

参考资料

- Kai Fan, Numerically explicit estimates for the distribution of rough numbers, Journal of Number Theory 260 (2024), 120–150，公式 (1.3) 及其前文的 ω 界。https://doi.org/10.1016/j.jnt.2024.01.008
- Mertens 第二、第三定理。https://en.wikipedia.org/wiki/Mertens%27_theorems
- 仓库内 QuarterV9Stage2.md、QuarterV10Stage1.md、QuarterV13Stage4.md 和 QuarterV14Stage3.md。
