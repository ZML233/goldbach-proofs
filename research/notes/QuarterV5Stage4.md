# V5 第四阶段 · 交换求和与预筛余项

## 交换和扣除

固定 q，R_q 为满足 q<r 且 rq³≥D 的筛素数，L 为比 q 小的筛素数乘积。双素数前缀在换序后等于

    ∑_{0≤m≤N,gcd(L,m)=1} ∑_{r∈R_q,qrm∈support} log(N−qrm).

QuarterSwap.swap_pair 证明一般权重版本。固定 q,m 仍要求 r 与 N−qmr 同时为素数。换序不自动提供下界。

对所有首次失败前缀 C，先筛去小于 min(q,7) 的筛素数，得到实际质量 A⁰_C 和模型质量 M⁰_C。再扣去含 7≤t<q 的筛素因子的项，按最小 t 唯一归类，见 first_hit。记 U_C=A⁰_C−A_C，V_C=M⁰_C−M_C。按末元 q 分组，

    P_q = ∑(M⁰_C−A⁰_C), Z_q = ∑(U_C−V_C), J=∑[Z_q]₊.
    |G−J| ≤ ∑|P_q|.

这是 excess_compare 的应用，取正部前须保留组内符号。

## 预筛上界与未决问题

偶数 N 排除 2，预筛因子至多为 3 和 5。由 prefix_exact，预筛余项的模数 e=c∏U<15D。所有附加因子小于 q，不改变首次失败处。由 e、q 唯一恢复前缀，故可取 keep(q,e) 表示 e 的所有小于 q 的素因子都小于 7。由 sign_cost 每个模数至多出现一次。QuarterPreBV.preliminary_BV 对固定 K 和任意选择谓词给出 KD 内预筛余项的 E N/(log N)² 上界，使用指数 0.49999999 和 0.499999995 吸收固定倍数，不能直接换成任意随 N 增长的 K。

取 K=15，结合上述手工汇总得 |G−J|≤E N/(log N)²。沿用前期 B≫N/log N 的纸笔下界，误差为 o(B)。若能证明某固定 ε>0 下最终 J≤(0.17−ε)B，即可回到 GroupBound。该条件尚未证明，整体链条没有端到端形式化。

沿 N=2^k，取 q、r 的指数区间分别为 (0.14,0.15]、(0.17,0.18]。rq³>N^0.59>D。预筛密度为 3/8，故这些前缀 M⁰_C 之和除以 H 的下极限至少为 (3/8)log(0.15/0.14)log(0.18/0.17)>0。由密度归一化及 budget511，B=O(H/log N)。所以 ∑V_C/B 至少按 log N 增长，简单固定比例的扣除上界不足以收尾。

## 复核

check_swap.cpp 输出 swap.csv，verify_swap.py 的输出保存为 swap_check.txt。450 个样本中 G/B、J/B、∑|P_q|/B 的最大值分别为 2.9516%、0.5018%、4.2344%。rough 至 pair_loss 为双素数前缀，rest_loss 为其余前缀，group 及以后各列为全部前缀。浮点诊断不替代解析证明。
