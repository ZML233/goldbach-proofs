# V12 第三阶段　大导子分层与对数预算

令 1≤R≤Q，t=⌊log₂⌊Q/R⌋⌋+1，D_j=2^j R (0≤j<t)，x=√l，y=√k。bands_cover12 用 j=⌊log₂⌊r/R⌋⌋ 覆盖 R≤r≤Q。末层左端点≤Q。geometric12 证明

    ∑ (x+2D_j)(y+2D_j)/D_j
    = 2xy/R − 2xy/(2^t R) + 2t(x+y) + 4(2^t R−R).

scales12 取 L=1+log⌊Q/R⌋，得到大导子项上界 L² J x √(22050k) [2xy/R + 2t(x+y) + 8Q]。
若 R≤min(x,y)，QR≤xy，lk≤N，应用 (x+y)R≤2xy 和 √22050≤149，progression_budget12 给出

    ∑_{1≤n≤Q} |Δ(n,a(n))| ≤ E_small + 149 L² J (10+4t) N/R.

## 参数代入（纸笔）

取 Q=⌊N^0.4998⌋，R=⌈(log N)^30⌉，B=⌈N^0.06⌉。从 S=B 起翻倍至覆盖 s<N^0.09。每段取 m=l=S，k=⌊(N−1)/S⌋，J=⌊log₂(2S)⌋+1。以 s₀=S 保证 kS<N，且 sv≤3N/4 的正整数对没有遗漏。末段多余的部分由 gate 截去。
充分大 N 时 N/2≤N−S≤Sk≤N−1。√S≥N^0.03，√k≥N^0.455/√2。QR/√(Sk)≤√2 R N^(−0.0002)→0，R≤Q 最终成立。未给实用数值起点。
L、J、t 各为 O(log N)。对 O(log N) 个区间求和，大导子合计 O(N log⁵ N/R)=O(N/log²⁵ N)。
