# V5 第一阶段 · 最小素因子分组

本文件由历史研究记录重建。沿用 QuarterExchange、QuarterModel 的中央筛和 Rosser 下界权。令 P 为不整除偶数 N 且不超过 N^(1/5) 的筛素数乘积，D 为 levelFor exponent N，H 为闭中央窗口长度。对 d|P，令 a_d=loss(d) row(d)，b_d=loss(d) canonical(d)，B=∑b_d，r_d=b_d−a_d。实际行按 gcd(P,N−p)=d 汇总 log p。d=1 的损失为零。

## 归约

记 [x]₊=max(x,0)，q(d) 为最小素因子，G=∑_q [∑_{q(d)=q} r_d]₊。组内的超额可抵消不足。交换恒等式与正部次可加性给出

    B−gap ≤ G ≤ ∑[r_d]₊ ≤ √(BE).

最后一步仅对 b_d>0 的行使用加权柯西不等式，E=∑[r_d]₊²/b_d。零损失行可删除。QuarterGroup 的 grouped_energy 使用正参数形式。group_gap 将 G≤0.17B 转为 gap≥0.83B。group_mass 进一步推出充分大偶数的 C≥2.60Θ。group_pairs 还要求 Signed.moment≤1.80C 和 Signed.bias≤0.04Θ。没有证明这三个解析条件。

## 余项

令 R(e)=multSum(e)−Hν(e)。若 ∑_{e|d} c_q(e)=1_{q(d)=q}loss(d)，QuarterGroupAP 的 row_mult 和 group_AP 给出

    ∑_{q(d)=q} r_d = −∑_{e|P} c_q(e) R(e).

下一阶段构造 c_q。此处没有使用新增 GRH 假设。

## 复现

各阶段均在 research/notes 运行。用 g++ -O3 -std=c++17 编译对应 check_*.cpp，将标准输出保存为同名后缀的 CSV，例如 check_group.cpp 输出 group.csv。使用 Python 3 运行 verify_group.py，将标准输出保存为 group_ap.csv。需要 V4 的 discount.csv。Windows 建议用 Python subprocess 以二进制方式重定向。不要禁用断言。

set=0 是原有 360 个样本，set=1 新增 90 个。B 列按 V4 公共尺度归一化。actual 为 gap/B。全行能量折扣、逐行正缺口和分组缺口的中位数依次为 4.092%、1.090%、0.200%，最大值为 7.320%、3.053%、2.952%。独立 Python 素数筛对最小的 12 个样本做子集逆变换和等差数列核验，容差 10⁻⁹。有限实验不推出渐近结论。
