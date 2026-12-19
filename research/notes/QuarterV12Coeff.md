# V12 补充二　按乘积聚合三因子系数

QuarterCoeff12 导入 QuarterStrip11 与补充一 QuarterMass12。设 D 是任意有限 (s,v) 集合，v>0。multiplicity12 计数有效父因子对，cast12 将它转为原 triples。coeff12 在 sv=n 上求和。

- least12 由 parent_dvd 和 allowed 推出 s 不大于 sv 的每个素因子。unique12 双向比较 s 后消去正因子，因此非零项的 (s,v) 唯一。允许 s²|n，父因子对不要求唯一。
- cap12 由中央窗口推出 sv<N，再用 strip_cut 得 v<B^16，父因子对至多 C(15,2)=105。
- coeff_spec12 要求 (B−1)^50≤N³≤B^50。前一个条件与 N³<s^50 合用才推出 s≥B。只要求后一个条件会允许 B 过大。取 B=⌈N^0.06⌉ 满足两端条件。
- triples_transfer12 将系数界与粗糙性直接代入 transfer12。若互素平均误差≤E，且 ∑w(q)ω(q)≤L，全质量平均误差≤E+105L⌊N/B⌋。这是有限条件定理，尚未构造 E 和 L 的具体界。
- collapse12 对任意复权 f 证明 ∑_{1≤n≤N} c(n)f(n)=∑_{(s,v)∈D} triples(s,v)f(sv)。中央窗口保证非零项不会落在区间外。

下一步用剩余类及互素指示函数实例化 collapse12，连接 grhStrip12，并对各个不相交 s 区间求和。此处未完成完整 BV 渐近估计。
