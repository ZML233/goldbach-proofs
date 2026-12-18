# V12 第二阶段　互素剩余类偏差

对有限复权 c、正模数 n 和单位 a，定义

    Δ(n,a) = ∑_{sv≡a mod n} c(s,v) − φ(n)⁻¹ ∑_{gcd(sv,n)=1} c(s,v).

principal12 计算主特征，orthogonal12 应用特征正交性。deviation_identity12 得出

    Δ(n,a) = φ(n)⁻¹ ∑_{χ≠1} χ(a⁻¹) T(n,χ).

deviation_le12 逐项取绝对值。cover12 将导子小于 R 的项单列，其余用 [D,2D) 覆盖。允许重叠，重叠会增大上界。

progression_strip12 对 triples 及每个 n≤Q 任意选取的单位 a(n)，证明

    ∑_{1≤n≤Q} |Δ(n,a(n))| ≤ E_small + ∑_{D∈ds} C(D).

E_small 为非主特征导子<R 的加权绝对值和。C(D) 为第一阶段右端。ds 须覆盖 R 至 Q 的所有整数。选择 R≥2 且 D≥R 可避免把主特征重新计入。取 a=N mod n 时只在与 N 互素的模数上直接使用，其余模数可选单位 1 再舍去非负项。
