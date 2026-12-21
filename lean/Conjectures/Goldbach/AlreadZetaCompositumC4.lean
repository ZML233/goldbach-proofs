import Conjectures.Goldbach.AlreadZetaCompositumC4.Block049

-- 本稿由 yuuki_yuri 使用 Codex 与 gpt-6.3-astra 整理并形式化。
-- 保留各段原作者、来源及修改记录。引用与改编的具体范围见各段开头。
-- 复用 Mathlib 与题台已核验的 AlreadZetaCompositumC1、C2、C3、
-- AlpogeExtendedRiemannHypothesis、OaiDec12B05ExtendedRiemannHypothesis 及其依赖。
-- 感谢 Levent Alpöge、匿名合作者与 Claude 的 project-zeros 工作，
-- 以及 Andrew V. Sutherland 整理的 AndrewVSutherland/alpoge-anon-claude 可读版。
-- 选取并改写了部分原始模块，包括完备化及 Statements/DedekindConjectureProvedE。
-- 其余相关部分分别沿用约定、参考原有思路独立推导或调用已核验结论。
-- Copyright 2026 Levent Alpöge (original formal source).
-- Copyright 2026 Andrew V. Sutherland (readable edition).
-- 上述来源及 OpenAI/math 的改编段均保留 Apache-2.0 归属。
-- https://www.apache.org/licenses/LICENSE-2.0
-- OpenAI/math d8a83e95f2784780115951f4e26343f0de305676 的 Beal 系列
-- 用于改写部分有限比较及计费论证，包括 WindowProtocol、Sensor、PowerPrice 和 Gauss。
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1 的 B05 依赖
-- 及其 PriceTangent、PriceJoint、ReadBaseline、PrimesSelect、PeriodRelationsFrobenius
-- 用于相关证明的改写与复用。GBCore 同时参考以上两个版本。
-- 下列论文提供数学思路，所需步骤在本稿及所引模块内证明。
-- OpenAI, Absolute spectral height inequalities on the projective line, 2026-12-14,
-- 见式 (5.2)、第 7 至 10 节，尤其是定理 8.4、引理 9.6 与定理 10.2。
-- Wenxuan Chen, Artin holomorphy from a spectral height inequality,
-- Hexagon 2612.02619v1 第 2、3 节，涉及三角权与实二次型的归一化。
-- Baiying Liu, https://hexagonmath.org/pdf/2612.02665v1
-- Hexagon 2612.02665v1 第 4、8 节，涉及区间比较和 Laplace 留数的符号。
theorem Conjectures.Goldbach.AlreadZetaCompositumC4 : (by
  classical
  exact
    ∀ {L V : Type} [Field L] [NumberField L] [IsGalois ℚ L]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (K M : IntermediateField ℚ L) (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V),
      let π : Subgroup (L ≃ₐ[ℚ] L) → (L ≃ₐ[ℚ] L) → ℂ := fun H σ =>
        (Nat.card H : ℂ)⁻¹ * Finset.sum (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ =>
          if τ⁻¹ * σ * τ ∈ H then (1 : ℂ) else 0)
      let euler : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → (ℂ → ℂ) → Prop := fun v P =>
        ∃ Q : Ideal (NumberField.RingOfIntegers L), Q.IsPrime ∧ Q.comap (algebraMap (NumberField.RingOfIntegers ℚ) (NumberField.RingOfIntegers L)) = v.asIdeal ∧
          ∃ σ : L ≃ₐ[ℚ] L, (∀ x : NumberField.RingOfIntegers L, σ • x - x ^ Nat.card (NumberField.RingOfIntegers ℚ ⧸ v.asIdeal) ∈ Q) ∧
            let W := Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[ℚ] L)).subtype)
            ∃ A : Module.End ℂ W, (∀ x : W, (A x : V) = ρ σ x) ∧
              ∀ z : ℂ, P z = LinearMap.det (1 - z • A)
      (∀ σ,
        ρ.character σ = (π (K.fixingSubgroup ⊓ M.fixingSubgroup) σ +
          π (K.fixingSubgroup ⊔ M.fixingSubgroup) σ) -
          (π K.fixingSubgroup σ + π M.fixingSubgroup σ)) →
      Module.finrank ℂ ρ.invariants = 0 →
      ∃ (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → ℂ → ℂ) (g : ℂ → ℂ),
        Differentiable ℂ g ∧
        (∀ v, euler v (P v)) ∧
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (g s))) := by
  exact (Goldbach.Carry.Cyc.Fiber.joint_of_net_lower
    (Goldbach.Carry.Cyc.Fiber.Assembly.grid_lower Goldbach.Arithmetic.Diagonal.grid_paid)).1
