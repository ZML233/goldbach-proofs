import Conjectures.Goldbach.AlreadZetaCompositumC4.Block011
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block004
import Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block010
import Mathlib.Data.Nat.Log
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.Tannery

section FileZeroCompletion
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 绝对判别式与全体理想类的反射

对偶诱导理想类置换。求和后消去各类代表的范数，恢复全局对称公式。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M91309 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 有理正伸缩时提取域次数对应的幂。 -/
theorem coneSeries_scale (S : Set K) (W : K → ℂ) {d : ℕ} (hd : d ≠ 0) (s : ℂ) :
    coneSeries ((fun x ↦ (d : K) * x) '' S) W s =
      ((d : ℂ) ^ Module.finrank ℚ K) ^ (-s) * coneSeries S (fun x ↦ W ((d : K) * x)) s := by
  classical
  have auxStep1 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have auxStep2 : ∀ x : K, mixedEmbedding K ((d : K) * x) = (d : ℝ) • mixedEmbedding K x := by
    intro x
    rw [map_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hcone : ∀ x : K, mixedEmbedding K ((d : K) * x) ∈ mixedEmbedding.fundamentalCone K ↔
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K := by
    intro x
    rw [auxStep2]
    exact mixedEmbedding.fundamentalCone.smul_mem_iff_mem (by exact_mod_cast hd)
  let e : {x : K // x ∈ S ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ≃
      {x : K // x ∈ (fun x ↦ (d : K) * x) '' S ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} :=
    { toFun := fun x ↦ ⟨(d : K) * x, ⟨x, x.2.1, rfl⟩, (hcone x).2 x.2.2⟩
      invFun := fun y ↦ ⟨(d : K)⁻¹ * y, by
        obtain ⟨⟨x, hx, hxy⟩, hy⟩ := y.2
        simp only at hxy
        have hx' : (d : K)⁻¹ * y = x := by rw [← hxy, inv_mul_cancel_left₀ auxStep1]
        rw [hx']
        refine ⟨hx, (hcone x).1 ?_⟩
        rw [hxy]
        exact hy⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left₀ auxStep1 _)
      right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left₀ auxStep1 _) }
  have hN : Algebra.norm ℚ (d : K) = (d : ℚ) ^ Module.finrank ℚ K := by
    rw [← map_natCast (algebraMap ℚ K), Algebra.norm_algebraMap]
  unfold coneSeries
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have habs : ((|Algebra.norm ℚ ((d : K) * (x : K))| : ℝ) : ℂ) =
      (((d : ℝ) ^ Module.finrank ℚ K : ℝ) : ℂ) * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) := by
    rw [map_mul, hN]
    push_cast [abs_mul, abs_pow]
    simp
  change W ((d : K) * (x : K)) * ((|Algebra.norm ℚ ((d : K) * (x : K))| : ℝ) : ℂ) ^ (-s) = _
  rw [habs, mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  push_cast
  ring

end Completion

end Goldbach.Dedekind

/- P.M09348 · 2 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem aux4518_idealIffIsPrincipal (β : 𝓞 K) (hβ : β ≠ 0) (P : Ideal (𝓞 K)) :
    (Ideal.span {β} * P).IsPrincipal ↔ P.IsPrincipal := by
  have auxStep1 : Ideal.span {β} ≠ (⊥ : Ideal (𝓞 K)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  constructor
  · intro h
    set y := Submodule.IsPrincipal.generator (Ideal.span {β} * P) with auxStep2
    have hy : Ideal.span {y} = Ideal.span {β} * P := Ideal.span_singleton_generator _
    have auxStep3 : y ∈ Ideal.span {β} * P := Submodule.IsPrincipal.generator_mem _
    have hle : Ideal.span {β} * P ≤ Ideal.span {β} :=
      Ideal.mul_le_inf.trans inf_le_left
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hle auxStep3)
    have hP : P = Ideal.span {a} := by
      apply mul_left_cancel₀ auxStep1
      rw [← hy, ← ha, mul_comm a β, Ideal.span_singleton_mul_span_singleton]
    rw [hP]
    exact ⟨⟨a, rfl⟩⟩
  · intro h
    have hP : P = Ideal.span {Submodule.IsPrincipal.generator P} :=
      (Ideal.span_singleton_generator P).symm
    rw [hP, Ideal.span_singleton_mul_span_singleton]
    exact ⟨⟨_, rfl⟩⟩

set_option maxHeartbeats 600000 in
/-- 将主分式理想因子移出锥级数。 -/
theorem coneSeries_principal (β : 𝓞 K) (hβ : β ≠ 0) (J : (Ideal (𝓞 K))⁰) (W : K → ℂ)
    (hW : ∀ (ε : (𝓞 K)ˣ) (x : K), W ((ε : 𝓞 K) * x) = W x) (s : ℂ) :
    coneSeries (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) : Set K) W s =
      ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) ^ (-s) *
        coneSeries (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ W ((β : K) * x)) s := by
  classical
  have auxStep1 : Ideal.span {β} ≠ (⊥ : Ideal (𝓞 K)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  set f : Ideal (𝓞 K) → ℂ := fun I ↦
    if h : I.IsPrincipal then W ((Submodule.IsPrincipal.generator I : 𝓞 K) : K) else 0 with auxStep4
  have hf : ∀ a : 𝓞 K, a ≠ 0 → W (a : K) = f (Ideal.span {a}) := by
    intro a _
    have hp : (Ideal.span {a}).IsPrincipal := ⟨⟨a, rfl⟩⟩
    simp only [auxStep4, hp, ↓reduceDIte]
    have hg := Submodule.IsPrincipal.span_singleton_generator (Ideal.span {a})
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hg)
    have hau : (a : K) = ((u : 𝓞 K) : K) *
        ((Submodule.IsPrincipal.generator (Ideal.span {a}) : 𝓞 K) : K) := by
      have hu' := congrArg (fun x : 𝓞 K ↦ (x : K)) hu
      rw [← hu']; push_cast; ring
    rw [hau, hW]
  have hf' : ∀ a : 𝓞 K, a ≠ 0 →
      (fun x ↦ W ((β : K) * x)) (a : K) = (fun I ↦ f (Ideal.span {β} * I)) (Ideal.span {a}) := by
    intro a ha
    simp only
    rw [Ideal.span_singleton_mul_span_singleton, ← hf (β * a) (mul_ne_zero hβ ha)]
    push_cast; rfl
  have hJ' : Ideal.span {β} * (J : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero auxStep1 (nonZeroDivisors.coe_ne_zero J))
  have hL := sum_principalCone ⟨_, hJ'⟩ W f hf s
  have hR := sum_principalCone J (fun x ↦ W ((β : K) * x)) (fun I ↦ f (Ideal.span {β} * I)) hf' s
  change coneSeries (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) : Set K) W s = _ at hL
  rw [hL, hR]
  have hN : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) = ((Ideal.absNorm (Ideal.span {β}) : ℕ) : ℂ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, ← Complex.ofReal_natCast,
      Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rfl
  let g : {P' : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P' ∧ (P' : Ideal (𝓞 K)).IsPrincipal} →
      {P : (Ideal (𝓞 K))⁰ // (Ideal.span {β} * (J : Ideal (𝓞 K))) ∣ P ∧
        (P : Ideal (𝓞 K)).IsPrincipal} := fun P' ↦
    ⟨⟨Ideal.span {β} * P', mem_nonZeroDivisors_of_ne_zero
      (mul_ne_zero auxStep1 (nonZeroDivisors.coe_ne_zero P'.1))⟩,
      mul_dvd_mul_left _ P'.2.1, (aux4518_idealIffIsPrincipal β hβ _).mpr P'.2.2⟩
  have hinj : Function.Injective g := by
    intro x y h
    have h1 := congrArg (fun z ↦ ((z.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) h
    simp only [g] at h1
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ auxStep1 h1))
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨P, hP0⟩, ⟨Q, hQ⟩, hPp⟩
    have hQ' : P = Ideal.span {β} * ((J : Ideal (𝓞 K)) * Q) := by
      rw [← mul_assoc]; exact hQ
    have auxStep5 : (J : Ideal (𝓞 K)) * Q ∈ (Ideal (𝓞 K))⁰ := by
      refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hP0 ?_
      rw [hQ', h0, mul_zero]
    refine ⟨⟨⟨_, auxStep5⟩, dvd_mul_right _ _, (aux4518_idealIffIsPrincipal β hβ _).mp ?_⟩, ?_⟩
    · rw [← hQ']; exact hPp
    · exact Subtype.ext (Subtype.ext hQ'.symm)
  let e := Equiv.ofBijective g ⟨hinj, hsurj⟩
  rw [← e.tsum_eq, hN, mul_left_comm,
    ← tsum_mul_left (a := ((Ideal.absNorm (Ideal.span {β}) : ℕ) : ℂ) ^ (-s))]
  congr 2
  funext P'
  change f (Ideal.span {β} * ((P'.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) *
      ((Ideal.absNorm (Ideal.span {β} * ((P'.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) : ℕ) : ℂ) ^ (-s) = _
  rw [map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
  ring

end Completion

end Goldbach.Dedekind

/- P.M91060 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 600000 in
/-- 把对偶理想的级数化到选定的类代表。 -/
theorem dualSeries_reindex (α : K) (hα : α ≠ 0) (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    coneSeries ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
        (fun _ ↦ 1) s =
      ((|Algebra.norm ℚ α| : ℝ) : ℂ) ^ (-s) *
        coneSeries (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) (fun _ ↦ 1) s := by
  classical
  have auxStep1 : IsAlgebraic ℤ α :=
    IsFractionRing.isAlgebraic_iff ℤ ℚ K |>.mpr (.of_finite ℚ α)
  obtain ⟨d, β, hd, auxStep2⟩ := auxStep1.exists_nsmul_eq (𝓞 K)
  have auxStep3 : (β : K) = (d : K) * α := by
    rw [← nsmul_eq_mul, auxStep2]
  have hβ : β ≠ 0 := by
    intro h
    have : (β : K) = 0 := by rw [h]; rfl
    rw [auxStep3] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hd (by exact_mod_cast h1)
    · exact hα h1
  have auxStep4 : (fun x ↦ (d : K) * x) ''
      ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) : Set K) := by
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hz
      refine FractionalIdeal.mem_singleton_mul.mpr ⟨j, hj, ?_⟩
      show (d : K) * (α * j) = (β : K) * j
      rw [auxStep3]; ring
    · intro hx
      obtain ⟨j, hj, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx
      refine ⟨α * j, FractionalIdeal.mem_singleton_mul.mpr ⟨j, hj, rfl⟩, ?_⟩
      show (d : K) * (α * j) = (β : K) * j
      rw [auxStep3]; ring
  have h1 := coneSeries_scale
    ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
    (fun _ ↦ (1 : ℂ)) hd s
  have h2 := coneSeries_principal β hβ J (fun _ ↦ (1 : ℂ)) (fun _ _ ↦ rfl) s
  rw [auxStep4, h2] at h1
  have hnorm : Algebra.norm ℚ (β : K) = (d : ℚ) ^ Module.finrank ℚ K * Algebra.norm ℚ α := by
    rw [auxStep3, map_mul]
    congr 1
    rw [show (d : K) = algebraMap ℚ K (d : ℚ) by simp, Algebra.norm_algebraMap]
  have hcp : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) ^ (-s) =
      ((d : ℂ) ^ Module.finrank ℚ K) ^ (-s) * ((|Algebra.norm ℚ α| : ℝ) : ℂ) ^ (-s) := by
    have e : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) =
        (((d : ℝ) ^ Module.finrank ℚ K : ℝ) : ℂ) * ((|Algebra.norm ℚ α| : ℝ) : ℂ) := by
      rw [hnorm]
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ Module.finrank ℚ K)]
      push_cast
      ring
    rw [e, mul_cpow_ofReal_nonneg (by positivity) (abs_nonneg _)]
    push_cast
    rfl
  rw [hcp, mul_assoc] at h1
  have auxStep5 : ((d : ℂ) ^ Module.finrank ℚ K) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact hd (by exact_mod_cast pow_eq_zero_iff'.mp h.1 |>.1)
  exact (mul_left_cancel₀ auxStep5 h1).symm

end Completion

end Goldbach.Dedekind

/- P.M85823 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 600000 in
/-- 对偶作用诱导有限理想类的置换。 -/
theorem permute_dualClasses {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (auxStep1 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i)) :
    ∃ σ : Equiv.Perm ι, ∀ i, ∃ α : K, α ≠ 0 ∧
      FractionalIdeal.dual ℤ ℚ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
          ((J (σ i) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  let e : ι ≃ ClassGroup (𝓞 K) := Equiv.ofBijective _ auxStep1
  have hd : ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → FractionalIdeal.dual ℤ ℚ I ≠ 0 :=
    fun I hI => FractionalIdeal.dual_ne_zero ℤ ℚ hI
  let d : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ (hd 1 one_ne_zero)
  let f : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
    (Equiv.inv _).trans (Equiv.mulLeft (ClassGroup.mk K d))
  refine ⟨(e.trans f).trans e.symm, fun i => ?_⟩
  set j := ((e.trans f).trans e.symm) i with hj
  have auxStep2 : ClassGroup.mk0 (J j) = ClassGroup.mk K d * (ClassGroup.mk0 (J i))⁻¹ := by
    have h : e j = f (e i) := by
      simp only [hj, Equiv.trans_apply, Equiv.apply_symm_apply]
    simpa only [e, f, Equiv.ofBijective_apply, Equiv.trans_apply, Equiv.inv_apply,
      Equiv.coe_mulLeft] using h
  have hJi : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    (FractionalIdeal.mk0 K (J i)).ne_zero
  let u : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ (hd _ hJi)
  have hu : u = d * (FractionalIdeal.mk0 K (J i))⁻¹ := by
    apply Units.ext
    simp only [u, d, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val,
      FractionalIdeal.coe_mk0]
    exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ (L := K) (B := 𝓞 K) _
  have auxStep3 : ClassGroup.mk K (u * (FractionalIdeal.mk0 K (J j))⁻¹) = 1 := by
    rw [map_mul, map_inv, ClassGroup.mk_mk0, auxStep2, hu, map_mul, map_inv, ClassGroup.mk_mk0,
      mul_inv_cancel]
  obtain ⟨α, hα⟩ := (FractionalIdeal.isPrincipal_iff _).1 (ClassGroup.mk_eq_one_iff.1 auxStep3)
  refine ⟨α, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hα
    exact Units.ne_zero _ hα
  · calc FractionalIdeal.dual ℤ ℚ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          = (u : FractionalIdeal (𝓞 K)⁰ K) := rfl
      _ = ((u * (FractionalIdeal.mk0 K (J j))⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
            FractionalIdeal (𝓞 K)⁰ K) * (FractionalIdeal.mk0 K (J j) : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [← Units.val_mul, inv_mul_cancel_right]
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
            ((J j : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
          rw [hα, FractionalIdeal.coe_mk0]

end Completion

end Goldbach.Dedekind

/- P.M45357 · 2 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4503_unfoldEqInProof_63 (S : Set K) (W W' : K → ℂ) (h : ∀ x ∈ S, W x = W' x)
    (s : ℂ) : coneSeries S W s = coneSeries S W' s := by
  unfold coneSeries
  refine tsum_congr fun x => ?_
  exact congrArg (fun a => a * ((|Algebra.norm ℚ (x : K)| : ℝ) : ℂ) ^ (-s)) (h x x.2.1)

set_option maxHeartbeats 600000 in
/-- 同时展开 ζ 和对偶锥级数，固定反射所用置换。 -/
theorem zeta_dualDecomposition (K : Type*) [Field K] [NumberField K] :
    ∃ (n : ℕ) (J : Fin n → FractionalIdeal (𝓞 K)⁰ K) (σ : Equiv.Perm (Fin n)),
      (∀ i, J i ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        ∑ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s *
          coneSeries (J i : Set K) (fun _ ↦ 1) s) ∧
      (∀ i, ∀ s : ℂ, 1 < s.re → coneSeries (traceDualSet (J i : Set K)) (fun _ ↦ 1) s =
        (((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) *
          |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) ^ s *
          coneSeries (J (σ i) : Set K) (fun _ ↦ 1) s) := by
  classical
  have hsurj : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C :=
    fun C ↦ ClassGroup.mk0_surjective C
  choose R hR using hsurj
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with auxStep1
  have auxStep2 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ hR _
    rw [this]
    exact e.symm.bijective
  have auxStep3 : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have hN : ∀ i, (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) ≠ 0 := fun i h ↦
    auxStep3 i (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  obtain ⟨σ, hσ⟩ := permute_dualClasses J auxStep2
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    σ, fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (auxStep3 i), ?_, ?_⟩
  · intro s hs
    have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) (RayCharacter.trivial K).modulus := fun i ↦ by
      have h1 : (RayCharacter.trivial K).modulus = ⊤ := rfl
      rw [h1, ← Ideal.one_eq_top]
      exact isCoprime_one_right
    rw [← RayCharacter.trivial_series (K := K) s, series_byClass (RayCharacter.trivial K) J auxStep2 hcop hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FractionalIdeal.coeIdeal_absNorm]
    push_cast
    congr 1
    refine aux4503_unfoldEqInProof_63 _ _ _ (fun x hx ↦ ?_) s
    obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    rw [show algebraMap (𝓞 K) K a = (a : K) from rfl, idealWeight_onIntegers]
    show finiteValue (RayCharacter.trivial K) a / 1 * signWeight ∅ (a : K) = 1
    rw [signWeight_empty, div_one, mul_one, finiteValue]
    by_cases ha : a = 0
    · simp [ha, RayCharacter.trivial]
    · simp [ha, RayCharacter.trivial, signWeight_empty]
  · intro i s hs
    obtain ⟨α, hα, auxStep4⟩ := hσ i
    have auxStep5 : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (auxStep3 i)
    have habs := dual_norm _ auxStep5
    rw [auxStep4, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm] at habs
    rw [dualSet_eq_dual _ auxStep5, auxStep4, dualSeries_reindex α hα (J (σ i)) s,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm]
    congr 1
    set q : ℚ := (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) * |(discr K : ℚ)| *
      (Ideal.absNorm (J (σ i) : Ideal (𝓞 K)) : ℚ) with hq
    have hdisc : (|(discr K : ℚ)|) ≠ 0 := by
      have := discr_ne_zero K
      positivity
    have auxStep6 : |Algebra.norm ℚ α| = q⁻¹ := by
      rw [hq]
      have h2 := hN (σ i)
      field_simp at habs ⊢
      linarith [habs]
    have hcast : ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) = ((q⁻¹ : ℚ) : ℂ) := by
      rw [← auxStep6, ← Complex.ofReal_ratCast, Rat.cast_abs]
    rw [hcast, Rat.cast_inv, Complex.inv_cpow, Complex.cpow_neg, inv_inv]
    have auxStep7 : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; positivity
    rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg auxStep7]
    exact Real.pi_pos.ne

end Completion

end Goldbach.Dedekind

/- P.M12218 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

/-- 在右半平面相等的两个整函数全局相等。 -/
theorem entire_ext_right {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  have auxStep1 : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hga : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  refine AnalyticOnNhd.eq_of_eventuallyEq auxStep1 hga (z₀ := (2 : ℂ)) ?_
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  filter_upwards [hU.mem_nhds h2] with s hs using h s hs

end Completion

end Goldbach.Dedekind

/- P.M44861 · 3 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4450_sqrtEqPow_4 (a D c : ℝ) (ha : 0 < a) (hD : 0 < D) (hc : 0 < c) (s : ℂ) :
    (D : ℂ) ^ ((1 - s) / 2) * (a : ℂ) ^ (1 - s) * (1 / ((a : ℂ) * ((Real.sqrt D : ℝ) : ℂ))) *
      ((a * D * c : ℝ) : ℂ) ^ s = (D : ℂ) ^ (s / 2) * (c : ℂ) ^ s := by
  have e : ∀ x : ℝ, 0 < x → ∀ y : ℂ, (x : ℂ) ^ y = exp ((Real.log x : ℂ) * y) := fun x hx y => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
  have auxStep1 : (a : ℂ) = exp (Real.log a : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  have auxStep2 : ((Real.sqrt D : ℝ) : ℂ) = exp ((Real.log D : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD, Complex.ofReal_exp]
    push_cast
    ring_nf
  have auxStep3 : Real.log (a * D * c) = Real.log a + Real.log D + Real.log c := by
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hD.ne']
  rw [e (a * D * c) (by positivity), auxStep3, e D hD, e D hD, e c hc, e a ha, auxStep2, auxStep1]
  simp only [one_div, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma aux4451_oneIdentity_310 (L : AddSubgroup K) (b : K)
    (hb : ∀ a ∈ (L : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z) :
    residueTransform L L (fun _ ↦ (1 : ℂ)) b = 1 := by
  unfold residueTransform
  have hsub : Subsingleton (L ⧸ L.addSubgroupOf L) := by
    rw [AddSubgroup.addSubgroupOf_self]
    exact QuotientAddGroup.subsingleton_quotient_top
  let _ : Unique (L ⧸ L.addSubgroupOf L) := uniqueOfSubsingleton 0
  rw [finsum_unique, Nat.card_unique]
  obtain ⟨z, hz⟩ := hb _ (Quotient.out (default : L ⧸ L.addSubgroupOf L)).2
  rw [hz]
  have : exp (2 * Real.pi * I * (((z : ℚ) : ℂ))) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I z]
    congr 1
    push_cast
    ring
  rw [this]
  simp

set_option maxHeartbeats 1000000 in
/-- 依类置换合并反射，得到具有精确判别式幂和 Gamma 因子的整函数。 -/
theorem completedDedekindZeta (K : Type) [Field K] [NumberField K] : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s := by
  classical
  obtain ⟨n, J, σ, auxStep4, hζ, auxStep5⟩ := zeta_dualDecomposition K
  obtain ⟨ρ, ρ', hP⟩ := cone_completion K
  have key := fun i => hP (J i) (J i) ∅ (fun _ ↦ (1 : ℂ)) 1 (auxStep4 i) (auxStep4 i) le_rfl (by simp)
    (by simp) (by simp [signWeight])
  choose E Ê hE auxStep6 auxStep7 auxStep8 auxStep9 using key
  clear hP
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have auxStep10 : ∀ i, 0 < ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
    intro i
    have h0 := FractionalIdeal.absNorm_nonneg (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    have h1 : FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]
      exact auxStep4 i
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  have auxStep11 : ∀ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ≠ 0 := by
    intro i
    rw [← Complex.ofReal_ratCast]
    exact_mod_cast (auxStep10 i).ne'
  have auxStep12 : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have auxStep13 : ∀ i s, 1 < s.re → E i s = s * (s - 1) * archGamma (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      coneSeries (J i : Set K) (fun _ ↦ 1) s := by
    intro i s hs
    rw [auxStep7 i s hs]
    simp only [signWeight, Finset.prod_empty, mul_one]
  have auxStep14 : ∀ i s, 1 < s.re → Ê i s = s * (s - 1) * archGamma (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      coneSeries (traceDualSet (J i : Set K)) (fun _ ↦ 1) s := by
    intro i s hs
    rw [auxStep8 i s hs]
    congr 1
    unfold coneSeries
    refine tsum_congr fun x => ?_
    congr 1
    simp only [signWeight, Finset.prod_empty, mul_one]
    exact aux4451_oneIdentity_310 _ _ x.2.1
  have hrel : ∀ i s, E i s = 1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê i (1 - s) := by
    intro i s
    obtain ⟨u, -, hu1, hus⟩ := (auxStep9 i).1
    rw [hus s, hu1 rfl]
  have hβ : ∀ i, (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
      |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ)) =
      ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
        ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [← Complex.ofReal_ratCast]
    exact congrArg Complex.ofReal (by push_cast <;> ring)
  have auxStep15 : ∀ i s, Ê i s = (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
      |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) ^ s *
      E (σ i) s := by
    intro i s
    have auxStep16 : ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
        |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) :
        ℝ) : ℂ) ≠ 0 := by
      have := mul_pos (mul_pos (auxStep10 i) hD) (auxStep10 (σ i))
      exact_mod_cast this.ne'
    have h := entire_ext_right (auxStep6 i)
      ((differentiable_id.const_cpow (Or.inl auxStep16)).mul (hE (σ i))) (fun s hs => by
        dsimp only [Pi.mul_apply, id_eq]
        rw [auxStep14 i s hs, auxStep5 i s hs, auxStep13 (σ i) s hs, hβ i]
        ring)
    exact congrFun h s
  refine ⟨fun s => ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * ∑ i, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s, ?_, ?_, ?_⟩
  · refine Differentiable.const_mul (Differentiable.fun_sum fun i _ => ?_) _
    exact (((differentiable_id.div_const 2).const_cpow (Or.inl auxStep12)).mul
      (differentiable_id.const_cpow (Or.inl (auxStep11 i)))).mul (hE i)
  · intro s
    simp only
    refine congrArg (fun z : ℂ => ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * z) ?_
    refine Eq.trans ?_ (Equiv.sum_comp σ (fun i => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrel i (1 - s), sub_sub_cancel, auxStep15 i s]
    have hc := aux4450_sqrtEqPow_4 _ _ _ (auxStep10 i) hD (auxStep10 (σ i)) s
    rw [Complex.ofReal_ratCast, Complex.ofReal_ratCast] at hc
    calc _ = ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 - s) / 2) *
          ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ (1 - s) *
          (1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) *
          ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
            ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) ^ s *
          E (σ i) s := by ring
      _ = _ := by rw [hc]
  · intro s hs
    simp only
    have hg : archGamma (∅ : Finset {v : InfinitePlace K // v.IsReal}) s =
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
      simp [archGamma]
    rw [hζ s hs]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [auxStep13 i s hs, hg]
    ring

end Completion

end Goldbach.Dedekind
end FileZeroCompletion

section FileActualCompletion
/-!
SPDX-License-Identifier: Apache-2.0

# 数域上实际的完备化

把 Alpöge、匿名合作者与 Claude 的 4452 与商及四域的解析接口连接。
本文件不依赖 ERH。任一域只选择一次函数，并证明选择的唯一性。
-/

namespace Goldbach.Quotient

open NumberField Goldbach.Compositum.Continuation

variable (F : Type) [Field F] [NumberField F]

/-- 直接满足 C4 与商共用的原签名，含判别式及准确的两个 Gamma 因子。 -/
theorem exists_completion : ∃ X, Completes F X := by
  obtain ⟨X, he, hr, hv⟩ := Goldbach.Dedekind.Completion.completedDedekindZeta F
  exact ⟨X, ⟨he, hr, hv⟩⟩

/-- 对称的整完备函数。 -/
noncomputable def xi : ℂ → ℂ := Classical.choose (exists_completion F)

theorem xi_spec : Completes F (xi F) := Classical.choose_spec (exists_completion F)

/-- 在原收敛域等于 (s−1)ζ 的整函数。 -/
noncomputable def poleFree : ℂ → ℂ := Classical.choose (xi_spec F).regularizes

theorem poleFree_spec : Regularizes F (poleFree F) :=
  Classical.choose_spec (xi_spec F).regularizes

variable {F} {X A : ℂ → ℂ}

/-- 把任意完备化换成固定选择，不改变零点和零阶。 -/
theorem Completes.eq_xi (hx : Completes F X) : X = xi F :=
  entire_ext hx.entire (xi_spec F).entire fun s hs =>
    (hx.value s hs).trans ((xi_spec F).value s hs).symm

theorem eq_poleFree (ha : Regularizes F A) : A = poleFree F :=
  entire_ext ha.1 (poleFree_spec F).1 fun s hs =>
    (ha.2 s hs).trans ((poleFree_spec F).2 s hs).symm

/-- 在正实部将完备化零点传给任意正则化。 -/
theorem Completes.zero_regularization (hx : Completes F X) (ha : Regularizes F A)
    {z : ℂ} (hp : 0 < z.re) (hz : X z = 0) : A z = 0 := by
  have hne : z ≠ 0 := by rintro rfl; simp at hp
  have atz := congrFun (hx.mul_inverseCompletion ha) z
  rw [Pi.mul_apply, Pi.mul_apply, id_eq, hz, zero_mul] at atz
  exact (mul_eq_zero.mp atz.symm).resolve_left hne

/-- 不需选择任何解析见证，重数只需在闭半条带上比较。 -/
theorem quotient_iff_half (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] :
    EntireDivides (dedekindZeta k) (dedekindZeta K) ↔
      ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 1 →
        analyticOrderNatAt (xi k) z ≤ analyticOrderNatAt (xi K) z :=
  quotient_iff_half_strip (xi_spec k) (xi_spec K)

end Goldbach.Quotient
end FileActualCompletion

section FileActualLocation
/-!
SPDX-License-Identifier: Apache-2.0

# 正实部的零点定位

使用已合入的 AlpogeExtendedRiemannHypothesis 及其 OpenAI/math 依赖。
公开源版本和摘要由 zeros/complete_imports.tsv 固定。此文件不依赖完备化移植。
-/

namespace Goldbach.Quotient

open Goldbach.Compositum.Continuation

/-- 一次取得两个输入。 -/
theorem exists_located (F : Type) [Field F] [NumberField F] :
    ∃ A, Regularizes F A ∧ ∀ z : ℂ, 0 < z.re → A z = 0 → z.re = 1 / 2 := by
  obtain ⟨A, he, hv, hz⟩ := Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis F
  exact ⟨A, ⟨he, hv⟩, hz⟩

variable {F : Type} [Field F] [NumberField F] {A : ℂ → ℂ}

/-- 无需假定外部给出的正则化就是公开定理选取的见证。 -/
theorem regularization_location (ha : Regularizes F A) :
    ∀ z : ℂ, 0 < z.re → A z = 0 → z.re = 1 / 2 := by
  obtain ⟨Z, hZ, hz⟩ := exists_located F
  have eq : A = Z := entire_ext ha.1 hZ.1 fun s hs => (ha.2 s hs).trans (hZ.2 s hs).symm
  rw [eq]
  exact hz

/-- 上域与底域在临界线右侧均无零，可直接供窗口提取。 -/
theorem regularization_right (ha : Regularizes F A) :
    ∀ z : ℂ, 1 / 2 < z.re → A z ≠ 0 := by
  intro z hz he
  exact hz.ne' (regularization_location ha z (by linarith) he)

end Goldbach.Quotient
end FileActualLocation

section FileTriangleActual
/-!
# 直接接入已验证的单域定理，按倍增尺度检测有限表

任意较短的测试均可补空尾。新加入的素数幂延迟超过原窗，
配对积分逐项为零。因此只要在所有充分大的二次幂尺度上
控制有理积，便可同时给出三个结论。常数依然必须与尺度无关。
-/

noncomputable section
namespace Goldbach.Triangle
open NumberField Goldbach.Quotient.Window Goldbach.Quotient
open Goldbach.Compositum.Continuation
open scoped Classical

theorem supply : Supply := by
  intro F _ _
  exact ⟨Goldbach.Quotient.xi F,poleFree F,xi_spec F,poleFree_spec F,
    regularization_right (poleFree_spec F)⟩

namespace Phase.Tickets
open Contact MeasureTheory
open ArtinLSeries.GalIsDedekindDomainTheory.InfinitePlaceIsDedekindDomainTheory

variable {G : Type} [Group G] {m n : ℕ} {U : G → ℝ → ℝ}
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

theorem pad (h : Simple m U) (hm : m ≤ n) : Simple n U := by
  constructor
  · intro g y hy
    exact h.1 g y (fun h' => hy ⟨h'.1,h'.2.trans_le (Mix.span_mono hm)⟩)
  intro b _
  by_cases hb : b < m
  · exact h.2 b hb
  refine ⟨1,spanEnd (b+1),⟨Mix.span_mono (Nat.le_succ _),le_rfl⟩,?_⟩
  intro g y hy
  rw [if_neg (fun e : g = 1 ∧ spanEnd (b+1) ≤ y => hy.2.not_ge e.2)]
  exact h.1 g y (fun h' => h'.2.not_ge ((Mix.span_mono (not_lt.mp hb)).trans hy.1))

theorem past [Fintype G] (h : Supported m U) (g : G) {v : ℝ} (hv : spanEnd m ≤ v) :
    paired U g v = 0 := by
  have he (y : ℝ) : pair U g v y = 0 := by
    unfold pair
    suffices (∑ a, U a (y-v) * U (g*a) y) = 0 by rw [this,zero_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hy : y < spanEnd m
    · rw [h a (y-v) (fun he => (sub_neg.mpr (hy.trans_le hv)).not_ge he.1),zero_mul]
    · rw [h (g*a) y (fun he => hy he.2),mul_zero]
  simp only [paired,he,integral_zero]

theorem cost_pad {u : Gal(F/ℚ) → ℝ → ℝ} (h : Supported m u) (hm : m ≤ n) (K : ℕ) :
    cost K m u = cost K n u := by
  have hs : samples F K m ⊆ samples F K n := by
    intro i hi
    obtain ⟨hv,hg⟩ := Finset.mem_product.mp hi
    obtain ⟨hp,hK,hj,ht⟩ := mem_powers.mp hv
    exact Finset.mem_product.mpr ⟨mem_powers.mpr
      ⟨hp,hK,hj,ht.trans (Mix.span_mono hm)⟩,hg⟩
  unfold cost charge
  refine congrArg (fun v => v - main u) (Finset.sum_subset hs ?_)
  intro i hi ho
  obtain ⟨hv,hg⟩ := Finset.mem_product.mp hi
  obtain ⟨hp,hK,hj,_⟩ := mem_powers.mp hv
  have hz : spanEnd m ≤ lag i := by
    exact le_of_not_gt fun hv' =>
      ho (Finset.mem_product.mpr ⟨mem_powers.mpr ⟨hp,hK,hj,hv'.le⟩,hg⟩)
  rw [past h _ hz,mul_zero]

theorem next_scale (J : ℕ) (hm : 1 ≤ m) :
    ∃ j : ℕ, J ≤ j ∧ m ≤ 2^j ∧ 2^j ≤ (2^J+2)*m := by
  let a := Nat.log 2 m + 1
  have h : m ≤ 2^a := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  refine ⟨max J a,le_max_left _ _,h.trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) (le_max_right J a)),?_⟩
  rcases le_total J a with hj|hj
  · rw [max_eq_right hj]
    calc
      2^a = 2*2^(Nat.log 2 m) := by rw [show a = Nat.log 2 m + 1 from rfl,pow_succ,mul_comm]
      _ ≤ (2^J+2)*m := Nat.mul_le_mul (Nat.le_add_left _ _)
        (Nat.pow_log_le_self 2 (by omega))
  · rw [max_eq_left hj]
    exact (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ hm)

def Sparse : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F],
    ∃ K L J : ℕ, threshold F ≤ K ∧ ∀ j ≥ J, FiniteBound F K (2^j) L

theorem sparse_iff : Sparse ↔ ScalarUpper := by
  constructor
  · intro h E _ _ _ _
    obtain ⟨K,L,J,hK,hL⟩ := h E
    let C : ℝ := L * Real.log 2 + 2
    have hc : 0 ≤ C := add_nonneg (mul_nonneg (Nat.cast_nonneg L) log_two_pos.le)
      (by norm_num)
    refine ⟨K,C*((2^J+2:ℕ):ℝ),hK,mul_nonneg hc (Nat.cast_nonneg _),?_⟩
    intro m hm u hu
    obtain ⟨j,hj,hmj,hjm⟩ := next_scale J hm
    have htest : ∀ v : Gal(E/ℚ) → ℝ → ℝ,
        Simple (2^j) v → cost K (2^j) v ≤ C * ((2^j:ℕ):ℝ) :=
      simple_bound_iff.mpr (of_one_grid (fun _ hi => (sample_data hi).1)
        (finite_iff.mp (hL j hj)))
    rw [cost_pad hu.1 hmj, mul_assoc C]
    exact (htest u (pad hu hmj)).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hjm) hc)
  · intro h E _ _ _ _
    obtain ⟨K,L,hK,hL⟩ := uniform_iff.mpr h E
    exact ⟨K,L,0,hK,fun j _ => hL _ (Nat.one_le_pow j 2 (by decide))⟩

theorem joint_sparse (h : Sparse) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  joint_of_upper supply (sparse_iff.mp h)

end Phase.Tickets
end Goldbach.Triangle
end
end FileTriangleActual

section FileRieszDyadic
/-!
SPDX-License-Identifier: Apache-2.0

# 统一算术窗与二进阶梯的单项接触

有理素数幂的倒数交长表，按每块的实际端点精确地改写。
原有二进窗的终点可以用作所有块对共用的素数幂截断。
-/

noncomputable section
namespace Goldbach.Cubic.Period.Grid
open NumberField Goldbach.Triangle Goldbach.Triangle.Phase
open Goldbach.Triangle.Phase.Contact
open scoped Classical

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {m : ℕ} {r : ℕ → ℝ} {q : ℕ × ℕ}

/-- 每个二进块的一个右尾在乘法坐标下成为单个带。 -/
def profile (t : ℕ → G) (hr : Cut m r) (i : Fin m) : Band G :=
  ⟨t i.val,height i.val,Real.exp (r i.val),Real.exp (spanEnd (i.val+1)),
    Real.exp_pos _,Real.exp_le_exp.mpr (hr i.val i.isLt).2⟩

omit [Group G] [Fintype G] [DecidableEq G] in
/-- 带的宽度与无权质量一致。 -/
theorem width (t : ℕ → G) (hr : Cut m r) :
    Family.width (profile t hr) = Contact.mass0 m r := by
  unfold Family.width Contact.mass0
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Band.width,profile,← Real.exp_sub,Real.log_exp]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- 带的倒数长度与指数加权质量一致。 -/
theorem depth (t : ℕ → G) (hr : Cut m r) :
    Family.depth (profile t hr) = Contact.mass1 m r := by
  unfold Family.depth Contact.mass1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Band.depth,profile,one_div,Real.exp_neg]

/-- 素数幂延迟与实范数坐标互为指数和对数。 -/
theorem norm_delay (hp : q.1.Prime) : normPower q = Real.exp (distance q) := by
  have ht : 0 < (q.1:ℝ) := Nat.cast_pos.mpr hp.pos
  rw [distance,← Real.log_pow,Real.exp_log (by positivity)]
  rfl

/-- 倒数交长与此前用指数差表示的交长完全相同。 -/
theorem contact_exp (u v l h : ℝ) :
    contact (Real.exp u) (Real.exp v) (Real.exp l) (Real.exp h) =
      max (min (Real.exp (-u)) (Real.exp (-l)) -
        max (Real.exp (-v)) (Real.exp (-h))) 0 := by
  have hr {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
      (if s < t then s⁻¹ - t⁻¹ else 0) = max (s⁻¹ - t⁻¹) 0 := by
    split
    · rename_i hl
      exact (max_eq_left (sub_nonneg.mpr ((inv_lt_inv₀ ht hs).mpr hl).le)).symm
    · rename_i hl
      exact (max_eq_right (sub_nonpos.mpr ((inv_le_inv₀ hs ht).mpr (le_of_not_gt hl)))).symm
  have he (s t : ℝ) : (max (Real.exp s) (Real.exp t))⁻¹ =
      min (Real.exp (-s)) (Real.exp (-t)) := by
    rcases le_total s t with hst|hst
    · rw [max_eq_right (Real.exp_le_exp.mpr hst),
        min_eq_right (Real.exp_le_exp.mpr (neg_le_neg hst)),Real.exp_neg]
    · rw [max_eq_left (Real.exp_le_exp.mpr hst),
        min_eq_left (Real.exp_le_exp.mpr (neg_le_neg hst)),Real.exp_neg]
  have hf (s t : ℝ) : (min (Real.exp s) (Real.exp t))⁻¹ =
      max (Real.exp (-s)) (Real.exp (-t)) := by
    rcases le_total s t with hst|hst
    · rw [min_eq_left (Real.exp_le_exp.mpr hst),
        max_eq_left (Real.exp_le_exp.mpr (neg_le_neg hst)),Real.exp_neg]
    · rw [min_eq_right (Real.exp_le_exp.mpr hst),
        max_eq_right (Real.exp_le_exp.mpr (neg_le_neg hst)),Real.exp_neg]
  unfold contact
  rw [hr (lt_max_of_lt_left (Real.exp_pos u)) (lt_min (Real.exp_pos v) (Real.exp_pos h)),he,hf]

/-- 归一化后的底数和幂次满足同一张有限表的限制。 -/
theorem common_support (sh : G → ℕ → ℝ) (K : ℕ) (g : G)
    (hr : Cut m r) (b d : Fin m)
    (hw : weight sh K g q *
      contact (Real.exp (r b.val)) (Real.exp (spanEnd (b.val+1)))
        (normPower q * Real.exp (r d.val)) (normPower q * Real.exp (spanEnd (d.val+1))) ≠ 0) :
    q ∈ box (Real.exp (spanEnd (b.val+1)) / Real.exp (r d.val)) ∧
      q ∈ powers K (spanEnd m) := by
  obtain ⟨hp,hk,hj⟩ := support (left_ne_zero_of_mul hw)
  have hu := right_ne_zero_of_mul hw
  unfold contact at hu
  split at hu
  · rename_i h
    have hlt : normPower q * Real.exp (r d.val) < Real.exp (spanEnd (b.val+1)) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h (min_le_left _ _))
    have hn := (lt_div_iff₀ (Real.exp_pos _)).mpr hlt
    obtain ⟨_,ha,hj'⟩ := limits hp hj
    have hfloor : q.1^q.2 ≤ ⌊Real.exp (spanEnd (b.val+1)) / Real.exp (r d.val)⌋₊ :=
      Nat.le_floor (by unfold normPower at hn;exact_mod_cast hn.le)
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (ha.trans hfloor),
      Finset.mem_Icc.mpr ⟨hj,hj'.trans hfloor⟩⟩,mem_powers.mpr ⟨hp,hk,hj,?_⟩⟩
    rw [norm_delay hp,← Real.exp_sub,Real.exp_lt_exp] at hn
    exact hn.le.trans ((sub_le_self _ ((Mix.span_nonneg _).trans (hr _ d.isLt).1)).trans
      (Mix.span_mono b.isLt))
  · exact (hu rfl).elim

/-- 各对区间的不同空尾可以统一改用完整的总延迟上界。 -/
theorem table_grid (sh : G → ℕ → ℝ) (K : ℕ) (g : G)
    (hr : Cut m r) (b d : Fin m) :
    table sh K g (Real.exp (r b.val)) (Real.exp (spanEnd (b.val+1)))
      (Real.exp (r d.val)) (Real.exp (spanEnd (d.val+1))) 1 =
    ∑ q ∈ powers K (spanEnd m), weight sh K g q * overlap r (distance q) d.val b.val := by
  let f (q : ℕ × ℕ) := weight sh K g q *
    contact (Real.exp (r b.val)) (Real.exp (spanEnd (b.val+1)))
      (normPower q * Real.exp (r d.val)) (normPower q * Real.exp (spanEnd (d.val+1)))
  let s := box (Real.exp (spanEnd (b.val+1)) / Real.exp (r d.val))
  have hs : HasSum f (∑ q ∈ s, f q) := by
    refine hasSum_sum_of_ne_finset_zero fun q hq => ?_
    by_contra hn
    exact hq (common_support (q := q) sh K g hr b d hn).1
  have ht : HasSum f (∑ q ∈ powers K (spanEnd m), f q) := by
    refine hasSum_sum_of_ne_finset_zero fun q hq => ?_
    by_contra hn
    exact hq (common_support (q := q) sh K g hr b d hn).2
  simp only [table,mul_one,div_one]
  refine (hs.unique ht).trans ?_
  apply Finset.sum_congr rfl
  intro q hq
  have hp := (mem_powers.mp hq).1
  unfold f
  rw [norm_delay hp,← Real.exp_add,← Real.exp_add,contact_exp,overlap]
  rw [add_comm (distance q) (r d.val),add_comm (distance q) (spanEnd (d.val+1))]

end Goldbach.Cubic.Period.Grid

/-!
SPDX-License-Identifier: Apache-2.0

# 单个周期补集的算术端点

本文件只证明给定上界如何传回原问题。把两级标签的全部权重精确地
重组为同一表；推远补段时仅需一列倍率上的上界，不要求对所有倍率成立。
-/

namespace Goldbach.Cubic.Period.Grid
open NumberField Filter Goldbach.Triangle Goldbach.Triangle.Phase
open Goldbach.Triangle.Phase.Contact Goldbach.Quotient.Window Goldbach.Quotient
open Goldbach.Compositum.Continuation
open ArtinLSeries.GalIsDedekindDomainTheory.InfinitePlaceIsDedekindDomainTheory
open scoped Classical Topology

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
variable {m : ℕ} {r : ℕ → ℝ}

/-- 原表中固定两个块后的单个标签项。 -/
def unitCost (t : ℕ → Gal(M/ℚ)) (r : ℕ → ℝ) (s : Sample M) (d b : ℕ) :=
  price s * (if rotate s * t d = t b then height d * height b * overlap r (Phase.lag s) d b else 0)

/-- 先选定两个块，按群元并类。群乘法的方向由高端标签决定。 -/
theorem cell (K : ℕ) (t : ℕ → Gal(M/ℚ)) (hr : Cut m r) (b d : Fin m) :
    Band.cost (primeShare M) K (profile t hr b) (profile t hr d) 1 =
      ∑ s ∈ samples M K m, unitCost t r s d.val b.val := by
  simp only [Band.cost,profile]
  rw [table_grid _ _ _ hr b d,samples,Finset.sum_product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hp,hk,hj,_⟩ := mem_powers.mp hq
  rw [weight,ite_eq_left (show q.1.Prime ∧ K < q.1 ∧ 1 ≤ q.2 from ⟨hp,hk,hj⟩),
    Finset.sum_filter,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : g^q.2 * t d.val = t b.val
  · simp only [unitCost,price,rotate,Phase.lag,eq_mul_inv_iff_mul_eq,h,ite_true]
    ring
  · simp [unitCost,price,rotate,Phase.lag,eq_mul_inv_iff_mul_eq,h]

/-- 转置两重块求和后，把样本移到最外层。 -/
theorem reorder {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ b : Fin n, ∑ d : Fin n, ∑ i ∈ s, f i d.val b.val) =
      ∑ i ∈ s, ∑ d ∈ Finset.range n, ∑ b ∈ Finset.range n, f i d b := by
  rw [Finset.sum_comm]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ d : Fin n, ∑ i ∈ s, ∑ b : Fin n, f i d.val b.val := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- 全部有限处费用和主项均与二进块上的原式相同。 -/
theorem exact_residual (K : ℕ) (t : ℕ → Gal(M/ℚ)) (hr : Cut m r) :
    Family.residual (primeShare M) K (profile t hr) =
      objective (samples M K m) price Phase.lag rotate m t r := by
  rw [Family.residual,objective,width,depth]
  congr 1
  unfold Family.cost
  simp_rw [cell K t hr]
  rw [reorder]
  apply Finset.sum_congr rfl
  intro s _
  simp only [value,Finset.mul_sum,unitCost]

/-- 在一次完整补全后所需的上界。每个测试允许独立选补段和标记素数。 -/
def CompletedBound (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (K : ℕ) (C : ℝ) :=
  ∀ m : ℕ, 1 ≤ m → ∀ (t : ℕ → Gal(M/ℚ)) (r : ℕ → ℝ) (hr : Cut m r),
    ∃ (n : ℕ) (v : Fin n → Band Gal(M/ℚ)) (p : ℕ), p.Prime ∧
      ∃ᶠ j : ℕ in atTop, Family.residual (primeShare M) K
        (Family.joined (profile t hr) v ((p:ℝ)^j)) ≤ C*m

/-- 在补段退出的极限中得到单个测试的上界。 -/
theorem upper {K : ℕ} {C : ℝ} (h : CompletedBound M K C) : Upper M K C := by
  intro m hm
  apply simple_bound_iff.mpr
  intro t r hr
  obtain ⟨n,v,p,hp,hv⟩ := h m hm t r hr
  rw [← exact_residual K t hr]
  exact le_of_tendsto_of_frequently (Family.removal_powers M K (profile t hr) v p hp) hv

/-- 可供三道目标共同使用的算术输入。 -/
def CompletionInput : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F],
    ∃ (K : ℕ) (C : ℝ), threshold F ≤ K ∧ 0 ≤ C ∧ CompletedBound F K C

/-- 将完整周期比较接到三域和四域的共同解析终点。 -/
theorem conclude (h : CompletionInput) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  apply joint_of_upper supply
  intro F _ _ _ _
  obtain ⟨K,C,hK,hC,hB⟩ := h F
  exact ⟨K,C,hK,hC,upper hB⟩

end Goldbach.Cubic.Period.Grid
end
end FileRieszDyadic

section FileGBKernel
/-!
# 等比剖分下的有限接触和

对应 Chen 2612.02619v1 (3.2) 的同标签奇核。以端点的 x log x 直接
计算矩形系数，保留首尾格。对角项和负交叉项合起来有一致常数界。
-/

noncomputable section
namespace Goldbach.Arithmetic.Mesh

open Real Finset

def ent (x : ℝ) := x * log x

/-- 两段长 a,b 而间距 s 的差核积分。s=0 也用同一公式。 -/
def box (s a b : ℝ) : ℝ :=
  ent (s + a + b) - ent (s + a) - ent (s + b) + ent s

theorem log_increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rw [← log_div hy.ne' hx.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]

theorem ent_lower {x : ℝ} (hx : 0 ≤ x) : -ent x ≤ 1 - x := by
  rcases hx.eq_or_lt with hn | hp
  · rw [← hn]; simp [ent]
  · simpa [ent] using log_increment hp zero_lt_one

private theorem box_log {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b) :
    let z := s * (log (s + a) + log (s + b) - log s - log (s + a + b))
    0 ≤ z ∧ (s + a + b) * z ≤ a * b := by
  dsimp only
  rcases hs.eq_or_lt with he | hp
  · rw [← he, zero_mul, mul_zero]
    exact ⟨le_rfl, mul_nonneg ha.le hb.le⟩
  have hp1 : 0 < s * (s + a + b) := by positivity
  have hp2 : 0 < (s + a) * (s + b) := by positivity
  have hl : s * (s + a + b) ≤ (s + a) * (s + b) := by nlinarith
  have he : log (s + a) + log (s + b) - log s - log (s + a + b) =
      log ((s + a) * (s + b)) - log (s * (s + a + b)) := by
    rw [log_mul (by positivity) (by positivity), log_mul hp.ne' (by positivity)]
    ring
  rw [he]
  exact ⟨mul_nonneg hp.le (sub_nonneg.mpr (log_le_log hp1 hl)),
    by linarith only [log_increment hp1 hp2]⟩

/-- 先处理相邻格，再保留间距因子以消去相位差。 -/
theorem box_estimates {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ box s a b ∧ box s a b ≤ a + b ∧ s * box s a b ≤ 2 * a * b := by
  obtain ⟨hz, hz'⟩ := box_log hs ha hb
  have ht : 0 < s + a + b := by positivity
  have hx : 0 < s + a := by positivity
  have hy : 0 < s + b := by positivity
  have ha' : 0 ≤ log (s + a + b) - log (s + a) :=
    sub_nonneg.mpr (log_le_log hx (by linarith))
  have hb' : 0 ≤ log (s + a + b) - log (s + b) :=
    sub_nonneg.mpr (log_le_log hy (by linarith))
  have h1 : (s + a + b) * box s a b ≥ 0 := by
    unfold box ent
    linarith only [mul_le_mul_of_nonneg_left (log_increment ht hx) ha.le,
      mul_nonneg (mul_nonneg ht.le hb.le) hb', hz']
  have h2 : box s a b ≤ a + b := by
    unfold box ent
    linarith only [hz, log_increment hx ht, log_increment hy ht,
      mul_nonneg hs ha', mul_nonneg hs hb']
  have h3 : s * box s a b ≤ 2 * a * b := by
    unfold box ent
    linarith only [mul_nonneg hs hz, mul_le_mul_of_nonneg_left (log_increment hx ht) ha.le,
      mul_le_mul_of_nonneg_left (log_increment hy ht) hb.le,
      mul_nonneg (mul_nonneg ha.le ha.le) ha', mul_nonneg (mul_nonneg hb.le hb.le) hb']
  exact ⟨nonneg_of_mul_nonneg_right h1 ht, h2, h3⟩

/-- 第零项为单格的对角熵。第 k 项为该格与下方整个尾区间的接触。 -/
def tail (q : ℝ) (k : ℕ) : ℝ := box (q - q^(k+1)) (1-q) (q^(k+1))

/-- 相隔 k+1 格，已除去公共的缩放因子。 -/
def near (q : ℝ) (k : ℕ) : ℝ := box (q - q^(k+1)) (1-q) ((1-q)*q^(k+1))

/-- 共轭标签允许两格相同，相隔 k 格。 -/
def mirror (q : ℝ) (k : ℕ) : ℝ := box (q + q^(k+1)) (1-q) ((1-q)*q^k)

theorem diagonal (q : ℝ) : tail q 0 = -ent q - ent (1-q) := by
  simp only [tail, pow_one, sub_self, box, zero_add, sub_add_cancel, ent, log_one]
  ring

theorem near_tail (q : ℝ) (k : ℕ) : near q k = tail q k - tail q (k+1) := by
  unfold near tail box
  have e : q^(k+1+1) = q^(k+1)*q := pow_succ _ _
  rw [e]
  simp only [show q - q^(k+1) + (1-q) + (1-q)*q^(k+1) =
      q - q^(k+1)*q + (1-q) by ring,
    show q - q^(k+1) + (1-q)*q^(k+1) = q - q^(k+1)*q by ring,
    show q - q^(k+1) + (1-q) + q^(k+1) = 1 by ring,
    show q - q^(k+1)*q + (1-q) + q^(k+1)*q = 1 by ring, sub_add_cancel]
  ring

theorem row_tail (q : ℝ) (n : ℕ) :
    tail q 0 - ∑ k ∈ range n, near q k = tail q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← sub_sub, ih, near_tail, sub_sub_cancel]

private theorem ent_mul (x y : ℝ) : ent (x*y) = y * ent x + x * ent y := by
  by_cases hx : x = 0
  · simp [hx, ent]
  by_cases hy : y = 0
  · simp [hy, ent]
  rw [ent, ent, ent, log_mul hx hy]
  ring

/-- 区间熵的精确递推，允许第一格端点为零。 -/
theorem tail_formula (q : ℝ) (k : ℕ) :
    tail q k = -ent q * q^k - ent (1-q^(k+1)) + q * ent (1-q^k) := by
  unfold tail box
  rw [show q - q^(k+1) + (1-q) + q^(k+1) = 1 by ring,
    show q - q^(k+1) + (1-q) = 1 - q^(k+1) by ring, sub_add_cancel,
    show q - q^(k+1) = q * (1-q^k) by rw [pow_succ]; ring, ent_mul]
  simp only [ent, log_one]
  ring

theorem sum_tail_aux {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, tail q k ≤ 2 * (1-q^n) - ent (1-q^n) := by
  induction n with
  | zero => simp [ent]
  | succ n ih =>
    have hn := pow_nonneg hq n
    have hd := sub_nonneg.mpr hu
    have hb := ent_lower (sub_nonneg.mpr (pow_le_one₀ (n := n) hq hu))
    rw [sum_range_succ, tail_formula, pow_succ]
    linarith only [ih, mul_le_mul_of_nonneg_right (ent_lower hq) hn,
      mul_le_mul_of_nonneg_left hb hd]

/-- 对所有 n 同时成立的对角抵消。没有 log n 误差。 -/
theorem diagonal_cancel {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) :
    ∑ i ∈ range n, (tail q 0 - ∑ k ∈ range i, near q k) ≤ 2 := by
  simp only [row_tail]
  linarith only [sum_tail_aux hq hu n,
    ent_lower (sub_nonneg.mpr (pow_le_one₀ (n := n) hq hu)), pow_nonneg hq n]

theorem near_estimates {q : ℝ} (hq : 0 < q) (hu : q < 1) (k : ℕ) :
    0 ≤ near q k ∧ (1-q^(k+1)) * near q k ≤ 4 * (1-q)^2 * q^k := by
  have hle := pow_le_one₀ (n := k) hq.le hu.le
  have hs : 0 ≤ q - q^(k+1) := by rw [pow_succ]; nlinarith
  have hd : 0 < 1-q := sub_pos.mpr hu
  obtain ⟨hz, hm, hp⟩ := box_estimates hs hd (show 0 < (1-q)*q^(k+1) by positivity)
  change near q k ≤ _ at hm
  change _ * near q k ≤ _ at hp
  have hi : near q k ≤ 2 * (1-q) := by
    linarith only [hm, mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k+1) hq.le hu.le) hd.le]
  have hj : (1-q^k) * near q k ≤ 2 * (1-q)^2 * q^k := by
    apply le_of_mul_le_mul_left _ hq
    rw [pow_succ] at hp
    linarith only [hp]
  refine ⟨hz, ?_⟩
  rw [pow_succ]
  linarith only [hj, mul_le_mul_of_nonneg_left hi (show 0 ≤ (1-q)*q^k by positivity)]

/-- 将相位差的消失与差核的分母配对，覆盖相邻格。 -/
theorem phase_le {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) (γ : ℝ) :
    1 - cos (γ * log x) ≤ (2 + |γ|) * (1-x) := by
  have ht : 1 - cos (γ * log x) ≤ |γ| * (-log x) := by
    have ha := abs_cos_sub_cos_le 0 (γ * log x)
    rw [cos_zero, zero_sub, abs_neg, abs_mul, abs_of_nonpos (log_nonpos hx.le hu)] at ha
    exact (le_abs_self _).trans ha
  have hs := ent_lower hx.le
  unfold ent at hs
  linarith only [mul_le_mul_of_nonneg_left ht hx.le,
    mul_le_mul_of_nonneg_left hs (abs_nonneg γ),
    mul_le_mul_of_nonneg_left (neg_one_le_cos (γ * log x)) (sub_nonneg.mpr hu)]

/-- 粗略几何级数，适用于任意有限行长。 -/
theorem geo_width {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, (1-r^2)^2 * r^k ≤ 2 * (1-r^2) := by
  rw [← mul_sum]
  have hd : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hr hu)
  calc
    _ = (1-r^2)*(1+r)*(1-r^n) := by rw [← geom_sum_mul_neg r n]; ring
    _ ≤ (1-r^2)*(1+r)*1 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hr n)) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]

end Goldbach.Arithmetic.Mesh
end
end FileGBKernel

section FileArchKernel
/-!
Endpoint form of the archimedean energy, in reciprocal coordinates.

The normalization is twice AΓ in OAI §5 (5.2), §8 and Chen §3.2.
Each off-diagonal pair occurs twice in the ordered sum. The primitive
at (x,y) corresponds to the two initial intervals (0,x] and (0,y].
Taking a rectangle difference therefore accommodates overlapping pieces
without ever evaluating a divergent integral on the diagonal.
-/
noncomputable section
open Goldbach.Arithmetic.Mesh (ent box)

namespace Goldbach.Cubic.Period.Arch

def gamma0 : ℝ := Real.eulerMascheroniConstant + Real.log (2 * Real.pi)

theorem gamma0_nonneg : 0 ≤ gamma0 := by
  have h := Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  linarith [Real.one_half_lt_eulerMascheroniConstant, show gamma0 =
    Real.eulerMascheroniConstant + Real.log (2 * Real.pi) from rfl]

/-- Primitive for an identical label. The parameter is Γ₀ for twice AΓ. -/
def same (Γ x y : ℝ) :=
  ent (min x y) - Γ * min x y - (ent x + ent y - ent |x-y|)/2

/-- Primitive for two distinct conjugate labels. -/
def dual (x y : ℝ) := (ent x + ent y - ent (x+y))/2

/-- Apply a primitive to (a,b] and (l,h], using the indicated endpoint order. -/
def rect (F : ℝ → ℝ → ℝ) (a b l h : ℝ) :=
  F b h - F a h - F b l + F a l

def diag (Γ a b : ℝ) := ent b - ent a - ent (b-a) - Γ*(b-a)

@[simp] theorem ent_zero : ent 0 = 0 := by simp [ent]

theorem ent_scale (t x : ℝ) :
    ent (x*t) = t * ent x + x*t * Real.log t := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases ht : t = 0
  · simp [ht]
  rw [ent, Real.log_mul hx ht, ent]
  ring

theorem same_symm (Γ x y : ℝ) : same Γ x y = same Γ y x := by
  unfold same
  rw [min_comm, abs_sub_comm, add_comm (ent x)]

theorem dual_symm (x y : ℝ) : dual x y = dual y x := by
  unfold dual
  rw [add_comm x y, add_comm (ent x)]

theorem same_zero (Γ : ℝ) {x : ℝ} (hx : 0 ≤ x) : same Γ 0 x = 0 := by
  simp [same,min_eq_left hx,abs_of_nonneg hx]

@[simp] theorem dual_zero (x : ℝ) : dual 0 x = 0 := by simp [dual]

theorem same_scale (Γ x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    same Γ (x*t) (y*t) = t * same Γ x y := by
  unfold same
  rw [← min_mul_of_nonneg _ _ ht, ← sub_mul, abs_mul, abs_of_nonneg ht]
  simp only [ent_scale]
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem dual_scale (x y t : ℝ) : dual (x*t) (y*t) = t * dual x y := by
  unfold dual
  rw [← add_mul]
  simp only [ent_scale]
  ring

theorem same_cont (Γ y : ℝ) : Continuous (fun x => same Γ x y) := by
  have hg : Continuous ent := Real.continuous_mul_log
  unfold same
  fun_prop

theorem dual_cont (y : ℝ) : Continuous (fun x => dual x y) := by
  have hg : Continuous ent := Real.continuous_mul_log
  unfold dual
  fun_prop

theorem rect_symm {F : ℝ → ℝ → ℝ} (hs : ∀ x y, F x y = F y x)
    (a b l h : ℝ) : rect F a b l h = rect F l h a b := by
  unfold rect
  rw [hs b h, hs a h, hs b l, hs a l]
  ring

theorem rect_split (F : ℝ → ℝ → ℝ) (a b c l h : ℝ) :
    rect F a c l h = rect F a b l h + rect F b c l h := by
  unfold rect
  ring

theorem rect_split_right (F : ℝ → ℝ → ℝ) (a b l m h : ℝ) :
    rect F a b l h = rect F a b l m + rect F a b m h := by
  unfold rect
  ring

theorem rect_scale {F : ℝ → ℝ → ℝ} {t : ℝ}
    (hs : ∀ x y, F (x*t) (y*t) = t * F x y) (a b l h : ℝ) :
    rect F (a*t) (b*t) (l*t) (h*t) = t * rect F a b l h := by
  simp only [rect, hs]
  ring

theorem rect_diag (Γ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    rect (same Γ) a b a b = diag Γ a b := by
  simp only [rect,same,diag,min_self,min_eq_left hab,min_eq_right hab,sub_self,
    abs_zero,ent_zero,abs_of_nonneg (sub_nonneg.mpr hab),abs_of_nonpos (sub_nonpos.mpr hab)]
  rw [neg_sub]
  ring

/-- Includes adjacency and pieces of length zero. -/
theorem rect_same (Γ : ℝ) {a b l h : ℝ} (hab : a ≤ b) (hbl : b ≤ l) (hlh : l ≤ h) :
    rect (same Γ) a b l h = -Goldbach.Arithmetic.Mesh.box (l-b) (b-a) (h-l) / 2 := by
  have e (x y : ℝ) (h : x ≤ y) :
      same Γ x y = ent x - Γ*x - (ent x + ent y - ent (y-x))/2 := by
    rw [same,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [rect, e b h (hbl.trans hlh), e a h (hab.trans (hbl.trans hlh)),
    e b l hbl, e a l (hab.trans hbl), Goldbach.Arithmetic.Mesh.box]
  rw [show l-b+(b-a)+(h-l) = h-a by ring, show l-b+(b-a) = l-a by ring,
    show l-b+(h-l) = h-b by ring]
  ring

theorem rect_dual (a b l h : ℝ) :
    rect dual a b l h = -Goldbach.Arithmetic.Mesh.box (a+l) (b-a) (h-l) / 2 := by
  unfold rect dual Goldbach.Arithmetic.Mesh.box
  rw [show a+l+(b-a)+(h-l) = b+h by ring, show a+l+(b-a) = b+l by ring,
    show a+l+(h-l) = a+h by ring]
  ring

/-- Same-frequency square mass is an overlap length, including for superposed bands. -/
theorem rect_min {a b l h : ℝ} (hab : a ≤ b) (hlh : l ≤ h) :
    rect min a b l h = max 0 (min b h - max a l) := by
  unfold rect
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem rect_shift (Γ D a b l h : ℝ) :
    rect (same (Γ-D)) a b l h =
      rect (same Γ) a b l h + D * rect min a b l h := by
  unfold rect same
  ring

end Goldbach.Cubic.Period.Arch
end
end FileArchKernel

section FileArchFamily
/-!
Ordered sums of endpoint differences. Symmetry gives the factor two on a
mixed term. Dilation is stated in reciprocal units and X is the multiplier
in the original frequency, so the reciprocal argument is 1/X.
-/
noncomputable section
open Filter
open scoped Topology Classical

namespace Goldbach.Cubic.Period.Arch

variable {G ι κ : Type*}

/-- Reciprocal interval with amplitude. All algebraic identities allow zero width. -/
structure Cell (G : Type*) where
  tag : G
  amp : ℝ
  lo : ℝ
  hi : ℝ

def Cell.scale (u : Cell G) (t : ℝ) : Cell G :=
  ⟨u.tag,u.amp,u.lo*t,u.hi*t⟩

/-- Symmetric, continuous in the first endpoint, and homogeneous of degree one. -/
structure Form (G : Type*) where
  val : G → G → ℝ → ℝ → ℝ
  symm : ∀ g h x y, val g h x y = val h g y x
  cont : ∀ g h y, Continuous (fun x => val g h x y)
  scale : ∀ g h x y t, 0 ≤ t → val g h (x*t) (y*t) = t * val g h x y

/-- Off-diagonal labels are paired by left multiplication by c. -/
def arch [Group G] (c : G) (hc : c*c = 1) (Γ : ℝ) : Form G where
  val g h := if g = h then same Γ else if g = c*h then dual else fun _ _ => 0
  symm g h x y := by
    by_cases he : g = h
    · subst h
      simp only
      exact same_symm Γ x y
    have hinv (u : G) : c*(c*u) = u := by rw [← mul_assoc,hc,one_mul]
    have hiff : g = c*h ↔ h = c*g :=
      ⟨fun e => by rw [e,hinv], fun e => by rw [e,hinv]⟩
    by_cases hd : g = c*h
    · simp only [ite_eq_right he, ite_eq_right (Ne.symm he), ite_eq_left hd, ite_eq_left (hiff.mp hd)]
      exact dual_symm x y
    · simp [he, Ne.symm he, hd, mt hiff.mpr hd]
  cont g h y := by
    by_cases he : g = h
    · simp only [ite_eq_left he]
      exact same_cont Γ y
    simp only [ite_eq_right he]
    by_cases hd : g = c*h
    · simp only [ite_eq_left hd]
      exact dual_cont y
    · simp only [ite_eq_right hd]
      exact continuous_const
  scale g h x y t ht := by
    split
    · exact same_scale Γ x y ht
    split
    · exact dual_scale x y t
    · exact (mul_zero _).symm

/-- The primitive for the integral of the pointwise square over all labels. -/
def square (G : Type*) : Form G where
  val g h := if g = h then min else fun _ _ => 0
  symm g h x y := by
    by_cases he : g = h
    · subst h
      simp only
      exact min_comm x y
    · simp [he, Ne.symm he]
  cont g h y := by
    by_cases he : g = h
    · simp only [ite_eq_left he]
      exact continuous_id.min continuous_const
    · simp only [ite_eq_right he]
      exact continuous_const
  scale g h x y t ht := by
    split
    · rw [← min_mul_of_nonneg _ _ ht, mul_comm]
    · exact (mul_zero _).symm

namespace Form

variable (F : Form G)

def pair (u v : Cell G) : ℝ :=
  u.amp * v.amp * rect (F.val u.tag v.tag) u.lo u.hi v.lo v.hi

theorem pair_symm (u v : Cell G) : F.pair u v = F.pair v u := by
  unfold pair rect
  rw [F.symm u.tag v.tag u.hi v.hi, F.symm u.tag v.tag u.lo v.hi,
    F.symm u.tag v.tag u.hi v.lo, F.symm u.tag v.tag u.lo v.lo]
  ring

theorem pair_scale (u v : Cell G) {t : ℝ} (ht : 0 ≤ t) :
    F.pair (u.scale t) (v.scale t) = t * F.pair u v := by
  simp only [pair,Cell.scale]
  rw [rect_scale (F := F.val u.tag v.tag) (t := t)
    (fun x y => F.scale u.tag v.tag x y t ht)]
  ring

theorem pair_far (u v : Cell G) :
    Tendsto (fun X : ℝ => F.pair (u.scale (1/X)) v) atTop (𝓝 0) := by
  have he (x y : ℝ) : Tendsto (fun X : ℝ => F.val u.tag v.tag (x*(1/X)) y)
      atTop (𝓝 (F.val u.tag v.tag 0 y)) := by
    have ht : Tendsto (fun X : ℝ => x*(1/X)) atTop (𝓝 0) := by
      simpa only [one_div,mul_zero] using
        (tendsto_const_nhds (x := x)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    exact (F.cont u.tag v.tag y).continuousAt.tendsto.comp ht
  have h := ((((he u.hi v.hi).sub (he u.lo v.hi)).sub (he u.hi v.lo)).add
    (he u.lo v.lo)).const_mul (u.amp * v.amp)
  simpa only [pair,Cell.scale,rect,sub_self,zero_sub,neg_add_cancel,mul_zero] using h

variable [Fintype ι] [Fintype κ]

def cross (u : ι → Cell G) (v : κ → Cell G) := ∑ i, ∑ j, F.pair (u i) (v j)

def total (u : ι → Cell G) := F.cross u u

theorem cross_symm (u : ι → Cell G) (v : κ → Cell G) :
    F.cross u v = F.cross v u := by
  unfold cross
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => F.pair_symm _ _

theorem total_sum (u : ι → Cell G) (v : κ → Cell G) :
    F.total (Sum.elim u v) = F.total u + F.total v + 2*F.cross u v := by
  have he : F.total (Sum.elim u v) = F.cross u u + F.cross u v +
      (F.cross v u + F.cross v v) := by
    simp only [total,cross,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
    ring
  rw [he,F.cross_symm v u,total,total]
  ring

theorem total_scale (u : ι → Cell G) {t : ℝ} (ht : 0 ≤ t) :
    F.total (fun i => (u i).scale t) = t * F.total u := by
  simp only [total,cross,F.pair_scale _ _ ht,Finset.mul_sum]

theorem cross_far (u : ι → Cell G) (v : κ → Cell G) :
    Tendsto (fun X : ℝ => F.cross (fun i => (u i).scale (1/X)) v) atTop (𝓝 0) := by
  have he := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
    tendsto_finsetSum (Finset.univ : Finset κ) fun j _ => F.pair_far (u i) (v j)
  simpa only [cross,Finset.sum_const_zero] using he

theorem total_far (u : ι → Cell G) (v : κ → Cell G) :
    Tendsto (fun X : ℝ => F.total (Sum.elim u (fun j => (v j).scale (1/X))))
      atTop (𝓝 (F.total u)) := by
  have hl : Tendsto (fun X : ℝ => 1/X) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have he := ((tendsto_const_nhds (x := F.total u)).add
    (hl.mul_const (F.total v))).add ((F.cross_far v u).const_mul 2)
  simp only [zero_mul,mul_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [F.total_sum,F.total_scale v (by positivity : 0 ≤ (1:ℝ)/X),F.cross_symm u]

end Form

end Goldbach.Cubic.Period.Arch
end
end FileArchFamily

section FileArchBand
/-!
Transfer the endpoint forms to the positive Band coordinates of RieszProfile.
The first family is the fixed low part. The second is moved by multiplying
the original frequency by X. Equal-frequency products vanish exactly across
the two families for all sufficiently large X.
-/
noncomputable section
open Filter
open scoped Topology Classical

namespace Goldbach.Cubic.Period.Arch

variable {G ι κ τ : Type*}

def cell (u : Band G) : Cell G :=
  ⟨u.tag,u.amp,1/u.hi,1/u.lo⟩

theorem cell_pos (u : Band G) : 0 < (cell u).lo :=
  one_div_pos.mpr (lt_of_lt_of_le u.pos u.ordered)

theorem cell_order (u : Band G) : (cell u).lo ≤ (cell u).hi :=
  one_div_le_one_div_of_le u.pos u.ordered

theorem cell_move (u : Band G) (X : ℝ) (hx : 0 < X) :
    cell (u.move X hx) = (cell u).scale (1/X) := by
  simp only [cell,Band.move,Cell.scale,one_div,mul_inv]

/-- A total function of X for limits at positive infinity. -/
def push (u : Band G) (X : ℝ) : Band G := if h : 0 < X then u.move X h else u

theorem push_eq (u : Band G) {X : ℝ} (hx : 0 < X) :
    push u X = u.move X hx := dif_pos hx

def joined (u : ι → Band G) (v : κ → Band G) (X : ℝ) :=
  Sum.elim u (fun j => push (v j) X)

variable [Fintype ι] [Fintype κ]

namespace Form

variable (F : Form G)

def onBands (u : ι → Band G) := F.total (fun i => cell (u i))

def mixed (u : ι → Band G) (v : κ → Band G) :=
  F.cross (fun i => cell (u i)) (fun j => cell (v j))

theorem onBands_move (u : ι → Band G) {X : ℝ} (hx : 0 < X) :
    F.onBands (fun i => (u i).move X hx) = F.onBands u / X := by
  simp only [onBands,cell_move]
  rw [F.total_scale (fun i => cell (u i)) (by positivity : 0 ≤ (1:ℝ)/X),one_div,div_eq_mul_inv,mul_comm]

theorem mixed_far (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun X : ℝ => F.mixed (fun i => push (u i) X) v) atTop (𝓝 0) := by
  refine (F.cross_far (fun i => cell (u i)) (fun j => cell (v j))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  simp only [mixed,push_eq _ hX,cell_move]

theorem onBands_joined (u : ι → Band G) (v : κ → Band G) {X : ℝ} (hx : 0 < X) :
    F.onBands (joined u v X) = F.onBands u + F.onBands v / X +
      2 * F.mixed (fun j => push (v j) X) u := by
  have he : (fun i => cell (joined u v X i)) =
      Sum.elim (fun i => cell (u i)) (fun j => cell (push (v j) X)) := by
    funext i
    cases i <;> rfl
  have hm : F.onBands (fun j => push (v j) X) = F.onBands v / X := by
    simp only [push_eq _ hx]
    exact F.onBands_move v hx
  rw [← hm]
  unfold onBands mixed
  rw [he,F.total_sum,F.cross_symm (fun i => cell (u i))]

theorem onBands_far (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun X : ℝ => F.onBands (joined u v X)) atTop (𝓝 (F.onBands u)) := by
  refine (F.total_far (fun i => cell (u i)) (fun j => cell (v j))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  unfold onBands
  congr 1
  funext i
  cases i with
  | inl i => rfl
  | inr j =>
    change (cell (v j)).scale (1/X) = cell (push (v j) X)
    rw [push_eq _ hX,cell_move]

end Form

/-- Any symmetric coefficient on two labels at the same frequency.
This covers a distinct-label local correction if that convention is used. -/
def localForm (ρ : G → G → ℝ) (hs : ∀ g h, ρ g h = ρ h g) : Form G where
  val g h x y := ρ g h * min x y
  symm g h x y := by rw [hs g h,min_comm]
  cont _ _ _ := continuous_const.mul (continuous_id.min continuous_const)
  scale g h x y t ht := by rw [← min_mul_of_nonneg _ _ ht]; ring

def Local (F : Form G) := ∀ g h a b l r, a ≤ b → b ≤ l → l ≤ r →
  rect (F.val g h) a b l r = 0

theorem local_min {a b l r : ℝ} (hab : a ≤ b) (hbl : b ≤ l) (hlr : l ≤ r) :
    rect min a b l r = 0 := by
  rw [rect_min hab hlr,min_eq_left (hbl.trans hlr),max_eq_right (hab.trans hbl),
    max_eq_left (sub_nonpos.mpr hbl)]

theorem local_square : Local (square G) := by
  intro g h a b l r hab hbl hlr
  by_cases e : g = h
  · simpa [square, e] using local_min hab hbl hlr
  · simp [square,e,rect]

theorem local_weighted (ρ : G → G → ℝ) (hs : ∀ g h, ρ g h = ρ h g) :
    Local (localForm ρ hs) := by
  intro g h a b l r hab hbl hlr
  have he := local_min hab hbl hlr
  simp only [localForm,rect]
  rw [← mul_sub, ← mul_sub, ← mul_add]
  exact mul_eq_zero_of_right _ he

theorem mixed_zero {F : Form G} (hf : Local F) (u : ι → Band G) (v : κ → Band G) :
    ∀ᶠ X : ℝ in atTop, F.mixed (fun i => push (u i) X) v = 0 := by
  have hsep : ∀ᶠ X : ℝ in atTop, ∀ i j,
      (cell (push (u i) X)).hi ≤ (cell (v j)).lo := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop (0:ℝ),
      eventually_ge_atTop ((cell (u i)).hi / (cell (v j)).lo)] with X hX hb
    rw [push_eq _ hX,cell_move]
    change (cell (u i)).hi * (1/X) ≤ _
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hX, mul_comm]
    exact (div_le_iff₀ (cell_pos _)).mp hb
  filter_upwards [hsep] with X hs
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [Form.pair,hf _ _ _ _ _ _ (cell_order _) (hs i j) (cell_order _),mul_zero]

theorem local_joined {F : Form G} (hf : Local F) (u : ι → Band G) (v : κ → Band G) :
    ∀ᶠ X : ℝ in atTop, F.onBands (joined u v X) =
      F.onBands u + F.onBands v / X := by
  filter_upwards [mixed_zero hf v u,eventually_gt_atTop (0:ℝ)] with X he hX
  rw [F.onBands_joined u v hX,he,mul_zero,add_zero]

/-- Exactly the same length as the Band contact at relative scale one. -/
theorem rect_contact (u v : Band G) :
    rect min (cell u).lo (cell u).hi (cell v).lo (cell v).hi =
      contact u.lo u.hi v.lo v.hi := by
  have hu := lt_of_lt_of_le u.pos u.ordered
  have hv := lt_of_lt_of_le v.pos v.ordered
  have he : min (1/u.lo) (1/v.lo) = 1 / max u.lo v.lo := by
    rcases le_total u.lo v.lo with h | h
    · rw [max_eq_right h,min_eq_right (one_div_le_one_div_of_le u.pos h)]
    · rw [max_eq_left h,min_eq_left (one_div_le_one_div_of_le v.pos h)]
  have he' : max (1/u.hi) (1/v.hi) = 1 / min u.hi v.hi := by
    rcases le_total u.hi v.hi with h | h
    · rw [min_eq_left h,max_eq_left (one_div_le_one_div_of_le hu h)]
    · rw [min_eq_right h,max_eq_right (one_div_le_one_div_of_le hv h)]
  rw [rect_min (cell_order u) (cell_order v)]
  simp only [cell,he,he',contact]
  split
  next h =>
    rw [max_eq_right (sub_nonneg.mpr
      (one_div_le_one_div_of_le (lt_of_lt_of_le u.pos (le_max_left _ _)) h.le)),one_div,one_div]
  next h =>
    exact max_eq_left (sub_nonpos.mpr
      (one_div_le_one_div_of_le (lt_min hu hv) (not_lt.mp h)))

def sqMass (u : ι → Band G) := (square G).onBands u

theorem sqMass_exit (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun X : ℝ => sqMass (joined u v X)) atTop (𝓝 (sqMass u)) :=
  (square G).onBands_far u v

theorem sqMass_exact (u : ι → Band G) (v : κ → Band G) :
    ∀ᶠ X : ℝ in atTop, sqMass (joined u v X) = sqMass u + sqMass v / X :=
  local_joined local_square u v

variable [Group G] [Fintype τ] (c : τ → G) (hc : ∀ i, c i * c i = 1)

/-- Average over embeddings, with c i the complex conjugation for embedding i. -/
def archGamma (u : ι → Band G) :=
  (∑ i, (arch (c i) (hc i) gamma0).onBands u) / (2 * Fintype.card τ : ℝ)

theorem archGamma_move (u : ι → Band G) {X : ℝ} (hx : 0 < X) :
    archGamma c hc (fun i => (u i).move X hx) = archGamma c hc u / X := by
  simp only [archGamma,Form.onBands_move _ _ hx,← Finset.sum_div]
  rw [div_right_comm]

theorem archGamma_exit (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun X : ℝ => archGamma c hc (joined u v X)) atTop
      (𝓝 (archGamma c hc u)) :=
  (tendsto_finsetSum Finset.univ fun i _ =>
    (arch (c i) (hc i) gamma0).onBands_far u v).div_const _

/-- The archimedean and discriminant terms of W, excluding mean and finite contacts. -/
def contribution (D : ℝ) (u : ι → Band G) := archGamma c hc u + D * sqMass u / 2

theorem contribution_exit (D : ℝ) (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun X : ℝ => contribution c hc D (joined u v X)) atTop
      (𝓝 (contribution c hc D u)) :=
  (archGamma_exit c hc u v).add (((sqMass_exit u v).const_mul D).div_const 2)

theorem contribution_pow (D : ℝ) (u : ι → Band G) (v : κ → Band G)
    {p : ℝ} (hp : 1 < p) :
    Tendsto (fun n : ℕ => contribution c hc D (joined u v (p^n))) atTop
      (𝓝 (contribution c hc D u)) :=
  (contribution_exit c hc D u v).comp (tendsto_pow_atTop_atTop_of_one_lt hp)

end Goldbach.Cubic.Period.Arch
end
end FileArchBand

section FileArchBound
/-!
A one-sided estimate for nonnegative real staircases, allowing different
labels to overlap. For constant-sign data the original two kernels are
subtracted. Thus only the nonnegativity part of GBKernel.box_estimates
is needed, even when two bands of one label share an endpoint.
-/
noncomputable section
open Goldbach.Arithmetic.Mesh (ent box box_estimates log_increment)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch

variable {G ι : Type*}

/-- Include intervals of length zero. -/
theorem box_nonneg {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Goldbach.Arithmetic.Mesh.box s a b := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,Goldbach.Arithmetic.Mesh.box]
    simp only [add_zero]
    linarith
  rcases hb.eq_or_lt with h'|h'
  · rw [← h',Goldbach.Arithmetic.Mesh.box]
    simp only [add_zero]
    linarith
  exact (box_estimates hs h h').1

private theorem entropy_term {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    x * Real.log b - ent x ≤ b-x := by
  rcases hx.eq_or_lt with h|h
  · simpa [← h] using hb.le
  · simpa only [ent,mul_sub] using log_increment h hb

/-- The endpoint entropy is uniformly bounded by the upper reciprocal endpoint.
In particular the bound is independent of the width of a very narrow band. -/
theorem diag_le {Γ a b : ℝ} (hg : 0 ≤ Γ) (ha : 0 < a) (hab : a ≤ b) :
    diag Γ a b ≤ b := by
  have hb := lt_of_lt_of_le ha hab
  have h := sub_nonneg.mpr hab
  have h₁ := entropy_term ha.le hb
  have h₂ := entropy_term h hb
  unfold diag
  rw [show ent b = b * Real.log b from rfl]
  linarith only [h₁,h₂,mul_nonneg hg h]

def Separated (u : ι → Cell G) : Prop :=
  ∀ i j, i ≠ j → (u i).tag = (u j).tag →
    (u i).hi ≤ (u j).lo ∨ (u j).hi ≤ (u i).lo

variable [Group G] (c : G) (hc : c*c = 1)

theorem pair_diag (Γ : ℝ) (u : Cell G) (ho : u.lo ≤ u.hi) :
    (arch c hc Γ).pair u u = u.amp^2 * diag Γ u.lo u.hi := by
  simp only [Form.pair,arch,ite_true,rect_diag Γ ho,pow_two]

private theorem off_same (Γ : ℝ) (u v : Cell G)
    (he : u.tag = v.tag) (hu : 0 ≤ u.amp) (hv : 0 ≤ v.amp)
    (hx : u.lo ≤ u.hi) (hy : v.lo ≤ v.hi) (hg : u.hi ≤ v.lo) :
    (arch c hc Γ).pair u v ≤ 0 := by
  simp only [Form.pair,arch,ite_eq_left he,rect_same Γ hx hg hy]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hv)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (box_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)))
        (by norm_num))

theorem off_nonpos (Γ : ℝ) (u v : Cell G)
    (hu : 0 ≤ u.amp) (hv : 0 ≤ v.amp) (ha : 0 < u.lo) (hb : 0 < v.lo)
    (hx : u.lo ≤ u.hi) (hy : v.lo ≤ v.hi)
    (hg : u.tag = v.tag → u.hi ≤ v.lo ∨ v.hi ≤ u.lo) :
    (arch c hc Γ).pair u v ≤ 0 := by
  by_cases he : u.tag = v.tag
  · rcases hg he with h | h
    · exact off_same c hc Γ u v he hu hv hx hy h
    rw [Form.pair_symm]
    exact off_same c hc Γ v u he.symm hv hu hy hx h
  by_cases hd : u.tag = c*v.tag
  · simp only [Form.pair,arch,ite_eq_right he,ite_eq_left hd,rect_dual]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hv)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (box_nonneg (by positivity) (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))) (by norm_num))
  · simp [Form.pair,arch,he,hd,rect]

variable [Fintype ι]

/-- Only same-label pieces need disjoint interiors. -/
theorem total_le (u : ι → Cell G) (ha : ∀ i, 0 ≤ (u i).amp)
    (hp : ∀ i, 0 < (u i).lo) (ho : ∀ i, (u i).lo ≤ (u i).hi) (hs : Separated u) :
    (arch c hc gamma0).total u ≤ ∑ i, (u i).amp^2 * (u i).hi := by
  unfold Form.total Form.cross
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ j, if i = j then (u i).amp^2 * (u i).hi else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases e : i = j
      · subst j
        rw [ite_eq_left rfl,pair_diag c hc gamma0 _ (ho i)]
        exact mul_le_mul_of_nonneg_left (diag_le gamma0_nonneg (hp i) (ho i)) (sq_nonneg _)
      rw [ite_eq_right e]
      exact off_nonpos c hc gamma0 _ _ (ha i) (ha j) (hp i) (hp j) (ho i) (ho j) (hs i j e)
    _ = _ := by simp

omit [Group G] in
theorem square_pair (u v : Cell G) (hx : u.lo ≤ u.hi) (hy : v.lo ≤ v.hi) :
    (square G).pair u v = if u.tag = v.tag then
      u.amp * v.amp * max 0 (min u.hi v.hi - max u.lo v.lo) else 0 := by
  by_cases he : u.tag = v.tag
  · simp only [Form.pair,square,ite_eq_left he,rect_min hx hy]
  · simp [Form.pair,square,he,rect]

omit [Group G] in
theorem square_total (u : ι → Cell G)
    (ho : ∀ i, (u i).lo ≤ (u i).hi) (hs : Separated u) :
    (square G).total u = ∑ i, (u i).amp^2 * ((u i).hi - (u i).lo) := by
  unfold Form.total Form.cross
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [square_pair _ _ (ho i) (ho i),ite_eq_left rfl,min_self,max_self,
      max_eq_right (sub_nonneg.mpr (ho i)), pow_two]
  · intro j _ hne
    rw [square_pair _ _ (ho i) (ho j)]
    split
    next he =>
      have h : min (u i).hi (u j).hi ≤ max (u i).lo (u j).lo := by
        rcases hs i j hne.symm he with h|h
        · exact (min_le_left _ _).trans (h.trans (le_max_right _ _))
        · exact (min_le_right _ _).trans (h.trans (le_max_left _ _))
      rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
    next => rfl
  · simp

theorem total_shift (u : ι → Cell G) (Γ D : ℝ) :
    (arch c hc (Γ-D)).total u =
      (arch c hc Γ).total u + D * (square G).total u := by
  simp only [Form.total,Form.cross,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : (u i).tag = (u j).tag
  · simp only [Form.pair,arch,square,ite_eq_left he,rect_shift]
    ring
  · simp [Form.pair,arch,square,he,rect]

end Goldbach.Cubic.Period.Arch
end
end FileArchBound

section FileArchScalar
/-!
Uniform scalar cost on one nonnegative right-end step per dyadic block.
The archimedean bound holds for a broader class: only two pieces with
the same label must be separated. All conjugate interactions may overlap.
We allow a real discriminant parameter, using its positive part in the cost.
-/
noncomputable section
open scoped Classical

namespace Goldbach.Cubic.Period.Arch

variable {G ι τ : Type*} [Fintype ι]

def budget (u : ι → Band G) : ℝ := ∑ i, (u i).amp^2 / (u i).lo

def DisjointTags (u : ι → Band G) : Prop :=
  ∀ i j, i ≠ j → (u i).tag = (u j).tag →
    (u i).hi ≤ (u j).lo ∨ (u j).hi ≤ (u i).lo

theorem disjoint_cell {u : ι → Band G} (hs : DisjointTags u) :
    Separated (fun i => cell (u i)) := by
  intro i j hij h
  rcases hs i j hij h with h | h
  · exact Or.inr (one_div_le_one_div_of_le ((u i).pos.trans_le (u i).ordered) h)
  · exact Or.inl (one_div_le_one_div_of_le ((u j).pos.trans_le (u j).ordered) h)

theorem budget_nonneg (u : ι → Band G) : 0 ≤ budget u :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (u i).pos.le

theorem sqMass_eq {u : ι → Band G} (hs : DisjointTags u) :
    sqMass u = ∑ i, (u i).amp^2 * (1/(u i).lo - 1/(u i).hi) :=
  square_total (fun i => cell (u i)) (fun i => cell_order (u i)) (disjoint_cell hs)

theorem sqMass_bounds {u : ι → Band G} (hs : DisjointTags u) :
    0 ≤ sqMass u ∧ sqMass u ≤ budget u := by
  rw [sqMass_eq hs]
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (cell_order (u i)))
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_one_div ((u i).amp^2) (u i).lo]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (cell_pos (u i)).le) (sq_nonneg _)

variable [Group G] [Fintype τ] [Nonempty τ] (c : τ → G) (hc : ∀ i, c i * c i = 1)

/-- The factor one half is from OAI's normalization of 2A. -/
theorem archGamma_le {u : ι → Band G} (ha : ∀ i, 0 ≤ (u i).amp) (hs : DisjointTags u) :
    archGamma c hc u ≤ budget u / 2 := by
  have h (j : τ) : (arch (c j) (hc j) gamma0).onBands u ≤ budget u := by
    have hh := total_le (c j) (hc j) (fun i => cell (u i)) ha
      (fun i => cell_pos (u i)) (fun i => cell_order (u i)) (disjoint_cell hs)
    simpa only [Form.onBands,budget,cell,mul_one_div] using hh
  have ht : 0 < (Fintype.card τ:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [archGamma,div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

def costConstant (D : ℝ) := 2 * (1 + max D 0)

theorem costConstant_nonneg (D : ℝ) : 0 ≤ costConstant D := by
  unfold costConstant
  linarith [le_max_right D (0:ℝ)]

theorem contribution_le (D : ℝ) {u : ι → Band G} (ha : ∀ i, 0 ≤ (u i).amp)
    (hs : DisjointTags u) :
    contribution c hc D u ≤ (1 + max D 0) * budget u / 2 := by
  obtain ⟨h₀,h₁⟩ := sqMass_bounds hs
  have hb := mul_le_mul (le_max_left D 0) h₁ h₀ (le_max_right D 0)
  unfold contribution
  linarith only [archGamma_le c hc ha hs,hb]

namespace Dyadic

def edge (b : ℕ) := (b:ℝ) * Real.log 2
def height (b : ℕ) := (2:ℝ)^(b/2+1)

theorem edge_exp (b : ℕ) : Real.exp (edge b) = 2^b := by
  rw [edge,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem edge_mono : Monotone edge := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (Real.log_nonneg (by norm_num))

theorem height_sq (b : ℕ) : height b ^ 2 ≤ 4 * Real.exp (edge b) := by
  rw [height,← pow_mul,edge_exp,show (4:ℝ) = 2^2 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {m : ℕ} (t : ℕ → G) (r : ℕ → ℝ)

def Cuts (m : ℕ) (r : ℕ → ℝ) : Prop :=
  ∀ b < m, edge b ≤ r b ∧ r b ≤ edge (b+1)

def steps (hr : Cuts m r) (i : Fin m) : Band G :=
  ⟨t i.val, height i.val, Real.exp (r i.val), Real.exp (edge (i.val+1)),
    Real.exp_pos _, Real.exp_le_exp.mpr (hr i.val i.isLt).2⟩

theorem steps_order (hr : Cuts m r) {i j : Fin m} (h : i.val < j.val) :
    (steps t r hr i).hi ≤ (steps t r hr j).lo :=
  Real.exp_le_exp.mpr ((edge_mono (show i.val + 1 ≤ j.val from h)).trans (hr _ j.isLt).1)

theorem steps_disjoint (hr : Cuts m r) : DisjointTags (steps t r hr) := by
  intro i j h _
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl (steps_order t r hr h)
  · exact Or.inr (steps_order t r hr h)

theorem steps_nonneg (hr : Cuts m r) (i : Fin m) : 0 ≤ (steps t r hr i).amp := by
  simp only [steps,height]
  positivity

theorem steps_budget (hr : Cuts m r) : budget (steps t r hr) ≤ 4 * m := by
  calc
    _ ≤ ∑ _i : Fin m, (4:ℝ) := by
      refine Finset.sum_le_sum fun i _ => (div_le_iff₀ (steps t r hr i).pos).mpr ?_
      exact (height_sq i.val).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hr i.val i.isLt).1) (by norm_num))
    _ = _ := by simp [mul_comm]

theorem steps_square (hr : Cuts m r) : sqMass (steps t r hr) ≤ 4 * m :=
  (sqMass_bounds (steps_disjoint t r hr)).2.trans (steps_budget t r hr)

theorem steps_archGamma (hr : Cuts m r) : archGamma c hc (steps t r hr) ≤ 2 * m := by
  linarith only [archGamma_le c hc (steps_nonneg t r hr) (steps_disjoint t r hr),
    steps_budget t r hr]

/-- The uniform linear bound, without discarding an empty block or dividing by its width. -/
theorem steps_contribution (D : ℝ) (hr : Cuts m r) :
    contribution c hc D (steps t r hr) ≤ costConstant D * m := by
  refine (contribution_le c hc D (steps_nonneg t r hr) (steps_disjoint t r hr)).trans ?_
  have h := mul_le_mul_of_nonneg_left (steps_budget t r hr)
    (show 0 ≤ 1 + max D 0 by linarith [le_max_right D (0:ℝ)])
  unfold costConstant
  linarith only [h]

end Dyadic
end Goldbach.Cubic.Period.Arch
end
end FileArchScalar

section FileRieszComparison
/-!
SPDX-License-Identifier: Apache-2.0

# 补段退出时保留整张比较式

有限处按固定截断计。截去的分歧等频项等并未被设为零，
使用本引理时须在误差预算中另行处理。每行的两段可有不同个数的带。
一个比较只需要在标记素数的无穷多个指数成立，允许收敛误差。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open NumberField Filter
open Goldbach.Quotient.Window (primeShare)
open scoped Classical Topology

/-- 一组低频带和一个等待平移的补段。 -/
structure Packet (G : Type) where
  size : ℕ
  extra : ℕ
  low : Fin size → Band G
  high : Fin extra → Band G

def Packet.atScale {G : Type} (a : Packet G) (x : ℝ) :=
  Family.joined a.low a.high x

/-- 共轭作用按嵌入等权计，截断和平方项系数在极限中固定。 -/
structure FormData (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] where
  cutoff : ℕ
  disc : ℝ
  conj : Gal(M/ℚ) → Gal(M/ℚ)
  invol : ∀ i, conj i * conj i = 1

namespace FormData
variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
variable (a : FormData M)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def finitePart (u : ι → Band Gal(M/ℚ)) : ℝ :=
  Family.residual (primeShare M) a.cutoff u

def energy (u : ι → Band Gal(M/ℚ)) : ℝ :=
  Arch.contribution a.conj a.invol a.disc u - a.finitePart u

theorem energy_exit (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ)) :
    Tendsto (fun x : ℝ => a.energy (Family.joined u v x)) atTop (𝓝 (a.energy u)) :=
  (Arch.contribution_exit a.conj a.invol a.disc u v).sub
    (Family.removal M a.cutoff u v)

theorem energy_powers (u : ι → Band Gal(M/ℚ)) (v : κ → Band Gal(M/ℚ))
    {p : ℕ} (hp : p.Prime) :
    Tendsto (fun j : ℕ => a.energy (Family.joined u v ((p:ℝ)^j))) atTop
      (𝓝 (a.energy u)) :=
  (a.energy_exit u v).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1:ℝ) < p))

theorem rows (f : ι → Packet Gal(M/ℚ)) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun j : ℕ => ∑ i, a.finitePart ((f i).atScale ((p:ℝ)^j))) atTop
      (𝓝 (∑ i, a.finitePart (f i).low)) :=
  tendsto_finsetSum Finset.univ fun i _ =>
    Family.removal_powers M a.cutoff (f i).low (f i).high p hp

theorem leaves (d : ι → Packet Gal(M/ℚ)) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun j : ℕ => ∑ i, a.energy ((d i).atScale ((p:ℝ)^j))) atTop
      (𝓝 (∑ i, a.energy (d i).low)) :=
  tendsto_finsetSum Finset.univ fun i _ => a.energy_powers (d i).low (d i).high hp

variable {τ : Type} [Fintype τ]

/-- 从补全的比较式取极限。三组行分别是输出、输入和摊开的叶子。
小量在右端显式保留，叶子系数只乘叶子而不乘输入。 -/
theorem sweep (f : ι → Packet Gal(M/ℚ)) (q : κ → Packet Gal(M/ℚ))
    (d : τ → Packet Gal(M/ℚ)) (Z : ℝ) {p : ℕ} (hp : p.Prime)
    {e : ℕ → ℝ} {E : ℝ} (he : Tendsto e atTop (𝓝 E))
    (h : ∃ᶠ j : ℕ in atTop,
      (∑ i, a.finitePart ((f i).atScale ((p:ℝ)^j))) ≤
      (∑ i, a.finitePart ((q i).atScale ((p:ℝ)^j))) +
        Z * (∑ i, a.energy ((d i).atScale ((p:ℝ)^j))) + e j) :
    (∑ i, a.finitePart (f i).low) ≤
      (∑ i, a.finitePart (q i).low) + Z * (∑ i, a.energy (d i).low) + E :=
  le_of_tendsto_of_tendsto_of_frequently (a.rows f hp)
    (((a.rows q hp).add ((a.leaves d hp).const_mul Z)).add he) h

/-- 当一行是目标，其余行为副产物时，移项后仅保留需要定价的差。 -/
theorem isolate (u : Packet Gal(M/ℚ)) (z : ι → Packet Gal(M/ℚ))
    (q : κ → Packet Gal(M/ℚ)) (d : τ → Packet Gal(M/ℚ)) (Z : ℝ)
    {p : ℕ} (hp : p.Prime) {e : ℕ → ℝ} {E : ℝ} (he : Tendsto e atTop (𝓝 E))
    (h : ∃ᶠ j : ℕ in atTop,
      a.finitePart (u.atScale ((p:ℝ)^j)) +
        (∑ i, a.finitePart ((z i).atScale ((p:ℝ)^j))) ≤
      (∑ i, a.finitePart ((q i).atScale ((p:ℝ)^j))) +
        Z * (∑ i, a.energy ((d i).atScale ((p:ℝ)^j))) + e j) :
    a.finitePart u.low ≤
      (∑ i, Arch.contribution a.conj a.invol a.disc (q i).low) +
      (Z * (∑ i, a.energy (d i).low) - ∑ i, a.energy (q i).low) -
      (∑ i, a.finitePart (z i).low) + E := by
  have hu : Tendsto (fun j : ℕ => a.finitePart (u.atScale ((p:ℝ)^j))) atTop
      (𝓝 (a.finitePart u.low)) := Family.removal_powers M a.cutoff u.low u.high p hp
  have ht := le_of_tendsto_of_tendsto_of_frequently (hu.add (a.rows z hp))
    (((a.rows q hp).add ((a.leaves d hp).const_mul Z)).add he) h
  have hq : (∑ i, a.energy (q i).low) =
      (∑ i, Arch.contribution a.conj a.invol a.disc (q i).low) -
      ∑ i, a.finitePart (q i).low := by
    simp only [energy,Finset.sum_sub_distrib]
  rw [hq]
  linarith only [ht]

end FormData
end Goldbach.Cubic.Period

namespace Goldbach.Cubic.Period.Grid
open NumberField Filter Goldbach.Triangle Goldbach.Triangle.Phase
open Goldbach.Triangle.Phase.Contact Goldbach.Quotient.Window Goldbach.Quotient
open Goldbach.Compositum.Continuation
open ArtinLSeries.GalIsDedekindDomainTheory.InfinitePlaceIsDedekindDomainTheory
open scoped Classical Topology

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
variable {m : ℕ} {r : ℕ → ℝ}

/-- 固定测试所需的线性常数，空尾也计作一个块。 -/
theorem arch (a : FormData M) (t : ℕ → Gal(M/ℚ)) (hr : Cut m r) :
    Arch.contribution a.conj a.invol a.disc (profile t hr) ≤
      Arch.costConstant a.disc * m :=
  Arch.Dyadic.steps_contribution a.conj a.invol t r a.disc hr

/-- 允许每张表独立选标记素数和补段。下界须对所有块数一致。 -/
def Price (a : FormData M) (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (t : ℕ → Gal(M/ℚ)) (r : ℕ → ℝ) (hr : Cut m r),
    ∃ (n : ℕ) (v : Fin n → Band Gal(M/ℚ)) (p : ℕ), p.Prime ∧
      ∃ᶠ j : ℕ in atTop, -(C*m) ≤ a.energy (Family.joined (profile t hr) v ((p:ℝ)^j))

theorem price_upper {a : FormData M} {C : ℝ} (h : Price a C) :
    Upper M a.cutoff (C + Arch.costConstant a.disc) := by
  intro m hm
  apply simple_bound_iff.mpr
  intro t r hr
  obtain ⟨_,v,p,hp,hv⟩ := h m hm t r hr
  have h₀ := ge_of_tendsto_of_frequently (a.energy_powers (profile t hr) v hp) hv
  rw [FormData.energy,FormData.finitePart] at h₀
  rw [← exact_residual a.cutoff t hr]
  linarith only [h₀,arch a t hr]

/-- 本接口仍要求算术不等式。 -/
def PriceInput : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F],
    ∃ (a : FormData F) (C : ℝ), threshold F ≤ a.cutoff ∧ 0 ≤ C ∧ Price a C

theorem price_conclusion (h : PriceInput) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  apply joint_of_upper supply
  intro F _ _ _ _
  obtain ⟨a,C,hK,hC,hB⟩ := h F
  exact ⟨a.cutoff,C + Arch.costConstant a.disc,hK,add_nonneg hC (Arch.costConstant_nonneg _),price_upper hB⟩

end Goldbach.Cubic.Period.Grid
end
end FileRieszComparison

section FileRieszDefect
/-!
SPDX-License-Identifier: Apache-2.0

# 有限多个例外素点的退出

估计只用倒数长度与单位质量一致有界，不要求接触系数在不同起始层相同。
幂次从零开始以包括等频，也不必事先统一截断。对每个倍率都把低段读数
从同一次试验中扣去，因此层权可以随试验变化。
-/

noncomputable section
namespace Goldbach.Cubic.Period
open Filter
open scoped Classical Topology

variable {G : Type}

/-- 每个系数已包括两个振幅。实参数可记录当前的试验。 -/
structure Site (G : Type) where
  base : ℝ
  gt : 1 < base
  cap : ℝ
  cap_nonneg : 0 ≤ cap
  entry : ℝ → ℕ → Band G → Band G → ℝ
  bound : ∀ x j u v,
    |entry x j u v| ≤ cap * |u.amp * v.amp| *
      contact u.lo u.hi (base^j*v.lo) (base^j*v.hi)

namespace Site

variable (s : Site G)

def pair (x : ℝ) (u v : Band G) := ∑' j, s.entry x j u v

theorem base_pos : 0 < s.base := zero_lt_one.trans s.gt

/-- 任一共同下端控制交长。 -/
theorem major (x : ℝ) (j : ℕ) (u v : Band G) {b : ℝ}
    (hb : 0 < b) (hl : b ≤ max u.lo (s.base^j*v.lo)) :
    ‖s.entry x j u v‖ ≤ s.cap * |u.amp * v.amp| / b := by
  rw [Real.norm_eq_abs,div_eq_mul_inv]
  refine (s.bound x j u v).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg s.cap_nonneg (abs_nonneg _)))
  unfold contact
  split
  · rename_i h
    have ht : 0 < min u.hi (s.base^j*v.hi) := (hb.trans_le hl).trans h
    exact (sub_le_self _ (inv_nonneg.mpr ht.le)).trans ((inv_le_inv₀ (hb.trans_le hl) hb).mpr hl)
  · exact inv_nonneg.mpr hb.le

/-- 对幂次使用固定的几何级数。 -/
theorem geometric (x : ℝ) (j : ℕ) (u v : Band G) {b : ℝ}
    (hb : 0 < b) (hl : b ≤ v.lo) :
    ‖s.entry x j u v‖ ≤ (s.cap * |u.amp * v.amp| / b) * (s.base⁻¹)^j := by
  have hj := pow_pos s.base_pos j
  refine (s.major x j u v (mul_pos hj hb)
    ((mul_le_mul_of_nonneg_left hl hj.le).trans (le_max_right _ _))).trans_eq ?_
  rw [inv_pow,div_eq_mul_inv,mul_inv_rev]
  simp only [div_eq_mul_inv,mul_assoc]

theorem summable (x : ℝ) (u v : Band G) : Summable (fun j => s.entry x j u v) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (inv_nonneg.mpr s.base_pos.le) (inv_lt_one_of_one_lt₀ s.gt)).mul_left
      (s.cap * |u.amp * v.amp| / v.lo)) fun j => ?_
  exact s.geometric x j u v v.pos le_rfl

/-- 一个入口推远即可。可能的相对幂次允许随倍率增长。 -/
theorem pair_exit (u v : ℝ → Band G) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ x : ℝ in atTop, (u x).amp = c ∧ (v x).amp = d ∧
      b ≤ (v x).lo ∧ a*x ≤ max (u x).lo (v x).lo) :
    Tendsto (fun x => s.pair x (u x) (v x)) atTop (𝓝 0) := by
  have hsum := (summable_geometric_of_lt_one (inv_nonneg.mpr s.base_pos.le)
    (inv_lt_one_of_one_lt₀ s.gt)).mul_left (s.cap * |c*d| / b)
  suffices h' : Tendsto (fun x => ∑' j, s.entry x j (u x) (v x)) atTop
      (𝓝 (∑' _j : ℕ, (0:ℝ))) by simpa only [pair,tsum_zero] using h'
  refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
  · intro j
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun x : ℝ => (s.cap * |c*d| / a) / x) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop _
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hx hp
    have hj : (v x).lo ≤ s.base^j * (v x).lo :=
      le_mul_of_one_le_left (v x).pos.le (one_le_pow₀ s.gt.le)
    have hr := s.major x j (u x) (v x) (mul_pos ha hp)
      (hx.2.2.2.trans (max_le_max le_rfl hj))
    rwa [hx.1,hx.2.1,div_mul_eq_div_div] at hr
  · filter_upwards [h] with x hx j
    have hg := s.geometric x j (u x) (v x) hb hx.2.2.1
    rwa [hx.1,hx.2.1] at hg

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def tally (x : ℝ) (u : ι → Band G) (v : κ → Band G) : ℝ :=
  ∑ i, ∑ j, s.pair x (u i) (v j)

theorem tally_exit (u : ℝ → ι → Band G) (v : ℝ → κ → Band G)
    (h : ∀ i j, Tendsto (fun x => s.pair x (u x i) (v x j)) atTop (𝓝 0)) :
    Tendsto (fun x => s.tally x (u x) (v x)) atTop (𝓝 0) := by
  simpa only [tally,Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => h i j)

omit [Fintype ι] in
theorem pushed (u : ι → Band G) (i : ι) {x : ℝ} (hx : 1 ≤ x) :
    (Family.shifted u x i).amp = (u i).amp ∧ (u i).lo ≤ (Family.shifted u x i).lo ∧
      (Family.shifted u x i).lo = (u i).lo*x := by
  have hp := zero_lt_one.trans_le hx
  unfold Family.shifted
  rw [dif_pos hp]
  exact ⟨rfl,le_mul_of_one_le_right (u i).pos.le hx,rfl⟩

theorem high (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun x => s.tally x (Family.shifted u x) v) atTop (𝓝 0) := by
  apply s.tally_exit (fun x => Family.shifted u x) (fun _ => v)
  intro i j
  refine s.pair_exit _ _ (c := (u i).amp) (d := (v j).amp) (u i).pos (v j).pos ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  obtain ⟨ha,_,hl⟩ := pushed u i hx
  exact ⟨ha,rfl,le_rfl,hl.symm.le.trans (le_max_left _ _)⟩

theorem low (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun x => s.tally x u (Family.shifted v x)) atTop (𝓝 0) := by
  apply s.tally_exit (fun _ => u) (fun x => Family.shifted v x)
  intro i j
  refine s.pair_exit _ _ (c := (u i).amp) (d := (v j).amp) (v j).pos (v j).pos ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  obtain ⟨ha,hb,hl⟩ := pushed v j hx
  exact ⟨rfl,ha,hb,hl.symm.le.trans (le_max_right _ _)⟩

theorem both (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun x => s.tally x (Family.shifted u x) (Family.shifted v x)) atTop (𝓝 0) := by
  apply s.tally_exit (fun x => Family.shifted u x) (fun x => Family.shifted v x)
  intro i j
  refine s.pair_exit _ _ (c := (u i).amp) (d := (v j).amp) (v j).pos (v j).pos ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  obtain ⟨ha,hb,hl⟩ := pushed v j hx
  exact ⟨(pushed u i hx).1,ha,hb,hl.symm.le.trans (le_max_right _ _)⟩

def bill (x : ℝ) (u : ι → Band G) := s.tally x u u

/-- 即使低段自身不收敛，同一读数的差仍趋零。 -/
theorem difference (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun x => s.bill x (Family.joined u v x) - s.bill x u) atTop (𝓝 0) := by
  have h := ((s.low u v).add (s.high v u)).add (s.both v v)
  rw [zero_add,zero_add] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [bill,tally,Family.joined,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_add_distrib]
  ring

variable {σ : Type} [Fintype σ]

def late (f : σ → Site G) (x : ℝ) (u : ι → Band G) := ∑ k, (f k).bill x u

theorem correction (f : σ → Site G) (u : ι → Band G) (v : κ → Band G) :
    Tendsto (fun x => late f x (Family.joined u v x) - late f x u) atTop (𝓝 0) := by
  simpa only [late,← Finset.sum_sub_distrib,Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun k _ => (f k).difference u v)

end Site
end Goldbach.Cubic.Period
end
end FileRieszDefect
