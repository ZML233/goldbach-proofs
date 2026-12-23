import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S32Isogeny
import Conjectures.PaperProblems.SerreTorsionUniform.S33RootsOfUnity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Functions/Fricke.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Matrix Real PeriodPair Function.Periodic
open ProfiniteInt (cyclotomic)
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

def WeierstrassCurve.IsTorsionBasis {N : ℕ} {A : Type*} [AddCommGroup A]
    (e : (Fin 2 → ZMod N) →+ A) : Prop :=
  Function.Injective e ∧ ∀ T, N • T = 0 → T ∈ e.range

theorem AddMonoidHom.eq_or_eq_neg {A B : Type*} [AddGroup A] [AddCommGroup B] {f g : A →+ B}
    (sign : ∀ a, f a = g a ∨ f a = -g a) : (∀ a, f a = g a) ∨ ∀ a, f a = -g a := by
  have cover : ((⊤ : AddSubgroup A) : Set A) ⊆ f.eqLocus g ∪ f.eqLocus (-g) := fun a _ => sign a
  exact (AddSubgroupClass.subset_union.1 cover).imp (fun h _ => h trivial) fun h _ => h trivial

theorem HasSum.comp_of_intCast_eq {N : ℕ} [NeZero N] {f : ℤ → ℂ} {s : ℂ} {t : ZMod N}
    (h : HasSum (fun n : ℤ => if n = t then f n else 0) s) (v : ℤ) (hv : v = t) :
    HasSum (fun j : ℤ => f (v + N * j)) s := by
  subst hv
  rw [← (Equiv.addLeft v).hasSum_iff] at h
  simpa [Function.comp_def, ZMod.intCast_zmod_eq_zero_iff_dvd, hasSum_ite_dvd_iff, NeZero.ne]
    using h

namespace Modular

noncomputable def torsionValue (N : ℕ) (a : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  ℘[periodPair τ] (latticePoint τ (fun i => (a i).val) / N) / (2 * π) ^ 2

@[simp] theorem torsionValue_zero {N : ℕ} (τ : ℍ) : torsionValue N 0 τ = 0 := by simp [torsionValue]

variable {N : ℕ} [NeZero N] {a b : Fin 2 → ZMod N} {v : Fin 2 → ℤ} {τ : ℍ} {M M' : MatMod N}

theorem latticePoint_div_mem_iff :
    latticePoint τ v / N ∈ (periodPair τ).lattice ↔ (Int.cast ∘ v : Fin 2 → ZMod N) = 0 := by
  simp only [mem_periodPair_lattice, eq_div_iff (NeZero.ne (N : ℂ)), ← nsmul_eq_mul', ← map_nsmul,
    (latticePoint_injective τ).eq_iff]
  simp [funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Dvd.dvd, Classical.skolem,
    eq_comm (b := v _), -Fin.forall_fin_two]

theorem torsionValue_intCast (v : Fin 2 → ℤ) (τ : ℍ) : torsionValue N (Int.cast ∘ v) τ =
    ℘[periodPair τ] (latticePoint τ v / N) / (2 * π) ^ 2 := by
  rw [torsionValue, weierstrassP_eq_of_sub_mem]
  rw [← sub_div, ← map_sub, latticePoint_div_mem_iff]
  ext
  simp

theorem torsionValue_smul (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) (τ : ℍ) :
    torsionValue N (reduce N g *ᵥ a) (g • τ) = denom g τ ^ 2 * torsionValue N a τ := by

  have homothety (v) : latticePoint τ v = denom g τ * latticePoint (g • τ) (g *ᵥ v) := by
    rw [ModularGroup.denom_apply, (isIsogeny_coe_iff.2 rfl).denom_mul_latticePoint,
      mulVec_mulVec, adjugate_mul, g.det_coe, one_smul, one_mulVec]
  have onto (z) : denom g τ * z ∈ (periodPair τ).lattice ↔ z ∈ (periodPair (g • τ)).lattice := by
    simp only [mem_periodPair_lattice, homothety, mul_right_inj' (denom_ne_zero g τ)]
    exact ((MulAction.surjective g).exists (p := (latticePoint _ · = z))).symm
  obtain ⟨v, rfl⟩ : ∃ v : Fin 2 → ℤ, Int.cast ∘ v = a := ZMod.intCast_surjective.comp_left a
  rw [reduce_mulVec, torsionValue_intCast, torsionValue_intCast, homothety, mul_div_assoc,
    weierstrassP_mul (denom_ne_zero g τ) onto]
  field [denom_ne_zero g τ]

section Abscissae

open WeierstrassCurve Affine.Point Classical

theorem exists_isTorsionBasis {W : WeierstrassCurve ℂ} [W.IsElliptic] {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W) (N : ℕ) [NeZero N] :
    ∃ e : (Fin 2 → ZMod N) →+ W.toAffine.Point, IsTorsionBasis e ∧
      ∀ a ≠ 0, ∃ y hxy, e a = .some (torsionValue N a τ / C.u.1 ^ 2 - W.b₂ / 12) y hxy := by

  obtain ⟨φ, onto, ker, abscissa⟩ := exists_uniformisation hC
  let r := (Int.castAddHom (ZMod N)).compLeft (Fin 2)
  have r_onto : Function.Surjective r := ZMod.intCast_surjective.comp_left
  have zero_iff (v) : φ (latticePoint τ v / N) = 0 ↔ r v = 0 :=
    (ker _).trans latticePoint_div_mem_iff
  let e := r.liftOfSurjective r_onto ⟨.mk' (fun v => φ (latticePoint τ v / N))
    (by simp only [map_add, add_div, implies_true]), fun v => (zero_iff v).2⟩
  have e_eq (v) : e (r v) = φ (latticePoint τ v / N) := r.liftOfRightInverse_comp_apply ..
  refine ⟨e, ⟨?injective, fun T torsion => ?onto⟩, r_onto.forall.2 fun v hv => ?abscissa⟩
  case injective =>
    simp only [injective_iff_map_eq_zero', r_onto.forall, e_eq, zero_iff, forall_const]
  case onto =>
    obtain ⟨w, rfl⟩ := onto T
    obtain ⟨v, rfl⟩ : ∃ v, latticePoint τ v / N = w := by
      simpa only [← map_nsmul, ker, mem_periodPair_lattice, div_eq_iff (NeZero.ne (N : ℂ)),
        nsmul_eq_mul'] using torsion
    exact ⟨r v, e_eq v⟩
  case abscissa =>
    rw [e_eq, show r v = Int.cast ∘ v from rfl, torsionValue_intCast, div_div, ← mul_pow]
    exact abscissa _ (latticePoint_div_mem_iff.not.2 hv)

theorem torsionValue_eq_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    torsionValue N a τ = torsionValue N b τ ↔ a = b ∨ a = -b := by

  obtain ⟨e, ⟨injective, -⟩, abscissa⟩ := exists_isTorsionBasis (one_smul _ (weierstrassCurve τ)) N
  choose y hy point using abscissa
  simp only [← injective.eq_iff, map_neg, point a ha, point b hb, ← X_eq_iff]
  simp

end Abscissae

omit [NeZero N] in

theorem eq_or_eq_neg_of_mulVec (zero_iff : ∀ a, M *ᵥ a = 0 ↔ M' *ᵥ a = 0)
    (h : ∀ a, M *ᵥ a ≠ 0 → M' *ᵥ a ≠ 0 → M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a)) :
    M = M' ∨ M = -M' := by
  have sign (a) : M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a) := by
    by_cases zero : M *ᵥ a = 0
    · simp [zero, (zero_iff a).1 zero]
    · exact h a zero ((zero_iff a).not.1 zero)
  simp only [ext_iff_mulVec, neg_mulVec]
  exact AddMonoidHom.eq_or_eq_neg (f := M.mulVecLin.toAddMonoidHom)
    (g := M'.mulVecLin.toAddMonoidHom) sign

noncomputable def rowSum (z : ℂ) : ℂ := (∑' n : ℤ, 1 / (z + n) ^ 2) / (2 * π) ^ 2

theorem summable_row (z : ℂ) : Summable fun n : ℤ => 1 / (z + n) ^ 2 := by
  simpa using EisensteinSeries.linear_right_summable z 1 le_rfl

theorem rowSum_neg (z : ℂ) : rowSum (-z) = rowSum z := by
  rw [rowSum, ← tsum_comp_neg]
  simp only [Int.cast_neg, ← neg_add, neg_sq, rowSum]

theorem hasSum_rowSum_weierstrassP (τ : ℍ) (z : ℂ) :
    HasSum (fun m : ℤ => rowSum (z + m * τ) - rowSum (m * τ))
      (℘[periodPair τ] z / (2 * π) ^ 2) := by

  have double : HasSum (fun x : ℤ × ℤ => 1 / (z + x.1 * τ + x.2) ^ 2 - 1 / (x.1 * τ + x.2 : ℂ) ^ 2)
      (℘[periodPair τ] (-z)) := by
    let e := (periodPair τ).latticeEquivProd.symm.toEquiv
    refine (e.hasSum_iff.2 ((periodPair τ).hasSum_weierstrassP (-z))).congr_fun fun x => ?_
    simp [e, coe_latticeEquivProd_symm]
    ring
  have rows := double.prod_fiberwise fun m =>
    (summable_row (z + m * τ)).hasSum.sub (summable_row (m * τ)).hasSum
  simpa only [rowSum, sub_div, weierstrassP_neg] using rows.div_const ((2 * π : ℂ) ^ 2)

theorem hasSum_rowSum (t : ℤ) (r : ℕ+) (τ : ℍ) :
    HasSum (fun k : ℕ+ => -k * stdAddChar (t * k : ZMod N) * qParam N τ ^ (r * k : ℕ))
      (rowSum ((t + r * τ) / N)) := by

  let z : ℍ := ⟨(t + r * τ) / N, by simp [τ.im_pos, NeZero.pos]⟩
  have upper : HasSum (fun k : ℕ+ => -(k * qParam 1 z ^ (k : ℕ))) (rowSum z) := by
    rw [rowSum, EisensteinSeries.qExpansion_identity_pnat (k := 1) le_rfl z]
    simpa [qParam, mul_pow, neg_div] using (summable_pnat_iff_summable_nat.2
      (hasSum_coe_mul_geometric_of_norm_lt_one (norm_qParam_lt_one 1 z)).summable).hasSum.neg
  have power (k : ℕ) : qParam 1 z ^ k = stdAddChar (t * k : ZMod N) * qParam N τ ^ (r * k) := by
    rw [← Int.cast_natCast (R := ZMod N), ← Int.cast_mul, ZMod.stdAddChar_coe]
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, z]
    push_cast
    ring_nf
  simpa only [power, mul_assoc, neg_mul] using upper

theorem rowSum_val_div (t : ZMod N) : rowSum (t.val / N) =
    ∑ k : ZMod N, N / 2 * (bernoulliFun 2 (k.val / N) : ℂ) * stdAddChar (-(t * k)) := by

  have bernoulli (k : ZMod N) :
      HasSum (fun n : ℤ => N / (2 * π * n) ^ 2 * stdAddChar (n * k : ZMod N))
        (N / 2 * (bernoulliFun 2 (k.val / N) : ℂ)) := by
    have series := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun le_rfl (x := k.val / N)
      ⟨by positivity, div_le_one_of_le₀ (mod_cast k.val_lt.le) N.cast_nonneg⟩
    have character (n : ℤ) : fourier n (ZMod.toAddCircle k) = stdAddChar (n * k : ZMod N) := by
      rw [fourier_apply, ← map_zsmul, zsmul_eq_mul]
      rfl
    simp only [← ZMod.toAddCircle_apply, character, mul_pow, Complex.I_sq] at series
    convert series.mul_left (N / (2 * π) ^ 2 : ℂ) using 1
    · exact funext fun n => by ring
    · simp [field, -bernoulliFun_two]

  have orthogonal (n : ℤ) : ∑ k, stdAddChar (n * k : ZMod N) * stdAddChar (-(t * k)) =
      if n = t then (N : ℂ) else 0 := by
    simp only [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, mul_comm (n - t),
      sum_stdAddChar, sub_eq_zero]
  have transform : HasSum (fun n : ℤ => if n = t then N / (2 * π * n : ℂ) ^ 2 * N else 0)
      (∑ k : ZMod N, N / 2 * (bernoulliFun 2 (k.val / N) : ℂ) * stdAddChar (-(t * k))) := by
    simpa only [mul_assoc _ (stdAddChar _), ← Finset.mul_sum, orthogonal, mul_ite, mul_zero] using
      hasSum_sum (s := .univ) fun k _ => (bernoulli k).mul_right (stdAddChar (-(t * k)))
  rw [← (transform.comp_of_intCast_eq t.val (by simp)).tsum_eq, rowSum, ← tsum_div_const]
  exact tsum_congr fun j => by push_cast; field [NeZero.ne (N : ℂ)]

noncomputable def twistedSigma (t b : ZMod N) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, if x.1 = b then -x.2 * stdAddChar (t * x.2 : ZMod N) else 0

theorem exists_hasSum_twistedSigma (t : ℤ) (b : ZMod N) (τ : ℍ) : ∃ s,
    HasSum (fun r : ℕ+ => if r = b then rowSum ((t + r * τ) / N) else 0) s ∧
    HasSum (fun n : ℕ+ => twistedSigma t b n * qParam N τ ^ (n : ℕ)) s := by

  let term (x : ℕ+ × ℕ+) :=
    if x.1 = b then -x.2 * stdAddChar (t * x.2 : ZMod N) * qParam N τ ^ (x.1 * x.2 : ℕ) else 0
  obtain ⟨s, double⟩ : Summable term :=
    (summable_prod_mul_pow 1 ((norm_norm _).trans_lt (norm_qParam_lt_one N τ))).of_norm_bounded
      fun x => by by_cases h : x.1 = b <;> simp [term, h]
  refine ⟨s, double.prod_fiberwise fun r => ?_,
    (sigmaAntidiagonalEquivProd.hasSum_iff.2 double).sigma fun n => ?_⟩
  ·
    by_cases h : r = b <;> simp only [term, h, reduceIte, hasSum_rowSum, hasSum_zero]
  ·
    rw [twistedSigma, Finset.sum_mul, ← Finset.sum_coe_sort]
    convert hasSum_fintype _ with x
    simp [term, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
      (Nat.mem_divisorsAntidiagonal.1 x.2).1]

noncomputable def eisensteinCoeff (a : Fin 2 → ZMod N) (n : ℕ) : ℂ :=
  if n = 0 then (if a 1 = 0 then rowSum ((a 0).val / N) else 0)
  else twistedSigma (a 0) (-a 1) n + twistedSigma (-a 0) (a 1) n

theorem exists_hasSum_eisensteinCoeff (a : Fin 2 → ZMod N) (τ : ℍ) : ∃ s,
    HasSum (fun m : ℤ => rowSum (latticePoint τ (fun i => (a i).val) / N + m * τ)) s ∧
    HasSum (fun n : ℕ => eisensteinCoeff a n * qParam N τ ^ n) s := by

  let row (r : ℤ) := if r = -a 1 then rowSum (((a 0).val + r * τ) / N) else 0
  obtain ⟨s, above, powers⟩ := exists_hasSum_twistedSigma (a 0).val (-a 1) τ
  obtain ⟨s', below, powers'⟩ := exists_hasSum_twistedSigma (-(a 0).val) (a 1) τ
  replace above : HasSum (fun r : ℕ+ => row r) s := by simpa [row] using above
  replace below : HasSum (fun r : ℕ+ => row (-r)) s' := below.congr_fun fun r => by
    rw [← rowSum_neg]
    simp [row, ← neg_div, add_comm]
  have rows : HasSum row (s + row 0 + s') := .of_add_one_of_neg_add_one
    (hasSum_pnat_iff_hasSum_succ (f := (row ·)).1 above)
    (hasSum_pnat_iff_hasSum_succ (f := (row <| -·)).1 below)
  refine ⟨s + row 0 + s', ?_, ?_⟩
  ·
    convert rows.comp_of_intCast_eq (-(a 1).val) (by simp) using 3
    push_cast [latticePoint_apply]
    field [NeZero.ne (N : ℂ)]
  ·
    have constant : row 0 = eisensteinCoeff a 0 * qParam N τ ^ 0 := by
      simp [eisensteinCoeff, row, -ZMod.natCast_val]
    rw [add_right_comm, constant]
    exact hasSum_pnat_iff.1 (by simpa [eisensteinCoeff, add_mul] using powers.add powers')

theorem hasQExpansion_torsionValue (a : Fin 2 → ZMod N) : HasQExpansion N (torsionValue N a)
    (.ofPowerSeries ℤ ℂ (.mk (eisensteinCoeff a - eisensteinCoeff (N := N) 0))) := by
  refine hasQExpansion_ofPowerSeries_iff.2 fun τ => ?_
  obtain ⟨s, rows, powers⟩ := exists_hasSum_eisensteinCoeff a τ
  obtain ⟨s₀, rows₀, powers₀⟩ := exists_hasSum_eisensteinCoeff (N := N) 0 τ
  have value : torsionValue N a τ = s - s₀ :=
    (hasSum_rowSum_weierstrassP τ _).unique (rows.sub (by simpa using rows₀))
  simpa [value, sub_mul] using powers.sub powers₀

theorem mul_eisensteinCoeff_mem_cyclotomicIntegers (a : Fin 2 → ZMod N) (n : ℕ) :
    (6 * N) ^ 2 * eisensteinCoeff a n ∈ cyclotomicIntegers N := by
  set R := cyclotomicIntegers N
  unfold eisensteinCoeff
  split_ifs
  ·
    have integer (k : ZMod N) : (6 * N) ^ 2 * (N / 2 * (bernoulliFun 2 (k.val / N) : ℂ)) =
        (3 * N * (6 * k.val ^ 2 - 6 * k.val * N + N ^ 2) : ℤ) := by
      push_cast [bernoulliFun_two]
      field [NeZero.ne (N : ℂ)]
    rw [rowSum_val_div, Finset.mul_sum]
    refine sum_mem fun k _ => ?_
    rw [← mul_assoc, integer]
    exact mul_mem (intCast_mem R _) (stdAddChar_mem_cyclotomicIntegers _)
  · simp
  ·
    have mem (t b : ZMod N) : twistedSigma t b n ∈ R :=
      sum_mem (by simp [ite_mem, mul_mem, R, stdAddChar_mem_cyclotomicIntegers])
    exact mul_mem (mod_cast natCast_mem R ((6 * N) ^ 2)) (add_mem (mem _ _) (mem _ _))

variable (N) in

noncomputable abbrev cyclotomicMatrix (σ : ℂ ≃+* ℂ) : MatMod N :=
  !![(cyclotomic σ).reduce N, 0; 0, 1]

theorem map_eisensteinCoeff (σ : ℂ ≃+* ℂ) (a : Fin 2 → ZMod N) (n : ℕ) :
    σ (eisensteinCoeff a n) = eisensteinCoeff (cyclotomicMatrix N σ *ᵥ a) n := by

  let s := (cyclotomic σ).reduce N
  have real_row (t : ZMod N) : σ (rowSum (t.val / N)) = rowSum ((s * t).val / N) := by
    simp [rowSum_val_div, bernoulliFun_two, map_stdAddChar, mul_assoc, map_ofNat, s,
      -ZMod.natCast_val]
  have divisor_sum (t b) : σ (twistedSigma t b n) = twistedSigma (s * t) b n := by
    simp [twistedSigma, apply_ite σ, map_stdAddChar, mul_assoc, s]

  simp [eisensteinCoeff, apply_ite σ, real_row, divisor_sum, s, vecHead, vecTail,
    -ZMod.natCast_val]

end Modular
