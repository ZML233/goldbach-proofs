import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part80
import Conjectures.Bsd.LfunctionRational.Part88
import Conjectures.Bsd.LfunctionRational.Part89
import Conjectures.Bsd.LfunctionRational.Part90
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Complex

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Sew -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Sew
open UpperHalfPlane MatrixGroups CongruenceSubgroup ModularForm Classic
open OAI.NumberTheory.Transcendence.MixedTate.Modular OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve



variable {t L : ℕ} [NeZero t]

open Matrix in
private lemma shift_matrix (dvd : t^2 ∣ L)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) (x : ℤ) :
    ∃ δ ∈ Gamma0 L, (δ 0 0 : ZMod t) = γ 0 0 ∧
      Umat (x / t) * qsl γ = qsl δ * Umat ((x * γ 1 1 ^ 2 : ℤ) / t) := by
  obtain ⟨z,hz⟩ := gamma0_dvd (gamma0_le dvd hγ)
  rw [Nat.cast_pow] at hz
  have det := γ.property
  rw [det_fin_two,hz] at det
  let D := γ 1 1
  obtain ⟨δ,hδ,e⟩ := factor_qsl (γ 0 0 + t*z*x)
    (γ 0 1 - x*D*z*(t*γ 0 1+x*D))
    (γ 1 0) (D - z*t*x*D^2)
    (show (Umat (x / t) * qsl γ).det.val = (Umat ((x * D^2 : ℤ) / t)).det.val by
      rw [det_mul_qsl,det_U,det_U])
    (by
      unfold D
      apply_fun (Int.cast (R := ℚ)) at det
      rw [Units.val_mul,val_U,val_qsl,val_U,mul_fin_two,mul_fin_two,hz]
      push_cast at *
      have tn : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      apply congr_two
      case hb =>
        linear_combination (norm := (field_simp; ring))
          - (x : ℚ) * (γ 1 1 : ℚ) / t * det
      all_goals simp <;> field_simp <;> ring)
  refine ⟨δ,Gamma0_mem.mpr ?_, ?_, hδ⟩ <;> rw [e] <;> simp [Gamma0_mem.mp hγ]

open SlashAction

private def quilt (f : ZMod t → ℍ → ℂ) : ℍ → ℂ :=
  (t : ℂ)⁻¹ • ∑ j, ∑ x : ZMod t, (ZMod.stdAddChar) (x * -j) • (f j ∣[(2:ℤ)] Umat (x.val / t))

private lemma shift_score (dvd : t^2 ∣ L)
    (f : ZMod t → ℍ → ℂ) (a : ZMod t → ℕ → ℂ) (score : ∀ j, Classic.Score (f j) (a j))
    (slash : ∀ δ ∈ Gamma0 L, ∀ j, f j ∣[(2:ℤ)] δ = f (δ 0 0 ^ 2 * j))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) (j x : ZMod t) :
    Classic.Score ((ZMod.stdAddChar) (x * -j) • ((f j ∣[(2:ℤ)] Umat (x.val / t)) ∣[(2:ℤ)] γ))
      (fun n ↦ a (γ 0 0 ^ 2 * j) n * (ZMod.stdAddChar) (x * ((γ 1 1 : ZMod t) ^ 2 * (n : ZMod t) - j))) := by
  obtain ⟨δ,hδ,r,h⟩ := shift_matrix dvd hγ x.val
  rw [Int.cast_natCast] at h
  rw [← slash_qsl, ← slash_mul,h,slash_mul,slash_qsl,slash _ hδ,r]
  convert ((score _).shift _).smul _ using 1
  ext n
  rw [Pi.smul_apply,smul_eq_mul,mul_sub,sub_eq_add_neg,← mul_neg,AddChar.map_add_eq_mul]
  rw [show x * ((γ 1 1 : ZMod t) ^ 2 * n) =
    n • ((x.val * γ 1 1 ^ 2 : ℤ) : ZMod t) by simp; ring]
  rw [AddChar.map_nsmul_eq_pow,ZMod.stdAddChar_coe,mul_div_assoc]
  push_cast
  ring

private lemma quilt_score (dvd : t^2 ∣ L)
    (f : ZMod t → ℍ → ℂ) (a : ZMod t → ℕ → ℂ) (score : ∀ j, Classic.Score (f j) (a j))
    (slash : ∀ δ ∈ Gamma0 L, ∀ j, f j ∣[(2:ℤ)] δ = f (δ 0 0 ^ 2 * j))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) :
    Classic.Score (quilt f ∣[(2:ℤ)] γ) (fun n ↦ a n n) := by
  simp only [quilt,SL_smul_slash,sum_slash]
  convert (Classic.Score.sum (fun j ↦ Classic.Score.sum (shift_score dvd f a score slash hγ j) _) _).smul _ using 1
  ext n
  simp only [Pi.smul_apply,Finset.sum_apply,← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),sub_eq_zero,
    ZMod.card,apply_ite Nat.cast,Nat.cast_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,smul_eq_mul]
  rw [← mul_assoc (_ ^ 2),← mul_pow,
    gamma0_ad (gamma0_le (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) dvd) hγ),
    one_pow,one_mul,mul_comm _ (t : ℂ),
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne _))]

private lemma quilt_form (dvd : t^2 ∣ L)
    (f : ZMod t → ℍ → ℂ) (a : ZMod t → ℕ → ℂ) (tune : ∀ j, InTune (f j))
    (score : ∀ j, Classic.Score (f j) (a j))
    (slash : ∀ δ ∈ Gamma0 L, ∀ j, f j ∣[(2:ℤ)] δ = f (δ 0 0 ^ 2 * j)) :
    ∃ F : ModularForm (Gamma0 L) 2, ∀ n, (qExpansion 1 F).coeff n = a n n := by
  have qt : InTune (quilt f) :=
    InTune.space.smul_mem _ (InTune.space.sum_mem fun j _ ↦
      InTune.space.sum_mem fun _ _ ↦ ((tune j).slash _).smul _)
  have h := quilt_score dvd f a score slash (Gamma0 L).one_mem
  rw [slash_one] at h
  have inv : InvAt 2 (Gamma0 L) (quilt f) :=
    fun _ hγ ↦ (quilt_score dvd f a score slash hγ).unique_form h
  let q : Tone := ⟨_,qt⟩
  exact ⟨bundle inv qt.holo qt.bdd,congrFun (Tone.unique_notes (f := q) h)⟩

variable {m : ℕ} [NeZero m]

private def bigger (hm : m ∣ L) (f : ModularForm (Gamma1 m) 1) :
    ModularForm (Gamma1 L) 1 :=
  bundle ((fixed f).mono (gamma1_le hm)) f.holo' (bounded f)

lemma sew [NeZero L] (hm : m ∣ L) (dvd : t^2 ∣ L)
    (f : ModularForm (Gamma1 m) 1) (g : ZMod t → ModularForm (Gamma1 t) 1)
    (slash : ∀ δ ∈ Gamma0 L, ∀ j, (⇑f * ⇑(g j)) ∣[(2:ℤ)] δ = ⇑f * ⇑(g (δ 0 0 ^ 2 * j))) :
    ∃ F : ModularForm (Gamma0 L) 2, ∀ n, (qExpansion 1 F).coeff n =
      (qExpansion 1 f * qExpansion 1 (g n)).coeff n := by
  have td : t ∣ L := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) dvd
  let h (j) : ModularForm (Gamma1 L) 2 :=
    (bigger hm f).mul (bigger td (g j))
  refine quilt_form dvd (fun j ↦ h j)
    (fun j n ↦ (qExpansion 1 f * qExpansion 1 (g j)).coeff n)
    (fun j ↦ ⟨(h j).holo',bounded (h j),L,inferInstance,
      (fixed (h j)).mono (gamma_le_gamma1 _)⟩) ?_ slash
  intro j
  rw [← UpperHalfPlane.qExpansion_mul
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_period _))
    (ModularFormClass.analyticAt_cuspFunction_zero (g j) one_pos (one_period _))]
  exact hasSum_qExpansion (f := ⇑(h j)) one_pos (by simpa [Period] using period_of_gamma1 (fixed (h j)))
    (h j).holo' (bounded (h j)).infty
end Sew
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Raise -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North UpperHalfPlane CongruenceSubgroup Classic Filter

namespace Raise
open ModularForm OAI.NumberTheory.Transcendence.MixedTate.Modular MatrixGroups PadicInt

variable {r m L : ℕ}


private lemma slash_minus (f : ℍ → ℂ) (δ : SL(2, ℤ)) :
    f ∣[(2:ℤ)] (-δ) = f ∣[(2:ℤ)] δ := by
  rw [SL_slash_def,SL_slash_def]
  simp [denom, ← neg_add,-neg_add_rev]

private lemma norm_spool (x) : ‖(algebraMap ℤ_[trio] (QL trio)) x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[trio],norm_algebraMap,norm_one,mul_one]
  rfl

private def lift (j : ZMod (trio.val ^ r)) :=
  toZModPow r (uh j.val)

private lemma close {x y : ℤ_[trio]} :
    toZModPow r x = toZModPow r y ↔ dist x y ≤ ((trio : ℝ)⁻¹) ^ r := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,
    ← norm_le_pow_iff_mem_span_pow,zpow_neg,zpow_natCast,inv_pow,dist_eq_norm]

private lemma lift_at (x : ℤ_[trio]) :
    lift (toZModPow r x) = toZModPow r (uh x) := by
  rw [lift,close]
  apply (uh_lipschitz ..).trans
  rw [← close,map_natCast,ZMod.natCast_zmod_val]

private lemma lift_sq (j : ZMod (trio.val ^ r)) {a : ℤ} (ha : (a : ZMod trio) = 1) :
    lift (r := r) (a ^ 2 * j) = a * lift j := by
  have rep : toZModPow (p := trio) r ((a : ℤ_[trio]) ^ 2 * j.val) = a ^ 2 * j := by simp
  rw [← rep,lift_at,map_mul,map_pow,uh_sq,map_intCast,ha,map_one,Int.cast_one,one_mul,
      map_mul,map_intCast]
  rfl

private lemma dolly (hm : trio.val ∣ m) (md : m ∣ L) (td : trio.val ^ r ∣ L)
    {f : ℍ → ℂ} (hf : Doffs f m)
    (g : ZMod (trio.val ^ r) → ℍ → ℂ)
    (hg : ∀ a, ∀ δ ∈ Gamma0 (trio.val ^ r), (g a) ∣[(1:ℤ)] δ = g (δ 0 0 * a))
    (δ) (hδ : δ ∈ Gamma0 L) (j : ZMod (trio.val ^ r)) :
    (f * g (lift j)) ∣[(2:ℤ)] δ = f * g (lift (r := r) (δ 0 0 ^ 2 * j)) := by
  have ad := gamma0_ad (gamma0_le (hm.trans md) hδ)
  wlog ha : (δ 0 0 : ZMod trio) = 1 generalizing δ
  · have a := (tiny_units _ (left_ne_zero_of_mul_eq_one ad)).resolve_left ha
    have h : -δ ∈ Gamma0 L := Gamma0_mem.mpr (by simp [Gamma0_mem.mp hδ])
    rw [← slash_minus,this _ h (gamma0_ad (gamma0_le (hm.trans md) h)) (by simp [a])]
    simp
  rw [ha,one_mul] at ad
  rw [show (2:ℤ) = 1+1 from rfl,mul_slash_SL2,hf δ (gamma0_le md hδ),ad,map_one,one_smul,
    hg _ δ (gamma0_le td hδ),lift_sq j ha]

private lemma patch {x y : QL trio}
    (hx : ‖x‖ ≤ ((trio : ℝ)⁻¹) ^ r) (hy : ‖y‖ ≤ ((trio : ℝ)⁻¹) ^ r) : ‖x+y‖ ≤ ((trio : ℝ)⁻¹) ^ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

private lemma patch' {y : QL trio} (x) (hy : ‖y‖ ≤ ((trio : ℝ)⁻¹) ^ r) :
    ‖(algebraMap ℤ_[trio] (QL trio)) x * y‖ ≤ ((trio : ℝ)⁻¹) ^ r := by
  rw [norm_mul,norm_spool]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)).trans hy

private lemma label (n : ℕ) :
    ‖((lift (r := r) n).val : QL trio) - (algebraMap ℤ_[trio] (QL trio)) (uh n)‖ ≤ ((trio : ℝ)⁻¹) ^ r := by
  rw [← map_natCast (algebraMap ℤ_[trio] (QL trio)),← map_sub,norm_spool,← dist_eq_norm,← close,map_natCast,
    ZMod.natCast_zmod_val,← lift_at,map_natCast]

private lemma label_coeff (n k : ℕ) (a : ℂ)
    (h : ∃ z : ℤ, 2 * (a - if k=0 then ((lift (r := r) n).val : ℂ) else 0) =
      ((trio.val ^ r : ℕ) : ℂ) * z) :
    ‖beam trio a - if k=0 then (algebraMap ℤ_[trio] (QL trio)) (uh n) else 0‖ ≤ ((trio : ℝ)⁻¹) ^ r := by
  obtain ⟨z,hz⟩ := h
  rw [← sub_add_sub_cancel _ (beam trio (if k=0 then ((lift (r := r) n).val : ℂ) else 0))]
  apply patch
  · have two : ‖(2 : QL trio)‖ = 1 := by
      rw [← map_ofNat (algebraMap ℤ_[trio] (QL trio)),norm_spool,← PadicInt.isUnit_iff,← residue_ne_iff,map_ofNat]
      decide
    rw [← one_mul ‖_ - _‖,← two,← norm_mul,← map_sub,← map_ofNat (beam trio),← map_mul,
      hz,map_mul,map_intCast,map_natCast,← map_intCast (algebraMap ℤ_[trio] (QL trio)),← map_natCast (algebraMap ℤ_[trio] (QL trio)),norm_mul,
      norm_spool,norm_spool,Nat.cast_pow,norm_pow,PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
  · split
    · rw [map_natCast]
      exact label _
    · simp

private lemma dolls [Analytic.Lantern] [NeZero m] [NeZero L]
    (hm : trio.val ∣ m) (md : m ∣ L) (td : (trio.val ^ r)^2 ∣ L)
    (f : ModularForm (Gamma1 m) 1) (hf : Doffs f m)
    (int : ∀ n, ‖heard trio f n‖ ≤ 1) :
    ∃ F : ModularForm (Gamma0 L) 2,
      ∀ n, ‖heard trio F n - (algebraMap ℤ_[trio] (QL trio)) (uh n) * heard trio f n‖ ≤ ((trio : ℝ)⁻¹) ^ r := by
  obtain ⟨g,hg,labelled⟩ := Analytic.Lantern.seed (trio.val ^ r)
  have hslash : ∀ δ ∈ Gamma0 L, ∀ j : ZMod (trio.val ^ r),
      (⇑f * ⇑(g (lift j))) ∣[(2:ℤ)] δ = ⇑f * ⇑(g (lift (δ 0 0 ^ 2 * j))) :=
    dolly hm md ((dvd_pow_self _ (by decide)).trans td) hf (fun a => ⇑(g a)) hg
  obtain ⟨F,hF⟩ := Sew.sew md td f (fun j ↦ g (lift j)) hslash
  refine ⟨F,fun n ↦ ?_⟩
  have eq : (algebraMap ℤ_[trio] (QL trio)) (uh n) * heard trio f n =
      ∑ k ∈ Finset.range (n+1), (if k=0 then (algebraMap ℤ_[trio] (QL trio)) (uh n) else 0) * heard trio f (n-k) := by
    simp
  rw [eq,heard,hF,mul_comm (qExpansion _ _),PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum,← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k _
  dsimp only
  rw [map_mul,heard,← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (int _)).trans (label_coeff _ _ _ (labelled _ _))

variable {a : ℕ → ℂ} {t t' : Nat.Primes → ℤ_[trio]}

private def target (a : ℕ → ℂ) (n : ℕ) := (algebraMap ℤ_[trio] (QL trio)) (uh n) * beam trio (a n)

private lemma quarter (q : Nat.Primes) (hne : q ≠ trio) :
    (algebraMap ℤ_[trio] (QL trio)) (uh q) ^ 2 * beam trio (ω q) = q := by
  rw [← map_pow,uh_sq,map_natCast,map_mul,map_intCast,map_natCast (algebraMap ℤ_[trio] (QL trio)),ω_apply,map_intCast,
    mul_right_comm,← sq,← Int.cast_pow,tee_sq,Int.cast_one,one_mul]
  exact fun h ↦ hne (Subtype.ext (((Nat.prime_dvd_prime_iff_eq trio.property q.property).mp
    ((ZMod.natCast_eq_zero_iff ..).mp h)).symm))

private lemma march (ha : GoodDoff a t) (tw : ∀ᶠ q in cofinite, t' q = uh q * t q) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ n : ℕ, 0 < n →
      target a (q.val * n) + (if q.val ∣ n then q * target a (n / q.val) else 0) =
        (algebraMap ℤ_[trio] (QL trio)) (t' q) * target a n := by
  filter_upwards [ha.2.2,tw,show ∀ᶠ q in cofinite, q ≠ trio by simp] with q rec' twist ne n hn
  specialize rec' n hn
  unfold target
  rw [eq_sub_of_add_eq rec',map_sub,map_mul,AlgEquiv.apply_symm_apply,
    Nat.cast_mul,map_mul,map_mul,twist,map_mul]
  split_ifs with h
  · rw [map_mul, show uh n = uh q * uh (n / q.val : ℕ) by
      rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' h], map_mul]
    linear_combination
      - (algebraMap ℤ_[trio] (QL trio)) (uh (n / q.val : ℕ)) * beam trio (a (n / q.val)) * (quarter q ne)
  · rw [map_zero]
    ring

private lemma fresh (ha : GoodDoff a t) (tw : ∀ᶠ q in cofinite, t' q = uh q * t q)
    {b : ℕ → QL trio} (hb : ∀ n, ‖b n - target a n‖ ≤ ((trio : ℝ)⁻¹) ^ r) :
    Fresh trio r t' b := by
  refine ⟨by simpa [target,ha.1] using hb 1,?_⟩
  obtain ⟨B,hB⟩ := ((mem_cofinite.mp (march ha tw)).image Subtype.val).bddAbove
  refine ⟨B,fun q hq n hn _ ↦ ?_⟩
  have eq : target a (q.val * n) + (if q.val ∣ n then q * target a (n / q.val) else 0) =
        (algebraMap ℤ_[trio] (QL trio)) (t' q) * target a n := by
    by_contra h
    exact hq.not_ge (hB ⟨q,fun good ↦ h (good n hn),rfl⟩)
  rw [Algebra.smul_def, ← sub_add_sub_cancel _ ((algebraMap ℤ_[trio] (QL trio)) (t' q) * target a n)]
  apply patch
  · rw [← eq,add_sub_add_comm]
    refine patch (hb _) ?_
    split
    · rw [← mul_sub,← map_natCast (algebraMap ℤ_[trio] (QL trio))]
      exact patch' _ (hb _)
    · simp
  rw [norm_sub_rev,← mul_sub]
  exact patch' _ (hb _)

end Raise

theorem cottage [Analytic.Lantern] : Cottage where
  raise {N m} hn hm dv f hf {_ _} coeff twist r := by
    obtain ⟨e,dv⟩ := dv
    change m ∣ N * trio.val ^ e at dv
    have : NeZero N := ⟨hn.ne'⟩
    have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) dv⟩
    obtain ⟨F,hF⟩ := Raise.dolls hm
      (L := N * trio.val ^ (e + r*2))
      (by rw [pow_add,← mul_assoc]; exact dvd_mul_of_dvd_left dv _)
      (r := r) (by rw [pow_add,pow_mul,← mul_assoc]; apply dvd_mul_left)
      f hf coeff.2.1
    exact ⟨_,F,Raise.fresh coeff twist hF⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.CommonFinal -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Assembly

scoped instance : Seed.Cottage := Seed.cottage


theorem modularity_of_might : Seed.Might → Modularity := by
  intro h
  have : Gal.TW := Seed.auxiliary
  have : EC.Spinnaker := EC.spinnaker
  have : Seed.Octagon := Seed.octagon
  exact combine

end OAI.NumberTheory.RankCircuits.XL.Assembly
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Basic -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch


structure Profile where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  tail : ∀ᶠ x in atTop, val x = 0

instance : CoeFun Profile (fun _ ↦ ℝ → ℝ) := ⟨Profile.val⟩


def shell (𝕜 : Type*) [Norm 𝕜] [MeasureSpace 𝕜] (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u : 𝕜, f (x + ‖u‖^2)

end Arch

open Arch

structure Knob where
  
  curve : ℝ → ℝ
  curve_smooth : ContDiff ℝ ∞ curve
  curve_compact : HasCompactSupport curve
  curve_even : curve.Even
  curve_nonneg : ∀ t, 0 ≤ curve t
  curve_one : (∫ t, curve t) = 1
  
  realEven : Profile
  
  realOdd : Profile
  
  complexEven : Profile
  abel_realEven : ∀ t, shell ℝ realEven (2 * Real.cosh t) = curve t
  abel_realOdd : ∀ t,
    2 * Real.cosh (t/2) * shell ℝ realOdd (2 * Real.cosh t) = curve t
  abel_complexEven : ∀ t, shell ℂ complexEven (2 * Real.cosh (t/2)) = curve t

namespace Arch

variable {𝕜 : Type*} [RCLike 𝕜]


def dim (𝕜 : Type*) [RCLike 𝕜] : ℝ := Module.finrank ℝ 𝕜


def radial (g : GL2 𝕜) : ℝ :=
  (‖g.a‖^2 + ‖g.b‖^2 + (‖g.c‖^2 + ‖g.d‖^2)) / ‖(det g : 𝕜)‖


def depth (g : GL2 𝕜) : ℝ := dim 𝕜 / 2 * Real.log ‖(det g : 𝕜)‖


def spin (g : GL2 ℝ) : ℂ :=
  (((g.a : ℂ) + g.d) + (g.c - (g.b : ℂ)) * Complex.I)
    / (Real.sqrt ‖(det g : ℝ)‖ : ℂ)




def recipe (h : Knob) (p : Profile) (α : GL2 𝕜 → ℂ) (g : GL2 𝕜) : ℂ :=
  (h.curve (depth g) : ℂ) * (p (radial g) : ℂ) * α g


def onPos (α : GL2 ℝ → ℂ) (g : GL2 ℝ) : ℂ :=
  if 0 < (det g : ℝ) then α g else 0

end Arch

namespace Knob


def realKernel (h : Knob) : GL2 ℝ → ℂ :=
  recipe h h.realEven (onPos (fun _ ↦ 1)) + recipe h h.realOdd (onPos spin)


def complexKernel (h : Knob) : GL2 ℂ → ℂ :=
  recipe h h.complexEven (fun _ ↦ 1)


def mass (h : Knob) : ℝ := ∫ t, Real.exp (-t / 2) * h.curve t

end Knob

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Group -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

open MeasureTheory
open XL.Auto

scoped instance unitsSecond (M : Type*) [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  have : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

scoped instance unitsBorel (M : Type*) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] : BorelSpace Mˣ where
  measurable_eq := by
    apply le_antisymm
    · rw [Units.instMeasurableSpace, BorelSpace.measurable_eq (α := M), ← measurable_iff_comap_le]
      exact Units.continuous_val.borel_measurable
    rw [borel_eq_generateFrom_isClosed]
    apply MeasurableSpace.generateFrom_le
    intro s hs
    change IsClosed s at hs
    obtain ⟨K,cK,eK⟩ := isSigmaCompact_univ (X := Mˣ)
    rw [← Set.univ_inter s, ← eK, Set.iUnion_inter]
    apply MeasurableSet.iUnion
    intro n
    refine ⟨Units.val '' (K n ∩ s), ?_, Set.preimage_image_eq _ Units.val_injective⟩
    exact (((cK n).inter_right hs).image Units.continuous_val).measurableSet

variable {R : Type*} [CommRing R] [TopologicalSpace R]

scoped instance glMeasurable : MeasurableSpace (GL2 R) := borel _
scoped instance glBorel : BorelSpace (GL2 R) := ⟨rfl⟩

scoped instance glSecond [SecondCountableTopology R] : SecondCountableTopology (GL2 R) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) R) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → R))
  have : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) R) :=
    unitsSecond (Matrix (Fin 2) (Fin 2) R)
  exact GL2.homeomorph.secondCountableTopology

scoped instance glLocal [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace (GL2 R) := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) R) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → R))
  apply GL2.homeomorph.locallyCompactSpace_iff.mpr
  exact inferInstanceAs (LocallyCompactSpace (Matrix (Fin 2) (Fin 2) R)ˣ)





end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Matrices -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]


def pos (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL2 𝕜) where
  carrier := {g | IsSquare (det g : 𝕜)}
  one_mem' := by simp
  mul_mem' := by
    simp only [mem_ofPred, map_mul, Units.val_mul]
    exact IsSquare.mul
  inv_mem' := by
    simp only [mem_ofPred, map_inv, Units.val_inv_eq_inv_val]
    exact IsSquare.inv

lemma pos_iff {g : GL2 𝕜} : g ∈ pos 𝕜 ↔ IsSquare (det g : 𝕜) := Iff.rfl

lemma pos_real {g : GL2 ℝ} : g ∈ pos ℝ ↔ 0 < (det g : ℝ) := by
  rw [pos_iff]
  refine ⟨fun h ↦ h.nonneg.lt_of_ne (det g).ne_zero.symm, fun h ↦ ?_⟩
  exact ⟨_, (Real.mul_self_sqrt h.le).symm⟩

lemma mem_pos_complex (g : GL2 ℂ) : g ∈ pos ℂ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (det g : ℂ) Nat.zero_lt_two
  exact ⟨z, by rw [← hz, sq]⟩

class Components (𝕜 : Type) [RCLike 𝕜] : Prop where
  clopen_pos : IsClopen (pos 𝕜 : Set (GL2 𝕜))

instance : Components ℝ where
  clopen_pos := by
    have h : Continuous (fun g : GL2 ℝ ↦ (det g : ℝ)) := Units.continuous_val.comp GL2.continuous_det
    constructor
    · have : (pos ℝ : Set (GL2 ℝ)) = {g | 0 ≤ (det g : ℝ)} :=
        Set.ext fun g ↦ pos_real.trans (lt_iff_le_and_ne.trans
          (and_iff_left (det g).ne_zero.symm))
      rw [this]
      exact isClosed_le continuous_const h
    · rw [show (pos ℝ : Set (GL2 ℝ)) = {g | 0 < (det g : ℝ)} from
        Set.ext fun _ ↦ pos_real]
      exact isOpen_lt continuous_const h

instance : Components ℂ where
  clopen_pos := by
    rw [show (pos ℂ : Set (GL2 ℂ)) = univ from eq_univ_of_forall mem_pos_complex]
    exact isClopen_univ

lemma mat_inv_mul (g : GL2 𝕜) : mat (g⁻¹) * mat g = 1 := by rw [← map_mul]; simp

lemma mat_mul_inv (g : GL2 𝕜) : mat g * mat (g⁻¹) = 1 := by rw [← map_mul]; simp

def orth (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL2 𝕜) where
  carrier := {g | mat g ∈ Matrix.unitaryGroup (Fin 2) 𝕜}
  one_mem' := by simp
  mul_mem' := by
    simp only [mem_ofPred, map_mul]
    exact fun h k ↦ mul_mem h k
  inv_mem' := by
    simp only [mem_ofPred, Matrix.mem_unitaryGroup_iff]
    intro g h
    have e : mat (g⁻¹) = star (mat g) := left_inv_eq_right_inv (mat_inv_mul g) h
    rw [e, star_star, ← e, mat_inv_mul]

lemma orth_iff {g : GL2 𝕜} : g ∈ orth 𝕜 ↔ mat g * star (mat g) = 1 :=
  Matrix.mem_unitaryGroup_iff

lemma orth_inv {g : GL2 𝕜} (h : g ∈ orth 𝕜) : mat (g⁻¹) = star (mat g) :=
  left_inv_eq_right_inv (mat_inv_mul g) (orth_iff.mp h)


def rots (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL2 𝕜) := orth 𝕜 ⊓ pos 𝕜

lemma rots_iff {g : GL2 𝕜} : g ∈ rots 𝕜 ↔ g ∈ orth 𝕜 ∧ g ∈ pos 𝕜 := Iff.rfl

def gram (g : GL2 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 := mat g * star (mat g)

lemma orth_gram {g : GL2 𝕜} (h : g ∈ orth 𝕜) : gram g = 1 := orth_iff.mp h

lemma gram_mul (g h : GL2 𝕜) :
    gram (g*h) = mat g * gram h * star (mat g) := by
  simp [gram, mul_assoc]

lemma gram_mul_orth (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    gram (g*k) = gram g := by rw [gram_mul, orth_gram hk, mul_one]; rfl

lemma gram_det (g : GL2 𝕜) : (gram g).det = ((‖(det g : 𝕜)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [gram, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    det_mat, RCLike.ofReal_pow]
  exact RCLike.mul_conj _

lemma gram_00 (g : GL2 𝕜) : gram g 0 0 = ((‖g.a‖ ^ 2 + ‖g.b‖ ^ 2 : ℝ) : 𝕜) := by
  simp [gram, Matrix.mul_apply, Fin.sum_univ_two, RCLike.mul_conj]

lemma gram_11 (g : GL2 𝕜) : gram g 1 1 = ((‖g.c‖ ^ 2 + ‖g.d‖ ^ 2 : ℝ) : 𝕜) := by
  simp [gram, Matrix.mul_apply, Fin.sum_univ_two, RCLike.mul_conj]

lemma det_norm_pos (g : GL2 𝕜) : 0 < ‖(det g : 𝕜)‖ := norm_pos_iff.mpr (det g).ne_zero

lemma orth_det {g : GL2 𝕜} (h : g ∈ orth 𝕜) : ‖(det g : 𝕜)‖ = 1 := by
  have e := gram_det g
  rw [orth_gram h, Matrix.det_one, ← RCLike.ofReal_one (K := 𝕜), RCLike.ofReal_inj] at e
  nlinarith [det_norm_pos g]

lemma gram_trace (g : GL2 𝕜) :
    (gram g).trace = ((radial g * ‖(det g : 𝕜)‖ : ℝ) : 𝕜) := by
  rw [Matrix.trace_fin_two, gram_00, gram_11, ← RCLike.ofReal_add, radial,
    div_mul_cancel₀ _ (det_norm_pos g).ne']

lemma gram_eq_implies {g h : GL2 𝕜} (e : gram g = gram h) : g⁻¹*h ∈ orth 𝕜 :=
  orth_iff.mpr (show gram (g⁻¹*h) = 1 by rw [gram_mul, ← e, ← gram_mul, inv_mul_cancel,
    orth_gram (one_mem _)])

lemma radial_mul_orth (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    radial (g*k) = radial g := by
  have e := gram_trace (g*k)
  rw [gram_mul_orth g hk, gram_trace, map_mul, Units.val_mul, norm_mul,
    orth_det hk, mul_one, RCLike.ofReal_inj] at e
  exact mul_right_cancel₀ (det_norm_pos g).ne' e.symm

lemma radial_orth_mul (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    radial (k*g) = radial g := by
  have e := gram_trace (k*g)
  rw [gram_mul, Matrix.trace_mul_comm, ← mul_assoc, ← orth_inv hk, mat_inv_mul, one_mul,
    gram_trace, map_mul, Units.val_mul, norm_mul, orth_det hk, one_mul,
    RCLike.ofReal_inj] at e
  exact mul_right_cancel₀ (det_norm_pos g).ne' e.symm

lemma radial_one : radial (1 : GL2 𝕜) = 2 := by norm_num [radial]

lemma depth_mul (g h : GL2 𝕜) : depth (g*h) = depth g + depth h := by
  unfold depth
  rw [map_mul, Units.val_mul, norm_mul, Real.log_mul (det_norm_pos g).ne'
    (det_norm_pos h).ne', mul_add]

lemma depth_orth {g : GL2 𝕜} (h : g ∈ orth 𝕜) : depth g = 0 := by
  simp [depth, orth_det h]

lemma radial_continuous : Continuous (radial (𝕜 := 𝕜)) :=
  Continuous.div
    (((GL2.continuous_a.norm.pow 2).add (GL2.continuous_b.norm.pow 2)).add
      ((GL2.continuous_c.norm.pow 2).add (GL2.continuous_d.norm.pow 2)))
    (Units.continuous_val.comp GL2.continuous_det).norm
    (fun g ↦ (det_norm_pos g).ne')

lemma depth_continuous : Continuous (depth (𝕜 := 𝕜)) :=
  continuous_const.mul (Continuous.log (Units.continuous_val.comp GL2.continuous_det).norm (fun g ↦ (det_norm_pos g).ne'))

lemma radial_inv (g : GL2 𝕜) : radial g⁻¹ = radial g := by
  simp only [radial, map_inv, GL2.inv_a, GL2.inv_b, GL2.inv_c, GL2.inv_d, norm_mul,
    Units.val_inv_eq_inv_val, norm_inv, norm_neg]
  have := (det_norm_pos g).ne'
  field_simp
  ring

lemma depth_inv (g : GL2 𝕜) : depth g⁻¹ = -depth g := by simp [depth, Real.log_inv]

lemma dim_pos (𝕜 : Type) [RCLike 𝕜] : 0 < dim 𝕜 := by
  unfold dim
  exact_mod_cast Module.finrank_pos

lemma det_norm_eq (g : GL2 𝕜) : ‖(det g : 𝕜)‖ = Real.exp (2 * depth g / dim 𝕜) := by
  rw [depth, show 2 * (dim 𝕜 / 2 * Real.log ‖(det g : 𝕜)‖) / dim 𝕜 =
    Real.log ‖(det g : 𝕜)‖ by have := (dim_pos 𝕜).ne'; field_simp]
  exact (Real.exp_log (det_norm_pos g)).symm

lemma radial_nonneg (g : GL2 𝕜) : 0 ≤ radial g := by unfold radial; positivity

lemma compact_slab (r d : ℝ) : IsCompact {g : GL2 𝕜 | radial g ≤ r ∧ |depth g| ≤ d} := by
  let b := r * Real.exp (2 * d / dim 𝕜)
  let K := {g : Matrix (Fin 2) (Fin 2) 𝕜 | ∀ i j, g i j ∈ Metric.closedBall 0 (Real.sqrt b)}
  have Kc : IsCompact K :=
    isCompact_pi_infinite (fun _ ↦ isCompact_pi_infinite (fun _ ↦ isCompact_closedBall _ _))
  have hk : ∀ g : GL2 𝕜, radial g ≤ r → |depth g| ≤ d → mat g ∈ K := by
    intro g hr hd i j
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ radial g * ‖(det g : 𝕜)‖ := by
        rw [radial, div_mul_cancel₀ _ (det_norm_pos g).ne']
        fin_cases i <;> fin_cases j <;> simp <;> nlinarith
      _ ≤ _ := by
        rw [det_norm_eq]
        unfold b
        have := dim_pos 𝕜
        have := (radial_nonneg g).trans hr
        gcongr
        exact le_trans (le_abs_self _) hd
  apply (GL2.homeomorph.isClosedEmbedding.isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (Kc.prod (Kc.image MulOpposite.opHomeomorph.continuous)))).of_isClosed_subset
  · exact (isClosed_le radial_continuous continuous_const).inter
      (isClosed_le depth_continuous.abs continuous_const)
  · rintro g ⟨hr,hd⟩
    refine ⟨hk g hr hd, mat (g⁻¹),
      hk _ (by rwa [radial_inv]) (by rwa [depth_inv, abs_neg]), ?_⟩
    change MulOpposite.op (mat _) = MulOpposite.op (toGL g)⁻¹.val
    rw [← map_inv, val_toGL]

lemma compact_orth : IsCompact (orth 𝕜 : Set (GL2 𝕜)) := by
  apply (compact_slab 2 0).of_isClosed_subset
  · rw [show (orth 𝕜 : Set (GL2 𝕜)) = {g | mat g * star (mat g) = 1}
      from Set.ext fun _ ↦ orth_iff]
    exact isClosed_eq (GL2.continuous_mat.mul (continuous_star.comp GL2.continuous_mat)) continuous_const
  · intro g hg
    have h := radial_mul_orth 1 hg
    rw [one_mul, radial_one] at h
    exact ⟨h.le, by rw [depth_orth hg, abs_zero]⟩

instance [Components 𝕜] : CompactSpace (rots 𝕜) :=
  isCompact_iff_compactSpace.mp (compact_orth.inter_right Components.clopen_pos.1)

lemma orth_diagA (u : 𝕜ˣ) (hu : ‖(u : 𝕜)‖ = 1) : diagA u ∈ orth 𝕜 := by
  rw [orth_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, RCLike.mul_conj, hu]

private lemma gram_eigen (g : GL2 𝕜) (h : (gram g).IsHermitian) :
    ∃ k ∈ rots 𝕜,
      gram (k*g) = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
  let u := h.eigenvectorUnitary
  let M : Matrix.GeneralLinearGroup (Fin 2) 𝕜 :=
    ⟨star u.val, u.val, u.2.1, u.2.2⟩
  let k := GL2.ofGL M
  have km : mat k = star u.val := GL2.mat_ofGL M
  have hk : k ∈ orth 𝕜 := by
    rw [orth_iff, km, star_star]
    exact u.2.1
  have eq : gram (k*g) = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [gram_mul, km, star_star,
      ← h.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_star_apply]
  let a := diagA (det k)
  have ha : a ∈ orth 𝕜 := orth_diagA _ (orth_det hk)
  refine ⟨a*k, rots_iff.mpr ⟨mul_mem ha hk, ?_⟩, ?_⟩
  · rw [pos_iff, map_mul, det_diagA, Units.val_mul]
    exact ⟨_, rfl⟩
  · have hc (d : Fin 2 → 𝕜) : mat a * Matrix.diagonal d = Matrix.diagonal d * mat a := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, mul_comm]
    rw [mul_assoc, gram_mul, eq, hc, mul_assoc, orth_iff.mp ha, mul_one]


lemma kak {g h : GL2 𝕜} (hg : g ∈ pos 𝕜) (hh : h ∈ pos 𝕜)
    (hr : radial g = radial h) (hd : depth g = depth h) :
    ∃ k ∈ rots 𝕜, ∃ l ∈ rots 𝕜, h = k*g*l := by
  have herm (x : GL2 𝕜) : (gram x).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self (mat x)
  have eig : (herm g).eigenvalues = (herm h).eigenvalues := by
    rw [(herm g).eigenvalues_eq_eigenvalues_iff (herm h)]
    simp only [Matrix.charpoly_fin_two, gram_trace, gram_det, det_norm_eq, hr, hd]
  obtain ⟨k,hk,ek⟩ := gram_eigen g (herm g)
  obtain ⟨l,hl,el⟩ := gram_eigen h (herm h)
  rw [eig, ← el] at ek
  exact ⟨l⁻¹*k, mul_mem (inv_mem hl) hk, (k*g)⁻¹*(l*h),
    rots_iff.mpr ⟨gram_eq_implies ek,
      mul_mem (inv_mem (mul_mem hk.2 hg)) (mul_mem hl.2 hh)⟩, by group⟩


def snap (g : GL2 𝕜) : GL2 𝕜 :=
  ⟨g.d, g.b, g.c, g.a, by rw [mul_comm g.d]; exact g.unit⟩

lemma det_snap (g : GL2 𝕜) : det (snap g) = det g := by
  ext; rw [val_det, val_det]; simp [snap, mul_comm]

lemma radial_snap (g : GL2 𝕜) : radial (snap g) = radial g := by
  rw [radial, det_snap, radial]
  simp only [snap]
  ring

lemma depth_snap (g : GL2 𝕜) : depth (snap g) = depth g := by simp [depth, det_snap]

lemma snap_pos {g : GL2 𝕜} (hg : g ∈ pos 𝕜) : snap g ∈ pos 𝕜 := by
  simpa only [pos_iff, det_snap] using hg

lemma snap_rots {g : GL2 𝕜} (hg : g ∈ rots 𝕜) : snap g ∈ rots 𝕜 := by
  obtain ⟨k,hk,l,hl,e⟩ := kak hg.2 (snap_pos hg.2) (radial_snap g).symm (depth_snap g).symm
  rw [e]
  exact mul_mem (mul_mem hk hg) hl

lemma snap_mul (g h : GL2 𝕜) : snap (g*h) = snap h * snap g := by
  apply GL2.ext <;> simp [snap] <;> ring

lemma snap_involutive : Function.Involutive (snap (𝕜 := 𝕜)) := fun _ ↦ rfl

lemma snap_one : snap (1 : GL2 𝕜) = 1 := rfl

lemma snap_inv (g : GL2 𝕜) : snap g⁻¹ = (snap g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← snap_mul, inv_mul_cancel, snap_one]

lemma snap_continuous : Continuous (snap (𝕜 := 𝕜)) := by
  apply continuous_of_entries
  all_goals try simp only [← snap_inv]
  all_goals dsimp [snap]
  all_goals first
    | exact GL2.continuous_a | exact GL2.continuous_b | exact GL2.continuous_c | exact GL2.continuous_d
    | exact GL2.continuous_a.comp continuous_inv | exact GL2.continuous_b.comp continuous_inv
    | exact GL2.continuous_c.comp continuous_inv | exact GL2.continuous_d.comp continuous_inv

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Defs -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

namespace Amp
variable {X : Type*} [TopologicalSpace X] {s t : Set X} {f g : X → ℂ}

structure Estimate (T : (X → ℂ) → ℂ) (C : ℝ) (s : Set X) : Prop where
  nonneg : 0 ≤ C
  le : ∀ {f : X → ℂ}, Continuous f → ∀ {r : ℝ}, 0 ≤ r →
    (∀ x ∈ s, ‖f x‖ ≤ r) → ‖T f‖ ≤ C*r

structure Admissible (T : (X → ℂ) → ℂ) : Prop where
  add : ∀ {f g : X → ℂ}, Continuous f → Continuous g →
    T (fun x => f x + g x) = T f + T g
  left : ∀ (c : ℂ) {f : X → ℂ}, Continuous f → T (fun x => c * f x) = c * T f
  bounded : ∃ C s, IsCompact s ∧ Estimate T C s

variable {T U : (X → ℂ) → ℂ} {C C' : ℝ}

lemma Estimate.mono (h : Estimate T C s) (hC : C ≤ C') (hs : s ⊆ t) : Estimate T C' t :=
  ⟨h.nonneg.trans hC, fun hf _ hr hf' => (h.le hf hr (fun x hx => hf' x (hs hx))).trans
    (mul_le_mul_of_nonneg_right hC hr)⟩

lemma Estimate.add (h : Estimate T C s) (h' : Estimate U C' s) :
    Estimate (T + U) (C + C') s := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, ?_⟩
  intro f hf r hr hf'
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.le hf hr hf') (h'.le hf hr hf'))

lemma Estimate.smul (h : Estimate T C s) (c : ℂ) : Estimate (c • T) (‖c‖*C) s := by
  refine ⟨mul_nonneg (norm_nonneg c) h.nonneg, ?_⟩
  intro f hf r hr hf'
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.le hf hr hf') (norm_nonneg c)

def space (X : Type*) [TopologicalSpace X] : Submodule ℂ ((X → ℂ) → ℂ) where
        carrier := {T | Admissible T ∧ ∀ f, ¬Continuous f → T f = 0}
        zero_mem' := by
          refine ⟨⟨?_, ?_, 0, ∅, isCompact_empty, le_rfl, ?_⟩, fun _ _ => rfl⟩ <;> simp
  /- -/ add_mem' := by
          rintro T U ⟨h,h0⟩ ⟨h',h0'⟩
          obtain ⟨C,s,hs,H⟩ := h.bounded
          obtain ⟨C',t,ht,H'⟩ := h'.bounded
          refine ⟨⟨?_, ?_, _, _, hs.union ht,
            (H.mono le_rfl Set.subset_union_left).add (H'.mono le_rfl Set.subset_union_right)⟩, ?_⟩
          · intro f g hf hg
            rw [Pi.add_apply,h.add hf hg,h'.add hf hg,Pi.add_apply,Pi.add_apply,add_add_add_comm]
          · intro c f hf
            rw [Pi.add_apply,h.left c hf,h'.left c hf,Pi.add_apply,mul_add]
          · intro f hf
            rw [Pi.add_apply,h0 f hf,h0' f hf,add_zero]
        smul_mem' := by
          rintro c T ⟨h,h0⟩
          obtain ⟨C,s,hs,H⟩ := h.bounded
          refine ⟨⟨?_, ?_, _, _, hs, H.smul c⟩, ?_⟩
          · intro f g hf hg
            rw [Pi.smul_apply,h.add hf hg,smul_add]; rfl
          · intro d f hf
            rw [Pi.smul_apply,h.left d hf,smul_eq_mul,mul_left_comm]; rfl
          · intro f hf
            rw [Pi.smul_apply,h0 f hf,smul_zero]

end Amp



def Amp (X : Type*) [TopologicalSpace X] : Type _ := Amp.space X

namespace Amp

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

instance addCommGroup : AddCommGroup (Amp X) := inferInstanceAs (AddCommGroup (space X))
instance module : Module ℂ (Amp X) := inferInstanceAs (Module ℂ (space X))

def run (A : Amp X) : (X → ℂ) → ℂ := A.1
instance : CoeFun (Amp X) (fun _ => (X → ℂ) → ℂ) := ⟨run⟩

lemma admissible (A : Amp X) : Admissible A := A.2.1
lemma apply_of_not_continuous (A : Amp X) (hf : ¬Continuous f) : A f = 0 := A.2.2 _ hf

lemma ext (h : ∀ f : X → ℂ, Continuous f → A f = B f) : A = B := by
  apply Subtype.ext
  funext f
  change A f = B f
  by_cases hf : Continuous f
  · exact h f hf
  rw [A.apply_of_not_continuous hf,B.apply_of_not_continuous hf]

@[simp] lemma zero_apply (f : X → ℂ) : (0 : Amp X) f = 0 := rfl
@[simp] lemma add_apply (A B : Amp X) (f : X → ℂ) : (A+B) f = A f+B f := rfl
@[simp] lemma neg_apply (A : Amp X) (f : X → ℂ) : (-A) f = -A f := rfl
@[simp] lemma sub_apply (A B : Amp X) (f : X → ℂ) : (A-B) f = A f-B f := rfl
@[simp] lemma smul_apply (c : ℂ) (A : Amp X) (f : X → ℂ) : (c • A) f = c*A f := rfl

def atTest (f : X → ℂ) : Amp X →ₗ[ℂ] ℂ where
  toFun A := A f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_apply {ι : Type*} (u : Finset ι) (F : ι → Amp X) (f : X → ℂ) :
    (∑ i ∈ u, F i) f = ∑ i ∈ u, F i f :=
  map_sum (atTest f) F u

section
variable (A : Amp X)

lemma eval_add (hf : Continuous f) (hg : Continuous g) :
    A (fun x => f x + g x) = A f + A g :=
  A.admissible.add hf hg

lemma eval_left (c : ℂ) (hf : Continuous f) :
    A (fun x => c * f x) = c * A f :=
  A.admissible.left c hf

lemma eval_right (c : ℂ) (hf : Continuous f) :
    A (fun x => f x * c) = A f * c := by
  simpa only [mul_comm c] using A.eval_left c hf

@[simp] lemma eval_zero : A (fun _ => 0) = 0 := by
  simpa using A.eval_left 0 (continuous_const (y := 1))

lemma eval_neg (hf : Continuous f) : A (fun x => -f x) = -A f := by
  simpa using A.eval_left (-1) hf

lemma eval_sub (hf : Continuous f) (hg : Continuous g) :
    A (fun x => f x - g x) = A f - A g := by
  simpa only [sub_eq_add_neg,A.eval_neg hg] using A.eval_add hf (show Continuous (fun x => -g x) from hg.neg)

lemma eval_sum {ι : Type*} (u : Finset ι) {F : ι → X → ℂ}
    (h : ∀ i ∈ u, Continuous (F i)) :
    A (fun x => ∑ i ∈ u, F i x) = ∑ i ∈ u, A (F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    rw [eval_add A h.1 (by exact continuous_finsetSum _ h.2), ih h.2]

end

def Within (A : Amp X) (s : Set X) : Prop :=
  ∀ ⦃f g : X → ℂ⦄, Continuous f → Continuous g → Set.EqOn f g s → A f = A g

def Bound (A : Amp X) (C : ℝ) (s : Set X) : Prop :=
  Estimate A C s

lemma bounded (A : Amp X) : ∃ C s, IsCompact s ∧ A.Bound C s := A.admissible.bounded

lemma Bound.mono (h : A.Bound C s) (hC : C ≤ C') (hs : s ⊆ t) : A.Bound C' t :=
  Estimate.mono h hC hs

lemma Bound.add (h : A.Bound C s) (h' : B.Bound C' s) : (A+B).Bound (C+C') s :=
  Estimate.add h h'

lemma Bound.smul (h : A.Bound C s) (c : ℂ) : (c • A).Bound (‖c‖*C) s :=
  Estimate.smul h c

lemma Bound.neg (h : A.Bound C s) : (-A).Bound C s := by simpa using h.smul (-1)
lemma Bound.sub (h : A.Bound C s) (h' : B.Bound C' s) : (A-B).Bound (C+C') s := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma bound_zero (s : Set X) : (0 : Amp X).Bound 0 s := by
  constructor
  · exact le_rfl
  simp

lemma Bound.dist (h : A.Bound C s) (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (hr : 0 ≤ r) (hfg : ∀ x ∈ s, dist (f x) (g x) ≤ r) :
    dist (A f) (A g) ≤ C*r := by
  rw [dist_eq_norm_sub, ← eval_sub _ hf hg]
  exact h.le (hf.sub hg) hr (fun x hx => by simpa [dist_eq_norm_sub] using hfg x hx)

lemma Bound.within (h : A.Bound C s) : A.Within s := by
  intro f g hf hg e
  simpa using h.dist hf hg (r := 0) le_rfl (fun x hx => by simp [e hx])

lemma exists_within (A : Amp X) : ∃ s, IsCompact s ∧ A.Within s := by
  obtain ⟨_,s,h,H⟩ := A.bounded
  exact ⟨s,h,H.within⟩

lemma Within.mono (h : A.Within s) (hs : s ⊆ t) : A.Within t :=
  fun _ _ hf hg e => h hf hg (e.mono hs)

lemma within_zero (s : Set X) : (0 : Amp X).Within s := (bound_zero s).within

lemma within_univ (A : Amp X) : A.Within Set.univ :=
  fun _ _ _ _ e => congrArg _ (funext fun x => e (Set.mem_univ x))

lemma Within.add (h : A.Within s) (h' : B.Within s) : (A+B).Within s := by
  intro f g hf hg e; rw [add_apply,add_apply,h hf hg e,h' hf hg e]

lemma Within.smul (h : A.Within s) (c : ℂ) : (c • A).Within s := by
  intro f g hf hg e; rw [smul_apply,smul_apply,h hf hg e]

lemma Within.neg (h : A.Within s) : (-A).Within s := by simpa using h.smul (-1)
lemma Within.sub (h : A.Within s) (h' : B.Within s) : (A-B).Within s := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma within_iff_zero : A.Within s ↔
    ∀ ⦃f : X → ℂ⦄, Continuous f → (∀ x ∈ s, f x = 0) → A f = 0 := by
  constructor
  · intro h f hf e; exact (h hf continuous_const (fun x hx => e x hx)).trans A.eval_zero
  intro h f g hf hg e
  rw [← sub_eq_zero, ← eval_sub _ hf hg]
  exact h (hf.sub hg) (fun x hx => sub_eq_zero.mpr (e hx))

variable {T : (X → ℂ) → ℂ}

open Classical in
def build (T : (X → ℂ) → ℂ) (h : Admissible T) : Amp X := by
  refine ⟨fun f => if Continuous f then T f else 0, ⟨?_,?_,?_⟩, fun _ h => ite_eq_right h⟩
  · intro f g hf hg
    rw [ite_eq_left (by fun_prop),ite_eq_left hf,ite_eq_left hg,h.add hf hg]
  · intro c f hf
    rw [ite_eq_left (by fun_prop),ite_eq_left hf,h.left c hf]
  · obtain ⟨C,s,h,H⟩ := h.bounded
    refine ⟨C,s,h,H.nonneg,?_⟩
    intro f hf r hr he
    rw [ite_eq_left hf]; exact H.le hf hr he

lemma build_apply (h : Admissible T) (hf : Continuous f) : build T h f = T f := by
  classical
  exact ite_eq_left hf

def point (x : X) : Amp X :=
  build (fun f => f x) (by
    refine ⟨?_, ?_, 1, {x}, isCompact_singleton, zero_le_one, ?_⟩
    · intros; rfl
    · intros; rfl
    intro f _ _ _ b; simpa using b x rfl)

lemma point_apply (x : X) (hf : Continuous f) : point x f = f x := by
  rw [point,build_apply _ hf]

lemma bound_point (x : X) : (point x).Bound 1 {x} := by
  refine ⟨zero_le_one,?_⟩
  intro f hf _ _ b; rw [point_apply _ hf, one_mul]; exact b x rfl

lemma within_point (x : X) : (point x).Within {x} := (bound_point x).within

end Amp

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Ops -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

section push
variable {p : X → Y} {q : Y → Z}


def push (p : X → Y) (A : Amp X) : Amp Y := by
  classical
  refine if h : Continuous p then build (fun f => A (fun x => f (p x))) ?_ else 0
  constructor
  · intro f g hf hg; exact A.eval_add (hf.comp h) (hg.comp h)
  · intro c f hf; exact A.eval_left c (hf.comp h)
  obtain ⟨C,s,hs,H⟩ := A.bounded
  exact ⟨C,_,hs.image h,H.nonneg,fun hf _ hr b =>
    H.le (hf.comp h) hr (fun x hx => b (p x) ⟨x,hx,rfl⟩)⟩

lemma push_apply (A : Amp X) (hp : Continuous p) {f : Y → ℂ} (hf : Continuous f) :
    A.push p f = A (fun x => f (p x)) := by
  rw [push, dite_eq_left hp, build_apply _ hf]

lemma push_of_not_continuous (A : Amp X) (hp : ¬Continuous p) : A.push p = 0 := by
  rw [push, dite_eq_right hp]

def pushLinear (p : X → Y) : Amp X →ₗ[ℂ] Amp Y where
  toFun := push p
  map_add' A B := by
    by_cases hp : Continuous p
    · apply Amp.ext; intro f hf; simp only [add_apply,push_apply _ hp hf]
    simp only [push_of_not_continuous _ hp, add_zero]
  map_smul' c A := by
    change push p (c • A) = c • push p A
    by_cases hp : Continuous p
    · apply Amp.ext; intro f hf; simp only [smul_apply,push_apply _ hp hf]
    simp only [push_of_not_continuous _ hp, smul_zero]

@[simp] lemma pushLinear_apply (p : X → Y) (A : Amp X) :
    pushLinear p A = push p A := rfl


@[simp] lemma push_zero (p : X → Y)  :
    push p 0 = 0 :=
  map_zero (pushLinear p)

lemma push_add (p : X → Y) (A B : Amp X) :
    push p (A+B) = push p A + push p B :=
  map_add (pushLinear p) A B

lemma push_neg (p : X → Y) (A : Amp X) :
    push p (-A) = -push p A :=
  map_neg (pushLinear p) A

lemma push_sub (p : X → Y) (A B : Amp X) :
    push p (A-B) = push p A - push p B :=
  map_sub (pushLinear p) A B

lemma push_smul (p : X → Y) (c : ℂ) (A : Amp X) :
    push p (c • A) = c • push p A :=
  map_smul (pushLinear p) c A

lemma Bound.push (h : A.Bound C s) (p : X → Y) : (A.push p).Bound C (p '' s) := by
  by_cases hp : Continuous p
  · refine ⟨h.nonneg,?_⟩
    intro f hf r hr b
    rw [push_apply _ hp hf]
    exact h.le (hf.comp hp) hr (fun x hx => b (p x) ⟨x,hx,rfl⟩)
  rw [push_of_not_continuous _ hp]
  exact (bound_zero _).mono h.nonneg (Set.Subset.refl _)

lemma Within.push (h : A.Within s) (p : X → Y) : (A.push p).Within (p '' s) := by
  by_cases hp : Continuous p
  · intro f g hf hg e
    rw [push_apply _ hp hf,push_apply _ hp hg]
    exact h (hf.comp hp) (hg.comp hp) (fun x hx => e ⟨x,hx,rfl⟩)
  rw [push_of_not_continuous _ hp]
  exact within_zero _

lemma Within.push_eq (h : A.Within s) {p' : X → Y}
    (hp : Continuous p) (hp' : Continuous p') (e : Set.EqOn p p' s) :
    A.push p = A.push p' := by
  apply Amp.ext; intro f hf
  rw [push_apply _ hp hf,push_apply _ hp' hf]
  exact h (hf.comp hp) (hf.comp hp') (fun _ hx => congrArg _ (e hx))

lemma push_point (hp : Continuous p) (x : X) : (point x).push p = point (p x) := by
  apply Amp.ext; intro f hf
  rw [push_apply _ hp hf, point_apply _ hf, point_apply _ (by fun_prop)]

@[simp] lemma push_id (A : Amp X) : A.push id = A := by
  apply Amp.ext; intro f hf; exact A.push_apply continuous_id hf

lemma push_push (A : Amp X) (hp : Continuous p) (hq : Continuous q) :
    (A.push p).push q = A.push (fun x => q (p x)) := by
  apply Amp.ext; intro f hf
  rw [push_apply _ hq hf,push_apply _ hp (by fun_prop),push_apply _ (by fun_prop) hf]

end push

section weigh
variable {p : X → ℂ}

lemma weighAux (h : A.Bound C s) (hp : Continuous p) (hr : 0 ≤ C')
    (b : ∀ x ∈ s, ‖p x‖ ≤ C') :
    Estimate (fun f => A (fun x => p x * f x)) (C*C') s := by
  refine ⟨mul_nonneg h.nonneg hr,?_⟩
  intro f hf r hr' b'
  rw [mul_assoc]
  exact h.le (hp.mul hf) (mul_nonneg hr hr') (fun x hx => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (b x hx) (b' x hx) (norm_nonneg _) hr)


def weigh (p : X → ℂ) (A : Amp X) : Amp X := by
  classical
  refine if hp : Continuous p then build (fun f => A (fun x => p x * f x)) ?_ else 0
  constructor
  · intro f g hf hg
    simp only [mul_add]
    exact A.eval_add (hp.mul hf) (hp.mul hg)
  · intro c f hf
    simp only [mul_left_comm _ c]
    exact A.eval_left _ (hp.mul hf)
  obtain ⟨_,s,hs,H⟩ := A.bounded
  obtain ⟨r,b⟩ := hs.exists_bound_of_continuousOn hp.continuousOn
  exact ⟨_,_,hs,weighAux H hp (le_max_left 0 r)
    (fun x hx => (b x hx).trans (le_max_right _ _))⟩

lemma weigh_apply (A : Amp X) (hp : Continuous p) (hf : Continuous f) :
    A.weigh p f = A (fun x => p x * f x) := by
  rw [weigh, dite_eq_left hp, build_apply _ hf]

lemma weigh_of_not_continuous (A : Amp X) (hp : ¬Continuous p) : A.weigh p = 0 := by
  rw [weigh, dite_eq_right hp]

def weighLinear (p : X → ℂ) : Amp X →ₗ[ℂ] Amp X where
  toFun := weigh p
  map_add' A B := by
    by_cases hp : Continuous p
    · apply Amp.ext; intro f hf; simp only [add_apply,weigh_apply _ hp hf]
    simp only [weigh_of_not_continuous _ hp, add_zero]
  map_smul' c A := by
    change weigh p (c • A) = c • weigh p A
    by_cases hp : Continuous p
    · apply Amp.ext; intro f hf; simp only [smul_apply,weigh_apply _ hp hf]
    simp only [weigh_of_not_continuous _ hp, smul_zero]

@[simp] lemma weighLinear_apply (p : X → ℂ) (A : Amp X) :
    weighLinear p A = weigh p A := rfl


@[simp] lemma weigh_zero (p : X → ℂ)  :
    weigh p 0 = 0 :=
  map_zero (weighLinear p)

lemma weigh_add (p : X → ℂ) (A B : Amp X) :
    weigh p (A+B) = weigh p A + weigh p B :=
  map_add (weighLinear p) A B

lemma weigh_neg (p : X → ℂ) (A : Amp X) :
    weigh p (-A) = -weigh p A :=
  map_neg (weighLinear p) A

lemma weigh_sub (p : X → ℂ) (A B : Amp X) :
    weigh p (A-B) = weigh p A - weigh p B :=
  map_sub (weighLinear p) A B

lemma weigh_smul (p : X → ℂ) (c : ℂ) (A : Amp X) :
    weigh p (c • A) = c • weigh p A :=
  map_smul (weighLinear p) c A

lemma Bound.weigh (h : A.Bound C s) (p : X → ℂ) (hr : 0 ≤ C') (b : ∀ x ∈ s, ‖p x‖ ≤ C') :
    (A.weigh p).Bound (C*C') s := by
  refine ⟨mul_nonneg h.nonneg hr,?_⟩
  intro f hf r hr' b'
  by_cases hp : Continuous p
  · rw [weigh_apply _ hp hf]
    exact (weighAux h hp hr b).le hf hr' b'
  rw [weigh_of_not_continuous _ hp, zero_apply,norm_zero]
  exact mul_nonneg (mul_nonneg h.nonneg hr) hr'

lemma Within.weigh_inter (h : A.Within s) (p : X → ℂ) :
    (A.weigh p).Within (s ∩ Function.support p) := by
  by_cases hp : Continuous p
  · intro f g hf hg e
    rw [weigh_apply _ hp hf,weigh_apply _ hp hg]
    refine h (by fun_prop) (by fun_prop) (fun x hx => ?_)
    by_cases hz : p x = 0
    · rw [hz,zero_mul,zero_mul]
    rw [e ⟨hx,hz⟩]
  rw [weigh_of_not_continuous _ hp]
  exact within_zero _

lemma Within.weigh (h : A.Within s) (p : X → ℂ) : (A.weigh p).Within s :=
  (h.weigh_inter p).mono Set.inter_subset_left

lemma weigh_const (A : Amp X) (c : ℂ) : A.weigh (fun _ => c) = c • A := by
  apply Amp.ext; intro f hf; rw [weigh_apply _ continuous_const hf,eval_left _ _ hf,smul_apply]

lemma weigh_weigh (A : Amp X) (hf : Continuous f) (hg : Continuous g) :
    (A.weigh f).weigh g = A.weigh (fun x => f x * g x) := by
  apply Amp.ext; intro φ hφ
  rw [weigh_apply _ hg hφ, weigh_apply _ hf (by fun_prop),weigh_apply _ (by fun_prop) hφ]
  simp only [mul_assoc]

lemma weigh_point (hp : Continuous p) (x : X) : (point x).weigh p = p x • point x := by
  apply Amp.ext; intro f hf
  rw [weigh_apply _ hp hf, smul_apply, point_apply _ hf, point_apply _ (by fun_prop)]

lemma weigh_push (A : Amp X) {q : X → Y} {g : Y → ℂ}
    (hq : Continuous q) (hg : Continuous g) :
    (A.push q).weigh g = (A.weigh (fun x => g (q x))).push q := by
  apply Amp.ext; intro f hf
  rw [weigh_apply _ hg hf, push_apply _ hq (by fun_prop),push_apply _ hq hf,
    weigh_apply _ (by fun_prop) (by fun_prop)]

lemma Within.weigh_eq (h : A.Within s) (hf : Continuous f) (hg : Continuous g)
    (e : Set.EqOn f g s) :
    A.weigh f = A.weigh g := by
  apply Amp.ext; intro φ hφ
  rw [weigh_apply _ hf hφ, weigh_apply _ hg hφ]
  exact h (by fun_prop) (by fun_prop) (fun x hx => by rw [e hx])

end weigh

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Stone -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}


structure Tests (P : (X → ℂ) → Prop) : Prop where
  cont : ∀ ⦃f⦄, P f → Continuous f
  one : P (fun _ => 1)
  mul : ∀ ⦃f g⦄, P f → P g → P (fun x => f x * g x)
  conj : ∀ ⦃f⦄, P f → P (fun x => star (f x))

inductive Span (P : (X → ℂ) → Prop) : (X → ℂ) → Prop
| of {f : X → ℂ} : P f → Span P f
| left (c : ℂ) {f : X → ℂ} : Span P f → Span P (fun x => c * f x)
| add {f g : X → ℂ} : Span P f → Span P g → Span P (fun x => f x + g x)

variable {P : (X → ℂ) → Prop}

lemma Span.cont (hf : Span P f) (T : Tests P) : Continuous f := by
  induction hf with
  | of h => exact T.cont h
  | left _ _ ih => exact continuous_const.mul ih
  | add _ _ ih ih' => exact ih.add ih'

lemma Span.conj (hf : Span P f) (T : Tests P) : Span P (fun x => star (f x)) := by
  induction hf with
  | of h => exact .of (T.conj h)
  | left c _ ih => simpa only [star_mul'] using left (star c) ih
  | add _ _ ih ih' => simpa only [star_add] using add ih ih'

lemma Span.mul (hf : Span P f) (hg : Span P g) (T : Tests P) :
    Span P (fun x => f x * g x) := by
  induction hf with
  | of h =>
    induction hg with
    | of h' => exact .of (T.mul h h')
    | left c _ ih => simpa only [mul_left_comm _ c] using left c ih
    | add _ _ ih ih' => simpa only [mul_add] using add ih ih'
  | left c _ ih => simpa only [mul_assoc] using left c ih
  | add _ _ ih ih' => simpa only [add_mul] using add ih ih'

def Tests.alg (T : Tests P) (p : s → Y) : StarSubalgebra ℂ C(Y,ℂ) where
        carrier := {u | ∃ f, Span P f ∧ ∀ x : s, u (p x) = f x}
        mul_mem' := by
          rintro _ _ ⟨_,h,e⟩ ⟨_,h',e'⟩
          exact ⟨_,h.mul h' T, fun x => by rw [ContinuousMap.mul_apply,e,e']⟩
  /- -/ add_mem' := by
          rintro _ _ ⟨_,h,e⟩ ⟨_,h',e'⟩
          exact ⟨_,h.add h', fun x => by rw [ContinuousMap.add_apply,e,e']⟩
        algebraMap_mem' c := ⟨_,Span.left c (.of T.one), fun _ => (mul_one c).symm⟩
        star_mem' := by
          rintro _ ⟨_,h,e⟩
          exact ⟨_,h.conj T, fun x => congrArg star (e x)⟩


lemma Tests.approx (T : Tests P) (hs : IsCompact s)
    (hf : ContinuousOn f s)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (∀ g, P g → g x = g y) → f x = f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Span P g ∧ ∀ x ∈ s, dist (f x) (g x) ≤ ε := by
  have := isCompact_iff_compactSpace.mp hs
  let q : s → {g // P g} → ℂ := fun x g => g.1 x
  have cq : Continuous q :=
    continuous_pi (fun g => (T.cont g.2).comp continuous_subtype_val)
  have := isCompact_iff_compactSpace.mp (isCompact_range cq)
  let p : C(s, Set.range q) := ⟨Set.rangeFactorization q,cq.subtype_mk _⟩
  have hp : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap
    p.continuous Set.rangeFactorization_surjective
  let v : C(s,ℂ) := ⟨_,hf.domRestrict⟩
  have e : Function.FactorsThrough v p := fun x y eq =>
    hsep x x.2 y y.2 (fun _ h => congrFun (congrArg Subtype.val eq) ⟨_,h⟩)
  let w := hp.lift v e
  have ew (x : s) : w (p x) = f x :=
    ContinuousMap.congr_fun (hp.lift_comp v e) x
  have sep : (T.alg p).SeparatesPoints := by
    intro x y h
    obtain ⟨g,hg⟩ := Function.ne_iff.mp (Subtype.coe_injective.ne h)
    let a : C(Set.range q, ℂ) := ⟨_,(continuous_apply g).comp continuous_subtype_val⟩
    exact ⟨a, ⟨a, ⟨_,.of g.2,fun _ => rfl⟩,rfl⟩,hg⟩
  have hw : w ∈ (T.alg p).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep]
    trivial
  change w ∈ closure ((T.alg p : Set C(Set.range q, ℂ))) at hw
  obtain ⟨a,⟨g,hg,e'⟩,b⟩ := Metric.mem_closure_iff.mp hw ε hε
  refine ⟨g,hg,fun x hx => ?_⟩
  simpa only [ew,e'] using
    (ContinuousMap.dist_le hε.le).mp b.le (p ⟨x,hx⟩)

lemma Span.vanish (hf : Span P f) (T : Tests P) (h : ∀ g, P g → A g = 0) :
    A f = 0 := by
  induction hf with
  | of hf => exact h _ hf
  | left c hf ih => rw [eval_left _ _ (hf.cont T), ih, mul_zero]
  | add hf hg ih ih' => rw [eval_add _ (hf.cont T) (hg.cont T), ih, ih', add_zero]

lemma Tests.vanish (T : Tests P) (h : ∀ g, P g → A g = 0)
    (hs : IsCompact s) (H : A.Bound C s)
    (hf : Continuous f)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (∀ g, P g → g x = g y) → f x = f y) :
    A f = 0 := by
  have b (ε : ℝ) (hε : 0 < ε) : dist (A f) 0 ≤ C * ε := by
    obtain ⟨g,hg,e⟩ := T.approx hs hf.continuousOn hsep hε
    simpa only [hg.vanish T h] using H.dist hf (hg.cont T) hε.le e
  have t : Tendsto (fun ε => C * ε) (𝓝[>] (0 : ℝ)) (𝓝 (C*0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)
  simpa using ge_of_tendsto t (eventually_nhdsWithin_of_forall b)

lemma Tests.eval_eq (T : Tests P) (h : ∀ g, P g → A g = B g)
    (hf : Continuous f)
    (hsep : ∀ x y, (∀ g, P g → g x = g y) → f x = f y) :
    A f = B f := by
  obtain ⟨_,_,hs,H⟩ := (A-B).bounded
  rw [← sub_eq_zero, ← sub_apply]
  exact T.vanish (fun g p => sub_eq_zero.mpr (h g p)) hs H hf
    (fun x _ y _ => hsep x y)

lemma Tests.ext_amp (T : Tests P) (hsep : ∀ x y, (∀ g, P g → g x = g y) → x = y)
    (h : ∀ g, P g → A g = B g) : A = B :=
  Amp.ext fun f hf => T.eval_eq h hf fun x y e => congrArg f (hsep x y e)

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Product -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

lemma fiber_cont {F : X → Y → ℂ} (h : Continuous fun z : X × Y => F z.1 z.2)
    (x : X) : Continuous (F x) :=
  h.comp (continuous_const.prodMk continuous_id)

lemma continuous (B : Amp Y) {F : X → Y → ℂ}
    (h : Continuous fun z : X × Y => F z.1 z.2) :
    Continuous fun x => B (fun y => F x y) := by
  obtain ⟨c,t,ht,H⟩ := B.bounded
  have := isCompact_iff_compactSpace.mp ht
  let g : C(X, C(t,ℂ)) := ContinuousMap.curry
    ⟨_, h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun x => H.dist (fiber_cont h x) (fiber_cont h x₀) (r := dist (g x) (g x₀))
      dist_nonneg (fun y hy => ContinuousMap.dist_apply_le_dist
        (f := g x) (g := g x₀) (⟨y,hy⟩ : t))) ?_
  simpa using ((g.continuous.tendsto x₀).dist (tendsto_const_nhds (x := g x₀))).const_mul c

variable {B : Amp Y} {t : Set Y}

lemma prodAux (h : A.Bound C s) (h' : B.Bound C' t) :
    Estimate (fun f : X × Y → ℂ => A fun x => B fun y => f (x,y)) (C*C') (s ×ˢ t) := by
  refine ⟨mul_nonneg h.nonneg h'.nonneg,?_⟩
  intro f hf r hr b
  rw [mul_assoc]
  refine h.le (B.continuous hf) (mul_nonneg h'.nonneg hr) (fun x hx => ?_)
  exact h'.le (by fun_prop) hr (fun y hy => b _ ⟨hx,hy⟩)

def prod (A : Amp X) (B : Amp Y) : Amp (X × Y) :=
  build (fun f => A fun x => B fun y => f (x,y)) (by
    constructor
    · intro f g hf hg
      rw [← eval_add A (B.continuous hf) (B.continuous hg)]
      exact congrArg A (funext fun x => B.eval_add (by fun_prop) (by fun_prop))
    · intro c f hf
      rw [← eval_left A _ (B.continuous hf)]
      exact congrArg A (funext fun x => B.eval_left _ (by fun_prop))
    obtain ⟨_,_,hs,h⟩ := A.bounded
    obtain ⟨_,_,ht,h'⟩ := B.bounded
    exact ⟨_,_,hs.prod ht,prodAux h h'⟩)

lemma prod_apply (A : Amp X) (B : Amp Y) {f : X × Y → ℂ} (hf : Continuous f) :
    A.prod B f = A (fun x => B (fun y => f (x,y))) := by
  rw [prod,build_apply _ hf]

lemma Bound.prod (h : A.Bound C s) (h' : B.Bound C' t) :
    (A.prod B).Bound (C*C') (s ×ˢ t) := by
  refine ⟨mul_nonneg h.nonneg h'.nonneg,?_⟩
  intro f hf r hr b
  rw [prod_apply _ _ hf]
  exact (prodAux h h').le hf hr b

lemma Within.prod (h : A.Within s) (h' : B.Within t) :
    (A.prod B).Within (s ×ˢ t) := by
  intro f g hf hg e
  rw [prod_apply _ _ hf,prod_apply _ _ hg]
  exact h (B.continuous hf) (B.continuous hg) fun x hx =>
    h' (by fun_prop) (by fun_prop) fun y hy => e ⟨hx,hy⟩

lemma prod_apply_mul (A : Amp X) (B : Amp Y) {g : Y → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    A.prod B (fun z => f z.1 * g z.2) = A f * B g := by
  rw [prod_apply _ _ (by fun_prop)]
  simp_rw [eval_left _ _ hg]
  exact eval_right _ _ hf

lemma ext_prod {U V : Amp (X × Y)}
    (h : ∀ (f : X → ℂ) (g : Y → ℂ), Continuous f → Continuous g →
      U (fun z => f z.1 * g z.2) = V (fun z => f z.1 * g z.2)) :
    U = V := by
  have T : Tests (fun F : X × Y → ℂ =>
      ∃ (f : X → ℂ) (g : Y → ℂ), Continuous f ∧ Continuous g ∧
        F = fun z => f z.1 * g z.2) := by
    constructor
    · rintro _ ⟨_,_,_,_,rfl⟩; fun_prop
    · exact ⟨_,_,continuous_const,continuous_const,funext fun _ => (mul_one 1).symm⟩
    · rintro _ _ ⟨_,_,hf,hg,rfl⟩ ⟨_,_,hf',hg',rfl⟩
      exact ⟨_,_,hf.mul hf',hg.mul hg',funext fun _ => mul_mul_mul_comm ..⟩
    · rintro _ ⟨_,_,hf,hg,rfl⟩
      exact ⟨_,_,hf.star,hg.star,funext fun _ => star_mul' ..⟩
  apply Amp.ext; intro F hF
  refine T.eval_eq ?_ hF ?_
  · rintro _ ⟨_,_,hf,hg,rfl⟩; exact h _ _ hf hg
  rintro ⟨x,y⟩ ⟨x',y'⟩ e
  trans F (x',y)
  · simpa using e _ ⟨fun x => F (x,y),fun _ => 1,by fun_prop,continuous_const,rfl⟩
  · simpa using e _ ⟨fun _ => 1,fun y => F (x',y),continuous_const,by fun_prop,rfl⟩

lemma prod_swap (A : Amp X) (B : Amp Y) : (A.prod B).push Prod.swap = B.prod A := by
  apply ext_prod
  intro f g hf hg
  rw [prod_apply_mul _ _ hf hg,push_apply _ (by fun_prop) (by fun_prop), mul_comm,
    ←prod_apply_mul _ _ hg hf]
  exact congrArg _ (funext fun z => mul_comm _ _)

lemma swap (A : Amp X) (B : Amp Y) {F : X → Y → ℂ}
    (h : Continuous fun z : X × Y => F z.1 z.2) :
    A (fun x => B (fun y => F x y)) = B (fun y => A (fun x => F x y)) := by
  refine (A.prod_apply B h).symm.trans ?_
  rw [← prod_swap, push_apply _ (by fun_prop) h]
  exact B.prod_apply A (h.comp (by fun_prop : Continuous Prod.swap))

def prodBilin : Amp X →ₗ[ℂ] Amp Y →ₗ[ℂ] Amp (X × Y) :=
  LinearMap.mk₂ ℂ prod
    (by
      intro A A' B
      apply ext_prod; intro f g hf hg
      simp only [add_apply,prod_apply_mul _ _ hf hg,add_mul])
    (by
      intro c A B
      apply ext_prod; intro f g hf hg
      simp only [smul_apply,prod_apply_mul _ _ hf hg,mul_assoc])
    (by
      intro A B B'
      apply ext_prod; intro f g hf hg
      simp only [add_apply,prod_apply_mul _ _ hf hg,mul_add])
    (by
      intro c A B
      apply ext_prod; intro f g hf hg
      simp only [smul_apply,prod_apply_mul _ _ hf hg,mul_left_comm _ c])

@[simp] lemma prodBilin_apply (A : Amp X) (B : Amp Y) : prodBilin A B = A.prod B := rfl

@[simp] lemma zero_prod (B : Amp Y) :
    (0 : Amp X).prod B = 0 :=
  map_zero (prodBilin.flip B : Amp X →ₗ[ℂ] _)

lemma add_prod (A A' : Amp X) (B : Amp Y) :
    (A + A').prod B = A.prod B + A'.prod B :=
  map_add (prodBilin.flip B) A A'

lemma smul_prod (c : ℂ) (A : Amp X) (B : Amp Y) :
    (c • A).prod B = c • A.prod B :=
  map_smul (prodBilin.flip B) c A

lemma neg_prod (A : Amp X) (B : Amp Y) :
    (-A).prod B = -A.prod B :=
  map_neg (prodBilin.flip B) A

lemma sub_prod (A A' : Amp X) (B : Amp Y) :
    (A - A').prod B = A.prod B - A'.prod B :=
  map_sub (prodBilin.flip B) A A'

@[simp] lemma prod_zero (A : Amp X) :
    A.prod (0 : Amp Y) = 0 :=
  map_zero (prodBilin A : Amp Y →ₗ[ℂ] _)

lemma prod_add (A : Amp X) (B B' : Amp Y) :
    A.prod (B + B') = A.prod B + A.prod B' :=
  map_add (prodBilin A) B B'

lemma prod_smul (c : ℂ) (A : Amp X) (B : Amp Y) :
    A.prod (c • B) = c • A.prod B :=
  map_smul (prodBilin A) c B

lemma prod_neg (A : Amp X) (B : Amp Y) :
    A.prod (-B) = -A.prod B :=
  map_neg (prodBilin A) B

lemma prod_sub (A : Amp X) (B B' : Amp Y) :
    A.prod (B - B') = A.prod B - A.prod B' :=
  map_sub (prodBilin A) B B'

lemma prod_point (A : Amp X) (y : Y) :
    A.prod (point y) = A.push (fun x => (x,y)) := by
  apply Amp.ext; intro f hf
  rw [prod_apply _ _ hf,push_apply _ (by fun_prop) hf]
  exact congrArg _ (funext fun x => point_apply _ (by fun_prop))

lemma point_prod (x : X) (B : Amp Y) :
    (point x).prod B = B.push (fun y => (x,y)) := by
  apply Amp.ext; intro f hf
  rw [prod_apply _ _ hf,push_apply _ (by fun_prop) hf, point_apply _ (B.continuous hf)]

lemma point_prod_point (x : X) (y : Y) :
    (point x).prod (point y) = point (x,y) := by
  rw [point_prod,push_point (by fun_prop)]

lemma prod_push {W : Type*} [TopologicalSpace W]
    (A : Amp X) (B : Amp Y) {p : X → Z} {q : Y → W}
    (hp : Continuous p) (hq : Continuous q) :
    (A.push p).prod (B.push q) = (A.prod B).push (fun z => (p z.1,q z.2)) := by
  apply ext_prod; intro f g hf hg
  rw [prod_apply_mul _ _ hf hg, push_apply _ hp hf,push_apply _ hq hg,
    push_apply _ (by fun_prop) (by fun_prop)]
  exact (prod_apply_mul _ _ (hf.comp hp) (hg.comp hq)).symm

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Mirror -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

lemma mirrorAux (h : A.Bound C s) :
    Estimate (fun f => star (A (fun x => star (f x)))) C s := by
  refine ⟨h.nonneg,?_⟩
  intro f hf r hr b
  rw [norm_star]
  exact h.le hf.star hr (fun x hx => by simpa using b x hx)


def mirror (A : Amp X) : Amp X :=
  build (fun f => star (A (fun x => star (f x)))) (by
    constructor
    · intro f g hf hg
      simp only [star_add]
      rw [eval_add _ (by fun_prop) (by fun_prop),star_add]
    · intro c f hf
      simp only [star_mul']
      rw [eval_left _ _ (by fun_prop),star_mul',star_star]
    obtain ⟨_,_,hs,h⟩ := A.bounded
    exact ⟨_,_,hs,mirrorAux h⟩)

lemma mirror_apply (A : Amp X) (hf : Continuous f) :
    A.mirror f = star (A (fun x => star (f x))) := by
  rw [mirror,build_apply _ hf]

lemma Bound.mirror (h : A.Bound C s) : A.mirror.Bound C s := by
  refine ⟨h.nonneg,?_⟩
  intro f hf r hr b
  rw [mirror_apply _ hf]
  exact (mirrorAux h).le hf hr b

lemma Within.mirror (h : A.Within s) : A.mirror.Within s := by
  intro f g hf hg e
  rw [mirror_apply _ hf,mirror_apply _ hg]
  exact congrArg _ (h hf.star hg.star (fun _ hx => congrArg star (e hx)))

@[simp] lemma mirror_mirror (A : Amp X) : A.mirror.mirror = A := by
  apply Amp.ext; intro f hf
  rw [mirror_apply _ hf,mirror_apply _ (by fun_prop)]
  simp only [star_star]

@[simp] lemma mirror_zero : (0 : Amp X).mirror = 0 := by
  apply Amp.ext; intro f hf; rw [mirror_apply _ hf, zero_apply, zero_apply, star_zero]

lemma mirror_add (A B : Amp X) : (A+B).mirror = A.mirror+B.mirror := by
  apply Amp.ext; intro f hf; simp only [mirror_apply _ hf,add_apply,star_add]

lemma mirror_smul (c : ℂ) (A : Amp X) : (c • A).mirror = star c • A.mirror := by
  apply Amp.ext; intro f hf; simp only [mirror_apply _ hf,smul_apply,star_mul']

@[simp] lemma mirror_point (x : X) : (point x).mirror = point x := by
  apply Amp.ext; intro f hf
  rw [mirror_apply _ hf, point_apply _ hf,point_apply _ (by fun_prop),star_star]

lemma mirror_push (A : Amp X) (p : X → Y) : (A.push p).mirror = A.mirror.push p := by
  by_cases hp : Continuous p
  · apply Amp.ext; intro f hf
    rw [mirror_apply _ hf,push_apply _ hp hf,push_apply _ hp (by fun_prop),
      mirror_apply _ (by fun_prop)]
  simp only [push_of_not_continuous _ hp,mirror_zero]

lemma mirror_prod (A : Amp X) (B : Amp Y) :
    (A.prod B).mirror = A.mirror.prod B.mirror := by
  apply ext_prod; intro f g hf hg
  rw [prod_apply_mul _ _ hf hg,mirror_apply _ hf,mirror_apply _ hg,
    mirror_apply _ (by fun_prop)]
  simp only [star_mul']
  exact (congrArg star (prod_apply_mul A B hf.star hg.star)).trans (star_mul' ..)

lemma mirror_weigh (A : Amp X) (hf : Continuous f) :
    (A.weigh f).mirror = A.mirror.weigh (fun x => star (f x)) := by
  apply Amp.ext; intro g hg
  rw [mirror_apply _ hg,weigh_apply _ hf (by fun_prop),
    weigh_apply _ (by fun_prop) hg,mirror_apply _ (by fun_prop)]
  simp only [star_mul',star_star]

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Ring -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open scoped Pointwise
variable {G H : Type*}
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {A B D : Amp G} {s t : Set G} {f g : G → ℂ} {C C' : ℝ}

instance [IsTopologicalGroup G] : One (Amp G) := ⟨point 1⟩

instance [IsTopologicalGroup G] : Mul (Amp G) :=
  ⟨fun A B => (A.prod B).push (fun z => z.1 * z.2)⟩

variable [IsTopologicalGroup G]

lemma point_one : point (1:G) = 1 := rfl

lemma one_apply (hf : Continuous f) : (1 : Amp G) f = f 1 := point_apply 1 hf

lemma mul_def (A B : Amp G) :
    A * B = (A.prod B).push (fun z => z.1 * z.2) := rfl

lemma mul_apply (A B : Amp G) (hf : Continuous f) :
    (A*B) f = A (fun x => B (fun y => f (x*y))) := by
  rw [mul_def,push_apply _ continuous_mul hf,prod_apply _ _ (by fun_prop)]

lemma Bound.mul (h : A.Bound C s) (h' : B.Bound C' t) :
    (A*B).Bound (C*C') (s*t) :=
  ((h.prod h').push _).mono le_rfl (by
    rintro _ ⟨_,⟨hx,hy⟩,rfl⟩
    exact Set.mul_mem_mul hx hy)

lemma Within.mul (h : A.Within s) (h' : B.Within t) :
    (A*B).Within (s*t) :=
  ((h.prod h').push _).mono (by
    rintro _ ⟨_,⟨hx,hy⟩,rfl⟩
    exact Set.mul_mem_mul hx hy)

lemma point_mul (x y : G) : point (x*y) = point x * point y := by
  rw [mul_def, point_prod_point, push_point continuous_mul]

lemma mul_point_push (A : Amp G) (y : G) :
    A * point y = A.push (fun x => x*y) := by
  rw [mul_def,prod_point,push_push _ (by fun_prop) continuous_mul]

lemma point_mul_push (x : G) (A : Amp G) :
    point x * A = A.push (fun y => x*y) := by
  rw [mul_def,point_prod,push_push _ (by fun_prop) continuous_mul]

lemma mul_point_apply (A : Amp G) (y : G) (hf : Continuous f) :
    (A * point y) f = A (fun x => f (x*y)) := by
  rw [mul_point_push,push_apply _ (by fun_prop) hf]

lemma point_mul_apply (x : G) (A : Amp G) (hf : Continuous f) :
    (point x * A) f = A (fun y => f (x*y)) := by
  rw [point_mul_push,push_apply _ (by fun_prop) hf]

instance : Ring (Amp G) where
  one_mul A := by
    rw [← point_one, point_mul_push]
    simp only [one_mul]
    exact A.push_id
  mul_one A := by
    rw [← point_one, mul_point_push]
    simp only [mul_one]
    exact A.push_id
  mul_assoc A B D := by
    apply Amp.ext; intro f hf
    rw [mul_apply _ _ hf, mul_apply A B (D.continuous (hf.comp continuous_mul)), mul_apply _ _ hf]
    refine congrArg _ (funext fun x => ?_)
    rw [mul_apply B D (by fun_prop)]
    simp only [mul_assoc]
  left_distrib _ _ _ := by simp only [mul_def,prod_add,push_add]
  right_distrib _ _ _ := by simp only [mul_def,add_prod,push_add]
  zero_mul _ := by rw [mul_def,zero_prod,push_zero]
  mul_zero _ := by rw [mul_def,prod_zero,push_zero]

instance : Algebra ℂ (Amp G) := Algebra.ofModule
  (by intros; simp only [mul_def,smul_prod,push_smul])
  (by intros; simp only [mul_def,prod_smul,push_smul])

def pointHom : G →* Amp G where
  toFun := point
  map_mul' := point_mul
  map_one' := point_one

lemma mirror_mul (A B : Amp G) : (A*B).mirror = A.mirror * B.mirror := by
  rw [mul_def, mirror_push,mirror_prod,mul_def]

lemma inv_mul_push (A B : Amp G) :
    (A*B).push (·⁻¹) = B.push (·⁻¹) * A.push (·⁻¹) := by
  rw [mul_def,push_push _ continuous_mul continuous_inv, mul_def,
    prod_push _ _ continuous_inv continuous_inv,
    push_push _ (by fun_prop) continuous_mul,
    ← prod_swap A B,push_push _ (by fun_prop) (by fun_prop)]
  simp only [mul_inv_rev,Prod.fst_swap,Prod.snd_swap]

instance : StarRing (Amp G) where
  star A := A.mirror.push (·⁻¹)
  star_involutive A := by
    change (A.mirror.push _).mirror.push _ = _
    rw [mirror_push, mirror_mirror, push_push _ continuous_inv continuous_inv]
    simp only [inv_inv]; exact A.push_id
  star_mul A B := by
    change (A*B).mirror.push _ = _
    rw [mirror_mul, inv_mul_push]
  star_add A B := by
    change (A+B).mirror.push _ = _
    rw [mirror_add,push_add]

lemma star_def (A : Amp G) : star A = A.mirror.push (·⁻¹) := rfl

instance : StarModule ℂ (Amp G) where
  star_smul c A := by rw [star_def,mirror_smul,push_smul,star_def]

lemma star_apply (A : Amp G) (hf : Continuous f) :
    star A f = star (A (fun x => star (f x⁻¹))) := by
  rw [star_def,push_apply _ continuous_inv hf,mirror_apply _ (by fun_prop)]

@[simp] lemma star_point (x : G) : star (point x) = point x⁻¹ := by
  rw [star_def,mirror_point,push_point continuous_inv]

lemma Within.star (h : A.Within s) : (star A).Within (s⁻¹) :=
  (h.mirror.push _).mono (by rintro _ ⟨x,hx,rfl⟩; simpa)

lemma Bound.star (h : A.Bound C s) : (star A).Bound C (s⁻¹) :=
  (h.mirror.push _).mono le_rfl (by rintro _ ⟨x,hx,rfl⟩; simpa)

lemma Within.commute_of_point (h : A.Within s) (e : ∀ x ∈ s, Commute (point x) B) :
    Commute A B := by
  show A*B=B*A
  apply Amp.ext; intro f hf
  rw [mul_apply _ _ hf,mul_apply _ _ hf,B.swap A (by fun_prop)]
  refine h (B.continuous (hf.comp continuous_mul)) (B.continuous (hf.comp (continuous_snd.mul continuous_fst))) (fun x hx => ?_)
  rw [← point_mul_apply _ _ hf, (e x hx).eq, mul_point_apply _ _ hf]

lemma Within.commute (h : A.Within s) (h' : B.Within t)
    (e : ∀ x ∈ s, ∀ y ∈ t, Commute x y) :
    Commute A B :=
  h.commute_of_point fun x hx => (h'.commute_of_point fun y hy =>
    (e x hx y hy).symm.map pointHom).symm

section hom
variable {M : Type*} [FunLike M G H] [MonoidHomClass M G H] {p : M}

lemma push_one (hp : Continuous p) : push p (1 : Amp G) = 1 := by
  rw [← point_one,push_point hp,map_one,point_one]

lemma push_mul (A B : Amp G) (hp : Continuous p) :
    (A*B).push p = A.push p * B.push p := by
  rw [mul_def,push_push _ continuous_mul hp, mul_def, prod_push _ _ hp hp,
    push_push _ (by fun_prop) continuous_mul]
  simp only [map_mul]

lemma push_star (A : Amp G) (hp : Continuous p) :
    (star A).push p = star (A.push p) := by
  rw [star_def,push_push _ continuous_inv hp, star_def, mirror_push,
    push_push _ hp continuous_inv]
  simp only [map_inv]

def pushHom (p : M) (hp : Continuous p) : Amp G →⋆ₐ[ℂ] Amp H where
  __ := pushLinear p
  map_zero' := push_zero p
  map_mul' A B := push_mul A B hp
  map_one' := push_one hp
  commutes' c := by
    change (algebraMap ℂ (Amp G) c).push p = _
    rw [Algebra.algebraMap_eq_smul_one,push_smul,push_one hp,Algebra.algebraMap_eq_smul_one]
  map_star' A := push_star A hp

@[simp] lemma pushHom_apply (hp : Continuous p) (A : Amp G) :
    pushHom p hp A = A.push p := rfl

end hom

section product


omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma cont_inl : Continuous (MonoidHom.inl G H) :=
  continuous_id.prodMk continuous_const

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma cont_inr : Continuous (MonoidHom.inr G H) :=
  continuous_const.prodMk continuous_id


lemma prod_eq_mul (A : Amp G) (B : Amp H) :
    A.prod B = A.push (MonoidHom.inl G H) * B.push (MonoidHom.inr G H) := by
  rw [mul_def, prod_push _ _ cont_inl cont_inr, push_push _ (show Continuous (fun z : G × H => (MonoidHom.inl G H z.1, MonoidHom.inr G H z.2)) from (cont_inl.comp continuous_fst).prodMk (cont_inr.comp continuous_snd)) continuous_mul]
  simp
  exact (A.prod B).push_id.symm

lemma prod_commute (A : Amp G) (B : Amp H) :
    Commute (A.push (MonoidHom.inl G H)) (B.push (MonoidHom.inr G H)) := by
  apply ((within_univ A).push _).commute ((within_univ B).push _)
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
  show (x,1)*(1,y)=(1,y)*(x,1)
  simp

lemma prod_one_one : (1 : Amp G).prod (1 : Amp H) = 1 :=
  point_prod_point 1 1

lemma prod_mul (A D : Amp G) (B E : Amp H) :
    (A*D).prod (B*E) = A.prod B * D.prod E := by
  rw [prod_eq_mul,push_mul _ _ (cont_inl (G := G) (H := H)),push_mul _ _ (cont_inr (G := G) (H := H)),prod_eq_mul,prod_eq_mul,
    mul_assoc, (prod_commute D B).left_comm, ← mul_assoc]

lemma prod_star (A : Amp G) (B : Amp H) :
    (star A).prod (star B) = star (A.prod B) := by
  rw [prod_eq_mul,(prod_commute ..).eq,push_star _ (cont_inl (G := G) (H := H)),push_star _ (cont_inr (G := G) (H := H)),
    prod_eq_mul,star_mul]

end product

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → ℂ}

def mass (A : Amp X) : ℂ := A (fun _ => 1)

lemma eval_const (A : Amp X) (c : ℂ) : A (fun _ => c) = A.mass * c := by
  simpa [mass] using A.eval_right c (continuous_const (y := 1))

@[simp] lemma mass_point (x : X) : (point x).mass = 1 :=
  point_apply x continuous_const


@[simp] lemma mass_zero : (0 : Amp X).mass = 0 := rfl
lemma mass_add (A B : Amp X) : (A+B).mass = A.mass + B.mass := rfl
lemma mass_smul (c : ℂ) (A : Amp X) : (c • A).mass = c*A.mass := rfl

lemma mass_push (A : Amp X) {p : X → Y} (hp : Continuous p) :
    (A.push p).mass = A.mass := A.push_apply hp continuous_const

lemma mass_weigh (A : Amp X) (hf : Continuous f) :
    (A.weigh f).mass = A f := by
  rw [mass,weigh_apply _ hf continuous_const]
  simp only [mul_one]

lemma mass_mirror (A : Amp X) : A.mirror.mass = star A.mass := by
  rw [mass,mirror_apply _ continuous_const]; simp only [star_one, mass]

lemma mass_prod (A : Amp X) (B : Amp Y) : (A.prod B).mass = A.mass * B.mass := by
  rw [mass,prod_apply _ _ continuous_const]
  exact A.eval_const _

end

lemma mass_star (A : Amp G) : (star A).mass = star A.mass := by
  rw [star_def, mass_push _ continuous_inv,mass_mirror]

@[simp] lemma mass_one : (1 : Amp G).mass = 1 := mass_point _

lemma mass_mul (A B : Amp G) : (A*B).mass = A.mass * B.mass := by
  rw [mass,mul_apply _ _ continuous_const, eval_const]; rfl

lemma Within.mul_of_point_mul (h : A.Within s)
    (e : ∀ x ∈ s, point x * B = D) : A * B = A.mass • D := by
  apply Amp.ext; intro f hf
  rw [smul_apply, ← eval_const, mul_apply _ _ hf]
  refine h (B.continuous (hf.comp continuous_mul)) continuous_const fun x hx => ?_
  rw [← point_mul_apply _ _ hf,e x hx]

lemma Within.mul_of_mul_point (h : A.Within s)
    (e : ∀ x ∈ s, B * point x = D) : B * A = A.mass • D := by
  apply Amp.ext; intro f hf
  rw [smul_apply, ← eval_const, mul_apply _ _ hf, B.swap A (by fun_prop)]
  refine h (B.continuous (hf.comp (continuous_snd.mul continuous_fst))) continuous_const fun x hx => ?_
  rw [← mul_point_apply _ _ hf,e x hx]

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Basic -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open scoped Pointwise
variable {G H : Type*}
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {A B D : Amp G} {s t : Set G} {f g : G → ℂ} {C C' : ℝ}


def act [IsTopologicalGroup G] (A : Amp G) (f : G → ℂ) (x : G) : ℂ :=
  A (fun y => f (x*y))

variable [IsTopologicalGroup G]

lemma point_mul_apply_act (x : G) (A : Amp G) (hf : Continuous f) :
    (point x * A) f = A.act f x :=
  point_mul_apply _ _ hf

@[simp] lemma act_eval_one (A : Amp G) (f : G → ℂ) : A.act f 1 = A f := by
  simp only [act,one_mul]

lemma act_eq (A : Amp G) (f : G → ℂ) (x : G) :
    A.act f x = A (fun y => f (x*y)) := rfl

lemma mul_apply_act (A B : Amp G) (hf : Continuous f) :
    (A*B) f = A (B.act f) := mul_apply _ _ hf

lemma point_act (y : G) (hf : Continuous f) (x : G) :
    (point y).act f x = f (x*y) :=
  point_apply _ (by fun_prop)

lemma one_act (hf : Continuous f) : (1 : Amp G).act f = f := by
  ext x
  rw [← point_one, point_act _ hf, mul_one]

lemma mul_act (A B : Amp G) (hf : Continuous f) :
    (A*B).act f = A.act (B.act f) := by
  funext x
  rw [act_eq, mul_apply _ _ (by fun_prop), act_eq]
  simp only [act_eq, mul_assoc]

lemma continuous_act_comp (A : Amp G) {X : Type*} [TopologicalSpace X]
    {F : X → G → ℂ} {p : X → G}
    (h : Continuous fun z : X × G => F z.1 z.2)
    (hp : Continuous p) :
    Continuous fun x => A.act (F x) (p x) :=
  A.continuous (h.comp (continuous_fst.prodMk ((hp.comp continuous_fst).mul continuous_snd)))

lemma continuous_act (A : Amp G) (hf : Continuous f) : Continuous (A.act f) :=
  A.continuous (hf.comp continuous_mul)

lemma zero_act (f : G → ℂ) : (0 : Amp G).act f = 0 := rfl

lemma add_act (A B : Amp G) (f : G → ℂ) : (A+B).act f = A.act f + B.act f := rfl

lemma smul_act (c : ℂ) (A : Amp G) (f : G → ℂ) : (c • A).act f = c • A.act f := rfl

lemma neg_act (A : Amp G) (f : G → ℂ) : (-A).act f = -A.act f := rfl

lemma sub_act (A B : Amp G) (f : G → ℂ) : (A-B).act f = A.act f - B.act f := rfl

@[simp] lemma act_zero (A : Amp G) : A.act 0 = 0 := funext fun _ => A.eval_zero

lemma act_add (A : Amp G) (hf : Continuous f) (hg : Continuous g) :
    A.act (f+g) = A.act f + A.act g := funext fun _ =>
  A.eval_add (hf.comp (continuous_const.mul continuous_id))
    (hg.comp (continuous_const.mul continuous_id))

lemma act_smul (A : Amp G) (c : ℂ) (hf : Continuous f) :
    A.act (c • f) = c • A.act f := funext fun _ =>
  A.eval_left c (hf.comp (continuous_const.mul continuous_id))

lemma act_neg (A : Amp G) (hf : Continuous f) :
    A.act (-f) = -A.act f := funext fun _ =>
  A.eval_neg (hf.comp (continuous_const.mul continuous_id))

lemma act_sub (A : Amp G) (hf : Continuous f) (hg : Continuous g) :
    A.act (f-g) = A.act f - A.act g := funext fun _ =>
  A.eval_sub (hf.comp (continuous_const.mul continuous_id))
    (hg.comp (continuous_const.mul continuous_id))


def action : Amp G →ₐ[ℂ] Module.End ℂ C(G,ℂ) where
  toFun A :=
    { toFun := fun f => ⟨A.act f, A.continuous_act f.continuous⟩
      map_add' := fun f g => DFunLike.coe_injective (A.act_add f.continuous g.continuous)
      map_smul' := fun c f => DFunLike.coe_injective (A.act_smul c f.continuous) }
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' A B := LinearMap.ext fun f => DFunLike.coe_injective (mul_act A B f.continuous)
  map_one' := LinearMap.ext fun f => DFunLike.coe_injective (one_act f.continuous)
  commutes' c := LinearMap.ext fun f => DFunLike.coe_injective (by
    change (algebraMap ℂ (Amp G) c).act f = c • (f : G → ℂ)
    rw [Algebra.algebraMap_eq_smul_one, smul_act, one_act f.continuous])

lemma action_apply (A : Amp G) (f : C(G,ℂ)) :
    ⇑(action A f) = A.act f := rfl

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Rough -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open Set Filter Topology
open scoped Pointwise
open XL.Auto GL2

namespace Amp

variable {F : Type*} [NormedField F] {G : Type*} [TopologicalSpace G] [Group G]
  [IsTopologicalGroup G] {A B : Amp G} {t : GL2 F → G}

def fluct (g : GL2 F) : ℝ := ‖g.a - 1‖ + ‖g.b‖ + ‖g.c‖ + ‖g.d - 1‖

lemma fluct_nonneg (g : GL2 F) : 0 ≤ fluct g := by unfold fluct; positivity


def Rough (A : Amp G) (t : GL2 F → G) : Prop :=
  ∃ (C : ℝ) (_ : 0 ≤ C) (K : Set G), IsCompact K ∧
    ∀ᶠ h in 𝓝 (1:GL2 F), (point (t h) * A - A).Bound (C * fluct h) K

lemma Rough.mul (h : A.Rough t) (B : Amp G) : (A * B).Rough t := by
  obtain ⟨C,hC,K,hK,H⟩ := h
  obtain ⟨D,U,hU,d⟩ := B.bounded
  refine ⟨C * D, mul_nonneg hC d.nonneg, K * U, hK.mul hU, ?_⟩
  filter_upwards [H] with g hg
  rw [← mul_assoc, ← sub_mul, mul_right_comm]
  exact hg.mul d

lemma Rough.push {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M : Type*} [FunLike M G H] [MonoidHomClass M G H] {p : M} (h : A.Rough t)
    (hp : Continuous p) : (A.push p).Rough (fun g ↦ p (t g)) := by
  obtain ⟨C,hC,K,hK,r⟩ := h
  refine ⟨C,hC,_,hK.image hp,?_⟩
  filter_upwards [r] with g hg
  rw [← push_point hp, ← push_mul _ _ hp, ← push_sub]
  exact hg.push _

lemma Rough.zero (t : GL2 F → G) : (0 : Amp G).Rough t :=
  ⟨0, le_rfl, ∅, isCompact_empty, Eventually.of_forall fun _ ↦ by simpa using bound_zero _⟩

lemma Rough.smul (h : A.Rough t) (c : ℂ) : (c • A).Rough t := by
  simpa using h.mul (c • 1)

lemma Rough.add (h : A.Rough t) (h' : B.Rough t) : (A + B).Rough t := by
  obtain ⟨C,hC,K,hK,r⟩ := h
  obtain ⟨D,hD,U,hU,r'⟩ := h'
  refine ⟨C + D, add_nonneg hC hD, _, hK.union hU, ?_⟩
  filter_upwards [r, r'] with g hg hg'
  rw [mul_add, add_sub_add_comm, add_mul]
  exact (hg.mono le_rfl subset_union_left).add (hg'.mono le_rfl subset_union_right)
end Amp
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Entry -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]



def Glossy {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : GL2 𝕜 → F) : Prop :=
  ∀ g, ∃ F' : (Fin 2 → Fin 2 → 𝕜) → F, ContDiffAt ℝ 1 F' (show (Fin 2 → Fin 2 → 𝕜) from mat g) ∧ ∀ᶠ x in 𝓝 g, f x = F' (mat x)

private def entries (g : GL2 𝕜) : (Fin 2 → Fin 2 → 𝕜) := mat g

private lemma continuous_entries : Continuous (entries (𝕜 := 𝕜)) := continuous_mat

private def cross (p : (Fin 2 → Fin 2 → 𝕜) × (Fin 2 → Fin 2 → 𝕜)) : (Fin 2 → Fin 2 → 𝕜) :=
  fun i j ↦ p.1 i 0 * p.2 0 j + p.1 i 1 * p.2 1 j

private lemma entries_mul (g h : GL2 𝕜) : entries (g*h) = cross (entries g, entries h) := by
  funext i j
  simp [entries, cross, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cross_contDiff : ContDiff ℝ 1 (cross (𝕜 := 𝕜)) := by
  unfold cross; fun_prop

private lemma entries_dist (g : GL2 𝕜) :
    dist (entries g) (entries 1) ≤ Amp.fluct g := by
  rw [dist_eq_norm]
  simp_rw [pi_norm_le_iff_of_nonneg (Amp.fluct_nonneg g)]
  intro i j
  change ‖mat g i j - mat 1 i j‖ ≤ Amp.fluct g
  have := norm_nonneg (g.a-1)
  have := norm_nonneg g.b
  have := norm_nonneg g.c
  have := norm_nonneg (g.d-1)
  fin_cases i <;> fin_cases j <;> simp [Amp.fluct] <;> linarith

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : GL2 𝕜 → F}

lemma Glossy.continuous (h : Glossy f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨s, hs, e⟩ := h g
  exact (hs.continuousAt.comp continuous_entries.continuousAt).congr (e.mono fun _ ↦ Eq.symm)

private lemma Glossy.local_estimate (hf : Glossy f) (g : GL2 𝕜) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : GL2 𝕜 × GL2 𝕜 in 𝓝 (1,g),
      ‖f (p.1⁻¹*p.2) - f p.2‖ ≤ C * Amp.fluct p.1 := by
  obtain ⟨s, hs, e⟩ := hf g
  have h : ContDiffAt ℝ 1 (s ∘ cross) (entries 1, entries g) :=
    ContDiffAt.comp _ (by rw [← entries_mul, one_mul]; exact hs) cross_contDiff.contDiffAt
  obtain ⟨C,U,hU,L⟩ := h.exists_lipschitzOnWith
  refine ⟨C, C.2, ?_⟩
  have hx : Tendsto Prod.snd (𝓝 ((1:GL2 𝕜),g)) (𝓝 g) := continuous_snd.continuousAt
  have hy : Tendsto (fun p ↦ p.1⁻¹ * p.2) (𝓝 ((1:GL2 𝕜),g)) (𝓝 g) := by
    simpa using! (continuous_fst.inv.mul continuous_snd).tendsto ((1:GL2 𝕜),g)
  have he := (continuous_entries.tendsto g).comp hy
  filter_upwards [hy.eventually e, hx.eventually e, (tendsto_const_nhds.prodMk_nhds he) hU,
    (((continuous_entries.comp continuous_fst).tendsto ((1:GL2 𝕜),g)).prodMk_nhds he) hU]
    with ⟨u,x⟩ ey ex my mx
  dsimp at ey ex
  simp only [mem_preimage, Function.comp_apply] at my mx
  have b := L.dist_le_mul _ my _ mx
  simp only [Function.comp_apply, ← entries_mul, one_mul, mul_inv_cancel_left,
    Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at b
  rw [ey, ex, ← dist_eq_norm]
  exact b.trans (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le (entries_dist u)) C.2)

lemma Glossy.estimate (hf : Glossy f) {K : Set (GL2 𝕜)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 (1:GL2 𝕜), ∀ x ∈ K,
      ‖f (u⁻¹*x) - f x‖ ≤ C * Amp.fluct u := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, .of_forall fun _ _ h ↦ h.elim⟩
  · rintro s t h ⟨c,hc,b⟩
    exact ⟨c,hc,b.mono fun _ h' _ hx ↦ h' _ (h hx)⟩
  · rintro s t ⟨c,hc,b⟩ ⟨d,hd,e⟩
    refine ⟨max c d, hc.trans (le_max_left ..), ?_⟩
    filter_upwards [b,e] with u hu hu' x hx
    rcases hx with h|h
    · exact (hu x h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Amp.fluct_nonneg _))
    · exact (hu' x h).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Amp.fluct_nonneg _))
  · intro g _
    obtain ⟨c,hc,b⟩ := hf.local_estimate g
    rw [nhds_prod_eq] at b
    obtain ⟨s,hs,t,ht,h⟩ := mem_prod_iff.mp b
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, c, hc,
      (eventually_mem_set.mpr hs).mono fun u hu x hx ↦ h (a := (u,x)) ⟨hu,hx⟩⟩

lemma glossy_const (c : F) : Glossy (fun _ : GL2 𝕜 ↦ c) :=
  fun _ ↦ ⟨fun _ ↦ c, contDiffAt_const, .of_forall fun _ ↦ rfl⟩

lemma Glossy.prodMk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : GL2 𝕜 → E} (hf : Glossy f) (ht : Glossy t) : Glossy (fun x ↦ (f x, t x)) := by
  intro g
  obtain ⟨s,hs,b⟩ := hf g
  obtain ⟨u,hu,c⟩ := ht g
  exact ⟨_, hs.prodMk hu, (b.and c).mono fun _ h ↦ Prod.ext h.1 h.2⟩

lemma Glossy.post {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : Glossy f) (q : F → E) (hq : ∀ g, ContDiffAt ℝ 1 q (f g)) :
    Glossy (fun x ↦ q (f x)) := by
  intro g
  obtain ⟨s,hs,b⟩ := hf g
  specialize hq g
  rw [b.self_of_nhds] at hq
  exact ⟨_, hq.comp (entries g) hs, b.mono fun _ ↦ congrArg q⟩

end

lemma glossy_normdet : Glossy (fun g : GL2 𝕜 ↦ ‖(det g : 𝕜)‖) := by
  have hd : Glossy (fun g : GL2 𝕜 ↦ (det g : 𝕜)) := fun g ↦
    ⟨fun m ↦ m 0 0 * m 1 1 - m 0 1 * m 1 0, by fun_prop, .of_forall val_det⟩
  exact hd.post norm (fun g ↦ contDiffAt_id.norm 𝕜 (det g).ne_zero)

lemma glossy_radial : Glossy (radial (𝕜 := 𝕜)) := by
  have h : Glossy (fun g : GL2 𝕜 ↦ ‖g.a‖^2 + ‖g.b‖^2 + (‖g.c‖^2 + ‖g.d‖^2)) :=
    fun g ↦ ⟨fun m ↦ ‖m 0 0‖^2 + ‖m 0 1‖^2 + (‖m 1 0‖^2 + ‖m 1 1‖^2),
      by
        apply ContDiffAt.add
        all_goals apply ContDiffAt.add
        all_goals apply ContDiffAt.norm_sq 𝕜; fun_prop, .of_forall fun _ ↦ rfl⟩
  exact (h.prodMk glossy_normdet).post (fun p ↦ p.1 / p.2)
    (fun g ↦ contDiffAt_fst.div contDiffAt_snd (det_norm_pos g).ne')

lemma glossy_depth : Glossy (depth (𝕜 := 𝕜)) :=
  glossy_normdet.post (fun x ↦ dim 𝕜 / 2 * Real.log x)
    (fun g ↦ contDiffAt_const.mul (contDiffAt_id.log (det_norm_pos g).ne'))

lemma glossy_recipe (h : Knob) (p : Profile) {α : GL2 𝕜 → ℂ} (hα : Glossy α) :
    Glossy (recipe h p α) := by
  have hc := glossy_depth (𝕜 := 𝕜) |>.post h.curve
    (fun _ ↦ (h.curve_smooth.of_le (by simp)).contDiffAt)
  have hp := glossy_radial (𝕜 := 𝕜) |>.post p
    (fun _ ↦ (p.smooth.of_le (by simp)).contDiffAt)
  exact ((hc.prodMk hp).prodMk hα).post
    (fun x ↦ Complex.ofRealCLM x.1.1 * Complex.ofRealCLM x.1.2 * x.2) (by intro; fun_prop)

lemma glossy_spin : Glossy spin := by
  let cast := Complex.ofRealCLM
  have n : Glossy (fun g : GL2 ℝ ↦
      cast g.a + cast g.d + (cast g.c - cast g.b) * Complex.I) :=
    fun _ ↦ ⟨fun m ↦ cast (m 0 0) + cast (m 1 1) + (cast (m 1 0) - cast (m 0 1)) * Complex.I,
      by fun_prop, .of_forall fun _ ↦ rfl⟩
  refine (n.prodMk glossy_normdet).post (fun x ↦ x.1 / cast (Real.sqrt x.2)) (fun g ↦ ?_)
  simp only [cast, Complex.ofRealCLM_apply, div_eq_mul_inv, ← Complex.ofReal_inv]
  apply ContDiffAt.mul contDiffAt_fst
  refine cast.contDiff.comp_contDiffAt _ (f := fun x : ℂ × ℝ ↦ (Real.sqrt x.2)⁻¹) ?_
  exact (contDiffAt_snd.sqrt (det_norm_pos g).ne').inv
    (Real.sqrt_pos.mpr (det_norm_pos g)).ne'

lemma glossy_onPos {α : GL2 ℝ → ℂ} (h : Glossy α) : Glossy (onPos α) := by
  intro g
  by_cases hp : g ∈ pos ℝ
  · obtain ⟨s,hs,e⟩ := h g
    refine ⟨s,hs,?_⟩
    filter_upwards [e, Components.clopen_pos.2.mem_nhds hp] with x hx hx'
    rw [onPos, ite_eq_left (pos_real.mp hx'), hx]
  · refine ⟨fun _ ↦ 0, contDiffAt_const, ?_⟩
    filter_upwards [Components.clopen_pos.1.isOpen_compl.mem_nhds hp] with x hx
    rw [onPos, ite_eq_right (mt pos_real.mpr hx)]

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Triangle -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]


def ray (𝕜 : Type) [RCLike 𝕜] (x : ℝ) : 𝕜ˣ :=
  Units.mk0 (Real.exp (x / dim 𝕜) : 𝕜) (by simp)

lemma val_ray (x : ℝ) : (ray 𝕜 x : 𝕜) = Real.exp (x / dim 𝕜) := rfl

lemma norm_ray (x : ℝ) : ‖(ray 𝕜 x : 𝕜)‖ = Real.exp (x / dim 𝕜) := by simp [val_ray]

lemma conj_ray (x : ℝ) : conj (ray 𝕜 x : 𝕜) = (ray 𝕜 x : 𝕜) := by simp [val_ray]

lemma ray_zero : ray 𝕜 0 = (1 : 𝕜ˣ) := Units.ext (by simp [val_ray])

lemma ray_add (x y : ℝ) : ray 𝕜 (x+y) = (ray 𝕜 x : 𝕜ˣ) * ray 𝕜 y :=
  Units.ext (by simp [val_ray, add_div, Real.exp_add])

lemma ray_neg (x : ℝ) : ray 𝕜 (-x) = (ray 𝕜 x : 𝕜ˣ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ray_add, neg_add_cancel, ray_zero])

lemma square_ray (x : ℝ) : IsSquare (ray 𝕜 x : 𝕜) :=
  ⟨ray 𝕜 (x/2), by rw [← Units.val_mul, ← ray_add, add_halves]⟩

lemma ray_continuous : Continuous (ray 𝕜) := by
  rw [Units.continuous_iff]
  constructor <;> simp only [Function.comp_def, ← ray_neg, val_ray] <;> fun_prop




def tri (z t : ℝ) (u : 𝕜) : GL2 𝕜 :=
  scalar (ray 𝕜 (z-t/2)) * diagA (ray 𝕜 t) * upper u

lemma tri_a (z t : ℝ) (u : 𝕜) : (tri z t u).a = ray 𝕜 (z+t/2) := by
  simp [tri, ← Units.val_mul, ← ray_add, show z - t/2 + t = z + t/2 by ring]

lemma tri_b (z t : ℝ) (u : 𝕜) : (tri z t u).b = (ray 𝕜 (z+t/2) : 𝕜) * u := by
  simp [tri, ← Units.val_mul, ← ray_add, show z - t/2 + t = z + t/2 by ring]

lemma tri_c (z t : ℝ) (u : 𝕜) : (tri z t u).c = 0 := by simp [tri]

lemma tri_d (z t : ℝ) (u : 𝕜) : (tri z t u).d = ray 𝕜 (z-t/2) := by simp [tri]

lemma tri_zero : tri 0 0 (0 : 𝕜) = 1 := by simp [tri, ray_zero]

lemma tri_det (z t : ℝ) (u : 𝕜) : det (tri z t u) = ray 𝕜 (2*z) := by
  simp [tri, sq, ← ray_add]
  ring_nf

lemma tri_pos (z t : ℝ) (u : 𝕜) : tri z t u ∈ pos 𝕜 := by
  rw [pos_iff, tri_det]
  exact square_ray _

lemma tri_continuous : Continuous (fun p : (ℝ × ℝ) × 𝕜 ↦ tri p.1.1 p.1.2 p.2) :=
  ((GL2.continuous_scalar.comp (ray_continuous.comp (continuous_fst.fst.sub (continuous_fst.snd.div_const 2)))).mul
    (GL2.continuous_diagA.comp (ray_continuous.comp continuous_fst.snd))).mul
    (GL2.continuous_upper.comp continuous_snd)

lemma upper_mul_tri (z t : ℝ) (u v : 𝕜) :
    upper v * tri z t u = tri z t ((ray 𝕜 (-t) : 𝕜) * v + u) := by
  apply GL2.ext <;> simp [tri_a, tri_b, tri_c, tri_d]
  rw [mul_add, ← mul_assoc, ← Units.val_mul, ← ray_add, show z+t/2 + -t = z - t/2 by ring]
  ring

lemma diagA_mul_tri (z t s : ℝ) (u : 𝕜) :
    diagA (ray 𝕜 s) * tri z t u = tri (z+s/2) (s+t) u := by
  unfold tri
  rw [← mul_assoc, ← mul_assoc, ← (scalar_commute _ _).eq, mul_assoc (scalar _) _ (diagA _),
    ← map_mul, ← ray_add]
  rw [show z+s/2-(s+t)/2=z-t/2 by ring]

lemma scalar_mul_tri (z t s : ℝ) (u : 𝕜) :
    scalar (ray 𝕜 s) * tri z t u = tri (s+z) t u := by
  unfold tri
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← ray_add, add_sub_assoc]

lemma tri_mul (z t s r : ℝ) (u v : 𝕜) :
    tri z t u * tri s r v = tri (z+s) (t+r) ((ray 𝕜 (-r) : 𝕜) * u + v) := by
  rw [tri, mul_assoc, upper_mul_tri, mul_assoc, diagA_mul_tri, scalar_mul_tri]
  rw [show z-t/2+(s+t/2)=z+s by ring]

lemma tri_inv (z t : ℝ) (u : 𝕜) :
    (tri z t u)⁻¹ = tri (-z) (-t) (-((ray 𝕜 t : 𝕜) * u)) :=
  (eq_inv_of_mul_eq_one_right (by simp [tri_mul, tri_zero])).symm

lemma depth_tri (z t : ℝ) (u : 𝕜) : depth (tri z t u) = z := by
  rw [depth, tri_det, norm_ray, Real.log_exp]
  have := (dim_pos 𝕜).ne'
  field_simp

def rowSize (g : GL2 𝕜) : ℝ := ‖g.c‖^2 + ‖g.d‖^2

lemma rowSize_pos (g : GL2 𝕜) : 0 < rowSize g := by
  by_cases hc : g.c = 0
  · have hd : g.d ≠ 0 := fun h ↦ (det g).ne_zero (by simp [val_det, hc, h])
    unfold rowSize
    positivity
  unfold rowSize
  positivity

lemma rowSize_tri (z t : ℝ) (u : 𝕜) :
    rowSize (tri z t u) = Real.exp ((2*z-t) / dim 𝕜) := by
  simp [rowSize, tri_c, tri_d, norm_ray, pow_two, ← Real.exp_add]
  ring

lemma gram_tri (z t : ℝ) (u : 𝕜) : gram (tri z t u) 0 1 = (ray 𝕜 (2*z) : 𝕜) * u := by
  simp [gram, Matrix.mul_apply, Fin.sum_univ_two, tri_b, tri_c, tri_d, conj_ray]
  rw [mul_right_comm, ← Units.val_mul, ← ray_add]
  ring_nf

lemma rowSize_mul_orth (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    rowSize (g*k) = rowSize g := by
  have h := congrArg (fun m ↦ m 1 1) (gram_mul_orth g hk)
  simp only [gram_11, RCLike.ofReal_inj] at h
  exact h

def coords (g : GL2 𝕜) : (ℝ × ℝ) × 𝕜 :=
  ((depth g, 2 * depth g - dim 𝕜 * Real.log (rowSize g)),
    gram g 0 1 / (ray 𝕜 (2 * depth g) : 𝕜))

lemma coords_mul_orth (g : GL2 𝕜) {k : GL2 𝕜} (hk : k ∈ orth 𝕜) :
    coords (g*k) = coords g := by
  simp [coords, depth_mul, depth_orth hk, rowSize_mul_orth _ hk, gram_mul_orth _ hk]

lemma coords_tri (z t : ℝ) (u : 𝕜) :
    coords (tri z t u) = ((z,t),u) := by
  rw [coords, depth_tri, rowSize_tri, Real.log_exp,
    mul_div_cancel₀ _ (dim_pos 𝕜).ne', sub_sub_cancel, gram_tri]
  rw [mul_div_cancel_left₀ _ (ray 𝕜 _).ne_zero]

lemma continuous_coords : Continuous (coords (𝕜 := 𝕜)) := by
  have hrow : Continuous (rowSize (𝕜 := 𝕜)) := (GL2.continuous_c.norm.pow 2).add (GL2.continuous_d.norm.pow 2)
  have hgram : Continuous (fun g : GL2 𝕜 ↦ gram g 0 1) :=
    (continuous_apply 1).comp ((continuous_apply 0).comp (GL2.continuous_mat.mul (continuous_star.comp GL2.continuous_mat)))
  exact (depth_continuous.prodMk ((continuous_const.mul depth_continuous).sub
    (continuous_const.mul (hrow.log fun g => (rowSize_pos g).ne')))).prodMk
    (hgram.div (Units.continuous_val.comp (ray_continuous.comp (continuous_const.mul depth_continuous)))
      fun g => (ray 𝕜 _).ne_zero)

lemma gram_eq_of_coords {g h : GL2 𝕜} (e : coords g = coords h) : gram g = gram h := by
  simp only [coords, Prod.mk.injEq] at e
  obtain ⟨⟨ez,et⟩,eu⟩ := e
  rw [ez] at et eu
  have er := Real.log_injOn_pos (rowSize_pos g) (rowSize_pos h)
    (mul_left_cancel₀ (dim_pos 𝕜).ne' (sub_right_injective et))
  have e11 : gram g 1 1 = gram h 1 1 := by
    rw [gram_11, gram_11]; exact congrArg (RCLike.ofReal (K := 𝕜)) er
  have e01 : gram g 0 1 = gram h 0 1 := div_left_inj₀ (ray 𝕜 _).ne_zero |>.mp eu
  have herm (a : GL2 𝕜) : (gram a).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self _
  have e10 : gram g 1 0 = gram h 1 0 := by
    rw [← (herm g).apply, ← (herm h).apply, e01]
  have ed : (gram g).det = (gram h).det := by
    rw [gram_det, gram_det, det_norm_eq, det_norm_eq, ez]
  rw [Matrix.det_fin_two, Matrix.det_fin_two, e11, e01, e10, sub_left_inj] at ed
  have hn : gram h 1 1 ≠ 0 := by
    rw [gram_11]
    exact_mod_cast (rowSize_pos h).ne'
  have e00 := mul_right_cancel₀ hn ed
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

def panel (g : GL2 𝕜) : GL2 𝕜 :=
  tri (coords g).1.1 (coords g).1.2 (coords g).2

lemma panel_tri (z t : ℝ) (u : 𝕜) : panel (tri z t u) = tri z t u := by
  simp [panel, coords_tri]

lemma panel_orth (g : GL2 𝕜) : (panel g)⁻¹ * g ∈ orth 𝕜 :=
  gram_eq_implies <| gram_eq_of_coords <| by rw [panel, coords_tri]

lemma panel_pos (g : GL2 𝕜) : panel g ∈ pos 𝕜 := tri_pos _ _ _

lemma panel_rots {g : GL2 𝕜} (hg : g ∈ pos 𝕜) : (panel g)⁻¹ * g ∈ rots 𝕜 :=
  rots_iff.mpr ⟨panel_orth _, mul_mem (inv_mem (panel_pos _)) hg⟩

lemma exists_tri_rots {g : GL2 𝕜} (hg : g ∈ pos 𝕜) :
    ∃ z t u k, k ∈ rots 𝕜 ∧ g = tri z t u * k :=
  ⟨_, _, _, _, panel_rots hg, (mul_inv_cancel_left (panel g) g).symm⟩

lemma continuous_panel : Continuous (panel (𝕜 := 𝕜)) :=
  tri_continuous.comp continuous_coords

def hall (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL2 𝕜) where
  carrier := {g | ∃ z t u, g = tri z t u}
  one_mem' := ⟨_, _, _, tri_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨z,t,u,rfl⟩ ⟨z',t',u',rfl⟩
    exact ⟨_, _, _, tri_mul ..⟩
  inv_mem' := by
    rintro _ ⟨z,t,u,rfl⟩
    exact ⟨_, _, _, tri_inv ..⟩

def hallHomeo : ((ℝ × ℝ) × 𝕜) ≃ₜ hall 𝕜 where
  toFun x := ⟨tri x.1.1 x.1.2 x.2, _, _, _, rfl⟩
  invFun x := coords x
  continuous_toFun := tri_continuous.subtype_mk _
  continuous_invFun := continuous_coords.comp continuous_subtype_val
  left_inv x := coords_tri ..
  right_inv := by
    rintro ⟨_,z,t,u,rfl⟩
    exact Subtype.ext (panel_tri ..)

instance : LocallyCompactSpace (hall 𝕜) :=
  hallHomeo.locallyCompactSpace_iff.mp inferInstance

lemma hall_pos : hall 𝕜 ≤ pos 𝕜 := by
  rintro _ ⟨z,t,u,rfl⟩
  exact tri_pos ..



def stage : (hall 𝕜 × rots 𝕜) ≃ₜ pos 𝕜 where
  toFun p := ⟨p.1 * ((p.2 : GL2 𝕜)⁻¹),
    mul_mem (hall_pos p.1.2) (inv_mem p.2.2.2)⟩
  invFun g := (⟨panel g, _, _, _, rfl⟩, ⟨_, inv_mem (panel_rots g.2)⟩)
  left_inv := by
    rintro ⟨⟨_,z,t,u,rfl⟩, ⟨k,hk⟩⟩
    have e : panel (tri z t u * k⁻¹) = tri z t u := by
      simp [panel, coords_mul_orth _ (inv_mem hk.1), coords_tri]
    refine Prod.ext (Subtype.ext e) (Subtype.ext ?_)
    change ((panel (tri z t u * k⁻¹))⁻¹ * (tri z t u * k⁻¹))⁻¹ = k
    rw [e, inv_mul_cancel_left, inv_inv]
  right_inv g := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun :=
    ((continuous_panel.comp continuous_subtype_val).subtype_mk _).prodMk
    ((((continuous_panel.comp continuous_subtype_val).inv.mul continuous_subtype_val).inv).subtype_mk _)

lemma radial_tri (z t : ℝ) (u : 𝕜) :
    radial (tri z t u) = 2 * Real.cosh (t / dim 𝕜) + Real.exp (t / dim 𝕜) * ‖u‖ ^ 2 := by
  simp only [radial, tri_a, tri_b, tri_c, tri_d, norm_zero, tri_det, norm_mul, norm_ray, mul_pow]
  have ea : Real.exp ((z+t/2) / dim 𝕜) ^ 2 =
      Real.exp (2*z / dim 𝕜) * Real.exp (t / dim 𝕜) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have ed : Real.exp ((z-t/2) / dim 𝕜) ^ 2 =
      Real.exp (2*z / dim 𝕜) * Real.exp (-(t / dim 𝕜)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [ea, ed, Real.cosh_eq, div_eq_iff (Real.exp_ne_zero _)]
  ring

lemma radial_tri_ray (z t : ℝ) (u : 𝕜) :
    radial (tri z t ((ray 𝕜 (-(t/2)) : 𝕜) * u)) =
      2 * Real.cosh (t / dim 𝕜) + ‖u‖ ^ 2 := by
  rw [radial_tri, norm_mul, mul_pow, norm_ray, ← mul_assoc, sq (Real.exp (-(t/2) / dim 𝕜)),
    ← Real.exp_add, ← Real.exp_add]
  ring_nf
  simp

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Spin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

lemma dim_real : dim ℝ = 1 := by simp [dim]

lemma dim_complex : dim ℂ = 2 := by simp [dim]

lemma rots_real_det {k : GL2 ℝ} (hk : k ∈ rots ℝ) : det k = 1 :=
  Units.ext <| by simpa [Real.norm_eq_abs, abs_of_pos (pos_real.mp hk.2)] using orth_det hk.1

lemma rots_a {k : GL2 ℝ} (hk : k ∈ rots ℝ) : k.a = k.d := by
  have h := congrArg (fun m ↦ m 1 1) (orth_inv hk.1)
  simpa [inv_d, rots_real_det hk] using h

lemma rots_b {k : GL2 ℝ} (hk : k ∈ rots ℝ) : k.b = -k.c := by
  have h := congrArg (fun m ↦ m 1 0) (orth_inv hk.1)
  simpa [inv_c, rots_real_det hk] using h.symm

def letter (g : GL2 ℝ) : ℂ := g.c * Complex.I + g.d

lemma letter_norm_sq (g : GL2 ℝ) : ‖letter g‖^2 = rowSize g := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, letter, rowSize, pow_two, add_comm]

lemma letter_ne (g : GL2 ℝ) : letter g ≠ 0 := by
  intro h
  have b := rowSize_pos g
  simp [← letter_norm_sq, h] at b

lemma letter_mul (g : GL2 ℝ) {k : GL2 ℝ} (hk : k ∈ rots ℝ) :
    letter (g*k) = letter g * letter k := by
  apply Complex.ext <;> simp [letter, rots_a hk, rots_b hk] <;> ring

lemma letter_one : letter 1 = 1 := by simp [letter]

lemma letter_inv {k : GL2 ℝ} (hk : k ∈ rots ℝ) : letter (k⁻¹) = (letter k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← letter_mul _ hk, inv_mul_cancel, letter_one])

lemma letter_conj {k : GL2 ℝ} (hk : k ∈ rots ℝ) : conj (letter k) = (letter k)⁻¹ := by
  rw [← letter_inv hk]
  simp [letter, inv_c, inv_d, rots_real_det hk, rots_a hk]

lemma spin_left (g : GL2 ℝ) {k : GL2 ℝ} (hk : k ∈ rots ℝ) :
    spin (k*g) = letter k * spin g := by
  rw [spin, spin, map_mul, rots_real_det hk, one_mul, ← mul_div_assoc]
  congr 1
  apply Complex.ext <;> simp [letter, rots_a hk, rots_b hk] <;> ring

lemma spin_ne {g : GL2 ℝ} (hg : g ∈ pos ℝ) : spin g ≠ 0 := by
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (det_norm_pos g)).ne')
  intro h
  have ha : g.a = -g.d := eq_neg_of_add_eq_zero_left (by simpa using congrArg Complex.re h)
  have hc : g.c = g.b := sub_eq_zero.mp (by simpa using congrArg Complex.im h)
  have p := pos_real.mp hg
  rw [val_det, ha, hc] at p
  nlinarith [sq_nonneg g.d, sq_nonneg g.b]

lemma spin_snap (g : GL2 ℝ) : spin (snap g) = spin g := by
  rw [spin, det_snap]
  simp [snap, spin, add_comm]

lemma spin_inv {g : GL2 ℝ} (hg : g ∈ pos ℝ) : spin g⁻¹ = conj (spin g) := by
  let r := Real.sqrt ‖(det g : ℝ)‖
  have hr : 0 < r := Real.sqrt_pos.mpr (det_norm_pos g)
  have er : (det g : ℝ) = r^2 := by
    rw [Real.sq_sqrt (det_norm_pos g).le, Real.norm_eq_abs, abs_of_pos (pos_real.mp hg)]
  simp only [spin, inv_a, inv_b, inv_c, inv_d, map_inv, Units.val_inv_eq_inv_val,
    norm_inv, Real.sqrt_inv, show Real.sqrt ‖(det g : ℝ)‖ = r from rfl]
  rw [er]
  simp only [map_div₀, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

lemma val_real_ray (x : ℝ) : (ray ℝ x : ℝ) = Real.exp x := by
  simp [val_ray, dim_real]

lemma sqrt_det_tri (z t u : ℝ) :
    Real.sqrt ‖(det (tri z t u) : ℝ)‖ = Real.exp z := by
  rw [tri_det, norm_ray, dim_real, div_one, two_mul, Real.exp_add, ← sq]
  exact Real.sqrt_sq (Real.exp_pos z).le

lemma spin_tri_pair (z t u : ℝ) :
    (spin (tri z t u) + spin (tri z t (-u))) / 2 = 2 * (Real.cosh (t/2) : ℂ) := by
  simp only [spin, tri_a, tri_b, tri_c, tri_d, sqrt_det_tri, val_real_ray,
    sub_eq_add_neg, Real.exp_add, Real.cosh_eq, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have : (Real.exp z : ℂ) ≠ 0 := by simp
  field_simp; ring

def minus : rots ℝ :=
  ⟨scalar (-1), rots_iff.mpr ⟨orth_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]),
    pos_iff.mpr (by rw [det_scalar, Units.val_pow_eq_pow_val]; exact ⟨_, sq _⟩)⟩⟩

lemma minus_coe : (minus : GL2 ℝ) = scalar (-1) := rfl

lemma letter_minus : letter minus = -1 := by simp [letter, minus_coe]

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Shade -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

structure Shade (𝕜 : Type) [RCLike 𝕜] [MeasureSpace 𝕜] where
  profile : Knob → Profile
  α : GL2 𝕜 → ℂ
  glossy : Glossy α
  zero : ∀ {g}, g ∉ pos 𝕜 → α g = 0
  ne : ∀ {g}, g ∈ pos 𝕜 → α g ≠ 0
  χ : rots 𝕜 → ℂ
  conj_χ : ∀ k, conj (χ k) = (χ k)⁻¹
  left : ∀ (k : rots 𝕜) g, α ((k:GL2 𝕜)⁻¹ * g) = χ k * α g
  inv : ∀ g, α g⁻¹ = conj (α g)
  twist : ∀ g, α (snap g) = α g
  val : ℝ → ℝ
  pair : ∀ z t u, (α (tri z t u) + α (tri z t (-u))) / 2 = val t
  abel : ∀ h t,
    val t * shell 𝕜 (profile h) (2 * Real.cosh (t / dim 𝕜)) = h.curve t

namespace Shade

variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜]

variable (s : Shade 𝕜)

lemma χ_one : s.χ 1 = 1 := by
  apply mul_right_cancel₀ (s.ne (one_mem _))
  rw [← s.left]; simp

lemma χ_mul (k l : rots 𝕜) : s.χ (k*l) = s.χ k * s.χ l := by
  apply mul_right_cancel₀ (s.ne (one_mem _))
  rw [← s.left, Subgroup.coe_mul, mul_inv_rev, mul_assoc, s.left, s.left]
  ring

lemma χ_inv (k : rots 𝕜) : s.χ k⁻¹ = (s.χ k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← s.χ_mul, inv_mul_cancel, s.χ_one])

lemma χ_ne (k : rots 𝕜) : s.χ k ≠ 0 := by
  intro h
  simpa [s.χ_one, h] using s.χ_mul k k⁻¹

lemma left' (k : rots 𝕜) (g : GL2 𝕜) :
    s.α ((k:GL2 𝕜) * g) = (s.χ k)⁻¹ * s.α g := by
  simpa [s.χ_inv] using s.left k⁻¹ g

lemma right (g : GL2 𝕜) (k : rots 𝕜) :
    s.α (g * (k:GL2 𝕜)) = (s.χ k)⁻¹ * s.α g := by
  rw [← inv_inv (g * (k:GL2 𝕜)), s.inv, mul_inv_rev, s.left, map_mul, s.conj_χ,
    ← s.inv, inv_inv]

lemma continuous_χ : Continuous s.χ := by
  have e : s.χ = fun k : rots 𝕜 ↦ s.α ((k:GL2 𝕜)⁻¹ * 1) / s.α 1 :=
    funext fun k ↦ (eq_div_iff (s.ne (one_mem _))).mpr (s.left k 1).symm
  rw [e]
  exact (s.glossy.continuous.comp (by fun_prop)).div_const _


def kernel (h : Knob) : GL2 𝕜 → ℂ := recipe h (s.profile h) s.α

variable (h : Knob)

lemma kernel_glossy : Glossy (s.kernel h) := glossy_recipe _ _ s.glossy

lemma kernel_cont : Continuous (s.kernel h) := (s.kernel_glossy h).continuous

lemma kernel_zero {g : GL2 𝕜} (hg : g ∉ pos 𝕜) : s.kernel h g = 0 := by
  rw [kernel, recipe, s.zero hg, mul_zero]

lemma kernel_compact : HasCompactSupport (s.kernel h) := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (s.profile h).tail
  obtain ⟨d,hd⟩ := h.curve_compact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine HasCompactSupport.of_support_subset_isCompact (compact_slab r d) ?_
  intro g hg
  change s.kernel h g ≠ 0 at hg
  simp only [kernel, recipe, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or] at hg
  exact ⟨le_of_not_gt fun h' ↦ hg.1.2 (hr _ h'.le), hd _ (subset_tsupport _ hg.1.1)⟩

lemma kernel_left (k : rots 𝕜) (g : GL2 𝕜) :
    s.kernel h ((k:GL2 𝕜)⁻¹ * g) = s.χ k * s.kernel h g := by
  simp only [kernel, recipe, depth_mul, depth_orth (inv_mem k.2.1), zero_add,
    radial_orth_mul _ (inv_mem k.2.1), s.left]
  ring

lemma kernel_inv (g : GL2 𝕜) : s.kernel h g⁻¹ = conj (s.kernel h g) := by
  simp [kernel, recipe, depth_inv, radial_inv, s.inv, h.curve_even _]

lemma kernel_right (g : GL2 𝕜) (k : rots 𝕜) :
    s.kernel h (g * (k:GL2 𝕜)⁻¹) = s.χ k * s.kernel h g := by
  rw [← inv_inv (g * (k:GL2 𝕜)⁻¹), s.kernel_inv, mul_inv_rev]
  change conj (s.kernel h ((k⁻¹ : rots 𝕜).val⁻¹ * g⁻¹)) = _
  rw [s.kernel_left, map_mul, s.conj_χ, s.χ_inv, inv_inv, ← s.kernel_inv, inv_inv]


lemma snap_eq {f : GL2 𝕜 → ℂ}
    (l : ∀ (k : rots 𝕜) g, f ((k:GL2 𝕜)⁻¹ * g) = s.χ k * f g)
    (r : ∀ (k : rots 𝕜) g, f (g * (k:GL2 𝕜)⁻¹) = s.χ k * f g)
    {g : GL2 𝕜} (hg : g ∈ pos 𝕜) : f (snap g) = f g := by
  obtain ⟨a,ha,b,hb,e⟩ := kak hg (snap_pos hg) (radial_snap _).symm (depth_snap _).symm
  let x : rots 𝕜 := ⟨a,ha⟩
  let y : rots 𝕜 := ⟨b,hb⟩
  have m : (s.χ y)⁻¹ * (s.χ x)⁻¹ = 1 := by
    apply mul_right_cancel₀ (s.ne hg)
    rw [one_mul, mul_assoc, ← s.left', ← s.right, ← e, s.twist]
  have ee : snap g = (x⁻¹ : rots 𝕜).val⁻¹ * g * (y⁻¹ : rots 𝕜).val⁻¹ := by simp [x,y,e]
  rw [ee, r, l, s.χ_inv, s.χ_inv, ← mul_assoc, m, one_mul]

end Shade

def sphere : Shade ℂ where
  profile := Knob.complexEven
  α _ := 1
  glossy := glossy_const _
  zero h := (h (mem_pos_complex _)).elim
  ne _ := one_ne_zero
  χ _ := 1
  conj_χ _ := by simp
  left _ _ := by simp
  inv _ := by simp
  twist _ := rfl
  val _ := 1
  pair _ _ _ := by norm_num
  abel h t := by simpa [dim_complex] using h.abel_complexEven t

lemma onPos_eq {g : GL2 ℝ} (hg : g ∈ pos ℝ) (α) : onPos α g = α g :=
  ite_eq_left (pos_real.mp hg)

lemma onPos_zero {g : GL2 ℝ} (hg : g ∉ pos ℝ) (α) : onPos α g = 0 :=
  ite_eq_right (mt pos_real.mpr hg)

lemma onPos_left {α : GL2 ℝ → ℂ} {z : ℂ} {k : GL2 ℝ} (hk : k ∈ pos ℝ)
    {g : GL2 ℝ} (h : α (k*g) = z * α g) : onPos α (k*g) = z * onPos α g := by
  by_cases hg : g ∈ pos ℝ
  · rw [onPos_eq (mul_mem hk hg), onPos_eq hg, h]
  · have : k*g ∉ pos ℝ := fun hm ↦ hg (by simpa using mul_mem (inv_mem hk) hm)
    rw [onPos_zero this, onPos_zero hg, mul_zero]

lemma onPos_inv {α : GL2 ℝ → ℂ} {g : GL2 ℝ}
    (h : g ∈ pos ℝ → α g⁻¹ = conj (α g)) :
    onPos α g⁻¹ = conj (onPos α g) := by
  by_cases hg : g ∈ pos ℝ
  · rw [onPos_eq (inv_mem hg), onPos_eq hg, h hg]
  · have : g⁻¹ ∉ pos ℝ := by simpa
    rw [onPos_zero this, onPos_zero hg, map_zero]

def day : Shade ℝ where
  profile := Knob.realEven
  α := onPos (fun _ ↦ 1)
  glossy := glossy_onPos (glossy_const _)
  zero h := onPos_zero h _
  ne h := by rw [onPos_eq h]; simp
  χ _ := 1
  conj_χ _ := by simp
  left k _ := onPos_left (inv_mem k.2.2) (by simp)
  inv _ := onPos_inv fun _ ↦ by simp
  twist _ := by simp [onPos, det_snap]
  val _ := 1
  pair _ _ _ := by rw [onPos_eq (tri_pos ..), onPos_eq (tri_pos ..)]; norm_num
  abel h t := by simpa [dim_real] using h.abel_realEven t

def night : Shade ℝ where
  profile := Knob.realOdd
  α := onPos spin
  glossy := glossy_onPos glossy_spin
  zero h := onPos_zero h _
  ne h := by rw [onPos_eq h]; exact spin_ne h
  χ k := (letter k)⁻¹
  conj_χ k := by rw [map_inv₀, letter_conj k.2]
  left k _ := onPos_left (inv_mem k.2.2) (by rw [spin_left _ (inv_mem k.2), letter_inv k.2])
  inv _ := onPos_inv spin_inv
  twist _ := by simp [onPos, det_snap, spin_snap]
  val t := 2 * Real.cosh (t/2)
  pair _ _ _ := by
    rw [onPos_eq (tri_pos ..), onPos_eq (tri_pos ..), spin_tri_pair]
    push_cast
    rfl
  abel h t := by simpa [dim_real] using h.abel_realOdd t

@[simp] lemma sphere_χ (k) : sphere.χ k = 1 := rfl
@[simp] lemma day_χ (k) : day.χ k = 1 := rfl
lemma night_χ (k) : night.χ k = (letter k)⁻¹ := rfl
lemma night_minus : night.χ minus = -1 := by simp [night_χ, letter_minus]

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

