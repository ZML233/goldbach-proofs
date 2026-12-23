import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M032
import Conjectures.Erdos.MerelAllDimensions.M055
import Conjectures.Erdos.MerelAllDimensions.M056

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.LFunction.Hecke.Series
section
open Complex Filter IsDedekindDomain Module
open scoped Classical
theorem Finsupp.hasProd_inv_one_sub_of_hasSum {ι : Type*} [Countable ι] [Infinite ι]
    {c : (ι →₀ ℤ) → ℂ} {L : ℂ} (hL : HasSum (fun a : Set.Ici (0 : ι →₀ ℤ) => c a) L)
    (map_zero : c 0 = 1) (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) :
    HasProd (fun w => (1 - c (single w 1))⁻¹) L := by
  let P := {q : ℕ | q.Prime}
  obtain ⟨p⟩ : Nonempty (ι ≃ P) := inferInstanceAs (Nonempty (ι ≃ Nat.Primes))
  let d (n : ℕ) : ι →₀ ℤ :=
    (equivCongrLeft p.symm (n.factorization.subtypeDomain _)).mapRange (↑) rfl
  let E := (Nat.factorizationEquiv.trans (restrictSupportEquiv P ℕ)).trans (equivCongrLeft p.symm)
  have nonneg (n) : 0 ≤ d n := fun _ => Nat.cast_nonneg _
  have bijOn : Set.BijOn d (.Ioi 0) (.Ici 0) := by
    refine ⟨fun n _ => nonneg n, fun m hm n hn eq => ?_, fun a ha => ?_⟩
    · exact Subtype.mk.inj <| E.injective (a₁ := ⟨m, hm⟩) (a₂ := ⟨n, hn⟩) <|
        mapRange_injective _ _ Nat.cast_injective eq
    · obtain ⟨n, eq⟩ := E.surjective (a.mapRange Int.toNat rfl)
      exact ⟨n, n.2, ext fun w => congr(($eq w : ℤ)).trans (Int.toNat_of_nonneg (ha w))⟩
  have mul {m n} (hm : 0 < m) (hn : 0 < n) : d (m * n) = d m + d n := by
    ext
    simp [d, hm.ne', hn.ne']
  let f : ℕ →*₀ ℂ :=
    { toFun := (Set.Ioi 0).indicator (c ∘ d)
      map_zero' := by simp
      map_one' := by simp [d, map_zero]
      map_mul' m n := by by_cases 0 < m <;> by_cases 0 < n <;> simp [*] }
  have series : HasSum f L := hasSum_subtype_iff_indicator.1 ((bijOn.equiv d).hasSum_iff.2 hL)
  have prime (w) : f (p w) = c (single w 1) := by
    refine (Set.indicator_of_mem (p w).2.pos _).trans (congrArg c (ext fun v => ?_))
    simp [d, (p w).2.factorization, single_apply, Subtype.val_inj]
  simpa only [← prime, series.tsum_eq] using! p.hasProd_iff.2
    (EulerProduct.eulerProduct_completely_multiplicative_hasProd series.summable.norm)
theorem hasSum_LSeries_sum {α : Type*} {N : α → ℕ} {F : ℕ → Finset α}
    (mem_iff : ∀ {n x}, x ∈ F n ↔ N x = n) (w : α → ℂ) {s : ℂ} (hs : s ≠ 0)
    (summable : LSeriesSummable (fun n => ∑ x ∈ F n, ‖w x‖) s) :
    HasSum (fun x => w x / (N x : ℂ) ^ s) (LSeries (fun n => ∑ x ∈ F n, w x) s) := by
  set u := fun x => w x / (N x : ℂ) ^ s
  have term_eq (n) : LSeries.term (fun n => ∑ x ∈ F n, w x) s n = ∑ x ∈ F n, u x := by
    rw [LSeries.term_of_ne_zero' hs, Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [← mem_iff.1 mem]
  have norm_eq (n) : ‖LSeries.term (fun n => ∑ x ∈ F n, ‖w x‖) s n‖ = ∑ x ∈ F n, ‖u x‖ := by
    rw [LSeries.term_of_ne_zero' hs, norm_div, ← ofReal_sum, Complex.norm_of_nonneg (by positivity),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [norm_div, mem_iff.1 mem]
  have converges : Summable u := .of_norm <|
    (summable_partition (s := (F ·)) (fun _ => norm_nonneg _) (by simp [mem_iff])).2
      ⟨fun n => (F n).summable (‖u ·‖),
        by simpa [norm_eq, Finset.sum_attach _ (‖u ·‖)] using summable.norm⟩
  have fibre (n) : N ⁻¹' {n} = F n := by ext; simp [mem_iff]
  rw [converges.hasSum_iff, ← (converges.hasSum.tsum_fiberwise N).tsum_eq]
  exact tsum_congr fun n => by rw [term_eq, fibre, Finset.tsum_subtype']
namespace NumberField
open Divisor
variable {K : Type*} [Field K] [NumberField K]
variable (K) in
theorem lSeriesSummable_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
  obtain ⟨σ, ne_zero : (σ - 1) * dedekindZeta K σ ≠ 0, -, le⟩ :=
    (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hs)).exists
  refine .of_re_le_re (s := σ) le ?_
  by_contra diverges
  exact right_ne_zero_of_mul ne_zero (LSeries.eq_zero_of_not_LSeriesSummable _ _ diverges)
variable (K) in
theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℂ) ^ (-s)) (dedekindZeta K s) := by
  let F (n : ℕ) := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset
  have card_eq (n) : Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} = (F n).card :=
    Nat.subtype_card _ fun _ => Set.Finite.mem_toFinset _
  have summable : LSeriesSummable (fun n => ∑ I ∈ F n, ‖(1 : ℂ)‖) s := by
    simpa [card_eq] using lSeriesSummable_dedekindZeta K hs
  simpa [dedekindZeta, card_eq, cpow_neg] using hasSum_LSeries_sum (F := F)
    (Set.Finite.mem_toFinset _) (fun _ => 1) (ne_zero_of_one_lt_re hs) summable
theorem hasProd_ofLogDeriv_weightedVonMangoldt {t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ} {C : ℝ}
    (ht : ∀ v (j : ℕ), ‖t v j‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => exp (∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j))
      (LSeries.ofLogDeriv (weightedVonMangoldt t) s) := by
  have coeff (t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ) (n : ℕ) :
      weightedVonMangoldt t n / Real.log n = ∑ x ∈ primePowersOfNorm K n, t x.1 x.2 / x.2 := by
    rw [weightedVonMangoldt, Finset.sum_div]
    refine Finset.sum_congr rfl fun x mem => ?_
    rw [← mem_primePowersOfNorm.1 mem, Nat.cast_pow, Real.log_pow, ← HeightOneSpectrum.logNorm]
    push_cast
    exact mul_div_mul_right _ _ (mod_cast x.1.logNorm_pos.ne')
  have absolute : LSeriesSummable (fun n => weightedVonMangoldt (‖t · ·‖) n / Real.log n) s :=
    (LSeriesSummable_of_isBigO_vonMangoldt
      (isBigO_weightedVonMangoldt (C := C) (by simpa using ht)) hs).div_log
  let u (x : HeightOneSpectrum (𝓞 K) × ℕ+) :=
    t x.1 x.2 / x.2 / ((Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) : ℕ) : ℂ) ^ s
  have pairs : HasSum u (LSeries (fun n => weightedVonMangoldt t n / Real.log n) s) := by
    simp only [coeff] at absolute ⊢
    exact hasSum_LSeries_sum mem_primePowersOfNorm _ (ne_zero_of_one_lt_re hs)
      (by simpa using absolute)
  have local_eq (v) : ∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j =
      ∑' j : ℕ+, u (v, j) := by
    rw [← tsum_pnat_eq_tsum_of_eq_zero (by simp)]
    exact tsum_congr fun j => by
      simp [u, ← natCast_cpow_natCast_mul, cpow_nat_mul, cpow_neg, field]
  simp only [local_eq, LSeries.ofLogDeriv]
  exact (pairs.prod_fiberwise fun v => (pairs.summable.prod_factor v).hasSum).cexp
theorem exp_neg_mul_degree {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (s : ℂ) :
    exp (-(s * degree (ofIdeal (K := K) I))) = (Ideal.absNorm I : ℂ) ^ (-s) := by
  simp [degree_ofIdeal, FractionalIdeal.coeIdeal_absNorm, cpow_def_of_ne_zero, hI, mul_comm]
variable (K) in
theorem hasSum_exp_neg_mul_degree_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Set.Ici (0 : Divisor K) => exp (-(s * degree a.1))) (dedekindZeta K s) := by
  have ideals := (hasSum_subtype_iff_of_support_subset (s := {⊥}ᶜ)
    (by simp [ne_zero_of_one_lt_re hs])).2 (hasSum_dedekindZeta K hs)
  exact (bijOn_ofIdeal.equiv _).hasSum_iff.1 (ideals.congr_fun fun I => exp_neg_mul_degree I.2 s)
theorem hasSum_ofLogDeriv_weightedVonMangoldt {c : Divisor K → ℂ} (hc : ∀ a, ‖c a‖ ≤ 1)
    (map_zero : c 0 = 1)
    (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Set.Ici (0 : Divisor K) => c a * exp (-(s * degree a.1)))
      (LSeries.ofLogDeriv (weightedVonMangoldt fun v j => c (.single v 1) ^ j) s) := by
  let f (a) := c a * exp (-(s * degree a))
  have summable : Summable fun a : Set.Ici (0 : Divisor K) => f a :=
    (hasSum_exp_neg_mul_degree_dedekindZeta K hs).summable.norm.of_norm_bounded fun a => by
      simp [f, hc]
  let t (v) := c (.single v 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have euler : HasProd (fun v => (1 - t v)⁻¹) (∑' a : Set.Ici (0 : Divisor K), f a) := by
    simpa [f, t, ← exp_neg_mul_degree (HeightOneSpectrum.ne_bot _)] using
      Finsupp.hasProd_inv_one_sub_of_hasSum summable.hasSum (by simp [f, map_zero]) fun ha hb => by
        simp [f, map_add ha hb, mul_add, exp_add, field]
  have local_factor (v) : (1 - t v)⁻¹ = exp (∑' j : ℕ, t v ^ j / j) := by
    have small : ‖t v‖ < 1 := by
      grw [norm_mul, hc, one_mul,
        norm_natCast_cpow_neg_lt_one (HeightOneSpectrum.one_lt_absNorm v) (one_pos.trans hs)]
    rw [(hasSum_taylorSeries_neg_log small).tsum_eq, exp_neg,
      exp_log (isUnit_one_sub_of_norm_lt_one small).ne_zero]
  simp only [local_factor, t, mul_pow] at euler
  exact summable.hasSum_iff.2 <| euler.unique <| hasProd_ofLogDeriv_weightedVonMangoldt (C := 1)
    (fun v j => by grw [norm_pow, hc, one_pow]) hs
variable (K) in
theorem dedekindZeta_eq_ofLogDeriv_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = LSeries.ofLogDeriv (vonMangoldt K ·) s :=
  (hasSum_exp_neg_mul_degree_dedekindZeta K hs).unique <| by
    simpa [weightedVonMangoldt_one] using
      hasSum_ofLogDeriv_weightedVonMangoldt (K := K) (c := 1) (by simp) rfl (by simp) hs
end NumberField
end

-- New.ModP.Arc.ArcPart
section
open Set Filter Topology MeasureTheory CatZeroCone MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP.Indicator
open CenteredFamily IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {s s' t t' : ℝ}
variable {n k : ℕ} {Y Z : Indicator W.M.Filtration (ZMod (p ^ n))} {U V : Set ℝ}
variable (W n) in
def arcPart (s t : ℝ) : (Indicator W.M.Filtration (ZMod (p ^ n))) := OrderHom.gfp ⟨keepArc s t, fun _ _ => keepArc_le_keepArc le_rfl le_rfl⟩
theorem arcPart_le_keepArc : (arcPart W n) s t ≤ keepArc s t ((arcPart W n) s t) := (OrderHom.map_gfp _).ge
theorem arcPart_mono (left : s' ≤ s) (right : t ≤ t') : (arcPart W n) s t ≤ (arcPart W n) s' t' :=
  OrderHom.gfp.monotone fun _ => keepArc_le_keepArc left right le_rfl
theorem restrict_arcPart_le (φ : ZMod (p ^ k) →+ ZMod (p ^ n)) :
    ((arcPart W n) s t).restrict φ ≤ arcPart W k s t :=
  OrderHom.le_gfp _ (restrict_le_keepArc arcPart_le_keepArc φ)
theorem restrict_outerPart_le (φ : ZMod (p ^ k) →+ ZMod (p ^ n)) (U) :
    (outerPart (arcPart W n) U).restrict φ ≤ outerPart (arcPart W k) U := by
  have gc := gc_restrict_preimage W.M.Filtration φ
  refine le_sInf fun Z bound => gc.l_le (sInf_le fun x mem => ?_)
  filter_upwards [bound x mem] with δ below
  exact gc.le_u ((restrict_arcPart_le φ).trans below)
theorem induction_on_restrict_nsmul {Q : (Indicator W.M.Filtration (ZMod (p ^ n))) → Prop} (Y) (bot : Q ⊥)
    (step : ∀ Z, Q ((ModP.Indicator.restrict Z (nsmulAddMonoidHom p))) → Q Z) : Q Y := by
  have power (j) : Q ((ModP.Indicator.restrict Y (nsmulAddMonoidHom (p ^ j)))) → Q Y := by
    induction j with
    | zero => simp
    | succ j ih => simpa only [restrict_nsmul_restrict_nsmul, ← pow_succ] using ih ∘ step _
  exact power n (by rwa [restrict_eq_bot (ZModModule.char_nsmul_eq_zero _)])
theorem disjoint_of_le_keepArc (left : t < s') (right : t' < s + 1) (hY : Y ≤ keepArc s t Y)
    (hZ : Z ≤ keepArc s' t' Z) : Disjoint Y Z := by
  induction Y using induction_on_restrict_nsmul generalizing Z with
  | bot => exact disjoint_bot_left
  | step Y ihY =>
  induction Z using induction_on_restrict_nsmul with
  | bot => exact disjoint_bot_right
  | step Z ihZ =>
  have meet := calc Y ⊓ Z
    _ ≤ keepArc s t (Y ⊔ Z) ⊓ keepArc s' t' (Y ⊔ Z) :=
      inf_le_inf (hY.trans (keepArc_le_keepArc le_rfl le_rfl le_sup_left))
        (hZ.trans (keepArc_le_keepArc le_rfl le_rfl le_sup_right))
    _ ≤ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) ⊔ (ModP.Indicator.restrict Z (nsmulAddMonoidHom p)) := (keepArc_inf_keepArc_le left right).trans_eq restrict_sup
  have apartY : Disjoint ((ModP.Indicator.restrict Y (nsmulAddMonoidHom p))) Z := ihY (restrict_le_keepArc hY _) hZ
  have apartZ : Disjoint Y ((ModP.Indicator.restrict Z (nsmulAddMonoidHom p))) := ihZ (restrict_le_keepArc hZ _)
  have inside := calc Y ⊓ Z
    _ ≤ ((ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) ⊔ (ModP.Indicator.restrict Z (nsmulAddMonoidHom p))) ⊓ Y := le_inf meet inf_le_left
    _ = (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := by
      rw [sup_inf_assoc_of_le _ (Y.restrict_nsmul_le p), apartZ.symm.eq_bot, sup_bot_eq]
  exact disjoint_iff_inf_le.2 (apartY inside inf_le_right)
variable (Y) in
theorem exists_smul_family_eq_dilate {a : ℝ≥0} (ne : a ≠ 0) :
    ∃ Z : (Indicator W.M.Filtration (ZMod (p ^ n))), a • Z.family = Y.family.dilate a ∧ val Z = val Y := by
  let ρ (x : CenteredFamily W.M.Filtration (ZMod (p ^ n))) := a⁻¹ • x.dilate a
  have mono {x y} (le : x ≤ y) : ρ x ≤ ρ y := (le.dilate a).smul _
  have isometry (x y) : ⟪ρ x, ρ y⟫ = ⟪x, y⟫ := by
    simp [ρ, inner_smul_smul, inner_dilate, sq, mul_assoc, mul_left_comm _ (a : ℝ), ne]
  have one : ρ 1 = 1 := by simp [ρ, dilate_one, ne]
  have mass : ⟪ρ Y.family, 1⟫ = ⟪Y.family, 1⟫ := by rw [← isometry Y.family 1, one]
  let Z : (Indicator W.M.Filtration (ZMod (p ^ n))) :=
    { family := ρ Y.family
      le_self := mono le_self
      le_one := one ▸ mono Y.le_one
      inner_one := by rw [mass, ← inner_self, isometry, inner_self, Y.inner_one] }
  exact ⟨Z, smul_inv_smul₀ ne _, mass⟩
theorem val_arcPart_le_val_arcPart_add (r) : val ((arcPart W n) s t) ≤ val ((arcPart W n) (s + r) (t + r)) := by
  let Y := (arcPart W n) s t
  let a := ((p : ℝ≥0) ^ (r : ℝ))
  have ne : a ≠ 0 := rpow_pos.ne'
  obtain ⟨Z, family_eq, val_eq⟩ := Y.exists_smul_family_eq_dilate ne
  have scale (s) : ((p : ℝ≥0) ^ ((s + r) : ℝ)) • Z.family = (((p : ℝ≥0) ^ (s : ℝ)) • Y.family).dilate a := by
    rw [dilate_smul, ← family_eq, NNReal.rpow_add (NeZero.ne _), mul_smul]
  have dilated : (((p : ℝ≥0) ^ (s : ℝ)) • Y.family).dilate a ≤ ((((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family).dilate a).leastSaturating :=
    CenteredFamily.le_trans ((le_step_iff.1 arcPart_le_keepArc).dilate a)
      (dilate_leastSaturating_le ne)
  have kept : Z ≤ keepArc (s + r) (t + r) Z :=
    le_step_iff.2 (by simpa only [add_sub_right_comm, scale] using dilated)
  exact val_eq.ge.trans (val_mono (OrderHom.le_gfp _ kept : Z ≤ (arcPart W n) (s + r) (t + r)))
theorem val_arcPart_le (k : ℕ) (short : t < s + 2⁻¹ ^ k) : val ((arcPart W n) s t) ≤ 2⁻¹ ^ k * val (⊤ : (Indicator W.M.Filtration (ZMod (p ^ n)))) := by
  induction k generalizing t with
  | zero => simpa using val_le_val_top _
  | succ k ih =>
    set d : ℝ := 2⁻¹ ^ (k + 1)
    have nonneg : 0 ≤ d := by positivity
    have double : 2⁻¹ ^ k = 2 * d := by ring
    have turn : (2⁻¹ : ℝ) ^ k ≤ 1 := by bound
    have apart : Disjoint ((arcPart W n) s t) ((arcPart W n) (s + d) (t + d)) :=
      disjoint_of_le_keepArc short (by linarith) arcPart_le_keepArc arcPart_le_keepArc
    have inside : (arcPart W n) s t ⊔ (arcPart W n) (s + d) (t + d) ≤ (arcPart W n) s (t + d) :=
      sup_le (arcPart_mono le_rfl (by linarith)) (arcPart_mono (by linarith) le_rfl)
    have twice := calc val ((arcPart W n) s t) + val ((arcPart W n) s t)
      _ ≤ val ((arcPart W n) s t) + val ((arcPart W n) (s + d) (t + d)) := by grw [← val_arcPart_le_val_arcPart_add]
      _ = val ((arcPart W n) s t ⊔ (arcPart W n) (s + d) (t + d)) := by
        rw [← val_sup_add_val_inf, apart.eq_bot, val_bot, add_zero]
      _ ≤ 2 * d * val (⊤ : (Indicator W.M.Filtration (ZMod (p ^ n)))) := by grw [val_mono inside, ih (by linarith), double]
    linarith
private theorem arc_min_bound {L : Type*} [CompleteMetricLattice L] (h : L → L)
    {x r b : L} (down : ∀ z, h z ≤ z) (fixed_le : ∀ z, z ≤ h z → z ≤ b)
    (split : ∀ z, z ≤ x → z ≤ h z ⊔ r) : x ≤ b ⊔ r := by
  have closed : IsClosed {z | x ≤ z ⊔ r} := isClosed_le continuous_const (by fun_prop)
  obtain ⟨z, below, spans, minimal⟩ := exists_minimal_of_isClosed closed x le_sup_left
  have fixed : z ≤ h z := minimal (spans.trans (sup_le (split z below) le_sup_right)) (down z)
  exact spans.trans (sup_le_sup_right (fixed_le z fixed) r)

set_option maxHeartbeats 450000 in
theorem keepArc_le_arcPart_sup (left : s' < s) (right : t < t') : keepArc s t Y ≤ (arcPart W n) s' t' ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := by
  refine arc_min_bound (keepArc s' t') (fun _ => keepArc_le)
    (fun _ fixed => OrderHom.le_gfp _ fixed) ?_
  intro Z below
  have inside : Z ≤ Y := below.trans keepArc_le
  have rest : keepArc t' (s' + 1) Z ≤ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := (le_inf (keepArc_le.trans below) (keepArc_le_keepArc le_rfl le_rfl inside)).trans
    (keepArc_inf_keepArc_le right (by linarith only [left]))
  exact
    calc Z = keepArc s' (s' + 1) Z := (keepArc_eq_self le_rfl).symm
      _ ≤ keepArc s' t' Z ⊔ keepArc t' (s' + 1) Z ⊔ (ModP.Indicator.restrict Z (nsmulAddMonoidHom p)) := keepArc_le_sup t'
      _ ≤ _ := sup_le (sup_le le_sup_left (rest.trans le_sup_right))
        ((restrict_mono inside).trans le_sup_right)


theorem keepArc_le_outerPart_sup (subset : Icc s t ⊆ U ∩ Icc 0 1) :
    keepArc s t Y ≤ outerPart (arcPart W n) U ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := by
  refine le_outerPart_sup fun Z bound => ?_
  let R (x y) := keepArc x y Y ≤ Z ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p))
  have near (x) (mem : x ∈ Icc s t) : ∀ᶠ y in 𝓝 x, R x y ∧ R y x := by
    obtain ⟨δ, below, pos⟩ : ∃ δ, (arcPart W n) (x - δ) (x + δ) ≤ Z ∧ 0 < δ :=
      ((bound x (subset mem)).and self_mem_nhdsWithin).exists
    have short {y y'} (left : x - δ < y) (right : y' < x + δ) : R y y' :=
      (keepArc_le_arcPart_sup left right).trans (sup_le_sup_right below _)
    filter_upwards [Ioo_mem_nhds (sub_lt_self x pos) (lt_add_of_pos_right x pos)] with y near
    exact ⟨short (by simpa) near.2, short near.1 (by simpa)⟩
  have trans (x y z) (first : R x y) (second : R y z) : R x z :=
    (keepArc_le_sup y).trans (sup_le (sup_le first second) le_sup_right)
  obtain lt | le := lt_or_ge t s
  · simp [keepArc_eq_bot lt]
  · exact isPreconnected_Icc.induction₂' R (near · · |>.filter_mono inf_le_left)
      (fun x y z _ _ _ => trans x y z) (left_mem_Icc.2 le) (right_mem_Icc.2 le)
theorem outerPart_arcPart_univ : outerPart (arcPart W n) univ = ⊤ := by
  refine top_unique (induction_on_restrict_nsmul (Q := fun Y => Y ≤ outerPart (arcPart W n) univ)
    ⊤ bot_le fun Y ih => ?_)
  calc Y = keepArc 0 1 Y := (keepArc_eq_self (by simp)).symm
    _ ≤ outerPart (arcPart W n) univ ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := keepArc_le_outerPart_sup (by simp)
    _ ≤ _ := sup_le le_rfl ih
theorem val_outerPart_arcPart (hU : MeasurableSet U) : val (outerPart (arcPart W n) U) = val (⊤ : (Indicator W.M.Filtration (ZMod (p ^ n)))) * (Measure.real (volume.restrict (Icc (0 : ℝ) 1))) U := by
  have le (U) : val (outerPart (arcPart W n) U) ≤ val (⊤ : (Indicator W.M.Filtration (ZMod (p ^ n)))) * (Measure.real (volume.restrict (Icc (0 : ℝ) 1))) U :=
    val_outerPart_le arcPart_mono val_arcPart_le U
  have span : val (⊤ : (Indicator W.M.Filtration (ZMod (p ^ n)))) ≤ val (outerPart (arcPart W n) U) + val (outerPart (arcPart W n) Uᶜ) := by
    grw [← val_sup_le, ← outerPart_union, union_compl_self, outerPart_arcPart_univ]
  have rest : val (outerPart (arcPart W n) Uᶜ) ≤ val (⊤ : (Indicator W.M.Filtration (ZMod (p ^ n)))) * (1 - (Measure.real (volume.restrict (Icc (0 : ℝ) 1))) U) :=
    (le _).trans_eq (by rw [measureReal_compl hU]; simp)
  linarith [le U]
theorem outerPart_arcPart_inter (hU : MeasurableSet U) (hV : MeasurableSet V) :
    outerPart (arcPart W n) (U ∩ V) = outerPart (arcPart W n) U ⊓ outerPart (arcPart W n) V := by
  refine eq_of_le_of_val_le (outerPart_mono.map_inf_le U V) ?_
  rw [eq_sub_of_add_eq' (val_sup_add_val_inf ..), ← outerPart_union]
  simp only [val_outerPart_arcPart, hU, hV, hU.union, hU.inter]
  rw [← mul_add, ← measureReal_union_add_inter hV, mul_add, add_sub_cancel_left]
theorem keepArc_eq_outerPart_inf (killed : (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) = ⊥) : keepArc s 1 Y = outerPart (arcPart W n) (Ici s) ⊓ Y := by
  have inside {s t U} (subset : Icc s t ⊆ U ∩ Icc 0 1) : keepArc s t Y ≤ outerPart (arcPart W n) U := by
    simpa [killed] using keepArc_le_outerPart_sup subset (Y := Y)
  have high := calc keepArc s 1 Y
    _ = keepArc (max s 0) 1 Y := by cases le_total s 0 <;> simp [*, keepArc_eq_self]
    _ ≤ outerPart (arcPart W n) (Ici s) := inside (by grind)
  have low := calc keepArc 0 s Y
    _ = keepArc 0 (min s 1) Y := by cases le_total s 1 <;> simp [*, keepArc_eq_self]
    _ ≤ outerPart (arcPart W n) (Iic s) := inside (by grind)
  have apart : outerPart (arcPart W n) (Iic s) ⊓ outerPart (arcPart W n) (Ici s) = ⊥ := by
    rw [← outerPart_arcPart_inter measurableSet_Iic measurableSet_Ici, Iic_inter_Ici, Icc_self]
    refine eq_bot_of_val_nonpos ((val_outerPart_arcPart (measurableSet_singleton s)).trans_le ?_)
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero, mul_zero]
  have span : Y ≤ keepArc s 1 Y ⊔ keepArc 0 s Y := by
    simpa [keepArc_eq_self, killed, sup_comm] using keepArc_le_sup (r := 0) (t := 1) (Y := Y) s
  refine eq_of_le_of_inf_le_of_le_sup (le_inf high keepArc_le) ?_ (inf_le_right.trans span)
  grw [low, inf_le_left (b := Y), inf_comm, apart, bot_le]
end ModP.Indicator
end
end

-- New.ModP.SpectralMeasure.Orbit.LinearTorus
section
open Set Filter RankModule CatZeroCone RealFiltration ParabolicBundle OnePoint
open ValuedModule MetricLattice
open scoped NNReal Topology
variable {p : ℕ} [Fact p.Prime] {M : RankModule (AlgebraicClosure (ZMod p))}
namespace RealFiltration.Splitting
variable {n : Splitting (M.Sub Unit)} {u y : M.Filtration} {t : (AlgebraicClosure (ZMod p))ˣ} {c : ℝ} {r : ℕ}
  {v : M.Carrier}
theorem sum_pow_smul_mem_iSup_step {f : Fin r → M.Carrier} (top : y.step (c - 1) = ⊤)
    (high : ∀ j : Fin _, f j ∈ (n.up.step j).toSubmodule)
    (low : ∀ j : Fin _, f j ∈ (n.below (j + 1)).toSubmodule)
    (hf : ∑ j, f j ∈ (y.step c).toSubmodule) :
    ∑ j : Fin _, (t : (AlgebraicClosure (ZMod p))) ^ (j : ℕ) • f j ∈
      (⨆ b > c - 1, (n.orbitMap t y).step b).toSubmodule := by
  obtain _ | r := r
  · simp
  let A := ⨆ b > c - 1, (n.orbitMap t y).step b
  have value (s : (AlgebraicClosure (ZMod p))) : moduleJet (s : OnePoint (AlgebraicClosure (ZMod p))) f 0 = ∑ j : Fin _, s ^ (j : ℕ) • f j := by
    simp [moduleJet, Matrix.onTuples, jetRow_apply, Polynomial.coeff_X_add_C_pow]
  have at_one : f ∈ (jetFiltration (1 : (AlgebraicClosure (ZMod p))) (r + 1) y).step c :=
    (mem_step_jetFiltration_of_step_eq_top (m := 1) (by simpa)).2 (by simpa [value] using hf)
  have at_infty : f ∈ (jetFiltration ∞ (r + 1) n.up).step r :=
    Sub.mem_comap.2 <| Sub.mem_box.2 fun j => by
      simpa [Matrix.onTuples, jetMatrix_infty_apply, step_shift, Nat.cast_sub j.is_le]
        using high j.rev
  let Γ := (jetFiltration (1 : (AlgebraicClosure (ZMod p))) (r + 1) y).step c ⊓ (jetFiltration ∞ (r + 1) n.up).step r
  let D (a : ℝ) (j : Fin (r + 1)) := n.down.step (a - j)
  have bound (a : ℝ) (lt : -1 < a) : Sub.box (D a) ⊓ Γ ≤ A.comap (jetRow (t : (AlgebraicClosure (ZMod p))) (r + 1) 0) := by
    have at_zero : Sub.box (D a) = (jetFiltration (0 : (AlgebraicClosure (ZMod p))) (r + 1) n.down).step a := by
      rw [step_jetFiltration, jetMatrix_zero, Sub.comap_one]
    have sections : Sub.box (D a) ⊓ Γ =
        parabolicSections (zeroOneInfty (AlgebraicClosure (ZMod p))) ![n.down, y, n.up] ![a, c, r] (r + 1) := by
      simp [at_zero, Γ, Sub.ext_iff, parabolicSections, RankModule.mem_iInf, Fin.forall_fin_succ,
        coe_zeroOneInfty]
    have level : c - 1 < ∑ v, ![a, c, r] v - r := by
      linarith [show ∑ v, ![a, c, r] v = a + c + r from Fin.sum_univ_three _]
    rw [← Sub.map_le_iff_le_comap, sections]
    calc _ ≤ (n.orbitMap t y).step (∑ v, ![a, c, r] v - r) :=
          map_parabolicSections_le_step_fibre_hnFiltration ..
      _ ≤ A := le_iSup₂_of_le _ level le_rfl
  let B := Sub.box fun j : Fin (r + 1) => n.below (j + 1)
  have lim (j : Fin _) : Tendsto (D · j) (𝓝[>] (-1)) (𝓝 (n.below (j + 1))) :=
    (n.down.tendsto_step_nhdsGT _).comp ((map_add_right_nhdsGT ..).trans (by rw [neg_add_rev])).le
  have boxes : Tendsto (fun a => Sub.box (D a) ⊓ Γ) (𝓝[>] (-1)) (𝓝 (B ⊓ Γ)) :=
    ((continuous_box.tendsto _).comp (tendsto_pi_nhds.2 lim)).inf_nhds tendsto_const_nhds
  have le : B ⊓ Γ ≤ A.comap (jetRow (t : (AlgebraicClosure (ZMod p))) (r + 1) 0) :=
    le_of_tendsto boxes (eventually_mem_nhdsWithin.mono bound)
  exact value t ▸ Sub.mem_comap.1
    (le (Sub.mem_inf.2 ⟨Sub.mem_box.2 low, Sub.mem_inf.2 ⟨at_one, at_infty⟩⟩))
variable (orbit : n.HasOrbit y)
include orbit
theorem orbitMap_sup (hu : n.Splits u) : n.orbitMap t (y ⊔ u) = n.orbitMap t y ⊔ u := by
  have mono : Monotone (n.orbitMap t) := fun _ _ le =>
    fibre_hnFiltration_mono _ _ (by simp [Fin.forall_fin_succ, le])
  have contracts (s x x') : dist (n.orbitMap s x) (n.orbitMap s x') ≤ dist x x' :=
    (dist_fibre_hnFiltration_le ..).trans_eq (by simp [Fin.sum_univ_three])
  have back : n.orbitMap t⁻¹ (n.orbitMap t y) = y := by
    simpa [show n.orbitMap 1 y = y from orbit] using orbit.orbitMap_orbitMap 1 t⁻¹ t
  have kept : dist y u ≤ dist (n.orbitMap t y) (n.orbitMap t u) := by
    simpa only [back, orbitMap_eq_of_splits hu] using contracts t⁻¹ (n.orbitMap t y) u
  rw [(IsSortingLattice.map_sup_and_inf mono (contracts t) kept).1, orbitMap_eq_of_splits hu]
theorem torus_apply_mem_step_orbitMap (above : v ∈ (n.up.step 0).toSubmodule)
    (hv : v ∈ (y.step c ⊔ n.up.step r).toSubmodule) :
    n.torus r t v ∈ ((n.orbitMap t y).step (c - 1) ⊔ n.up.step r).toSubmodule := by
  set Q := n.up.step r
  let f (j : Fin r) := n.level r j.castSucc v
  let a := n.level r (.last r) v
  have top : a ∈ Q.toSubmodule := level_apply_mem_step (l := .last r) fun _ => above
  have sum : ∑ j, f j = v - a := by
    rw [eq_sub_iff_add_eq, ← Fin.sum_univ_castSucc (n.level r · v), ← LinearMap.sum_apply,
      (n.completeOrthogonalIdempotents_level r).complete, one_apply_eq_self]
  rw [torus, LinearMap.sum_apply, Fin.sum_univ_castSucc]
  refine add_mem ?_ (le_sup_right (b := Q) (Submodule.smul_mem _ _ top))
  let u := (indicator Q).shift (c - 1)
  have graded : n.Splits u := Splits.shift (splits_iff_forall_step.1 (splits_left ..) r) _
  have steps (b) (lt : b > c - 1) :
      (n.orbitMap t (y ⊔ u)).step b ≤ (n.orbitMap t y).step (c - 1) ⊔ Q := by
    rw [orbitMap_sup orbit graded, step_sup]
    exact sup_le_sup (antitone_step _ lt.le) (by grind [step_shift, step_indicator, bot_le])
  refine iSup₂_le steps (sum_pow_smul_mem_iSup_step (f := f) ?top ?high ?low ?value)
  case top => simp [u, step_sup, step_shift, step_indicator]
  case high => exact fun j => level_apply_mem_step (l := j.castSucc) fun _ => above
  case low => exact fun j => level_apply_mem_below (l := j.castSucc) j.castSucc_ne_last
  case value =>
    simpa [sum, u, step_sup, step_shift, step_indicator, zero_lt_one.not_ge] using
      sub_mem hv (le_sup_right (b := Q) top)
end RealFiltration.Splitting
end

-- Lib.Padic.Place.Decomposition
section
noncomputable section
namespace PadicPlace
variable {l : ℕ} [Fact l.Prime] (v : PadicPlace l)
def decompositionGroup : Subgroup (ℂ ≃+* ℂ) where
  carrier := {ρ | ∀ a, v.abs (ρ a) = v.abs a}
  mul_mem' hρ hρ' a := (hρ _).trans (hρ' a)
  one_mem' _ := rfl
  inv_mem' {ρ} hρ a := by simpa using (hρ (ρ⁻¹ a)).symm
theorem matrixNorm_map_ofPadic {ι κ : Type} (A : Matrix ι κ ℚ_[l]) :
    v.abs.matrixNorm (A.map v.ofPadic) = (padicAbs l).matrixNorm A :=
  iSup_congr fun _ ↦ v.abs_ofPadic _
theorem isBoundedWithInverse_map_ofPadic {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι ℚ_[l]}
    {b : ℝ} : v.abs.IsBoundedWithInverse b (Matrix.GeneralLinearGroup.map v.ofPadic g) ↔
      (padicAbs l).IsBoundedWithInverse b g :=
  have eq := v.matrixNorm_map_ofPadic (ι := ι) (κ := ι)
  ⟨fun h ↦ ⟨(eq _).ge.trans h.le, (eq _).ge.trans h.inv_le⟩,
    fun h ↦ ⟨(eq _).trans_le h.le, (eq _).trans_le h.inv_le⟩⟩
end PadicPlace
end
end

-- New.WittVanishing.JetDuality.DistributionModel
section
open MvPolynomial WittJet ValuedModule RankModule RealFiltration Splitting Set
open scoped NNReal Pointwise CatZeroCone
noncomputable section
namespace LocalComparison
variable {p n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {M : RankModule (AlgebraicClosure (ZMod p))}
  {S : Margins p ι n}
variable (M S) in
structure DistributionModel where
  x : WittIndex ι n → (WittVector p (AlgebraicClosure (ZMod p))) → M.Filtration
  y : WittIndex ι n → M.Filtration
  splitting : WittIndex ι n → ℕ → Splitting (M.Sub Unit)
  up_eq : ∀ β z, (splitting β z).up = y β
  splits_y : ∀ β z γ, (splitting β z).Splits (y γ)
  splits_x : ∀ β (z : ℕ) γ (χ : (WittVector p (AlgebraicClosure (ZMod p)))), (γ = β → χ = z) → (splitting β z).Splits (x γ χ)
  coneAdd_eq : ∀ β (z : ℕ), (ConeAdd.coneAdd (x β z) (y β)) = (ConeAdd.coneAdd (x β 0) (y β))
  periodic : ∀ β {χ χ'}, (p : (WittVector p (AlgebraicClosure (ZMod p)))) ^ blockDepth β ∣ χ - χ' → x β χ = x β χ'
  orbitMap_eq : ∀ β (z : ℕ) (t : (AlgebraicClosure (ZMod p))ˣ) χ,
    (splitting β z).orbitMap (t ^ p ^ (n - 1)) ((p ^ S.a : ℝ≥0)⁻¹ • x β χ) =
      (p ^ S.a : ℝ≥0)⁻¹ • x β (z + .teichmuller p (t : (AlgebraicClosure (ZMod p))) * (χ - z))
namespace DistributionModel
variable (X : DistributionModel M S) {v : M.Carrier} {T : Finset (WittIndex ι n)}
  {β γ : WittIndex ι n} {ξ : ι → WittVector p (AlgebraicClosure (ZMod p))} {χ χ' : WittVector p (AlgebraicClosure (ZMod p))} {c θ θ' s : ℝ}
  {z z' : ℕ} {k : Fin (p ^ (S.a + 1) + 1)} {u u' : Module.End (AlgebraicClosure (ZMod p)) M.Carrier}
  {I J : WittIndex ι n →₀ ℕ}
def atCorner (c : WittIndex ι n ⊕ WittIndex ι n → ℝ) : DistributionModel M S where
  __ := X
  x β χ := (X.x β χ).shift (-c (.inl β))
  y β := (X.y β).shift (-c (.inr β))
  splitting β z := (X.splitting β z).shift (-c (.inr β))
  up_eq β z := X.up_eq β z ▸ rfl
  splits_y β z γ := shift_splits_iff.2 ((X.splits_y β z γ).shift _)
  splits_x β z γ χ fixed := shift_splits_iff.2 ((X.splits_x β z γ χ fixed).shift _)
  coneAdd_eq β z := by simp only [shift_coneAdd_shift, X.coneAdd_eq]
  periodic β _ _ dvd := X.periodic β dvd ▸ rfl
  orbitMap_eq := by simp [smul_shift, orbitMap_shift, X.orbitMap_eq]
@[simp] theorem atCorner_x (c : WittIndex ι n ⊕ WittIndex ι n → ℝ) (β : WittIndex ι n)
    (χ : WittVector p (AlgebraicClosure (ZMod p))) :
    (X.atCorner c).x β χ = (X.x β χ).shift (-c (.inl β)) := rfl
@[simp] theorem atCorner_y (c : WittIndex ι n ⊕ WittIndex ι n → ℝ) (β : WittIndex ι n) :
    (X.atCorner c).y β = (X.y β).shift (-c (.inr β)) := rfl
theorem x_ofPadicInt (w : ℤ_[p]) : X.x β (.ofPadicInt p (AlgebraicClosure (ZMod p)) w) = X.x β (w.appr n) :=
  X.periodic β <| (pow_dvd_pow _ (blockDepth_le β)).trans <| by
    simpa using map_dvd (WittVector.ofPadicInt p (AlgebraicClosure (ZMod p))) (Ideal.mem_span_singleton.1 (w.appr_spec _))
variable (T ξ θ) in
def distributionsAt : M.Sub Unit :=
  (⨅ β, (X.y β).step 0) ⊓ T.inf fun β => (X.x β (ξ β.1)).step (-θ)
abbrev total (β : WittIndex ι n) : M.Filtration := (ConeAdd.coneAdd (X.x β 0) (X.y β))
theorem splits_total (β z γ) : (X.splitting β z).Splits (X.total γ) := by
  rw [total, ← X.coneAdd_eq γ z]
  exact (X.splits_x β z γ z fun _ => rfl).coneAdd (isOpposite _) (X.splits_y ..)
variable (β χ θ) in
abbrev orderAtMost : Submodule (AlgebraicClosure (ZMod p)) M.Carrier := ((X.x β χ).step (-θ)).toSubmodule
variable (β c) in
abbrev weightAtLeast : Submodule (AlgebraicClosure (ZMod p)) M.Carrier := ((X.y β).step c).toSubmodule
variable (β c) in
abbrev totalAtLeast : Submodule (AlgebraicClosure (ZMod p)) M.Carrier := ((X.total β).step c).toSubmodule
theorem mem_distributionsAt : v ∈ (X.distributionsAt T ξ θ).toSubmodule ↔
    (∀ β, v ∈ X.weightAtLeast β 0) ∧ ∀ β ∈ T, v ∈ X.orderAtMost β (ξ β.1) θ := by
  simp [distributionsAt, mem_iInf, Sub.mem_finset_inf]
variable (β χ θ) in
def distributionsUpTo : Submodule (AlgebraicClosure (ZMod p)) M.Carrier :=
  X.weightAtLeast β 0 ⊓ (X.orderAtMost β χ θ ⊔ X.weightAtLeast β ((p ^ (S.a + 1)) : ℕ))
theorem distributionsAt_le (hβ : β ∈ T) :
    (X.distributionsAt T ξ θ).toSubmodule ≤ X.distributionsUpTo β (ξ β.1) θ := fun _ hv =>
  have ⟨inside, order⟩ := X.mem_distributionsAt.1 hv
  ⟨inside β, Submodule.mem_sup_left (order β hβ)⟩
theorem distributionsUpTo_mono (le : θ ≤ θ') :
    X.distributionsUpTo β χ θ ≤ X.distributionsUpTo β χ θ' :=
  inf_le_inf_left _ (sup_le_sup_right (fun _ hv => (X.x β χ).antitone_step (neg_le_neg le) hv) _)
theorem mem_totalAtLeast (order : v ∈ X.orderAtMost β z θ) (weight : v ∈ X.weightAtLeast β c)
    (le : s ≤ c - θ) : v ∈ X.totalAtLeast β s := by
  rw [totalAtLeast, total, ← X.coneAdd_eq β z]
  exact ((ConeAdd.coneAdd (X.x β z) (X.y β))).antitone_step (by linarith)
    ((X.x β z).step_inf_step_le_step_coneAdd _ (-θ) c (Sub.mem_inf.2 ⟨order, weight⟩))
variable (β z k) in
abbrev level : Module.End (AlgebraicClosure (ZMod p)) M.Carrier := (X.splitting β z).level (p ^ (S.a + 1)) k
theorem up_eq_up : (X.splitting β z).up = (X.splitting β z').up := by simp [X.up_eq]
theorem level_mem_weightAtLeast (hv : k = 0 → v ∈ X.weightAtLeast β 0) :
    X.level β z k v ∈ X.weightAtLeast β k := by
  rw [weightAtLeast, ← X.up_eq β z] at *
  exact level_apply_mem_step hv
theorem level_mem_of_ne_last {B} (top : X.weightAtLeast β ((p ^ (S.a + 1)) : ℕ) ≤ B)
    (mem : k ≠ .last _ → X.level β z k v ∈ B) : X.level β z k v ∈ B := by
  obtain rfl | ne := eq_or_ne k (.last _)
  · exact top (X.level_mem_weightAtLeast (k := .last _) (by simp [NeZero.ne p]))
  · exact mem ne
theorem weightAtLeast_le_ker (ne : k ≠ .last _) (le : k + 1 ≤ s) :
    X.weightAtLeast β s ≤ (X.level β z k).ker :=
  fun _ hv => (X.up_eq β z ▸ step_le_ker_level s ne le) hv
theorem level_mem_orderAtMost (ne : k ≠ .last _) (le : k + 1 ≤ s)
    (hv : v ∈ X.orderAtMost β z θ ⊔ X.weightAtLeast β s) :
    X.level β z k v ∈ X.orderAtMost β z θ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add, X.weightAtLeast_le_ker ne le hb, add_zero]
  exact level_mem_stabilizer _ _ (X.splits_x β z β z fun _ => rfl) _ a ha
theorem level_mem_totalAtLeast (ne : k ≠ .last _) (hv : v ∈ X.distributionsUpTo β z θ)
    (le : s ≤ k - θ) : X.level β z k v ∈ X.totalAtLeast β s :=
  X.mem_totalAtLeast (X.level_mem_orderAtMost ne (mod_cast Fin.val_lt_last ne) hv.2)
    (X.level_mem_weightAtLeast fun _ => hv.1) le
theorem level_mem_orderAtMost_of_total (ne : k ≠ .last _) (hv : v ∈ X.totalAtLeast β s)
    (le : k + 1 - θ ≤ s) : X.level β z k v ∈ X.orderAtMost β z θ := by
  rw [totalAtLeast, total, ← X.coneAdd_eq β z] at hv
  have split : ((ConeAdd.coneAdd (X.x β z) (X.y β))).step s ≤ (X.x β z).step (-θ) ⊔ (X.y β).step (k + 1) :=
    step_coneAdd_le le_sup_left le_sup_right (by linarith)
  exact X.level_mem_orderAtMost ne le_rfl ((Sub.toSubmodule_sup ..).le (split hv))
variable (β) in
def blockOperators : Subalgebra (AlgebraicClosure (ZMod p)) (Module.End (AlgebraicClosure (ZMod p)) M.Carrier) :=
  M.stabilizer {x | ∀ z, (X.splitting β z).Splits x}
theorem level_mem_blockOperators : X.level β z k ∈ X.blockOperators β :=
  fun x hx => level_mem_stabilizer _ x (hx z)
variable (β χ χ' c) in
def moving : Submodule (AlgebraicClosure (ZMod p)) (Module.End (AlgebraicClosure (ZMod p)) M.Carrier) where
  carrier := {u ∈ X.blockOperators β |
    ∀ ⦃θ v⦄, v ∈ X.distributionsUpTo β χ θ → u v ∈ X.distributionsUpTo β χ' (θ + c)}; add_mem' h h' := ⟨add_mem h.1 h'.1, fun _ _ hv => add_mem (h.2 hv) (h'.2 hv)⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ => zero_mem _⟩
  smul_mem' a _ h := ⟨SMulMemClass.smul_mem a h.1, fun _ _ hv => Submodule.smul_mem _ a (h.2 hv)⟩
variable (β c) in
def levelsAbove : Submodule (AlgebraicClosure (ZMod p)) M.Carrier where
  carrier := {v | ∀ ⦃l : Fin ((p ^ (S.a + 1)) + 1)⦄, l ≤ c → ∀ z, X.level β z l v = 0}; add_mem' h h' _ le := by simp [h le, h' le]
  zero_mem' := by simp
  smul_mem' a _ h _ le := by simp [h le]
theorem levelsAbove_anti : Antitone (X.levelsAbove β) := fun _ _ le _ hv _ low => hv (low.trans le)
theorem mem_levelsAbove_of_neg (neg : c < 0) : v ∈ X.levelsAbove β c :=
  fun l le => absurd (le.trans_lt neg) l.1.cast_nonneg.not_gt
variable (β I) in
def weightRaising : Submodule (AlgebraicClosure (ZMod p)) (Module.End (AlgebraicClosure (ZMod p)) M.Carrier) where
  carrier := {u | ∀ ⦃v⦄ c, (↑I.support ⊆ Iic β → v ∈ X.levelsAbove β (c - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) I)) →
    u v ∈ X.levelsAbove β c}; add_mem' h h' _ c hv := add_mem (h c hv) (h' c hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' a _ h _ c hv := Submodule.smul_mem _ a (h c hv)
variable (β χ χ' c I) in
abbrev raising : Submodule (AlgebraicClosure (ZMod p)) (Module.End (AlgebraicClosure (ZMod p)) M.Carrier) :=
  X.moving β χ χ' ((Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) I + c) ⊓ X.weightRaising β I
section
variable {X} {χ'' : WittVector p (AlgebraicClosure (ZMod p))} {c' c'' : ℝ}
theorem apply_mem_weightAtLeast (hu : u ∈ X.blockOperators β) :
    v ∈ X.weightAtLeast γ c → u v ∈ X.weightAtLeast γ c :=
  hu _ (X.splits_y β · γ) c v
theorem moving_mono (le : c ≤ c') : X.moving β χ χ' c ≤ X.moving β χ χ' c' :=
  fun _ hu => ⟨hu.1, fun _ _ hv => X.distributionsUpTo_mono (by linarith) (hu.2 hv)⟩
theorem mul_mem_moving (hu : u ∈ X.moving β χ' χ'' c) (hu' : u' ∈ X.moving β χ χ' c')
    (le : c' + c ≤ c'') : u * u' ∈ X.moving β χ χ'' c'' :=
  moving_mono le ⟨mul_mem hu.1 hu'.1, fun _ _ hv => add_assoc _ c' c ▸ hu.2 (hu'.2 hv)⟩
theorem mul_mem_weightRaising (hu : u ∈ X.weightRaising β I) (hu' : u' ∈ X.weightRaising β J) :
    u * u' ∈ X.weightRaising β (I + J) := by
  refine fun v c high => hu c fun hI => hu' _ fun hJ => ?_
  simpa [sub_sub] using high ((Finsupp.supported ℕ ℕ _).add_mem hI hJ)
theorem weightRaising_le (hJ : J ∈ (WittJet.translate n ξ (monomial I (1 : (AlgebraicClosure (ZMod p))))).support) :
    X.weightRaising β I ≤ X.weightRaising β J := fun _ hu _ c high => hu c fun block =>
  have ⟨block', light⟩ :=
    mem_supportedWeightLE.1 (translate_monomial_mem_supportedWeightLE ξ ⟨block, le_rfl⟩) J hJ
  X.levelsAbove_anti (sub_le_sub_left light c) (high block')
end
theorem level_mul_level_mem_raising {l} (le : l ≤ k) (block : ↑I.support ⊆ Iic β)
    (rise : (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) I = k - l) : X.level β z' k * X.level β z l ∈ X.raising β z z' 1 I := by
  have mem : X.level β z' k * X.level β z l ∈ X.blockOperators β :=
    mul_mem X.level_mem_blockOperators X.level_mem_blockOperators
  refine ⟨⟨mem, fun θ v hv => ⟨apply_mem_weightAtLeast mem hv.1, ?order⟩⟩,
    fun v c high j low _ => ?weight⟩
  case order =>
    refine X.level_mem_of_ne_last le_sup_right fun ne => Submodule.mem_sup_left ?_
    have total : X.level β z l v ∈ X.totalAtLeast β (l - θ) :=
      X.level_mem_totalAtLeast (ne_top_of_le_ne_top ne le) hv le_rfl
    exact X.level_mem_orderAtMost_of_total ne total (by linarith)
  case weight =>
    obtain below | above := lt_or_ge j k
    ·
      exact (have eqStep1 := level_mul_level X.up_eq_up below; congr(($eqStep1) _))
    ·
      have small : l ≤ c - (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) I := by linarith [(mod_cast above : (k : ℝ) ≤ j)]
      simp [high block small]
variable (β) in
def blockSubspaces : Sublattice (Submodule (AlgebraicClosure (ZMod p)) M.Carrier) where
  carrier := {A | ∀ γ ≠ β, ∀ u ∈ X.blockOperators γ, A ∈ u.invtSubmodule}
  supClosed' _ h _ h' γ ne u hu := u.invtSubmodule.sup_mem (h γ ne u hu) (h' γ ne u hu)
  infClosed' _ h _ h' γ ne u hu := u.invtSubmodule.inf_mem (h γ ne u hu) (h' γ ne u hu)
theorem orderAtMost_mem : X.orderAtMost β χ θ ∈ X.blockSubspaces β :=
  fun γ ne _ hu => hu _ (X.splits_x γ · β χ (absurd · ne.symm)) _
theorem weightAtLeast_mem : X.weightAtLeast β c ∈ X.blockSubspaces β :=
  fun _ _ _ hu _ => apply_mem_weightAtLeast hu
theorem totalAtLeast_mem : X.totalAtLeast β c ∈ X.blockSubspaces β :=
  fun γ _ _ hu => hu _ (X.splits_total γ · β) c
theorem distributionsUpTo_mem : X.distributionsUpTo β χ θ ∈ X.blockSubspaces β :=
  Sublattice.inf_mem X.weightAtLeast_mem (Sublattice.sup_mem X.orderAtMost_mem X.weightAtLeast_mem)
section
variable (z : WittIndex ι n → ℕ) (ω : WittIndex ι n → Fin (p ^ (S.a + 1) + 1))
  {f : WittIndex ι n → Module.End (AlgebraicClosure (ZMod p)) M.Carrier}
def projectedProduct : (WittIndex ι n → Module.End (AlgebraicClosure (ZMod p)) M.Carrier) →ₘₗ[(AlgebraicClosure (ZMod p))] Module.End (AlgebraicClosure (ZMod p)) M.Carrier :=
  (orderedProduct (AlgebraicClosure (ZMod p))).compLinearMap fun β => .mulLeft (AlgebraicClosure (ZMod p)) (X.level β (z β) (ω β))
theorem mem_of_forall_projectedProduct_mem [DecidableEq ι] {A : Submodule (AlgebraicClosure (ZMod p)) M.Carrier}
    (mem : ∀ ω, X.projectedProduct z ω f v ∈ A) : orderedProduct (AlgebraicClosure (ZMod p)) f v ∈ A := by
  have sum : orderedProduct (AlgebraicClosure (ZMod p)) f = ∑ ω, X.projectedProduct z ω f := by
    simp [projectedProduct, ← Finset.sum_mul, (completeOrthogonalIdempotents_level ..).complete,
      ← (orderedProduct (AlgebraicClosure (ZMod p))).map_sum fun β k => X.level β (z β) k * f β]
  rw [sum, LinearMap.sum_apply]
  exact sum_mem fun ω _ => mem ω
variable {X z ω}
theorem weight_le_of_projectedProduct_ne_zero (hf : f β ∈ X.weightRaising β I)
    (ne : X.projectedProduct z ω f ≠ 0) : ↑I.support ⊆ Iic β ∧ (Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)) I ≤ ω β := by
  by_contra! heavy
  have above (v) : f β v ∈ X.levelsAbove β (ω β) :=
    hf _ fun block => X.mem_levelsAbove_of_neg (sub_neg.2 (heavy block))
  have factor : X.level β (z β) (ω β) * f β = 0 := LinearMap.ext (above · le_rfl (z β))
  exact ne ((orderedProduct (AlgebraicClosure (ZMod p))).map_coord_zero (m := fun β => X.level β (z β) (ω β) * f β) β factor)
variable (hf : ∀ β, f β ∈ X.blockOperators β)
include hf
theorem projectedProduct_mem {A B} (hA : A ∈ X.blockSubspaces β) (hB : B ∈ X.blockSubspaces β)
    (maps : ∀ v ∈ A, X.level β (z β) (ω β) (f β v) ∈ B) (hv : v ∈ A) :
    X.projectedProduct z ω f v ∈ B :=
  have block (γ) := mul_mem (X.level_mem_blockOperators (z := z γ) (k := ω γ)) (hf γ)
  orderedProduct_apply_mem β (fun γ ne => ⟨hA γ ne _ (block γ), hB γ ne _ (block γ)⟩) maps hv
theorem projectedProduct_mem_weightAtLeast (hv : v ∈ X.weightAtLeast β 0) :
    X.projectedProduct z ω f v ∈ X.weightAtLeast β (ω β) :=
  projectedProduct_mem hf X.weightAtLeast_mem X.weightAtLeast_mem
    (fun _ hu => X.level_mem_weightAtLeast fun _ => apply_mem_weightAtLeast (hf β) hu) hv
end
theorem projectedProduct_mem_distributionsAt {w : ι → ℤ_[p]} {f ω}
    (moves : ∀ β, f β ∈ X.moving β (ξ β.1) (.ofPadicInt p (AlgebraicClosure (ZMod p)) (w β.1)) c) (ne : ∀ β, ω β ≠ .last _)
    (hv : v ∈ (X.distributionsAt T ξ θ).toSubmodule) :
    X.projectedProduct (fun β => (w β.1).appr n) ω f v ∈
      (X.distributionsAt T (.ofPadicInt p (AlgebraicClosure (ZMod p)) <| w ·) (θ + c)).toSubmodule := by
  have block (β) : f β ∈ X.blockOperators β := (moves β).1
  refine X.mem_distributionsAt.2 ⟨fun β => ?weight, fun β hβ => ?order⟩
  case weight =>
    exact (X.y β).antitone_step (by positivity)
      (projectedProduct_mem_weightAtLeast block ((X.mem_distributionsAt.1 hv).1 β))
  case order =>
    refine projectedProduct_mem block X.distributionsUpTo_mem X.orderAtMost_mem (fun m hm => ?_)
      (X.distributionsAt_le hβ hv)
    have moved : f β m ∈ X.distributionsUpTo β (.ofPadicInt p (AlgebraicClosure (ZMod p)) (w β.1)) (θ + c) := (moves β).2 hm
    simp only [distributionsUpTo, orderAtMost, x_ofPadicInt] at moved ⊢
    exact X.level_mem_orderAtMost (ne β) (mod_cast Fin.val_lt_last (ne β)) moved.2
abbrev highSpan : M.Sub Unit := ⨆ β, (X.y β).step (p ^ (S.a + 1)) ⊔
  ((X.x β (lastPoint p β)).step (-S.N) ⊔ (X.total β).step S.Δ)
end DistributionModel
end LocalComparison
end
end

-- New.WittVanishing.Atlas.OrderWithModulus
section
open NumberField IsDedekindDomain Function Real
noncomputable section
namespace WittVanishing
variable (F : Type) [Field F] [NumberField F]
structure OrderWithModulus extends Subring (𝓞 F) where
  exponent : HeightOneSpectrum (𝓞 F) → ℕ
  finite : HasFiniteSupport exponent
  mem_of_forall : ∀ z, (∀ v, ∃ y ∈ toSubring, z - y ∈ v.asIdeal ^ exponent v) → z ∈ toSubring
  exists_sub_mem : ∀ β : HeightOneSpectrum (𝓞 F) → 𝓞 F,
    ∃ y ∈ toSubring, ∀ v, exponent v ≠ 0 → y - β v ∈ v.asIdeal
variable {F}
namespace OrderWithModulus
variable (R : OrderWithModulus F)
def modulusSize : Place F → ℝ := Place.divisorSize (R.exponent ·)
@[simp] theorem modulusSize_infinite (w) : R.modulusSize (.infinite w) = 0 := rfl
theorem modulusSize_nonneg : ∀ v, 0 ≤ R.modulusSize v := Place.divisorSize_nonneg (by simp)
theorem modulusSize_mem : ∀ v, R.modulusSize v ∈ v.valueGroup :=
  Place.divisorSize_mem (R.exponent ·)
theorem hasFiniteSupport_modulusSize : HasFiniteSupport R.modulusSize :=
  Place.hasFiniteSupport_divisorSize (R.finite.subset (by simp))
def minkowskiThreshold : ℝ := logDegreeRootDiscr F + placeAverage R.modulusSize
theorem logDegreeRootDiscr_le_minkowskiThreshold : logDegreeRootDiscr F ≤ R.minkowskiThreshold :=
  le_add_of_nonneg_right (placeAverage_nonneg R.modulusSize_nonneg)
theorem minkowskiThreshold_nonneg : 0 ≤ R.minkowskiThreshold := by
  linarith [one_le_logDegreeRootDiscr F, R.logDegreeRootDiscr_le_minkowskiThreshold]
section Radii
variable {r : Place F → ℝ} (finite : r.HasFiniteSupport) (mem : ∀ v, r v ∈ v.valueGroup)
  (volume : R.minkowskiThreshold ≤ placeAverage r)
include finite mem volume
theorem exists_ne_zero_abs_le :
    ∃ c ≠ 0, ∀ v, v.abs c ≤ exp (r v - R.modulusSize v) := by
  have hm := R.hasFiniteSupport_modulusSize
  refine exists_ne_zero_abs_le_exp
    (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_
  rwa [placeAverage_sub, le_sub_iff_add_le]
theorem strong_approximation (S : Set (Place F)) (q : F) :
    ∃ c, ∀ v, v.abs (c - S.indicator (fun _ ↦ q) v) ≤ exp (r v - R.modulusSize v) := by
  have hm := R.hasFiniteSupport_modulusSize
  refine exists_abs_sub_le_exp (by fun_prop) (fun v ↦ sub_mem (mem v) (R.modulusSize_mem v)) ?_ ?_
  · rwa [placeAverage_sub, le_sub_iff_add_le]
  ·
    filter_upwards [HeightOneSpectrum.eventually_mem_valuationRing q] with v integral
    by_cases hv : .finite v ∈ S <;> simp [hv, integral]
end Radii
def IsNear (τ : ℝ) (z : F) : Place F → Prop
  | .infinite w => w z ≤ exp τ
  | .finite v =>
    ∃ y ∈ R.toSubring, (Place.finite v).abs (z - y) ≤ exp (-R.modulusSize (.finite v))
variable {R} {τ : ℝ} {z : F}
theorem IsNear.of_abs_le :
    ∀ {v : Place F}, v.abs z ≤ exp (v.arch * τ - R.modulusSize v) → R.IsNear τ z v
  | .infinite _, le => by simpa using! le
  | .finite _, le => ⟨0, zero_mem _, by simpa using le⟩
variable (R) in
theorem isNear_one : ∀ v, R.IsNear 0 1 v
  | .infinite _ => by simp [IsNear]
  | .finite _ => ⟨1, one_mem _, by simp [exp_nonneg]⟩
theorem IsNear.abs_le : ∀ {v : Place F}, R.IsNear τ z v → v.abs z ≤ exp (v.arch * τ)
  | .infinite _, le => by simpa using! le
  | .finite v, ⟨y, _, close⟩ => by
    grw [← sub_add_cancel z y, Place.isNonarchimedean_abs_finite v _ _, close,
      Place.abs_finite_le_one_of_isIntegral v y.isIntegral_coe, ← R.modulusSize_nonneg]
    simp
theorem abs_le_iff_mem {v : HeightOneSpectrum (𝓞 F)} {y : 𝓞 F} :
    (Place.finite v).abs y ≤ exp (-R.modulusSize (.finite v)) ↔ y ∈ v.asIdeal ^ R.exponent v := by
  rw [← v.intValuation_le_pow_iff_mem, ← v.valuation_of_algebraMap (K := F),
    ← Place.abs_finite_le_exp_mul_valueGroupStep_iff, Int.cast_neg, neg_mul]
  rfl
theorem exists_mem_logHouseBall_of_forall_isNear (near : ∀ v, R.IsNear τ z v) :
    ∃ y ∈ R.logHouseBall τ, (y : F) = z := by
  obtain ⟨integral, house_le⟩ := isIntegral_and_house_le_iff.2 fun v ↦ (near v).abs_le
  obtain ⟨c, rfl⟩ : ∃ c : 𝓞 F, c = z := ⟨⟨z, integral⟩, rfl⟩
  have mem : c ∈ R.toSubring := R.mem_of_forall c fun v ↦
    (near (.finite v)).imp fun y ↦ .imp_right fun close ↦ abs_le_iff_mem.1 close
  exact ⟨c, ⟨mem, house_le⟩, rfl⟩
variable (R) in
theorem exists_ne_zero_mul_mem :
    ∃ m ≠ (0 : 𝓞 F), house (m : F) ≤ exp R.minkowskiThreshold ∧ ∀ x, m * x ∈ R.toSubring := by
  set φ := R.minkowskiThreshold
  obtain ⟨c, ne, small⟩ : ∃ c ≠ 0, ∀ v : Place F, v.abs c ≤ exp (v.arch * φ - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (Place.hasFiniteSupport_arch.mul_left (fun _ ↦ φ)) (by simp) (placeAverage_arch_mul φ).ge
  obtain ⟨m, ⟨-, size_le⟩, rfl⟩ : ∃ m ∈ R.logHouseBall φ, m = c :=
    exists_mem_logHouseBall_of_forall_isNear fun v ↦ .of_abs_le (small v)
  have mem (v : HeightOneSpectrum (𝓞 F)) : m ∈ v.asIdeal ^ R.exponent v :=
    abs_le_iff_mem.1 (by simpa using small (.finite v))
  refine ⟨m, by simpa using ne, size_le, fun x ↦ R.mem_of_forall _ fun v ↦ ⟨0, zero_mem _, ?_⟩⟩
  exact sub_mem (Ideal.mul_mem_right x _ (mem v)) (zero_mem _)
variable (F)
def top : OrderWithModulus F :=
  ⟨⊤, 0, hasFiniteSupport_zero, fun _ _ => trivial, fun _ ↦ ⟨0, trivial, by simp⟩⟩
theorem modulusSize_top : (top F).modulusSize = fun _ ↦ 0 := by
  ext (_ | _) <;> simp [modulusSize, top]
variable {F} in
theorem isNear_top {v : Place F} (le : v.abs z ≤ exp (v.arch * τ)) : (top F).IsNear τ z v :=
  .of_abs_le (by simpa [modulusSize_top])
theorem minkowskiThreshold_top : (top F).minkowskiThreshold = logDegreeRootDiscr F := by
  simp [minkowskiThreshold, modulusSize_top]
variable {F} in
theorem hasFiniteSupport_criticalValueExponent (n : ℕ) :
    HasFiniteSupport (criticalValueExponent (F := F) n) :=
  (HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F).subset
    fun v ↦ by simp +contextual [criticalValueExponent]
open MvPolynomial in
variable {F} in
theorem exists_isCriticalValue_sub_mem (n : ℕ) (β : HeightOneSpectrum (𝓞 F) → 𝓞 F) :
    ∃ y, IsCriticalValue n y ∧ ∀ v, criticalValueExponent n v ≠ 0 → y - β v ∈ v.asIdeal := by
  let e := criticalValueExponent (F := F) n
  let q (v : HeightOneSpectrum (𝓞 F)) := Ideal.absNorm v.asIdeal ^ e v
  obtain ⟨y, near⟩ : ∃ y, ∀ v, y - β v ^ q v ∈ v.asIdeal ^ e v :=
    HeightOneSpectrum.exists_forall_sub_mem_pow (hasFiniteSupport_criticalValueExponent n) _
  refine ⟨y, isCriticalValue_of_locally_intCoeffsToOrder fun v ↦ ?_, fun v ne ↦ ?_⟩
  ·
    let I := v.asIdeal.comap (MvPolynomial.eval id)
    have congruent : C (β v) ≡ X (β v) [SMOD I] := SModEq.sub_mem.2 (by simp [I])
    have powers : C (β v) ^ q v ≡ X (β v) ^ q v [SMOD I ^ (e v + 1)] :=
      congruent.pow_pow_add_one (by simp [I, Ideal.absNorm_mem]) _
    have constant : C (y - β v ^ q v) ∈ I ^ e v := C_mem_comap_pow (near v)
    have close : C y - X (β v) ^ q v ∈ I ^ e v := by
      simpa using add_mem constant (Ideal.pow_le_pow_right (by omega) (SModEq.sub_mem.1 powers))
    exact ⟨_, pow_mem X_mem_intCoeffsToOrder _, close⟩
  · simpa [q] using add_mem (Ideal.pow_le_self ne (near v)) (v.pow_absNorm_pow_sub_mem (β v) (e v))
def criticalValues (n : ℕ) : OrderWithModulus F where
  toSubring := (intCoeffsToOrder F n).comap MvPolynomial.C
  exponent := criticalValueExponent n
  finite := hasFiniteSupport_criticalValueExponent n
  mem_of_forall _ := isCriticalValue_of_forall_sub_mem
  exists_sub_mem := exists_isCriticalValue_sub_mem n
theorem placeAverage_modulusSize_criticalValues_le (n : ℕ) :
    placeAverage (criticalValues F n).modulusSize ≤ n ^ 2 * log (rootDiscr F) := by
  rw [modulusSize, placeAverage_divisorSize, log_rootDiscr_eq_primeAverage,
    ← primeAverage_const_mul]
  exact primeAverage_mono (fun v ↦ mod_cast criticalValueExponent_le v)
    ((hasFiniteSupport_criticalValueExponent n).subset (by simp [criticalValues]))
    ((HeightOneSpectrum.hasFiniteSupport_differentExponent ℚ F).mul_right (fun _ ↦ (n : ℝ) ^ 2))
end OrderWithModulus
end WittVanishing
end
end

-- New.WittVanishing.CriticalValue.SmallMultiples
section
open NumberField Module Real Finset MvPolynomial
noncomputable section
namespace WittVanishing
open Polynomial in
theorem eq_zero_of_sum_mul_inv_pow_eq_zero {H m : ℕ} (pos : 0 < H) {c : Fin m → ℤ}
    (lt : ∀ j, |c j| < H) (eq : ∑ i : Fin m, c i * (H : ℚ)⁻¹ ^ (i : ℕ) = 0) : c = 0 := by
  let P := ofFn m c
  have coeff_lt (i) : |P.coeff i| < H := by
    obtain lt_m | le := lt_or_ge i m <;> simp [P, *]
  have root : P.aeval (H : ℚ)⁻¹ = 0 := by simpa [P, ofFn_eq_sum_monomial] using eq
  have dvd := den_dvd_of_is_root root
  rw [← Int.natAbs_dvd, Rat.isFractionRingDen, Rat.inv_natCast_den_of_pos pos] at dvd
  simpa [P, map_eq_zero_iff _ (injective_ofFn m)] using Int.eq_zero_of_abs_lt_dvd dvd (coeff_lt _)
variable {F : Type} [Field F] [NumberField F] {S S' : Finset (𝓞 F)} {a : 𝓞 F} {Y : ℝ} {j k : ℕ}
namespace IntegerVarPolynomial
def smallMultipleSpan (S : Finset (𝓞 F)) (Y : ℝ) (a : F) (k : ℕ) :
    Submodule ℚ (IntegerVarPolynomial F) :=
  .span ℚ {p | IsShort ℤ S Y k p ∧ ∃ q : 𝓞 F, value p = a * q ∧ house (q : F) ≤ Y ^ k}
theorem smallMultipleSpan_mono {a : F} (hY : 1 ≤ Y) (hS : S ⊆ S') :
    smallMultipleSpan S Y a k ≤ smallMultipleSpan S' Y a k :=
  Submodule.span_mono fun _ => .imp_left (·.mono hY le_rfl hS)
structure Approximates (S : Finset (𝓞 F)) (Y : ℝ) (a : 𝓞 F) (k : ℕ) (P : IntegerVarPolynomial F)
    (u : 𝓞 F ⧸ Ideal.span {a}) (ξ : F) : Prop where
  short : IsShort ℤ S Y k P
  congruent : ∃ y : 𝓞 F, value P = y ∧ y = u
  near : house ((value P - ξ) / a) + house ξ ≤ Y ^ k
namespace Approximates
variable {P P' : IntegerVarPolynomial F} {u u' : 𝓞 F ⧸ Ideal.span {a}} {ξ ξ' : F}
theorem natCast {H : ℕ} (le : H ≤ Y ^ k) : Approximates S Y a k H H H where
  short := by simpa using isShort_C (F := F) (S := S) (z := (H : ℤ)) (by simpa [house])
  congruent := ⟨H, by simp, by simp⟩
  near := by simpa [house]
theorem one : Approximates S Y a 0 1 1 1 := by simpa using natCast (H := 1) (by simp)
theorem mono (h : Approximates S Y a j P u ξ) (hY : 1 ≤ Y) (hk : j ≤ k) (hS : S ⊆ S') :
    Approximates S' Y a k P u ξ :=
  ⟨h.short.mono hY hk hS, h.congruent, h.near.trans (pow_le_pow_right₀ hY hk)⟩
theorem mul (h : Approximates S Y a j P u ξ) (h' : Approximates S Y a k P' u' ξ') :
    Approximates S Y a (j + k) (P * P') (u * u') (ξ * ξ') where
  short := h.short.mul h'.short
  congruent := by
    obtain ⟨y, value_eq, rfl⟩ := h.congruent
    obtain ⟨y', value_eq', rfl⟩ := h'.congruent
    exact ⟨y * y', by simp [value_eq, value_eq'], rfl⟩
  near := by
    let w := (value P - ξ) / a
    let w' := (value P' - ξ') / a
    have error_eq : (value (P * P') - ξ * ξ') / a = w * value P' + ξ * w' := by
      rw [map_mul]
      ring
    have nonneg := house_nonneg (K := F)
    calc _ ≤ house w * house (value P') + house ξ * (house w' + house ξ') := by
          grw [error_eq, house_add_le, house_mul_le, house_mul_le, house_mul_le, mul_add, add_assoc]
      _ ≤ (house w + house ξ) * Y ^ k := by
          grw [h'.short.house_value_le, h'.near, add_mul] <;> apply nonneg
      _ ≤ Y ^ (j + k) := by
          have := h'.short.pow_nonneg
          grw [h.near, pow_add]
theorem smodEq (h : Approximates S Y a j P u ξ) (h' : Approximates S Y a k P' u ξ) (hY : 2 ≤ Y)
    (ha : a ≠ 0) {l : ℕ} (lt : max j k < l := by omega) :
    P ≡ P' [SMOD smallMultipleSpan S Y a l] := by
  obtain ⟨y, value_eq, rfl⟩ := h.congruent
  obtain ⟨y', value_eq', same⟩ := h'.congruent
  obtain ⟨q, eq⟩ : a ∣ y - y' := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 same.symm)
  replace eq : value P - value P' = a * q := by
    rw [value_eq, value_eq']
    exact_mod_cast eq
  refine SModEq.sub_mem.2 (Submodule.subset_span ⟨h.short.sub hY h'.short, q, by rwa [map_sub], ?_⟩)
  calc house (q : F) = house ((value P - ξ) / a - (value P' - ξ) / a) := by simp [← sub_div, eq, ha]
    _ ≤ Y ^ j + Y ^ k := by
        grw [house_sub_le]
        linarith [h.near, h'.near, house_nonneg ξ]
    _ ≤ Y ^ l := pow_add_pow_le_pow hY lt
end Approximates
end IntegerVarPolynomial
open IntegerVarPolynomial
theorem smodEq_inv_pow (hY : 2 ≤ Y) (ha : a ≠ 0) {H l m : ℕ} {u : 𝓞 F ⧸ Ideal.span {a}}
    (inverse : H * u = 1) (pos : 0 < H) (H_le : H ≤ Y ^ j)
    {p : ℕ → IntegerVarPolynomial F}
    (hp : ∀ i ≤ m, Approximates S Y a l (p i) (u ^ i) ((H : F)⁻¹ ^ i)) (lt : j + l < k) :
    p m ≡ (H : ℚ)⁻¹ ^ m • 1 [SMOD smallMultipleSpan S Y a k] := by
  induction m with
  | zero =>
    have first : Approximates S Y a l (p 0) 1 1 := by simpa using hp
    simpa using first.smodEq .one hY ha (l := k)
  | succ i ih =>
    have next : Approximates S Y a (j + l) (H * p (i + 1)) (u ^ i) ((H : F)⁻¹ ^ i) := by
      simpa [pow_succ', ← mul_assoc, inverse, pos.ne', -inv_pow] using
        (Approximates.natCast H_le).mul (hp _ le_rfl)
    have step : H * p (i + 1) ≡ (H : ℚ)⁻¹ ^ i • 1 [SMOD smallMultipleSpan S Y a k] :=
      (next.smodEq (hp i i.le_succ) hY ha).trans (ih fun i le => hp i le.step)
    simpa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, pos.ne', smul_smul, pow_succ'] using
      step.smul (H : ℚ)⁻¹
variable (ha : a ≠ 0) (a_le : 1 + exp (logDegreeRootDiscr F) * house (a : F) ≤ Y)
include ha a_le
theorem exists_approximates_X (u : 𝓞 F ⧸ Ideal.span {a}) {ξ : F} (hξ : house ξ ≤ 1) :
    ∃ t : 𝓞 F, house (t : F) ≤ Y ∧ Approximates {t} Y a 1 (X t) u ξ := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  let ρ := exp (logDegreeRootDiscr F)
  obtain ⟨q, near⟩ : ∃ q : 𝓞 F, house ((x - ξ) / a - q : F) ≤ ρ := by
    simpa [house_le_iff_forall_embedding] using
      exists_integer_norm_sub_le (x := fun σ => σ ((x - ξ) / a : F)) (by simp)
  set w : F := (x - ξ) / a - q
  let t := x - q * a
  have t_eq : t = ξ + w * a := by simp [t, w, sub_mul, ha, ← add_sub_assoc]
  have one_le : 1 ≤ house (a : F) :=
    one_le_house_of_isIntegral a.isIntegral_coe (by simpa using ha)
  have t_le : house (t : F) ≤ Y := by
    grw [t_eq, house_add_le, house_mul_le, near, hξ, a_le]
  refine ⟨t, t_le, isShort_X (mem_singleton_self t) t_le, ⟨t, value_X t, by simp [t]⟩, ?_⟩
  calc house ((value (X t) - ξ) / a) + house ξ = house w + house ξ := by simp [t_eq, ha]
    _ ≤ 1 + ρ * house (a : F) := by grw [← one_le, near, hξ, mul_one, add_comm]
    _ ≤ Y ^ 1 := by simpa using a_le
theorem exists_approximates_pow (u : 𝓞 F ⧸ Ideal.span {a}) {ξ : F} (hξ : house ξ ≤ 1) (l : ℕ) :
    ∃ U : Finset (𝓞 F), FewSmallIntegers U l Y ∧
      ∀ i < 2 ^ l, ∃ p, Approximates U Y a l p (u ^ i) (ξ ^ i) := by
  classical
  have one_le : 1 ≤ Y := by
    grw [← a_le, ← house_nonneg, mul_zero, add_zero]
  induction l with
  | zero => exact ⟨∅, ⟨le_rfl, by simp⟩, by simpa using ⟨1, Approximates.one⟩⟩
  | succ l ih =>
    obtain ⟨U, hU, powers⟩ := ih
    obtain ⟨t, t_le, ht⟩ := exists_approximates_X ha a_le (u ^ 2 ^ l) (ξ := ξ ^ 2 ^ l)
      ((house_pow ..).trans_le (pow_le_one₀ (house_nonneg _) hξ))
    refine ⟨U ∪ {t}, hU.union ⟨le_rfl, by simpa⟩, fun i hi => ?_⟩
    obtain lt | le := lt_or_ge i (2 ^ l)
    · exact (powers i lt).imp fun p hp => hp.mono one_le l.le_succ subset_union_left
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨p, hp⟩ := powers i (by omega)
    rw [pow_add, pow_add]
    exact ⟨p * X t, (hp.mono one_le le_rfl (by simp)).mul (ht.mono one_le le_rfl (by simp))⟩
theorem exists_eq_value_add_mul {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ G : Finset (𝓞 F), FewSmallIntegers G ((l + 2) * l) Y ∧
      ∀ x : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ G ((l + 2) * l), ∃ q : 𝓞 F, x = value c + a * q := by
  classical
  obtain ⟨g, generates⟩ :=
    exists_generators_mod_ideal hl (I := .span {a}) (by simpa using ha)
  choose U hU powers using fun j =>
    exists_approximates_pow ha a_le (g j) (ξ := 0) (by simp [house]) l
  choose p hp using fun j (i : Fin (2 ^ l)) => powers j i i.2
  choose y value_eq congruent using fun j i => (hp j i).congruent
  let G := univ.biUnion U
  have hG : FewSmallIntegers G ((l + 2) * l) Y :=
    { card_le := by grw [card_biUnion_le_card_mul _ _ l fun j _ => (hU j).card_le, card_fin]
      house_le x hx := (mem_biUnion.1 hx).elim fun j hj => (hU j).house_le x hj.2 }
  refine ⟨G, hG, fun x => ?_⟩
  obtain ⟨r, hr, near⟩ := generates x
  have degree (j) : (minpoly ℤ (g j)).natDegree ≤ 2 ^ l := by
    grw [minpoly.natDegree_le, RingOfIntegers.rank, hl]
  obtain ⟨z, rfl⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (Algebra.mem_span_prod_pow degree hr)
  obtain ⟨q, eq⟩ : a ∣ x - ∑ e, z e • ∏ j, y j (e j) := by
    simpa [← Ideal.Quotient.eq_zero_iff_dvd, congruent] using Ideal.Quotient.eq_zero_iff_mem.2 near
  have mem (e : Fin (l + 2) → Fin (2 ^ l)) :
      ∏ j, p j (e j) ∈ ofDegreeLE ℤ G ((l + 2) * l) := by
    simpa using SetLike.prod_mem_graded _ (fun _ => l) _ (F := univ) fun j hj =>
      ofDegreeLE_mono (hp j (e j)).short.mem le_rfl (subset_biUnion_of_mem U hj)
  refine ⟨∑ e, z e • ∏ j, p j (e j), sum_mem fun e _ => zsmul_mem (mem e) _, q, ?_⟩
  simp [value_eq, eq_add_of_sub_eq' eq]
theorem exists_one_mem_smallMultipleSpan (large : BoundsDegreeDiscr F Y) {r : ℕ}
    (hr : 2 * finrank ℚ F ≤ 2 ^ r) (hk : 3 * r + 7 ≤ k) :
    ∃ U : Finset (𝓞 F), FewSmallIntegers U r Y ∧ 1 ∈ smallMultipleSpan U Y a k := by
  have one_le := large.one_le
  have le_pow : Y ≤ Y ^ (r + 3) := le_self_pow₀ one_le (by omega)
  have mul_log_le : finrank ℚ F * log (house (a : F)) ≤ Y := by
    have nonneg := house_nonneg (a : F)
    grw [log_le_self nonneg]
    nlinarith [a_le, hundred_mul_finrank_le_exp F]
  obtain ⟨H, coprime, lt_H, H_le⟩ : ∃ H : ℕ, IsCoprime (H : 𝓞 F) a ∧
      (H : ℝ) ∈ Set.Ioc (Y ^ (r + 3)) ((Y ^ (r + 3)) ^ 2) :=
    exists_isCoprime_mem_Ioc ha le_rfl (large.hundred_le.trans le_pow) (mul_log_le.trans le_pow)
  rw [← pow_mul] at H_le
  have pos : 0 < H := Nat.cast_pos.1 (lt_H.trans' (by positivity))
  obtain ⟨u, inverse⟩ : ∃ u : 𝓞 F ⧸ Ideal.span {a}, H * u = 1 := by
    simpa [isCoprime_zero_right, isUnit_iff_exists_inv] using
      coprime.map (Ideal.Quotient.mk (.span {a}))
  have inv_le : house (H : F)⁻¹ ≤ 1 := by
    simp [house_le_iff_forall_embedding, inv_le_one_of_one_le₀, pos.nat_succ_le]
  obtain ⟨U, hU, powers⟩ := exists_approximates_pow ha a_le u inv_le r
  choose! p hp using powers
  refine ⟨U, hU, ?_⟩
  set N := smallMultipleSpan U Y a k
  have short (i : Fin (2 * finrank ℚ F)) : IsShort ℤ U Y r (p i) := (hp i (by omega)).short
  have congruent (i : Fin (2 * finrank ℚ F)) : p i ≡ (H : ℚ)⁻¹ ^ (i : ℕ) • 1 [SMOD N] :=
    smodEq_inv_pow large.two_le ha inverse pos H_le (fun i _ => hp i (by omega)) (by omega)
  obtain ⟨c, c_ne, c_le, value_eq⟩ := exists_value_sum_zsmul_eq_zero large short
  have relation_mem : ∑ i, c i • p i ∈ N := Submodule.subset_span
    ⟨(isShort_sum_zsmul large short c_le).mono one_le, 0, by simpa using value_eq,
      by simpa [house] using by positivity⟩
  let κ := ∑ i : Fin (2 * finrank ℚ F), c i * (H : ℚ)⁻¹ ^ (i : ℕ)
  have constant_mem : κ • 1 ∈ N := SModEq.zero.1 <|
    calc κ • 1 ≡ ∑ i, c i • p i [SMOD N] := by
          simp only [κ, sum_smul, mul_smul, ← Int.cast_smul_eq_zsmul ℚ]
          exact SModEq.sum fun i _ => (congruent i).symm.smul _
      _ ≡ 0 [SMOD N] := SModEq.zero.2 relation_mem
  have ne_zero : κ ≠ 0 :=
    mt (eq_zero_of_sum_mul_inv_pow_eq_zero pos fun i => mod_cast (c_le i).trans_lt lt_H) c_ne
  exact (N.smul_mem_iff ne_zero).1 constant_mem
end WittVanishing
end
end

-- New.WittVanishing.CriticalValue.SeparatingPolynomial
section
open NumberField Module Real Finset MvPolynomial WittVanishing.IntegerVarPolynomial
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {k : ℕ}
theorem IntegerVarPolynomial.IsShort.exists_separatesConjugates {E : IntegerVarPolynomial F}
    (hE : IsShort F S 3 k E) (value_eq : value E = 1)
    (small : Pairwise fun τ σ => ‖conjValue τ σ E‖ ≤ 1 / (2 * finrank ℚ F)) :
    ∃ E', IsShort F S 3 (k + 1) E' ∧ SeparatesConjugates E' ∧ value E' = 1 := by
  classical
  let Ψ (Q : IntegerVarPolynomial F) : F →ₗ[ℚ] F :=
    Q.coeff.sum fun m c => (Algebra.traceForm ℚ F (value (monomial m 1))).smulRight c
  have matrix (Q) (σ : F →+* ℂ) (x) : ∑ τ, conjValue τ σ Q * τ x = σ (Ψ Q x) := by
    have expand (τ) : conjValue τ σ Q = Q.coeff.sum fun m c => σ c * m.prod (τ · ^ ·) := rfl
    simp [expand, Ψ, Rat.smul_def, ratCast_trace_eq_sum, value, aeval_monomial, Finsupp.prod,
      Finsupp.sum, sum_mul, sum_comm (γ := F →+* ℂ), mul_rotate (σ _)]
  have error (x : F) : house (Ψ E x - x) ≤ house x / 2 := house_le_iff_forall_embedding.2 fun σ =>
    calc ‖σ (Ψ E x - x)‖ = ‖∑ τ ∈ univ.erase σ, conjValue τ σ E * τ x‖ := by
          simp [← matrix, conjValue_self, value_eq]
      _ ≤ ∑ _τ ∈ univ.erase σ, 1 / (2 * finrank ℚ F) * house x := norm_sum_le_of_le _ fun τ hτ =>
          norm_mul_le_of_le (small (ne_of_mem_erase hτ)) (norm_embedding_le_house x τ)
      _ ≤ house x / 2 := by
          have nonneg := house_nonneg x
          have degree_pos : 0 < finrank ℚ F := finrank_pos
          grw [erase_subset]
          simp [Embeddings.card, field]
  have house_le (x : F) : house x ≤ 2 * house (Ψ E x) := by
    have triangle : house x ≤ house (Ψ E x) + house (Ψ E x - x) := by
      simpa using house_sub_le (Ψ E x) (Ψ E x - x)
    linarith [error x]
  have injective : Function.Injective (Ψ E) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by simpa [hx, house] using house_le x
  let L := LinearEquiv.ofInjectiveEndo (Ψ E) injective |>.symm
  have right (y) : Ψ E (L y) = y := L.symm_apply_apply y
  let E' : IntegerVarPolynomial F := AddMonoidAlgebra.map (L : F →+ F) E
  have inverse (x : F) : Ψ E' x = x := calc
    Ψ E' x = L (Ψ E x) := by simp [Ψ, E', Finsupp.sum_mapRange_index, map_finsuppSum]
    _ = x := L.apply_symm_apply x
  have independent : LinearIndependent ℂ fun τ : F →+* ℂ => ⇑τ :=
    (linearIndependent_monoidHom F ℂ).comp _ RingHom.toMonoidHom_injective
  have unit (σ) : ∀ τ, conjValue τ σ E' = if τ = σ then 1 else 0 :=
    Fintype.linearIndependent_iffₛ.1 independent _ _ (by simp [funext_iff, matrix, inverse])
  exact ⟨E',
    { mem := ofDegreeLE_mono (map_mem_ofDegreeLE _ hE.mem fun _ => ⟨_, rfl⟩)
      norm_le := by
        grw [houseNorm_map_le _ fun y => by simpa [right] using house_le (L y), hE.norm_le,
          show (2 : ℝ) ≤ 3 by norm_num, pow_succ'] },
    separatesConjugates_of_eq_ite fun τ σ => unit σ τ⟩
open ComplexEmbedding Complex in
theorem BoundsDegreeDiscr.exists_nearly_opposite {X ρ : ℝ} (h : BoundsDegreeDiscr F X) (hρ : X ≤ ρ)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ a : Fin l ⊕ Fin l → 𝓞 F, (∀ j (σ : F →+* ℂ), ‖σ (a j)‖ ∈ Set.Icc ρ (3 * ρ)) ∧
      Pairwise fun σ τ : F →+* ℂ => ∃ j, ‖σ (a j) + τ (a j)‖ ≤ 2 * X := by
  obtain ⟨label⟩ : Nonempty ((F →+* ℂ) ↪ Finset (Fin l)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Embeddings.card] using hl)
  let ζ (j σ) : ℂ := if j ∈ label σ then if j ∈ label (conjugate σ) then 1 else I
    else if j ∈ label (conjugate σ) then -I else -1
  let ε := Sum.elim ζ (ζ ^ 2)
  have norm_eq : ∀ j σ, ‖ε j σ‖ = 1 := by simp [ε, ζ, apply_ite norm]
  have conj_eq : ∀ j σ, ε j (conjugate σ) = star (ε j σ) := by
    have eq (j σ) : ζ j (conjugate σ) = star (ζ j σ) := by
      simp only [ζ, conjugate, star_star]
      split_ifs <;> simp
    simp [ε, eq]
  have opposite {σ τ} (ne : σ ≠ τ) : ∃ j, ε j σ = -ε j τ := by
    obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ label σ ↔ j ∈ label τ) :=
      not_forall.1 (mt Finset.ext (label.injective.ne ne))
    refine Sum.exists.2 (exists_or.1 ⟨j, ?_⟩)
    simp only [ε, ζ, Sum.elim_inl, Sum.elim_inr, Pi.pow_apply]
    split_ifs <;> simp_all
  have ρ_pos : 0 < ρ := by linarith [h.one_le]
  choose a near using fun j => exists_integer_norm_sub_le
    (x := fun σ => 2 * ρ * ε j σ) fun σ => by simp [conj_eq, map_ofNat]
  refine ⟨a, fun j σ => ?_, fun σ τ ne => (opposite ne).imp fun j hj => ?_⟩
  · have close : |2 * ρ - ‖σ (a j)‖| ≤ ρ := by
      simpa [norm_eq, abs_of_pos ρ_pos] using
        (abs_norm_sub_norm_le _ _).trans ((near j σ).trans (h.field_le.trans hρ))
    constructor <;> linarith [abs_le.1 close]
  · calc _ = ‖(2 * ρ * ε j σ - σ (a j)) + (2 * ρ * ε j τ - τ (a j))‖ := by
          rw [hj, ← norm_neg]
          ring_nf
      _ ≤ 2 * X := by grw [norm_add_le, near, near, h.field_le, two_mul]
theorem BoundsDegreeDiscr.exists_isShort_separatesConjugates {X : ℝ} (h : BoundsDegreeDiscr F X)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (2 * l) (X ^ (2 * l + 3)) ∧
      ∃ E, IsShort F S 3 (2 * l + 1) E ∧ SeparatesConjugates E ∧ value E = 1 := by
  classical
  let ρ := X ^ (2 * l + 2)
  have one_le := h.one_le
  have three_le : 3 ≤ X := by linarith [h.hundred_le]
  have le_ρ : X ≤ ρ := le_self_pow₀ one_le (by omega)
  obtain ⟨a, size, opposite⟩ := h.exists_nearly_opposite le_ρ hl
  let S := univ.image a
  have house_le (j) : house (a j : F) ≤ 3 * ρ :=
    house_le_iff_forall_embedding.2 fun σ => (size j σ).2
  have inv_le (j) (σ : F →+* ℂ) : ‖σ (2 * a j : F)⁻¹‖ ≤ (2 * ρ)⁻¹ := by
    grw [(size j σ).1]
    simp [map_ofNat]
  let f (j) : IntegerVarPolynomial F := (2 * a j : F)⁻¹ • (C (a j : F) + .X (a j))
  have short (j) : IsShort F S 3 1 (f j) :=
    have hX : IsShort F S (3 * ρ) 1 (.X (a j)) := isShort_X (by simp [S]) (house_le j)
    { mem := Submodule.smul_mem _ _ (add_mem (C_mem_ofDegreeLE _) hX.mem)
      norm_le :=
        calc _ ≤ (2 * ρ)⁻¹ * (3 * ρ + (3 * ρ) ^ 1) := by
              grw [IntegerVarPolynomial.houseNorm_smul_le, Algebra.algebraMap_self_apply,
                house_le_iff_forall_embedding.2 (inv_le j), map_add_le_add, houseNorm_C, house_le,
                  hX.norm_le]
          _ = _ := by field }
  have short_prod (I) : IsShort F S 3 (2 * l) (∏ j ∈ I, f j) :=
    (IsShort.prod fun j _ => short j).mono (by norm_num) (by simpa [two_mul] using card_le_univ I)
  have value_eq (j) : value (f j) = 1 := by
    have ne : (a j : F) ≠ 0 := fun zero => by
      linarith [show ρ ≤ 0 by simpa [zero] using (size j (Classical.arbitrary _)).1]
    simp [f, ← two_mul, field]
  have small ⦃τ σ⦄ (ne : τ ≠ σ) : ‖conjValue τ σ (∏ j, f j)‖ ≤ 1 / (2 * finrank ℚ F) := by
    obtain ⟨j, cancel⟩ := opposite ne.symm
    have conjValue_eq : conjValue τ σ (f j) = σ (2 * a j : F)⁻¹ * (σ (a j) + τ (a j)) := by
      simp [f, conjValue, smul_eq_C_mul, mul_add]
    have pos : 0 < finrank ℚ F := finrank_pos
    calc _ = ‖conjValue τ σ (f j)‖ * ‖conjValue τ σ (∏ i ∈ univ.erase j, f i)‖ := by
          rw [← mul_prod_erase _ _ (mem_univ j), map_mul, norm_mul]
      _ ≤ (2 * ρ)⁻¹ * (2 * X) * X ^ (2 * l) := by
          grw [conjValue_eq, norm_mul, inv_le, cancel, norm_conjValue_le, (short_prod _).norm_le,
            three_le]
      _ = 1 / X := by simp [ρ, pow_add, field]
      _ ≤ _ := by grw [h.two_mul_finrank_le]
  exact ⟨S,
    { card_le := card_image_le.trans (by simp [two_mul])
      house_le := forall_mem_image.2 fun j _ => by grw [house_le, three_le, ← pow_succ'] },
    (short_prod univ).exists_separatesConjugates (by simp [value_eq]) small⟩
theorem BoundsDegreeDiscr.exists_finset_rat_approx_houseNorm_le {X : ℝ} (h : BoundsDegreeDiscr F X)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (2 * l) (X ^ (2 * l + 3)) ∧
      ∀ {n i : ℕ}, (n + 1) ^ 2 * (2 * l + 2) ≤ i → ∀ P ∈ ofDegreeLE F S 1,
        ∃ p ∈ ofDegreeLE ℚ S i,
          p - P ∈ vanishingIdealAt ^ n ∧ houseNorm p ≤ 3 ^ i * houseNorm P := by
  obtain ⟨S, hS, E, short, separates, value_eq⟩ := h.exists_isShort_separatesConjugates hl
  refine ⟨S, hS, fun {n i} hi P hP => ?_⟩
  set k := 2 * l + 1
  have one_le : (1 : ℝ) ≤ 3 := by norm_num
  have one_sub {l Q} (hQ : IsShort F S 3 l Q) : IsShort F S 3 (l + 1) (1 - Q) :=
    isShort_one.sub (by norm_num) hQ
  let R := 1 - (1 - E ^ n) ^ n
  have hR : IsShort F S 3 (n * (n * k + 1) + 1) R := one_sub ((one_sub (short.pow n)).pow n)
  have near : trace (P * R) - P ∈ vanishingIdealAt ^ n :=
    separates.trace_hermite_interpolation value_eq (by simp) (zero_add n).symm
  have finrank_le : finrank ℚ F ≤ 3 ^ k := hl.trans (by gcongr <;> omega)
  have level_le : k + (n * (n * k + 1) + 1) ≤ i := by grind
  refine ⟨_, ofDegreeLE_mono (trace_mem (SetLike.mul_mem_graded hP hR.mem)), near, ?_⟩
  calc _ ≤ (3 ^ k : ℕ) * (houseNorm P * 3 ^ (n * (n * k + 1) + 1)) := by
        grw [houseNorm_trace_le, map_mul_le_mul, hR.norm_le, finrank_le]
    _ = 3 ^ (k + (n * (n * k + 1) + 1)) * houseNorm P := by grind
    _ ≤ _ := by grw [level_le]
end WittVanishing
end
end

-- New.WittVanishing.JetDuality.Distributive
section
open Function Discrete ModP CatZeroCone RealFiltration MeasureTheory
open scoped RealInnerProductSpace NNReal
variable {p n : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))}
namespace ModP
open CenteredFamily
theorem iInf_step_inf_iSup_step_le {B Γ : Type} [Fintype B] [Finite Γ] [Nonempty Γ]
    {E : SampleSpace → B → Γ} (hE : Uniform E) {x l t : B → CenteredFamily W.M.Filtration Γ}
    (central : ∀ β, Splits (x β) (l β) (t β)) (a c d : B → ℝ) :
    (⨅ β, (x β (E · β)).step (a β)) ⊓
        ⨆ β, (l β (E · β)).step (c β) ⊔ (t β (E · β)).step (d β) ≤
      ⨆ β, (((ConeAdd.coneAdd (x β) (l β))) (E · β)).step (a β + c β) ⊔ (t β (E · β)).step (d β) := by
  classical
  choose K flats x_mem l_mem t_mem using fun β => (central β).exists_isFlat
  let P (u : ∀ β, K β) := coneSum .univ fun β => (u β).1 (E · β)
  let zero (β) : K β := ⟨0, (flats β).zero_mem⟩
  have inner (u v) : ⟪P u, P v⟫ = ∑ β, ⟪(u β).1, (v β).1⟫ := inner_coneSum_apply hE ..
  let add (u v : ∀ β, K β) (β) : K β := ⟨(ConeAdd.coneAdd (u β) (v β)), (flats β).coneAdd_mem (u β).2 (v β).2⟩
  have flat : IsFlat (Set.range P) :=
    isFlat_range ⟨zero, by simpa [zero, inner_self] using inner zero zero⟩ add fun w u v => by
      simp only [inner, add, (flats _).additive (w _).2 (u _).2 (v _).2, Finset.sum_add_distrib]
  have mem {β u} (hu : u ∈ K β) : u (E · β) ∈ Set.range P := by
    refine ⟨update zero β ⟨u, hu⟩, (coneSum_eq_single (Finset.mem_univ β) ?_).trans ?_⟩ <;>
      simp +contextual [zero]
  obtain ⟨D, distrib, -, steps⟩ := flat.exists_isDistributive
  cases isEmpty_or_nonempty B
  · simp
  set V := ⨅ β, (x β (E · β)).step (a β)
  set T := ⨆ β, (((ConeAdd.coneAdd (x β) (l β))) (E · β)).step (a β + c β) ⊔ (t β (E · β)).step (d β)
  have hV : V ∈ D := D.infClosed.iInf_mem_of_nonempty fun β => steps _ (mem (x_mem β)) _
  let 𝒥 := {J ∈ D | V ⊓ J ≤ T}
  have closed : SupClosed 𝒥 := fun J hJ J' hJ' =>
    ⟨D.sup_mem hJ.1 hJ'.1, (distrib V hV J hJ.1 J' hJ'.1).trans_le (sup_le hJ.2 hJ'.2)⟩
  have hl (β) : (l β (E · β)).step (c β) ∈ 𝒥 := ⟨steps _ (mem (l_mem β)) _,
    calc _ ≤ (x β (E · β)).step (a β) ⊓ (l β (E · β)).step (c β) := inf_le_inf_right _ (iInf_le _ β)
      _ ≤ (((ConeAdd.coneAdd (x β) (l β))) (E · β)).step (a β + c β) := by
          simp [step_inf_step_le_step_coneAdd]
      _ ≤ T := le_iSup_of_le β le_sup_left⟩
  have ht (β) : (t β (E · β)).step (d β) ∈ 𝒥 :=
    ⟨steps _ (mem (t_mem β)) _, inf_le_of_right_le (le_iSup_of_le β le_sup_right)⟩
  exact (closed.iSup_mem_of_nonempty fun β => closed (hl β) (ht β)).2
namespace SpectralMeasure
open DigitProfile
variable {𝔥 : ℝ≥0} (S : SpectralMeasure W 𝔥) (γ : Profile) {m : ℕ} (lt : m < n)
include lt
theorem prod_zero_add_shear_pow :
    (ConeAdd.coneAdd (((S.filtration n (onLowDigits (m + 1) γ))).prod 0) (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod (S.filtration n (onLowDigits (m + 1) γ)) 0) _ (ModP.CenteredFamily.isBalanced_shear ((p : ZMod (p ^ n)) ^ m * ·)))) =
      ((ConeAdd.coneAdd (S.filtration n (onLowDigits (m + 1) γ)) (S.filtration n (onLowDigits m γ)))).prod ((S.filtration n (onLowDigits 1 γ))) := by
  let g := nsmulAddMonoidHom (α := ZMod (p ^ n)) (p ^ m)
  have head : ((S.filtration n (onLowDigits (m + 1) γ))).kernel g = (S.filtration n (onLowDigits m γ)) := S.kernel_pow fun _ lt => ite_eq_left (by omega)
  have tail : ((S.filtration n (onLowDigits (m + 1) γ))).joinAlong 0 g = (S.filtration n (onLowDigits 1 γ)) := S.restrict_filtration_onLowDigits lt γ
  have sum_eq : (ConeAdd.coneAdd (((S.filtration n (onLowDigits (m + 1) γ))).prod 0) (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod (S.filtration n (onLowDigits (m + 1) γ)) 0) _ (ModP.CenteredFamily.isBalanced_shear g))) = ((ConeAdd.coneAdd (S.filtration n (onLowDigits (m + 1) γ)) (S.filtration n (onLowDigits m γ)))).prod ((S.filtration n (onLowDigits 1 γ))) := by
    rw [coneAdd_comm, shear_add_eq_meet_prod_join IsSelfAbsorbing.le_self, ← kernel, head, tail,
      coneAdd_comm]
  simpa [g] using sum_eq
theorem inner_coneAdd_pow_mul :
    let x := ((S.filtration n (onLowDigits (m + 1) γ))).prod 0
    let l := (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod (S.filtration n (onLowDigits (m + 1) γ)) 0) _ (ModP.CenteredFamily.isBalanced_shear ((p : ZMod (p ^ n)) ^ m * ·)))
    let t := ((S.filtration n (onLowDigits (m + 1) γ))).prod ((S.filtration n (onLowDigits n γ)))
    ⟪t, (ConeAdd.coneAdd x l)⟫ = ⟪t, x⟫ + ⟪t, l⟫ := by
  intro x l t
  let c := ‖S.filtration 1 (onAllDigits γ)‖ ^ 2
  have with_x : ⟪t, x⟫ = (m + 1 : ℕ) * c := by
    simp [t, x, c, S.inner_filtration_onLowDigits le_rfl lt]
  have below : (S.filtration n (onLowDigits (m + 1) γ)) ≤ (S.filtration n (onLowDigits n γ)) := S.filtration_mono fun i _ => monotone_onLowDigits γ lt i
  have fixed : (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod (S.filtration n (onLowDigits (m + 1) γ)) (S.filtration n (onLowDigits n γ))) _ (ModP.CenteredFamily.isBalanced_shear ((p : ZMod (p ^ n)) ^ m * ·))) = t :=
    leAlong_iff_comap_shear_prod_eq.1 (leAlong_const_mul_of_le below _)
  have with_l : ⟪t, l⟫ = ⟪t, x⟫ := by
    nth_rw 1 [← fixed]
    exact inner_comap ..
  calc _ = ⟪t, ((ConeAdd.coneAdd (S.filtration n (onLowDigits (m + 1) γ)) (S.filtration n (onLowDigits m γ)))).prod ((S.filtration n (onLowDigits 1 γ)))⟫ := by rw [S.prod_zero_add_shear_pow γ lt]
    _ = (m + 1 : ℕ) * c + m * c + (1 : ℕ) * c := by
        rw [inner_prod, ← filtration_add, inner_filtration_add,
          S.inner_filtration_onLowDigits le_rfl lt, S.inner_filtration_onLowDigits m.le_succ lt.le,
          S.inner_filtration_onLowDigits lt.pos lt.pos]
    _ = _ := by
        rw [with_l, with_x, add_assoc, ← add_mul, ← Nat.cast_add]
end SpectralMeasure
end ModP
end

-- Lib.Valuation.Divisorial.BranchGerm
section
open FunctionField IntermediateField LaurentSeries
namespace meromorphicGerms
theorem exists_comap_holomorphic_eq_of_isDivisorial {k K : Type} [Field k] [Algebra k ℂ]
    [Fact (Cardinal.aleph0 ≤ Algebra.trdeg k ℂ)] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    {O : ValuationSubring K} (hO : IsDivisorial k O) :
    ∃ φ : K →ₐ[k] meromorphicGerms, holomorphic.comap φ.toRingHom = O ∧
      ∃ π, place.ord (φ π) = 1 := by
  obtain ⟨F, constants, curve⟩ := hO.exists_curve
  obtain ⟨_, P, rfl⟩ := exists_place_ring_eq constants hO.ne_top curve
  obtain ⟨π, hπ⟩ : ∃ π, P.ord π = 1 := ⟨_, P.ord_uniformizer⟩
  have dim : Algebra.trdeg k F < Cardinal.aleph0 :=
    (trdeg_le_of_injective F.val F.val.injective).trans_lt (trdeg_lt_aleph0 k K)
  obtain ⟨g⟩ : Nonempty (F →ₐ[k] ℂ) := nonempty_algHom_of_trdeg_le (dim.le.trans Fact.out)
  let := g.toAlgebra
  have : IsScalarTower k F meromorphicGerms := .to₁₂₄ k F ℂ _
  let x : P.ResidueField →ₐ[F] ℂ := IsAlgClosed.lift
  obtain ⟨χ, simple : χ π = param, regular⟩ := P.exists_algHom_laurentSeries x hπ
  have rational : F⟮π⟯ ≤ (meromorphicGerms.restrictScalars F).comap χ :=
    adjoin_simple_le_iff.2 (show χ π ∈ meromorphicGerms by simp [simple, -val_param])
  have := Curve.finiteDimensional_adjoin (P.transcendental_of_ord_ne_zero (hπ.trans_ne one_ne_zero))
  have converges (a) : χ a ∈ meromorphicGerms := map_mem_of_isIntegralElem (χ := χ.toRingHom)
    (fun r : F⟮π⟯ ↦ rational r.2) (IsIntegral.of_finite F⟮π⟯ a)
  let ψ : K →ₐ[F] meromorphicGerms :=
    ⟨χ.toRingHom.codRestrict _ converges, fun c ↦ Subtype.ext (χ.commutes c)⟩
  replace simple : ψ π = param := Subtype.ext simple
  have le : P.ring ≤ holomorphic.comap ψ.toRingHom := fun a ha ↦
    mem_holomorphic_iff.2 (regular a ha)
  have pole : π⁻¹ ∉ holomorphic.comap ψ.toRingHom := by
    simp [place.mem_ring_iff, simple, ← WithZero.exp_zero]
  exact ⟨ψ.restrictScalars k, (P.ring.eq_of_le_of_ne_top le fun top ↦ pole (top ▸ trivial)).symm,
    π, by simp [simple]⟩
end meromorphicGerms
end
