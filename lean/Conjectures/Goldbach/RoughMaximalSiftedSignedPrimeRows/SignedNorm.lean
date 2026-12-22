import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Shared

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace QSgn
open QCov

-- Adapted from allezgavin's RoughAsymmetricMaximalSiftedCovariance.Norm,
-- with Euler factor and logarithmic product estimates from carl-joseph-lee.
namespace SignedEuler
open Real
variable {N : ℕ} {P : Finset ℕ}
private def Cfac (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
private def c := ∏' p, Cfac p

private def v (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)^2

private lemma v_nonneg (p : ℕ) : 0 ≤ v p := by unfold v; positivity

private lemma v_sum : Summable v := by
  rw [← summable_nat_add_iff 1]
  simp [v]

private lemma Cfac_pos (p : ℕ) : 0 < Cfac p := by
  unfold Cfac
  split
  · rename_i h
    have hp : 2 < (p:ℝ) := by exact_mod_cast h.2
    exact sub_pos.mpr ((div_lt_one (pow_pos (by linarith : 0 < (p:ℝ)-1) _)).mpr
      (by nlinarith))
  · norm_num

private lemma Cfac_prod : HasProd Cfac c ∧ 0 < c := by
  let f := fun p => Cfac p - 1
  have hs : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ v_sum
    intro p
    change ‖(if p.Prime ∧ 2 < p then 1-v p else 1) - 1‖ ≤ v p
    split <;> simp [abs_of_nonneg (v_nonneg p),v_nonneg p]
  have he : Cfac = fun p => 1 + f p := by ext p; simp [f]
  have hm : Multipliable Cfac := he.symm ▸ multipliable_one_add_of_summable hs
  refine ⟨hm.hasProd,lt_of_le_of_ne (tprod_nonneg (fun p => (Cfac_pos p).le)) ?_⟩
  symm
  rw [c,he]
  exact tprod_one_add_ne_zero_of_summable (fun p => by simpa [f] using (Cfac_pos p).ne') hs


private def ψratio (N p : ℕ) : ℝ := if p ∈ N.primeFactors then
    (if p = 2 then 2 else 1) * (if 2 < p then ((p:ℝ)-1)/((p:ℝ)-2) else 1) else 1
private def corr (N : ℕ) := 2*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))

private lemma corr_prod (hN : 0 < N) (he : Even N) (hs : N.primeFactors ⊆ P) :
    ∏ p ∈ P, ψratio N p = corr N := by
  have h2 : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,even_iff_two_dvd.mp he,hN.ne'⟩
  rw [← prod_subset hs (f := ψratio N) (fun p _ hp => by simp [ψratio,hp])]
  unfold ψratio
  rw [← prod_filter,filter_mem_eq_inter,inter_self,prod_mul_distrib]
  rw [prod_ite_eq' _ 2 (fun _ => (2:ℝ)),ite_eq_left h2,← prod_filter]
  rfl


private lemma corr_pos (N : ℕ) : 0 < corr N := by
  apply mul_pos (by norm_num)
  apply prod_pos
  intro p hp
  have h : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)


private lemma lsum (hN : 0 < N) : ∑ p ∈ N.primeFactors, log p ≤ log N := by
  have h1 (p : ℕ) (hp : p ∈ N.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← log_prod (fun p hp => (h1 p hp).ne')]
  apply log_le_log (prod_pos h1)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)


end SignedEuler

private lemma c_le (p : ℕ) : SignedEuler.Cfac p ≤ 1 := by
  unfold SignedEuler.Cfac
  split
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

private lemma c_pos : 0 < twin := SignedEuler.Cfac_prod.2

private lemma phi_prod {N : ℕ} (hN : 0 < N) :
    φ N = ∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)) := by
  have h : (N.totient:ℝ) = N * ∏ p ∈ N.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have hq := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors N)
    simpa using hq
  rw [φ,h,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast hN.ne' : (N:ℝ) ≠ 0)]
  simp [one_div]

private lemma phi_bounds (N : ℕ) (hN : 0 < N) : 0 < φ N ∧ φ N ≤ 1 := by
  unfold φ
  exact ⟨div_pos (by exact_mod_cast Nat.totient_pos.mpr hN) (by exact_mod_cast hN),
    (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast Nat.totient_le N)⟩

private lemma phi_corr {N : ℕ} (hN : 0 < N) (he : Even N) :
    φ N * SignedEuler.corr N * (∏ p ∈ N.primeFactors, SignedEuler.Cfac p) = 1 := by
  rw [phi_prod hN, ← SignedEuler.corr_prod hN he (Subset.rfl), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  rcases hp'.two_le.eq_or_lt with h|h
  · subst p
    norm_num [SignedEuler.Cfac,SignedEuler.ψratio,hp]
  · have hr : 2 < (p:ℝ) := by exact_mod_cast h
    have h0 : (p:ℝ) ≠ 0 := by linarith
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith
    simp [SignedEuler.Cfac,SignedEuler.ψratio,hp,hp',h,h.ne']
    field_simp
    ring

private lemma mask_prime {N : ℕ} {η : ℝ} {p : ℕ} (hp : p ∈ Masked.P N η) :
    p.Prime ∧ 2 < p ∧ ¬p ∣ N ∧ (p:ℝ) < z N η :=
  (mem_filter.mp hp).2

private lemma mask_pf (N : ℕ) (η : ℝ) : (m N η).primeFactors = Masked.P N η :=
  Nat.primeFactors_prod fun _ hp => (mask_prime hp).1

private lemma v_bound (N : ℕ) (η : ℝ) : 0 ≤ v N η ∧ v N η ≤ 1 := by
  unfold v
  have hh : ∀ p ∈ Masked.P N η, 0 ≤ 1 - 1/(p:ℝ) ∧ 1 - 1/(p:ℝ) ≤ 1 := by
    intro p hp
    have h : 2 < (p:ℝ) := by exact_mod_cast (mask_prime hp).2.1
    constructor
    · exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    · exact sub_le_self _ (by positivity)
  exact ⟨prod_nonneg fun p hp => (hh p hp).1,
    prod_le_one₀ (fun p hp => (hh p hp).1) (fun p hp => (hh p hp).2)⟩

private lemma mask_id (N : ℕ) (η : ℝ) :
    v N η * (∏ p ∈ Masked.P N η, SignedEuler.Cfac p) = TS.W (m N η) := by
  rw [TS.W,mask_pf,v,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h := mask_prime hp
  have hr : 2 < (p:ℝ) := by exact_mod_cast h.2.1
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  simp [SignedEuler.Cfac,h.1,h.2.1]
  field_simp
  ring

private lemma prod_loss (s : Finset ℕ) :
    1 - ∏ p ∈ s, SignedEuler.Cfac p ≤ ∑ p ∈ s, (1 - SignedEuler.Cfac p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have hs : 0 ≤ ∏ q ∈ s, SignedEuler.Cfac q :=
      prod_nonneg fun q _ => (SignedEuler.Cfac_pos q).le
    have hs1 : ∏ q ∈ s, SignedEuler.Cfac q ≤ 1 :=
      prod_le_one₀ (fun q _ => (SignedEuler.Cfac_pos q).le) (fun q _ => c_le q)
    nlinarith [mul_nonneg (sub_nonneg.mpr (c_le p)) (sub_nonneg.mpr hs1)]

private lemma tail_loss (N : ℕ) (η : ℝ) (h : B N η) (U : ℕ)
    (hz : 4 ≤ z N η) :
    ∑ p ∈ range U \ (N.primeFactors ∪ Masked.P N η), (1 - SignedEuler.Cfac p) ≤
      16 / z N η := by
  let b := ⌊z N η / 2⌋₊
  have hn := h.1
  have hb : 1 ≤ b := Nat.le_floor (by push_cast; linarith)
  have hb' : z N η / 4 ≤ (b:ℝ) := by
    have hh := Nat.lt_floor_add_one (z N η / 2)
    dsimp [b]
    linarith
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have hzn : z N η ≤ (N:ℝ) := by
    unfold z
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith [h.2.2.2])
  calc
    _ ≤ ∑ p ∈ range U \ (N.primeFactors ∪ Masked.P N η),
        (if p ∈ Ioc b U then 4 * (((p^2 : ℕ):ℝ)⁻¹) else 0) := by
      apply sum_le_sum
      intro p hp
      by_cases hpr : p.Prime ∧ 2 < p
      · have hpn : ¬p ∣ N := by
          intro hd
          exact (mem_sdiff.mp hp).2 (mem_union_left _ (Nat.mem_primeFactors.mpr
            ⟨hpr.1, hd, by omega⟩))
        have hpz : z N η ≤ (p:ℝ) := by
          by_contra! hh
          have hpn' : p < N := by exact_mod_cast hh.trans_le hzn
          exact (mem_sdiff.mp hp).2 (mem_union_right _ (mem_filter.mpr
            ⟨mem_range.mpr hpn', hpr.1,hpr.2,hpn,hh⟩))
        have hp2 : 2 < (p:ℝ) := by exact_mod_cast hpr.2
        have hbp : b < p := by
          have hh := Nat.floor_le (show 0 ≤ z N η / 2 by linarith)
          change (b:ℝ) ≤ z N η / 2 at hh
          exact_mod_cast (show (b:ℝ) < p by linarith)
        have hpu : p ≤ U := (mem_range.mp (mem_sdiff.mp hp).1).le
        simp [SignedEuler.Cfac,hpr,mem_Ioc.mpr ⟨hbp,hpu⟩]
        have hpos : 0 < (p:ℝ)-1 := by linarith
        have hpos' : 0 < (p:ℝ) := by linarith
        field_simp
        nlinarith
      · simp [SignedEuler.Cfac,hpr]
        split <;> positivity
    _ ≤ ∑ p ∈ range (U+1), (if p ∈ Ioc b U then 4 * (((p^2 : ℕ):ℝ)⁻¹) else 0) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_range.mpr (by have := mem_range.mp (mem_sdiff.mp hp).1; omega)
      · intro p _ _
        split <;> positivity
    _ = 4 * ∑ p ∈ Ioc b U, (((p^2 : ℕ):ℝ)⁻¹) := by
      rw [← sum_filter]
      have heq : (range (U+1)).filter (fun p => p ∈ Ioc b U) = Ioc b U := by
        ext p
        simp
      rw [heq, mul_sum]
    _ ≤ 4 * (1/(b:ℝ)) := mul_le_mul_of_nonneg_left (ReflectedTail.tail_sq U b hb) (by norm_num)
    _ ≤ _ := by
      have hz0 : 0 < z N η := by linarith
      field_simp
      linarith


private lemma main_prod (N : ℕ) (η : ℝ) (h : B N η) :
    let A := (∏ p ∈ N.primeFactors, SignedEuler.Cfac p) *
      (∏ p ∈ Masked.P N η, SignedEuler.Cfac p)
    twin ≤ A ∧ A - twin ≤ 16 / z N η := by
  dsimp
  let P := N.primeFactors ∪ Masked.P N η
  let a := ∏ p ∈ P, SignedEuler.Cfac p
  have hd : Disjoint N.primeFactors (Masked.P N η) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (mask_prime hq).2.2.1 (Nat.mem_primeFactors.mp hp).2.1
  have haeq : a = (∏ p ∈ N.primeFactors, SignedEuler.Cfac p) *
      (∏ p ∈ Masked.P N η, SignedEuler.Cfac p) := prod_union hd
  rw [← haeq]
  have ha0 : 0 ≤ a := prod_nonneg fun p _ => (SignedEuler.Cfac_pos p).le
  have ha1 : a ≤ 1 := prod_le_one₀ (fun p _ => (SignedEuler.Cfac_pos p).le) (fun p _ => c_le p)
  have ht : Tendsto (fun U : ℕ => ∏ p ∈ range U, SignedEuler.Cfac p) atTop (𝓝 twin) :=
    SignedEuler.Cfac_prod.1.tendsto_prod_nat
  have hp : ∀ U : ℕ, N < U → P ⊆ range U := by
    intro U hu p hp
    rw [mem_union] at hp
    rcases hp with hp|hp
    · have hn := h.1
      exact mem_range.mpr ((Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hp).2.1).trans_lt hu)
    · exact mem_range.mpr ((mem_range.mp (mem_filter.mp hp).1).trans hu)
  have hl : twin ≤ a := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop N] with U hu
    rw [← prod_sdiff (hp U hu)]
    exact mul_le_of_le_one_left ha0 (prod_le_one₀ (fun p _ => (SignedEuler.Cfac_pos p).le) (fun p _ => c_le p))
  refine ⟨hl, ?_⟩
  have hz0 : 0 < z N η := by
    have hn := h.1
    unfold z
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  by_cases hz : 4 ≤ z N η
  · apply le_of_tendsto (ht.const_sub a)
    filter_upwards [eventually_gt_atTop N] with U hu
    rw [← prod_sdiff (hp U hu)]
    have hh := (prod_loss (range U \ P)).trans (tail_loss N η h U hz)
    have hq : 0 ≤ 1 - ∏ p ∈ range U \ P, SignedEuler.Cfac p :=
      sub_nonneg.mpr (prod_le_one₀ (fun p _ => (SignedEuler.Cfac_pos p).le) (fun p _ => c_le p))
    calc
      _ = a * (1 - ∏ p ∈ range U \ P, SignedEuler.Cfac p) := by ring
      _ ≤ _ := (mul_le_of_le_one_left hq ha1).trans hh
  · have : 1 ≤ 16 / z N η := (le_div_iff₀ hz0).mpr (by linarith)
    linarith [c_pos]

private theorem normalized_aux : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (η : ℝ), B N η →
    0 < S N ∧ 1 / S N ≤ C ∧
    |TS.W (m N η) / S N - T N η| ≤ C / z N η := by
  refine ⟨max 1 (16/twin), le_max_left _ _, ?_⟩
  intro N η h
  have hn : 0 < N := by have := h.1; omega
  have hp := phi_bounds N hn
  have hc := c_pos
  have hs : S N = twin * SignedEuler.corr N := by
    unfold S SignedEuler.corr
    ring
  have hs0 : 0 < S N := hs ▸ mul_pos hc (SignedEuler.corr_pos N)
  let a := ∏ p ∈ N.primeFactors, SignedEuler.Cfac p
  let b := ∏ p ∈ Masked.P N η, SignedEuler.Cfac p
  have ha0 : 0 < a := prod_pos fun p _ => SignedEuler.Cfac_pos p
  have ha1 : a ≤ 1 := prod_le_one₀ (fun p _ => (SignedEuler.Cfac_pos p).le) (fun p _ => c_le p)
  have he : φ N * S N * a = twin := by
    have hh := phi_corr hn h.2.1
    rw [hs]
    linear_combination twin * hh
  have hsa : twin ≤ S N := by
    calc
      twin = φ N * S N * a := he.symm
      _ ≤ S N * a := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs0.le hp.2) ha0.le
      _ ≤ S N := mul_le_of_le_one_right hs0.le ha1
  refine ⟨hs0, ?_, ?_⟩
  · exact (one_div_le_one_div_of_le hc hsa).trans
      ((by gcongr; norm_num : 1/twin ≤ 16/twin).trans (le_max_right _ _))
  have hz0 : 0 < z N η := by
    have hn := h.1
    unfold z
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hm := main_prod N η h
  change twin ≤ a*b ∧ a*b-twin ≤ 16/z N η at hm
  have hv := v_bound N η
  have ht0 : 0 ≤ T N η := mul_nonneg hp.1.le hv.1
  have ht1 : T N η ≤ 1 := (mul_le_of_le_one_left hv.1 hp.2).trans hv.2
  have hid : TS.W (m N η) / S N - T N η =
      T N η * ((a*b-twin)/twin) := by
    rw [← mask_id N η]
    change (v N η * b) / S N - T N η = _
    unfold T
    field_simp
    ring_nf at he ⊢
    rw [← he]
    ring
  rw [hid, abs_of_nonneg (mul_nonneg ht0 (div_nonneg (sub_nonneg.mpr hm.1) hc.le))]
  calc
    _ ≤ (a*b-twin)/twin := mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hm.1) hc.le) ht1
    _ ≤ (16/z N η)/twin := div_le_div_of_nonneg_right hm.2 hc.le
    _ = (16/twin)/z N η := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hz0.le


private lemma loss_phi (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    1 - ∏ p ∈ s, (1 - 1/(p:ℝ)) ≤ ∑ p ∈ s, 1/(p:ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp' ih =>
    rw [prod_insert hp',sum_insert hp']
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hn : ∀ q ∈ s, 0 ≤ 1 - 1/(q:ℝ) := by
      intro q hq
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (hs q hq).one_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq1)
    have hs1 : ∏ q ∈ s, (1 - 1/(q:ℝ)) ≤ 1 :=
      prod_le_one₀ hn (fun q _ => sub_le_self _ (by positivity))
    nlinarith [ih hs, mul_nonneg (show 0 ≤ (1:ℝ)/p by positivity) (sub_nonneg.mpr hs1)]

private lemma phi_loss {N d : ℕ} {η : ℝ} (h : B N η) (hd : 0 < d) (hdN : d ≤ N)
    (hr : ∀ p ∈ d.primeFactors, z N η ≤ (p:ℝ)) :
    0 ≤ 1 - φ d ∧ 1 - φ d ≤ 2 * L N / z N η := by
  have hp := phi_bounds d hd
  refine ⟨sub_nonneg.mpr hp.2, ?_⟩
  rw [phi_prod hd]
  have hl := SignedEuler.lsum hd
  have hc : (d.primeFactors.card:ℝ) ≤ 2 * L N := by
    have hs : (∑ p ∈ d.primeFactors, (1/2:ℝ)) ≤ ∑ p ∈ d.primeFactors, Real.log p := by
      refine sum_le_sum fun p hp => ?_
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) hp2)
    simp only [sum_const,nsmul_eq_mul] at hs
    have hlog := Real.log_le_log (by exact_mod_cast hd : (0:ℝ)<d) (by exact_mod_cast hdN : (d:ℝ) ≤ N)
    unfold L
    linarith
  calc
    _ ≤ ∑ p ∈ d.primeFactors, 1/(p:ℝ) := loss_phi _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
    _ ≤ ∑ p ∈ d.primeFactors, 1/z N η := sum_le_sum fun p hp =>
      one_div_le_one_div_of_le (zp h) (hr p hp)
    _ = (d.primeFactors.card:ℝ) / z N η := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right hc (zp h).le

private lemma sum_inv_phi {N U : ℕ} {η : ℝ} (h : B N η) (hu : U ≤ N) :
    (∑ d ∈ D N η U, 1/(d.totient:ℝ)) ≤ A N ^ 2 := by
  have hin : D N η U ⊆ Icc 1 N := (filter_subset _ _).trans (Icc_subset_Icc_right hu)
  calc
    _ ≤ ∑ d ∈ Icc 1 N, 1/(d.totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => by positivity)
    _ ≤ ∑ d ∈ Icc 1 N, ReflectedTail.tau d / (d:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hd1 := (mem_Icc.mp hd).1
      have hdp : (0:ℝ) < d := by exact_mod_cast hd1
      have ht : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
      have hh := ReflectedTail.tphi hd1
      rw [div_le_div_iff₀ ht hdp,one_mul]
      exact hh
    _ ≤ _ := by
      simpa [ReflectedTail.M,A,L] using ReflectedTail.allMoments N (np h) 1

theorem normalized : ∃ P : ℝ, 1 ≤ P ∧ ∀ (N U : ℕ) (η : ℝ), B N η → Rng N U η →
    0 < S N ∧ 1 / S N ≤ P ∧
    (∀ d ∈ D N η U, 0 ≤ coeff N η d) ∧
    (∑ d ∈ D N η U, |coeff N η d - F N η d|) ≤ P * A N ^ 6 / z N η := by
  obtain ⟨C,hC,haux⟩ := normalized_aux
  refine ⟨C+2,by linarith,?_⟩
  intro N U η hn hur
  obtain ⟨hs,hinv,hW⟩ := haux N η hn
  have hu : U ≤ N := by
    exact_mod_cast hur.2.trans (Real.rpow_le_self_of_one_le (n1 hn) (by linarith [Real.sqrt_nonneg η]))
  have hW0 := (TS.wp (m N η) (mo N η)).2.1
  refine ⟨hs,hinv.trans (by linarith),fun d _ => ?_,?_⟩
  · unfold coeff base
    exact mul_nonneg (div_nonneg (lp hn).le hs.le) (div_nonneg hW0 (by positivity))
  have hA := a1 hn
  have hL := lp hn
  have hz := zp hn
  have hT := t_range hn
  have hLA : L N ≤ A N := by unfold A; linarith
  have hpoint : ∀ d ∈ D N η U, |coeff N η d - F N η d| ≤
      ((L N * (C+2*L N))/z N η) * (1/(d.totient:ℝ)) := by
    intro d hd
    have hdm := dmem hd
    have hdp : (0:ℝ) < d := by exact_mod_cast hdm.1
    have htp : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdm.1
    have hloss := phi_loss hn hdm.1 (hdm.2.1.trans hu) hdm.2.2.1.2.2
    have he : coeff N η d - F N η d =
        L N / d.totient * ((TS.W (m N η) / S N - T N η) + T N η * (1 - φ d)) := by
      unfold coeff base F φ
      field_simp
      ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ L N / d.totient)]
    have hj : |TS.W (m N η) / S N - T N η + T N η * (1 - φ d)| ≤
        (C+2*L N)/z N η := by
      have h2 : |T N η * (1 - φ d)| ≤ 2*L N/z N η := by
        rw [abs_of_nonneg (mul_nonneg hT.1 hloss.1)]
        exact (mul_le_of_le_one_left hloss.1 hT.2).trans hloss.2
      exact (abs_add_le _ _).trans (by rw [add_div] ; exact add_le_add hW h2)
    calc
      _ ≤ L N / d.totient * ((C+2*L N)/z N η) := mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ d ∈ D N η U, ((L N*(C+2*L N))/z N η)*(1/(d.totient:ℝ)) := sum_le_sum hpoint
    _ = ((L N*(C+2*L N))/z N η) * ∑ d ∈ D N η U, 1/(d.totient:ℝ) := by rw [mul_sum]
    _ ≤ ((L N*(C+2*L N))/z N η)*A N^2 := mul_le_mul_of_nonneg_left (sum_inv_phi hn hu) (by positivity)
    _ = (L N*(C+2*L N)*A N^2)/z N η := by ring
    _ ≤ (C+2)*A N^6/z N η := by
      apply div_le_div_of_nonneg_right _ hz.le
      have hh : C + 2*L N ≤ (C+2)*A N := by nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sub_nonneg.mpr hA)]
      calc
        _ ≤ A N*((C+2)*A N)*A N^2 := by gcongr
        _ = (C+2)*A N^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by norm_num)) (by linarith)

end QSgn
