import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Defs

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace QCov

-- Euler factors from DenEuler and the square tail from ReflectedTail (carl-joseph-lee).
-- The finite sieve factors use TS (zcxiaobao).

private lemma c_le (p : ℕ) : DenEuler.Cfac p ≤ 1 := by
  unfold DenEuler.Cfac
  split
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

private lemma c_pos : 0 < twin := DenEuler.Cfac_prod.2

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
    φ N * DenEuler.corr N * (∏ p ∈ N.primeFactors, DenEuler.Cfac p) = 1 := by
  rw [phi_prod hN, ← DenEuler.corr_prod hN he (Subset.rfl), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  rcases hp'.two_le.eq_or_lt with h|h
  · subst p
    norm_num [DenEuler.Cfac,DenEuler.ψratio,hp]
  · have hr : 2 < (p:ℝ) := by exact_mod_cast h
    have h0 : (p:ℝ) ≠ 0 := by linarith
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith
    simp [DenEuler.Cfac,DenEuler.ψratio,hp,hp',h,h.ne']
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
    v N η ^ 2 * (∏ p ∈ Masked.P N η, DenEuler.Cfac p) = TS.V (m N η) := by
  rw [TS.V,mask_pf,v,← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h := mask_prime hp
  have hr : 2 < (p:ℝ) := by exact_mod_cast h.2.1
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  simp [DenEuler.Cfac,h.1,h.2.1]
  field_simp
  ring

private lemma prod_loss (s : Finset ℕ) :
    1 - ∏ p ∈ s, DenEuler.Cfac p ≤ ∑ p ∈ s, (1 - DenEuler.Cfac p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have hs : 0 ≤ ∏ q ∈ s, DenEuler.Cfac q :=
      prod_nonneg fun q _ => (DenEuler.Cfac_pos q).le
    have hs1 : ∏ q ∈ s, DenEuler.Cfac q ≤ 1 :=
      prod_le_one₀ (fun q _ => (DenEuler.Cfac_pos q).le) (fun q _ => c_le q)
    nlinarith [mul_nonneg (sub_nonneg.mpr (c_le p)) (sub_nonneg.mpr hs1)]

private lemma tail_loss (N : ℕ) (η : ℝ) (h : B N η) (U : ℕ)
    (hz : 4 ≤ z N η) :
    ∑ p ∈ range U \ (N.primeFactors ∪ Masked.P N η), (1 - DenEuler.Cfac p) ≤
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
        simp [DenEuler.Cfac,hpr,mem_Ioc.mpr ⟨hbp,hpu⟩]
        have hpos : 0 < (p:ℝ)-1 := by linarith
        have hpos' : 0 < (p:ℝ) := by linarith
        field_simp
        nlinarith
      · simp [DenEuler.Cfac,hpr]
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
    let A := (∏ p ∈ N.primeFactors, DenEuler.Cfac p) *
      (∏ p ∈ Masked.P N η, DenEuler.Cfac p)
    twin ≤ A ∧ A - twin ≤ 16 / z N η := by
  dsimp
  let P := N.primeFactors ∪ Masked.P N η
  let a := ∏ p ∈ P, DenEuler.Cfac p
  have hd : Disjoint N.primeFactors (Masked.P N η) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (mask_prime hq).2.2.1 (Nat.mem_primeFactors.mp hp).2.1
  have haeq : a = (∏ p ∈ N.primeFactors, DenEuler.Cfac p) *
      (∏ p ∈ Masked.P N η, DenEuler.Cfac p) := prod_union hd
  rw [← haeq]
  have ha0 : 0 ≤ a := prod_nonneg fun p _ => (DenEuler.Cfac_pos p).le
  have ha1 : a ≤ 1 := prod_le_one₀ (fun p _ => (DenEuler.Cfac_pos p).le) (fun p _ => c_le p)
  have ht : Tendsto (fun U : ℕ => ∏ p ∈ range U, DenEuler.Cfac p) atTop (𝓝 twin) :=
    DenEuler.Cfac_prod.1.tendsto_prod_nat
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
    exact mul_le_of_le_one_left ha0 (prod_le_one₀ (fun p _ => (DenEuler.Cfac_pos p).le) (fun p _ => c_le p))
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
    have hq : 0 ≤ 1 - ∏ p ∈ range U \ P, DenEuler.Cfac p :=
      sub_nonneg.mpr (prod_le_one₀ (fun p _ => (DenEuler.Cfac_pos p).le) (fun p _ => c_le p))
    calc
      _ = a * (1 - ∏ p ∈ range U \ P, DenEuler.Cfac p) := by ring
      _ ≤ _ := (mul_le_of_le_one_left hq ha1).trans hh
  · have : 1 ≤ 16 / z N η := (le_div_iff₀ hz0).mpr (by linarith)
    linarith [c_pos]

theorem normal : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (η : ℝ), B N η →
    0 < S N ∧ 1 / S N ≤ C ∧
    |φ N * TS.V (m N η) / S N - T N η ^ 2| ≤ C / z N η := by
  refine ⟨max 1 (16/twin), le_max_left _ _, ?_⟩
  intro N η h
  have hn : 0 < N := by have := h.1; omega
  have hp := phi_bounds N hn
  have hc := c_pos
  have hs : S N = twin * DenEuler.corr N := by
    unfold S DenEuler.corr
    ring
  have hs0 : 0 < S N := hs ▸ mul_pos hc (DenEuler.corr_pos N)
  let a := ∏ p ∈ N.primeFactors, DenEuler.Cfac p
  let b := ∏ p ∈ Masked.P N η, DenEuler.Cfac p
  have ha0 : 0 < a := prod_pos fun p _ => DenEuler.Cfac_pos p
  have ha1 : a ≤ 1 := prod_le_one₀ (fun p _ => (DenEuler.Cfac_pos p).le) (fun p _ => c_le p)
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
  have hid : φ N * TS.V (m N η) / S N - T N η ^ 2 =
      T N η ^ 2 * ((a*b-twin)/twin) := by
    rw [← mask_id N η]
    change φ N * (v N η ^ 2 * b) / S N - T N η ^ 2 = _
    unfold T
    field_simp
    ring_nf at he ⊢
    rw [← he]
    ring
  rw [hid, abs_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hm.1) hc.le))]
  calc
    _ ≤ (a*b-twin)/twin := mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hm.1) hc.le) (by nlinarith)
    _ ≤ (16/z N η)/twin := div_le_div_of_nonneg_right hm.2 hc.le
    _ = (16/twin)/z N η := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hz0.le
end QCov
