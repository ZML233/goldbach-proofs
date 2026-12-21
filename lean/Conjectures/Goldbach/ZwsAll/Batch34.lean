import Conjectures.Goldbach.ZwsAll.Batch18
import Conjectures.Goldbach.ZwsAll.Batch21
import Conjectures.Goldbach.ZwsAll.Batch32
import Conjectures.Goldbach.ZwsAll.Batch31
import Conjectures.Goldbach.ZwsAll.Batch23
import Conjectures.Goldbach.ZwsAll.Batch30

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolventMiddleRebate -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real

def inactive (N : ℕ) (Z Y : ℝ) :=
  (SpectralChen.Intervals.Rows.band N (exp Z) (exp Y)).filter (fun p => p ∣ N)
def rebate (N : ℕ) (Z Y : ℝ) :=
  ∑ p ∈ inactive N Z Y, 1 / ((p:ℝ)-1)
def refined (N : ℕ) (Z Y : ℝ) :=
  1 + 1.1*exp (-Z) + 1.25*rebate N Z Y

theorem rebate_nonneg (N : ℕ) (Z Y : ℝ) : 0 ≤ rebate N Z Y := by
  refine sum_nonneg fun p h => ?_
  have hpr := (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.1
  have h' : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
  exact div_nonneg zero_le_one (sub_nonneg.mpr h'.le)

private theorem lower_product {A : Finset ℕ} (h : ∀ p ∈ A, 3 ≤ p) :
    1 - ∑ p ∈ A, g p ≤ ∏ p ∈ A, (1-g p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hn ih =>
    have ho := g_pos (h p (mem_insert_self ..))
    have h' : ∀ q ∈ A, 3 ≤ q := fun q hm => h q (mem_insert_of_mem hm)
    have hs := sum_nonneg (s:=A) fun q hm => (g_pos (h' q hm)).1.le
    rw [sum_insert hn,prod_insert hn]
    linarith only [mul_nonneg ho.1.le hs,
      mul_le_mul_of_nonneg_left (ih h') (sub_nonneg.mpr ho.2.le)]

private theorem combine {x e r : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.12)
    (he : 0 ≤ e) (hev : e ≤ 0.008) (hr : x ≤ r) :
    1 ≤ (1 + 1.1*e + 1.25*r) * (1 - (x + 1.01*e)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 1.25)) (1+1.1*e))
    (by linarith : 0 ≤ 1-(x+1.01*e)))
  nlinarith only [hx,he,mul_le_mul_of_nonneg_left hu hx,
    mul_le_mul_of_nonneg_left hev hx,mul_le_mul_of_nonneg_left hev he]

theorem refined_omit {b Z Y : ℝ} {N q : ℕ} {A : Finset ℕ}
    (hz : 4.875 ≤ Z) (hb : b ≤ 67) (hy : Y < log N)
    (hn : 0 < N) (hN : log N ≤ b) (hq : Nat.Prime q)
    (hp : ∀ p ∈ A, p.Prime ∧ p ∣ N*q ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp Y) :
    1 ≤ refined N Z Y * ∏ p ∈ A, (1-g p) := by
  have h₀ := (log_natCast_nonneg N).trans hN
  have hZ : 0 < Z := by linarith
  have hsub : A.erase q ⊆ N.primeFactors := by
    intro p h
    obtain ⟨hne,ha⟩ := mem_erase.mp h
    obtain ⟨hpr,hdiv,_⟩ := hp p ha
    have hpn := (hpr.dvd_mul.mp hdiv).resolve_right
      (mt (Nat.prime_dvd_prime_iff_eq hpr hq).mp hne)
    exact hpr.mem_primeFactors hpn hn.ne'
  have hd : (∏ p ∈ A.erase q, p) ∣ N :=
    (prod_dvd_prod_of_subset _ _ (fun t : ℕ => t) hsub).trans (Nat.prod_primeFactors_dvd N)
  have hc : exp ((A.erase q).card * Z) ≤ exp b := by
    rw [exp_nat_mul,←Finset.prod_const]
    apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos Z).le)
      (fun p h => (hp p (mem_of_mem_erase h)).2.2.1.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans
      ((log_le_iff_le_exp (by positivity : 0 < (N:ℝ))).mp hN)
  have ht : ((A.erase q).card:ℝ) ≤ b/Z := (le_div_iff₀ hZ).mpr (exp_le_exp.mp hc)

  have hel : 130 ≤ exp Z := by
    have hu := log_bound (a:=39) (b:=8) (x:=130) (by decide) (by decide) (by decide +kernel)
    norm_num at hu
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<130)).mp (by linarith)
  have h3 : ∀ p ∈ A, 3 ≤ p := by
    intro p hm
    have h' : (3:ℝ) ≤ p := by linarith only [hel,(hp p hm).2.2.1]
    exact_mod_cast h'
  have hb' : ((A.erase q).card:ℝ) ≤ 14 := ht.trans ((div_le_iff₀ hZ).mpr (by linarith))
  have hg (p : ℕ) (hm : p ∈ A) : g p ≤ 1 / (exp Z - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith only [(hp p hm).2.2.1])
  have hsum : ∑ p ∈ A.erase q, g p ≤ 0.12 := by
    apply le_trans (sum_le_sum (fun p hm => hg p (mem_of_mem_erase hm)))
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hx : 0 ≤ ∑ p ∈ A.erase q, g p :=
    sum_nonneg fun p hm => (g_pos (h3 p (mem_of_mem_erase hm))).1.le
  have hinc : A.erase q ⊆ inactive N Z Y := by
    intro p hm
    obtain ⟨hpr,_,hlo,hhi⟩ := hp p (mem_of_mem_erase hm)
    have hl : (p:ℝ) < N := hhi.trans_lt ((lt_log_iff_exp_lt (by positivity)).mp hy)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by exact_mod_cast hl),hpr,hlo⟩,hhi⟩,Nat.dvd_of_mem_primeFactors (hsub hm)⟩
  have hr : ∑ p ∈ A.erase q, g p ≤ rebate N Z Y := by
    apply sum_le_sum_of_subset_of_nonneg hinc
    intro p hm _
    have hpr := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).2.1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpr.one_lt.le))
  have hev : exp (-Z) ≤ 0.008 := by
    rw [exp_neg,← one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  have hdel : ∑ p ∈ A, g p ≤ (∑ p ∈ A.erase q, g p) + 1.01*exp (-Z) := by
    by_cases hm : q ∈ A
    · rw [← sum_erase_add _ _ hm]
      apply add_le_add le_rfl ((hg q hm).trans ?_)
      rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (exp_pos _)]
      linarith
    · rw [erase_eq_of_notMem hm]
      exact le_add_of_nonneg_right (by positivity)
  have hpos : 0 ≤ refined N Z Y := by
    have := rebate_nonneg N Z Y
    unfold refined
    positivity
  exact (combine hx hsum (exp_pos _).le hev hr).trans
    (mul_le_mul_of_nonneg_left ((sub_le_sub_left hdel 1).trans (lower_product h3)) hpos)
theorem refined_survival {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 4.875 ≤ c.Z)
    (hb : c.b ≤ 67) (hy : c.Y < log N) (hh : 0 ≤ c.h) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (refined N c.Z c.Y * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp ξ :=
      exp_le_exp.mpr hlo
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hmul : 1 ≤ refined N c.Z c.Y * ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hN : 0 < N := by omega
    apply refined_omit hz hb hy hN hl (mem_filter.mp hq).2.1
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,hle'⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    have hlong (r : ℕ) (hr : r ∈ c.long) : ¬p ∣ r := by
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hr).2.1).mp hdiv
      exact ((hle'.trans (exp_le_exp.mpr hhi)).trans_lt (c.long_gt hr)).ne
        (congrArg Nat.cast he)
    have hdiv : p ∣ N*a.1 := by
      have h' := hd
      rw [Cell.prod,←mul_assoc,←mul_assoc] at h'
      exact (hpr.dvd_mul.mp ((hpr.dvd_mul.mp h').resolve_right (hlong _ hs'))).resolve_right
        (hlong _ hr)
    refine ⟨hpr,hdiv,?_,hle'.trans (exp_le_exp.mpr (by linarith only [hhi,hh]))⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := hle
    have hpn : ¬ p ∣ N := fun hd' => ht (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hsmall p).mpr ⟨hpr,h3,hz'⟩),hd'⟩)
    have hpu := (hpr.dvd_mul.mp hd).resolve_left hpn
    have hpd : p ∣ Cell.P c.z := dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hpr,h3⟩)
    exact hpr.ne_one ((hs.2.of_dvd_left hpu).eq_one_of_dvd (hpd.trans (dvd_mul_left _ _)))
  have hv : prob N (Q ++ seven) = V N c.z := by
    have h := reference_value (N:=N) (q:=1) hQ hsmall
    simpa [primeReference,prob] using h
  have hq := prob_range (N:=N) hQ (fun p hp => ((hsmall p).mp hp).2.1)
  have hp := prob_range (N:=N*prod a) hP (fun p hp => ((hbig p).mp hp).2.1)
  have ht := deleted_eq hQ N
  rw [hv] at ht
  have ht' : 0 ≤ ∏ p ∈ T, (1-g p) :=
    prod_nonneg (fun p h => sub_nonneg.mpr (g_pos ((hsmall p).mp
      (List.mem_toFinset.mp (mem_filter.mp h).1)).2.1).2.le)
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]

end SpectralChen.Resolvent.Finite.Middle

end
end

/- Chen.Estimates.Middle.ReciprocalTinyRebate -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Lower
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Middle (inactive rebate refined rebate_nonneg)
open SignedReflection.Reciprocal SignedReflection.Reciprocal.Clock
open Finset Real

set_option maxHeartbeats 1500000 in
lemma log_gain {x e r : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.265)
    (he : 0 ≤ e) (hev : e ≤ 0.019) (hr : x ≤ r) :
    1.02*x + 1.04*e ≤ log (1 + 1.1*e + 1.25*r) := by
  let b := 1 + 1.1*e + 1.25*x
  have hb : 1 ≤ b := by unfold b;linarith
  have h := Small.log_ratio zero_lt_one hb
  rw [log_one,sub_zero] at h
  apply le_trans _ (log_le_log (by linarith : 0 < b)
    (by unfold b;linarith : b ≤ 1+1.1*e+1.25*r))
  apply le_trans _ h
  rw [le_div_iff₀ (by linarith : 0 < b+1)]
  unfold b
  nlinarith only [hx,he,mul_le_mul_of_nonneg_left hu hx,
    mul_le_mul_of_nonneg_left hev hx,mul_le_mul_of_nonneg_left hev he]

set_option maxHeartbeats 1500000 in
theorem refined_omit {b Z Y : ℝ} {N q : ℕ} {A : Finset ℕ}
    (hz : 4 ≤ Z) (hb : b ≤ 56) (hy : Y < log N)
    (hn : 0 < N) (hN : log N ≤ b) (hq : Nat.Prime q)
    (hp : ∀ p ∈ A, p.Prime ∧ p ∣ N*q ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp Y) :
    1 ≤ refined N Z Y * ∏ p ∈ A, (1-g p) := by
  have h₀ := (log_natCast_nonneg N).trans hN
  have hZ : 0 < Z := by linarith
  have hsub : A.erase q ⊆ N.primeFactors := by
    intro p h
    obtain ⟨hne,ha⟩ := mem_erase.mp h
    obtain ⟨hpr,hdiv,_⟩ := hp p ha
    have hpn := (hpr.dvd_mul.mp hdiv).resolve_right
      (mt (Nat.prime_dvd_prime_iff_eq hpr hq).mp hne)
    exact hpr.mem_primeFactors hpn hn.ne'
  have hd : (∏ p ∈ A.erase q, p) ∣ N :=
    (prod_dvd_prod_of_subset _ _ (fun t : ℕ => t) hsub).trans (Nat.prod_primeFactors_dvd N)
  have hc : exp ((A.erase q).card * Z) ≤ exp b := by
    rw [exp_nat_mul,←Finset.prod_const]
    apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos Z).le)
      (fun p h => (hp p (mem_of_mem_erase h)).2.2.1.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans
      ((log_le_iff_le_exp (by positivity : 0 < (N:ℝ))).mp hN)
  have ht : ((A.erase q).card:ℝ) ≤ b/Z := (le_div_iff₀ hZ).mpr (exp_le_exp.mp hc)

  have hel : 54 ≤ exp Z := by
    have hu := log_bound (a:=4) (b:=1) (x:=54) (by decide) (by decide) (by decide +kernel)
    norm_num at hu
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<54)).mp (by linarith)
  have h3 : ∀ p ∈ A, 3 ≤ p := by
    intro p hm
    have h' : (3:ℝ) ≤ p := by linarith only [hel,(hp p hm).2.2.1]
    exact_mod_cast h'
  have hb' : ((A.erase q).card:ℝ) ≤ 14 := ht.trans ((div_le_iff₀ hZ).mpr (by linarith))
  have hg (p : ℕ) (hm : p ∈ A) : g p ≤ 1 / (exp Z - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith only [(hp p hm).2.2.1])
  have hsum : ∑ p ∈ A.erase q, g p ≤ 0.265 := by
    apply le_trans (sum_le_sum (fun p hm => hg p (mem_of_mem_erase hm)))
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hx : 0 ≤ ∑ p ∈ A.erase q, g p :=
    sum_nonneg fun p hm => (g_pos (h3 p (mem_of_mem_erase hm))).1.le
  have hinc : A.erase q ⊆ inactive N Z Y := by
    intro p hm
    obtain ⟨hpr,_,hlo,hhi⟩ := hp p (mem_of_mem_erase hm)
    have hl : (p:ℝ) < N := hhi.trans_lt ((lt_log_iff_exp_lt (by positivity)).mp hy)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by exact_mod_cast hl),hpr,hlo⟩,hhi⟩,Nat.dvd_of_mem_primeFactors (hsub hm)⟩
  have hr : ∑ p ∈ A.erase q, g p ≤ rebate N Z Y := by
    apply sum_le_sum_of_subset_of_nonneg hinc
    intro p hm _
    have hpr := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).2.1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpr.one_lt.le))
  have hev : exp (-Z) ≤ 0.019 := by
    rw [exp_neg,← one_div]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)
  have h₂ : ∑ p ∈ A.erase q, 1/((p:ℝ)-2) ≤ 1.02*∑ p ∈ A.erase q, g p := by
    rw [mul_sum]
    refine sum_le_sum (fun p hm => ?_)
    have h₁ := (hp p (mem_of_mem_erase hm)).2.2.1
    unfold g
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hdel : ∑ p ∈ A, 1/((p:ℝ)-2) ≤ 1.02*(∑ p ∈ A.erase q, g p) + 1.04*exp (-Z) := by
    by_cases hm : q ∈ A
    · rw [← sum_erase_add _ _ hm]
      apply add_le_add h₂
      have h₁ := (hp q hm).2.2.1
      rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by linarith) (exp_pos _)]
      linarith
    · rw [erase_eq_of_notMem hm] at h₂ ⊢
      exact h₂.trans (le_add_of_nonneg_right (by positivity))
  have hpos : 0 < refined N Z Y := by
    have := rebate_nonneg N Z Y
    unfold refined
    positivity
  change 1 ≤ refined N Z Y * W A
  rw [←log_le_log_iff zero_lt_one (mul_pos hpos (W_pos h3)),log_one,
    log_mul hpos.ne' (W_pos h3).ne']
  have h₃ : 1.02*(∑ p ∈ A.erase q, g p) + 1.04*exp (-Z) ≤ log (refined N Z Y) :=
    log_gain hx hsum (exp_pos _).le hev hr
  linarith only [h₃,hdel,log_W A h3]

set_option maxHeartbeats 1500000 in
theorem refined_survival {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 4 ≤ c.Z)
    (hb : c.b ≤ 56) (hy : c.Y < log N) (hh : 0 ≤ c.h) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (refined N c.Z c.Y * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp ξ :=
      exp_le_exp.mpr hlo
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hmul : 1 ≤ refined N c.Z c.Y * ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hN : 0 < N := by omega
    apply refined_omit hz hb hy hN hl (mem_filter.mp hq).2.1
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,hle'⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    have hlong (r : ℕ) (hr : r ∈ c.long) : ¬p ∣ r := by
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hr).2.1).mp hdiv
      exact ((hle'.trans (exp_le_exp.mpr hhi)).trans_lt (c.long_gt hr)).ne
        (congrArg Nat.cast he)
    have hdiv : p ∣ N*a.1 := by
      have h' := hd
      rw [Cell.prod,←mul_assoc,←mul_assoc] at h'
      exact (hpr.dvd_mul.mp ((hpr.dvd_mul.mp h').resolve_right (hlong _ hs'))).resolve_right
        (hlong _ hr)
    refine ⟨hpr,hdiv,?_,hle'.trans (exp_le_exp.mpr (by linarith only [hhi,hh]))⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := hle
    have hpn : ¬ p ∣ N := fun hd' => ht (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hsmall p).mpr ⟨hpr,h3,hz'⟩),hd'⟩)
    have hpu := (hpr.dvd_mul.mp hd).resolve_left hpn
    have hpd : p ∣ Cell.P c.z := dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hpr,h3⟩)
    exact hpr.ne_one ((hs.2.of_dvd_left hpu).eq_one_of_dvd (hpd.trans (dvd_mul_left _ _)))
  have hv : prob N (Q ++ seven) = V N c.z := by
    have h := reference_value (N:=N) (q:=1) hQ hsmall
    simpa [primeReference,prob] using h
  have hq := prob_range (N:=N) hQ (fun p hp => ((hsmall p).mp hp).2.1)
  have hp := prob_range (N:=N*prod a) hP (fun p hp => ((hbig p).mp hp).2.1)
  have ht := deleted_eq hQ N
  rw [hv] at ht
  have ht' : 0 ≤ ∏ p ∈ T, (1-g p) :=
    prod_nonneg (fun p h => sub_nonneg.mpr (g_pos ((hsmall p).mp
      (List.mem_toFinset.mp (mem_filter.mp h).1)).2.1).2.le)
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]

end SpectralChen.Resolvent.Finite.Lower

end
end

/- Chen.Estimates.Middle.ReciprocalTinyMin -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S45
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Grid (extra mem_P_base v_lower)
open SpectralChen.Intervals.Rows (V V_pos B tripleWeight)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.SignedStep
variable {r : Row} {z : OpeningGroup} {N j m R : ℕ} {ξ : ℝ}
open Small (points v_checked v_V mem_seven_four)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem good : ∀ i : Fin 316, 156 ≤ i.val →
    points.any (fun t => decide (t.i=i.val ∧ 7200000000*32 ≤ i.val*t.r)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma vmin (G : GRH) (hj : 156 ≤ j) :
    0.72 ≤ (j:ℝ)/32 * v (P (j/32) ++ seven) := by
  rcases lt_or_ge j 316 with h|h
  · obtain ⟨t,ht,h⟩ := List.any_eq_true.mp (good ⟨j,h⟩ hj)
    obtain ⟨he,hu⟩ := of_decide_eq_true h
    change t.i = j at he
    have hh : (7200000000:ℝ)*32 ≤ (j:ℝ)*t.r := by exact_mod_cast hu
    have hp : (156:ℝ) ≤ j := by exact_mod_cast hj
    have hv := v_checked ht (show 4 ≤ (j:ℝ)/32 by linarith) (by rw [he])
    linarith only [hh,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) j)]
  have hp : (316:ℝ) ≤ j := by exact_mod_cast h
  have hv := v_lower G (show 9.875 ≤ (j:ℝ)/32 by linarith)
  rw [div_le_iff₀ (by linarith : (0:ℝ)<j/32)] at hv
  linarith only [hv]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma vpos (hx : 4 ≤ ξ) : 0 < v (P ξ ++ seven) :=
  (prob_range (N:=1) (P_seven_nodup ξ) (fun _ hp => ((mem_seven_four hx).mp hp).2.1)).2.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
def scale (N : ℕ) (c : Cell) := Middle.refined N c.Z c.Y * V N c.z/v (P c.Z ++ seven)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma scale_pos (c : Cell) (hc : 4 ≤ c.Z) (N : ℕ) : 1 ≤ scale N c := by
  rw [scale,le_div_iff₀ (vpos hc),one_mul]
  have h : 1 ≤ Middle.refined N c.Z c.Y := by
    have h := Middle.rebate_nonneg N c.Z c.Y
    unfold Middle.refined
    linarith only [h,exp_pos (-c.Z)]
  exact (v_V hc N).trans (le_mul_of_one_le_left (V_pos N c.z).le h)

end SignedReflection.Reciprocal.S45
end
end

/- Chen.Estimates.Middle.ReciprocalTinyInput -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S45
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Grid (extra mem_P_base v_lower)
open SpectralChen.Intervals.Rows (V V_pos B tripleWeight)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.SignedStep
variable {r : Row} {z : OpeningGroup} {N j m R : ℕ} {ξ : ℝ}
open SignedReflection.Reciprocal.Small (mem_seven_four)

set_option maxHeartbeats 1500000 in
lemma input (G : GRH) (hr : r ∈ rows) (hj : 156 ≤ j)
    (hx : (r.iz:ℝ)/128 ≤ j/32) (hx' : (j:ℝ)/32 ≤ r.left/5)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Lower.Input (cell hr) N (P (j/32)) (scale N (cell hr)) (val r.m) := by
  let c := cell hr
  have h₀ := shape hr
  have hz : 4 ≤ c.Z := h₀.zmin
  have hcut : 2 ≤ c.z := by unfold Cell.z;linarith only [hz,add_one_le_exp c.Z]
  have he := P_seven_nodup (j/32)
  have hw := hx'.trans h₀.leftlong
  have ht : c.Z ≤ c.Y-c.h := hx.trans hw
  have hξ : 4 ≤ (j:ℝ)/32 := h₀.zmin.trans hx
  have hpr : ∀ p, p ∈ P (j/32) ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp (j/32) :=
    fun _ => mem_seven_four hξ
  have hmass := (row_bound G hr (fits hr) hn hu).1
  rw [← S09.Row.val_eq,mul_comm] at hmass
  have h₁ : c.b ≤ 1.05 * log N :=
    h₀.height.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have h₂ : 3.6 ≤ log N * v (P (j/32) ++ seven) := by
    have hh : 5*((j:ℝ)/32) ≤ log N := by linarith only [hx',hl]
    linarith only [vmin G hj,mul_le_mul_of_nonneg_right hh (vpos hξ).le]
  refine ⟨hn,by linarith only [hl,h₀.base],h₁,h₀.mass,hcut,ht,he,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,
    h₂,scale_pos c hz N,hmass,?_⟩
  have hy : c.Y < log N := h₀.short.trans_le hl
  exact Lower.refined_survival (c:=c) hu hz h₀.high hy c.hpos.le hx hw hcut ht he
    (P_seven_nodup c.Z) hpr (fun _ => mem_seven_four hz)

set_option maxHeartbeats 1500000 in
lemma group (hv : Lower.valid z = true)
    (hj : r.iz ≤ 4*j) (hj' : 20*j ≤ r.lo) (hH : r.hi ≤ 128*z.H)
    (hG : 256*z.G+r.hi*2*z.d ≤ (r.lo+4*r.iy)*z.d) :
    (r.iz:ℝ)/128 ≤ j/32 ∧ (j:ℝ)/32 ≤ r.left/5 ∧ (r.hi:ℝ)/128 ≤ z.H ∧
    (z.G:ℝ)/z.d ≤ r.time-r.hi/128+2*(r.iy/128) ∧ 0 < val z.m := by
  have h₁ : (r.iz:ℝ) ≤ 4*j := by exact_mod_cast hj
  have h₂ : 20*(j:ℝ) ≤ r.lo := by exact_mod_cast hj'
  have h₃ : (r.hi:ℝ) ≤ 128*z.H := by exact_mod_cast hH
  have h₄ : 256*(z.G:ℝ)+r.hi*2*z.d ≤ ((r.lo:ℝ)+4*r.iy)*z.d := by exact_mod_cast hG
  obtain ⟨hm,hd,-⟩ := Lower.valid_spec z hv
  refine ⟨by linarith only [h₁],?_,by linarith only [h₃],?_,?_⟩
  · unfold S09.Row.left;linarith only [h₂]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hd),S09.Row.time]
    linarith only [h₄]
  · rw [S09.Row.val_eq];positivity

set_option maxHeartbeats 1500000 in
lemma quote (G : GRH) (hr : r ∈ rows) (hx : (r.iz:ℝ)/128 ≤ ξ) (hx' : ξ ≤ r.left/5)
    (hH : (r.hi:ℝ)/128 ≤ z.H) (hG : (z.G:ℝ)/z.d ≤ r.time-r.hi/128+2*(r.iy/128))
    (hz : 0 < val z.m) (hW : r.s ≤ z.W) (hm : z.m ≤ r.m)
    (hn : 0 < N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Lower.PriceInput (cell hr) N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m)
      (val r.m) := by
  let c := cell hr
  have h := shape hr
  have hmass := (row_bound G hr (fits hr) hn hu).2
  rw [← S09.Row.val_eq] at hmass
  have hξ : 4 ≤ ξ := h.zmin.trans hx
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  have hz' : 4 ≤ c.Z := h.zmin
  have hz₃ : 3 ≤ c.z := by unfold Cell.z;linarith only [hz',add_one_le_exp c.Z]
  exact ⟨by linarith only [h.base,hl],hH,hu,ht,by linarith only [hξ,add_one_le_exp ξ],
    hx'.trans h.leftlong,fun _ hp => ((mem_seven_four hξ).mp hp).2.2,
    hmass.trans (val_mono hW),(price G hr N).1,
    hG,hz,val_mono hm,hz₃,(price G hr N).2⟩

set_option maxHeartbeats 1500000 in
lemma read {c : Cell} {a M : ℝ} {W : Bounds}
    (h : Lower.Input c N (P ξ) (a*V N c.z/v (P c.Z ++ seven)) M)
    (hz : 4 ≤ c.Z) (hx : c.Z ≤ ξ) (hx' : ξ ≤ r.left/5)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ c.b) (ha : 42 ≤ r.left)
    (hb : c.b ≤ 56) (hz' : c.Z ≤ r.left/10) (hk : 0 < z.K)
    (hc : Covers (reflectedSample c N (P ξ) 1 (a*V N c.z/v (P c.Z ++ seven)))
      (M/0.2814) r.time (1/z.K) [] (P ξ ++ seven) W) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      a*v (P ξ ++ seven)/v (P c.Z ++ seven)*M*(1+(W (r.k z)).1) + 1/10^9 := by
  have hr := h.triple_bound hn ha hl hu hb hz' hx'
    (fun _ hp => ((mem_seven_four (hz.trans hx)).mp hp).2.2) hc (r.k_fit hk)
  rw [add_comm]
  apply hr.trans
  apply add_le_add le_rfl
  apply le_of_eq
  have hv := V_pos N c.z
  have hw := vpos hz
  field_simp

end SignedReflection.Reciprocal.S45
end
end

/- Chen.Estimates.Middle.ReciprocalTinyReflect -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S45
open S09 (Row)
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Grid (extra mem_P_base v_le_V_base)
open SpectralChen.Intervals.Rows (V V_pos B tripleWeight)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.SignedStep
variable {r : Row} {z : OpeningGroup} {N j m R : ℕ} {ξ : ℝ}

set_option maxHeartbeats 1500000 in
theorem reflected {count : ℕ} (G : GRH) (hr : r ∈ rows) (hv : Lower.valid z = true)
    (hi : Lower.certificate z count = true) (hk : z.K=32)
    (ha : Lower.accept z true false 29 m R = true) (hle : j ≤ R)
    (hd : r.k z < z.n) (hp : pays (extra z.K j) = true)
    (hj0 : 156 ≤ j) (hj : r.iz ≤ 4*j) (hj' : 20*j ≤ r.lo) (hH : r.hi ≤ 128*z.H)
    (hG : 256*z.G+r.hi*2*z.d ≤ (r.lo+4*r.iy)*z.d)
    (hW : r.s ≤ z.W) (hm : z.m ≤ r.m)
    (hn : 4 ≤ N) (hl : (r.lo:ℝ)/128 ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    tripleWeight .first N (exp (r.iz/128)) (exp (r.iy/128)) / B .first N (exp (r.iz/128)) ≤
      Middle.refined N (r.iz/128) (r.iy/128)*v (P (j/32) ++ seven)/v (P (r.iz/128) ++ seven)*
        val r.m*(1+val (fetch (Lower.terminal z true false 29 m j).u (r.k z))) + 1/10^9 := by
  obtain ⟨hx,hx',hH',hG',hz⟩ := group hv hj hj' hH hG
  have h := shape hr
  have hξ : 4.875 ≤ (j:ℝ)/32 := by linarith only [show (156:ℝ) ≤ j by exact_mod_cast hj0]
  have ht : r.time ≤ z.H/2 := by rw [S09.Row.time]; linarith only [hH',hu,hl]
  have hN : 0 < N := by omega
  have p := input G hr hj0 hx hx' hN hl hu
  have q := quote G hr hx hx' hH' hG' hz hW hm hN hl hu
  have hs := div_pos (hz.trans_le (val_mono hm)) (by norm_num : (0:ℝ)<0.2814)
  have hc := Lower.reflected_initial (key:=1) hv hi p q (split_base hξ)
  have he : (j:ℝ)/32 = (j:ℝ)/z.K := by rw [hk];norm_num
  have htrans := Lower.transfer (ref:=true) (mark:=false) (k:=29) G hv hi (Lower.ref_ok hi) (by rw [hk]) hξ he ht ha hle hp hs hc
    p.finite_product_cap.cap_bound
  have hread := read (a:=Middle.refined N (r.iz/128) (r.iy/128)) (c:=cell hr)
    p h.zmin hx hx' hn hl hu
    (by linarith only [h.base]) h.high h.zmax (by omega : 0 < z.K) htrans
  rw [Lower.result,view_at _ _ hd] at hread
  rw [fetch_lane]
  exact hread

end SignedReflection.Reciprocal.S45
end
end

/- Chen.Estimates.Middle.ReciprocalSmallUpper -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Small
open Real Finset SpectralChen.Resolvent Clock SpectralChen.Intervals.Rows.Ordered
open Anchor

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
structure Block where
  m : ℕ
  a : ℕ
  w : ℕ
  k : ℕ

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
private def blocks : List Block := [
⟨53,180325436851256,0x2000035000140002f0000d0002b00018000290000d00025,5⟩,
⟨53,180325436851256,0x0,0⟩,
⟨53,180325436851256,0x0,0⟩,
⟨59,177216377595200,0x200003b,1⟩,
⟨61,174262771301947,0x1a0003d,1⟩,
⟨61,174262771301947,0x0,0⟩,
⟨61,174262771301947,0x0,0⟩,
⟨67,171622426282221,0x2200043,1⟩,
⟨67,171622426282221,0x0,0⟩,
⟨71,169170677335333,0x700047,1⟩,
⟨73,166821084594565,0x1300049,1⟩,
⟨73,166821084594565,0x0,0⟩,
⟨79,164682352740789,0x260004f,1⟩,
⟨79,164682352740789,0x0,0⟩,
⟨83,162674031365902,0x1300053,1⟩,
⟨83,162674031365902,0x0,0⟩,
⟨89,160825462827654,0x2400059,1⟩,
⟨89,160825462827654,0x0,0⟩,
⟨89,160825462827654,0x0,0⟩,
⟨97,159150197589866,0x2500061,1⟩,
⟨101,157558695613968,0x5500065,1⟩,
⟨103,156014002519714,0x3800067,1⟩,
⟨107,154542172307264,0x640006b,1⟩,
⟨109,153111226267382,0x190006d,1⟩,
⟨113,151744161747138,0x5900071,1⟩,
⟨113,151744161747138,0x0,0⟩,
⟨113,151744161747138,0x0,0⟩,
⟨113,151744161747138,0x0,0⟩,
⟨127,150539843003114,0x3f0007f,1⟩,
⟨131,149381844210783,0x4000083,1⟩,
⟨139,147208930556183,0x7a0008b0003100089,2⟩,
⟨139,147208930556183,0x0,0⟩,
⟨139,147208930556183,0x0,0⟩,
⟨151,145239513782527,0x65000970007b00095,2⟩,
⟨157,144308491258281,0x340009d,1⟩,
⟨157,144308491258281,0x0,0⟩,
⟨167,142553736065605,0x4e000a700043000a3,2⟩,
⟨173,141724935274526,0x9e000ad,1⟩,
⟨179,140928727772984,0x3000b3,1⟩,
⟨181,140145790396468,0x67000b5,1⟩,
⟨181,140145790396468,0x0,0⟩,
⟨193,138682096697427,0x15000c100091000bf,2⟩,
⟨199,137277693893828,0x7e000c700086000c5,2⟩,
⟨199,137277693893828,0x0,0⟩,
⟨211,136623990589572,0x3c000d3,1⟩,
⟨211,136623990589572,0x0,0⟩,
⟨229,134812870093467,0xba000e50003e000e300012000df,3⟩,
⟨233,134231780136168,0x13000e9,1⟩,
⟨241,133110831972217,0xe9000f100057000ef,2⟩,
⟨251,132578388644329,0xd5000fb,1⟩,
⟨257,132060504313688,0x800101,1⟩,
⟨263,131556456587300,0x4f00107,1⟩,
⟨277,130107029761828,0x8d00115000fb0010f0007b0010d,3⟩,
⟨283,129182637111165,0xde0011b0002200119,2⟩,
⟨293,128740230819689,0xb000125,1⟩,
⟨293,128740230819689,0x0,0⟩,
⟨313,127495623431228,0x8b00139000e6001370005200133,3⟩,
⟨317,127092156268471,0xd30013d,1⟩,
⟨331,126707028522203,0xd90014b,1⟩,
⟨337,126329924270649,0x6b00151,1⟩,
⟨353,125246014788011,0xf4001610003a0015d0014f0015b,3⟩,
⟨367,124554919230637,0x290016f0013b00167,2⟩,
⟨373,124220094178942,0x6700175,1⟩,
⟨389,123248674345611,0x9d001850015d0017f000920017b,3⟩,
⟨401,122630096718688,0xeb001910010d0018d,2⟩,
⟨409,122329532756143,0xbe00199,1⟩,
⟨421,121746314375437,0x182001a500093001a3,2⟩,
⟨443,120631805850071,0x159001bb0015f001b700086001b1000a9001af,4⟩,
⟨457,120098585491154,0xb5001c900039001c1,2⟩,
⟨467,119321507685159,0xf5001d3001b2001cf0012d001cd,3⟩,
⟨479,119071881100044,0x93001df,1⟩,
⟨499,118346252166665,0x4a001f300197001eb0011b001e7,3⟩,
⟨509,117878001670869,0x93001fd001c3001f7,2⟩,
⟨523,117425927548636,0xe10020b0015800209,2⟩,
⟨547,116993804595882,0x16e00223001d60021d,2⟩,
⟨563,116575584468212,0x6700233000fc0022d,2⟩,
⟨577,115964509853385,0x22200241001b10023b0014f00239,3⟩,
⟨601,115185507485735,0xb8002590010500257000d500251000730024b,4⟩,
⟨619,114435684369568,0x23f0026b0009800269001a000265001bb0025f,4⟩,
⟨643,113897830764459,0x9a00283001db002810006300277,3⟩,
⟨661,113202755248061,0xbd002950002f00293000ee0028d0007d00287,4⟩,
⟨683,112701594001585,0xda002ab00049002a500246002a1,3⟩,
⟨701,112377489417594,0x21a002bd001e7002b3,2⟩,
⟨727,111908114586553,0x18a002d700044002cf0015c002c5,3⟩,
⟨751,111304790823794,0x299002ef00157002e7002d6002e300111002dd,4⟩,
⟨773,110723146559587,0x2c500305001e7003010003e002f9000cf002f5,4⟩,
⟨797,110443354957317,0x910031d0007b00313,2⟩,
⟨827,109769214812126,0x1370033b001e3003370020a003350003b0032b001d600329,5⟩,
⟨853,109377284031737,0x2dc0035500141003470014f0033d,3⟩,
⟨881,108747443140283,0x11e00371000e90036d002cd0035f000e30035b0028e00359,5⟩,
⟨907,108381787221519,0x37e0038b00177003770013b00373,3⟩,
⟨937,107912803089902,0x139003a900305003a1002e900397000ab0038f,4⟩,
⟨967,107459580282169,0x265003c700038003b900244003b300128003ad,4⟩,
⟨997,106913941279807,0x49003e500206003df0018c003d70002e003d1002e9003cb,5⟩,
⟨1021,106493011458427,0x325003fd00134003fb00197003f500126003f1,4⟩,
⟨1061,105881799165085,0x15f004250009d0041b0006c00419000c90040f003e8004090013700407,6⟩,
⟨1093,105392268657293,0x23a00445001e600443001560043f0031f0042d0022c00427,5⟩,
⟨1129,104824825470773,0xc004690013b00463004110045d0026f00455001360044f0013e00449,6⟩,
⟨1163,104552704792240,0x3310048b0024400481000560047f,3⟩,
⟨1201,104112487801184,0x1dd004b10031d004a900413004a3000790049d0006400493,5⟩,
⟨1237,103603150634334,0x3e004d5004b9004cf003ff004cd0015e004c70046a004c1002c5004bd,6⟩,
⟨1279,103275907839971,0x31e004ff0017d004fd001ea004eb00301004e1,4⟩,
⟨1321,102563175454272,0x1a6005290047400527004400051b0032c00517000f2005150009900511004750050b00062005090029e00503,9⟩,
⟨1361,102410470433592,0x3f8005510048e0052f,2⟩,
⟨1399,102113713707029,0x502005770028c00565005570055d0049600557,4⟩,
⟨1451,101544296457573,0xf6005ab0048d005a7004ed0059f001c900599001fc005950000500593001ea0058f0037500581,8⟩,
⟨1493,100995177128596,0x38e005d500071005d100069005cf002db005cb002a7005c900013005bf0049b005b30023f005ad,8⟩,
⟨1543,100663446559698,0x3b50060700509005fb002ba005f300278005e70034b005db,5⟩,
⟨1583,100213990022826,0x56b0062f001b30062b0002c006230015b0061f00371006170040a006110005b0060d,7⟩,
⟨1637,99656374859092,0x1f7006650005b0065b00520006550029d00653002ab0064d001650064900002006470031200641005600063d,9⟩,
⟨1697,99299545687157,0x4b8006a1004430069d00430006850024300683003b90067f000cd00679,6⟩,
⟨1747,98896957615974,0x548006d3005fb006cd002d4006c5005da006bb00516006b90065b006ad0067a006a3,7⟩,
⟨1801,98508100418518,0x48000709003b8006fd0045a006fb00021006f70024f006f1006b4006df00672006d9,7⟩,
⟨1861,98239749112444,0x23100745002e0007370058a00727006ad0071f002b100713,5⟩,
⟨1913,97771743305716,0x6e90077900390007730051f0076d002c3007610058900757004bd00755005de00751002520074f000430074b,9⟩,
⟨1979,97471522927167,0x174007bb00061007b5002bb0079f002900079d002bb0078d003140078b,6⟩,
⟨2039,96987449785034,0x6af007f700398007ed0063d007eb0015f007e100298007db0026e007d3001f3007cf00639007cd004e2007c9001da007c3,10⟩,
⟨2113,96522981159846,0x53008410070c0083f000550083300718008290079f00827005e7008230042100821003ef008150010a0080f0074e00805,10⟩,
⟨2179,96163681716084,0x4760088300313008710031c00869007790085f0041a0085d0062c00859005b5008530003000851,8⟩,
⟨2243,95861169295140,0x7a7008c3006c3008bf003d4008bd004ff008ad00154008a50034a0089f007f20089b,7⟩,
⟨2311,95442041212142,0x6500907006c00090500860008f90018d008f50053c008ef00077008e900776008e10031c008dd004d5008db007e0008cb,10⟩,
⟨2393,94958347544784,0x115009590055000955002e60094f001560094d00387009490087700943004a8009350049b0092f001700092b0040700925004f000923001910091d,12⟩,
⟨2467,94607553615756,0x89d009a3006500099b006f50098f0091400989009410098500925009770010200971005e90096b009020095f,9⟩,
⟨2549,94307116298908,0x60009f500970009ef00928009eb008dc009e3008bc009d9004af009c7001cb009ad0089b009a9,8⟩,
⟨2621,94016047189543,0x52300a3d0076600a39009e500a310093c00a21000b100a1f006be00a13009b9009fd006db009f7,8⟩,
⟨2713,93490831918236,0x57300a99005f600a970072700a930062d00a8b000fe00a85001c400a81007f400a7f006b800a7b0044a00a7500a2200a6f00a2b00a670043900a630077d00a610093900a570089100a49,15⟩,
⟨2797,93118521798812,0x37100aed00ac600ae70037800ae5004da00ad9002b000acf0005300ac10098c00abd0016500ab5003e900aab0054100aa900a7f00a9f,11⟩,
⟨2887,92758683795159,0xc000b47001c700b3f0074d00b2d0085900b290099a00b230043c00b1b003fb00b15003cf00b110017700b030087e00af3007fc00af1,11⟩,
⟨2971,92411696807236,0x35b00b9b005b300b990049700b930000600b8d0034300b890027300b7b004c000b6f001f900b65005da00b5d007bb00b57001dd00b51,11⟩,
⟨3067,92107123016789,0x8af00bfb009a800bf5008d100be90074f00be10082300bdd002d300bcf008ad00bcb0080700bc30064c00bb90095e00bb7,10⟩,
⟨3169,91812545998825,0x32100c610020800c5f00b8100c5b0017800c410058b00c310077f00c2f004c900c250098800c1100a5a00c0b008b700c07,10⟩,
⟨3271,91443027146073,0x65900cc7007aa00cbb007ed00cb900a3100cb50069900cb30006700c9d0021500c95008bb00c910078d00c890001500c830014c00c7700b4c00c7300bf300c6d,13⟩,
⟨3373,91059655652004,0x55c00d2d004f400d2b00b0000d2100af400d1f0074500d1300b9f00d0f0038600d03004fa00d0100c0900cfb0081b00cf7002b100cf100a3500ceb0076000ce50023300ce3,14⟩,
⟨3469,90768478202532,0xb7f00d8d00baf00d8b003e400d870038500d8500a7d00d8100a3100d79008b700d69005a000d550086f00d4f0091400d3f00c4400d3d,11⟩,
⟨3593,90359223959740,0x27e00e09001e300dff003c000dfd00c3100df300ae200de70024400de500a3800ddb005dc00dd500c2900dd30062000dcd0067000dc90009900dc7006e800dbd00b6200db7007ac00dab0081e00da3,16⟩,
⟨3709,89989131879082,0xcc700e7d00e2f00e750084a00e7100a6000e6b00d4800e5d005f700e590010f00e570093b00e4b0051e00e3b0043200e35004ac00e2f009df00e27002d400e210094d00e1d0030300e17,15⟩,
⟨3823,89679343819691,0x6d200eef00d6500eed007f500edb0086d00ed50033a00ed1005e600ec300b9c00eb900cc200eb7007f400eb10026d00e9b00c1e00e950026200e8f005c500e87,13⟩,
⟨3947,89288638145742,0xe1000f6b001b400f6700b2e00f5b00aee00f5900bf100f5300d6b00f4f0056600f4d00be300f4700cad00f430087400f310094800f290003900f25000bb00f170084900f0d00cf200f0b0016000f07004b400ef9,17⟩,
⟨4073,89000331812376,0x47600fe90072f00fd900a4800fd300db200fd100b1800fbb0064800fb50034c00fb3005a400fad0087300fa7007f600fa300b6100fa1009de00f9500e0700f7f,13⟩,
⟨4201,88699162581925,0xda01069003370105100acf0103f0085a0103d009cd010390072e0102b006cd0102500364010210083e0101f007d30100f00e0901003002c600ffd00d5f00ffb004e700fef,14⟩,
⟨4337,88345857337414,0xeab010f100b1a010e700340010c900cc1010c10007e010bb00e5c010b10061d010af008a7010a500562010a3007130109d00fa8010930082901091008170108700f070108500cfa0107b004fd0107900d1b01073,17⟩,
⟨4463,88045431396430,0x88f0116f004860116900de901163003e60115f00c1d011590044d0114700c890114500f8c01139010c20112d00bd201127006c501115009420110b003b00110500dd5010fd00f29010f3,15⟩,
⟨4603,87735534075785,0x40e011fb01144011f500096011ef00b52011e701093011d7011bc011d100d29011c500554011c30078f011ab0073a011a7007ef011a5010f9011a100bd70119b0016e0118d00ce1011830036c01181,16⟩,
⟨4759,87398930527838,0xa030129700a190128f001790127d0058a0127900afd01273011d30127100a250125f007a701253010d5012470000e0124100f74012370110901231012030122b007a30122900dfa01223001e80121f003030121d0048d0120d,18⟩,
⟨4909,87128092547966,0xf090132d00bb0013270111701319005a90130d0061a01307005ef012fd00b91012df00664012d10123e012cd00fa0012c100102012bf0080c012b900d7d012b500abe012b30024f012af,15⟩,
⟨5059,86761656669361,0x5f013c30073d013bb000e5013af009cc0139f00faa0139d00644013930037501391008fa0138b00b4f013870004b01381009aa0137b00e970136d00f2f01369002c701367002ac0135d00f7b01357003eb0134f0046901349009d301345001b50134300a6a01337,21⟩,
⟨5231,86458675074471,0xff80146f0140b0146b012cb01459002750144d0026101445000810143b00a4601433004020142f008a501421003c30141b01257013ff0017e013f900c6f013f30120b013ed00848013eb00122013df00400013d9010b2013d5,18⟩,
⟨5393,86198541415782,0xad101511001c90150b012b401505003f6014e700915014e300cc0014d501313014cb01214014bd01352014b700b69014b100ccd014a1014260149f0121501499014710148d0089f014750072401471,16⟩,
⟨5569,85821559250594,0x14bd015c100bb6015bb0004c015b5006280159b00e4a01597012830159100dc00158f0035e01583008980157f009cb0157d001a20156b004e101567001fa015650075d0155f00ddc01549007df0154300c070154100c6f0153d00df00153700d940152b009a801529010c90152500d760151f0125201517,24⟩,
⟨5743,85503993310959,0x10bc0166f00dcb0166d00b000166901266016550059e0164f0015c01645002d20163d0033701639009700163300bbc0162500c9c0161b014f70161900a15016150033e0161300f8e0160f00cc101609009360160700728015f700a9f015d700bac015cd0094c015c5,21⟩,
⟨5927,85168045648209,0x157901727008640172300ec90170f0118b01709010a2016f90129c016f70073f016ed003dc016eb005b5016e501015016e100bdd016db00256016d901253016d3015da016cf0003b016c300b9d016bd01501016b5001ee016af001b3016a90114c0169f014740169700c15016930094f01675,23⟩,
⟨6113,84914485034727,0xfa3017e10105e017d5007de017cb00abc017c90069e017bf00f2f017b90120c017b300402017a500ec90179f016270179b012dd01795014630178d0075a0177b002f40177700e4601763006f00175d0086501741009a501733,18⟩,
⟨6301,84600759160870,0xde90189d006010189b000d50188f00bf20188500b950187f00a7f0187d0088c0187701683018710095b01867011fe0185500ca60184d01563018490006301843000200183b00f68018370059a01835006d90181d00173018130038a01807002bc017ff00bf9017f500fbd017f300396017e9,23⟩,
⟨6491,84309940339814,0x12310195b013aa019510044701949000b10194500b6501933018970193100e4b0191b014b80191500144018fd0179d018f500b66018eb01638018e500af5018df00fc3018d90122a018d700758018d10076d018c7012cb018c1010eb018b90034a018b300e4c018ad002ae018a7,22⟩,
⟨6709,84004671253420,0xa2401a350137001a2f0103c01a2d010a101a230139301a2100cf901a170028e01a1100dc901a05010e201a0300a15019fd00f0c019ed00360019db00f08019cf00822019c700cee019b501204019b1003fa019ab0192a019a9015eb019a3002980199900d830199700b0201993001f70198100be401979,24⟩,
⟨6917,83709685094728,0x162301b0500cf301aff0094c01afb0193901af30066501ae3013db01ad70078a01ad5006f701acf00c1b01ac90100c01ab90098501ab1018f001aad0092c01aab011df01aa700c6c01a9300a0101a890045601a870024d01a7d01a4601a7b0097901a6b0086e01a69012f901a5100c5101a4d008f001a3f,24⟩,
⟨7129,83424173192832,0x16801bd900b7101bd700e6701bd10005901bc5002a001bbf0113a01ba70022b01b9d0067b01b91011b201b830044101b7f00b3401b730030701b6b0005001b650050801b590175801b550004a01b4f0139701b4700ceb01b410178901b3b00cfb01b370056c01b310051b01b2f004d001b250167e01b23,24⟩,
⟨7369,83148666893921,0x48a01cc90184b01cb70170401cb50016b01ca5002a301ca30180001c990087b01c8d0005a01c8b0142401c8100e1001c730024301c550020b01c4f018cd01c4b005b301c45014ba01c3d00fab01c330053401c2d00c4501c2b0161d01c270181e01c1901be601c1300ad201c090141f01bf70154901bef,24⟩,
⟨7607,82828352200386,0x136c01db70191601db300c9101da70049b01da501a2b01d9f0054301d9900ab501d950101801d8901c8801d8700f4601d7d01c0f01d7b00a2b01d75006f201d710139f01d690161701d6300b9901d5d0094c01d53015d801d4b01c3d01d4100ff201d3f010ff01d390112701d3500daf01d2301c4201d210127c01d1b010c401d09019fb01cf900ae101cf3011c401ce1,29⟩,
⟨7853,82560870877881,0x1d1701ead01c7d01ea1005e901e950105e01e8f003d301e890114101e7100d7c01e6d0046c01e4f01c7201e4d00ff601e49007e101e3d01c6701e2f0136601e2b0046201e25010ac01e1700b2b01e1300ef001e0b0151701e0700fb901e01010c601df9001a701df501a6901de101c2601ddb0125901dd7003d401dc5,25⟩,
⟨8101,82281931472230,0x1c0f01fa501f0a01f9d0011501f990032401f97009da01f910014e01f850175401f7b015d101f7500ff601f670141301f5100c6801f4b0137501f4900d7401f39008b601f1b01a0501f0f01b6701f0d0061901f01015df01efd011ab01ef70126201eef01e7d01ee3012da01edd0090801ecb0196b01ec70003a01ec50044101ec101e4901ebb,27⟩,
⟨8353,82012406095156,0x321020a100ef8020890109c0207d012cc02077012a50206900bf00206501a0c020630098a0205f0099d020510116b0204d0010102047016760203301d160202d002b2020290166b02027014930201d006190201b0035d020110108801fff01a5901ff30023a01feb00f0601fe700c0701fe101f1301fd30076601fbb0168d01fb50023501faf,27⟩,
⟨8623,81751935663854,0x1571021af000b2021a101f9702197008ed02195016c7021850131f0217d019730217301dfc0215f01ca70215b00db702159013ab0214f011770214901dad021410181c0213500e27021130208d0210d00ed0020ff00611020fb01f59020ef0112d020ed01ee9020e701daf020e301a84020c500cae020c301175020b900314020b101f34020ab,27⟩,
⟨8893,81425725310881,0xdb022bd00d25022b7011f3022a3004b00229f00bb20229d006070229100ff6022870052202285006080227f0041f0227501a760227300bde022670181a0226301cd50224f01c400224b0187a02239003c802231013f30222b0008202225001bf0222100e0e0221b000200220f00256022090127b0220301c96021fb01347021f50015a021f1019e0021e901bb6021e501a8f021dd00a10021d702023021c700bd3021c102176021b501dc7021b3,35⟩,
⟨9181,81156109738754,0x2250023dd00500023d5014c5023c900d90023c50176a023bf015f6023b101f67023ad00640023a701d700239500cf00238f01b7f0238300c610236b0175c0236301e2202359019590235300084023510202a023450048b0233500c60023330056b0232f01a7d023290223c023270196c0230b00819023090031402303013a0022f7015c6022ed0216b022e501769022e1022cc022db,30⟩,
⟨9473,80843823162086,0x87e0250101ba9024fb0110d024f7014ce024f5022cf024df00dd2024dd015c2024d9021c3024d70124b024cd021ae024cb009cb024c50069b024bb00559024b500b67024af01548024a10056c0249b01a090248501f160247f000690247d008fb02479000e00246b023fb0246701ff80245f020160244d006b1024430170002441021a20243d00fee0242900e7e02419008d00241701aea0240b004a30240501215023f901df2023f30217d023ef00593023e3,36⟩,
⟨9769,80584001729169,0x105a026290062a02627014c102615002340260f016450260b0244c0260500a1e025f9022fe025f700e1b025e101b50025d901edd025cf01881025cd021d7025bd020a6025b1018fd025ab01ed10259f007a70259d019d202597007b30259300d690258d016c80258101c1802573019b00254f016870254b01b140254300b650253d00c090253100b5a0252700d0102519010280251300f2402507,31⟩,
⟨10079,80324286757918,0x20db0275f011e60275501ee902753002070274d01377027370122b027350063202719004f102717019b9026f502208026ef02412026dd0097d026d501ff3026cb00749026c900ada026c300c3f026b3016e6026ad016d80269f01afa0269b003040268f006fd0268300dbf02681005800267b018ab0266f01e740266902235026650134b02659023b10265301a630264b021290263f0097f0263b0199702635,32⟩,
⟨10399,80034401730254,0x259e0289f013ec02897016bd028810135102875005ed0286701b410286100b580285d018dc0285b006ea0285100e5a02849007770283f00af10283d000ad0283100a790282100b720281f011fa0281b0185a028130132a0280d00345028070010a02803001f4027ef0196c027e3006e9027d100fcf027c5009b1027c1021d8027b9017b0027b30133b027af0242a027a701d6b0279d01b8f0279b01f3602795022a30277f020770277701a590277301edb0276d008130276b,37⟩,
⟨10733,79770021872122,0x1f9a029ed00ff9029e900121029e30156c029d700ba9029d501577029c302052029bf006cb029ab005c8029a7003fa029a1012990299b027c50298f015870298700fd3029830081502975020850296f012b60296902342029650225f0295d00a18029470189a0293f000f1029230105b02921012560291100fde02905014020290301c19028f70121a028ed0137e028df00050028db01a25028d900770028d501e17028c100645028bd02287028bb,35⟩,
⟨11071,79529103132082,0xebc02b3f000f202b3d01e2002b3301a9002b310203e02b270100002b13029aa02afb008f202af10248402aeb01e6302ae300c2502add008c802acd0108902ac5005d002abb0065702ab90086d02a9d0236e02a9700f2c02a8b0062b02a890124902a830265402a730116b02a6d023a302a6b01aa302a6501f2b02a5f028f802a5501cdd02a4f004c702a2f0296a02a25011d002a1d012a202a1300de602a0101927029f3,33⟩,
⟨11423,79274894577303,0x247e02c9f026b902c930294802c870091002c8102b2e02c770186202c69001b402c590030f02c57028c802c410104102c390250902c3501c2502c2f0076402c2301f4d02c170032c02c0f0077702c090182002bfd011a602bf90120802bf3020d502beb00eb402be7006ce02bcd0065002bbd0277202ba90268302ba5010d102ba3020d202b9900c0702b970281702b8d017f802b7b0178d02b6f00dbb02b6d0221702b69016a802b550194102b4f0108702b4b,36⟩,
⟨11789,79036153872872,0x63402e0d0273102e070086c02e030256c02e01025b202ddf01d9702dd300b9e02dc70153e02dc5029af02db50019002db301a0d02da90119f02da1028d302d9d01be102d89005d202d710047802d6500a2c02d6102bad02d4d01a4302d4901c4a02d430163002d3b01fdb02d1f02bcb02d1d0019802d0700fdb02cff01e4602cef0160c02ce9026ec02ce30254c02ce10139c02cdb0200202ccf01d3d02ccb0014002cb7026f702cb30203902cad,35⟩,
⟨12163,78746348290046,0x2d7302f83028b002f8102ead02f7d0108002f75006b302f6f00e7102f5701c3c02f510179a02f4d0023302f4b00e0e02f45019b702f4100e7c02f29005de02f270199302f1102d6c02f0b0212c02f090292902f050090002eeb0107502ee70100c02ed30265702ecd015bf02ec302cca02ec10241c02eb700ca802eb1022c302ea502a1702ea30037d02e9d01cce02e970216002e93003ab02e850095502e7f0266502e790125002e6f01e8902e5b0125f02e5701b2c02e3f00f0402e390089202e370088b02e3300b7102e2d0146f02e250245302e1f00dfd02e19,44⟩,
⟨12547,78479564360742,0x13d8031030215a030fd00bfd030fb0306b030ef02146030e500393030df01ec1030d701243030d10287d030cb01b66030c701105030bf0199b030b9027f9030a9005ed030a302a190309500d8903091027930308501a640307d005de030790050b030710242603067021380305b01efe03059025f003055016180303b001a603037012fa03029019f40302300ee80300d02453030010123802ff9026ed02ff50162f02fed025a602fe702e2702fdd01ca702fdb002da02fd10186202fcf009f202fc301acf02fb30197902fab0231802fa5,42⟩,
⟨12941,78221317300481,0x193b0328d01a330327b01b8d03277031b203275027440326f019ea0326b0234f03263013fd0325d00ab40325901c61032350223e0322902b290321d00df9032170184b03215022db03209022c3031ff010ac031f7021e6031ed0081c031db00820031d50246e031c700a05031c301c8f031b101eb1031a900dea0319f00075031990197903191019d90317f00cdd03173010d60316d025810316700d150316101c790315d026600314b0108c031450269d03143013a90313902fdf0312d01b570312700e1a0312100e7a03119019f803109,42⟩,
⟨13339,77959826844060,0x10b90341b01fae0341902877034130178a0340f010920340102692033fd024e5033f102615033eb01c10033d3001e1033cb00039033c1022e0033b902c70033ad0187f033a300e6b033a1028dd0338302d5c0337f023180337902d6c0337302e070336b027e60336702d140335f00faf0335b025f503347012c30334101eb6033350314e0332f02d880332b00a690332500a2503307005fe032f90151d032f3000c6032ed011be032e900bde032d10129c032cf01342032cb00761032c901710032b70303f032b3017c3032ad02401032a7009740329f0051c03299,44⟩,
⟨13781,77701968917636,0xbf2035d502f72035c301945035bf01f84035bd00d02035b702f18035a10237e0359b029840359900d180358f00fef0358d009790358100ad20357d013e90357b01ec903577026aa03571003710356f0044603565003fa0355102ecf03541027a60353b01e6e03533029c20352d029610351d0081403517016a1035090245a034ff0149b034f102cb9034e100b5a034d30208a034c9031c3034bb02eb3034af025f6034a5018aa0349d02d0803497031b303491016a00348b014d50348101d660346d0127a0346902be2034630224d03457032d20345501d1d0344502f9703437,45⟩,
⟨14221,77469089523407,0x1b240378d007ed0377f021a903775017940376101a610375d020480374f02ad00374901b6203745007430373f02ebb0371b01532037070111103703017040370101947036f7020ef036e902687036e302fad036d102aa3036cd0251b036bb0244d036b9028b7036af00a0d036ad01a970368f0161d0368b025e20366d0136f0366b0217003661006240365900f430365302ca90364f0260d0364d015970363b031af0363700ab903635024b60363101b880362302c8e0361100d9603607015ba0360500908035ef00b95035e700440035dd,42⟩,
⟨14669,77223084634172,0xecc0394d008a80394100ec50393d02ef40392f02605039290376a03925035ad03923018db0391d0237e03901019f8038ff001bb038e3022d2038e100a2a038dd02da0038d703209038d5003f5038cf009ed038c900578038c50074a038b702ade038a702c4d038990008f0388f01c1f0387d0082f03871014d40386f0277f03865016730385f02e0e03857026cf038530283a0384b01eed03847007a80384101d37038350012f038330245803821006d40380b0043b0380500fb5037f7011f0037f300b73037f102162037df0093a037d5010fc037c900e34037ab000ed037a900613037a3,46⟩,
⟨15137,76964288461980,0x2c4803b2100a2503b1b009e103b110292b03b0302e0803afd00d2203af301b2d03aeb0132003ae50399a03ae100d4303ad50043403acd0360203ab702cb903aa90340003aa5020c303a8702dfb03a790019903a6d025b903a670303f03a63010ab03a5b001bb03a5100ad403a4b00d4103a31032d103a2b034d003a2700e0903a1f006a703a15015b903a130209e03a0302505039fb01b18039ef032ab039eb028a2039e500fed039dd008b9039cd00fa6039bf0289b039bb012fc039b300ece039af02111039a702199039a1001800399b00b800399500ac803991030050398b032ce03983021ad0397d0035e03979010ed0396b00ac70395b,50⟩,
⟨15619,76699347052069,0x319d03d0302fbf03cf70113f03cf100e6503cdf0069c03cdd034d403cd1020e303cc7033bc03cbf0308003cb50283903ca70080403c970088603c890042b03c8500e4103c710067703c6b00a6303c65021e403c5b0356f03c5300d9103c4f0309203c4302afa03c3500c8a03c2901d1703c1f002bb03c170024103c1100c2903c0d005b603c01013ef03bff015b203bf501a2603be30300203be102cb403bd7024fb03bd10325603bcb02d7e03bc30125c03bb90050903bb703b8003bad0033103ba702e3003ba50157203b9f001b303b9b00ec903b89019e903b8102a9b03b7b0298803b710282703b5f0084b03b59004d403b530322103b450134903b390194003b2d022a903b23,53⟩,
⟨16111,76433875172107,0x1d3603eef003e303ee70370103ee1032db03edb0289403ed701b6103ec902bc103ec502e9303ec301e8903ebf011d403ebd00b0a03eb90365a03ea10092003e8700f8303e810147003e77012f903e650342103e63036f603e570199503e4101fe603e330076503e2f03a1a03e2901e6b03e23019e403e1d0328203e1103d2103e0f0186703e0902f3e03e050068403df3032bd03dcf019ad03dc90393203dc10292e03dbb00b1303db50078b03daf0348903dab017cb03d9d0271903d9700f4d03d910250603d850118203d7b0077603d79010a003d750152903d7302c0803d6f0298d03d43032d303d3f0095903d370006203d3300bd803d2d0349003d2102f9d03d1f008e803d1b0257403d1900d3103d0d,55⟩,
⟨16619,76219437712373,0x3e04040eb03145040df04066040db027ff040bd0191b040b70374d040b100fd3040a90373b040a30288304091035bf0408700ffb0406d038850406702b6c04061011750405d00d2e040450106804043021d20403f01a530403101e350402b016a60402501e6a0402103f110401b0136a03ffd00b4303ff1017fc03feb0385e03fe900ed603fdd03c4103fd302d9e03fcd032bb03fbf0143203fad03c8003f910221703f8b01c0a03f7d02cab03f7902b8903f67001fa03f65029e703f5f02b3a03f5901fb703f41029fc03f3d011d603f3b0205b03f37022b403f0d004eb03f0b01e4703eff,46⟩,
⟨17137,75980528935785,0x12b042f10367f042e301056042dd02e54042d301c95042cb02a6e042c503808042b5017c00429d014bd04297019bb0429100a2d042890418a042850099d04283001360427d0120c0427303e1a04261008620425b0381c04255039ee042530321a0424303d100422f018ba0422903b2b0422302d050421f03ecb04219017ea0420702f9604205003bd041f901e18041f301608041ef02e3c041e702aa3041cb029c8041bf0191f041bd03c64041b70373a041ab014ad04193018f00417b03a5304177038a70416b019f30416503b6a04159035100413f026160413b0352404135008f104133015cd0412102db6041150011104111009ba0410b033aa0410903786040f9021b4040f7,53⟩,
⟨17683,75732332943965,0x687045130019b0451103cff0450500aff044fb0422e044f9004fd044db03380044d70212f044c9039b4044bf017d6044bd009de044ad0082c044ab00377044a501d94044a1005640448f010da0448300d670446f038880446502ad70445901d7904453022cf04451023e40444b005910444500ab10443f029e90443b03474044290124804423026580441703f7f0440b0203604409038b7043f902b83043f103ef6043ed03abf043eb037c2043e700519043e100f2b043cf0223d043c702ca0043bd03bd4043b50173b043af04379043a90045b043a501dfb0439302bce0438d03c120438b034070436901a5b0435701e780434f00d710433902c3804337032450433300e94043270218e0432500a5e0431f019500430f0159b04307,57⟩,
⟨18257,75476000036159,0x268e04751022380474d02d250474b010ee0473900df504735030310472f0132504729023d3047230085b0471700e450470f010d004705005fc046f90448e046e503ac7046df03dfc046d5026be046d3033d1046cf010a7046c90018b046c703f0e046b1029b5046a902d690469d0348b0468d0426e0468b0134d0468102bd80467f0069d0467b017ff0467902eb10465d005be0464500a3c04643002d30463d0344704639008da0463300e390462700e8d0462502e5e046130323d04609044d1046030222804601028d2045f701213045f50114e045ef02427045e30232e045d90017c045c703e7c045bb02207045af01fcc045ad006a4045a3033530458f01e1c0457f007080457d02f56045770204104561043ef04555043c9045530088004549024ee0454100248045310020f0452b,61⟩,
⟨18839,75256379969306,0x36210499701867049730032f0496d035a70496902da104963018570495503f100494503bab0493d048840493701de50492b003940491f03e32049190344f0490d03afb049030135b048f702952048ef0439e048e501089048cd03283048b902247048a1002da0489b0395904897038d604879018f90486d00ef50486b024f70485b0115d04859047bb048550396d0484700a5e0483d036a504831033430481d0139904819028600481303b5a0480b015c1048070214f0480103ed1047fb02621047ed01b24047e1040b3047dd02a5a047cb018f9047c300160047bf03f76047b1019b9047a5040020479900a5d0478902d270478703b6f04783019900477d01ed504771008f80476f0437e0475d,54⟩]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
def confirm (n r : ℕ) : List Block → List Item → Bool
  | [], ts => ts.isEmpty
  | _, [] => true
  | b::bs,t::ts =>
    let k := Nat.log2 t.m
    decide (b.m ≤ t.m ∧ b.a ≤ (t.r+3000)*100000 ∧ 2^k ≤ t.m ∧
      32*hiLog t.m k ≤ t.i*Grid.scale) &&
      run b.m b.a n r b.w b.k && confirm b.m b.a bs ts

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem confirmed : confirm 32 203109741210938 blocks points = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
lemma confirm_ok {t : Item} {n r : ℕ} {Z : ℝ} (bs : List Block) (ts : List Item)
    (hu : Upper n r) (hc : confirm n r bs ts = true) (ht : t ∈ ts)
    (hZ : 4 ≤ Z) (he : Z = t.i/32) :
    v (P Z ++ seven) ≤ ((t.r:ℝ)+3000)/10^10 := by
  induction bs generalizing n r ts with
  | nil => simp [confirm] at hc; simp [hc] at ht
  | cons b bs ih =>
    cases ts with
    | nil => simp at ht
    | cons a ts =>
      rw [confirm.eq_def] at hc
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
      have hh := run_sound hc.1.2 hu
      rcases List.mem_cons.mp ht with ha|ha
      · subst t
        obtain ⟨hm,hb,hk,hl⟩ := hc.1.1
        have h₀ : 0 < (a.m:ℝ) := by
          have := hh.1
          exact_mod_cast (show 0 < a.m by omega)
        have h₁ : (a.m:ℝ) ≤ exp Z := by
          rw [← log_le_iff_le_exp h₀,he]
          apply (log_hi hk).trans
          rw [div_le_div_iff₀ Grid.scale_pos (by norm_num),mul_comm]
          exact_mod_cast hl
        rw [v_eq_W]
        have hj := hh.2 (P Z ++ seven).toFinset
          (fun q hq => ((mem_seven_four hZ).mp (List.mem_toFinset.mp hq)).2.1)
          (fun q hp hq h => List.mem_toFinset.mpr ((mem_seven_four hZ).mpr
            ⟨hp,hq,(Nat.cast_le.mpr (h.trans hm)).trans h₁⟩))
        have hb' : (b.a:ℝ) ≤ (a.r+3000)*100000 := by exact_mod_cast hb
        unfold scale at hj
        push_cast at hj
        linarith only [hb',hj]
      exact ih ts hh hc.2 ha

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem v_upper_checked {t : Item} {Z : ℝ} (ht : t ∈ points)
    (hZ : 4 ≤ Z) (he : Z = t.i/32) :
    v (P Z ++ seven) ≤ ((t.r:ℝ)+3000)/10^10 :=
  confirm_ok _ _ Anchor.start confirmed ht hZ he

end SignedReflection.Reciprocal.Small
end
end
