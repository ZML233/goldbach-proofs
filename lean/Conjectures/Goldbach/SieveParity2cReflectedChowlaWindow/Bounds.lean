import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.TypeII
import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Convolution
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/- Bounds for exceptional sets and some elementary logarithmic estimates. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

open Filter
variable {H k X : ℕ} {A B L : ℝ}

abbrev logN (H : ℕ) := Real.log (H : ℝ)
abbrev saved (H : ℕ) (A : ℝ) := (H : ℝ) / (logN H) ^ A
abbrev thick (H : ℕ) := Real.exp (logN H ^ ((3 : ℝ) / 4))
abbrev baseW (H : ℕ) := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊

lemma logN_large (C : ℝ) : ∀ᶠ H : ℕ in atTop, C ≤ logN H :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

lemma logN_pos (hH : 4 ≤ H) : 0 < logN H := zero_lt_one.trans (one_lt_log_of_four_le hH)

lemma saved_nonneg (hH : 4 ≤ H) (A : ℝ) : 0 ≤ saved H A :=
  div_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (logN_pos hH) _).le

lemma scale_div (hL : 0 < L) (x A B : ℝ) :
    L ^ B * (x / L ^ (A+B)) = x / L ^ A := by
  rw [Real.rpow_add hL]
  have := (Real.rpow_pos_of_pos hL B).ne'
  field_simp

lemma scale_save (hH : 4 ≤ H) (A B : ℝ) :
    logN H ^ B * saved H (A+B) = saved H A := scale_div (logN_pos hH) _ _ _

lemma absorb_const (C A : ℝ) : ∀ᶠ H : ℕ in atTop, C * saved H (A+1) ≤ saved H A := by
  filter_upwards [eventually_ge_atTop 4, logN_large C] with H hH hc
  have h := scale_save hH A 1
  rw [Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_right hc (saved_nonneg hH _)).trans_eq h

lemma log_plus_pow (hL : 2 ≤ L) (k : ℕ) : (L + 1) ^ k ≤ L ^ (2 * (k : ℝ)) := by
  rw [Real.rpow_mul_natCast (by linarith), Real.rpow_two]
  exact pow_le_pow_left₀ (by linarith) (by nlinarith) _

lemma one_le_tau {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 1 ≤ (tauK k n : ℝ) := by
  have h := tauK_le_of_dvd hk (one_dvd n) hn
  rw [tauK_apply_one] at h
  exact_mod_cast h

lemma count_mult (H d : ℕ) (hd : 0 < d) :
    (((Ioo 0 H).filter (fun n => d ∣ n)).card : ℝ) ≤ H / (d : ℝ) := by
  have hi : ((Ioo 0 H).filter (fun n => d ∣ n)).card ≤ (Icc 1 (H/d)).card := by
    refine card_le_card_of_injOn (fun n => n/d) ?_ ?_
    · intro n hn
      obtain ⟨hn,hdv⟩ := mem_filter.mp hn
      obtain ⟨hn,hlt⟩ := mem_Ioo.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdv) hd, Nat.div_le_div_right hlt.le⟩
    · intro m hm n hn he
      change m/d = n/d at he
      rw [← Nat.mul_div_cancel' (mem_filter.mp hm).2, he, Nat.mul_div_cancel' (mem_filter.mp hn).2]
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hi
  refine (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr ?_
  exact_mod_cast (Nat.mul_le_mul_right d hi).trans (Nat.div_mul_le_self H d)

def multiples (H p : ℕ) := (Ioo 0 H).filter (fun n => p^2 ∣ n)

lemma squares_sum (H K : ℕ) (hK : 1 ≤ K) :
    (((Icc (K+1) H).biUnion (multiples H)).card : ℝ) ≤ (H : ℝ) / (K : ℝ) := by
  calc
    _ ≤ ∑ p ∈ Icc (K+1) H, ((multiples H p).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ p ∈ Icc (K+1) H, (H : ℝ) * (1 / (p : ℝ)^2) := by
      refine sum_le_sum fun p hp => ?_
      have hp0 : 0 < p := by have := (mem_Icc.mp hp).1; omega
      rw [mul_one_div,← Nat.cast_pow]
      exact count_mult H (p^2) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div (H : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K H hK) (Nat.cast_nonneg _)

lemma square_tail {z : ℝ} (hz : 1 ≤ z) (H : ℕ) :
    (((Ioo 0 H).filter (fun n => ¬ NoSquare z n)).card : ℝ) ≤ (H : ℝ) / (⌊z⌋₊ : ℝ) := by
  have hK : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (squares_sum H _ hK)
  intro n hn
  obtain ⟨hn,hb⟩ := mem_filter.mp hn
  unfold NoSquare at hb
  push Not at hb
  obtain ⟨p,hp,hz',hd⟩ := hb
  obtain ⟨hn0,hlt⟩ := mem_Ioo.mp hn
  have h1 : ⌊z⌋₊ < p := (Nat.floor_lt (zero_le_one.trans hz)).mpr hz'
  have h2 := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans (Nat.le_of_dvd hn0 hd)
  exact mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨Nat.succ_le_of_lt h1,h2.trans hlt.le⟩,mem_filter.mpr ⟨hn,hd⟩⟩

lemma exp_large (α P : ℝ) (hα : 0 < α) (hp : 0 ≤ P) :
    ∀ᶠ H : ℕ in atTop, (logN H) ^ P ≤ Real.exp ((logN H) ^ α) := by
  obtain ⟨L,_,h⟩ := exists_rpow_le_exp_rpow hα hp
  filter_upwards [logN_large L] with H hH using h _ hH

lemma floor_exp_large (α P : ℝ) (hα : 0 < α) (hp : 0 ≤ P) :
    ∀ᶠ H : ℕ in atTop, (logN H) ^ P ≤ (⌊Real.exp ((logN H) ^ α)⌋₊ : ℝ) := by
  filter_upwards [logN_large 2, exp_large α (P+1) hα (by linarith)] with H hL h
  have h1 := Real.one_le_rpow (by linarith : 1 ≤ logN H) hp
  rw [Real.rpow_add_one (by linarith : logN H ≠ 0)] at h
  have h2 := Nat.sub_one_lt_floor (Real.exp ((logN H)^α))
  nlinarith

lemma smooth_tail (D A : ℝ) (hD : 0 < D) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ z : ℝ, z ≤ thick H →
      (((Ioo 0 H).filter (fun n => ⌊(H : ℝ) ^ (1 / D)⌋₊ < smoothPart z n)).card : ℝ) ≤
        saved H A := by
  obtain ⟨C,_,H₀,_,hk⟩ := rankin_smooth_tail_bound (A+1) (by linarith) D hD
  filter_upwards [eventually_ge_atTop H₀, absorb_const C A] with H hH hc
  intro z hz
  rw [← mul_div_assoc] at hc
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((hk H hH).trans hc)
  intro n hn
  obtain ⟨hn,hs⟩ := mem_filter.mp hn
  have h0 := (mem_Ioo.mp hn).1.ne'
  have hd : smoothPart z n ∣ smoothPart (thick H) n :=
    (dvd_smoothPart_iff h0).mpr ⟨⟨roughPart z n,(smoothPart_mul_roughPart z n).symm⟩,
      fun _ hp h => (smoothPart_prime_le hp h h0).trans hz⟩
  exact mem_filter.mpr ⟨hn,hs.trans_le (Nat.le_of_dvd (smoothPart_pos h0) hd)⟩

lemma large_tau_card (hH : 4 ≤ H) (hL : 2 ≤ logN H) (hk : 1 ≤ k) (A : ℝ) :
    (((Ioo 0 H).filter (fun n => logN H ^ (A + 2 * (k : ℝ)) < (tauK k n : ℝ))).card : ℝ) ≤
      saved H A := by
  let S := (Ioo 0 H).filter (fun n => logN H ^ (A + 2 * (k : ℝ)) < (tauK k n : ℝ))
  have hl := logN_pos hH
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hm : (S.card : ℝ) * logN H ^ (A+2*(k : ℝ)) ≤ (H : ℝ) * logN H ^ (2*(k : ℝ)) := by
    calc
      _ = ∑ _i ∈ S, logN H ^ (A+2*(k : ℝ)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, (tauK k n : ℝ) := sum_le_sum fun _ hn => (mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ Icc 1 H, (tauK k n : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
        intro n hn
        have h := mem_Ioo.mp (mem_filter.mp hn).1
        exact mem_Icc.mpr ⟨h.1,h.2.le⟩
      _ ≤ _ := by
        have hh := sum_tauK_le k H hk
        rw [max_eq_left h1] at hh
        refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        exact (pow_le_pow_right₀ (by linarith : 1 ≤ logN H + 1) (Nat.sub_le k 1)).trans
          (log_plus_pow hL _)
  rw [Real.rpow_add hl,← mul_assoc] at hm
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hl A)).mpr
    (le_of_mul_le_mul_right hm (Real.rpow_pos_of_pos hl _))


end ReflectedWindow

/- Discard large smooth parts, large divisor counts and large prime squares.
The estimates are uniform in all subsequent choices of weights. -/
namespace ReflectedWindow

open Filter
variable {H k X : ℕ} {A B L : ℝ}

def sparseExp (E : ℕ) (A : ℝ) := A+A+2*(E : ℝ)

lemma sparse_estimate {S : Finset ℕ} {E : ℕ} {f : ℕ → ℝ}
    (hH : 4 ≤ H) (hL : 2 ≤ logN H)
    (hs : S ⊆ Ioo 0 H) (hc : (S.card : ℝ) ≤ 4 * saved H (sparseExp E A))
    (hf : ∑ n ∈ Ioo 0 H, (f n)^2 ≤ (H : ℝ) * (logN H + 1)^E) :
    ∑ n ∈ S, f n ≤ 2 * saved H A := by
  have hl := logN_pos hH
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  have hm : ∑ n ∈ S, (f n)^2 ≤ (H : ℝ) * logN H ^ (2 * (E : ℝ)) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
      (hf.trans (mul_le_mul_of_nonneg_left (log_plus_pow hL _) (Nat.cast_nonneg _)))
  have hs2 : (∑ n ∈ S, f n)^2 ≤ (2 * saved H A)^2 := by
    refine (hh.trans (mul_le_mul hc hm (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (saved_nonneg hH _)))).trans_eq ?_
    unfold sparseExp
    have he := scale_save hH (A+A) (2 * (E : ℝ))
    calc
      _ = 4 * H * (logN H ^ (2 * (E : ℝ)) * saved H (A+A+2*(E : ℝ))) := by ring
      _ = _ := by rw [he]; unfold saved; rw [Real.rpow_add hl]; ring
  exact le_of_sq_le_sq hs2 (mul_nonneg (by norm_num) (saved_nonneg hH _))

lemma sparse_reflected {S : Finset ℕ} (hH : 4 ≤ H) (hk : 1 ≤ k) (hL : 2 ≤ logN H)
    (hs : S ⊆ Ioo 0 H) (hc : (S.card : ℝ) ≤ 4 * saved H (sparseExp (81+k^4) A)) :
    ∑ n ∈ S, (tauK 3 n : ℝ) * (tauK k (H-n) : ℝ) ≤ 2 * saved H A := by
  refine sparse_estimate (f := fun n => (tauK 3 n : ℝ) * (tauK k (H-n) : ℝ)) hH hL hs hc ?_
  simp only [mul_pow]
  exact sum_tauK3_tauKk_sq_le k H hk hH

lemma sparse_tau {S : Finset ℕ} (hH : 4 ≤ H) (hk : 1 ≤ k) (hL : 2 ≤ logN H)
    (hs : S ⊆ Ioo 0 H) (hc : (S.card : ℝ) ≤ 4 * saved H (sparseExp (k^2-1) A)) :
    ∑ n ∈ S, (tauK k n : ℝ) ≤ 2 * saved H A := by
  refine sparse_estimate (f := fun n => (tauK k n : ℝ)) hH hL hs hc ?_
  have ht := sum_tauK_sq_le k H hk
  rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ H)] at ht
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _) ht
  intro n hn
  exact mem_Icc.mpr ⟨(mem_Ioo.mp hn).1,(mem_Ioo.mp hn).2.le⟩

lemma W_small (A : ℝ) : ∀ᶠ H : ℕ in atTop, ((baseW H ^ 3 : ℕ) : ℝ) ≤ saved H A := by
  filter_upwards [eventually_ge_atTop 4, eventually_log_power A (1/2) (by norm_num)] with H hH hL
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hp : (0 : ℝ) < H := zero_lt_one.trans_le h1
  have hl := logN_pos hH
  have h3 : ((baseW H ^ 3 : ℕ) : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ)/2) := by
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _).trans ?_
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have h4 : logN H ^ A ≤ (H : ℝ) ^ ((1 : ℝ)/2) := by
    have := Real.rpow_pos_of_pos hl A
    linarith
  refine (le_div_iff₀ (Real.rpow_pos_of_pos hl A)).mpr ?_
  refine (mul_le_mul h3 h4 (Real.rpow_pos_of_pos hl A).le (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp, show (1:ℝ)/2+1/2 = 1 by norm_num,Real.rpow_one]

def Good (H : ℕ) (P : ℝ) (n : ℕ) : Prop :=
  baseW H ^ 3 < n ∧ smoothPart (thick H) n ≤ baseW H ∧
    NoSquare (thick H) n ∧ (tauK 2 n : ℝ) ≤ logN H ^ P

set_option maxHeartbeats 600000 in
lemma good_complement (A : ℝ) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, (((Ioo 0 H).filter (fun n => ¬ Good H (A+4) n)).card : ℝ) ≤
      4 * saved H A := by
  filter_upwards [eventually_ge_atTop 4,logN_large 2,W_small A,
    smooth_tail 100 A (by norm_num) hA, floor_exp_large (3/4) A (by norm_num) hA.le]
    with H hH hL hw ht hz
  let s := Ioo 0 H
  let S₁ := Icc 1 (baseW H ^ 3)
  let S₂ := s.filter fun n => baseW H < smoothPart (thick H) n
  let S₃ := s.filter fun n => ¬ NoSquare (thick H) n
  let S₄ := s.filter fun n => logN H ^ (A+4) < (tauK 2 n : ℝ)
  have hsub : s.filter (fun n => ¬ Good H (A+4) n) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    by_cases h₁ : baseW H ^ 3 < n
    · by_cases h₂ : smoothPart (thick H) n ≤ baseW H
      · by_cases h₃ : NoSquare (thick H) n
        · exact mem_union_right _ (mem_filter.mpr ⟨hn,lt_of_not_ge fun h => hb ⟨h₁,h₂,h₃,h⟩⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,h₃⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hn,lt_of_not_ge h₂⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_Icc.mpr ⟨(mem_Ioo.mp hn).1,le_of_not_gt h₁⟩)))
  have h₁ : (S₁.card : ℝ) ≤ saved H A := by
    rwa [show S₁.card = baseW H ^ 3 by rw [Nat.card_Icc, Nat.add_sub_cancel]]
  have h₂ : (S₂.card : ℝ) ≤ saved H A := ht _ le_rfl
  have hl := logN_pos hH
  have h₃ : (S₃.card : ℝ) ≤ saved H A :=
    (square_tail (show 1 ≤ thick H from Real.one_le_exp (by positivity)) H).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hl A) hz)
  have h₄ : (S₄.card : ℝ) ≤ saved H A := by
    simpa only [Nat.cast_ofNat,show (2 : ℝ)*2 = 4 by norm_num] using
      large_tau_card hH hL (show 1 ≤ 2 by decide) A
  have hc : (s.filter (fun n => ¬ Good H (A+4) n)).card ≤ S₁.card + S₂.card + S₃.card + S₄.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at hr
  exact hr.trans (by linarith)

end ReflectedWindow

/- The scalar parity weight is the one-coordinate active form with unit
coefficient at the empty product. The pool tests are insensitive to rough factors. -/
namespace ReflectedWindow

variable {H k n K : ℕ} {ρ z : ℝ} {J J' : Finset ℕ}

def Stable (z : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ m r : ℕ, 0 < m → Rough z m → (P (m*r) ↔ P r)

abbrev thin (ρ : ℝ) (H : ℕ) := Real.exp (logN H ^ (1/2 - ρ/16))

lemma thin_le_thick (hH : 4 ≤ H) (hρ : 0 < ρ) : thin ρ H ≤ thick H :=
  Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (one_lt_log_of_four_le hH).le
    (by linarith))

lemma rough_primes (hz : 0 ≤ z) (hn : 0 < n) :
    Rough z n ↔ ∀ p ∈ n.primeFactors, ⌊z⌋₊ < p := by
  constructor
  · intro hr p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    apply (Nat.floor_lt hz).mpr
    rcases hr with he|h
    · exact (hp'.not_dvd_one (he ▸ hd)).elim
    · exact h.trans_le (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp'.two_le hd))
  · intro h
    by_cases he : n = 1
    · exact Or.inl he
    · exact Or.inr ((Nat.floor_lt hz).mp
        (h n.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he,Nat.minFac_dvd _,hn.ne'⟩)))

lemma stable_exclusion (K : ℕ) (hH : 16 ≤ H) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hz : thin ρ H ≤ z) : Stable z (fun n => ¬ typBlock ρ K H n) := by
  intro m r hm hmr
  rw [mul_comm]
  have h0 : 0 ≤ z := (Real.exp_pos _).le.trans hz
  refine not_congr (ChowlaLiouvilleTop.typ_smooth_rough_iff (k := K) (H := H)
    (ε := ρ) (s := r) (z := ⌊z⌋₊) ?_ ⟨hm,(rough_primes h0 hm).mp hmr⟩)
  intro j hj p hp
  have hb := (ChowlaPoolTypeI.poolH_mem_bounds hρ hρ1 hH hj hp).2.2.2
  apply Nat.le_floor
  exact (hb.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
    (one_lt_log_of_four_le (by omega : 4 ≤ H)).le (show 1/2-ρ/8 ≤ 1/2-ρ/16 by linarith)))).trans hz

lemma parity_tau (b : Bool) (n : ℕ) : |parity b n| ≤ (tauK 1 n : ℝ) := by
  by_cases h : n = 0
  · subst n
    cases b <;> simp [parity,tauK_apply_zero]
  exact (parity_abs _ _).trans (one_le_tau le_rfl (Nat.pos_of_ne_zero h))

def deltaOne (d : ℕ) : ℝ := if d = 1 then 1 else 0

lemma deltaOne_abs (d : ℕ) : |deltaOne d| ≤ (tauK 0 d : ℝ) := by
  rw [tauK_zero,deltaOne]
  split <;> simp

lemma frozen_parity (b : Bool) (hn : 0 < n) (hp : patBlock ρ H J n)
    (hj : J' ⊆ J) (hc : J'.card = K) :
    frozen b ρ H K J' J' deltaOne n = parity b n := by
  have he : B_hit ρ H J' n = J' :=
    filter_true_of_mem (fun j h => hitBlock_of_patBlock hp (hj h))
  have hpk : picked ρ H K J' J' n := by
    unfold picked
    rw [he]
    exact eq_of_subset_of_card_le (smallestK_subset _ _)
      (by rw [smallestK_card _ _ hc.ge,hc])
  rw [frozen, sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hn.ne')]
  · simp [hpk,deltaOne]
  · exact fun d _ hd => by simp [deltaOne,hd]

lemma parity_second (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (P A : ℝ) (hP : 0 < P) (hA : 0 < A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H ≥ H₀, Even H → ∀ b : Bool, SecondBound K H ρ P A C (parity b) := by
  obtain ⟨K,hK,C,hC,H₀,h₀,h⟩ := frozen_forms 0 ρ hρ0 hρ1 P A hP hA
  refine ⟨K,hK,C,hC,H₀,h₀,?_⟩
  intro H hH hev b X hx L B z W J hj β hβ
  have hh := h H hH hev
  dsimp only at hh
  rw [Nat.zero_add,one_mul] at hh
  obtain ⟨J',hs,hc,hf⟩ := hh J hj β hβ
  have hmem : J' ∈ J'.powersetCard K := mem_powersetCard.mpr ⟨Subset.rfl,hc⟩
  refine le_trans (le_of_eq ?_) (hf J' hmem b deltaOne deltaOne_abs X hx)
  apply congrArg abs
  refine sum_congr rfl fun m _ => sum_congr rfl fun r hr => ?_
  obtain ⟨_,hlt,hp⟩ := mem_filter.mp hr
  rw [frozen_parity b (Nat.sub_pos_of_lt (hlt.trans_le hx)) hp hs hc]

lemma coeff_single (B : Fin 1 → Finset ℕ) (n : ℕ) :
    coeff B n = atom (B 0) n := by
  have hv (m : Fin 1 → ℕ) : valT m = m 0 := by simp [valT]
  have hs (m : Fin 1 → ℕ) : signT m = (ArithmeticFunction.moebius (m 0) : ℝ) := by
    simp [signT]
  have he : fibre B n = if n ∈ B 0 then {fun _ => n} else ∅ := by
    ext m
    rw [mem_fibre,mem_choices,hv]
    have hh : (∀ i, m i ∈ B i) ↔ m 0 ∈ B 0 := by simp
    rw [hh]
    split
    · rename_i hn
      rw [mem_singleton]
      exact ⟨fun h => funext fun i => (congrArg m (Subsingleton.elim i 0)).trans h.2,
        fun h => by rw [h]; exact ⟨hn,rfl⟩⟩
    · rename_i hn
      simp
      exact fun h he => hn (he ▸ h)
  rw [coeff,he,atom]
  split <;> simp [hs]

end ReflectedWindow
