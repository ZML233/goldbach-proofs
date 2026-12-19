import QuarterBudget12
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuarterFifth.Dyadic11
open Real Filter Finset Mass12
open scoped Classical
noncomputable section
def level12 (N : ℕ) := ⌊(N:ℝ)^(2499/5000:ℝ)⌋₊
def base12 (N : ℕ) := ⌈(N:ℝ)^(3/50:ℝ)⌉₊
def cut12 (N : ℕ) := ⌈Real.log N ^ 30⌉₊

theorem parameters12 :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 1 ≤ Real.log N ∧ 2 ≤ base12 N ∧
      N^3 ≤ base12 N ^ 50 ∧ (base12 N - 1)^50 ≤ N^3 ∧
      0 < cut12 N ∧ cut12 N ≤ level12 N ∧ level12 N ≤ N ∧
      cut12 N ^ 6 ≤ base12 N ∧ 2*(level12 N*cut12 N)^2 ≤ N := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := (isLittleO_log_rpow_rpow_atTop (30:ℝ)
    (by norm_num : (0:ℝ) < 1/5000)).def (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [ht.eventually he, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop 1), eventually_ge_atTop 2] with N h hl hn
  change 1 ≤ Real.log N at hl
  have hx : (1:ℝ) < N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hL : 0 < Real.log N := by linarith
  have h30 : 1 ≤ Real.log N ^ 30 := one_le_pow₀ hl
  change ‖Real.log N ^ (30:ℝ)‖ ≤ 1/4 * ‖(N:ℝ)^(1/5000:ℝ)‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (30:ℝ) = ↑(30:ℕ) by norm_num, Real.rpow_natCast] at h
  have hc : (cut12 N : ℝ) ≤ (N:ℝ)^(1/5000:ℝ)/2 := by
    unfold cut12
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log N ^ 30)]
  have hcr : (cut12 N : ℝ) ≤ (N:ℝ)^(1/5000:ℝ) := by linarith
  have hq : (level12 N : ℝ) ≤ (N:ℝ)^(2499/5000:ℝ) := Nat.floor_le (by positivity)
  have hb : (N:ℝ)^(3/50:ℝ) ≤ base12 N := Nat.le_ceil _
  have hb2 : 2 ≤ base12 N := by
    have hy := (Real.one_lt_rpow hx (by norm_num : (0:ℝ) < 3/50)).trans_le hb
    exact_mod_cast hy
  have hid : ((N:ℝ)^(3/50:ℝ))^50 = (N:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast hp.le, show (3/50:ℝ)*↑(50:ℕ) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  refine ⟨by omega,hl,hb2,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hid.symm.trans_le (pow_le_pow_left₀ (by positivity) hb 50)
  · have hh : ((base12 N-1 : ℕ) : ℝ) ≤ (N:ℝ)^(3/50:ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      unfold base12
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^(3/50:ℝ))]
    exact_mod_cast (pow_le_pow_left₀ (by positivity) hh 50).trans_eq hid
  · have hpos := h30.trans (Nat.le_ceil _)
    exact_mod_cast hpos
  · exact Nat.le_floor (hcr.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)))
  · exact_mod_cast hq.trans ((Real.rpow_le_rpow_of_exponent_le hx.le
      (by norm_num : (2499/5000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  · have h6 := pow_le_pow_left₀ (by positivity) hcr 6
    rw [← Real.rpow_mul_natCast hp.le] at h6
    exact_mod_cast h6.trans ((Real.rpow_le_rpow_of_exponent_le hx.le
      (by norm_num : (1/5000:ℝ)*↑(6:ℕ) ≤ 3/50)).trans hb)
  · have hh := mul_le_mul hq hc (by positivity) (by positivity)
    rw [← mul_div_assoc, ← Real.rpow_add hp] at hh
    have hh2 := pow_le_pow_left₀ (by positivity) hh 2
    rw [div_pow, ← Real.rpow_mul_natCast hp.le,
      show ((2499/5000:ℝ)+1/5000)*↑(2:ℕ) = 1 by norm_num,Real.rpow_one] at hh2
    exact_mod_cast (show (2:ℝ)*((level12 N:ℝ)*cut12 N)^2 ≤ N by linarith)

def canonical12 (N X : ℕ) :=
  coeff12 N X (base12 N) (Icc 1 N ×ˢ Icc 1 N)

theorem canonical_eq12 {N X : ℕ} (hn : 0 < N) (hb : 0 < base12 N)
    (hm : (base12 N-1)^50 ≤ N^3) :
    canonical12 N X = coeff12 N X (base12 N) (domain12 (shells12 N (base12 N))) := by
  funext n
  unfold canonical12 coeff12
  simp_rw [sum_filter]
  apply sum_congr_of_eq_on_inter
  · intro z _ hz
    have he : multiplicity12 N X (base12 N) z.1 z.2 = 0 := by
      by_contra h
      exact hz (all12 hn hb hm h)
    simp [he]
  · intro z _ hz
    have he : multiplicity12 N X (base12 N) z.1 z.2 = 0 := by
      by_contra h
      obtain ⟨_,_,_,_,ha⟩ := active12 h
      have h1 := ha.1
      have h2 := ha.2.1
      have hp : 0 < z.1*z.2 := by omega
      have hs : 0 < z.1 := Nat.pos_of_ne_zero (fun e => by simp [e] at hp)
      have hv : 0 < z.2 := Nat.pos_of_ne_zero (fun e => by simp [e] at hp)
      have hu : z.1*z.2 ≤ N := by omega
      exact hz (mem_product.mpr ⟨mem_Icc.mpr ⟨hs,(Nat.le_mul_of_pos_right _ hv).trans hu⟩,
        mem_Icc.mpr ⟨hv,(Nat.le_mul_of_pos_left _ hs).trans hu⟩⟩)
    simp [he]

  · intros; rfl
def error12 (N X : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ q ∈ T, |massAP12 N (canonical12 N X) (N : ZMod q) -
        invPhi q * total N (canonical12 N X)|

theorem grhBV12 (hg : Goldbach.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ (X : ℕ) (T : Finset ℕ),
      T ⊆ Icc 1 (level12 N) → (∀ q ∈ T, N.Coprime q) →
      error12 N X T ≤ K*N / Real.log N^25 := by
  obtain ⟨K,hk,h⟩ := finiteBV12 hg
  refine ⟨K,hk,?_⟩
  filter_upwards [parameters12] with N hp
  obtain ⟨hn,hl,hb,hB,hm,hr,hq,hq',hbr,hqr⟩ := hp
  intro X T ht hc
  unfold error12
  rw [canonical_eq12 hn (by omega) hm]
  refine (h N X (base12 N) (level12 N) (cut12 N) T hn hl hb hB hm hr hq hq' hbr hqr ht hc).trans ?_
  have hp : 0 < Real.log N := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = K*N * Real.log N^30 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

theorem grhSaving12 (hg : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (X : ℕ) (T : Finset ℕ),
      T ⊆ Icc 1 (level12 N) → (∀ q ∈ T, N.Coprime q) →
      error12 N X T ≤ ε*N / Real.log N^24 := by
  obtain ⟨K,hK,h⟩ := grhBV12 hg
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,(Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop (K/ε))] with N hn hl
  intro X T hs hc
  have he : K/ε ≤ Real.log N := hl
  have hp := (div_pos hK hε).trans_le he
  refine (hn X T hs hc).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (Real.log N*ε)*N * Real.log N^24 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hε).mp he) (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms parameters12
#print axioms canonical_eq12
#print axioms grhBV12
#print axioms grhSaving12
end
end QuarterFifth.Dyadic11
