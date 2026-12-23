import Conjectures.TriangleLogSaving.Pf17.Differences
import Conjectures.TriangleLogSaving.Pf17.Masks

-- VDSpec
noncomputable section
namespace PF
open Filter

def powCost (X : ℕ) : ℝ := (1:ℝ)/(48 * (Real.log X)^1050)

def Capacity (X a b : ℕ) : Prop :=
  1100 ≤ a ∧ a ≤ b ∧
  (2 * (Real.log X)^2)^(a+b) ≤ (X:ℝ) ∧
  (2 * (Real.log X)^2)^a ≤ Real.sqrt (X:ℝ) ∧
  ∀ s : ℕ, ((s:ℝ)-1)*b ≤ (96/100:ℝ)*Real.log X / (2*Real.log 2) →
    (2:ℝ)^s ≤ (Real.log X)^(99/100:ℝ)

def VDReady (X : ℕ) (D : Finset ℕ) : Prop :=
  ∃ (P : Finset ℕ) (H s : ℕ), 1 ≤ H ∧ modP P ∣ H ∧ Blocks X H P s D ∧
    (∀ p ∈ P, 2 * 2^s < p) ∧
    (1/(H:ℝ) + (modP P:ℝ) / X +
     ∏ p ∈ P, ((s:ℝ)/p + 14 * ((2 * 2^s : ℕ) : ℝ)/Real.sqrt p)) ≤
        powCost X ^ (2^s : ℕ)

end PF
end

-- VDBlocks
noncomputable section
namespace PF
open Real

private lemma vd_block_size {X : ℕ} {D : Finset ℕ}
    (hp : ∀ p ∈ D, (p:ℝ) ≤ 2*(log X)^2) :
    (modP D:ℝ) ≤ (2*(log X)^2)^D.card := by
  rw [modP, Nat.cast_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) hp

private lemma vd_capacity_mul {X a b : ℕ} {P A : Finset ℕ}
    (hX : 4 ≤ log X) (h : Capacity X a b) (hP : P.card = a) (hA : A.card ≤ b)
    (hp : ∀ p ∈ P, (p:ℝ) ≤ 2*(log X)^2) (hq : ∀ q ∈ A, (q:ℝ) ≤ 2*(log X)^2) :
    modP P * modP A ≤ X := by
  have hm : 1 ≤ 2*(log X)^2 := by nlinarith
  have hh := mul_le_mul (vd_block_size hp) (vd_block_size hq)
    (Nat.cast_nonneg _) (show 0 ≤ (2*(log X)^2)^P.card by positivity)
  rw [← pow_add, hP] at hh
  have hr := (hh.trans (pow_le_pow_right₀ hm (Nat.add_le_add_left hA a))).trans h.2.2.1
  exact_mod_cast hr

private lemma vd_blocks_aux {X a b : ℕ} {P D : Finset ℕ}
    (hX : 4 ≤ log X) (h : Capacity X a b) (hP : P.card = a)
    (hPD : P ⊆ D) (hp : ∀ p ∈ D, (p:ℝ) ≤ 2*(log X)^2) :
    ∃ s : ℕ, (s-1)*b ≤ D.card ∧ Blocks X (modP P) P s D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    have hpp : ∀ p ∈ P, (p:ℝ) ≤ 2*(log X)^2 := fun p h₁ => hp p (hPD h₁)
    by_cases hc : (D \ P).card ≤ b
    · refine ⟨1, by simp, ?_⟩
      rw [Blocks]
      exact ⟨D \ P, P, Finset.sdiff_disjoint, (Finset.sdiff_union_of_subset hPD).symm,
        vd_capacity_mul hX h hP hc hpp (fun p h₁ => hp p (Finset.mem_sdiff.mp h₁).1),
        by rw [Blocks]⟩
    · obtain ⟨A,hA,ha⟩ := Finset.exists_subset_card_eq (le_of_not_ge hc)
      have had : A ⊆ D := hA.trans Finset.sdiff_subset
      have hab : A.Nonempty := by
        have hb : 0 < b := lt_of_lt_of_le (lt_of_lt_of_le (by decide) h.1) h.2.1
        exact Finset.card_pos.mp (ha.symm ▸ hb)
      have hPB : P ⊆ D \ A := by
        intro p hpP
        exact Finset.mem_sdiff.mpr ⟨hPD hpP, fun hpA => (Finset.mem_sdiff.mp (hA hpA)).2 hpP⟩
      obtain ⟨s,hs,hB⟩ := ih (D \ A) (Finset.sdiff_ssubset had hab) hPB
        (fun p h₁ => hp p (Finset.mem_sdiff.mp h₁).1)
      refine ⟨s+1, ?_, ?_⟩
      · have hsize := Finset.card_sdiff_add_card_eq_card had
        rw [ha] at hsize
        rw [Nat.add_sub_cancel, ← hsize]
        calc
          s * b ≤ (s-1+1)*b := Nat.mul_le_mul_right b (by omega)
          _ = (s-1)*b + b := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ _ := Nat.add_le_add_right hs b
      · rw [Blocks]
        exact ⟨A, D \ A, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset had).symm,
          vd_capacity_mul hX h hP ha.le hpp (fun p h₁ => hp p (had h₁)), hB⟩

theorem vd_blocks {X a b : ℕ} {D : Finset ℕ} (hX : 4 ≤ Real.log X)
    (h : Capacity X a b) (hp : ∀ p ∈ D, p.Prime ∧ (Real.log X)^2 < (p:ℝ) ∧
      (p:ℝ) ≤ 2*(Real.log X)^2) (hc : a < D.card) :
    ∃ P : Finset ℕ, P ⊆ D ∧ P.card = a ∧ ∃ s : ℕ, (s-1)*b ≤ D.card ∧
      Blocks X (modP P) P s D := by
  obtain ⟨P,hP,ha⟩ := Finset.exists_subset_card_eq hc.le
  exact ⟨P,hP,ha, vd_blocks_aux hX h ha hP (fun p hpD => (hp p hpD).2.2)⟩

end PF
end

-- VDCapacity
namespace PF
open Filter Real

private theorem vd_floor {L J : ℝ} (hL : 0 < L) (hJ : 0 < J)
    (hsmall : J ≤ (1/1000000:ℝ) * L) :
    ∃ a : ℕ, 1100 ≤ a ∧ L/201 ≤ (a:ℝ)*J ∧ (a:ℝ)*J ≤ L/200 := by
  let a := ⌊(L/200)/J⌋₊
  have h₁ : (a:ℝ)*J ≤ L/200 := (le_div_iff₀ hJ).mp (Nat.floor_le (by positivity))
  have h₂ : L/200 < ((a:ℝ)+1)*J := (div_lt_iff₀ hJ).mp (Nat.lt_floor_add_one _)
  refine ⟨a, ?_, by linarith, h₁⟩
  apply Nat.le_floor
  rw [le_div_iff₀ hJ]
  norm_num
  linarith

private theorem vd_height {L : ℝ} (hL : 0 < L) (hlog : log 2 ≤ log L/1000)
    {b : ℕ} (hb : 0 < (b:ℝ)) (hfit : 98*(L/201) ≤ (b:ℝ)*log L)
    (s : ℕ) (hs : ((s:ℝ)-1)*b ≤ (96/100:ℝ)*L/(2*log 2)) :
    (2:ℝ)^s ≤ L^(99/100:ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [pow_le_iff_le_log (by norm_num) (by positivity), log_rpow hL]
  rw [le_div_iff₀ (by positivity)] at hs
  apply le_of_mul_le_mul_right _ hb
  linarith only [hL, hfit, hs, mul_le_mul_of_nonneg_left hlog hb.le]

/-- Choosing the second block to have exactly 98 times the size of the first
leaves only one rounding error and controls the total length of all blocks. -/
theorem vd_capacity :
    ∀ᶠ X : ℕ in Filter.atTop, ∃ a b : ℕ, Capacity X a b ∧
      (Real.log X)/300 ≤ (a:ℝ) * Real.log (Real.log X) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,
    ht.eventually (isLittleO_log_id_atTop.def (show (0:ℝ) < 1/1000000 by norm_num)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1000)] with X hX hs hJ
  change 1000 ≤ log (log X) at hJ
  have hX' : (1:ℝ) < X := by exact_mod_cast hX
  have hL := log_pos hX'
  have hj : 0 < log (log X) := by linarith
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hj, abs_of_pos hL] at hs
  obtain ⟨a, ha, hlo, hhi⟩ := vd_floor hL hj hs
  have hlog : log 2 ≤ log (log X)/1000 := by linarith [log_two_lt_d9]
  have hp : (a:ℝ)*log (2*(log X)^2) ≤ log X/99 := by
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
    linarith only [hL, hhi, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a)]
  have hx : (0:ℝ) < X := by linarith
  refine ⟨a, 98*a, ⟨ha, by omega, ?_, ?_, ?_⟩, by linarith only [hL, hlo]⟩
  · rw [pow_le_iff_le_log (by positivity) hx, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hp]
  · rw [pow_le_iff_le_log (by positivity) (by positivity), log_sqrt hx.le]
    linarith only [hL, hp]
  · apply vd_height hL hlog
    · exact_mod_cast (show 0 < 98*a by omega)
    · rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hlo]

end PF

-- VDSmall
noncomputable section
namespace PF
open Filter

private lemma small_vd_log :
    ∀ᶠ X : ℕ in atTop, 144 * (Real.log X)^1050 ≤ Real.sqrt (X:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((1050:ℕ):ℝ)
    (show (0:ℝ) < 1/2 by norm_num)).def (show (0:ℝ) < 1/144 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hX
  linarith only [hX]

private lemma small_vd_prod {L : ℝ} {D : Finset ℕ}
    (hl : 28 ≤ L) (hL : (28:ℝ)^1100 * 144 ≤ L) (hD : 1100 ≤ D.card)
    (hp : ∀ p ∈ D, L^2 < (p:ℝ)) :
    (∏ p ∈ D, (28:ℝ)/Real.sqrt (p:ℝ)) ≤ 1 / (144 * L^1050) := by
  have h₁ : 1 ≤ L := le_trans (by norm_num) hl
  have h₀ := zero_lt_one.trans_le h₁
  have hc : (28:ℝ)^1100 * 144 ≤ L^50 :=
    hL.trans (le_self_pow₀ h₁ (by decide))
  calc
    _ ≤ ∏ _p ∈ D, (28:ℝ)/L :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        fun p h => div_le_div_of_nonneg_left (by norm_num) h₀
          (Real.le_sqrt_of_sq_le (hp p h).le)
    _ = (28/L)^D.card := Finset.prod_const _
    _ ≤ (28/L)^1100 := pow_le_pow_of_le_one (by positivity) ((div_le_one h₀).mpr hl) hD
    _ ≤ _ := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hc (pow_nonneg h₀.le 1050)).trans_eq
        (pow_add L 50 1050).symm

private lemma small_vd_combine {a b c L : ℝ} (hL : 0 < L)
    (ha : a ≤ 1/(144*L^1050)) (hb : b ≤ 1/(144*L^1050)) (hc : c ≤ 1/(144*L^1050)) :
    a + b + c ≤ 1/(48*L^1050) := by
  apply (add_le_add (add_le_add ha hb) hc).trans_eq
  field_simp
  ring

theorem vd_small : ∀ᶠ X : ℕ in Filter.atTop, ∀ (D : Finset ℕ),
    (∀ p ∈ D, p.Prime ∧ (Real.log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(Real.log X)^2) →
    1100 ≤ D.card → (modP D:ℝ) ≤ Real.sqrt (X:ℝ) → VDReady X D := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, small_vd_log, ht.eventually (eventually_ge_atTop 28),
    ht.eventually (eventually_ge_atTop ((28:ℝ)^1100 * 144))] with X hX hs hl hL
  intro D hD hc hm
  have hpos : 0 < modP D := Finset.prod_pos fun p h => (hD p h).1.pos
  have hH : X ≤ modP D * X := Nat.le_mul_of_pos_left _ hpos
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h₀ : 0 < Real.log X := lt_of_lt_of_le (by norm_num) hl
  refine ⟨D,modP D * X,0,hX.trans hH,dvd_mul_right _ _,by rw [Blocks],?_,?_⟩
  · intro p hp
    rw [pow_zero, mul_one]
    have hle : (2:ℝ) < (Real.log X)^2 :=
      lt_of_lt_of_le (by norm_num : (2:ℝ) < 28^2) (pow_le_pow_left₀ (by norm_num) hl _)
    exact_mod_cast hle.trans (hD p hp).2.1
  · simp only [pow_zero, pow_one, Nat.cast_zero, Nat.cast_ofNat, zero_div, zero_add, mul_one]
    apply small_vd_combine h₀
    · refine div_le_div_of_nonneg_left zero_le_one (by positivity) (hs.trans ?_)
      exact (Real.sqrt_le_self_iff.mpr (Or.inr hx)).trans (Nat.cast_le.mpr hH)
    · calc
        _ ≤ Real.sqrt (X:ℝ)/X := div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)
        _ = 1/Real.sqrt (X:ℝ) := Real.sqrt_div_self'
        _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity) hs
    · simp only [show (14:ℝ) * 2 = 28 by norm_num]
      exact small_vd_prod hl hL hc (fun p hp => (hD p hp).2.1)

end PF
end

-- VDScalar
noncomputable section
namespace PF
open Filter Real

private lemma vd_scalar_asymp : ∀ᶠ L : ℝ in atTop,
    2 ≤ L ∧ 5600 ≤ log L ∧ 66000000 * log L ≤ L ^ (1/100 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually
    (eventually_ge_atTop 5600),
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).bound
      (by norm_num : (0 : ℝ) < 1/66000000)] with L hL hl ho
  refine ⟨hL, hl, ?_⟩
  have hpos : 0 < L := by linarith
  have hl' : 0 ≤ log L := by linarith
  change ‖log L‖ ≤ 1/66000000 * ‖L ^ (1/100 : ℝ)‖ at ho
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl',
    abs_of_pos (Real.rpow_pos_of_pos hpos _)] at ho
  linarith only [ho]

private lemma vd_scalar_small {L : ℝ} (hL : 2 ≤ L) {s p : ℕ}
    (hs : (2:ℝ)^s ≤ L^(99/100:ℝ)) (hp : L^2 < (p:ℝ)) : 2 * 2^s < p := by
  have hpow : L^(99/100:ℝ) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L by linarith)
      (by norm_num : (99/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one L)
  have ht : (2:ℝ) * 2^s < p := calc
    _ ≤ L * L := mul_le_mul hL (hs.trans hpow) (by positivity) (by linarith)
    _ < p := by rwa [← sq]
  exact_mod_cast ht

private lemma vd_scalar_local {L : ℝ} (hL : 2 ≤ L) (hl : 5600 ≤ log L)
    {s p : ℕ} (hs : (2:ℝ)^s ≤ L^(99/100:ℝ)) (hp : L^2 < (p:ℝ)) :
    (s:ℝ)/p + 14 * ((2 * 2^s : ℕ) : ℝ)/Real.sqrt p ≤ exp (-(log L)/200) := by
  have hpos : 0 < L := by linarith
  have hsp : (s:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  have hsq : L ≤ (p:ℝ) := by nlinarith only [hp, hL]
  push_cast
  calc
    _ ≤ (2:ℝ)^s / L + 14 * (2 * 2^s) / L := add_le_add
        (div_le_div₀ (by positivity) hsp hpos hsq)
        (div_le_div_of_nonneg_left (by positivity) hpos (Real.le_sqrt_of_sq_le hp.le))
    _ = 29 * (2:ℝ)^s / L := by ring
    _ ≤ 29 * L^(99/100:ℝ) / L := by gcongr
    _ ≤ _ := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [log_div (by positivity) hpos.ne', log_mul (by norm_num) (by positivity),
        log_rpow hpos]
      linarith only [hl, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 29)]

private lemma vd_scalar_mod {P : Finset ℕ} {L : ℝ} (hL : 2 ≤ L)
    (hp : ∀ p ∈ P, L^2 < (p:ℝ)) (hc : L/300 ≤ (P.card:ℝ) * log L) :
    1/(modP P:ℝ) ≤ exp (-L/60000) := by
  have hpos : 0 < L := by linarith
  have hmod : L^P.card ≤ (modP P:ℝ) := by
    unfold modP
    rw [Nat.cast_prod, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hpos.le) (fun p h => by nlinarith only [hp p h, hL])
  calc
    _ ≤ 1/L^P.card := div_le_div_of_nonneg_left zero_le_one (by positivity) hmod
    _ ≤ _ := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [one_div, log_inv, log_pow]
      linarith only [hc, hpos]

private lemma vd_scalar_mod_div {X M : ℝ} (hx : 0 < X) (hL : 2 ≤ log X)
    (hm : M ≤ Real.sqrt X) : M/X ≤ exp (-(log X)/60000) := by
  calc
    _ ≤ Real.sqrt X / X := div_le_div_of_nonneg_right hm hx.le
    _ ≤ _ := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [log_div (by positivity) hx.ne', log_sqrt hx.le]
      linarith only [hL]

private lemma vd_scalar_prod {L : ℝ} (hL : 2 ≤ L) (hl : 5600 ≤ log L)
    {P : Finset ℕ} {s : ℕ} (hs : (2:ℝ)^s ≤ L^(99/100:ℝ))
    (hp : ∀ p ∈ P, L^2 < (p:ℝ)) (hc : L/300 ≤ (P.card:ℝ) * log L) :
    (∏ p ∈ P, ((s:ℝ)/p + 14 * ((2 * 2^s : ℕ) : ℝ)/Real.sqrt p)) ≤ exp (-L/60000) := by
  calc
    _ ≤ ∏ _p ∈ P, exp (-(log L)/200) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun p h => vd_scalar_local hL hl hs (hp p h))
    _ ≤ _ := by
      rw [Finset.prod_const, ← Real.exp_nat_mul, Real.exp_le_exp]
      linarith only [hc]

private lemma vd_scalar_budget {L : ℝ} (hL : 2 ≤ L) (hl : 5600 ≤ log L)
    (ho : 66000000 * log L ≤ L ^ (1/100 : ℝ))
    {s : ℕ} (hs : (2:ℝ)^s ≤ L^(99/100:ℝ)) :
    log 3 + (2:ℝ)^s * (log 48 + 1050 * log L) ≤ L/60000 := by
  have hpos : 0 < L := by linarith
  have hpow : (2:ℝ)^s * (66000000 * log L) ≤ L := calc
    _ ≤ L^(99/100:ℝ) * L^(1/100:ℝ) :=
      mul_le_mul hs ho (by linarith only [hl]) (by positivity)
    _ = L := by rw [← Real.rpow_add hpos, show (99/100:ℝ) + 1/100 = 1 by norm_num, Real.rpow_one]
  have h48 : log 48 + 1050 * log L + 2 ≤ 1100 * log L := by
    linarith only [hl, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)]
  linarith only [hpow, mul_le_mul_of_nonneg_left h48 (by positivity : (0:ℝ) ≤ 2^s),
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

private lemma vd_scalar_cost {X s : ℕ} (hL : 2 ≤ log X) (hl : 5600 ≤ log (log X))
    (ho : 66000000 * log (log X) ≤ (log X) ^ (1/100 : ℝ))
    (hs : (2:ℝ)^s ≤ (log X)^(99/100:ℝ)) :
    3 * exp (-(log X)/60000) ≤ powCost X ^ (2^s : ℕ) := by
  have hpos : 0 < log X := by linarith
  unfold powCost
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_exp, log_pow,
    one_div, log_inv, log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith only [vd_scalar_budget hL hl ho hs]

theorem vd_large : ∀ᶠ X : ℕ in Filter.atTop, ∀ (P : Finset ℕ) (s : ℕ),
    (∀ p ∈ P, p.Prime ∧ (Real.log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(Real.log X)^2) →
    (Real.log X)/300 ≤ (P.card:ℝ)*Real.log (Real.log X) →
    (modP P:ℝ) ≤ Real.sqrt (X:ℝ) →
    (2:ℝ)^s ≤ (Real.log X)^(99/100:ℝ) →
    (∀ p ∈ P, 2 * 2^s < p) ∧
      (1/(modP P:ℝ) + (modP P:ℝ) / X +
        ∏ p ∈ P, ((s:ℝ)/p + 14 * ((2 * 2^s : ℕ) : ℝ)/Real.sqrt p)) ≤
        powCost X ^ (2^s : ℕ) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    vd_scalar_asymp, eventually_gt_atTop 0] with X h hX
  obtain ⟨hL, hl, ho⟩ := h
  intro P s hp hc hm hs
  have hsize (p : ℕ) (h : p ∈ P) : (log X)^2 < (p:ℝ) := (hp p h).2.1
  refine ⟨fun p h => vd_scalar_small hL hs (hsize p h), ?_⟩
  apply le_trans _ (vd_scalar_cost hL hl ho hs)
  have h₁ := vd_scalar_mod hL hsize hc
  have h₂ := vd_scalar_mod_div (by positivity) hL hm
  have h₃ := vd_scalar_prod hL hl hs hsize hc
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by simp only [Function.comp_apply]; ring)

end PF
end

-- VDReady
namespace PF
open Filter

/-- If all moduli fit the small block, keep them. Otherwise retain a block of
size a and bound the number of differencing stages by the remaining capacity. -/
theorem vd_ready :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ D : Finset ℕ,
      (∀ p ∈ D, p.Prime ∧ (Real.log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(Real.log X)^2) →
      1100 ≤ D.card →
      (D.card : ℝ) ≤ (96/100:ℝ)*Real.log X / (2*Real.log 2) → VDReady X D := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [vd_small, vd_large, vd_capacity, ht.eventually (eventually_ge_atTop 4)]
    with X hsmall hlarge hcap hlog
  obtain ⟨a,b,hc,ha⟩ := hcap
  intro D hp hD hmax
  have hmod (P : Finset ℕ) (hsub : P ⊆ D) (hcard : P.card ≤ a) :
      (modP P:ℝ) ≤ Real.sqrt (X:ℝ) := by
    have hbase : 1 ≤ 2*(Real.log X)^2 := by nlinarith
    calc
      _ ≤ (2*(Real.log X)^2)^P.card := by
        rw [modP, Nat.cast_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
          (fun p h => (hp p (hsub h)).2.2)
      _ ≤ (2*(Real.log X)^2)^a := pow_le_pow_right₀ hbase hcard
      _ ≤ _ := hc.2.2.2.1
  by_cases hd : D.card ≤ a
  · exact hsmall D hp hD (hmod D (Finset.Subset.refl D) hd)
  obtain ⟨P,hsub,hcard,s,hs,hblocks⟩ := vd_blocks hlog hc hp (lt_of_not_ge hd)
  have hs' : (s:ℝ)-1 ≤ ((s-1:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show s ≤ s-1+1 by omega)
  have hst : ((s:ℝ)-1)*b ≤ (D.card:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg b)).trans ?_
    exact_mod_cast hs
  have hpow := hc.2.2.2.2 s (hst.trans hmax)
  have hpos : 0 < modP P := Finset.prod_pos fun p h => (hp p (hsub h)).1.pos
  refine ⟨P,modP P,s,hpos,dvd_refl _,hblocks,?_⟩
  exact hlarge P s (fun p h => hp p (hsub h)) (by rw [hcard]; exact ha)
    (hmod P hsub hcard.le) hpow

end PF

-- VDPair
noncomputable section
namespace PF
open scoped Classical symmDiff

private lemma pair_nonempty {p n b : ℕ} (hp : p.Prime) (V W : Finset ℕ) :
    (pairRoots n b V W p).Nonempty ↔
      p ∈ V ∪ W ∧ ¬ (p ∈ V ∩ W ∧ n % p = b % p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hmod : (n : ZMod p) = b ↔ n % p = b % p := by
    rw [← ZMod.val_natCast p n, ← ZMod.val_natCast p b, (ZMod.val_injective p).eq_iff]
  unfold pairRoots
  rw [Finset.symmDiff_nonempty]
  by_cases hv : p ∈ V <;> by_cases hw : p ∈ W <;> simp [hv, hw, hmod]

theorem pair_valid {T V W : Finset ℕ} {p n b : ℕ} (hp : p.Prime)
    (he : p ∈ effective T V W n b) :
    (pairRoots n b V W p).Nonempty ∧ (pairRoots n b V W p).card ≤ 2 := by
  refine ⟨(pair_nonempty hp V W).mpr (Finset.mem_filter.mp he).2, ?_⟩
  unfold pairRoots
  refine (Finset.card_le_card Finset.symmDiff_subset_union).trans
    ((Finset.card_union_le _ _).trans ?_)
  split_ifs <;> simp

private lemma pair_sign {n x : ℕ} (hx : x ≤ n) (p : ℕ) :
    (-1:ℝ)^(a p (n-x)) = signP p ((n:ZMod p) - x) := by
  rw [← Nat.cast_sub hx, signP, ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left, a]
  split_ifs <;> simp

private lemma pair_single {T V : Finset ℕ} {n x : ℕ} (hV : V ⊆ T) (hx : x ≤ n) :
    chi V (n-x) = ∏ p ∈ T,
      loc p (if p ∈ V then {(n:ZMod p)} else ∅) x := by
  calc
    _ = ∏ p ∈ V, (-1:ℝ)^a p (n-x) :=
      (Finset.prod_pow_eq_pow_sum V (fun p => a p (n-x)) (-1:ℝ)).symm
    _ = ∏ p ∈ T, (if p ∈ V then (-1:ℝ)^a p (n-x) else 1) := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hV]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ V
      · simpa [loc, hp] using pair_sign hx p
      · simp [hp, loc]

private def pair_in (n d x : ℕ) : Prop :=
  x ≤ n ∧ interval n (n-x) ∧ interval (n+d) (n-x)

private lemma pair_between {n d l r x : ℕ} (hl : pair_in n d l) (hr : pair_in n d r)
    (h₁ : l ≤ x) (h₂ : x ≤ r) : pair_in n d x := by
  unfold pair_in interval at *
  omega

private def pair_support (X d n b : ℕ) :=
  (window X).filter fun x => pair_in n d x ∧ pair_in b d x

private lemma pair_support_Ico (X d n b : ℕ) :
    ∃ l r : ℕ, r ≤ 2*X ∧ pair_support X d n b = Finset.Ico l r := by
  let S := pair_support X d n b
  by_cases h : S.Nonempty
  · have hl := Finset.mem_filter.mp (S.min'_mem h)
    have hr := Finset.mem_filter.mp (S.max'_mem h)
    have hbound := Finset.mem_range.mp hr.1
    refine ⟨S.min' h, S.max' h + 1, hbound, ?_⟩
    ext x
    rw [Finset.mem_Ico]
    constructor
    · intro hx
      exact ⟨S.min'_le x hx, Nat.lt_succ_of_le (S.le_max' x hx)⟩
    · rintro ⟨h₁,h₂⟩
      have hx := Nat.le_of_lt_succ h₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hx hbound),
        pair_between hl.2.1 hr.2.1 h₁ hx, pair_between hl.2.2 hr.2.2 h₁ hx⟩
  · refine ⟨0,0,Nat.zero_le _, ?_⟩
    rw [Finset.Ico_self]
    exact Finset.not_nonempty_iff_eq_empty.mp h

private lemma pair_prod {n b x : ℕ} {T V W : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hV : V ⊆ T) (hW : W ⊆ T) (hn : x ≤ n) (hb : x ≤ b) :
    chi V (n-x) * chi W (b-x) =
      fieldProd (effective T V W n b) (pairRoots n b V W) x := by
  rw [pair_single hV hn, pair_single hW hb, ← Finset.prod_mul_distrib, fieldProd]
  calc
    _ = ∏ p ∈ T, loc p (pairRoots n b V W p) x := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [pairRoots, loc_symmDiff]
    _ = _ := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) ?_
      intro p hp hpe
      have he : pairRoots n b V W p = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        exact fun h => hpe (Finset.mem_filter.mpr ⟨hp, (pair_nonempty (hT p hp) V W).mp h⟩)
      rw [he, loc, Finset.prod_empty]

theorem pair_interval {X d n b : ℕ} {T V W : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hV : V ⊆ T) (hW : W ⊆ T) :
    ∃ l r : ℕ, r ≤ 2*X ∧ ip (window X) (v2 n d V) (v2 b d W) =
      ∑ x ∈ Finset.Ico l r, fieldProd (effective T V W n b) (pairRoots n b V W) x := by
  obtain ⟨l,r,hr,he⟩ := pair_support_Ico X d n b
  refine ⟨l,r,hr,?_⟩
  rw [← he, ip]
  calc
    _ = ∑ x ∈ pair_support X d n b, v2 n d V x * v2 b d W x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx h
      by_cases hn : pair_in n d x
      · have hb : ¬ pair_in b d x := fun hb => h (Finset.mem_filter.mpr ⟨hx,hn,hb⟩)
        unfold pair_in at hb
        simp [v2, hb]
      · unfold pair_in at hn
        simp [v2, hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨_, hn, hb⟩ := Finset.mem_filter.mp hx
      unfold pair_in at hn hb
      rw [v2, v2, ite_eq_left hn, ite_eq_left hb]
      exact pair_prod hT hV hW hn.1 hb.1

end PF
end

-- VDTranslated
noncomputable section
namespace PF
open Filter
open scoped Classical

private lemma effective_size {X n b : ℕ} {T V W : Finset ℕ}
    (ht : (T.card:ℝ) ≤ (1+(1/100:ℝ)) * Real.log X / (2 * Real.log 2))
    (hu : 20*(V ∪ W).card ≤ 19*T.card) :
    ((effective T V W n b).card:ℝ) ≤ (96/100:ℝ)*Real.log X / (2 * Real.log 2) := by
  have hsub : effective T V W n b ⊆ V ∪ W :=
    fun _ h => (Finset.mem_filter.mp h).2.1
  have hc : 20 * ((effective T V W n b).card:ℝ) ≤ 19 * T.card := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans hu
  have hpos : 0 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply (le_div_iff₀ hpos).mpr
  linarith only [(le_div_iff₀ hpos).mp ht, Real.log_natCast_nonneg X,
    mul_le_mul_of_nonneg_right hc hpos.le]

private lemma from_scale {X l r s : ℕ} {f : ℕ → ℝ} (hx : 1 ≤ X)
    (h : scale X l r f ^ (2^s:ℕ) ≤ powCost X ^ (2^s:ℕ)) :
    |∑ x ∈ Finset.Ico l r, f x| ≤ (X:ℝ)/(Real.log X)^1050 := by
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hpos : 0 ≤ powCost X := by
    unfold powCost
    exact div_nonneg zero_le_one (mul_nonneg (by norm_num)
      (pow_nonneg (Real.log_natCast_nonneg X) _))
  have hs := le_of_pow_le_pow_left₀ (by positivity) hpos h
  rw [scale, powCost, div_le_iff₀ (by positivity), one_div, inv_mul_eq_div,
    mul_div_mul_left _ _ (show (48:ℝ) ≠ 0 by norm_num)] at hs
  exact hs

theorem translated_of_local (we : LocalBound) : Translated := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [vd_ready, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop 2)] with X ready hx hL
  intro T hT hp d n b V W _ _ hV hW hu hc
  let D := effective T V W n b
  let S := pairRoots n b V W
  have hsub : D ⊆ T := Finset.filter_subset _ _
  have hD (p : ℕ) (h : p ∈ D) : p.Prime ∧ 2 < p := by
    obtain ⟨hpp,hl,_⟩ := hp p (hsub h)
    refine ⟨hpp,?_⟩
    exact_mod_cast (show (2:ℝ) < p by nlinarith only [hL,hl])
  have hroots (p : ℕ) (h : p ∈ D) : (S p).Nonempty ∧ (S p).card ≤ 2 :=
    pair_valid (hD p h).1 h
  obtain ⟨P,H,s,hh,hd,hb,hsmall,hcost⟩ :=
    ready D (fun p h => hp p (hsub h)) hc (effective_size hT hu)
  obtain ⟨l,r,hr,he⟩ := pair_interval (X := X) (d := d) (n := n) (b := b)
    (fun p h => (hp p h).1) hV hW
  have henv : Envelope X H P s (2*2^s) S ≤ powCost X ^ (2^s:ℕ) := by
    refine le_trans (le_of_eq ?_) hcost
    unfold Envelope
    congr 1
    refine Finset.prod_congr rfl fun p h => ?_
    rw [penalty, ite_eq_left (hroots p (blocks_sub hb h)).1]
  rw [he]
  exact from_scale hx ((vd_iterate we X H P hx hh hd s D hb hD l r 2 hr S
    (fun p h => (hroots p h).2) hsmall).trans henv)

end PF
end
