import Conjectures.TriangleLogSaving.Pf16.Setup
import Conjectures.TriangleLogSaving.Pf16.Differences
import Conjectures.TriangleLogSaving.Pf16.Stepanov

-- VDSpec
noncomputable section
namespace PF
open Filter

def powCost (X : ℕ) : ℝ := (1:ℝ)/(48 * (Real.log X)^1050)

def Capacity (X a b : ℕ) : Prop :=
  1100 ≤ a ∧ a ≤ b ∧
  (2 * (Real.log X)^2)^(a+b) ≤ (X:ℝ) ∧
  (2 * (Real.log X)^2)^a ≤ Real.sqrt (X:ℝ) ∧
  ∀ s : ℕ, ((s:ℝ)-1)*b ≤ (1 - Six.eta X)*Real.log X / (2*Real.log 2) →
    (2:ℝ)^s * (Real.log (Real.log X))^4 ≤ Real.log X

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

private theorem vd_log_margin : ∀ᶠ J : ℝ in atTop, 3000 ≤ J ∧
    4*log J + 7 ≤ J^(-(2/3:ℝ))*J := by
  filter_upwards [eventually_ge_atTop 3000,
    tendsto_log_atTop.eventually (eventually_ge_atTop 7),
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).def
      (by norm_num : (0:ℝ) < 1/5)] with J hJ hj ho
  have hpos : 0 < J := by linarith
  have hl : 0 < log J := by linarith
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le] at ho
  have he : J ^ (-(2/3:ℝ)) * J = J^(1/3:ℝ) := by
    rw [show (1/3:ℝ) = -(2/3)+1 by norm_num, Real.rpow_add hpos, Real.rpow_one]
  exact ⟨hJ, by rw [he]; linarith only [hj,ho]⟩

private theorem vd_log_size : ∀ᶠ L : ℝ in atTop, 2202*(log L)^2 ≤ L := by
  have h := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1)).def (by norm_num : (0:ℝ) < 1/2202)
  filter_upwards [eventually_gt_atTop 0, h] with L hL ho
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hL.le] at ho
  linarith only [ho]

/-- A is the unrounded size of the terminal block. Reserving 2A places in
each other block absorbs the rounding error and the upper endpoint 2L². -/
private theorem vd_floor {A J : ℝ} (hA : 2202 ≤ A) (hJ : 3000 ≤ J) :
    ∃ a b : ℕ, 1100 ≤ a ∧ a ≤ b ∧ A/2 ≤ (a:ℝ) ∧ (a:ℝ) ≤ A ∧
      ((a:ℝ)+b)*(2*J+1) ≤ A*J^2 ∧ A*(J-6) ≤ 2*(b:ℝ) := by
  let a := ⌊A⌋₊
  let b := ⌊A*(J/2-2)⌋₊
  have ha : 0 < A := by linarith
  have h₁ : (a:ℝ) ≤ A := Nat.floor_le ha.le
  have h₂ : A < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : (b:ℝ) ≤ A*(J/2-2) := Nat.floor_le
    (mul_nonneg ha.le (by linarith only [hJ]))
  have h₄ : A*(J/2-2) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨a,b, ?_, ?_, by linarith only [hA,h₂], h₁, ?_, by linarith only [hA,h₄]⟩
  · exact_mod_cast (show (1100:ℝ) ≤ a by linarith only [hA,h₂])
  · exact Nat.floor_mono (le_mul_of_one_le_right ha.le (by linarith only [hJ]))
  · calc
      _ ≤ A*(J/2-1)*(2*J+1) :=
        mul_le_mul_of_nonneg_right (by linarith only [h₁,h₃]) (by linarith only [hJ])
      _ ≤ A*J^2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith only [hJ]) ha.le

private theorem vd_height {L A : ℝ} (hl : 0 < L) (hA : 0 < A)
    (hJ : 3000 ≤ log L) (hAL : A*(log L)^2 = L)
    (hgap : 4*log (log L)+7 ≤ (log L)^(-(2/3:ℝ))*log L)
    {b : ℕ} (hb : 0 < (b:ℝ)) (hfit : A*(log L-6) ≤ 2*(b:ℝ))
    (s : ℕ) (hs : ((s:ℝ)-1)*b ≤ (1-(log L)^(-(2/3:ℝ)))*L/(2*log 2)) :
    (2:ℝ)^s * (log L)^4 ≤ L := by
  let J := log L
  let e := J^(-(2/3:ℝ))
  have hj : 1 ≤ J := by unfold J; linarith
  have hjp := zero_lt_one.trans_le hj
  have he : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hj (by norm_num)
  have hr : 0 ≤ J - 4*log J - 1 := by
    change 4*log J+7 ≤ e*J at hgap
    linarith only [hgap, mul_le_mul_of_nonneg_right he hjp.le]
  have hbound : (1-e)*L ≤ 2*(b:ℝ)*(J-4*log J-1) := by
    calc
      _ = A*J*(J-e*J) := by
        calc
          _ = (1-e)*(A*J^2) := congrArg ((1-e)*·) hAL.symm
          _ = _ := by ring
      _ ≤ A*J*(J-(4*log J+7)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hgap J) (by positivity)
      _ ≤ A*(J-6)*(J-4*log J-1) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith only [log_nonneg hj]) hA.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hfit hr
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h2' : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  rw [le_div_iff₀ (by positivity)] at hs
  change ((s:ℝ)-1)*b*(2*log 2) ≤ (1-e)*L at hs
  apply (log_le_log_iff (by positivity) hl).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  change (s:ℝ)*log 2 + 4*log J ≤ J
  apply le_of_mul_le_mul_right _ hb
  linarith only [hs, hbound, mul_le_mul_of_nonneg_left h2' hb.le]

/-- The block capacities allow a vanishing margin in the bound for the
number of primes and still leave four powers of log log X after differencing. -/
theorem vd_capacity :
    ∀ᶠ X : ℕ in Filter.atTop, ∃ a b : ℕ, Capacity X a b ∧
      Real.log X / (2*(Real.log (Real.log X))^2) ≤ (a:ℝ) ∧
      (a:ℝ) < Real.log X / (4*Real.log (Real.log X)) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually vd_log_size,
    (tendsto_log_atTop.comp ht).eventually vd_log_margin] with X hX hsize hm
  let L := log X
  let J := log L
  let A := L/J^2
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hl : 0 < L := log_pos hx
  obtain ⟨hJ,hgap⟩ := hm
  change 3000 ≤ J at hJ
  have hj : 0 < J := by linarith
  have hA : 2202 ≤ A := (le_div_iff₀ (by positivity : 0 < J^2)).mpr hsize
  have ha : 0 < A := by linarith
  have hAL : A*J^2 = L := div_mul_cancel₀ _ (by positivity)
  obtain ⟨a,b,ha0,hab,ha₁,ha₂,hcap,hfit⟩ := vd_floor hA hJ
  have hlog : log (2*L^2) ≤ 2*J+1 := by
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
    unfold J
    linarith [log_two_lt_d9]
  have hbound : ((a:ℝ)+b)*log (2*L^2) ≤ L :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (hcap.trans_eq hAL)
  have hx' := zero_lt_one.trans hx
  refine ⟨a,b,⟨ha0,hab,?_,?_,?_⟩,?_,?_⟩
  · rw [pow_le_iff_le_log (by positivity) hx', Nat.cast_add]
    exact hbound
  · rw [pow_le_iff_le_log (by positivity) (by positivity), log_sqrt hx'.le]
    change (a:ℝ)*log (2*L^2) ≤ L/2
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) a)
    have ht' := mul_le_mul_of_nonneg_right
      (show (a:ℝ) ≤ b by exact_mod_cast hab) (show 0 ≤ 2*J+1 by linarith)
    linarith only [hh,ht',hcap,hAL]
  · have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    exact vd_height hl ha hJ hAL hgap hb hfit
  · change L/(2*J^2) ≤ (a:ℝ)
    rw [mul_comm (2:ℝ), ← div_div]
    exact ha₁
  · exact ha₂.trans_lt (div_lt_div_of_pos_left hl (by positivity : 0 < 4*J)
      (show 4*J < J^2 by nlinarith only [hJ]))

end PF

-- VDScalar
noncomputable section
namespace PF
open Filter Real

private lemma vd_scalar_small {L : ℝ} (hL : 2 ≤ L) (hl : 1 ≤ log L) {s p : ℕ}
    (hs : (2:ℝ)^s * (log L)^4 ≤ L) (hp : L^2 < (p:ℝ)) : 2 * 2^s < p := by
  have hpow : (2:ℝ)^s ≤ L :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans hs
  have ht : (2:ℝ) * 2^s < p := calc
    _ ≤ L * L := mul_le_mul hL hpow (by positivity) (by linarith)
    _ < p := by rwa [← sq]
  exact_mod_cast ht

private lemma vd_scalar_local {L : ℝ} (hL : 2 ≤ L) (hl : 1 ≤ log L)
    (he : 29 * exp 1 ≤ log L)
    {s p : ℕ} (hs : (2:ℝ)^s * (log L)^4 ≤ L) (hp : L^2 < (p:ℝ)) :
    (s:ℝ)/p + 14 * ((2 * 2^s : ℕ) : ℝ)/Real.sqrt p ≤ exp (-1) := by
  have hpos : 0 < L := by linarith
  have hsp : (s:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  have hsq : L ≤ (p:ℝ) := by nlinarith only [hp, hL]
  have he' : 29 * exp 1 ≤ (log L)^4 := he.trans (le_self_pow₀ hl (by decide))
  push_cast
  calc
    _ ≤ (2:ℝ)^s / L + 14 * (2 * 2^s) / L := add_le_add
        (div_le_div₀ (by positivity) hsp hpos hsq)
        (div_le_div_of_nonneg_left (by positivity) hpos (Real.le_sqrt_of_sq_le hp.le))
    _ = 29 * (2:ℝ)^s / L := by ring
    _ ≤ _ := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ hpos (Real.exp_pos _)]
      linarith only [hs, mul_le_mul_of_nonneg_left he' (by positivity : (0:ℝ) ≤ 2^s)]

private lemma vd_scalar_mod {P : Finset ℕ} {L : ℝ} (hL : 2 ≤ L) (hl : 1 ≤ log L)
    (hp : ∀ p ∈ P, L^2 < (p:ℝ)) : 1/(modP P:ℝ) ≤ exp (-(P.card:ℝ)) := by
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
      exact neg_le_neg (le_mul_of_one_le_right (by positivity) hl)

private lemma vd_scalar_mod_div {X M : ℝ} (hx : 0 < X) (hp : 0 < M)
    (hm : M ≤ Real.sqrt X) : M/X ≤ 1/M := by
  rw [div_le_div_iff₀ hx hp, one_mul, ← sq]
  exact (Real.le_sqrt' hp).mp hm

private lemma vd_scalar_prod {L : ℝ} (hL : 2 ≤ L) (hl : 1 ≤ log L)
    (he : 29 * exp 1 ≤ log L)
    {P : Finset ℕ} {s : ℕ} (hs : (2:ℝ)^s * (log L)^4 ≤ L)
    (hp : ∀ p ∈ P, L^2 < (p:ℝ)) :
    (∏ p ∈ P, ((s:ℝ)/p + 14 * ((2 * 2^s : ℕ) : ℝ)/Real.sqrt p)) ≤
      exp (-(P.card:ℝ)) := by
  calc
    _ ≤ ∏ _p ∈ P, exp (-1) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun p h => vd_scalar_local hL hl he hs (hp p h))
    _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg_one]

private lemma vd_scalar_budget {L : ℝ} (hl : 2200 ≤ log L)
    {s : ℕ} (hs : (2:ℝ)^s * (log L)^4 ≤ L) :
    log 3 + (2:ℝ)^s * (log 48 + 1050 * log L) ≤ L/(2*(log L)^2) := by
  have hpos : 0 < log L := by linarith
  have hpow : (2:ℝ)^s * (1100 * log L) ≤ L/(2*(log L)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (2:ℝ)^s * (log L)^3 * 2200 := by ring
      _ ≤ (2:ℝ)^s * (log L)^3 * log L := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (2:ℝ)^s * (log L)^4 := by ring
      _ ≤ L := hs
  have h48 : log 48 + 1050 * log L + 2 ≤ 1100 * log L := by
    linarith only [hl, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)]
  linarith only [hpow, mul_le_mul_of_nonneg_left h48 (by positivity : (0:ℝ) ≤ 2^s),
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

private lemma vd_scalar_cost {X s m : ℕ} (hL : 2 ≤ log X) (hl : 2200 ≤ log (log X))
    (hm : log X / (2 * (log (log X))^2) ≤ (m:ℝ))
    (hs : (2:ℝ)^s * (log (log X))^4 ≤ log X) :
    3 * exp (-(m:ℝ)) ≤ powCost X ^ (2^s : ℕ) := by
  have hpos : 0 < log X := by linarith
  unfold powCost
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_exp, log_pow,
    one_div, log_inv, log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith only [(vd_scalar_budget hl hs).trans hm]

theorem vd_large : ∀ᶠ X : ℕ in Filter.atTop, ∀ (P : Finset ℕ) (s : ℕ),
    (∀ p ∈ P, p.Prime ∧ (Real.log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(Real.log X)^2) →
    Real.log X / (2*(Real.log (Real.log X))^2) ≤ (P.card:ℝ) →
    (modP P:ℝ) ≤ Real.sqrt (X:ℝ) →
    (2:ℝ)^s * (Real.log (Real.log X))^4 ≤ Real.log X →
    (∀ p ∈ P, 2 * 2^s < p) ∧
      (1/(modP P:ℝ) + (modP P:ℝ) / X +
        ∏ p ∈ P, ((s:ℝ)/p + 14 * ((2 * 2^s : ℕ) : ℝ)/Real.sqrt p)) ≤
        powCost X ^ (2^s : ℕ) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht'.eventually (eventually_ge_atTop 2200),
    ht'.eventually (eventually_ge_atTop (29 * exp 1)),
    eventually_gt_atTop 0] with X hL hl he hX
  intro P s hp hc hm hs
  have hsize (p : ℕ) (h : p ∈ P) : (log X)^2 < (p:ℝ) := (hp p h).2.1
  have hl' : 1 ≤ log (log X) := le_trans (by norm_num : (1:ℝ) ≤ 2200) hl
  refine ⟨fun p h => vd_scalar_small hL hl' hs (hsize p h), ?_⟩
  apply le_trans _ (vd_scalar_cost hL hl hc hs)
  have hpos : 0 < modP P := Finset.prod_pos fun p h => (hp p h).1.pos
  have h₁ := vd_scalar_mod hL hl' hsize
  have h₂ := (vd_scalar_mod_div (by positivity) (by positivity) hm).trans h₁
  have h₃ := vd_scalar_prod hL hl' he hs hsize
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

end PF
end

-- VDReady
noncomputable section
namespace Six
open PF

/-- Assemble the terminal set and the intermediate blocks once the two scalar
    estimates are available. The size assumption puts us in the large case. -/
theorem vd_ready {X : ℕ} (hlog : 4 ≤ Real.log X)
    (hcap : ∃ a b : ℕ, Capacity X a b ∧
      Real.log X / (2*(Real.log (Real.log X))^2) ≤ (a:ℝ) ∧
      (a:ℝ) < Real.log X / (4*Real.log (Real.log X)))
    (hlarge : ∀ (P : Finset ℕ) (s : ℕ), primes X P →
      Real.log X / (2*(Real.log (Real.log X))^2) ≤ (P.card:ℝ) →
      (modP P:ℝ) ≤ Real.sqrt (X:ℝ) →
      (2:ℝ)^s * (Real.log (Real.log X))^4 ≤ Real.log X →
      (∀ p ∈ P, 2 * 2^s < p) ∧
        (1/(modP P:ℝ) + (modP P:ℝ) / X +
          ∏ p ∈ P, ((s:ℝ)/p + 14 * ((2 * 2^s : ℕ) : ℝ)/Real.sqrt p)) ≤
          powCost X ^ (2^s : ℕ))
    (D : Finset ℕ) (hp : primes X D)
    (hmin : Real.log X / (4*Real.log (Real.log X)) ≤ (D.card:ℝ))
    (hmax : (D.card:ℝ) ≤ (1-eta X)*Real.log X / (2*Real.log 2)) :
    VDReady X D := by
  obtain ⟨a,b,hc,ha,ha'⟩ := hcap
  have hd : a < D.card := by exact_mod_cast ha'.trans_le hmin
  obtain ⟨P,hsub,hcard,s,hs,hblocks⟩ := vd_blocks hlog hc hp hd
  have hmod : (modP P:ℝ) ≤ Real.sqrt (X:ℝ) := by
    calc
      _ ≤ (2*(Real.log X)^2)^P.card := by
        rw [modP, Nat.cast_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
          (fun p h => (hp p (hsub h)).2.2)
      _ ≤ _ := by rw [hcard]; exact hc.2.2.2.1
  have hs' : (s:ℝ)-1 ≤ ((s-1:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show s ≤ s-1+1 by omega)
  have hst : ((s:ℝ)-1)*b ≤ (D.card:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg b)).trans ?_
    exact_mod_cast hs
  have hpow := hc.2.2.2.2 s (hst.trans hmax)
  have hpos : 0 < modP P := Finset.prod_pos fun p h => (hp p (hsub h)).1.pos
  refine ⟨P,modP P,s,hpos,dvd_refl _,hblocks,?_⟩
  exact hlarge P s (fun p h => hp p (hsub h)) (by rw [hcard]; exact ha) hmod hpow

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

theorem van_of_ready {X : ℕ} (hx : 1 ≤ X) (hL : 4 ≤ Real.log X)
    {D : Finset ℕ} (hp : primes X D) (h : VDReady X D)
    (l r : ℕ) (hr : r ≤ 2*X) (S : Roots)
    (hroots : ∀ p ∈ D, (S p).Nonempty ∧ (S p).card ≤ 2) :
    |∑ x ∈ Finset.Ico l r, fieldProd D S x| ≤ (X:ℝ)/(Real.log X)^1000 := by
  obtain ⟨P,H,s,hh,hd,hb,hsmall,hcost⟩ := h
  have hD (p : ℕ) (h : p ∈ D) : p.Prime ∧ 2 < p := by
    obtain ⟨hpp,hl,_⟩ := hp p h
    refine ⟨hpp,?_⟩
    exact_mod_cast (show (2:ℝ) < p by nlinarith only [hL,hl])
  have henv : Envelope X H P s (2*2^s) S ≤ powCost X ^ (2^s:ℕ) := by
    refine le_trans (le_of_eq ?_) hcost
    unfold Envelope
    congr 1
    refine Finset.prod_congr rfl fun p h => ?_
    rw [penalty, ite_eq_left (hroots p (blocks_sub hb h)).1]
  have we := ST.local_of_plus ST.plus_bound
  refine (from_scale hx ((vd_iterate we X H P hx hh hd s D hb hD l r 2 hr S
    (fun p h => (hroots p h).2) hsmall).trans henv)).trans ?_
  have hl : 1 ≤ Real.log X := by linarith
  have hl' : 0 < Real.log X := zero_lt_one.trans_le hl
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity)
    (pow_le_pow_right₀ hl (by decide))

end Six
end

-- Van
namespace Six
open Filter

theorem van_bound :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ D : Finset ℕ, primes X D →
      Real.log X / (4*Real.log (Real.log X)) ≤ (D.card:ℝ) →
      (D.card:ℝ) ≤ (1-eta X)*Real.log X / (2*Real.log 2) →
      ∀ (l r : ℕ), r ≤ 2*X → ∀ S : PF.Roots,
      (∀ p ∈ D, (S p).Nonempty ∧ (S p).card ≤ 2) →
      |∑ x ∈ Finset.Ico l r, PF.fieldProd D S x| ≤ (X:ℝ) / (Real.log X)^1000 := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [PF.vd_capacity, PF.vd_large, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop 4)] with X hcap hlarge hx hL
  intro D hp hmin hmax
  exact van_of_ready hx hL hp (vd_ready hL hcap hlarge D hp hmin hmax)

end Six
