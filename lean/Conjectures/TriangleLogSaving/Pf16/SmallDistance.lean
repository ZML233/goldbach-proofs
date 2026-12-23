import Conjectures.TriangleLogSaving.Pf16.Setup
import Conjectures.TriangleLogSaving.Pf16.Differences

-- CloseChoose
namespace Six

theorem close_choose (n d m : ℕ) (h : 10 * (d + m) ≤ n) :
    (9/10:ℝ)^m * (n.choose m : ℝ) ≤ ((n-d).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step (k : ℕ) :
        (k.choose (m+1) : ℝ) * (m+1 : ℝ) = (k.choose m : ℝ) * ((k-m : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq k m
    have hnat : 9 * (n-m) ≤ 10 * (n-d-m) := by omega
    have hreal : (9:ℝ) * ((n-m : ℕ) : ℝ) ≤ 10 * ((n-d-m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hratio : (9/10:ℝ) * ((n-m : ℕ) : ℝ) ≤ ((n-d-m : ℕ) : ℝ) := by
      linarith only [hreal]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (m+1 : ℝ) by positivity)
    rw [mul_assoc, step n, step (n-d), pow_succ]
    calc
      _ = ((9/10:ℝ)^m * (n.choose m : ℝ)) * ((9/10:ℝ) * ((n-m : ℕ) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul (ih (by omega)) hratio (by positivity) (by positivity)

end Six

-- CloseCRT
noncomputable section
namespace Six
open scoped Classical

private def matchVal (y p x : ℕ) : ℝ :=
  if PF.a p y = PF.a p x then 1 else 0

private theorem match_period (y p x : ℕ) : matchVal y p (x+p) = matchVal y p x := by
  have hj : jacobiSym ((↑(x+p) : ℤ)) p = jacobiSym (x : ℤ) p := by
    apply jacobiSym.mod_left'
    rw [Nat.cast_add, Int.add_emod_right]
  have ha : PF.a p (x+p) = PF.a p x := by unfold PF.a; rw [hj]
  unfold matchVal
  rw [ha]

private theorem match_local (y p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∑ x ∈ Finset.range p, matchVal y p x) ≤ (p:ℝ) * (3/4) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : (∑ x ∈ Finset.range p, matchVal y p x) =
      ∑ x : ZMod p, matchVal y p x.val := by
    symm
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun x _ => Finset.mem_range.mpr (ZMod.val_lt x)
    · exact fun _ _ _ _ h => ZMod.val_injective p h
    · intro x hx
      exact ⟨(x:ZMod p),Finset.mem_univ _,
        by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]⟩
  rw [he]
  let c : ℝ := if jacobiSym (y:ℤ) p = -1 then -1 else 1
  have hv (x : ZMod p) :
      2 * matchVal y p x.val ≤ 1 + c * (quadraticChar (ZMod p) x : ℝ) +
        (if x = 0 then 1 else 0) := by
    have hj : jacobiSym (x.val:ℤ) p = quadraticChar (ZMod p) x := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    simp only [matchVal, PF.a, hj]
    by_cases hx : x = 0
    · rw [hx, quadraticChar_zero]
      split <;> norm_num
    · rcases quadraticChar_dichotomy hx with h | h <;>
        by_cases hy : jacobiSym (y:ℤ) p = -1 <;> norm_num [c, h, hx, hy]
  have hz : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hv x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
    ← Int.cast_sum, quadraticChar_sum_zero hz] at hs
  simp only [Int.cast_zero, mul_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  linarith only [hp',hs]

private theorem match_nonneg (y p x : ℕ) : 0 ≤ matchVal y p x := by
  unfold matchVal
  split <;> norm_num

theorem close_crt (X : ℕ) (A : Finset ℕ) (y : ℕ)
    (hp : ∀ p ∈ A, Nat.Prime p ∧ 3 ≤ p) (hprod : (∏ p ∈ A, p) ≤ X) :
    (((PF.window X).filter fun z => ∀ p ∈ A, PF.a p y = PF.a p z).card : ℝ) ≤
      3 * (X:ℝ) * (3/4:ℝ)^A.card := by
  let d := PF.modP A
  let k := 2*X / d + 1
  let g := fun z => ∏ p ∈ A, matchVal y p z
  have hd : 0 < d := Finset.prod_pos (fun p h => (hp p h).1.pos)
  have hx : d ≤ X := hprod
  have hk : 2*X ≤ d*k := by
    unfold k
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.div_add_mod (2*X) d
    have hm := Nat.mod_lt (2*X) hd
    omega
  have hk' : k*d ≤ 3*X := by
    unfold k
    rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.div_mul_le_self (2*X) d
    omega
  have hg : Function.Periodic g d := by
    intro z
    refine Finset.prod_congr rfl fun p h => ?_
    have hd' : p ∣ d := Finset.dvd_prod_of_mem (fun p => p) h
    obtain ⟨r,hr⟩ := hd'
    rw [hr, Nat.mul_comm p r]
    exact (show Function.Periodic (matchVal y p) p from match_period y p).nat_mul r z
  have hloc : (∑ z ∈ Finset.range d, g z) ≤ (d:ℝ) * (3/4:ℝ)^A.card := by
    change (∑ z ∈ Finset.range (PF.modP A), ∏ p ∈ A, matchVal y p z) ≤ _
    rw [PF.crt_sum A (fun p h => (hp p h).1) (matchVal y) (fun p _ => match_period y p)]
    calc
      _ ≤ ∏ p ∈ A, ((p:ℝ) * (3/4)) :=
        Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg (fun z _ => match_nonneg y p z))
          (fun p h => match_local y p (hp p h).1 (hp p h).2)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, ← Nat.cast_prod]; rfl
  let B := (PF.window X).filter fun z => ∀ p ∈ A, PF.a p y = PF.a p z
  have hb : B ⊆ Finset.range (d*k) :=
    (Finset.filter_subset _ _).trans (Finset.range_mono hk)
  calc
    _ = ∑ z ∈ B, g z := by
      have ho (z : ℕ) (hz : z ∈ B) : g z = 1 := by
        refine Finset.prod_eq_one fun p hp' => ?_
        exact ite_eq_left ((Finset.mem_filter.mp hz).2 p hp')
      rw [Finset.sum_congr rfl ho, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ z ∈ Finset.range (d*k), g z :=
      Finset.sum_le_sum_of_subset_of_nonneg hb
        (fun z _ _ => Finset.prod_nonneg fun p _ => match_nonneg y p z)
    _ = (k:ℝ) * (∑ z ∈ Finset.range d, g z) := PF.sum_period_mul hg k
    _ ≤ (k:ℝ) * ((d:ℝ) * (3/4:ℝ)^A.card) :=
      mul_le_mul_of_nonneg_left hloc (Nat.cast_nonneg k)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk') (by positivity)

end Six
end

-- Close16
namespace Six
open Filter Real
open scoped Classical symmDiff

private theorem close_bit {T : Finset ℕ} {y z p : ℕ} (hp : p ∈ T \ diff T y z) :
    PF.a p y = PF.a p z := by
  obtain ⟨ht, hd⟩ := Finset.mem_sdiff.mp hp
  by_contra h
  apply hd
  rw [diff, Finset.mem_symmDiff]
  simp only [bits, Finset.mem_filter, ht, true_and]
  unfold PF.a at h ⊢
  split_ifs at * <;> simp_all

private theorem close_lower {T : Finset ℕ} {y z m : ℕ}
    (h : 10 * ((diff T y z).card + m) ≤ T.card) :
    (9/10:ℝ)^m * (T.card.choose m : ℝ) ≤
      (((T.powersetCard m).filter fun A => ∀ p ∈ A, PF.a p y = PF.a p z).card:ℝ) := by
  have hsub : (T \ diff T y z).powersetCard m ⊆
      ((T.powersetCard m).filter fun A => ∀ p ∈ A, PF.a p y = PF.a p z) := by
    intro A hA
    obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,hc⟩,
      fun _ hp => close_bit (ha hp)⟩
    intro p hp
    exact (Finset.mem_sdiff.mp (ha hp)).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hc
  refine (close_choose _ _ _ h).trans ?_
  exact_mod_cast (Nat.choose_le_choose m (Finset.le_card_sdiff _ _)).trans hc

private theorem close_upper {X : ℕ} {T A : Finset ℕ}
    (hc : ∀ y : ℕ, (((PF.window X).filter fun z =>
      ∀ p ∈ A, PF.a p y = PF.a p z).card : ℝ) ≤ 3 * (X:ℝ) * (3/4:ℝ)^A.card) :
    (((closePairs X T).filter fun yz => ∀ p ∈ A, PF.a p yz.1 = PF.a p yz.2).card:ℝ)
      ≤ 6 * (X:ℝ)^2 * (3/4:ℝ)^A.card := by
  have hsub : ((closePairs X T).filter fun yz => ∀ p ∈ A, PF.a p yz.1 = PF.a p yz.2) ⊆
      ((PF.window X ×ˢ PF.window X).filter fun yz => ∀ p ∈ A, PF.a p yz.1 = PF.a p yz.2) := by
    intro yz hy
    obtain ⟨hp,ha⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, ha⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  rw [Finset.natCast_card_filter, Finset.sum_product]
  calc
    _ ≤ ∑ _y ∈ PF.window X, 3 * (X:ℝ) * (3/4:ℝ)^A.card := by
      apply Finset.sum_le_sum
      intro y _
      rw [Finset.sum_boole]
      exact hc y
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, PF.window, Finset.card_range]
      push_cast
      ring

private theorem close_count {X m : ℕ} {T : Finset ℕ}
    (hm : m ≤ T.card)
    (hd : ∀ d : ℕ, d < minSize X → 10 * (d + m) ≤ T.card)
    (hc : ∀ A ∈ T.powersetCard m, ∀ y : ℕ, (((PF.window X).filter fun z =>
      ∀ p ∈ A, PF.a p y = PF.a p z).card:ℝ) ≤ 3 * (X:ℝ) * (3/4:ℝ)^A.card) :
    ((closePairs X T).card:ℝ) ≤ 6 * (X:ℝ)^2 * (5/6:ℝ)^m := by
  have h : ((closePairs X T).card:ℝ) * ((9/10:ℝ)^m * (T.card.choose m : ℝ)) ≤
      ((T.powersetCard m).card:ℝ) * (6 * (X:ℝ)^2 * (3/4:ℝ)^m) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_card_nsmul
      (fun yz A => ∀ p ∈ A, PF.a p yz.1 = PF.a p yz.2) ?_ ?_
    · intro yz hy
      exact close_lower (hd _ (Finset.mem_filter.mp hy).2)
    · intro A hA
      have ht := close_upper (T := T) (hc A hA)
      rw [(Finset.mem_powersetCard.mp hA).2] at ht
      exact ht
  rw [Finset.card_powersetCard] at h
  have hpos : (0:ℝ) < (T.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (9/10:ℝ)^m * (T.card.choose m : ℝ) by positivity)
  refine h.trans_eq ?_
  rw [show (3/4:ℝ) = (5/6)*(9/10) by norm_num, mul_pow]
  ring

private theorem close_product {X m : ℕ} {T A : Finset ℕ}
    (hX : 0 < X) (hL : 2 ≤ log X) (hJ : 100 ≤ log (log X))
    (hm : (m:ℝ) ≤ log X / log (log X) / 10)
    (hp : primes X T) (hA : A ∈ T.powersetCard m) :
    (∏ p ∈ A, p) ≤ X := by
  obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp hA
  have hl : 0 < log X := by linarith only [hL]
  have hj : 0 < log (log X) := by linarith only [hJ]
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hlog : log (2 * (log X)^2) ≤ 10 * log (log X) := by
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
    linarith only [hJ, log_two_lt_d9]
  have hb : (2*(log X)^2)^m ≤ (X:ℝ) := by
    rw [pow_le_iff_le_log (by positivity) hx]
    calc
      _ ≤ (m:ℝ) * (10 * log (log X)) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ log X / log (log X) / 10 * (10 * log (log X)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = log X := by field_simp
  have hprod : (∏ p ∈ A, (p:ℝ)) ≤ (X:ℝ) := calc
    _ ≤ ∏ _p ∈ A, 2 * (log X)^2 :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p h => (hp p (ha h)).2.2
    _ ≤ _ := by rw [Finset.prod_const, hc]; exact hb
  rw [← Nat.cast_prod] at hprod
  exact_mod_cast hprod

private theorem close_decay {X m : ℕ} (ht : 1000 ≤ log X / log (log X))
    (hm : log X / log (log X) / 10 < (m:ℝ)+1) :
    6 * (X:ℝ)^2 * (5/6:ℝ)^m ≤ (X:ℝ)^2 / big X := by
  have hdec : 6 * (5/6:ℝ)^m * big X ≤ 1 := by
    unfold big
    apply (log_le_log_iff (by positivity) (by norm_num)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_exp, log_one, mul_comm (1000:ℝ), ← div_div]
    have hb := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)) (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hb, ht, hm, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  rw [le_div_iff₀ (show 0 < big X from Real.exp_pos _)]
  calc
    _ = (X:ℝ)^2 * (6 * (5/6:ℝ)^m * big X) := by ring
    _ ≤ (X:ℝ)^2 * 1 := mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = _ := mul_one _

private theorem close_scale : ∀ᶠ X : ℕ in atTop,
    0 < X ∧ 2 ≤ log X ∧ 100 ≤ log (log X) ∧ 1000 ≤ log X / log (log X) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).def
    (by norm_num : (0:ℝ) < 1/1000)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 100), ht.eventually ho]
    with X hX hL hJ hh
  change 100 ≤ log (log X) at hJ
  have hj : 0 < log (log X) := by linarith only [hJ]
  have hl : 0 < log X := by linarith only [hL]
  rw [Real.rpow_one, Real.norm_of_nonneg hj.le, Real.norm_of_nonneg hl.le] at hh
  refine ⟨hX, hL, hJ, (le_div_iff₀ hj).mpr ?_⟩
  linarith only [hh]

/-- Two rows with few differing quadratic signs agree on many small prime
subsets. Count these incidences again by first fixing the subset. -/
theorem close_bound :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, primes X T → size X T →
      ((closePairs X T).card:ℝ) ≤ (X:ℝ)^2 / big X := by
  filter_upwards [close_scale] with X h
  obtain ⟨hX, hL, hJ, ht⟩ := h
  intro T hp hs
  let m := ⌊log X / log (log X) / 10⌋₊
  have hl : 0 < log X := by linarith only [hL]
  have hj : 0 < log (log X) := by linarith only [hJ]
  have hsmall : log X / log (log X) ≤ log X / 100 :=
    div_le_div_of_nonneg_left hl.le (by norm_num) hJ
  have hm : (m:ℝ) ≤ log X / log (log X) / 10 := Nat.floor_le (by positivity)
  have hmc : m ≤ T.card := by
    exact_mod_cast (show (m:ℝ) ≤ T.card by linarith only [hsmall,hm,hs.1,hL])
  have hd : ∀ d : ℕ, d < minSize X → 10 * (d + m) ≤ T.card := by
    intro d h
    have hd' : (d:ℝ) < log X / log (log X) := Nat.lt_ceil.mp h
    exact_mod_cast (show 10 * ((d:ℝ) + m) ≤ T.card by linarith only [hd',hsmall,hm,hs.1,hL])
  refine (close_count hmc hd ?_).trans (close_decay ht (Nat.lt_floor_add_one _))
  intro A hA y
  refine close_crt X A y ?_ (close_product hX hL hJ hm hp hA)
  intro p hpa
  have hpt := hp p ((Finset.mem_powersetCard.mp hA).1 hpa)
  exact ⟨hpt.1, by exact_mod_cast (show (3:ℝ) ≤ p by nlinarith only [hpt.2.1,hL])⟩

end Six
