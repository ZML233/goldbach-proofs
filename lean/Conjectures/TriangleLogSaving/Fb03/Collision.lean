import Conjectures.TriangleLogSaving.Fb03.CutBase

noncomputable section
namespace Rect
open Finset Filter Real
open scoped Classical BigOperators

private def cTau (n : ℕ) : ℝ := n.divisors.card
private def cH (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, (d:ℝ)⁻¹

private theorem cTau_pos (n : ℕ) : 0 ≤ cTau n := Nat.cast_nonneg _
private theorem cH_pos (n : ℕ) : 0 ≤ cH n :=
  sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

private theorem cH_log (n : ℕ) : cH n ≤ 1 + log n := by
  simpa only [cH, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log n

private theorem cH_mono {m n : ℕ} (h : m ≤ n) : cH m ≤ cH n :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
    (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem cTau_mul (m n : ℕ) : cTau (m*n) ≤ cTau m * cTau n := by
  have hsub : (m*n).divisors ⊆
      (m.divisors ×ˢ n.divisors).image (fun p => p.1*p.2) := by
    intro x hx
    obtain ⟨hx, hn⟩ := Nat.mem_divisors.mp hx
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
    obtain ⟨hm,hn⟩ := not_or.mp (mt mul_eq_zero.mpr hn)
    exact mem_image.mpr ⟨(a,b), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha,hm⟩, Nat.mem_divisors.mpr ⟨hb,hn⟩⟩, rfl⟩
  have hs := (card_le_card hsub).trans card_image_le
  rw [card_product] at hs
  rw [cTau, cTau, cTau, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hs

private theorem cTau_expand (n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 n, cTau x * f x) =
      ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n/d), f (d*m) := by
  have he : Ioc 0 n = Icc 1 n := by ext; simp only [mem_Ioc, mem_Icc]; omega
  let U := Icc 1 n ×ˢ Icc 1 n
  calc
    _ = ∑ x ∈ Icc 1 n, ∑ p ∈ U with p.1*p.2 = x, f (p.1*p.2) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hx,hxn⟩ := mem_Icc.mp hx
      have hx' : x.divisorsAntidiagonal = U.filter (fun p => p.1*p.2 = x) := by
        rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (Nat.ne_of_gt hx) hxn, he]
      rw [← hx', Nat.sum_divisorsAntidiagonal (fun d m => f (d*m))]
      calc
        _ = ∑ _d ∈ x.divisors, f x := by rw [sum_const, nsmul_eq_mul, cTau]
        _ = _ := sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = ∑ p ∈ U with p.1*p.2 ∈ Icc 1 n, f (p.1*p.2) :=
      sum_fiberwise_eq_sum_filter U _ (fun p => p.1*p.2) (fun p => f (p.1*p.2))
    _ = _ := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun d hd => ?_
      have hd' : 0 < d := (mem_Icc.mp hd).1
      have hf : (Icc 1 n).filter (fun m => d*m ∈ Icc 1 n) = Icc 1 (n/d) := by
        ext m
        rw [mem_filter, mem_Icc, mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hd', mul_comm m d]
        exact ⟨fun h => ⟨h.1.1,h.2.2⟩, fun h =>
          ⟨⟨h.1,(Nat.le_mul_of_pos_left _ hd').trans h.2⟩, Nat.mul_pos hd' h.1, h.2⟩⟩
      change (∑ m ∈ Icc 1 n, if d*m ∈ Icc 1 n then f (d*m) else 0) = _
      rw [← sum_filter, hf]

private theorem cTau_sum (n : ℕ) : (∑ x ∈ Icc 1 n, cTau x) ≤ n * cH n := by
  have h := cTau_expand n (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [h, cH, mul_sum]
  exact sum_le_sum fun d _ => by rw [← div_eq_mul_inv]; exact Nat.cast_div_le

private theorem cTau_weight (n : ℕ) :
    (∑ x ∈ Icc 1 n, cTau x * (x:ℝ)⁻¹) ≤ (cH n)^2 := by
  rw [cTau_expand n (fun x => (x:ℝ)⁻¹), cH, pow_two, sum_mul_sum]
  refine sum_le_sum fun d _ => ?_
  simp only [Nat.cast_mul, mul_inv]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self n d))
    (fun _ _ _ => by positivity)

private theorem cTau_square (n : ℕ) :
    (∑ x ∈ Icc 1 n, (cTau x)^2) ≤ n * (cH n)^3 := by
  simp_rw [pow_two]
  rw [cTau_expand n cTau]
  calc
    _ ≤ ∑ d ∈ Icc 1 n, cTau d * (d:ℝ)⁻¹ * (n * cH n) := by
      refine sum_le_sum fun d _ => ?_
      calc
        _ ≤ ∑ m ∈ Icc 1 (n/d), cTau d * cTau m :=
          sum_le_sum fun m _ => cTau_mul d m
        _ = cTau d * ∑ m ∈ Icc 1 (n/d), cTau m := (mul_sum ..).symm
        _ ≤ cTau d * ((n:ℝ) / d * cH n) := by
          apply mul_le_mul_of_nonneg_left _ (cTau_pos d)
          exact (cTau_sum _).trans (mul_le_mul Nat.cast_div_le (cH_mono (Nat.div_le_self n d))
            (cH_pos _) (by positivity))
        _ = _ := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (cTau_weight n)
        (mul_nonneg (Nat.cast_nonneg n) (cH_pos n))).trans_eq (by ring)

private def cFiber (X : ℕ) (s : Z X) :=
  (dirs X ×ˢ range (Y X) ×ˢ range (Y X)).filter fun p =>
    (p.1:Z X) * ((p.2.1:Z X)-p.2.2) = s

private theorem cFiber_mem {X i j : ℕ} {a : ℤ} {s : Z X} :
    (a,i,j) ∈ cFiber X s ↔ a ∈ dirs X ∧ i < Y X ∧ j < Y X ∧
      (a:Z X) * ((i:Z X)-j) = s := by
  simp only [cFiber, mem_filter, mem_product, mem_range, and_assoc]

private theorem cDirs (X : ℕ) : (dirs X).card = 2 * Y X := by
  rw [dirs, Int.card_Ico]
  omega

private theorem cAbs_small {X i j : ℕ} {a : ℤ}
    (ha : a ∈ dirs X) (hi : i < Y X) (hj : j < Y X) :
    (a * ((i:ℤ) - j)).natAbs < 4*X+1 := by
  rw [dirs, mem_Ico, Y] at ha
  rw [Y] at hi hj
  have h1 : a.natAbs ≤ Nat.sqrt (2*X)+1 := by omega
  have h2 : ((i:ℤ)-j).natAbs ≤ Nat.sqrt (2*X) := by omega
  rw [Int.natAbs_mul]
  apply lt_of_le_of_lt (Nat.mul_le_mul h1 h2)
  rw [Nat.succ_mul]
  have := Nat.sqrt_le (2*X)
  have := Nat.sqrt_le_self (2*X)
  omega

private theorem cAbs_val {X i j : ℕ} {a : ℤ} {s : Z X}
    (ha : a ∈ dirs X) (hi : i < Y X) (hj : j < Y X)
    (hs : (a:Z X) * ((i:Z X)-j) = s) :
    (a * ((i:ℤ) - j)).natAbs = s.val ∨ (a * ((i:ℤ) - j)).natAbs = (-s).val := by
  let z := a * ((i:ℤ) - j)
  have hz : (z:Z X) = s := by simpa only [z, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    using hs
  have hlt : z.natAbs < 4*X+1 := cAbs_small ha hi hj
  have ht : (z.natAbs:Z X) = s ∨ (z.natAbs:Z X) = -s := by
    rcases Int.natAbs_eq z with h | h
    · left
      have he := congrArg (fun t : ℤ => (t:Z X)) h
      simpa only [Int.cast_natCast, hz] using he.symm
    · right
      have he := congrArg (fun t : ℤ => (t:Z X)) h
      simp only [Int.cast_neg, Int.cast_natCast, hz] at he
      exact (neg_eq_iff_eq_neg.mpr he).symm
  rcases ht with h | h
  · left
    rw [← h, ZMod.val_natCast_of_lt hlt]
  · right
    rw [← h, ZMod.val_natCast_of_lt hlt]

private theorem cZero {X i j : ℕ} {a : ℤ}
    (ha : a ∈ dirs X) (hi : i < Y X) (hj : j < Y X)
    (h : (a:Z X) * ((i:Z X)-j) = 0) : a = 0 ∨ i = j := by
  simpa only [neg_zero, ZMod.val_zero, or_self, Int.natAbs_eq_zero, mul_eq_zero,
    sub_eq_zero, Int.natCast_inj] using cAbs_val ha hi hj h

private theorem cFiber_zero (X : ℕ) : (cFiber X 0).card ≤ 3 * (Y X)^2 := by
  have h : cFiber X 0 ⊆
      ({(0:ℤ)} ×ˢ range (Y X) ×ˢ range (Y X)) ∪ (dirs X ×ˢ (range (Y X)).diag) := by
    rintro ⟨a,i,j⟩ hp
    obtain ⟨ha, hi, hj, hz⟩ := cFiber_mem.mp hp
    rcases cZero ha hi hj hz with rfl | rfl
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,
        mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨ha, mem_diag.mpr ⟨mem_range.mpr hi, rfl⟩⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans_eq ?_)
  rw [card_product, card_product, card_product, card_singleton, diag_card, card_range, cDirs]
  ring

private theorem cFiber_nonzero {X : ℕ} {s : Z X} (hs : s ≠ 0) :
    (cFiber X s).card ≤ (s.val.divisors.card + (-s).val.divisors.card) * (2 * Y X) := by
  let U := (s.val.divisors ∪ (-s).val.divisors) ×ˢ (univ : Finset Bool) ×ˢ range (Y X)
  let f : ℤ × ℕ × ℕ → ℕ × Bool × ℕ := fun p => (p.1.natAbs, decide (0 ≤ p.1), p.2.1)
  have hm : Set.MapsTo f ↑(cFiber X s) ↑U := by
    rintro ⟨a,i,j⟩ hp
    obtain ⟨ha,hi,hj,h⟩ := cFiber_mem.mp hp
    refine mem_product.mpr ⟨?_, mem_product.mpr ⟨mem_univ _, mem_range.mpr hi⟩⟩
    change a.natAbs ∈ s.val.divisors ∪ (-s).val.divisors
    have hd : a.natAbs ∣ (a * ((i:ℤ) - j)).natAbs := by
      rw [Int.natAbs_mul]
      exact dvd_mul_right _ _
    rcases cAbs_val ha hi hj h with h' | h'
    · rw [h'] at hd
      exact mem_union_left _ (Nat.mem_divisors.mpr ⟨hd, mt (ZMod.val_eq_zero s).mp hs⟩)
    · rw [h'] at hd
      exact mem_union_right _ (Nat.mem_divisors.mpr
        ⟨hd, mt (ZMod.val_eq_zero (-s)).mp (neg_ne_zero.mpr hs)⟩)
  have hinj : Set.InjOn f ↑(cFiber X s) := by
    rintro ⟨a,i,j⟩ hp ⟨b,k,l⟩ hq he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨hab, hsign, rfl⟩ := he
    have hab' : a = b := by omega
    subst b
    obtain ⟨ha,_,hj,h₁⟩ := cFiber_mem.mp hp
    obtain ⟨_,_,hl,h₂⟩ := cFiber_mem.mp hq
    have h : (a:Z X) * ((j:Z X) - l) = 0 := by
      linear_combination h₂ - h₁
    rcases cZero ha hj hl h with h0 | h0
    · subst a
      simp [hs.symm] at h₁
    · rw [h0]
  refine (card_le_card_of_injOn f hm hinj).trans ?_
  change U.card ≤ _
  simp only [U, card_product, card_univ, Fintype.card_bool, card_range]
  exact Nat.mul_le_mul_right _ (card_union_le _ _)

private theorem cLaw_card (X : ℕ) (s : Z X) :
    law X s = ((4*X+1:ℕ):ℝ) * (cFiber X s).card / (2*(Y X:ℝ)^3) := by
  have he : (∑ a ∈ dirs X, ∑ i ∈ range (Y X), ∑ j ∈ range (Y X),
      if (a:Z X) * ((i:Z X)-j) = s then (1:ℝ) else 0) = (cFiber X s).card := by
    rw [cFiber, ← sum_boole]
    simp_rw [sum_product]
  simp_rw [law, expect_eq_sum_div_card, ← sum_div, card_range, cDirs, he]
  rw [Nat.cast_mul 2 (Y X), Nat.cast_ofNat]
  ring

private theorem cLaw_mean (X : ℕ) :
    (𝔼 s, (law X s)^2) =
      ((4*X+1:ℕ):ℝ) * (∑ s : Z X, ((cFiber X s).card:ℝ)^2) / (4*(Y X:ℝ)^6) := by
  have hn : 0 < ((4*X+1:ℕ):ℝ) := by positivity
  have hy : 0 < (Y X:ℝ) := by unfold Y; positivity
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp_rw [cLaw_card, div_pow, mul_pow]
  rw [← sum_div, ← mul_sum]
  field_simp
  ring

private theorem cTau_Z (X : ℕ) :
    (∑ s : Z X, (cTau s.val)^2) ≤ ((4*X+1:ℕ):ℝ) * (cH (4*X+1))^3 := by
  calc
    _ ≤ ∑ k ∈ insert 0 (Icc 1 (4*X+1)), (cTau k)^2 := by
      refine sum_le_sum_of_injOn ZMod.val (ZMod.val_injective _).injOn ?_
        (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
      intro k hk
      obtain ⟨s, _, rfl⟩ := mem_image.mp hk
      have := ZMod.val_lt s
      rw [mem_insert, mem_Icc]
      omega
    _ = ∑ k ∈ Icc 1 (4*X+1), (cTau k)^2 := by rw [sum_insert (by simp)]; simp [cTau]
    _ ≤ _ := cTau_square _

private theorem cFiber_sq (X : ℕ) (s : Z X) :
    ((cFiber X s).card:ℝ)^2 ≤ (if s = 0 then 9*(Y X:ℝ)^4 else 0) +
      8*(Y X:ℝ)^2 * ((cTau s.val)^2 + (cTau (-s).val)^2) := by
  by_cases hs : s = 0
  · subst s
    rw [ite_eq_left rfl]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have he : ((cFiber X 0).card:ℝ) ≤ 3*(Y X:ℝ)^2 := by exact_mod_cast cFiber_zero X
    exact ((sq_le_sq₀ (by positivity) (by positivity)).mpr he).trans_eq (by ring)
  rw [ite_eq_right hs, zero_add]
  have he : ((cFiber X s).card:ℝ) ≤ (cTau s.val + cTau (-s).val) * (2 * (Y X:ℝ)) := by
    unfold cTau
    exact_mod_cast cFiber_nonzero hs
  refine ((sq_le_sq₀ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans he)).mpr he).trans ?_
  have ht : (cTau s.val + cTau (-s).val)^2 ≤
      2 * ((cTau s.val)^2 + (cTau (-s).val)^2) := by
    nlinarith [sq_nonneg (cTau s.val - cTau (-s).val)]
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq (by ring)

private theorem cFiber_total (X : ℕ) :
    (∑ s : Z X, ((cFiber X s).card:ℝ)^2) ≤
      9*(Y X:ℝ)^4 + 16*(Y X:ℝ)^2 * (((4*X+1:ℕ):ℝ) * (cH (4*X+1))^3) := by
  have he : (∑ s : Z X, (cTau (-s).val)^2) = ∑ s : Z X, (cTau s.val)^2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  refine (sum_le_sum (s := univ) (fun s _ => cFiber_sq X s)).trans ?_
  rw [sum_add_distrib, sum_ite_eq' _ 0, ite_eq_left (mem_univ _), ← mul_sum,
    sum_add_distrib, he, ← two_mul]
  exact add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cTau_Z X) (by norm_num)) (by positivity)).trans_eq (by ring))

private theorem cMean_normal (X : ℕ) :
    (𝔼 s, (law X s)^2) ≤ 9/2 + 16 * (cH (4*X+1))^3 := by
  have hy : 0 < (Y X:ℝ) := by unfold Y; positivity
  have hn : ((4*X+1:ℕ):ℝ) ≤ 2 * (Y X:ℝ)^2 := by
    have ht : 2*X < (Y X)^2 := Nat.lt_succ_sqrt' _
    exact_mod_cast (show 4*X+1 ≤ 2 * (Y X)^2 by omega)
  have hh := cH_pos (4*X+1)
  rw [cLaw_mean, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (cFiber_total X) (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ 2 * (Y X:ℝ)^2 * (9*(Y X:ℝ)^4 +
        16*(Y X:ℝ)^2 * (2 * (Y X:ℝ)^2 * (cH (4*X+1))^3)) := by gcongr
    _ = _ := by ring

theorem collision : LawBound := by
  refine ⟨437, by norm_num, ?_⟩
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 5, ht.eventually (eventually_ge_atTop 1)] with X hX hl
  have hn : 4*X+1 ≤ X^2 := by nlinarith
  have hh : cH (4*X+1) ≤ 3 * log X := by
    refine (cH_log _).trans ?_
    have hg : log ((4*X+1:ℕ):ℝ) ≤ log ((X^2:ℕ):ℝ) :=
      log_le_log (by positivity) (Nat.cast_le.mpr hn)
    rw [Nat.cast_pow, log_pow] at hg
    rw [Nat.cast_ofNat] at hg
    linarith
  have hh' := pow_le_pow_left₀ (cH_pos _) hh 3
  have hl' : 1 ≤ (log X)^3 := one_le_pow₀ hl
  exact (cMean_normal X).trans (by linarith)

end Rect
end
