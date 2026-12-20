import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem mul_inj {H J : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ioc H (4*H)) (hsep : 4*H ≤ J) :
    Set.InjOn (fun i : ℕ × ℕ => i.2 * i.1) (↑(pr J ×ˢ S) : Set (ℕ × ℕ)) := by
  rintro ⟨p, a⟩ hi ⟨q, b⟩ hj heq
  change a * p = b * q at heq
  obtain ⟨hp, _⟩ := mem_product.mp hi
  obtain ⟨hq, hb⟩ := mem_product.mp hj
  obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
  have hqP := (mem_filter.mp hq).2
  obtain ⟨hbl, hbu⟩ := mem_Ioc.mp (hS hb)
  have hbp : b < p := lt_of_le_of_lt (hbu.trans hsep) (mem_Ioc.mp hpI).1
  have hd : p ∣ b*q := heq ▸ dvd_mul_left p a
  have hpq : p = q := by
    rcases hpP.dvd_mul.mp hd with h | h
    · exact (hbp.not_ge (Nat.le_of_dvd (Nat.zero_le H |>.trans_lt hbl) h)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hpP hqP).mp h
  subst q
  exact Prod.ext rfl (Nat.mul_right_cancel hpP.pos heq)

private theorem sum_fiber_sq {ι : Type} {S : Finset ι} {n : ι → ℕ}
    (hinj : Set.InjOn n ↑S) (z : ι → ℝ) (a : ℕ) :
    (∑ i ∈ S.filter (fun j => n j = a), z i)^2 =
      ∑ i ∈ S.filter (fun j => n j = a), (z i)^2 := by
  rcases (S.filter (fun j => n j = a)).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  have hs : S.filter (fun j => n j = a) = {i} := by
    ext j
    rw [mem_singleton]
    refine ⟨fun hj => ?_, fun e => e.symm ▸ hi⟩
    obtain ⟨hjS, hjn⟩ := mem_filter.mp hj
    obtain ⟨hiS, hin⟩ := mem_filter.mp hi
    exact hinj hjS hiS (hjn.trans hin.symm)
  rw [hs, sum_singleton, sum_singleton]

private theorem interval_card_le {H : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ioc H (4*H)) : S.card ≤ 4*H := by
  apply (card_le_card hS).trans
  rw [Nat.card_Ioc]
  exact Nat.sub_le _ _

private theorem full_parse_le (ha : parseGoal) {H J N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ioc H (4*H)) (hsep : 4*H ≤ J)
    (hN : 0 < N) (hsize : 1600 * (H*J) ≤ N)
    (v : ℕ → ℝ) (hv : ∀ a ∈ S, |v a| ≤ 10) :
    (∑ r ∈ range N, ‖full S (pr J) v (freq N r)‖^2) ≤ (N:ℝ)*N := by
  let F := pr J ×ˢ S
  let n : ℕ × ℕ → ℕ := fun i => i.2 * i.1
  let z : ℕ × ℕ → ℝ := fun i => v i.2
  have hn : ∀ i ∈ F, n i < N := by
    intro i hi
    obtain ⟨hp, haS⟩ := mem_product.mp hi
    have hpJ := (mem_Ioc.mp (mem_filter.mp hp).1).2
    calc
      n i ≤ 4*H * (4*J) := Nat.mul_le_mul (mem_Ioc.mp (hS haS)).2 hpJ
      _ = 16 * (H*J) := by ring
      _ < N := by omega
  have hfull (r : ℕ) : full S (pr J) v (freq N r) =
      ∑ i ∈ F, (z i : ℂ) * ph (n i * freq N r) := by
    unfold F
    rw [sum_product]
    simp only [full, series, z, n, Nat.cast_mul, mul_assoc]
  have hinj : Set.InjOn n ↑F := mul_inj hS hsep
  have hmap : ∀ i ∈ F, n i ∈ range N := fun i hi => mem_range.mpr (hn i hi)
  have hcard : F.card * 100 ≤ N := by
    have hj : pr J ⊆ Ioc J (4*J) := filter_subset _ _
    unfold F
    rw [card_product]
    calc
      _ ≤ (4*J * (4*H)) * 100 := Nat.mul_le_mul_right 100
        (Nat.mul_le_mul (interval_card_le hj) (interval_card_le hS))
      _ = 1600 * (H*J) := by ring
      _ ≤ N := hsize
  simp only [hfull]
  rw [ha F n z N hn]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  simp only [sum_fiber_sq hinj z]
  rw [sum_fiberwise_of_maps_to hmap (fun i => (z i)^2)]
  calc
    _ ≤ F.card • (100:ℝ) := by
      apply sum_le_card_nsmul
      intro i hi
      have h := abs_le.mp (hv i.2 (mem_product.mp hi).2)
      calc
        z i ^ 2 ≤ (10:ℝ)^2 := sq_le_sq' h.1 h.2
        _ = 100 := by norm_num
    _ ≤ (N:ℝ) := by
      rw [nsmul_eq_mul]
      exact_mod_cast hcard

private theorem mul_pow_le_pow {Y c k l : ℕ}
    (hY : 0 < Y) (hc : c ≤ Y) (hkl : k + 1 ≤ l) :
    c * Y^k ≤ Y^l := by
  calc
    _ ≤ Y * Y^k := Nat.mul_le_mul_right _ hc
    _ = Y^(k+1) := (pow_succ' Y k).symm
    _ ≤ Y^l := Nat.pow_le_pow_right hY hkl

private theorem intervals_separated {Y H J i j : ℕ} (hY : 4 ≤ Y)
    (hH : H ≤ Y^i) (hJ : Y^j ≤ J) (hij : i+1 ≤ j) : 4*H ≤ J := by
  have hpos : 0 < Y := by omega
  exact (Nat.mul_le_mul_left 4 hH).trans ((mul_pow_le_pow hpos hY hij).trans hJ)

theorem parseUniq (ha : parseGoal) {Y A B P Q : ℕ} (s : Scale Y A B P Q)  (hx : ∀ a ∈ Ioc A (4*A), |x Y a| ≤ 10) :
 let N := Y^4801
 (∑ r ∈ range N, ‖vq B Q (freq N r)‖^2) ≤ (N:ℝ)*Y^4801 ∧
 (∑ r ∈ range N, ‖u Y A P (freq N r)‖^2) ≤ (N:ℝ)*Y^4801 := by
  have hY : 1600 ≤ Y := le_trans (by decide) s.big
  have hpos : 0 < Y := by omega
  have hN : 0 < Y^4801 := pow_pos hpos _
  have hsize : 1600 * Y^4800 ≤ Y^4801 := mul_pow_le_pow hpos hY (by decide)
  have hfour : 4 ≤ Y := by omega
  have hbq := intervals_separated hfour s.bh s.ql (by decide)
  have hap := intervals_separated hfour s.ah s.pl (by decide)
  have hB : pr B ⊆ Ioc B (4*B) := filter_subset _ _
  constructor
  · have h := full_parse_le ha hB hbq hN (s.bq.symm ▸ hsize)
      (fun _ => 1) (by intros; norm_num)
    simpa only [Nat.cast_pow, vq] using h
  · have h := full_parse_le ha (S := Ioc A (4*A)) (Subset.refl _) hap hN
      (s.ap.symm ▸ hsize) (x Y) hx
    simpa only [Nat.cast_pow, u] using h

end Mx
