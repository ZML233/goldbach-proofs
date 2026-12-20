import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxEstimates
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

open scoped ComplexConjugate

private def minorKernel (J : ℕ) (t d : ℝ) : ℂ :=
  ∑ j ∈ range (4 * J + 1), ph (d * (j * t))

private theorem ph_conj (x : ℝ) : conj (ph x) = ph (-x) := by
  simp only [ph, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

private theorem ph_sub (x y : ℝ) : ph x * conj (ph y) = ph (x - y) := by
  rw [ph_conj]
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem kernel_neg (J : ℕ) (t d : ℝ) :
    ‖minorKernel J t (-d)‖ = ‖minorKernel J t d‖ := by
  have h : minorKernel J t (-d) = conj (minorKernel J t d) := by
    simp [minorKernel, map_sum, ph_conj]
  rw [h, Complex.norm_conj]

private theorem expand_square (S : Finset ℕ) (z : ℕ → ℝ) (x : ℝ) :
    ((‖series S z x‖ ^ 2 : ℝ) : ℂ) =
    ∑ a ∈ S, ∑ b ∈ S, ((z a : ℂ) * z b) * ph (((a : ℝ) - b) * x) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold series
  rw [map_sum, Finset.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [map_mul, Complex.conj_ofReal, sub_mul, ← ph_sub]
  ring

private theorem expand_spec (J : ℕ) (S : Finset ℕ) (z : ℕ → ℝ) (t : ℝ) :
    (spec S (range (4 * J + 1)) z t : ℂ) =
    ∑ a ∈ S, ∑ b ∈ S, ((z a : ℂ) * z b) * minorKernel J t ((a : ℝ) - b) := by
  unfold spec
  rw [Complex.ofReal_sum]
  simp_rw [expand_square]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp_rw [minorKernel, Finset.mul_sum]

private theorem kernel_bound {J : ℕ} (hj : 1 ≤ J) (t d : ℝ) :
    ‖minorKernel J t d‖ ≤ 5 * (J : ℝ) := by
  have hj' : (1 : ℝ) ≤ J := by exact_mod_cast hj
  unfold minorKernel
  refine (norm_sum_le _ _).trans ?_
  simp only [ph, Complex.norm_exp_ofReal_mul_I, sum_const, card_range, nsmul_eq_mul]
  push_cast
  linarith only [hj']

private def exceptions (a : ℕ) (D : Finset ℕ) : Finset ℕ :=
  insert a (D.image (fun k => a + k) ∪ D.image (fun k => a - k))

private theorem exceptions_card (a : ℕ) (D : Finset ℕ) :
    (exceptions a D).card ≤ 1 + 2 * D.card := by
  unfold exceptions
  refine (card_insert_le _ _).trans ?_
  have h₁ : (D.image (fun k => a + k)).card ≤ D.card := card_image_le
  have h₂ : (D.image (fun k => a - k)).card ≤ D.card := card_image_le
  have h₃ := card_union_le (D.image (fun k => a + k)) (D.image (fun k => a - k))
  omega

private theorem kernel_regular (hg : geomGoal) {Y H J : ℕ} (s : Hsmall Y H J)
    {t : ℝ} {a b : ℕ} (ha : a ≤ 4 * H) (hb : b ≤ 4 * H)
    (he : b ∉ exceptions a ((Icc 1 (4 * H)).filter (hit Y J t))) :
    ‖minorKernel J t ((a : ℝ) - b)‖ ≤ 10 * (J : ℝ) / (Y : ℝ)^224 := by
  rcases lt_trichotomy a b with h | h | h
  · have hk : ¬hit Y J t (b - a) := by
      intro hit'
      apply he
      refine mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨b - a, ?_, ?_⟩))
      · exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hit'⟩
      · omega
    rw [← neg_sub, kernel_neg, ← Nat.cast_sub h.le]
    exact hg s hk
  · subst b
    exact (he (mem_insert_self _ _)).elim
  · have hk : ¬hit Y J t (a - b) := by
      intro hit'
      apply he
      refine mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨a - b, ?_, ?_⟩))
      · exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hit'⟩
      · omega
    rw [← Nat.cast_sub h.le]
    exact hg s hk

private theorem sum_bound {S : Finset ℕ} {f : ℕ → ℝ} {m c : ℝ}
    (hm : (S.card : ℝ) ≤ m) (hc : 0 ≤ c) (hf : ∀ b ∈ S, f b ≤ c) :
    ∑ b ∈ S, f b ≤ m * c := by
  refine (sum_le_card_nsmul S f c hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hm hc

private theorem small_card {H : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioc H (4 * H)) :
    (S.card : ℝ) ≤ 4 * H := by
  have h := card_le_card hs
  rw [Nat.card_Ioc] at h
  exact_mod_cast h.trans (Nat.sub_le _ _)

private theorem exceptions_bound (hn : fewHitsGoal) {Y H J : ℕ} (s : Hsmall Y H J)
    {t : ℝ} (hm : ¬ major Y t) (a : ℕ) :
    ((exceptions a ((Icc 1 (4 * H)).filter (hit Y J t))).card : ℝ) ≤
      21 * H / (Y : ℝ)^224 := by
  have hy : 1 ≤ Y := by
    have := s.1
    omega
  have hY : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hH : Y^224 ≤ H := by
    refine Nat.le_trans ?_ s.2.1
    exact pow_le_pow_right₀ hy (by decide : 224 ≤ (1596 : ℕ))
  apply (le_div_iff₀ (by positivity : 0 < (Y : ℝ)^224)).2
  let D := (Icc 1 (4 * H)).filter (hit Y J t)
  have hD : D.card * Y^224 ≤ 10 * H := hn s hm
  have h : (exceptions a D).card * Y^224 ≤ 21 * H := by
    calc
      _ ≤ (1 + 2 * D.card) * Y^224 := Nat.mul_le_mul_right _ (exceptions_card a D)
      _ = Y^224 + 2 * (D.card * Y^224) := by rw [add_mul, one_mul, mul_assoc]
      _ ≤ 21 * H := by omega
  exact_mod_cast h

private theorem kernel_row (hn : fewHitsGoal) (hg : geomGoal) {Y H J : ℕ}
    (s : Hsmall Y H J) {t : ℝ} (hm : ¬ major Y t) {S : Finset ℕ}
    (hs : S ⊆ Ioc H (4 * H)) {a : ℕ} (ha : a ∈ S) :
    ∑ b ∈ S, ‖minorKernel J t ((a : ℝ) - b)‖ ≤
      145 * ((H : ℝ) * J) / (Y : ℝ)^224 := by
  let B := exceptions a ((Icc 1 (4 * H)).filter (hit Y J t))
  let f := fun b : ℕ => ‖minorKernel J t ((a : ℝ) - b)‖
  have hy : 1 ≤ Y := by
    have := s.1
    omega
  have hj : 1 ≤ J := (one_le_pow₀ hy).trans s.2.2.2.1
  have hB : (S.filter (fun b => b ∈ B)) ⊆ B := fun _ hb => (mem_filter.mp hb).2
  have hBc : ((S.filter (fun b => b ∈ B)).card : ℝ) ≤ 21 * H / (Y : ℝ)^224 :=
    (Nat.cast_le.mpr (card_le_card hB)).trans (exceptions_bound hn s hm a)
  calc
    _ = (∑ b ∈ S.filter (fun b => b ∈ B), f b) +
        ∑ b ∈ S.filter (fun b => b ∉ B), f b :=
      (sum_filter_add_sum_filter_not S (fun b => b ∈ B) f).symm
    _ ≤ 21 * H / (Y : ℝ)^224 * (5 * J) + (4 * H : ℝ) * (10 * J / (Y : ℝ)^224) := by
      apply add_le_add
      · exact sum_bound hBc (by positivity) (fun _ _ => kernel_bound hj _ _)
      · apply sum_bound (small_card ((filter_subset _ _).trans hs)) (by positivity)
        intro b hb
        obtain ⟨hbS, hbB⟩ := mem_filter.mp hb
        exact kernel_regular hg s (mem_Ioc.mp (hs ha)).2 (mem_Ioc.mp (hs hbS)).2 hbB
    _ = _ := by ring

private theorem weighted_row (hn : fewHitsGoal) (hg : geomGoal) {Y H J : ℕ}
    (s : Hsmall Y H J) {t : ℝ} (hm : ¬ major Y t) {S : Finset ℕ}
    (hs : S ⊆ Ioc H (4 * H)) {z : ℕ → ℝ} (hz : ∀ a ∈ S, |z a| ≤ 10)
    {a : ℕ} (ha : a ∈ S) :
    ‖∑ b ∈ S, ((z a : ℂ) * z b) * minorKernel J t ((a : ℝ) - b)‖ ≤
      100 * (145 * ((H : ℝ) * J) / (Y : ℝ)^224) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (kernel_row hn hg s hm hs ha)
    (by norm_num : (0 : ℝ) ≤ 100))
  rw [Finset.mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (10 : ℝ) * 10 := mul_le_mul (hz a ha) (hz b hb) (abs_nonneg _) (by norm_num)
    _ = 100 := by norm_num

private theorem scale_bound {Y H J : ℕ} (s : Hsmall Y H J) :
    4 * (H : ℝ) * (100 * (145 * ((H : ℝ) * J) / (Y : ℝ)^224)) ≤
      (Y : ℝ)^6185 := by
  have hy : 58000 ≤ Y := by
    have := s.1
    omega
  have hy' : (58000 : ℝ) ≤ Y := by exact_mod_cast hy
  have h1 : (1 : ℝ) ≤ Y := by linarith only [hy']
  have hY : (0 : ℝ) < Y := lt_of_lt_of_le zero_lt_one h1
  have hH : (H : ℝ) ≤ (Y : ℝ)^1599 := by exact_mod_cast s.2.2.1
  have hHJ : (H : ℝ) * J = (Y : ℝ)^4800 := by exact_mod_cast s.2.2.2.2.2
  have h10 : (58000 : ℝ) ≤ (Y : ℝ)^10 :=
    hy'.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ (10 : ℕ)))
  rw [hHJ]
  calc
    _ = 58000 * H * (Y : ℝ)^4800 / (Y : ℝ)^224 := by ring
    _ ≤ (Y : ℝ)^10 * (Y : ℝ)^1599 * (Y : ℝ)^4800 / (Y : ℝ)^224 := by gcongr
    _ = (Y : ℝ)^6185 := by
      apply (div_eq_iff (by positivity : (Y : ℝ)^224 ≠ 0)).2
      rw [← pow_add, ← pow_add, ← pow_add]

theorem minor (hn : fewHitsGoal) (hg : geomGoal) {Y H J : ℕ} (s : Hsmall Y H J) {t : ℝ} (hm : ¬ major Y t) {S U : Finset ℕ} (hs : S ⊆ Ioc H (4*H)) (hu : U ⊆ Ioc J (4*J)) {z : ℕ → ℝ} (hz : ∀ a ∈ S, |z a| ≤ 10) :
 spec S U z t ≤ (Y:ℝ)^6185 := by
  have hU : U ⊆ range (4 * J + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (hu hj)).2)
  calc
    _ ≤ spec S (range (4 * J + 1)) z t :=
      sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)
    _ ≤ ‖(spec S (range (4 * J + 1)) z t : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ 4 * (H : ℝ) * (100 * (145 * ((H : ℝ) * J) / (Y : ℝ)^224)) := by
      rw [expand_spec]
      exact (norm_sum_le _ _).trans (sum_bound (small_card hs) (by positivity)
        (fun _ ha => weighted_row hn hg s hm hs hz ha))
    _ ≤ _ := scale_bound s

end Mx
