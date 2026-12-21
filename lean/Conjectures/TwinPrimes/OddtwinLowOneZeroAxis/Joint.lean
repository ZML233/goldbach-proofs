import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.Model
import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.Lift
import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.Row
import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.Bad

namespace AxisProof
open OddCarrier OddGoldbach Polynomial Finset Filter DswRoughEmpty DswLeastPrime
open scoped Classical
noncomputable section
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

set_option maxHeartbeats 800000 in
theorem empirical_eq (n y : ℕ) (a : 𝓚) (h : Poly) (f g : Multiset ℕ → ℝ)
    (hdeg : h - C (1-a)*X^n ∈ vectors n) :
    empirical n y a h f g = (n:ℝ)^2 / ((𝓺:ℝ)^n * EmptyPair.series h) *
      ∑ F ∈ monics n, if dswRough y (F * dswG a h F)
        then f (EmptyPair.typ F) * g (EmptyPair.typ (dswG a h F)) else 0 := by
  unfold empirical
  congr 1
  have hm : monics n = (univ.image (EmptyPair.vec n)).image (fun x : Poly => X^n+x) :=
    (dswM_eq_monics n).symm
  have hinj : Function.Injective (fun x : Poly => X^n+x) := fun _ _ he => add_left_cancel he
  rw [hm, sum_image hinj.injOn,
    sum_image (EmptyPair.vec_inj n).injOn]
  refine sum_congr rfl fun x _ => ?_
  let U := X^n + EmptyPair.vec n x
  let V := C a * U + h
  have hv : EmptyPair.vec n x ∈ vectors n := by
    rw [← dswV_eq_vectors]
    exact mem_image_of_mem (EmptyPair.vec n) (mem_univ x)
  have hu : monicAt n U := monicAt_add (monicAt_x n) (mem_vectors.mp hv)
  have hw : monicAt n V := affine_monicAt hu hdeg
  have he : (V.Monic ∧ V.natDegree = n ∧ Squarefree (U*V) ∧
      (∀ j ∈ EmptyPair.typ U, y < j) ∧ (∀ j ∈ EmptyPair.typ V, y < j)) ↔
      dswRough y (U*V) :=
    ⟨fun t => (EmptyPair.clean_pair hu.1.ne_zero hw.1.ne_zero y).mp t.2.2,
     fun t => ⟨hw.1, hw.2, (EmptyPair.clean_pair hu.1.ne_zero hw.1.ne_zero y).mpr t⟩⟩
  exact if_congr he rfl rfl

set_option maxHeartbeats 800000 in
theorem emp_shift {n : ℕ} (hn : 0 < n) (y : ℕ) (c : ℝ) (hc : 0 < c)
    (a : 𝓚) (h : Poly) (hdeg : h - C (1-a)*X^n ∈ vectors n) :
    empirical n y a h (L n c) (EmptyPair.E n c) - EmptyPair.empirical n y c a h =
      (n:ℝ)^2 / ((𝓺:ℝ)^n * EmptyPair.series h) * (-c*(c+1) * rawB n y c a h) := by
  change empirical n y a h (L n c) (EmptyPair.E n c) -
    empirical n y a h (EmptyPair.E n c) (EmptyPair.E n c) = _
  rw [empirical_eq n y a h _ _ hdeg, empirical_eq n y a h _ _ hdeg, ← mul_sub]
  congr 1
  rw [← sum_sub_distrib, rawB, mul_sum]
  refine sum_congr rfl fun F hF => ?_
  by_cases hr : dswRough y (F * dswG a h F)
  · have hnF := (mem_monics.mp hF).1.ne_zero
    have hnG := (mem_monics.mp (G_mem_monics hdeg hF)).1.ne_zero
    have hclean := (EmptyPair.clean_pair hnF hnG y).mpr hr
    have hsq := Squarefree.squarefree_of_dvd (dvd_mul_left (dswG a h F) F) hclean.1
    have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hnG).mp hsq
    have hE : EmptyPair.E n c (EmptyPair.typ (dswG a h F)) =
        -c * OddGoldbach.μ (dswG a h F) := by
      rw [EmptyPair.empty hn c _ (fun j hj => Nat.zero_lt_of_lt (hclean.2.2 j hj)),
        OddGoldbach.μ, ite_eq_left hnd, EmptyPair.typ, Multiset.card_map]
    simp only [if_pos hr, hE, L_eq n c hc]
    ring
  · simp only [if_neg hr, sub_self, mul_zero]

theorem raw_bound (c : ℝ) (hc : 0 < c) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop,
        let y := ⌊κ*(n:ℝ)⌋₊
        ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
          h - C (1-a)*X^n ∈ vectors n →
          |rawB n y c a h| ≤ 200 * κ^3 * (𝓺:ℝ)^n * OddGoldbach.avoid y h := by
  obtain ⟨k, hk, hrow⟩ := row_bound (baseChar := baseChar) c hc
  refine ⟨min (k/2) (1/2), by positivity, ?_⟩
  intro κ hκ hle
  obtain ⟨hk₁, hk₂⟩ := le_min_iff.mp hle
  filter_upwards [hrow κ hκ (by linarith), caps (baseChar := baseChar) κ hκ hk₂] with n hr hb
  intro y a ha h hh ht
  have h₁ := lift_bound (n := n) (y := y) hc ha ht
  have h₂ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hr a ha h hh ht))
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one] at h₂
  have hu := (abs_sub_le (rawB n y c a h) (∑ v ∈ range (n+1), row n y c a h v) 0)
  rw [sub_zero, sub_zero] at hu
  exact hu.trans ((add_le_add h₁ h₂).trans (hb a ha h hh ht))

set_option maxHeartbeats 1200000 in
theorem joint (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        let y := min ⌊κ*(n:ℝ)⌋₊ (n-1)
        |(n:ℝ)^2 / ((𝓺:ℝ)^n * EmptyPair.series h) * (-c*(c+1) * rawB n y c (s:𝓚) h) -
           (c+1) * model n y (B n c) * EmptyPair.model n y c| ≤ ε := by
  obtain ⟨k₁, hk₁, hraw⟩ := raw_bound (baseChar := baseChar) c hc
  obtain ⟨k₂, hk₂, hmodel⟩ := modelB_limit c (ε/2/(c+1)) hc (by positivity)
  obtain ⟨k₃, hk₃, hempty⟩ := EmptyPair.model_limit c 1 hc one_pos
  refine ⟨min (min k₁ k₂) (min k₃ (min (1/2) ((ε/2)/(400*c*(c+1))))), by positivity, ?_⟩
  intro κ hκ hle
  obtain ⟨⟨h₁, h₂⟩, h₃, hhalf, hscale⟩ := (show
      (κ ≤ k₁ ∧ κ ≤ k₂) ∧ κ ≤ k₃ ∧ κ ≤ 1/2 ∧ κ ≤ (ε/2)/(400*c*(c+1))
      from by simpa only [le_min_iff] using hle)
  obtain ⟨A, hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [hraw κ hκ h₁, hmodel κ hκ h₂, hempty κ hκ h₃,
    eventually_ge_atTop A, eventually_ge_atTop 2] with n hr hm h0 hn hn₂
  refine ⟨by omega, ?_⟩
  intro s h hgood
  obtain ⟨hh, ht⟩ := hgood
  have hd : h - C (1-(s:𝓚))*X^n ∈ vectors n := mem_vectors.mpr (mem_degreeLT.mp ht)
  let y := ⌊κ*(n:ℝ)⌋₊
  have hy : 1 ≤ y := by
    apply Nat.le_floor
    have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hn)
    rw [div_lt_iff₀ hκ] at u
    rw [Nat.cast_one, mul_comm]
    exact u.le
  have hsmall : 2*y ≤ n := by
    have hv : (y:ℝ) ≤ κ*n := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α:=ℝ) n)
    exact_mod_cast (show (2:ℝ)*y ≤ n by linarith)
  have hz : min ⌊κ*(n:ℝ)⌋₊ (n-1) = y := min_eq_left (show y ≤ n-1 by omega)
  have hs := hr (s:𝓚) s.ne_zero h hh hd
  rw [avoid_eq] at hs
  have htail : 5/8 * singular y h ≤ EmptyPair.series h := by
    rw [EmptyPair.series_eq h hh (singular_tendsto hh)]
    exact above_cutoff hh hy
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hqn : 0 < (𝓺:ℝ)^n := pow_pos order_pos_real _
  have hraw' := EmptyPair.normalized (c:=1) hn' hκ hqn (by norm_num : (0:ℝ) < 200)
    (singular_pos y h) (euler_pos y) (Nat.lt_floor_add_one _).le (euler_upper y) htail hs
  simp only [one_pow, one_mul, mul_one] at hraw'
  have he₁ : |(n:ℝ)^2 / ((𝓺:ℝ)^n * EmptyPair.series h) *
      (-c*(c+1) * rawB n y c (s:𝓚) h)| ≤ ε/2 := by
    rw [mul_left_comm, abs_mul, abs_mul (-c), abs_neg, abs_of_pos hc,
      abs_of_pos (by positivity : 0 < c+1)]
    refine (mul_le_mul_of_nonneg_left hraw' (by positivity : 0 ≤ c*(c+1))).trans ?_
    have hb := (le_div_iff₀ (by positivity : 0 < 400*c*(c+1))).mp hscale
    linarith only [hb]
  rw [hz] at hm h0
  have he₂ : |(c+1) * model n y (B n c) * EmptyPair.model n y c| ≤ ε/2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c+1)]
    refine (mul_le_of_le_one_right (by positivity) h0).trans ?_
    exact (le_div_iff₀' (by positivity : 0 < c+1)).mp hm
  dsimp only
  rw [hz]
  exact (abs_sub _ _).trans (by linarith only [he₁, he₂])

end
end AxisProof
