import QuarterDensity14
namespace QuarterFifth.Dyadic11
open Finset Filter Mass12 ArithmeticFunction
open scoped Classical
noncomputable section

private theorem fourBound14 : Real.log 4 < 1.39 := by
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

theorem psiLarge14 {x : ℝ} (hp : 0 < x) (hl : 30 ≤ Real.log x) :
    Chebyshev.psi x ≤ 1.4 * x := by
  have ho : 1 ≤ x := by
    by_contra! he
    linarith [Real.log_nonpos hp.le he.le]
  let y := Real.sqrt (Real.sqrt x)
  have hy : 0 < y := by unfold y; positivity
  have he : y^2 = Real.sqrt x := Real.sq_sqrt (by positivity)
  have hx : x = (y^2)^2 := by rw [he,Real.sq_sqrt hp.le]
  have hlog : Real.log x = 4 * Real.log y := by
    calc
      _ = Real.log ((y^2)^2) := congrArg Real.log hx
      _ = _ := by rw [Real.log_pow, Real.log_pow]; norm_num; ring
  have hy' : 800 ≤ y := by
    have hh : Real.log 800 ≤ 7 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 800) (by norm_num : (800:ℝ) ≤ 2^10)
      rw [Real.log_pow] at h
      norm_num at h
      linarith [Real.log_two_lt_d9]
    exact (Real.log_le_log_iff (by norm_num) hy).mp (by linarith)
  have hsmall : 2 * Real.sqrt x * Real.log x ≤ 0.01 * x := by
    have hb : Real.log x ≤ 4*y := by linarith [Real.log_le_sub_one_of_pos hy]
    rw [← he]
    calc
      _ ≤ 2*y^2*(4*y) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ 0.01 * (y^2)^2 := by nlinarith [mul_le_mul_of_nonneg_right hy' (show 0 ≤ y^3 by positivity)]
      _ = _ := by rw [← hx]
  exact (Chebyshev.psi_le ho).trans (by
    linarith only [hsmall,mul_le_mul_of_nonneg_right fourBound14.le hp.le])

theorem logWindow14 (N B : ℕ) (hb : 30 ≤ Real.log (B+1 : ℕ)) :
    ∑ n ∈ sift14 N B, Real.log n ≤ 1.4 * N * reciprocal14 N B := by
  let S := sift14 N B
  let pairs := S.sigma fun n => n.divisors.erase 1
  let target := S.sigma fun m => (Icc 0 (N/m)).filter (fun d => B < d)
  have cost (m : ℕ) : ∑ d ∈ (Icc 0 (N/m)).filter (fun d => B < d), vonMangoldt d ≤
      1.4 * N * (m:ℝ)⁻¹ := by
    by_cases he : B < N/m
    · have hl : 30 ≤ Real.log ((N/m:ℕ):ℝ) := hb.trans
        (Real.log_le_log (by positivity) (by exact_mod_cast (show B+1 ≤ N/m from he)))
      have h := psiLarge14 (by exact_mod_cast (show 0 < N/m by omega)) hl
      rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)).trans (h.trans ?_)
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    · have hz : ((Icc 0 (N/m)).filter (fun d => B < d)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro d hd
        exact he ((mem_filter.mp hd).2.trans_le (mem_Icc.mp (mem_filter.mp hd).1).2)
      rw [hz,sum_empty]
      positivity
  have he : ∑ x ∈ pairs, vonMangoldt x.2 ≤ ∑ x ∈ target, vonMangoldt x.2 := by
    let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1/x.2,x.2⟩
    have recov (x : Σ _ : ℕ, ℕ) (hx : x ∈ pairs) : (f x).1*(f x).2 = x.1 :=
      Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_erase.mp (mem_sigma.mp hx).2).2).1
    refine sum_le_sum_of_injOn f ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => vonMangoldt_nonneg)
    · rintro ⟨n,d⟩ hx ⟨m,e⟩ hy eq
      have h := recov _ hx
      rw [eq, recov _ hy] at h
      have hd := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) eq
      change m = n at h
      change d = e at hd
      rw [h,hd]
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨hm,hdv⟩ := mem_sigma.mp hx
      obtain ⟨hi,hr⟩ := mem_filter.mp hm
      obtain ⟨hn,hu⟩ := mem_Icc.mp hi
      have he := recov x hx
      have hp : 0 < (f x).1 := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at he; omega)
      have hd : (f x).1 ∣ x.1 := ⟨_,he.symm⟩
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_of_dvd hn hd).trans hu⟩,
        fun p pr d => hr p pr (d.trans hd)⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,?_⟩,?_⟩⟩
      · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm,he]; exact hu)
      · obtain ⟨hne,hdiv⟩ := mem_erase.mp hdv
        obtain ⟨p,pr,dp⟩ := Nat.exists_prime_and_dvd hne
        have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdiv).1 hn
        exact (hr p pr (dp.trans (Nat.mem_divisors.mp hdiv).1)).trans_le (Nat.le_of_dvd hdpos dp)
  unfold pairs target at he
  rw [sum_sigma,sum_sigma] at he
  have hsum (n : ℕ) : ∑ d ∈ n.divisors.erase 1, vonMangoldt d = Real.log n := by
    rw [← vonMangoldt_sum]
    apply sum_subset (erase_subset _ _)
    intro d hd ho
    have he : d = 1 := Classical.byContradiction fun h => ho (mem_erase.mpr ⟨h,hd⟩)
    simp [he]
  simp only [hsum] at he
  unfold reciprocal14
  rw [mul_sum]
  exact he.trans (sum_le_sum fun m _ => cost m)

theorem region14 {M B : ℕ} {L k r : ℝ} (A : Finset ℕ) (hm : 0 < M) (hb : 0 < B)
    (hl : 500 ≤ L) (hs : 0.06*L ≤ Real.log (B+1 : ℕ))
    (hr : 1 ≤ r) (hu : 1 + Real.log M ≤ (r-1)*(0.06*L))
    (_hk : 0 < k) (sub : A ⊆ sift14 M B)
    (low : ∀ n ∈ A, k*L ≤ Real.log n) :
    (A.card:ℝ) * (k*L) ≤ 1.4 * M * r := by
  have hv := hs.trans (log_add_one_le_harmonic B)
  have ht : Real.log B ≤ (harmonic B : ℝ) :=
    (Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ B))).trans
      (log_add_one_le_harmonic B)
  have hrec : reciprocal14 M B ≤ r := by
    have h := product14 M B
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
    apply le_of_mul_le_mul_right _ (show 0 < (harmonic B : ℝ) by linarith)
    linarith only [h,ht,hu,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hr)]
  refine le_trans ?_ ((logWindow14 M B (by linarith)).trans
    (mul_le_mul_of_nonneg_left hrec (by positivity)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun n hn _ =>
    Real.log_nonneg (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).1)))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum low

def remSet14 (N d s : ℕ) :=
  (sift14 (3*N/(4*d)) (s-1)).filter fun m => N ≤ 4*d*m

theorem remBound14 {N d s : ℕ} (hn : 0 < N) (hd : 0 < d) (hs : 2 ≤ s)
    (hl : 500 ≤ Real.log N) (ht : 0.06*Real.log N ≤ Real.log s)
    (hlo : 0.41*Real.log N ≤ Real.log d) (hhi : Real.log d ≤ 0.49*Real.log N) :
    ((remSet14 N d s).card:ℝ) * Real.log N ≤ 23.1 * N / d := by
  let M := 3*N/(4*d)
  have hp : (0:ℝ) < N := by positivity
  have hdp : (0:ℝ) < d := by positivity
  have hx : (M:ℝ) ≤ 3*N/(4*(d:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le (m := 3*N) (n := 4*d) (α := ℝ))
  by_cases hM : M = 0
  · have he : remSet14 N d s = ∅ := by
      unfold remSet14 sift14
      change 3*N/(4*d) = 0 at hM
      simp [hM]
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have pm := Nat.pos_of_ne_zero hM
  have hu : 1 + Real.log M ≤ (11-1)*(0.06*Real.log N) := by
    have hm : (M:ℝ)*d ≤ N := by linarith [(le_div_iff₀ (by positivity)).mp hx]
    have he := Real.log_le_log (by positivity) hm
    rw [Real.log_mul (by positivity) hdp.ne'] at he
    linarith
  have low (m : ℕ) (hm : m ∈ remSet14 N d s) : 0.5*Real.log N ≤ Real.log m := by
    obtain ⟨hi,hw⟩ := mem_filter.mp hm
    have hmp : 0 < m := (mem_Icc.mp (mem_filter.mp hi).1).1
    have he := Real.log_le_log hp (show (N:ℝ) ≤ 4*d*m by exact_mod_cast hw)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hdp.ne'] at he
    linarith only [he,hl,hhi,fourBound14]
  have hh := region14 (B := s-1) (remSet14 N d s) pm (by omega) hl
    (by rw [Nat.sub_add_cancel (by omega)]; exact ht) (by norm_num) hu
    (by norm_num : (0:ℝ) < 0.5) (filter_subset _ _) low
  rw [le_div_iff₀ hdp]
  linarith only [mul_le_mul_of_nonneg_right hh hdp.le, (le_div_iff₀ (by positivity)).mp hx]

theorem densityWindow14 (N : ℕ) (hn : 0 < N) (hl : 500 ≤ Real.log N) :
    ((candidates14 N).card : ℝ) ≤ 19.3*N / Real.log N := by
  let B := base12 N - 1
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hL : 0 < Real.log N := by linarith
  have ho : (1:ℝ) < N := by
    by_contra! he
    exact (not_le.mpr hL) (Real.log_nonpos hp.le he)
  have hbase : (N:ℝ)^(3/50:ℝ) ≤ base12 N := Nat.le_ceil _
  have h2 : 2 ≤ base12 N := by
    exact_mod_cast (Real.one_lt_rpow ho (by norm_num : (0:ℝ) < 3/50)).trans_le hbase
  have hB : 0 < B := by unfold B; omega
  have hbp : (0:ℝ) < B := by exact_mod_cast hB
  have hsmall : (B:ℝ) ≤ (N:ℝ)^(3/50:ℝ) := by
    unfold B
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    unfold base12
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^(3/50:ℝ))]
  let M := 3*N/4
  have h4 : 4 ≤ N := by
    by_contra! h
    have he := Real.log_le_log hp (show (N:ℝ) ≤ 4 by exact_mod_cast h.le)
    linarith only [he,hl,fourBound14]
  have hm : 0 < M := by unfold M; omega
  have hM : (M:ℝ)*4 ≤ 3*N := by exact_mod_cast (show M*4 ≤ 3*N by unfold M; omega)
  have hlow : 0.06 * Real.log N ≤ Real.log (B+1 : ℕ) := by
    have he : B+1 = base12 N := by unfold B; omega
    rw [he,show (0.06:ℝ) = 3/50 by norm_num, ← Real.log_rpow hp]
    exact Real.log_le_log (by positivity) hbase
  have hu : 1 + Real.log M ≤ (18-1)*(0.06*Real.log N) := by
    have he := Real.log_le_log (by positivity : (0:ℝ) < M) (show (M:ℝ) ≤ N by linarith)
    linarith
  have sub : candidates14 N ⊆ sift14 M B := by
    intro n hm
    obtain ⟨hi,_,hw,hs,_⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,by unfold M; omega⟩,?_⟩
    intro p pr hd
    apply lt_of_lt_of_le _ (Nat.minFac_le_of_dvd pr.two_le hd)
    have hb : B^50 ≤ N^3 := by
      have he := pow_le_pow_left₀ (by positivity) hsmall 50
      rw [← Real.rpow_mul_natCast hp.le,show (3/50:ℝ)*↑(50:ℕ) = ↑(3:ℕ) by norm_num,
        Real.rpow_natCast] at he
      exact_mod_cast he
    exact (Nat.pow_lt_pow_iff_left (by decide : 50 ≠ 0)).mp (hb.trans_lt hs)
  have low (n : ℕ) (hm : n ∈ candidates14 N) : 0.98 * Real.log N ≤ Real.log n := by
    obtain ⟨hi,hw,_⟩ := mem_filter.mp hm
    have hn' : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hi).1
    have he := Real.log_le_log hp (show (N:ℝ) ≤ 4*n by exact_mod_cast hw)
    rw [Real.log_mul (by norm_num) hn'.ne'] at he
    linarith only [fourBound14,he,hl]
  have he := region14 _ hm hB hl hlow (by norm_num) hu (by norm_num : (0:ℝ) < 0.98) sub low
  rw [le_div_iff₀ hL]
  linarith only [hp,he,hM]

theorem totalWindow14 (N : ℕ) (hn : 0 < N) (hl : 500 ≤ Real.log N) :
    total N (canonical12 N (cutoff14 N)) ≤ 193*N / Real.log N := by
  refine (sharpMass14 hn (threshold14 hn)).trans ?_
  exact (mul_le_mul_of_nonneg_left (densityWindow14 N hn hl)
    (by norm_num : (0:ℝ) ≤ 10)).trans_eq (by ring)

end
end QuarterFifth.Dyadic11
