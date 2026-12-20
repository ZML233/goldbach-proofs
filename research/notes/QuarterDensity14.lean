import QuarterMatch14
namespace QuarterFifth.Dyadic11
open Finset Filter Mass12 ArithmeticFunction
open scoped Classical
noncomputable section
def sift14 (N B : ℕ) := (Icc 1 N).filter fun m => ∀ p : ℕ, p.Prime → p ∣ m → B < p
def reciprocal14 (N B : ℕ) := ∑ m ∈ sift14 N B, (m:ℝ)⁻¹

theorem product14 (N B : ℕ) :
    reciprocal14 N B * (harmonic B : ℝ) ≤ 1 + Real.log (N*B : ℕ) := by
  have hh (b : ℕ) : (harmonic b : ℝ) = ∑ a ∈ Icc 1 b, (a:ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  refine le_trans ?_ (harmonic_le_one_add_log (N*B))
  unfold reciprocal14
  rw [hh,hh,sum_mul_sum,← sum_product (f := fun z : ℕ × ℕ => (z.1:ℝ)⁻¹ * (z.2:ℝ)⁻¹)]
  refine sum_le_sum_of_injOn (fun z => z.1*z.2) ?_ ?_ (by intros; simp [mul_comm]) (by intros; positivity)
  · have aux (x y : ℕ × ℕ) (hx : x ∈ sift14 N B ×ˢ Icc 1 B)
        (hy : y ∈ sift14 N B ×ˢ Icc 1 B) (he : x.1*x.2 = y.1*y.2) : x.1 ∣ y.1 := by
      have hc : x.1.Coprime y.2 := by
        apply Nat.coprime_of_dvd
        intro p hp dx dy
        have hb := mem_Icc.mp (mem_product.mp hy).2
        exact (not_lt.mpr ((Nat.le_of_dvd hb.1 dy).trans hb.2))
          ((mem_filter.mp (mem_product.mp hx).1).2 p hp dx)
      apply hc.dvd_of_dvd_mul_right
      rw [← he]
      exact dvd_mul_right _ _
    intro x hx y hy he
    have eq := Nat.dvd_antisymm (aux x y hx hy he) (aux y x hy hx he.symm)
    change x.1*x.2 = y.1*y.2 at he
    rw [← eq] at he
    exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left
      (mem_Icc.mp (mem_filter.mp (mem_product.mp hx).1).1).1 he)
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨a,b⟩ := mem_product.mp hx
    obtain ⟨p,q⟩ := mem_Icc.mp (mem_filter.mp a).1
    obtain ⟨r,s⟩ := mem_Icc.mp b
    exact mem_Icc.mpr ⟨Nat.mul_pos p r,Nat.mul_le_mul q s⟩

theorem logWeight14 (N B : ℕ) :
    ∑ n ∈ sift14 N B, Real.log n ≤ (Real.log 4+4) * N * reciprocal14 N B := by
  let S := sift14 N B
  let pairs := S.sigma fun n => n.divisors
  let target := S.sigma fun m => Icc 0 (N/m)
  have cost (m : ℕ) : ∑ d ∈ Icc 0 (N/m), vonMangoldt d ≤
      (Real.log 4+4) * N * (m:ℝ)⁻¹ := by
    have h := Chebyshev.psi_le_const_mul_self (x := ((N/m:ℕ):ℝ)) (by positivity)
    rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
    refine h.trans ?_
    rw [mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le
      (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  have he : ∑ x ∈ pairs, vonMangoldt x.2 ≤ ∑ x ∈ target, vonMangoldt x.2 := by
    let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1/x.2,x.2⟩
    have recov (x : Σ _ : ℕ, ℕ) (hx : x ∈ pairs) : (f x).1*(f x).2 = x.1 :=
      Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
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
      obtain ⟨hm,_⟩ := mem_sigma.mp hx
      obtain ⟨hi,hr⟩ := mem_filter.mp hm
      obtain ⟨hn,hu⟩ := mem_Icc.mp hi
      have he := recov x hx
      have hp : 0 < (f x).1 := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at he; omega)
      have hd : (f x).1 ∣ x.1 := ⟨_,he.symm⟩
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_of_dvd hn hd).trans hu⟩,
        fun p pr d => hr p pr (d.trans hd)⟩, mem_Icc.mpr ⟨Nat.zero_le _,?_⟩⟩
      exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm,he]; exact hu)
  unfold pairs target at he
  rw [sum_sigma,sum_sigma] at he
  simp only [vonMangoldt_sum] at he
  unfold reciprocal14
  rw [mul_sum]
  exact he.trans (sum_le_sum fun m _ => cost m)

private theorem four14 : Real.log 4 < 1.4 := by
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

theorem density14 (N : ℕ) (hn : 0 < N) (hl : 100 ≤ Real.log N) :
    ((candidates14 N).card : ℝ) ≤ 100*N / Real.log N := by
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
  have hlow : 3/50 * Real.log N ≤ (harmonic B : ℝ) := by
    have he : B+1 = base12 N := by unfold B; omega
    rw [← Real.log_rpow hp]
    exact (Real.log_le_log (by positivity) hbase).trans (by
      simpa only [he] using log_add_one_le_harmonic B)
  have hrec : reciprocal14 N B ≤ 18 := by
    have h := product14 N B
    rw [Nat.cast_mul,Real.log_mul hp.ne' hbp.ne'] at h
    have hu := Real.log_le_log hbp hsmall
    rw [Real.log_rpow hp] at hu
    apply le_of_mul_le_mul_right _ (show 0 < (harmonic B : ℝ) by linarith)
    linarith only [h,hu,hl,hlow]
  have sub : candidates14 N ⊆ sift14 N B := by
    intro n hm
    obtain ⟨hi,_,_,hs,_⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hi,?_⟩
    intro p pr hd
    apply lt_of_lt_of_le _ (Nat.minFac_le_of_dvd pr.two_le hd)
    have hb : B^50 ≤ N^3 := by
      have he := pow_le_pow_left₀ (by positivity) hsmall 50
      rw [← Real.rpow_mul_natCast hp.le,show (3/50:ℝ)*↑(50:ℕ) = ↑(3:ℕ) by norm_num,
        Real.rpow_natCast] at he
      exact_mod_cast he
    exact (Nat.pow_lt_pow_iff_left (by decide : 50 ≠ 0)).mp (hb.trans_lt hs)
  have low : (candidates14 N).card * (0.98 * Real.log N) ≤
      ∑ n ∈ sift14 N B, Real.log n := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun n hm _ =>
      Real.log_nonneg (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hm).1).1)))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro n hm
    obtain ⟨hi,hw,_⟩ := mem_filter.mp hm
    have hn' : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hi).1
    have he := Real.log_le_log hp (show (N:ℝ) ≤ 4*n by exact_mod_cast hw)
    rw [Real.log_mul (by norm_num) hn'.ne'] at he
    linarith only [four14,he,hl]
  have hcost : (Real.log 4+4) * N * reciprocal14 N B ≤ 5.4 * N * 18 := by
    have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    exact (mul_le_mul_of_nonneg_left hrec (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [four14] : Real.log 4 + 4 ≤ 5.4) hp.le) (by norm_num))
  rw [le_div_iff₀ hL]
  linarith only [hp,low.trans ((logWeight14 N B).trans hcost)]

theorem total14 (N : ℕ) (hn : 0 < N) (hl : 100 ≤ Real.log N) :
    total N (canonical12 N (cutoff14 N)) ≤ 1000*N / Real.log N := by
  refine (sharpMass14 hn (threshold14 hn)).trans ?_
  exact (mul_le_mul_of_nonneg_left (density14 N hn hl)
    (by norm_num : (0:ℝ) ≤ 10)).trans_eq (by ring)

def leastStrip14 (N : ℕ) := (Icc 1 N).filter fun s =>
  s.Prime ∧ N^3 < s^50 ∧ s^100 < N^9

theorem split14 (N X : ℕ) (hn : 0 < N) (hx : N^41 ≤ (X+1)^100) :
    total N (canonical12 N X) =
      ∑ s ∈ leastStrip14 N, ∑ n ∈ candidates14 N with n.minFac = s, canonical12 N X n := by
  have h : ∀ n ∈ candidates14 N, n.minFac ∈ leastStrip14 N := by
    intro n hm
    obtain ⟨hi,_,_,hl,hu,_⟩ := mem_filter.mp hm
    obtain ⟨hp,hq⟩ := mem_Icc.mp hi
    have ne : n ≠ 1 := by
      intro he
      rw [he,Nat.minFac_one,one_pow] at hl
      exact (not_lt.mpr (one_le_pow₀ hn)) hl
    have pr := Nat.minFac_prime ne
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,(Nat.le_of_dvd hp (Nat.minFac_dvd n)).trans hq⟩,
      pr,hl,hu⟩
  rw [sum_fiberwise_of_maps_to h]
  symm
  apply sum_subset (filter_subset _ _)
  intro n hi ho
  exact Classical.byContradiction fun hc => ho (support14 hn hx hc hi)

end
end QuarterFifth.Dyadic11
