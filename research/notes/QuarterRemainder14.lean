import QuarterWindow14
namespace QuarterFifth.Dyadic11
open Finset Filter Mass12
open scoped Classical
noncomputable section

variable {N X B s v : ℕ} {P : Finset ℕ}

theorem actualRem14 (hv : 0 < v) (hs : 2 ≤ s) (hp : P ∈ parents N B v)
    (ha : allowed N X v P s) :
    v / prodPair P ∈ remSet14 N (s*prodPair P) s := by
  have hd := (parent_dvd hp).2
  have he := Nat.mul_div_cancel' hd
  have hprod : 0 < prodPair P := Nat.pos_of_dvd_of_pos hd hv
  have hm : 0 < v / prodPair P := Nat.div_pos (Nat.le_of_dvd hv hd) hprod
  have hh : 4 * (s*prodPair P) * (v/prodPair P) = 4*(s*v) := by
    rw [mul_assoc,mul_assoc,he]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,?_⟩,?_⟩,hh.symm ▸ ha.1⟩
  · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,hh]
    exact ha.2.1
  · intro p pr h
    have := ha.2.2.2.2.2 p (Nat.mem_primeFactors.mpr ⟨pr,h,hm.ne'⟩)
    omega

private theorem exponent14 {a b i j : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (h : a^i ≤ b^j) : (i:ℝ)*Real.log a ≤ (j:ℝ)*Real.log b := by
  rw [← Real.log_pow,← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem actualCost14 (hn : 0 < N) (hv : 0 < v) (hl : 500 ≤ Real.log N)
    (hg : gate N s = true) (hp : P ∈ parents N B v)
    (ha : allowed N (cutoff14 N) v P s) :
    ((remSet14 N (s*prodPair P) s).card:ℝ)*Real.log N ≤ 23.1*N/(s*prodPair P : ℕ) := by
  obtain ⟨pr,_,lo,hi⟩ := of_decide_eq_true hg
  have hd : 0 < prodPair P := Nat.pos_of_dvd_of_pos (parent_dvd hp).2 hv
  have hx := (threshold14 hn).trans (Nat.pow_le_pow_left ha.2.2.1 100)
  apply remBound14 hn (Nat.mul_pos pr.pos hd) pr.two_le hl
  · have h := exponent14 hn pr.pos lo.le
    norm_num at h
    linarith
  · have h := exponent14 hn (Nat.mul_pos pr.pos hd) hx
    norm_num at h
    rw [Nat.cast_mul]
    linarith
  · have hb : (prodPair P)^5 ≤ N^2 := by
      unfold prodPair
      rw [← prod_pow,← (parent_dvd hp).1,← prod_const]
      exact prod_le_prod (fun a h => ((mem_filter.mp hp).2 a h).1)
    have h := exponent14 pr.pos hn hi.le
    have h' := exponent14 hd hn hb
    norm_num at h h'
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast pr.ne_zero) (by positivity)]
    linarith

/-- Sifting one more prime. The quotient may still be divisible by p. -/
theorem buchstabStep14 {M p : ℕ} (hp : p.Prime) :
    (sift14 M (p-1)).card = (sift14 M p).card + (sift14 (M/p) (p-1)).card := by
  let T := (sift14 M (p-1)).filter (fun n => p ∣ n)
  have he : (sift14 M (p-1)).filter (fun n => ¬p ∣ n) = sift14 M p := by
    ext n
    simp only [sift14,mem_filter]
    constructor
    · rintro ⟨⟨hi,hr⟩,h⟩
      refine ⟨hi,fun q pr hd => ?_⟩
      have := hr q pr hd
      have ne : p ≠ q := fun eq => h (eq.symm ▸ hd)
      omega
    · rintro ⟨hi,hr⟩
      exact ⟨⟨hi,fun q pr hd => by have := hr q pr hd; omega⟩,
        fun hd => (lt_irrefl p) (hr p hp hd)⟩
  have eq : T = (sift14 (M/p) (p-1)).image (fun m => m*p) := by
    ext n
    constructor
    · intro hm
      obtain ⟨ha,hd⟩ := mem_filter.mp hm
      obtain ⟨hi,hr⟩ := mem_filter.mp ha
      obtain ⟨hn,hu⟩ := mem_Icc.mp hi
      refine mem_image.mpr ⟨n/p,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos,Nat.div_le_div_right hu⟩,?_⟩,
        Nat.div_mul_cancel hd⟩
      intro q pr hq
      exact hr q pr (hq.trans ⟨p,(Nat.div_mul_cancel hd).symm⟩)
    · intro hm
      obtain ⟨m,h,rfl⟩ := mem_image.mp hm
      obtain ⟨hi,hr⟩ := mem_filter.mp h
      obtain ⟨hn,hu⟩ := mem_Icc.mp hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hn hp.pos,(Nat.le_div_iff_mul_le hp.pos).mp hu⟩,?_⟩,dvd_mul_left p m⟩
      intro q pr hd
      rcases pr.dvd_mul.mp hd with d|d
      · exact hr q pr d
      · rw [((Nat.dvd_prime hp).mp d).resolve_left pr.ne_one]
        exact Nat.sub_lt hp.pos (by decide)
  have hc : T.card = (sift14 (M/p) (p-1)).card := by
    rw [eq,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)]
  rw [← he,← hc,add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm

end
end QuarterFifth.Dyadic11
