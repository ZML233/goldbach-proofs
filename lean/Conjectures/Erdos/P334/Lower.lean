import Conjectures.Erdos.P334.Form

/- Lower bound for the reference sum and extraction of both smooth summands.
   The congruence and membership lemmas
   are from KcTargetThm12Existence.InteriorArithmetic via PD334.Sieve. -/
noncomputable section
open Finset KcSieveParameters KcSieveInterior
open scoped Classical

namespace PD334

def box (S : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Ioc M (2*M)).filter (clean S)

def marked (N : ℕ) (A D : Finset ℕ) (m n : ℕ) : ℝ :=
  ∑ a ∈ A.filter (fun a => a ∣ N - m*n), kernel N D ((N - m*n) / a)

def reference (N M B : ℕ) (S A D : Finset ℕ) : ℝ :=
  ∑ m ∈ box S M, ∑ n ∈ box S B, marked N A D m n

lemma unit_sieve_lower {ζ ν H : ℝ} {N : ℕ} (E : Estimates ζ ν H N)
    (Q r M : ℕ) (hQ : 0 < Q) (hr : r.Coprime Q)
    (W : ℝ) (hden : ∀ P ⊆ sieveSet ζ N, W ≤ density P)
    (hsmall : (M : ℝ) / Q * Real.log (N : ℝ) ^ (-H) + (N : ℝ) ^ ν ≤
       (M : ℝ) / Q * W / 2) :
    (M : ℝ) / Q * W / 2 ≤ ((sifted (sieveSet ζ N) Q r M (2*M)).card : ℝ) := by
  let S := sieveSet ζ N
  let P := away S Q
  have hP : P ⊆ sieveSet ζ N := filter_subset _ _
  have hav : clean P Q := fun _ hp => (mem_filter.mp hp).2
  have hr' : ∀ p ∈ S, p ∣ Q → ¬ p ∣ r := by
    intro p hp hq hpr
    exact (sieve_primes E p hp).1.ne_one (Nat.eq_one_of_dvd_coprimes hr hpr hq)
  have heq : sifted S Q r M (2*M) = sifted P Q r M (2*M) := by
    ext m
    simp only [sifted, mem_filter]
    exact and_congr_right fun _ => and_congr_right fun hm => clean_away hr' hm
  have hd := hden P hP
  have h := class_sieve E hP Q r M (2*M) hQ (by omega) hav
  rw [show 2*M - M = M by omega, abs_le] at h
  rw [heq]
  linarith [h.1, mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (M : ℝ) / Q)]

lemma box_lower {ζ ν H : ℝ} {N : ℕ} (E : Estimates ζ ν H N)
    (B : ℕ) (W : ℝ) (hden : ∀ P ⊆ sieveSet ζ N, W ≤ density P)
    (hsmall : (B : ℝ) * Real.log (N : ℝ) ^ (-H) + (N : ℝ) ^ ν ≤ (B : ℝ) * W / 2) :
    (B : ℝ) * W / 2 ≤ ((box (sieveSet ζ N) B).card : ℝ) := by
  have hs := unit_sieve_lower E 1 1 B (by decide) (by decide) W hden (by simpa using hsmall)
  simpa [sifted, box, Nat.mod_one] using hs

lemma progression_lower {ζ ν H : ℝ} {N : ℕ} (E : Estimates ζ ν H N)
    (M n Q : ℕ) (hQ : 0 < Q) (hn : n.Coprime Q) (hN : N.Coprime Q)
    (hmn : ∀ m ∈ Ioc M (2*M), m*n < N)
    (W : ℝ) (hden : ∀ P ⊆ sieveSet ζ N, W ≤ density P)
    (hsmall : (M : ℝ) / Q * Real.log (N : ℝ) ^ (-H) + (N : ℝ) ^ ν ≤
       (M : ℝ) / Q * W / 2) :
    (M : ℝ) / Q * W / 2 ≤
      (((box (sieveSet ζ N) M).filter (fun m => Q ∣ N - m*n)).card : ℝ) := by
  obtain ⟨r, hr, he⟩ := sieveP_class N n Q hQ hn hN
  have heq : (box (sieveSet ζ N) M).filter (fun m => Q ∣ N - m*n) =
      sifted (sieveSet ζ N) Q r M (2*M) := by
    ext m
    simp only [box, sifted, mem_filter]
    by_cases hm : m ∈ Ioc M (2*M)
    · have hnm : n*m ≤ N := by rw [Nat.mul_comm]; exact (hmn m hm).le
      rw [Nat.mul_comm m n, he m hnm]
      tauto
    · tauto
  rw [heq]
  exact unit_sieve_lower E Q r M hQ hr W hden hsmall

lemma sum_marked_eq (N n : ℕ) (X A D : Finset ℕ) (hA : ∀ a ∈ A, 0 < a)
    (hmn : ∀ m ∈ X, m*n < N) :
    ∑ m ∈ X, marked N A D m n =
      ∑ a ∈ A, ∑ d ∈ D, ((X.filter (fun m => a*d ∣ N - m*n)).card : ℝ) := by
  calc
    _ = ∑ m ∈ X, ∑ a ∈ A, ∑ d ∈ D, if a*d ∣ N - m*n then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun m hm => kernel_expand D A hA ?_
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hmn m hm), Nat.sub_le _ _⟩
    _ = _ := by
      simp only [Finset.natCast_card_filter]
      exact Finset.sum_comm_cycle.symm

/-- All analytic inputs have now been reduced to one lower count per (n,a,d)
    and the count of the short box. Both are supplied by the previous lemmas. -/
theorem reference_lower (N M B : ℕ) (S A D : Finset ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hA : ∀ a ∈ A, 0 < a)
    (hmn : ∀ m ∈ box S M, ∀ n ∈ box S B, m*n < N)
    (hB : (B : ℝ) * W / 2 ≤ ((box S B).card : ℝ))
    (hcount : ∀ n ∈ box S B, ∀ a ∈ A, ∀ d ∈ D,
      (M : ℝ) / ((a*d : ℕ) : ℝ) * W / 2 ≤
        (((box S M).filter (fun m => a*d ∣ N - m*n)).card : ℝ)) :
    (M : ℝ) * B * W^2 * mass A * mass D / 4 ≤ reference N M B S A D := by
  have hsum : ∀ n ∈ box S B,
      (M : ℝ) * W / 2 * mass A * mass D ≤ ∑ m ∈ box S M, marked N A D m n := by
    intro n hn
    rw [sum_marked_eq N n (box S M) A D hA (fun m hm => hmn m hm n hn)]
    calc
      _ = ∑ a ∈ A, ∑ d ∈ D, (M : ℝ) / ((a*d : ℕ) : ℝ) * W / 2 := by
        unfold mass
        rw [Finset.mul_sum A _ ((M : ℝ) * W / 2), Finset.sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [Nat.cast_mul, div_eq_mul_inv (M : ℝ), mul_inv_rev, one_div, one_div]
        ring
      _ ≤ _ := sum_le_sum fun a ha => sum_le_sum (hcount n hn a ha)
  unfold reference
  rw [Finset.sum_comm]
  have ha := mass_nonneg A
  have hd := mass_nonneg D
  calc
    _ = (B * W / 2) * ((M : ℝ) * W / 2 * mass A * mass D) := by ring
    _ ≤ ((box S B).card : ℝ) * ((M : ℝ) * W / 2 * mass A * mass D) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = ∑ _n ∈ box S B, (M : ℝ) * W / 2 * mass A * mass D := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hsum

lemma lower_pair_lt {N M B m n : ℕ} (hMB : 4*M*B < N)
    (hm : m ∈ Ioc M (2*M)) (hn : n ∈ Ioc B (2*B)) : m*n < N := by
  calc
    m*n ≤ (2*M)*(2*B) := Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2
    _ = 4*M*B := by ring
    _ < N := hMB

/-- Small marked factors are removed by the sieve on n. The large
    prime factors of d exceed the whole interval for n. -/
lemma lower_coprime {ζ T upper : ℝ} {N y B n a d : ℕ}
    (hn : n ∈ box (sieveSet ζ N) B) (ha : 0 < a) (haN : a.Coprime N)
    (haz : (a : ℝ) ≤ zz ζ N) (hd : d ∈ pool N y T upper)
    (h2B : 2*(B : ℝ) < T) : n.Coprime (a*d) ∧ N.Coprime (a*d) := by
  obtain ⟨hnI, hclean⟩ := mem_filter.mp hn
  have hn0 : 0 < n := Nat.zero_lt_of_lt (mem_Ioc.mp hnI).1
  have hnT : (n : ℝ) < T := lt_of_le_of_lt (by exact_mod_cast (mem_Ioc.mp hnI).2) h2B
  have hna : n.Coprime a := by
    refine Nat.coprime_of_dvd fun p hp hpn hpa => ?_
    have hpz := (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd ha hpa)).trans haz
    have hpN : ¬ p ∣ N := fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes haN hpa h)
    have hpa' : p ∈ PA ζ N 1 :=
      sieveP_mem_PA.mpr ⟨Nat.le_floor hpz, hp, hp.not_dvd_one, hpN⟩
    exact hclean p (mem_union.mpr (Or.inl hpa')) hpn
  have hnd : n.Coprime d := by
    refine Nat.coprime_of_dvd fun p hp hpn hpd => ?_
    have hpT := ((mem_filter.mp hd).2.2.2.2 p hp hpd).1
    have hpn' : (p : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_dvd hn0 hpn)
    exact (not_lt_of_ge hpn') (hnT.trans hpT)
  exact ⟨hna.mul_right hnd, haN.symm.mul_right (mem_filter.mp hd).2.2.2.1.symm⟩

lemma lower_error {M Q : ℕ} {r e W : ℝ} (hQ : 0 < Q)
    (hr : r ≤ W/4) (he : (Q : ℝ)*e ≤ (M : ℝ)*W/4) :
    (M : ℝ)/Q*r + e ≤ (M : ℝ)/Q*W/2 := by
  have he' : e ≤ ((M : ℝ)*W/4)/Q :=
    (le_div_iff₀ (Nat.cast_pos.mpr hQ : (0 : ℝ) < Q)).mpr (by rwa [mul_comm])
  calc
    _ ≤ (M : ℝ)/Q*(W/4) + ((M : ℝ)*W/4)/Q :=
      by gcongr
    _ = _ := by ring

theorem reference_pool_lower {ζ ν H T upper W : ℝ} {N y M B : ℕ} {A : Finset ℕ}
    (E : Estimates ζ ν H N) (hW : 0 < W)
    (hden : ∀ P ⊆ sieveSet ζ N, W ≤ density P)
    (hA : ∀ a ∈ A, 0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ zz ζ N)
    (h2B : 2*(B : ℝ) < T) (hMB : 4*M*B < N)
    (hrel : Real.log (N : ℝ) ^ (-H) ≤ W/4)
    (hshort : (N : ℝ)^ν ≤ (B : ℝ)*W/4)
    (hlong : ∀ a ∈ A, ∀ d ∈ pool N y T upper,
      (a : ℝ)*d*(N : ℝ)^ν ≤ (M : ℝ)*W/4) :
    (M : ℝ) * B * W^2 * mass A * mass (pool N y T upper) / 4 ≤
      reference N M B (sieveSet ζ N) A (pool N y T upper) := by
  have hb : (B : ℝ)*Real.log (N : ℝ)^(-H) + (N : ℝ)^ν ≤ (B : ℝ)*W/2 := by
    have h := mul_le_mul_of_nonneg_left hrel (Nat.cast_nonneg B)
    linarith only [h, hshort]
  refine reference_lower N M B _ A _ W hW.le (fun a ha => (hA a ha).1)
    (fun _ hm _ hn => lower_pair_lt hMB (mem_filter.mp hm).1 (mem_filter.mp hn).1)
    (box_lower E B W hden hb) ?_
  intro n hn a ha d hd
  obtain ⟨ha0, haN, haz⟩ := hA a ha
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hQ := Nat.mul_pos ha0 hd0
  obtain ⟨hnQ, hNQ⟩ := lower_coprime hn ha0 haN haz hd h2B
  refine progression_lower E M n (a*d) hQ hnQ hNQ
    (fun _ hm => lower_pair_lt hMB hm (mem_filter.mp hn).1) W hden (lower_error hQ hrel ?_)
  rw [Nat.cast_mul]
  exact hlong a ha d hd

def weightedReference (N M B : ℕ) (S A D : Finset ℕ) : ℝ :=
  ∑ m ∈ box S M, ∑ n ∈ box S B, wt D m * marked N A D m n

/-- Centering produces one more factor of the harmonic mass. -/
theorem arcsum_center (N M B : ℕ) (S A D : Finset ℕ) :
    arcsum N M B A (alpha S D M) (beta S B) (fun x => (kernel N D x : ℂ)) =
      ((weightedReference N M B S A D - mass D * reference N M B S A D : ℝ) : ℂ) := by
  have hsum : weightedReference N M B S A D - mass D * reference N M B S A D =
      ∑ m ∈ box S M, ∑ n ∈ box S B, (wt D m - mass D) * marked N A D m n := by
    unfold weightedReference reference
    simp only [mul_sum, sum_sub_distrib, sub_mul]
  rw [hsum, Complex.ofReal_sum, arcsum, box, Finset.sum_filter]
  refine sum_congr rfl fun m hm => ?_
  by_cases hcm : clean S m
  · rw [ite_eq_left hcm, Complex.ofReal_sum, box, Finset.sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases hcn : clean S n
    · rw [ite_eq_left hcn]
      simp only [alpha, centered, beta, ite_eq_left (And.intro hm hcm), ite_eq_left (And.intro hn hcn),
        mul_one, marked, Complex.ofReal_mul, Complex.ofReal_sum]
    · simp [beta, hn, hcn]
  · simp [alpha, centered, hm, hcm]

theorem weightedReference_pos {N M B : ℕ} {S A D : Finset ℕ} {W : ℝ}
    (href : (M : ℝ) * B * W^2 * mass A * mass D / 4 ≤ reference N M B S A D)
    (harc : ‖arcsum N M B A (alpha S D M) (beta S B) (fun x => (kernel N D x : ℂ))‖ <
      (M : ℝ)*B*W^2*mass A*(mass D)^2 / 4) :
    0 < weightedReference N M B S A D := by
  have hl : (M : ℝ)*B*W^2*mass A*(mass D)^2 / 4 ≤ mass D * reference N M B S A D := by
    calc
      _ = mass D * ((M : ℝ)*B*W^2*mass A*mass D / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left href (mass_nonneg D)
  rw [arcsum_center, Complex.norm_real, Real.norm_eq_abs] at harc
  have hneg := neg_le_abs (weightedReference N M B S A D - mass D * reference N M B S A D)
  linarith only [hneg, harc, hl]

lemma lower_small_smooth {x y : ℕ} {T : ℝ} (hx : 0 < x) (hxt : (x : ℝ) < T)
    (hT : T ≤ (y : ℝ) + 1) : smooth x y := by
  have hxy : x < y+1 := by exact_mod_cast (hxt.trans_le hT)
  exact fun _ _ hp => (Nat.le_of_dvd hx hp).trans (Nat.le_of_lt_succ hxy)

/-- A single nonzero term suffices. The limited support of the kernel
    keeps both applications of the divisor weight away from zero. -/
theorem smooth_of_weightedReference {N y M B : ℕ} {T upper : ℝ} {S A : Finset ℕ}
    (hB : 0 < B) (hM : 0 < M) (hA : ∀ a ∈ A, 0 < a ∧ (a : ℝ) < T)
    (hT : T ≤ (y : ℝ)+1) (h2B : 2*(B : ℝ) < T) (hMB : 4*M*B < N)
    (hpos : 0 < weightedReference N M B S A (pool N y T upper)) :
    ∃ a b : ℕ, N = a+b ∧ smooth a y ∧ smooth b y := by
  unfold weightedReference at hpos
  obtain ⟨m, hm, hmne⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨n, hn, hterm⟩ := exists_ne_zero_of_sum_ne_zero hmne
  have hmw := left_ne_zero_of_mul hterm
  have hmark := right_ne_zero_of_mul hterm
  unfold marked at hmark
  obtain ⟨a, ham, hker⟩ := exists_ne_zero_of_sum_ne_zero hmark
  obtain ⟨ha, hadiv⟩ := mem_filter.mp ham
  obtain ⟨ha0, hat⟩ := hA a ha
  have hmi := (mem_filter.mp hm).1
  have hni := (mem_filter.mp hn).1
  have hn0 := hB.trans (mem_Ioc.mp hni).1
  have hm0 := hM.trans (mem_Ioc.mp hmi).1
  have hmn := lower_pair_lt hMB hmi hni
  have hmN : m ≤ N := (Nat.le_mul_of_pos_right m hn0).trans hmn.le
  have hnT : (n : ℝ) < T := lt_of_le_of_lt (by exact_mod_cast (mem_Ioc.mp hni).2) h2B
  have hq : (N - m*n)/a ∈ Icc 1 N := mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hmn) hadiv) ha0,
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)⟩
  rw [kernel, ite_eq_left hq] at hker
  have hsm := smooth_of_weight hT (mem_Icc.mpr ⟨hm0, hmN⟩) hmw
  have hsq := smooth_of_weight hT hq hker
  refine ⟨m*n, a*((N-m*n)/a), ?_, smooth_mul hsm (lower_small_smooth hn0 hnT hT),
    smooth_mul (lower_small_smooth ha0 hat hT) hsq⟩
  rw [Nat.mul_div_cancel' hadiv, Nat.add_sub_of_le hmn.le]

/-- Single-target implication. All sieve errors are given separately,
    before taking the two counts or centering the first coefficient. -/
theorem smooth_of_arcsum_lt {N y M B : ℕ} {ν H T upper W : ℝ} {A : Finset ℕ}
    (E : Estimates (3/4) ν H N) (hW : 0 < W)
    (hden : ∀ P ⊆ sieveSet (3/4) N, W ≤ density P)
    (hB : 0 < B) (hM : 0 < M)
    (hA : ∀ a ∈ A, 0 < a ∧ a.Coprime N ∧ (a : ℝ) ≤ zz (3/4) N)
    (hT : 0 < T ∧ T ≤ (y : ℝ)+1) (hz : zz (3/4) N < T)
    (h2B : 2*(B : ℝ) < T) (hMB : 4*M*B < N)
    (hrel : Real.log (N : ℝ)^(-H) ≤ W/4)
    (hshort : (N : ℝ)^ν ≤ (B : ℝ)*W/4)
    (hlong : ∀ a ∈ A, ∀ d ∈ pool N y T upper,
      (a : ℝ)*d*(N : ℝ)^ν ≤ (M : ℝ)*W/4)
    (harc : ‖arcsum N M B A
      (alpha (sieveSet (3/4) N) (pool N y T upper) M)
      (beta (sieveSet (3/4) N) B)
      (fun x => (kernel N (pool N y T upper) x : ℂ))‖ <
      (M : ℝ)*B*W^2*mass A*(mass (pool N y T upper))^2 / 4) :
    ∃ a b : ℕ, N = a+b ∧ smooth a y ∧ smooth b y := by
  have href := reference_pool_lower E hW hden hA h2B hMB hrel hshort hlong
  have hpos := weightedReference_pos href harc
  exact smooth_of_weightedReference hB hM
    (fun a ha => ⟨(hA a ha).1, (hA a ha).2.2.trans_lt hz⟩) hT.2 h2B hMB hpos

end PD334
