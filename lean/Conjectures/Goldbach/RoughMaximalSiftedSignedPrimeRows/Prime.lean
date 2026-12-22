import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Defs

open Finset Filter
open scoped Classical
noncomputable section
namespace QSgn

private lemma centered (s : Finset ℕ) (f v g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ p ∈ s, 0 ≤ v p)
    (hd : ∀ p ∈ s, ∀ r ∈ s, p ≤ r → |f p - f r| ≤ v r - v p)
    (hp : ∀ k : ℕ, |∑ p ∈ s.filter (fun p => p ≤ k), g p| ≤ B) :
    ∀ r ∈ s, (∀ p ∈ s, p ≤ r) →
      |∑ p ∈ s, (f p - f r) * g p| ≤ v r * B := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro r hr hra
    have han : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have hre : r = a := le_antisymm (by
      rcases mem_insert.mp hr with h | h
      · exact h.le
      · exact (ha r h).le) (hra a (mem_insert_self _ _))
    subst r
    rw [sum_insert han, sub_self, zero_mul, zero_add]
    by_cases hs : s.Nonempty
    · let b := s.max' hs
      have hb : b ∈ s := max'_mem _ _
      have hsub : ∀ k : ℕ, s.filter (fun p => p ≤ k) =
          (insert a s).filter (fun p => p ≤ min k b) := by
        intro k
        ext p
        simp only [mem_filter, mem_insert, le_min_iff]
        constructor
        · rintro ⟨h,hk⟩
          exact ⟨Or.inr h,hk,le_max' _ _ h⟩
        · rintro ⟨h,hk,hb'⟩
          rcases h with rfl | h
          · exact False.elim ((not_le_of_gt (ha b hb)) hb')
          · exact ⟨h,hk⟩
      have hps : ∀ k : ℕ, |∑ p ∈ s.filter (fun p => p ≤ k), g p| ≤ B :=
        fun k => (hsub k).symm ▸ hp (min k b)
      have hfull : |∑ p ∈ s, g p| ≤ B := by
        have he : s.filter (fun p => p ≤ b) = s := filter_eq_self.mpr (fun p h => le_max' _ _ h)
        rw [← he]
        exact hps b
      have hind := ih (fun p h => hv p (mem_insert_of_mem h))
        (fun p h r h' => hd p (mem_insert_of_mem h) r (mem_insert_of_mem h'))
        hps b hb (fun p h => le_max' _ _ h)
      have hdiff := hd b (mem_insert_of_mem hb) a (mem_insert_self _ _) (ha b hb).le
      calc
        _ = |(∑ p ∈ s, (f p - f b) * g p) + (f b - f a) * ∑ p ∈ s, g p| := by
          rw [mul_sum, ← sum_add_distrib]
          congr 1
          exact sum_congr rfl (fun p _ => by ring)
        _ ≤ _ := (abs_add_le _ _).trans (by
          rw [abs_mul]
          have hh := mul_le_mul hdiff hfull (abs_nonneg _) (by linarith [abs_nonneg (f b - f a)])
          linarith)
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [mul_nonneg (hv a (mem_insert_self _ _)) hB]

private lemma weighted (s : Finset ℕ) (f v g : ℕ → ℝ) (B K : ℝ) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hf : ∀ p ∈ s, |f p| ≤ 4) (hv : ∀ p ∈ s, 0 ≤ v p ∧ v p ≤ K)
    (hd : ∀ p ∈ s, ∀ r ∈ s, p ≤ r → |f p - f r| ≤ v r - v p)
    (hp : ∀ k : ℕ, |∑ p ∈ s.filter (fun p => p ≤ k), g p| ≤ B) :
    |∑ p ∈ s, f p * g p| ≤ (4 + K) * B := by
  by_cases hs : s.Nonempty
  · let a := s.max' hs
    have ha : a ∈ s := max'_mem _ _
    have hcenter := centered s f v g B hB (fun p h => (hv p h).1) hd hp
      a ha (fun p h => le_max' _ _ h)
    have hfull : |∑ p ∈ s, g p| ≤ B := by
      have he : s.filter (fun p => p ≤ a) = s := filter_eq_self.mpr (fun p h => le_max' _ _ h)
      rw [← he]
      exact hp a
    calc
      _ = |(∑ p ∈ s, (f p - f a) * g p) + f a * ∑ p ∈ s, g p| := by
        rw [mul_sum, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl (fun p _ => by ring)
      _ ≤ _ := (abs_add_le _ _).trans (by
        rw [abs_mul]
        have h1 := mul_le_mul_of_nonneg_right (hv a ha).2 hB
        have h2 := mul_le_mul (hf a ha) hfull (abs_nonneg _) (by norm_num)
        linarith)
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [mul_nonneg (by linarith : 0 ≤ 4 + K) hB]

private def err (N q : ℕ) : ℝ := ChenCore.maxPrimeAPError N q

private def g (N q p : ℕ) : ℝ :=
  (if p % q = N % q then 1 else 0) - 1 / (q.totient : ℝ)

-- The maximal prime progression estimate is due to PrimeBV.max_prime_bv_weighted.
private lemma prefix_bound (N q k : ℕ) (hq : 0 < q) (hc : q.Coprime N) (hk : k ≤ N) :
    |∑ p ∈ (Icc 1 k).filter Nat.Prime, g N q p| ≤ err N q + err N 1 / q.totient := by
  have hmod : (N % q).Coprime q := by
    unfold Nat.Coprime
    exact (Nat.gcd_rec q N).symm.trans hc
  have h1 := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := (N:ℝ)) (x := (k:ℝ))
    (by positivity) (by exact_mod_cast hk) (Nat.mod_lt N hq) hmod
  have h2 := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := (N:ℝ)) (x := (k:ℝ))
    (by positivity) (by exact_mod_cast hk) (by decide : 0 < 1) (Nat.coprime_one_right 0)
  have he : (∑ p ∈ (Icc 1 k).filter Nat.Prime, g N q p) =
      (ChenCore.primeAPCount k q (N % q) : ℝ) -
      (ChenCore.primeAPCount k 1 0 : ℝ) / q.totient := by
    have hm : ∀ p : ℕ, p.mod 1 = 0 := Nat.mod_one
    simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, ChenCore.primeAPCount,
      Nat.floor_natCast, hm, and_true]
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one, filter_filter]
    have hm' (p : ℕ) : p.mod q = p % q := rfl
    simp only [hm']
    ring
  rw [he]
  rw [Nat.totient_one, Nat.cast_one, div_one] at h2
  have heq : (ChenCore.primeAPCount k q (N % q):ℝ) -
      (ChenCore.primeAPCount k 1 0:ℝ) / q.totient =
      ((ChenCore.primeAPCount k q (N % q):ℝ) - ChenCore.li2 k / q.totient) -
      ((ChenCore.primeAPCount k 1 0:ℝ) - ChenCore.li2 k) / q.totient := by ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add h1 (by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (q.totient:ℝ))]
    exact div_le_div_of_nonneg_right h2 (by positivity)))

private lemma cut_bound (N q t k : ℕ) (ξ : ℝ) (hq : 0 < q) (hc : q.Coprime N) :
    |∑ p ∈ ((P N ξ).filter (fun p => p < t)).filter (fun p => p ≤ k), g N q p|
      ≤ 2 * (err N q + err N 1 / q.totient) := by
  let S := ((P N ξ).filter (fun p => p < t)).filter (fun p => p ≤ k)
  have hnn : 0 ≤ err N q + err N 1 / q.totient :=
    (add_nonneg) (PrimeBV.maxPrimeAPError_nonneg _ _) (div_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))
  change |∑ p ∈ S, g N q p| ≤ _
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let b := S.max' hs
    have ha : a ∈ S := min'_mem _ _
    have hb : b ∈ S := max'_mem _ _
    have ha' := mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1
    have hb' := mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1
    have ha1 : 1 ≤ a := (mem_Icc.mp ha'.1).1
    have hbN : b ≤ N := (mem_Icc.mp hb'.1).2
    have hab : a ≤ b := le_max' _ _ ha
    have he : S = ((Icc 1 b).filter Nat.Prime) \ ((Icc 1 (a-1)).filter Nat.Prime) := by
      ext p
      constructor
      · intro hp
        have hp' := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
        have hpa : a ≤ p := min'_le _ _ hp
        have hpb : p ≤ b := le_max' _ _ hp
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp'.1).1,hpb⟩, hp'.2.1⟩, ?_⟩
        intro h
        have := (mem_Icc.mp (mem_filter.mp h).1).2
        omega
      · intro hp
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
        obtain ⟨hp,hprime⟩ := mem_filter.mp hp
        obtain ⟨hp1,hpb⟩ := mem_Icc.mp hp
        have hpa : a ≤ p := by
          by_contra! h
          exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1,by omega⟩,hprime⟩)
        have hbT : b < t := (mem_filter.mp (mem_filter.mp hb).1).2
        have hbK : b ≤ k := (mem_filter.mp hb).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp1,hpb.trans hbN⟩,hprime,ha'.2.2.trans (by exact_mod_cast hpa)⟩,
          hpb.trans_lt hbT⟩,hpb.trans hbK⟩
    have hsub : (Icc 1 (a-1)).filter Nat.Prime ⊆ (Icc 1 b).filter Nat.Prime :=
      filter_subset_filter _ (Icc_subset_Icc_right (by omega))
    have hsum := sum_sdiff (f := g N q) hsub
    rw [he, eq_sub_of_add_eq hsum]
    have h1 := prefix_bound N q b hq hc hbN
    have h2 := prefix_bound N q (a-1) hq hc (by omega)
    exact (abs_sub _ _).trans (by linarith)
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [hnn]

private lemma one_dev (N q t : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ)
    (hN : 1 ≤ N) (hq : 0 < q) (hc : q.Coprime N) (hw : rows N ξ w) :
    dev N q ξ (primePart t w) ≤
      (4 + 32 * Real.log N) * (2 * (err N q + err N 1 / q.totient)) := by
  let S := (P N ξ).filter (fun p => p < t)
  have hm1 : (1:ℕ) ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl,hN⟩
  have he1 : PrimeVariation.total N (P N ξ) (primePart t w) = ∑ p ∈ S, w p 1 := by
    unfold PrimeVariation.total S
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single 1]
    · simp [primePart]
    · intro m _ hm
      simp [primePart,hm]
    · exact fun h => (h hm1).elim
  have he2 : PrimeVariation.hits N q (P N ξ) (primePart t w) =
      ∑ p ∈ S, if p % q = N % q then w p 1 else 0 := by
    unfold PrimeVariation.hits S
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single 1]
    · by_cases h : p < t <;> simp [primePart,h]
    · intro m _ hm
      simp [primePart,hm]
    · exact fun h => (h hm1).elim
  unfold dev PrimeVariation.deviation
  rw [he1,he2]
  have he : (∑ p ∈ S, if p % q = N % q then w p 1 else 0) -
      (∑ p ∈ S, w p 1) / q.totient = ∑ p ∈ S, w p 1 * g N q p := by
    rw [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p % q = N % q <;> simp [g,h]; ring
  rw [he]
  obtain ⟨V,hV,hD⟩ := hw.2 1 hm1
  exact weighted S (fun p => w p 1) V (g N q)
    (2 * (err N q + err N 1 / q.totient)) (32 * Real.log N)
    (mul_nonneg (by norm_num) (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _)
      (div_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))))
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    (fun p hp => (hw.1 p (mem_filter.mp hp).1 1 hm1).1)
    (fun p hp => hV p (mem_filter.mp hp).1)
    (fun p hp r hr => hD p (mem_filter.mp hp).1 r (mem_filter.mp hr).1)
    (fun k => cut_bound N q t k ξ hq hc)


theorem prime_cost (ξ σ : ℝ) (hξ : 0 < ξ) (hσ : 0 < σ) (hσ' : σ < 1/2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (w : ℕ → ℕ → ℝ), rows N ξ w →
      ∀ t : ℕ, cost N σ ξ (primePart t w) ≤ (N:ℝ) / (Real.log N)^40 := by
  have hξ_nonneg : 0 ≤ ξ := hξ.le
  obtain ⟨C,hC,hBV⟩ := PrimeBV.max_prime_bv_weighted σ hσ' 3 60 (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ), tendsto_natCast_atTop_atTop.eventually hBV,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    hlog.eventually (eventually_ge_atTop (73800 * C))] with N hN hB hL hCL
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL
  change 73800 * C ≤ L at hCL
  have hLp : 0 < L := by linarith
  let Q := Icc 1 ⌊(N:ℝ)^σ⌋₊
  let A := fun q : ℕ => (q.divisors.card:ℝ)^3
  let B := C * N / L^60
  have hBn : 0 ≤ B := by positivity
  have hBV' : ∑ q ∈ Q, A q * err N q ≤ B := by
    change _ ≤ C * N / L^60
    rw [Real.rpow_neg (show 0 ≤ Real.log (N:ℝ) from hLp.le),
      show (60:ℝ) = (60:ℕ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv] at hB
    exact hB
  have hQ1 : 1 ∈ Q := by
    refine mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩
    simpa using Real.one_le_rpow (by exact_mod_cast hN : (1:ℝ) ≤ N) hσ.le
  have hE1 : err N 1 ≤ B := by
    have h := single_le_sum (s := Q) (f := fun q => A q * err N q)
      (fun q _ => mul_nonneg (by positivity) (PrimeBV.maxPrimeAPError_nonneg _ _)) hQ1
    exact (by simpa [A] using h : err N 1 ≤ ∑ q ∈ Q, A q * err N q).trans hBV'
  have hsub : mods N σ ⊆ Q := filter_subset _ _
  have hsubN : Q ⊆ Icc 1 N := Icc_subset_Icc_right
    (Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by linarith)))
  have hphi : ∑ q ∈ mods N σ, A q / q.totient ≤ 1024 * L^9 := by
    calc
      _ ≤ ∑ q ∈ Icc 1 N, A q / q.totient :=
        sum_le_sum_of_subset_of_nonneg (hsub.trans hsubN) (fun _ _ _ => by positivity)
      _ ≤ 2 * (1+L)^9 := by
        simpa [A,L] using ExceptionalModuli.sum_divisors_pow_div_totient_le 3 N hN
      _ ≤ 1024 * L^9 := by
        have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1+L) (show 1+L ≤ 2*L by linarith) 9
        rw [mul_pow] at h
        norm_num at h
        linarith
  have hs : ∑ q ∈ mods N σ, A q * err N q ≤ B :=
    (sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => mul_nonneg (by positivity) (PrimeBV.maxPrimeAPError_nonneg _ _))).trans hBV'
  have hE0 : 0 ≤ err N 1 := PrimeBV.maxPrimeAPError_nonneg _ _
  have hsum : ∑ q ∈ mods N σ, A q * (err N q + err N 1 / q.totient) ≤
      B * (1 + 1024 * L^9) := by
    calc
      _ = (∑ q ∈ mods N σ, A q * err N q) +
          err N 1 * ∑ q ∈ mods N σ, A q / q.totient := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl (fun q _ => by ring)
      _ ≤ B + B * (1024 * L^9) :=
        (add_le_add) hs (mul_le_mul hE1 hphi (sum_nonneg fun q _ => by positivity) hBn)
      _ = _ := by ring
  have hL9 : 1 ≤ L^9 := one_le_pow₀ hL
  have hfac : (4+32*L)*2*(1+1024*L^9) ≤ 73800 * L^10 := by
    calc
      _ ≤ (72*L)*(1025*L^9) := mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring
  intro w hw t
  unfold cost
  change ∑ q ∈ mods N σ, A q * dev N q ξ (primePart t w) ≤ _
  calc
    _ ≤ ∑ q ∈ mods N σ, A q * ((4+32*L) * (2*(err N q + err N 1/q.totient))) := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨hq,hc⟩ := mem_filter.mp hq
      exact one_dev N q t ξ w hN (mem_Icc.mp hq).1 hc hw
    _ = ((4+32*L)*2) * ∑ q ∈ mods N σ, A q*(err N q + err N 1/q.totient) := by
      rw [mul_sum]
      exact sum_congr rfl (fun q _ => by ring)
    _ ≤ ((4+32*L)*2) * (B*(1+1024*L^9)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B * ((4+32*L)*2*(1+1024*L^9)) := by ring
    _ ≤ B * (73800 * L^10) := mul_le_mul_of_nonneg_left hfac hBn
    _ = (73800*C) * N * L^10 / L^60 := by dsimp [B]; ring
    _ ≤ L * N * L^10 / L^60 := by gcongr
    _ = (N:ℝ) / L^49 := by field_simp
    _ ≤ (N:ℝ) / L^40 := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hL (by norm_num))

end QSgn
