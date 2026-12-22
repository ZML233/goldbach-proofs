import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Defs
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.RoughMarkedPrimePowerWeightedSieve

open Finset
open scoped Classical
noncomputable section
namespace QRank

-- Weighted sieve of cediric and the community Mertens three-theorem estimate.
private theorem floorLogs (a : ℝ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ ⌊(N:ℝ)^a⌋₊ ∧
      a / 2 * L N ≤ Real.log (⌊(N:ℝ)^a⌋₊ : ℕ) ∧
      Real.log (⌊(N:ℝ)^a⌋₊ : ℕ) ≤ a * L N := by
  have ht := (tendsto_rpow_atTop (show 0 < a/2 by positivity)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2, Filter.eventually_ge_atTop (2:ℕ)] with N h hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let x := (N:ℝ)^(a/2)
  have hx : 2 ≤ x := h
  have he : x*x = (N:ℝ)^a := by
    dsimp [x]
    rw [← Real.rpow_add hn]
    congr 1
    ring
  have hf := Nat.lt_floor_add_one (a := (N:ℝ)^a)
  have hf' := Nat.floor_le (Real.rpow_nonneg hn.le a)
  have hxlo : x ≤ (⌊(N:ℝ)^a⌋₊:ℝ) := by
    nlinarith
  refine ⟨by exact_mod_cast hx.trans hxlo, ?_, ?_⟩
  · have hh := Real.log_le_log (show 0 < x by linarith) hxlo
    simpa [x, Real.log_rpow hn, L] using hh
  · have hh := Real.log_le_log (show 0 < (⌊(N:ℝ)^a⌋₊:ℝ) by linarith) hf'
    simpa [Real.log_rpow hn, L] using hh

private theorem wtBounds (N p : ℕ) (hL : 0 < L N) (hp : p.Prime) :
    0 ≤ w N p ∧ w N p ≤ 1 ∧ w N p ≤ 4 * Real.log p / L N := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  exact ⟨le_min zero_le_one (by positivity [Real.log_nonneg hp']),
    min_le_left _ _, min_le_right _ _⟩

private theorem facB (N : ℕ) :
    1 ≤ fac N := by
  unfold fac
  apply Finset.one_le_prod₀
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  apply (le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).2
  linarith

private theorem localFactor (N p : ℕ) (hp : 2 < p) (hw : 0 ≤ w N p)
    (hw' : w N p ≤ 1) :
    1 - (1 - (if p ∣ N then (w N p)^2 else w N p)) *
      ((if p ∣ N then (1:ℝ) else 2) / p) ≤
    Real.exp (-2 / p + 2*w N p/p) *
      (if p ∣ N then ((p:ℝ)-1)/(p-2) else 1) := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  split_ifs with hd
  · have hs : (w N p)^2 ≤ w N p := by nlinarith
    have ha := Real.add_one_le_exp (-(1-w N p)/p)
    have hb := Real.add_one_le_exp (-(1/(p:ℝ)))
    have hc : Real.exp (1/(p:ℝ)) ≤ ((p:ℝ)-1)/(p-2) := by
      rw [← neg_neg (1/(p:ℝ)), Real.exp_neg, inv_eq_one_div]
      apply (div_le_div_iff₀ (Real.exp_pos _) (by linarith : 0 < (p:ℝ)-2)).2
      have hd' := mul_le_mul_of_nonneg_left hb (show 0 ≤ (p:ℝ)-1 by linarith)
      have he : ((p:ℝ)-1)*(1 + -(1/(p:ℝ))) ≥ (p:ℝ)-2 := by
        apply (le_of_sub_nonneg)
        field_simp
        ring_nf
        positivity
      linarith
    calc
      _ ≤ 1 + -(1-w N p)/p := by
        rw [show (-(1-w N p)/ (p:ℝ)) = -(1-w N p)*(1/p) by ring]
        nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ 1/(p:ℝ) by positivity)]
      _ ≤ Real.exp (-(1-w N p)/p) := by linarith
      _ ≤ Real.exp (-2/p+2*w N p/p) * (((p:ℝ)-1)/(p-2)) := by
        calc
          _ ≤ Real.exp (-2/p+2*w N p/p + 1/p) := by
            apply Real.exp_le_exp.mpr
            field_simp
            linarith
          _ = Real.exp (-2/p+2*w N p/p) * Real.exp (1/p) := Real.exp_add _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  · rw [mul_one]
    have hh := Real.add_one_le_exp (-2/(p:ℝ)+2*w N p/p)
    convert hh using 1; ring

set_option maxHeartbeats 3000000 in
theorem sieveRows : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, Even N →
    (∑ n ∈ I N, W N n) ≤ C * Y N ∧
    ∀ p : ℕ, p.Prime → (p:ℝ)^20 ≤ (N:ℝ) →
      (∑ n ∈ (I N).filter (fun n => p ∣ n * (N-n)), W N n) ≤
        C * (Real.log p / p) / L N * Y N := by
  obtain ⟨M, γ, C, hC, _, hm⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  let K := 40000 * Real.exp (2*(|M|+C+1)+8)
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨8*(6*K+6), by positivity, ?_⟩
  have ht : Filter.Tendsto (fun N : ℕ => L N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/20 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [floorLogs (1/100) (by norm_num), floorLogs (1/4) (by norm_num),
    ht.eventually_ge_atTop (400*(C+1)), Filter.eventually_ge_atTop (3:ℕ),
    tendsto_natCast_atTop_atTop.eventually hsmall] with N hz hr hL0 hN hsmall he
  have hL : 0 < L N := by linarith
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  let z := ⌊(N:ℝ)^(1/100:ℝ)⌋₊
  let R := ⌊(N:ℝ)^(1/4:ℝ)⌋₊
  let A := @Finset.filter ℕ Nat.Prime (fun p => Classical.propDecidable (Nat.Prime p)) (Icc 2 z)
  let P := A.erase 2
  have hzlo : L N / 200 ≤ Real.log z := by dsimp [z]; linarith [hz.2.1]
  have hzhi : Real.log z ≤ L N / 100 := by dsimp [z]; linarith [hz.2.2]
  have hz3 : 3 ≤ z := by
    by_contra! h
    have hz2 : 2 ≤ z := hz.1
    have : z = 2 := by omega
    rw [this] at hzlo
    have := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    push_cast at hzlo
    linarith
  have hlogz : 1 ≤ Real.log z := by linarith
  have ha2 : 2 ∈ A := by simp [A, show 2 ≤ z by omega, Nat.prime_two]
  have hpA (p : ℕ) (hp : p ∈ A) : p.Prime := by
    simp only [A, mem_filter] at hp
    exact hp.2
  have hpP (p : ℕ) (hp : p ∈ P) : p.Prime := hpA p (mem_erase.mp hp).2
  have hpgt (p : ℕ) (hp : p ∈ P) : 2 < p := by
    have h1 := (hpP p hp).two_le
    have h2 := (mem_erase.mp hp).1
    omega
  obtain ⟨hm1, hm2, _⟩ := hm z hz3
  change |(∑ q ∈ A, Real.log q / q) - Real.log z| ≤ C at hm1
  change |(∑ q ∈ A, (1:ℝ)/q) - (Real.log (Real.log z) + M)| ≤ C / Real.log z at hm2
  have hs1 : (∑ q ∈ P, Real.log q / q) ≤ L N/100 + C :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset 2 A)
      (fun q hq _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (hpA q hq).one_le)) (Nat.cast_nonneg _))).trans (by linarith [(abs_le.mp hm1).2])
  have hs2 : Real.log (Real.log z) - (|M|+C+1) ≤ ∑ q ∈ P, (1:ℝ)/q := by
    have h := sum_erase_add _ (fun q : ℕ => (1:ℝ)/q) ha2
    have hcdiv : C / Real.log z ≤ C := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    change (∑ q ∈ P, (1:ℝ)/q) + 1/(2:ℝ) = _ at h
    linarith [(abs_le.mp hm2).1, neg_abs_le M]
  let ν := fun q : ℕ => if q ∣ N then (1:ℝ) else 2
  let d := fun q : ℕ => if q ∣ N then (w N q)^2 else w N q
  let b := fun q : ℕ => 1 - (1-d q)*(ν q/q)
  let B := fun Q : Finset ℕ => ∏ q ∈ Q, b q
  have hν (q : ℕ) : 0 ≤ ν q ∧ ν q ≤ 2 := by dsimp [ν]; split <;> norm_num
  have hd (q : ℕ) (hq : q.Prime) : 0 ≤ d q ∧ d q ≤ w N q := by
    obtain ⟨a,b,_⟩ := wtBounds N q hL hq
    dsimp [d]; split <;> constructor <;> nlinarith
  have hb (q : ℕ) (hq : q ∈ P) : 1/3 ≤ b q := by
    have hq' : (3:ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by have := hpgt q hq; omega)
    have hdiv : ν q / q ≤ 2/3 := by
      apply (div_le_iff₀ (by linarith : 0 < (q:ℝ))).2
      linarith [(hν q).2]
    have hnon : 0 ≤ ν q / q := by positivity [(hν q).1]
    dsimp [b]
    nlinarith [(hd q (hpP q hq)).1]
  have hsn : (∑ q ∈ P, ν q / q * Real.log q) ≤ Real.log R / 2 := by
    calc
      _ ≤ ∑ q ∈ P, 2*(Real.log q/q) := by
        apply sum_le_sum
        intro q hq
        rw [show ν q / (q:ℝ) * Real.log q = ν q * (Real.log q/q) by ring]
        exact mul_le_mul_of_nonneg_right (hν q).2 (div_nonneg (Real.log_nonneg (by exact_mod_cast (hpP q hq).one_le)) (Nat.cast_nonneg _))
      _ = 2 * ∑ q ∈ P, Real.log q/q := by rw [mul_sum]
      _ ≤ _ := by dsimp [R]; linarith [hr.2.1]
  let F := fun q : ℕ => if q ∣ N then ((q:ℝ)-1)/(q-2) else 1
  have hF (q : ℕ) (hq : 2 < q) : 1 ≤ F q := by
    have h : (2:ℝ)<q := by exact_mod_cast hq
    dsimp [F]; split
    · exact (le_div_iff₀ (by linarith : 0 < (q:ℝ)-2)).2 (by linarith)
    · rfl
  have hfprod : ∏ q ∈ P, F q ≤ fac N := by
    let Q := P.filter (fun q => q ∣ N)
    have heq : ∏ q ∈ P, F q = ∏ q ∈ Q, ((q:ℝ)-1)/(q-2) := by
      rw [prod_filter]
    rw [heq]
    unfold fac
    apply prod_le_prod_of_subset_of_one_le₀
    · intro q hq
      obtain ⟨hq, hdiv⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpP q hq,hdiv,by omega⟩,hpgt q hq⟩
    · intro q hq
      have h : (2:ℝ)<q := by exact_mod_cast (hpgt q (mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    · intro q hq _
      have h : (2:ℝ)<q := by exact_mod_cast (mem_filter.mp hq).2
      exact (le_div_iff₀ (by linarith : 0 < (q:ℝ)-2)).2 (by linarith)
  have hsw : (∑ q ∈ P, 2*w N q/q) ≤ 8 := by
    calc
      _ ≤ ∑ q ∈ P, (8/L N)*(Real.log q/q) := by
        apply sum_le_sum
        intro q hq
        have hh := (wtBounds N q hL (hpP q hq)).2.2
        have hh' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤2 by norm_num)) (Nat.cast_nonneg q)
        convert hh' using 1; ring
      _ = (8/L N)*∑ q ∈ P, Real.log q/q := by rw [mul_sum]
      _ ≤ 8 := by
        have hh : (∑ q ∈ P, Real.log q/q) ≤ L N := by linarith
        calc
          _ ≤ (8/L N)*L N := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by field_simp
  have hexp : Real.exp (∑ q ∈ P, (-2/(q:ℝ)+2*w N q/q)) ≤ K/(L N)^2 := by
    have hs : (∑ q ∈ P, (-2/(q:ℝ)+2*w N q/q)) ≤
        2*(|M|+C+1)+8 - 2*Real.log (Real.log z) := by
      rw [sum_add_distrib]
      simp_rw [show ∀ q : ℕ, -2/(q:ℝ) = -2*(1/(q:ℝ)) by intro q; ring, ← mul_sum]
      linarith
    calc
      _ ≤ Real.exp (2*(|M|+C+1)+8 - 2*Real.log (Real.log z)) := Real.exp_le_exp.mpr hs
      _ = Real.exp (2*(|M|+C+1)+8)/(Real.log z)^2 := by
        rw [Real.exp_sub, show 2*Real.log (Real.log z) = Real.log (Real.log z)+Real.log (Real.log z) by ring,
          Real.exp_add (Real.log (Real.log z)) (Real.log (Real.log z)), Real.exp_log (by positivity : 0 < Real.log z), pow_two]
      _ ≤ K/(L N)^2 := by
        dsimp [K]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hh : (L N)^2 ≤ 40000*(Real.log z)^2 := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (2*(|M|+C+1)+8)).le]
  have hB : B P ≤ K*fac N/(L N)^2 := by
    calc
      _ ≤ ∏ q ∈ P, Real.exp (-2/(q:ℝ)+2*w N q/q)*F q := by
        apply prod_le_prod₀
        · intro q hq; linarith [hb q hq]
        · intro q hq
          exact localFactor N q (hpgt q hq) (wtBounds N q hL (hpP q hq)).1 (wtBounds N q hL (hpP q hq)).2.1
      _ = Real.exp (∑ q ∈ P, (-2/(q:ℝ)+2*w N q/q)) * ∏ q ∈ P, F q := by
        rw [prod_mul_distrib, Real.exp_sum]
      _ ≤ (K/(L N)^2)*fac N := mul_le_mul hexp hfprod (prod_nonneg fun q hq => (hF q (hpgt q hq)).trans' zero_le_one) (by positivity)
      _ = _ := by ring
  have hErase (p : ℕ) : B (P.erase p) ≤ 3*B P := by
    have hpos : 0 ≤ B (P.erase p) := prod_nonneg fun q hq => by linarith [hb q (mem_erase.mp hq).2]
    by_cases hp : p ∈ P
    · have h := prod_erase_mul _ b hp
      change B (P.erase p)*b p = B P at h
      nlinarith only [mul_le_mul_of_nonneg_left (hb p hp) hpos,h]
    · rw [erase_eq_of_notMem hp]
      linarith [show 0 ≤ B P from prod_nonneg fun q hq => by linarith [hb q hq]]
  let E := ((R:ℝ)*(1+Real.log R))^2
  let t := (N:ℝ)^(1/20:ℝ)
  have ht1 : 1 ≤ t := Real.one_le_rpow hn (by norm_num)
  have ht20 : t^20 = N := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have ht5 : t^5 = (N:ℝ)^(1/4:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have hLt : L N ≤ t := by
    change ‖Real.log (N:ℝ)‖ ≤ 1 * ‖(N:ℝ)^(1/20:ℝ)‖ at hsmall
    simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log (N:ℝ) from hL.le), abs_of_nonneg (Real.rpow_nonneg hn0.le _), L,t] using hsmall
  have hR : (R:ℝ) ≤ t^5 := by rw [ht5]; exact Nat.floor_le (by positivity)
  have hlR : 0 ≤ Real.log R := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ R by have := hr.1; omega)
  have hlR' : 1+Real.log R ≤ 2*t := by linarith [hr.2.2]
  have hE : E ≤ 4*t^12 := by
    have h := mul_le_mul hR hlR' (by linarith) (by positivity : 0 ≤ t^5)
    dsimp [E]
    calc
      _ ≤ (t^5*(2*t))^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = _ := by ring
  have herr (p : ℕ) (hp : 1 ≤ p) (hp' : (p:ℝ) ≤ t) :
      E+2 ≤ 6*(N:ℝ)/p/(L N)^2 := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have ht12 : 1 ≤ t^12 := one_le_pow₀ ht1
    have ht15 : t^15 ≤ t^20 := pow_le_pow_right₀ ht1 (by norm_num)
    have hc : (E+2)*(p:ℝ)*(L N)^2 ≤ 6*t^15 := by
      calc
        _ ≤ (6*t^12)*t*t^2 := by
          apply mul_le_mul
          · exact mul_le_mul (by linarith) hp' (Nat.cast_nonneg _) (by positivity)
          · exact pow_le_pow_left₀ hL.le hLt 2
          · positivity
          · positivity
        _ = _ := by ring
    apply (le_div_iff₀ (sq_pos_of_pos hL)).2
    apply (le_div_iff₀ hp0).2
    rw [← ht20]
    nlinarith
  have hfac := facB N
  have hY : 0 ≤ Y N := by unfold Y; positivity
  have hW (n : ℕ) : 0 ≤ W N n := by
    unfold W H
    exact mul_nonneg (prod_nonneg fun q hq => (wtBounds N q hL (Nat.prime_of_mem_primeFactors hq)).1)
      (prod_nonneg fun q hq => (wtBounds N q hL (Nat.prime_of_mem_primeFactors hq)).1)
  have hsub : I N ⊆ Ico 1 N := by
    intro n hh
    have h := mem_Ico.mp hh
    exact mem_Ico.mpr (by omega)
  have hsieve := Conjectures.Goldbach.RoughMarkedPrimePowerWeightedSieve N R P (w N)
    (by omega) he hr.1 hpP (fun q hq => ⟨(wtBounds N q hL hq).1,(wtBounds N q hL hq).2.1⟩) hsn
  change (∑ n ∈ Ico 1 N, W N n) ≤ 2*(N:ℝ)*B P+E ∧
    ∀ p e : ℕ, p.Prime → (e=1 ∨ e=2) →
      (∑ n ∈ (Ico 1 N).filter (fun n => p^e ∣ n*(N-n)), W N n) ≤
        ν p*d p*(2*(N:ℝ)/(if p ∣ N then p else p^e : ℕ)*B (P.erase p)+E+2) at hsieve
  have hbase : 2*(N:ℝ)*B P ≤ 2*K*Y N := by
    unfold Y
    calc
      _ ≤ 2*(N:ℝ)*(K*fac N/(L N)^2) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by ring
  have herr1 : E ≤ 6*Y N := by
    have hh := herr 1 (by norm_num) (by simpa using ht1)
    simp only [Nat.cast_one, div_one] at hh
    have hc : 6*(N:ℝ)/(L N)^2 ≤ 6*Y N := by
      unfold Y
      have hh : (N:ℝ) ≤ fac N*N := by nlinarith only [mul_nonneg (show 0 ≤ fac N-1 by linarith only [hfac]) hn0.le]
      calc
        _ ≤ 6*(fac N*N)/(L N)^2 := by gcongr
        _ = _ := by ring
    linarith
  constructor
  · have hh := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hW n)
    nlinarith [hsieve.1]
  · intro p hp hp20
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hpt : (p:ℝ) ≤ t := by
      by_contra! h
      have hh := pow_lt_pow_left₀ h (by positivity : 0 ≤ t) (by norm_num : 20 ≠ 0)
      rw [ht20] at hh
      linarith
    have hpMark := hsieve.2 p 1 hp (Or.inl rfl)
    have hv : (if p ∣ N then p else p^1) = p := by simp
    rw [hv] at hpMark
    simp only [pow_one] at hpMark
    have hhsub : (I N).filter (fun n => p ∣ n*(N-n)) ⊆
        (Ico 1 N).filter (fun n => p ∣ n*(N-n)) := by
      intro n hn
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
    have hmiddle : 2*(N:ℝ)/p*B (P.erase p) ≤ 6*K*Y N/p := by
      calc
        _ ≤ 2*(N:ℝ)/p*(3*B P) := mul_le_mul_of_nonneg_left (hErase p) (by positivity)
        _ = 3*(2*(N:ℝ)*B P)/p := by ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hp0.le
          nlinarith
    have herror : E+2 ≤ 6*Y N/p := by
      refine (herr p hp.one_le hpt).trans ?_
      unfold Y
      have hh : (N:ℝ) ≤ fac N*N := by nlinarith only [mul_nonneg (show 0 ≤ fac N-1 by linarith only [hfac]) hn0.le]
      calc
        _ ≤ 6*(fac N*N)/p/(L N)^2 := by gcongr
        _ = _ := by ring
    have hbr : 2*(N:ℝ)/p*B (P.erase p)+E+2 ≤ (6*K+6)*Y N/p := by
      rw [add_mul, add_div]
      linarith only [hmiddle,herror]
    have hcoef : ν p*d p ≤ 8*Real.log p/L N := by
      calc
        _ ≤ 2*w N p := mul_le_mul (hν p).2 (hd p hp).2 (hd p hp).1 (by norm_num)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (wtBounds N p hL hp).2.2 (show (0:ℝ) ≤ 2 by norm_num)
          convert hh using 1; ring
    calc
      _ ≤ ∑ n ∈ (Ico 1 N).filter (fun n => p ∣ n*(N-n)), W N n :=
        sum_le_sum_of_subset_of_nonneg hhsub (fun n _ _ => hW n)
      _ ≤ _ := hpMark
      _ ≤ (8*Real.log p/L N)*((6*K+6)*Y N/p) :=
        mul_le_mul hcoef hbr (by
          have hB0 : 0 ≤ B (P.erase p) := prod_nonneg fun q hq => by linarith only [hb q (mem_erase.mp hq).2]
          positivity) (by
          have hlogp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
          positivity)
      _ = _ := by ring

end QRank
