import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Basic

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay

private lemma cnt_mono : Monotone cnt := by
  intro x y h
  unfold cnt
  exact_mod_cast card_le_card (show Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ from
    fun n hn => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hn).1.trans (Nat.floor_mono h),
      (Nat.mem_primesLE.mp hn).2⟩)

private lemma after_eq (p : ℕ) (Y : ℝ) (hy : 0 ≤ Y) :
    nAfter p Y = max (cnt Y - cnt p) 0 := by
  by_cases h : (p:ℝ) ≤ Y
  · have hf : (Nat.primesLE ⌊Y⌋₊).filter (fun q => ¬p < q) = Nat.primesLE p := by
      ext q
      simp only [mem_filter,Nat.mem_primesLE,not_lt]
      have hp : p ≤ ⌊Y⌋₊ := Nat.le_floor h
      exact ⟨fun hh => ⟨hh.2,hh.1.2⟩,fun hh => ⟨⟨hh.1.trans hp,hh.2⟩,hh.1⟩⟩
    have hh := card_filter_add_card_filter_not (s := Nat.primesLE ⌊Y⌋₊) (p := fun q => p < q)
    rw [hf] at hh
    have hh' : nAfter p Y + cnt p = cnt Y := by
      unfold nAfter after cnt
      rw [Nat.floor_natCast,← Nat.cast_add,hh]
    rw [max_eq_left (sub_nonneg.mpr (cnt_mono h))]
    linarith
  · have hf : after p Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨_,hpq,hqY⟩ := (mem_after hy).mp hq
      have hpq' : (p:ℝ) < q := by exact_mod_cast hpq
      exact h (by linarith)
    rw [nAfter,hf,card_empty,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (cnt_mono (le_of_not_ge h)))]

private lemma after_err (p : ℕ) (Y v E : ℝ) (hy : 0 ≤ Y) (hv : 0 ≤ v)
    (he : |cnt Y-v| ≤ E) :
    |nAfter p Y-v| ≤ E + cnt p := by
  rw [after_eq p Y hy]
  have hcp : 0 ≤ cnt p := by unfold cnt; positivity
  have hh := abs_max_sub_max_le_abs (cnt Y-cnt p) v 0
  rw [max_eq_left hv] at hh
  exact hh.trans (calc
    _ = |(cnt Y-v)-cnt p| := by congr 1; ring
    _ ≤ |cnt Y-v| + |cnt p| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hcp]; linarith)

private lemma pair_err {N p : ℕ} {η C t : ℝ} (h : large N) (he : 0 < η)
    (hp : p ∈ P N η) (ht : t ∈ I) (hpi : PNT N C) :
    |nAfter p (t*M N p) - M N p/Real.log (M N p) * max (t-(p:ℝ)^2/N) 0| ≤
      2*C*M N p/L N^2 := by
  have hpp := (prime_p hp).pos
  have hpr : (0:ℝ) < p := by positivity
  have hm := mass_pos h hpp
  have hx := pX h hp
  have hlog : L N/4 ≤ Real.log (M N p) := by
    rw [logM h hpp]
    nlinarith [h.lp]
  have hm1 : 1 ≤ M N p := (Real.log_nonneg_iff hm).1 (by linarith [h.lp])
  have hm2 : (p:ℝ) ≤ M N p := by
    rw [M,le_div_iff₀ hpr]
    exact_mod_cast (show p*p ≤ N by simpa [pow_two] using p2 hp)
  let t0 : ℝ := p/M N p
  have ht0 : t0 ∈ I := ⟨by dsimp [t0]; positivity,(div_le_one hm).2 hm2⟩
  have ht0m : t0*M N p = p := div_mul_cancel₀ _ hm.ne'
  have ht0eq : t0 = (p:ℝ)^2/N := by dsimp [t0,M]; field_simp
  have het := (hpi _ hlog hm1).2 t ht
  have hep := (hpi _ hlog hm1).2 t0 ht0
  rw [ht0m] at hep
  have hcoef : 0 ≤ M N p / Real.log (M N p) := div_nonneg hm.le (by linarith [h.lp])
  have hmax : max (t-t0) 0 * (M N p/Real.log (M N p)) =
      max (t*M N p/Real.log (M N p)-t0*M N p/Real.log (M N p)) 0 := by
    rw [max_mul_of_nonneg _ _ hcoef,zero_mul]
    congr 1
    ring
  rw [after_eq p _ (mul_nonneg ht.1 hm.le),← ht0eq,mul_comm (M N p/Real.log (M N p)),hmax]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  calc
    _ = |(cnt (t*M N p)-t*M N p/Real.log (M N p)) -
         (cnt p-t0*M N p/Real.log (M N p))| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by rw [ht0m]; calc
      _ ≤ C*M N p/L N^2 + C*M N p/L N^2 := add_le_add het hep
      _ = _ := by ring

private lemma sum_bound_pair (S : Finset ℕ) (f g : ℕ → ℝ) (A B c : ℝ)
    (hf : ∑ q ∈ S, f q ≤ A) (hg : ∑ q ∈ S, g q ≤ B) :
    c + ∑ q ∈ S, (f q+g q) ≤ c + A + B := by
  rw [sum_add_distrib]
  linarith only [hf,hg]

set_option maxHeartbeats 500000 in
theorem count_main {N p : ℕ} {η K t C : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (h : large N) (hc : 1 ≤ C) (hpi : PNT N C) (he : 0 < η) (he' : η ≤ 1/2)
    (hp : p ∈ P N η) (ht : t ∈ I) (hw : Good K W a b R)
    (hs : (∑ q ∈ bigger N p a b, (1:ℝ)/q) ≤ C / η) :
    |L N / M N p * approx N p W a b R t -
       W (X N p) * max (t - (p:ℝ)^2/N) 0 / (1-X N p) -
       t * ∑ q ∈ bigger N p a b, R (X N p) (X N q) / (q * (1-X N p-X N q))| ≤
      10 * C^2 / (η * L N) := by
  have hpp := (prime_p hp).pos
  have hM := mass_pos h hpp
  have hL := h.lp
  have hx := pX h hp
  have hw' := hw _ (pI h he hp)
  have hC : 0 ≤ C := by linarith
  have hlogM := logM h hpp
  have hlogM' : L N/2 ≤ Real.log (M N p) := by
    rw [hlogM]
    nlinarith
  have hsqrt : 0 < Real.sqrt (M N p) := Real.sqrt_pos.2 hM
  have hlogs : L N/4 ≤ Real.log (Real.sqrt (M N p)) := by
    rw [Real.log_sqrt hM.le]
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt (M N p) := (Real.log_nonneg_iff hsqrt).mp (by linarith)
  let S := bigger N p a b
  have hqdata : ∀ q ∈ S, q.Prime ∧ (q:ℝ) ≤ Real.sqrt (M N p) ∧
      X N q ∈ I ∧ L N/4 ≤ Real.log (M N p/q) := by
    intro q hq
    obtain ⟨hqm,hqp⟩ := mem_filter.mp hq
    obtain ⟨hqprime,_,hqq,_,_⟩ := (mid_iff h hpp).mp hqm
    have hqr : (0:ℝ) < q := by exact_mod_cast hqprime.pos
    have hpr : (0:ℝ) < p := by positivity
    have hqsq : (q:ℝ)^2 ≤ M N p := by
      rw [M,le_div_iff₀ hpr]
      exact_mod_cast (show q^2*p ≤ N by simpa [pow_two,mul_comm] using hqq)
    have hqs : (q:ℝ) ≤ Real.sqrt (M N p) := by
      nlinarith [Real.sq_sqrt hM.le,Real.sqrt_nonneg (M N p)]
    have hqx := (log_pair h hpp hqprime.pos).mpr hqq
    have hqX : X N q ∈ I := by
      refine ⟨?_,by linarith [hx.1]⟩
      exact (he.le.trans hx.1).trans ((log_mono h hpp hqprime.pos).mpr hqp.le)
    have hqlog : Real.log (M N p/q) = (1-X N p-X N q)*L N := by
      rw [Real.log_div hM.ne' hqr.ne',hlogM]
      simp only [sub_mul]
      rw [show X N q * L N = Real.log q from div_mul_cancel₀ _ hL.ne']
    exact ⟨hqprime,hqs,hqX,by rw [hqlog]; nlinarith [hx.2]⟩
  have hsub : S ⊆ Nat.primesLE ⌊Real.sqrt (M N p)⌋₊ := by
    intro q hq
    obtain ⟨hqprime,hqs,_,_⟩ := hqdata q hq
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hqs,hqprime⟩
  have hcard : (S.card:ℝ) ≤ cnt (Real.sqrt (M N p)) := by
    unfold cnt
    exact_mod_cast card_le_card hsub
  have hscnt := (hpi _ hlogs hsqrt1).1
  have hsumcnt : ∑ q ∈ S, cnt q ≤ C^2*M N p/L N^2 := by
    have hn : 0 ≤ cnt (Real.sqrt (M N p)) := by unfold cnt; positivity
    calc
      _ ≤ ∑ q ∈ S, cnt (Real.sqrt (M N p)) := sum_le_sum fun q hq => cnt_mono (hqdata q hq).2.1
      _ = (S.card:ℝ) * cnt (Real.sqrt (M N p)) := by simp
      _ ≤ cnt (Real.sqrt (M N p))^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hcard hn
      _ ≤ (C*Real.sqrt (M N p)/L N)^2 := by gcongr
      _ = _ := by rw [div_pow,mul_pow,Real.sq_sqrt hM.le]
  let z := M N p/Real.log (M N p)*max (t-(p:ℝ)^2/N) 0
  let f := fun q : ℕ => t*(M N p/q)/Real.log (M N p/q)
  have htr : ∀ q ∈ S, |R (X N p) (X N q) * (nAfter q (t*(M N p/q))-f q)| ≤
      C*(M N p/q)/L N^2 + cnt q := by
    intro q hq
    obtain ⟨hqprime,_,hqI,hql⟩ := hqdata q hq
    have hqr : (0:ℝ) < q := by exact_mod_cast hqprime.pos
    have hU : 0 < M N p/q := div_pos hM hqr
    have hU1 : 1 ≤ M N p/q := (Real.log_nonneg_iff hU).mp (by linarith)
    have herr := after_err q (t*(M N p/q)) (f q) (C*(M N p/q)/L N^2)
      (mul_nonneg ht.1 hU.le) (by dsimp [f]; exact div_nonneg (mul_nonneg ht.1 hU.le) (by linarith))
      ((hpi _ hql hU1).2 t ht)
    rw [abs_mul]
    calc
      _ ≤ 1 * |nAfter q (t*(M N p/q))-f q| := mul_le_mul_of_nonneg_right (hw'.2.2.2.1 _ hqI) (abs_nonneg _)
      _ ≤ _ := by simpa using herr
  have hpbound : |W (X N p)*(nAfter p (t*M N p)-z)| ≤ 2*C*M N p/L N^2 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |nAfter p (t*M N p)-z| := mul_le_mul_of_nonneg_right hw'.1 (abs_nonneg _)
      _ ≤ _ := by simpa [z] using pair_err h he hp ht hpi
  have hsum1 : ∑ q ∈ S, C*(M N p/q)/L N^2 ≤ C^2*M N p/(η*L N^2) := by
    calc
      _ = (C*M N p/L N^2) * ∑ q ∈ S, (1:ℝ)/q := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q _
        ring
      _ ≤ (C*M N p/L N^2)*(C/η) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have htrsum : (∑ q ∈ S, |R (X N p) (X N q)*(nAfter q (t*(M N p/q))-f q)|) ≤
      ∑ q ∈ S, (C*(M N p/q)/L N^2 + cnt q) := Finset.sum_le_sum htr
  have hraw : |approx N p W a b R t - (W (X N p)*z+∑ q ∈ S, R (X N p) (X N q)*f q)| ≤
      2*C*M N p/L N^2 + C^2*M N p/(η*L N^2) + C^2*M N p/L N^2 := by
    have heq : approx N p W a b R t - (W (X N p)*z+∑ q ∈ S, R (X N p) (X N q)*f q) =
        W (X N p)*(nAfter p (t*M N p)-z) +
         ∑ q ∈ S, R (X N p) (X N q)*(nAfter q (t*(M N p/q))-f q) := by
      unfold approx
      change W (X N p)*nAfter p (t*M N p) + (∑ q ∈ S, R (X N p) (X N q)*nAfter q (t*(M N p/q))) - _ = _
      simp_rw [mul_sub, sum_sub_distrib]
      ring
    rw [heq]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2*C*M N p/L N^2 + ∑ q ∈ S, |R (X N p) (X N q)*(nAfter q (t*(M N p/q))-f q)| :=
        (add_le_add hpbound (abs_sum_le_sum_abs _ _))
      _ ≤ 2*C*M N p/L N^2 + ∑ q ∈ S, (C*(M N p/q)/L N^2 + cnt q) :=
        (add_le_add le_rfl htrsum)
      _ ≤ _ := sum_bound_pair S (fun q => C*(M N p/q)/L N^2) (fun q => cnt q) _ _ _ hsum1 hsumcnt
  have hscale : L N/M N p * (W (X N p)*z) =
      W (X N p)*max (t-(p:ℝ)^2/N) 0/(1-X N p) := by
    dsimp [z]
    rw [hlogM]
    have hn : 1-X N p ≠ 0 := by linarith [hx.2]
    field_simp [hL.ne',hM.ne',hn]
  have hscale2 : L N/M N p * (∑ q ∈ S, R (X N p) (X N q)*f q) =
      t * ∑ q ∈ S, R (X N p) (X N q)/(q*(1-X N p-X N q)) := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro q hq
    obtain ⟨hqprime,_,_,hql⟩ := hqdata q hq
    have hqr : (0:ℝ) < q := by exact_mod_cast hqprime.pos
    have hqlog : Real.log (M N p/q) = (1-X N p-X N q)*L N := by
      rw [Real.log_div hM.ne' hqr.ne',hlogM]
      simp only [sub_mul]
      rw [show X N q * L N = Real.log q from div_mul_cancel₀ _ hL.ne']
    have hn : 1-X N p-X N q ≠ 0 := by
      intro heq
      rw [hqlog,heq,zero_mul] at hql
      linarith
    dsimp [f]
    rw [hqlog]
    field_simp [hL.ne',hM.ne',hqr.ne',hn]
  have hfactor : 0 ≤ L N/M N p := by positivity
  have hh := mul_le_mul_of_nonneg_left hraw hfactor
  have hh' : |L N/M N p * (approx N p W a b R t - (W (X N p)*z+∑ q ∈ S, R (X N p) (X N q)*f q))| ≤
      (L N/M N p)*(2*C*M N p/L N^2+C^2*M N p/(η*L N^2)+C^2*M N p/L N^2) := by
    rw [abs_mul,abs_of_nonneg hfactor]
    exact hh
  rw [mul_sub,mul_add,hscale,hscale2] at hh'
  have hfin : (L N/M N p)*(2*C*M N p/L N^2+C^2*M N p/(η*L N^2)+C^2*M N p/L N^2) ≤
      10*C^2/(η*L N) := by
    have heq : (L N/M N p)*(2*C*M N p/L N^2+C^2*M N p/(η*L N^2)+C^2*M N p/L N^2) =
        (2*C*η+C^2+C^2*η)/(η*L N) := by
      field_simp [hL.ne',hM.ne',he.ne']
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (sq_nonneg C),mul_nonneg (sub_nonneg.mpr hc) hC,
      mul_nonneg (sub_nonneg.mpr he') hC]
  exact (by simpa only [sub_add_eq_sub_sub] using hh'.trans hfin)

end Lay
