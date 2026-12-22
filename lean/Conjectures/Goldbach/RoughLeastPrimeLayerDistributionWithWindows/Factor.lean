import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Basic

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay

variable {N n p q r : ℕ} {η t : ℝ} {a b W : ℝ → ℝ} {R : ℝ → ℝ → ℝ}

private theorem first_prime {m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h : ∀ q ∈ m.primeFactors, p ≤ q) : (p*m).minFac = p := by
  have hp' : 1 < p*m := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right _ hm)
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)) ?_
  have hk := Nat.minFac_prime hp'.ne'
  have he := Nat.mem_primeFactors.mpr ⟨hk,Nat.minFac_dvd _,by omega⟩
  rw [Nat.primeFactors_mul hp.ne_zero hm.ne',hp.primeFactors,mem_union,mem_singleton] at he
  exact he.elim (fun e => e.ge) (h _)

theorem two_first (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : (p*q).minFac = p := by
  refine first_prime hp hq.pos ?_
  intro w hw
  rw [hq.primeFactors,mem_singleton] at hw
  exact hw.symm ▸ hpq.le

theorem two_raw (hn : n ∈ raw N p t) (h2 : n.primeFactors.card = 2) :
    ∃ q, q.Prime ∧ p < q ∧ n = p*q := by
  obtain ⟨_,he,hs,_⟩ := mem_filter.mp hn
  obtain ⟨u,v,huv,hu,hv,rfl⟩ := (Nat.squarefree_and_primeFactors_card_eq_two_iff n).mp ⟨hs,h2⟩
  rw [two_first hu hv huv] at he
  exact ⟨v,hv,he ▸ huv,by rw [← he]⟩

theorem three_raw (hp : p.Prime) (hn : n ∈ raw N p t) (h3 : n.primeFactors.card = 3) :
    ∃ q r, q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ n = p*(q*r) := by
  obtain ⟨hd,he,hs,_⟩ := mem_filter.mp hn
  have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hd).1
  have hpd : p ∣ n := he ▸ Nat.minFac_dvd n
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hpd,hn'⟩
  have hc : (n.primeFactors.erase p).card = 2 := by rw [card_erase_of_mem hpm,h3]
  have ha : ∀ w ∈ n.primeFactors.erase p, w.Prime ∧ p < w := by
    intro w hw
    obtain ⟨hne,hwm⟩ := mem_erase.mp hw
    have hw' := Nat.prime_of_mem_primeFactors hwm
    exact ⟨hw',lt_of_le_of_ne (he ▸ Nat.minFac_le_of_dvd hw'.two_le
      (Nat.dvd_of_mem_primeFactors hwm)) (Ne.symm hne)⟩
  have hprod := mul_prod_erase n.primeFactors (fun x => x) hpm
  rw [Nat.prod_primeFactors_of_squarefree hs] at hprod
  obtain ⟨q,r,hqr,her⟩ := card_eq_two.mp hc
  have hq := ha q (by rw [her]; simp)
  have hr := ha r (by rw [her]; simp)
  rw [her,prod_insert (by simpa using hqr),prod_singleton] at hprod
  rcases hqr.lt_or_gt with h|h
  · exact ⟨q,r,hq.1,hr.1,hq.2,h,hprod.symm⟩
  · exact ⟨r,q,hr.1,hq.1,hr.2,h,by rw [mul_comm r]; exact hprod.symm⟩

theorem tri_props (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (h1 : p < q) (h2 : q < r) :
    (p*(q*r)).minFac = p ∧ Squarefree (p*(q*r)) ∧
    (p*(q*r)).primeFactors.card = 3 ∧ ((p*(q*r))/p).minFac = q := by
  have e : (q*r).primeFactors = {q,r} := by
    rw [Nat.primeFactors_mul hq.ne_zero hr.ne_zero,hq.primeFactors,hr.primeFactors]
    simp
  have hqr := (Nat.squarefree_and_primeFactors_card_eq_two_iff _).mpr ⟨q,r,h2,hq,hr,rfl⟩
  have hpqr := ((Nat.coprime_primes hp hq).mpr h1.ne).mul_right
    ((Nat.coprime_primes hp hr).mpr (h1.trans h2).ne)
  refine ⟨first_prime hp (Nat.mul_pos hq.pos hr.pos) ?_,(Nat.squarefree_mul hpqr).mpr
    ⟨?_,hqr.1⟩,?_,by rw [Nat.mul_div_cancel_left _ hp.pos,two_first hq hr h2]⟩
  · intro w hw
    rw [e,mem_insert,mem_singleton] at hw
    omega
  · exact hp.prime.squarefree
  · rw [Nat.primeFactors_mul hp.ne_zero (Nat.mul_ne_zero hq.ne_zero hr.ne_zero),
      hp.primeFactors,e,singleton_union]
    exact card_eq_three.mpr ⟨p,q,r,h1.ne,(h1.trans h2).ne,h2.ne,rfl⟩

theorem raw_bound (h : large N) (hp : p.Prime) (ht : t ∈ I) :
    q ∈ after p (t * M N p) ↔ q.Prime ∧ p < q ∧ ((p*q:ℕ):ℝ) ≤ t*N := by
  rw [mem_after (mul_nonneg ht.1 (mass_pos h hp.pos).le),M,← mul_div_assoc,
    le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ)),Nat.cast_mul,mul_comm (q:ℝ)]

theorem tri_bound (h : large N) (hp : p.Prime) (hq : q.Prime) (ht : t ∈ I) :
    r ∈ after q (t * (M N p / q)) ↔ r.Prime ∧ q < r ∧ ((p*(q*r):ℕ):ℝ) ≤ t*N := by
  have hpp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hqq : (0:ℝ)<q := by exact_mod_cast hq.pos
  rw [mem_after (mul_nonneg ht.1 (div_nonneg (mass_pos h hp.pos).le hqq.le)),M,
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hqq,le_div_iff₀ hpp,Nat.cast_mul,Nat.cast_mul,
    mul_comm (r:ℝ),mul_comm _ (p:ℝ)]

theorem uptoN (ht : t ∈ I) (h : (n:ℝ) ≤ t*N) : n ≤ N := by
  exact_mod_cast h.trans (mul_le_of_le_one_left (by positivity) ht.2)

private theorem raw_two_sum (h : large N) (hp : p.Prime) (ht : t ∈ I)
    (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    (∑ n ∈ (raw N p t).filter (fun n => n.primeFactors.card = 2), V N W a b R (X N p) n p) =
    W (X N p) * nAfter p (t * M N p) := by
  rw [nAfter,mul_comm,← nsmul_eq_mul,← sum_const]
  symm
  refine sum_bij (fun q _ => p*q) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq',hlt,hle⟩ := (raw_bound h hp ht).mp hq
    obtain ⟨hs,hc⟩ := (Nat.squarefree_and_primeFactors_card_eq_two_iff _).mpr
      ⟨p,q,hlt,hp,hq',rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hq'.pos,
      uptoN ht hle⟩,two_first hp hq' hlt,hs,hle,Or.inl hc⟩,hc⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨q,hq,hpq,rfl⟩ := two_raw h1 h2
    exact ⟨q,(raw_bound h hp ht).mpr ⟨hq,hpq,(mem_filter.mp h1).2.2.2.1⟩,rfl⟩
  · intro q hq
    obtain ⟨hq',hlt,_⟩ := (raw_bound h hp ht).mp hq
    have hc := ((Nat.squarefree_and_primeFactors_card_eq_two_iff _).mpr ⟨p,q,hlt,hp,hq',rfl⟩).2
    simp [V,hc]

private theorem middle_good (h : large N) (hp : p.Prime) (hq : q ∈ bigger N p a b) :
    q.Prime ∧ p < q ∧ a (X N p) ≤ X N q ∧ X N q ≤ b (X N p) := by
  rw [bigger,mem_filter,mid_iff h hp.pos] at hq
  exact ⟨hq.1.1,hq.2,hq.1.2.2.2⟩

private def allowed (N p : ℕ) (a b : ℝ → ℝ) (n : ℕ) :=
  a (X N p) ≤ X N (n/p).minFac ∧ X N (n/p).minFac ≤ b (X N p)

private theorem raw_three_sum (h : large N) (hp : p.Prime) (ht : t ∈ I)
    (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    (∑ n ∈ (raw N p t).filter (fun n => ¬n.primeFactors.card = 2), V N W a b R (X N p) n p) =
    ∑ q ∈ bigger N p a b, R (X N p) (X N q) * nAfter q (t * (M N p / q)) := by
  symm
  let f (q : ℕ) := after q (t * (M N p / q))
  let S := (bigger N p a b).sigma f
  have key {qr : (q : ℕ) × ℕ} (hv : qr ∈ S) :
      qr.1.Prime ∧ qr.2.Prime ∧ p < qr.1 ∧ qr.1 < qr.2 ∧
      ((p*(qr.1*qr.2):ℕ):ℝ) ≤ t*N ∧
      a (X N p) ≤ X N qr.1 ∧ X N qr.1 ≤ b (X N p) := by
    obtain ⟨hq,hr⟩ := mem_sigma.mp hv
    obtain ⟨hq',hlt,hwin⟩ := middle_good h hp hq
    obtain ⟨hr',hlt',hle⟩ := (tri_bound h hp hq' ht).mp hr
    exact ⟨hq',hr',hlt,hlt',hle,hwin⟩
  have eq : (∑ q ∈ bigger N p a b, R (X N p) (X N q) * nAfter q (t * (M N p / q))) =
      ∑ qr ∈ S, R (X N p) (X N qr.1) := by
    unfold S
    rw [sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    change _ = ∑ _r ∈ f q, R (X N p) (X N q)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [eq,← sum_filter_of_ne (p:=allowed N p a b)
    (s:=(raw N p t).filter (fun n => ¬n.primeFactors.card = 2))
    (f:=fun n => V N W a b R (X N p) n p) (by
      intro n hn hne
      by_contra hno
      unfold allowed at hno
      exact hne (by simp [V,(mem_filter.mp hn).2,hno]))]
  refine sum_bij (fun qr _ => p*(qr.1*qr.2)) ?_ ?_ ?_ ?_
  · intro qr hv
    obtain ⟨hq,hr,h1,h2,hle,hwin⟩ := key hv
    obtain ⟨hmin,hs,hc,hqeq⟩ := tri_props hp hq hr h1 h2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hp.pos (Nat.mul_pos hq.pos hr.pos),uptoN ht hle⟩,
      hmin,hs,hle,Or.inr hc⟩,by omega⟩,?_⟩
    unfold allowed
    rwa [hqeq]
  · rintro ⟨q,r⟩ hv ⟨q',r'⟩ hv' eq'
    obtain ⟨hq,hr,_,hlt,_⟩ := key hv
    obtain ⟨hq',hr',_,hlt',_⟩ := key hv'
    have e : q*r=q'*r' := Nat.eq_of_mul_eq_mul_left hp.pos eq'
    have e' : q=q' := (two_first hq hr hlt).symm.trans ((congrArg Nat.minFac e).trans
      (two_first hq' hr' hlt'))
    subst q'
    have : r=r' := Nat.eq_of_mul_eq_mul_left hq.pos e
    subst r'
    rfl
  · intro n hn
    obtain ⟨h0,hwin⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_filter.mp h0
    have h3 := (mem_filter.mp h1).2.2.2.2.resolve_left h2
    obtain ⟨q,r,hq,hr,hlt,hlt',rfl⟩ := three_raw hp h1 h3
    have hu := (mem_filter.mp h1).2.2.2.1
    have hq2 := (Nat.mul_le_mul_left p (Nat.mul_le_mul_left q hlt'.le)).trans (uptoN ht hu)
    unfold allowed at hwin
    rw [(tri_props hp hq hr hlt hlt').2.2.2] at hwin
    refine ⟨⟨q,r⟩,mem_sigma.mpr ⟨?_,(tri_bound h hp hq ht).mpr ⟨hr,hlt',hu⟩⟩,rfl⟩
    exact mem_filter.mpr ⟨(mid_iff h hp.pos).mpr ⟨hq,hlt.le,hq2,hwin⟩,hlt⟩
  · intro qr hv
    obtain ⟨hq,hr,h1,h2,_,hwin⟩ := key hv
    obtain ⟨_,_,hc,hqeq⟩ := tri_props hp hq hr h1 h2
    simp [V,hc,hqeq,hwin]

theorem raw_sum (h : large N) (hp : p.Prime) (ht : t ∈ I)
    (W a b : ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    (∑ n ∈ raw N p t, V N W a b R (X N p) n p) = approx N p W a b R t := by
  rw [← sum_filter_add_sum_filter_not _ (fun n : ℕ => n.primeFactors.card = 2),
    raw_two_sum h hp ht,raw_three_sum h hp ht]
  rfl

end Lay
