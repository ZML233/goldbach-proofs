import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Finset Filter
open scoped Classical

private theorem rg_order {n : ℕ} (hn : 1 ≤ n) : A n ≤ B n ∧ B n ≤ C n := by
  have h₁ : 0 < Nat.nthRoot 3 n := by
    apply (Nat.le_nthRoot_iff (show 3 ≠ 0 by decide)).mpr
    simpa only [one_pow]
  have h₂ : (Nat.nthRoot 3 n)^3 ≤ n := Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))
  have h₃ : (Nat.nthRoot 5 (n^2))^5 ≤ n^2 := Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))
  constructor
  · apply Nat.succ_le_succ
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    calc
      _ ≤ (Nat.nthRoot 3 n)^(3*2) := Nat.pow_le_pow_right h₁ (by decide)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left h₂ 2
  · apply Nat.succ_le_succ
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    calc
      (Nat.nthRoot 5 (n^2))^25 = ((Nat.nthRoot 5 (n^2))^5)^5 := pow_mul _ 5 5
      _ ≤ (n^2)^5 := Nat.pow_le_pow_left h₃ 5
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right hn (by decide)

private theorem rg_top {n : ℕ} (hn : 4^25 < n) : 4*(C n - 1)^2 < n := by
  have hn' : 0 < n := by omega
  have hc : (C n - 1)^25 ≤ n^12 := by
    rw [C, Nat.add_sub_cancel]
    exact Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))
  have hlt : (4*(C n - 1)^2)^25 < n^25 := by
    calc
      _ = 4^25 * ((C n - 1)^25)^2 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 4^25 * (n^12)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)
      _ < n * (n^12)^2 := Nat.mul_lt_mul_of_pos_right hn (by positivity)
      _ = n^25 := by rw [← pow_mul, ← pow_succ']
  exact lt_of_not_ge fun h => hlt.not_ge (Nat.pow_le_pow_left h 25)

private theorem rg_data :
    ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ 10002 ≤ A n ∧ A n ≤ B n ∧ B n ≤ C n ∧
      4*(C n - 1)^2 < n := by
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (10002^3),
    eventually_gt_atTop (4^25)] with n hn hm hk
  have h₁ := (Nat.le_nthRoot_iff (show 3 ≠ 0 by decide)).mpr hm
  have h₂ := rg_order (n := n) (by omega)
  exact ⟨hn, by unfold A; omega, h₂.1, h₂.2, rg_top hk⟩

private theorem rg_lam_prime {p : ℕ} (hp : p.Prime) : lam p = -1 := by
  simp [lam, Nat.primeFactorsList_prime hp]

private theorem rg_factor {n x : ℕ} (hn : 8 ≤ n) (hc : 4*(C n - 1)^2 < n)
    (hx : x ∈ box n) (hr : A n ≤ x.minFac) :
    x.primeFactors.card ≤ 2 ∧
    (∀ q, Nat.Prime q → q ∣ x → q < C n → q = x.minFac) ∧
    (x.minFac < C n → lam x = 1) := by
  simp only [box, mem_Ioc] at hx
  have hx₁ : 2 ≤ x := by omega
  have hx₂ : (C n - 1)^2 < x := by omega
  have hp := Nat.minFac_prime (n := x) (by omega)
  by_cases hxp : Nat.Prime x
  · have hcx : C n ≤ x := by
      by_contra! h
      have he := (Nat.le_self_pow (show 2 ≠ 0 by decide) x).trans
        (Nat.pow_le_pow_left (show x ≤ C n - 1 by omega) 2)
      omega
    rw [hxp.primeFactors, card_singleton, hxp.minFac_eq]
    refine ⟨by decide, ?_, fun h => (h.not_ge hcx).elim⟩
    intro q hq hqd _
    exact ((Nat.dvd_prime hxp).mp hqd).resolve_left hq.ne_one
  obtain ⟨y,hy⟩ := Nat.minFac_dvd x
  have hy₂ : 2 ≤ y := by
    by_contra! h
    interval_cases y
    · rw [mul_zero] at hy
      omega
    · rw [mul_one] at hy
      exact hxp (hy ▸ hp)
  have hy' : Nat.Prime y := by
    have hq := Nat.minFac_prime (n := y) (by omega)
    have hq' : y.minFac ∣ x := (Nat.minFac_dvd y).trans (by
      exact hy.symm ▸ (dvd_mul_left y x.minFac))
    have hpq := Nat.minFac_le_of_dvd hq.two_le hq'
    by_contra hnp
    have hk := (Nat.pow_le_pow_left hpq 2).trans (Nat.minFac_sq_le_self (by omega) hnp)
    have hn' : n < x.minFac^3 := (Nat.nthRoot_lt_iff (show 3 ≠ 0 by decide)).mp hr
    have hpx : x.minFac^3 ≤ x := calc
      _ = x.minFac * x.minFac^2 := pow_succ' _ _
      _ ≤ x.minFac * y := Nat.mul_le_mul_left _ hk
      _ = x := hy.symm
    omega
  have hd : y ∣ x := by rw [hy]; exact dvd_mul_left _ _
  have hpy := Nat.minFac_le_of_dvd hy'.two_le hd
  have hcy : C n ≤ y := by
    by_contra! h
    have hh : x ≤ (C n - 1)^2 := calc
      _ = x.minFac * y := hy
      _ ≤ (C n - 1) * (C n - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := (sq _).symm
    omega
  have he : x.primeFactors = {x.minFac} ∪ {y} := calc
    _ = (x.minFac * y).primeFactors := congrArg Nat.primeFactors hy
    _ = _ := by rw [Nat.primeFactors_mul hp.ne_zero hy'.ne_zero, hp.primeFactors, hy'.primeFactors]
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact (card_union_le _ _).trans (by rw [card_singleton,card_singleton])
  · intro q hq hqd hqc
    have hm := Nat.mem_primeFactors.mpr ⟨hq,hqd,by omega⟩
    rw [he, mem_union, mem_singleton, mem_singleton] at hm
    omega
  · intro _
    calc
      lam x = lam (x.minFac * y) := congrArg lam hy
      _ = 1 := by rw [lam_mul hp.pos hy'.pos, rg_lam_prime hp, rg_lam_prime hy']; norm_num

private theorem rg_g {n x : ℕ} (hx : 2 ≤ x) (ha : 10002 ≤ x.minFac)
    (hpf : x.primeFactors.card ≤ 2) :
    1 ≤ g n x ∧ g n x ≤ 10003/10000 := by
  let S := (primes n).filter (· ∣ x)
  have hs : S ⊆ x.primeFactors := by
    intro p hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp').2,hd,by omega⟩
  have hf : ∀ p ∈ S, 1 ≤ 1+1/((p:ℝ)-2) ∧ 1+1/((p:ℝ)-2) ≤ 10001/10000 := by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp (hs hp)
    have hu : (10002:ℝ) ≤ p := by exact_mod_cast ha.trans (Nat.minFac_le_of_dvd hp'.two_le hd)
    have hu' : (0:ℝ) < (p:ℝ)-2 := by linarith only [hu]
    have hle : 1/((p:ℝ)-2) ≤ 1/10000 := (div_le_iff₀ hu').mpr (by linarith only [hu])
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith only [hle]⟩
  refine ⟨one_le_prod₀ fun p hp => (hf p hp).1,?_⟩
  calc
    _ ≤ ∏ _p ∈ S, (10001/10000:ℝ) := prod_le_prod₀
      (fun p hp => zero_le_one.trans (hf p hp).1) (fun p hp => (hf p hp).2)
    _ = (10001/10000:ℝ)^S.card := prod_const _
    _ ≤ (10001/10000:ℝ)^2 := pow_le_pow_right₀ (by norm_num) ((card_le_card hs).trans hpf)
    _ ≤ _ := by norm_num

private theorem rg_interval {a b c x : ℕ} (hb : b ≤ c) (hp : x.minFac.Prime)
    (hpf : ∀ q, Nat.Prime q → q ∣ x → q < c → q = x.minFac) :
    (((Ico a b).filter Nat.Prime).filter (· ∣ x)) =
       if a ≤ x.minFac ∧ x.minFac < b then {x.minFac} else ∅ := by
  ext q
  simp only [mem_filter, mem_Ico]
  split_ifs with h
  · rw [mem_singleton]
    constructor
    · rintro ⟨⟨⟨_,hqb⟩,hq⟩,hd⟩
      exact hpf q hq hd (hqb.trans_le hb)
    · rintro rfl
      exact ⟨⟨h,hp⟩,Nat.minFac_dvd _⟩
  · simp only [notMem_empty, iff_false]
    rintro ⟨⟨⟨hqa,hqb⟩,hq⟩,hd⟩
    exact h (hpf q hq hd (hqb.trans_le hb) ▸ And.intro hqa hqb)

private theorem rg_value {u v w d : ℝ} (hu : 1 ≤ u ∧ u ≤ 10003/10000)
    (hv : |v| = 1) (hw : |w| ≤ 1) (he : v * w = w) (hd : |d| ≤ 1/10000) :
    1 + t * w - 1/1000 ≤ u * (1 + t * v * (w-d)) ∧
    u * (1 + t * v * (w-d)) ≤ 1 + t * w + 1/1000 := by
  have h₁ : |v*d| ≤ 1/10000 := by rw [abs_mul, hv, one_mul]; exact hd
  rw [abs_le] at h₁ hw
  have h₂ : 0 ≤ 1 + t * w - t * (v*d) := by
    unfold t
    linarith only [hw.1,h₁.2]
  rw [mul_sub, mul_assoc t v w, he, mul_assoc t v d, ← add_sub_assoc]
  constructor
  · have hm := mul_le_mul_of_nonneg_right hu.1 h₂
    unfold t at *
    linarith only [hm,h₁.2]
  · have hm := mul_le_mul_of_nonneg_right hu.2 h₂
    unfold t at *
    linarith only [hm,hw.2,h₁.1]

private theorem rg_point {n x : ℕ} (hn : 8 ≤ n) (ha : 10002 ≤ A n)
    (hbc : B n ≤ C n) (hc : 4*(C n - 1)^2 < n) (ho : |offset n| ≤ 1/10000)
    (hx : x ∈ box n) (hr : A n ≤ x.minFac) :
    (x.minFac < B n → 1489/1000 ≤ wt n x) ∧
    (B n ≤ x.minFac → x.minFac < C n → 509/1000 ≤ wt n x ∧ wt n x ≤ 511/1000) ∧
    (C n ≤ x.minFac → 999/1000 ≤ wt n x ∧ wt n x ≤ 1001/1000) := by
  have hx' : 2 ≤ x := by simp only [box, mem_Ioc] at hx; omega
  have hp := Nat.minFac_prime (n := x) (by omega)
  obtain ⟨hpf,hq,hlam⟩ := rg_factor hn hc hx hr
  have hg := rg_g (n := n) hx' (ha.trans hr) hpf
  have ht : tag n x = if x.minFac < B n then 1 else
      if x.minFac < C n then -1 else 0 := by
    rw [tag, left, right, rg_interval hbc hp hq, rg_interval le_rfl hp hq]
    split_ifs <;> first | omega | norm_num
  have hw : |tag n x| ≤ 1 := by rw [ht]; split_ifs <;> norm_num
  have he : lam x * tag n x = tag n x := by
    by_cases hm : x.minFac < C n
    · rw [hlam hm, one_mul]
    rw [ht, ite_eq_right (by omega : ¬x.minFac < B n), ite_eq_right hm, mul_zero]
  have hv : 1 + t * tag n x - 1/1000 ≤ wt n x ∧
      wt n x ≤ 1 + t * tag n x + 1/1000 := rg_value hg (lam_abs x) hw he ho
  rw [ht,t] at hv
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [ite_eq_left h] at hv
    linarith only [hv.1]
  · intro h h'
    rw [ite_eq_right h.not_gt, ite_eq_left h'] at hv
    constructor <;> linarith only [hv.1,hv.2]
  · intro h
    rw [ite_eq_right (hbc.trans h).not_gt, ite_eq_right h.not_gt] at hv
    constructor <;> linarith only [hv.1,hv.2]

private theorem rg_R {n : ℕ} (ha : 10002 ≤ A n) :
    R n = roughs n (A n) := by
  ext x
  simp only [R, pool, roughs, rough, mem_filter]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, ?_⟩
  rintro ⟨hx,hr⟩
  refine ⟨⟨hx,Nat.not_even_iff_odd.mp ?_⟩,hr⟩
  intro he
  have hp := Nat.minFac_le_of_dvd le_rfl (even_iff_two_dvd.mp he)
  omega

private theorem rg_cut (n : ℕ) (s u : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (h : (s.filter fun x => ¬ p x) = u) :
    (((s.filter p).card : ℝ) + (u.card : ℝ) = s.card) ∧
    (∑ x ∈ s.filter p, wt n x) + (∑ x ∈ u, wt n x) = ∑ x ∈ s, wt n x := by
  have h₁ := card_filter_add_card_filter_not (s := s) p
  have h₂ := sum_filter_add_sum_filter_not s p (wt n)
  rw [h] at h₁ h₂
  exact ⟨by exact_mod_cast h₁,h₂⟩

private theorem rg_split {n : ℕ} (ha : 10002 ≤ A n)
    (hab : A n ≤ B n) (hbc : B n ≤ C n) :
    let J := (roughs n (B n)).filter fun x => x.minFac < C n
    ((H n).card:ℝ) + (roughs n (B n)).card = ((roughs n (A n)).card:ℝ) ∧
    (J.card:ℝ) + (roughs n (C n)).card = ((roughs n (B n)).card:ℝ) ∧
    (∑ x ∈ H n, wt n x) + ((∑ x ∈ J, wt n x) + (∑ x ∈ roughs n (C n), wt n x)) =
      ∑ x ∈ R n, wt n x := by
  have h₁ : ((R n).filter fun x => ¬ hit n x) = roughs n (B n) := by
    rw [rg_R ha]
    ext x
    simp only [mem_filter, roughs, hit, not_lt]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hab.trans h.2⟩,h.2⟩⟩
  have h₂ : ((roughs n (B n)).filter fun x => ¬ x.minFac < C n) = roughs n (C n) := by
    ext x
    simp only [mem_filter, roughs, not_lt]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hbc.trans h.2⟩,h.2⟩⟩
  obtain ⟨ha₁,ha₂⟩ := rg_cut n _ _ (hit n) h₁
  obtain ⟨hb₁,hb₂⟩ := rg_cut n _ _ (fun x => x.minFac < C n) h₂
  rw [← hb₂] at ha₂
  exact ⟨ha₁.trans (by rw [rg_R ha]),hb₁,ha₂⟩

private theorem rg_balance {k a b c d e u v w y : ℝ}
    (ha : |a - 1693/1000*k| ≤ k/1000) (hb : |b - 14055/10000*k| ≤ k/1000)
    (hc : |c - 108/100*k| ≤ k/1000) (hd : d+b=a) (he : e+c=b)
    (hs : u+(v+w)=y) (hu : d*(1489/1000) ≤ u)
    (hv : e*(509/1000) ≤ v ∧ v ≤ e*(511/1000))
    (hw : c*(999/1000) ≤ w ∧ w ≤ c*(1001/1000)) :
    k ≤ y ∧ 101/100*y ≤ 4*u := by
  rw [abs_le] at ha hb hc
  have hk : 0 ≤ k := by linarith only [ha.1,ha.2]
  constructor
  · linarith only [hk,ha.1,hb.1,hb.2,hc.1,hc.2,hd,he,hs,hu,hv.1,hw.1]
  · linarith only [hk,ha.1,hb.2,hc.1,hc.2,hd,he,hs,hu,hv.2,hw.2]

private theorem rg_pair {n : ℕ} {s : Finset ℕ} {l u : ℝ}
    (h : ∀ x ∈ s, l ≤ wt n x ∧ wt n x ≤ u) :
    (s.card:ℝ)*l ≤ ∑ x ∈ s, wt n x ∧ (∑ x ∈ s, wt n x) ≤ (s.card:ℝ)*u := by
  simpa only [nsmul_eq_mul] using And.intro
    (card_nsmul_le_sum s (wt n) l fun x hx => (h x hx).1)
    (sum_le_card_nsmul s (wt n) u fun x hx => (h x hx).2)

theorem rough_gap (h : RoughApprox) (ho : Vanish offset) : GapWt := by
  filter_upwards [rg_data, h, ho (1/10000) (by norm_num)] with n hn hap hoff
  obtain ⟨hn,ha,hab,hbc,hc⟩ := hn
  obtain ⟨h₁,h₂,h₃⟩ := hap
  obtain ⟨hd,he,hs⟩ := rg_split ha hab hbc
  refine rg_balance h₁ h₂ h₃ hd he hs ?_ (rg_pair ?_) (rg_pair ?_)
  · rw [← nsmul_eq_mul]
    apply card_nsmul_le_sum
    intro x hx
    obtain ⟨hR,hm⟩ := mem_filter.mp hx
    rw [rg_R ha] at hR
    obtain ⟨hx',hr⟩ := mem_filter.mp hR
    exact (rg_point hn ha hbc hc hoff hx' hr).1 hm
  · intro x hx
    obtain ⟨hb,hm⟩ := mem_filter.mp hx
    obtain ⟨hx',hr⟩ := mem_filter.mp hb
    exact (rg_point hn ha hbc hc hoff hx' (hab.trans hr)).2.1 hr hm
  · intro x hx
    obtain ⟨hx',hr⟩ := mem_filter.mp hx
    exact (rg_point hn ha hbc hc hoff hx' ((hab.trans hbc).trans hr)).2.2 hr

end Band
end
