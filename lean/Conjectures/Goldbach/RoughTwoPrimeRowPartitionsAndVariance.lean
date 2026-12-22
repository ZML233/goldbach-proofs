import Mathlib

/- Partition rough squarefree products by the least and greatest primes and complete the square. -/

section
noncomputable section
namespace RW
open Finset
open scoped Classical
abbrev low (n : ℕ) := Squarefree n ∧ (n.primeFactors.card = 1 ∨ n.primeFactors.card = 2)
def E (N : ℕ) (z : ℝ) := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ (n.primeFactors.card = 2 ∨ n.primeFactors.card = 3) ∧
      ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
def P (N : ℕ) (z : ℝ) := (Finset.range N).filter (fun p : ℕ => p.Prime ∧ z ≤ (p:ℝ) ∧ p^2 ≤ N)
def D (N : ℕ) (z : ℝ) := (Finset.Ico 2 N).filter (fun d : ℕ =>
      low d ∧ z ≤ (d.minFac:ℝ) ∧ (d:ℝ)*z ≤ (N:ℝ) ∧
      d^3 ≤ N^2 ∧ d.minFac^2 ≤ N)
def A (N : ℕ) (z : ℝ) (p : ℕ) := (D N z).filter (fun d => d.minFac = p)
def U (N : ℕ) (f : ℕ → ℝ) (p : ℕ) := ∑ m ∈ (Finset.Ico 2 N).filter (fun m : ℕ =>
      p*m < N ∧ low m ∧ p < m.minFac), f (p*m)
def H (N : ℕ) (z : ℝ) (p : ℕ) := ∑ d ∈ A N z p, (1:ℝ)/(d:ℝ)
def a (N : ℕ) (z : ℝ) (f : ℕ → ℝ) (p : ℕ) := max 0 (U N f p)/H N z p
def Z (N : ℕ) (f : ℕ → ℝ) (d : ℕ) := ∑ q ∈ (Finset.range N).filter (fun q : ℕ =>
      q.Prime ∧ d*q < N ∧ ∀ l ∈ d.primeFactors, l < q), f (d*q)
end RW
end

section
noncomputable section
namespace RW
open Finset
open scoped Classical
private lemma row_cases {n : ℕ} (h : low n) :
    n.Prime ∨ ∃ p q : ℕ, p < q ∧ p.Prime ∧ q.Prime ∧ p*q = n := by
  rcases h with ⟨hs,ha|hb⟩
  · obtain ⟨p,hp⟩ := card_eq_one.mp ha
    have hq := Nat.prime_of_mem_primeFactors (n:=n) (show p ∈ n.primeFactors by simp [hp])
    left
    rwa [← Nat.prod_primeFactors_of_squarefree hs,hp,prod_singleton]
  · exact Or.inr ((Nat.squarefree_and_primeFactors_card_eq_two_iff n).mp ⟨hs,hb⟩)

private lemma row_one {p : ℕ} (hp : p.Prime) : low p :=
  ⟨hp.squarefree,Or.inl (by simp [hp.primeFactors])⟩

private lemma row_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    low (p*q) ∧ (p*q).minFac = p ∧ (p*q).primeFactors = {p,q} := by
  have hh := (Nat.squarefree_and_primeFactors_card_eq_two_iff _).mpr
    ⟨p,q,h,hp,hq,rfl⟩
  have he : (p*q).primeFactors = {p,q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors]
    simp
  refine ⟨⟨hh.1,Or.inr hh.2⟩,le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)) ?_,he⟩
  have hn : 2 ≤ p*q := hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have ht : (p*q).minFac ∈ (p*q).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
  rw [he,mem_insert,mem_singleton] at ht
  omega

private def rowQ (N d : ℕ) := (range N).filter (fun q : ℕ =>
      q.Prime ∧ d*q < N ∧ ∀ l ∈ d.primeFactors, l < q)
private def rowS (N : ℕ) (z : ℝ) (p : ℕ) := (A N z p).sigma (rowQ N)

private lemma row_pack {N p d q : ℕ} {z : ℝ} (hp : p ∈ P N z)
    (hd : low d) (hd' : d.minFac = p) (hq : q.Prime)
    (hq' : ∀ l ∈ d.primeFactors, l < q) (hb : d ≤ q^2) (hn : d*q < N) :
    (⟨d,q⟩ : Σ _ : ℕ, ℕ) ∈ rowS N z p := by
  obtain ⟨_,pp,hz,hs⟩ := mem_filter.mp hp
  have hnz : d ≠ 0 := hd.1.ne_zero
  have hpd : p ∣ d := hd' ▸ Nat.minFac_dvd d
  have hd2 := pp.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hpd)
  have ht := hq' p (Nat.mem_primeFactors.mpr ⟨pp,hpd,hnz⟩)
  have hdN := (Nat.le_mul_of_pos_right d hq.pos).trans_lt hn
  have hqN := (Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hnz)).trans_lt hn
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hd2,hdN⟩,hd,
    hd'.symm ▸ hz,?_,?_,by rw [hd']; exact hs⟩,hd'⟩,
    mem_filter.mpr ⟨mem_range.mpr hqN,hq,hn,hq'⟩⟩
  · exact (mul_le_mul_of_nonneg_left (hz.trans (by exact_mod_cast ht.le : (p:ℝ) ≤ q))
      (Nat.cast_nonneg d)).trans (by exact_mod_cast hn.le)
  · calc
      d^3 = d^2*d := by ring
      _ ≤ d^2*q^2 := Nat.mul_le_mul_left _ hb
      _ ≤ N^2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left hn.le _

private lemma row_max {N d q t : ℕ} (h : q ∈ rowQ N d)
    (ht : t.Prime) (hd : d ≠ 0) (htd : t ∣ d*q) : t ≤ q := by
  obtain ⟨_,hq,_,hh⟩ := mem_filter.mp h
  rcases ht.dvd_mul.mp htd with h|h
  · exact (hh _ (Nat.mem_primeFactors.mpr ⟨ht,h,hd⟩)).le
  · exact Nat.le_of_dvd hq.pos h

theorem row (N : ℕ) (z : ℝ) (f : ℕ → ℝ) (_hN : 2 ≤ N) (_hz : 2 ≤ z)
    (p : ℕ) (hp : p ∈ P N z) : U N f p = ∑ d ∈ A N z p, Z N f d := by
  have pp := (mem_filter.mp hp).2.1
  let u (t : Σ _ : ℕ, ℕ) := t.1*t.2/p
  have hu (t : Σ _ : ℕ, ℕ) (ht : t ∈ rowS N z p) : p*u t = t.1*t.2 := by
    have he := (mem_filter.mp (mem_sigma.mp ht).1).2
    have hv : p ∣ t.1 := he ▸ Nat.minFac_dvd t.1
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left hv _)
  unfold U Z
  symm
  rw [sum_sigma']
  change (∑ t ∈ rowS N z p, f (t.1*t.2)) = _
  refine sum_bij (fun t _ => u t) ?_ ?_ ?_ (fun t ht => by rw [hu t ht])
  · rintro ⟨d,q⟩ h
    obtain ⟨hd,hq⟩ := mem_sigma.mp h
    change d ∈ A N z p at hd
    change q ∈ rowQ N d at hq
    obtain ⟨hd',he⟩ := mem_filter.mp hd
    obtain ⟨_,hq,hn,hl⟩ := mem_filter.mp hq
    have hr : low d := (mem_filter.mp hd').2.1
    let m := u ⟨d,q⟩
    have hm : p*m = d*q := hu _ h
    have hn' : p*m < N := hm.trans_lt hn
    have hmn := (Nat.le_mul_of_pos_left m pp.pos).trans_lt hn'
    suffices hg : 2 ≤ m ∧ low m ∧ p < m.minFac from
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hg.1,hmn⟩,hn',hg.2⟩
    change d.minFac = p at he
    change ∀ l ∈ d.primeFactors, l < q at hl
    rcases row_cases hr with pd|⟨a,b,hab,pa,pb,hde⟩
    · have hdp := pd.minFac_eq.symm.trans he
      have hpq := hl d (by simp [pd.primeFactors])
      rw [hdp] at hm hpq
      have hmq := Nat.eq_of_mul_eq_mul_left pp.pos hm
      rw [hmq,hq.minFac_eq]
      exact ⟨hq.two_le,row_one hq,hpq⟩
    · have hv := row_two pa pb hab
      rw [← hde,hv.2.1] at he
      rw [← hde,hv.2.2] at hl
      have hbq := hl b (by simp)
      rw [← hde,he,mul_assoc] at hm
      have hmq := Nat.eq_of_mul_eq_mul_left pp.pos hm
      have hb := row_two pb hq hbq
      rw [hmq,hb.2.1,← he]
      exact ⟨pb.two_le.trans (Nat.le_mul_of_pos_right b hq.pos),hb.1,hab⟩
  · intro x hx y hy h
    have H := (hu _ hx).symm.trans ((congrArg (p * ·) h).trans (hu _ hy))
    have Hx := mem_sigma.mp hx
    have Hy := mem_sigma.mp hy
    have dx := (mem_filter.mp (mem_filter.mp Hx.1).1).2.1.1.ne_zero
    have dy := (mem_filter.mp (mem_filter.mp Hy.1).1).2.1.1.ne_zero
    have px := (mem_filter.mp Hx.2).2.1
    have py := (mem_filter.mp Hy.2).2.1
    have eq : x.2 = y.2 := le_antisymm
      (row_max Hy.2 px dy (H ▸ dvd_mul_left _ _))
      (row_max Hx.2 py dx (H.symm ▸ dvd_mul_left _ _))
    rw [eq] at H
    exact Sigma.ext (Nat.eq_of_mul_eq_mul_right py.pos H) (heq_of_eq eq)
  · intro m hm
    obtain ⟨_,hn,hm,hl⟩ := mem_filter.mp hm
    rcases row_cases hm with pm|⟨r,q,hrq,pr,pq,rfl⟩
    · rw [pm.minFac_eq] at hl
      refine ⟨⟨p,m⟩,row_pack hp (row_one pp) pp.minFac_eq pm ?_ ?_ hn,?_⟩
      · simpa [pp.primeFactors] using hl
      · exact hl.le.trans (by rw [sq]; exact Nat.le_mul_of_pos_right m pm.pos)
      · exact Nat.mul_div_cancel_left m pp.pos
    · rw [(row_two pr pq hrq).2.1] at hl
      have hv := row_two pp pr hl
      rw [← mul_assoc] at hn
      refine ⟨⟨p*r,q⟩,row_pack hp hv.1 hv.2.1 pq ?_ ?_ hn,?_⟩
      · simp [hv.2.2,hrq,hl.trans hrq]
      · rw [sq]; exact Nat.mul_le_mul (hl.trans hrq).le hrq.le
      · change p*r*q/p = r*q
        rw [mul_assoc,Nat.mul_div_cancel_left _ pp.pos]
end RW
end

section
noncomputable section
namespace RW
open Finset
open scoped Classical

private lemma rw_card {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hc : p.Coprime m) :
    (p*m).primeFactors.card = m.primeFactors.card+1 := by
  have hn : p ∉ m.primeFactors := fun h => hp.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hp.ne_zero hm,hp.primeFactors,singleton_union,card_insert_of_notMem hn]

private lemma rw_decomp {N n : ℕ} {z : ℝ} (h : n ∈ E N z) :
    n.minFac ∈ P N z ∧ ∃ m ∈ Ico 2 N, n.minFac*m = n ∧ low m ∧ n.minFac < m.minFac := by
  obtain ⟨hn,hs,hc,hz⟩ := mem_filter.mp h
  obtain ⟨hl,hr⟩ := mem_Ico.mp hn
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpos := hp.pos
  have hpn : p ≤ n := Nat.minFac_le (by omega)
  have hzp := hz p (hp.mem_primeFactors (Nat.minFac_dvd _) (by omega))
  obtain ⟨m,hm⟩ : p ∣ n := Nat.minFac_dvd _
  have hm0 : m ≠ 0 := by intro ho; rw [ho,mul_zero] at hm; omega
  rw [hm] at hs hc
  obtain ⟨hcp,_,hs⟩ := Nat.squarefree_mul_iff.mp hs
  rw [rw_card hp hm0 hcp] at hc
  have hm1 : m ≠ 1 := by intro ho; simp [ho] at hc
  have hm2 : 2 ≤ m := by omega
  have hmn : m ≤ n := Nat.le_of_dvd (by omega) (by rw [hm]; exact dvd_mul_left m p)
  have hpm : p < m.minFac := by
    have hle : p ≤ m.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hm1).two_le
      ((Nat.minFac_dvd m).trans (by rw [hm]; exact dvd_mul_left m p))
    exact hle.lt_of_ne (fun h => hp.coprime_iff_not_dvd.mp hcp (h.symm ▸ Nat.minFac_dvd m))
  have hsq : p^2 ≤ N := by
    rw [sq]
    exact (Nat.mul_le_mul_left p (hpm.le.trans (Nat.minFac_le (by omega)))).trans
      (hm.symm.le.trans hr.le)
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (hpn.trans_lt hr),hp,hzp,hsq⟩,m,
    mem_Ico.mpr ⟨hm2,hmn.trans_lt hr⟩,hm.symm,⟨hs,by omega⟩,hpm⟩

theorem splitE (N : ℕ) (z : ℝ) (f : ℕ → ℝ) (_hN : 2 ≤ N) (_hz : 2 ≤ z) :
    (∑ n ∈ E N z, f n) = ∑ p ∈ P N z, U N f p := by
  have hmap : (E N z : Set ℕ).MapsTo Nat.minFac (P N z) := fun _ h => (rw_decomp h).1
  rw [←sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,hp,hz,_⟩ := mem_filter.mp hp
  symm
  unfold U
  refine sum_bij (fun m _ => p*m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm,hn,⟨hs,hc⟩,hlt⟩ := mem_filter.mp hm
    have hm2 := (mem_Ico.mp hm).1
    have hm0 : m ≠ 0 := by omega
    have hp2 := hp.two_le
    have hn2 : 2 ≤ p*m := by nlinarith
    have hcp := hp.coprime_iff_not_dvd.mpr (fun h =>
      hlt.not_ge (Nat.minFac_le_of_dvd hp.two_le h))
    have he : (p*m).minFac = p := by
      apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m))
      have hpm := Nat.minFac_prime (show p*m ≠ 1 by omega)
      rcases hpm.dvd_mul.mp (Nat.minFac_dvd _) with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq hpm hp).mp h).symm.le
      · exact hlt.le.trans (Nat.minFac_le_of_dvd hpm.two_le h)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hn2,hn⟩,
      Nat.squarefree_mul_iff.mpr ⟨hcp,hp.squarefree,hs⟩,?_,?_⟩,he⟩
    · rw [rw_card hp hm0 hcp]; omega
    · intro q hq
      obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
      exact hz.trans (Nat.cast_le.mpr (he ▸ Nat.minFac_le_of_dvd hq.two_le hd))
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨_,m,hm,h,hl,ht⟩ := rw_decomp hn
    rw [he] at h ht
    exact ⟨m,mem_filter.mpr ⟨hm,h ▸ (mem_Ico.mp (mem_filter.mp hn).1).2,hl,ht⟩,h⟩

end RW
end

section
noncomputable section
namespace RW
open Finset
open scoped Classical

lemma hpos (N : ℕ) (z : ℝ) (p : ℕ) (hp : p ∈ P N z) : 0 < H N z p := by
  obtain ⟨hn,hp,hz,hs⟩ := mem_filter.mp hp
  have hlow : low p := ⟨hp.squarefree,Or.inl (by simp [hp.primeFactors])⟩
  have hpn := hp.two_le
  have hr : p^3 ≤ N^2 := calc
    p^3 ≤ p^4 := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (p^2)^2 := by ring
    _ ≤ N^2 := Nat.pow_le_pow_left hs 2
  have hmem : p ∈ A N z p := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hpn,mem_range.mp hn⟩,hlow,?_,?_,hr,?_⟩,hp.minFac_eq⟩
    · simpa [hp.minFac_eq] using hz
    · have hx := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg p)
      refine hx.trans ?_
      rw [←sq]
      exact_mod_cast hs
    · simpa [hp.minFac_eq]
  refine sum_pos (fun d hd => ?_) ⟨p,hmem⟩
  have hd2 := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  positivity

lemma per_term (d x a : ℝ) (hd : 0 < d) :
    d*(max 0 x)^2 =
      (2*a*x - a^2*(1/d)) + (d*(max 0 x - a/d)^2 + 2*a*max 0 (-x)) := by
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
    field_simp
    ring
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    field_simp
    ring

lemma per_row (x h : ℝ) (hh : 0 < h) :
    2*(max 0 x/h)*x - (max 0 x/h)^2*h = (max 0 x)^2/h := by
  rcases le_total x 0 with hx|hx
  · simp [max_eq_left hx]
  rw [max_eq_right hx]
  field_simp
  ring

theorem variance (N : ℕ) (z : ℝ) (f : ℕ → ℝ)
    (hs : ∀ p ∈ P N z, U N f p = ∑ d ∈ A N z p, Z N f d) :
    (∑ d ∈ D N z, (d:ℝ) * (max 0 (Z N f d))^2) =
      (∑ p ∈ P N z, (max 0 (U N f p))^2 / H N z p) +
      ∑ d ∈ D N z, ((d:ℝ) * (max 0 (Z N f d) - a N z f d.minFac / (d:ℝ))^2 +
        2 * a N z f d.minFac * max 0 (-Z N f d)) := by
  have h2 (d : ℕ) (hd : d ∈ D N z) := (mem_Ico.mp (mem_filter.mp hd).1).1
  have hmap (d : ℕ) (hd : d ∈ D N z) : d.minFac ∈ P N z := by
    obtain ⟨hi,_,hz,_,_,hd2⟩ := mem_filter.mp hd
    obtain ⟨hd',hn⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.minFac_le (by omega)).trans_lt hn),
      Nat.minFac_prime (by omega),hz,hd2⟩
  rw [sum_congr (s₂:=D N z) rfl (fun d hd => per_term d (Z N f d) (a N z f d.minFac)
    (by have := h2 d hd; positivity)),sum_add_distrib]
  congr 1
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro p hp
  calc
    _ = ∑ d ∈ A N z p, (2*a N z f p*Z N f d - (a N z f p)^2 * (1/(d:ℝ))) := by
      apply sum_congr rfl
      intro d hd
      rw [show d.minFac=p from (mem_filter.mp hd).2]
    _ = _ := by
      rw [sum_sub_distrib,←mul_sum,←mul_sum,← hs p hp]
      exact per_row _ _ (hpos N z p hp)
end RW
end

section
theorem Conjectures.Goldbach.RoughTwoPrimeRowPartitionsAndVariance : (by
  classical
  exact
    ∀ (N : ℕ) (z : ℝ) (f : ℕ → ℝ), 2 ≤ N → 2 ≤ z →
    let low := fun n : ℕ => Squarefree n ∧
      (n.primeFactors.card = 1 ∨ n.primeFactors.card = 2)
    let E : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ =>
      Squarefree n ∧ (n.primeFactors.card = 2 ∨ n.primeFactors.card = 3) ∧
      ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let P := (Finset.range N).filter (fun p : ℕ => p.Prime ∧ z ≤ (p:ℝ) ∧ p^2 ≤ N)
    let D : Finset ℕ := (Finset.Ico 2 N).filter (fun d : ℕ =>
      low d ∧ z ≤ (d.minFac:ℝ) ∧ (d:ℝ)*z ≤ (N:ℝ) ∧
      d^3 ≤ N^2 ∧ d.minFac^2 ≤ N)
    let A := fun p : ℕ => D.filter (fun d => d.minFac = p)
    let U := fun p : ℕ => ∑ m ∈ (Finset.Ico 2 N).filter (fun m : ℕ =>
      p*m < N ∧ low m ∧ p < m.minFac), f (p*m)
    let H := fun p : ℕ => ∑ d ∈ A p, (1:ℝ)/(d:ℝ)
    let a := fun p : ℕ => max 0 (U p)/H p
    let Z := fun d : ℕ => ∑ q ∈ (Finset.range N).filter (fun q : ℕ =>
      q.Prime ∧ d*q < N ∧ ∀ l ∈ d.primeFactors, l < q), f (d*q)
    (∀ p ∈ P, 0 < H p ∧ U p = ∑ d ∈ A p, Z d) ∧
    (∑ n ∈ E, f n) = (∑ p ∈ P, U p) ∧
    (∑ d ∈ D, (d:ℝ) * (max 0 (Z d))^2) =
      (∑ p ∈ P, (max 0 (U p))^2/H p) +
      ∑ d ∈ D, ((d:ℝ) * (max 0 (Z d) - a d.minFac / (d:ℝ))^2 +
        2 * a d.minFac * max 0 (-Z d))) := by
  classical
  intro N z f hN hz
  have hs := RW.row N z f hN hz
  exact ⟨fun p hp => ⟨RW.hpos N z p hp,hs p hp⟩,RW.splitE N z f hN hz,
    RW.variance N z f hs⟩
end
