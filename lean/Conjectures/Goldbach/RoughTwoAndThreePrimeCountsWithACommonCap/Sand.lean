import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Defs
import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows

-- Layer counts and factorization identities due to allezgavin.
noncomputable section
open Finset
open scoped Classical
namespace CapRow

def mass (N:ℕ) (b:ℝ) := ∑ p ∈ Lay.P N (1/10), Lay.B N (fun _ => 0) (cut b) (fun _ => 1) (fun _ _ => 1) p 1

private def row (N p : ℕ) (b : ℝ) :=
  (Lay.A N p).filter fun n =>
    n.primeFactors.card = 3 ∧ cut b (Lay.X N p) ≤ Lay.X N (n/p).minFac ∧
    Lay.X N (n/p).minFac ≤ 1

private def counted (N : ℕ) (b : ℝ) :=
  (Lay.P N (1/10)).biUnion fun p => row N p b

private theorem row_min {N p n : ℕ} {b : ℝ} (h : n ∈ row N p b) : n.minFac = p :=
  (mem_filter.mp (mem_filter.mp h).1).2.1

private theorem mass_eq {N : ℕ} {b : ℝ} :
    mass N b = Real.log N/N * ((counted N b).card : ℝ) := by
  unfold mass counted
  rw [card_biUnion]
  · push_cast
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold Lay.B Lay.L
    congr 1
    rw [← sum_filter_of_ne (p := fun n : ℕ => n.primeFactors.card = 3 ∧
        cut b (Lay.X N p) ≤ Lay.X N (n/p).minFac ∧ Lay.X N (n/p).minFac ≤ 1)
        (by
          intro n hn hne
          by_contra h
          have hc := (mem_filter.mp (mem_filter.mp hn).1).2.2.2.2.2.2
          rcases hc with hc|hc
          · exact hne (by simp [Lay.V,hc])
          · have hh : ¬(cut b (Lay.X N p) ≤ Lay.X N (n/p).minFac ∧
                Lay.X N (n/p).minFac ≤ 1) := fun hh => h ⟨hc,hh⟩
            exact hne (by simp [Lay.V,hc,hh]))]
    have eq : ((Lay.A N p).filter fun n : ℕ => (n:ℝ) ≤ 1*(N:ℝ)) = Lay.A N p := by
      apply filter_eq_self.mpr
      intro n hn
      have := (mem_Ico.mp (mem_filter.mp hn).1).2
      simp only [one_mul]
      exact_mod_cast this.le
    rw [eq]
    change (∑ n ∈ row N p b, Lay.V N (fun _ => 0) (cut b) (fun _ => 1)
      (fun _ _ => 1) (Lay.X N p) n p) = _
    calc
      _ = ∑ n ∈ row N p b, (1:ℝ) := by
        refine sum_congr rfl fun n hn => ?_
        have hh := (mem_filter.mp hn).2
        simp [Lay.V,hh.1,hh.2]
      _ = _ := by simp
  · intro p hp q hq hne
    exact disjoint_left.mpr fun n hn hn' => hne ((row_min hn).symm.trans (row_min hn'))

private theorem log_posN {N : ℕ} (hn : 4 ≤ N) : 0 < Real.log N :=
  Real.log_pos (by exact_mod_cast (show 1 < N by omega))

private theorem x_log {N n : ℕ} {a : ℝ} (hn : 4 ≤ N) (hp : 0 < n) :
    a ≤ Lay.X N n ↔ (N:ℝ)^a ≤ n := by
  rw [Lay.X,Lay.L,le_div_iff₀ (log_posN hn), ← Real.log_rpow (by positivity : 0 < (N:ℝ)),
      Real.log_le_log_iff (by positivity) (by positivity)]

private theorem x_upper {N n : ℕ} {a : ℝ} (hn : 4 ≤ N) (hp : 0 < n) :
    Lay.X N n ≤ a ↔ (n:ℝ) ≤ (N:ℝ)^a := by
  rw [Lay.X,Lay.L,div_le_iff₀ (log_posN hn), ← Real.log_rpow (by positivity : 0 < (N:ℝ)),
      Real.log_le_log_iff (by positivity) (by positivity)]

private theorem x_mul {N p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Lay.X N (p*q) = Lay.X N p + Lay.X N q := by
  simp [Lay.X,Nat.cast_mul,Real.log_mul (by positivity : (p:ℝ) ≠ 0)
    (by positivity : (q:ℝ) ≠ 0),add_div]

private theorem pfs_tri {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p*(q*r)).primeFactors = {p,q,r} := by
  rw [Nat.primeFactors_mul hp.ne_zero (Nat.mul_ne_zero hq.ne_zero hr.ne_zero),
    Nat.primeFactors_mul hq.ne_zero hr.ne_zero,hp.primeFactors,hq.primeFactors,hr.primeFactors]
  ext s
  simp only [mem_union,mem_insert,mem_singleton]

private theorem to_raw {N n p : ℕ} (h : n ∈ Lay.A N p) : n ∈ Lay.raw N p 1 := by
  obtain ⟨hm,hmin,hcop,hs,hlo,hhi,hc⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_Ico.mp hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.le⟩,hmin,hs,
    by simpa using (show (n:ℝ) ≤ N by exact_mod_cast h2.le),hc⟩

private theorem lower_incl {N : ℕ} {b : ℝ} (hn : 4 ≤ N) :
    counted N b ⊆ base N b := by
  intro n hm
  obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hm
  obtain ⟨ha,h3,hw,hy⟩ := mem_filter.mp hr
  have hp' := Lay.prime_p hp
  obtain ⟨q,r,hq,hr',hpq,hqr,he⟩ := Lay.three_raw hp' (to_raw ha) h3
  have hN := (mem_Ico.mp (mem_filter.mp ha).1).2
  have h1 : 2 ≤ n := by rw [he]; exact hp'.two_le.trans (Nat.le_mul_of_pos_right p (Nat.mul_pos hq.pos hr'.pos))
  have hxy : 1-b ≤ Lay.X N p + Lay.X N q := by
    rw [he,(Lay.tri_props hp' hq hr' hpq hqr).2.2.2] at hw
    have := (le_max_right 0 (1-b-Lay.X N p)).trans hw
    linarith
  have hx : Lay.X N n ≤ 1 := (x_upper hn (by omega)).2 (by
    rw [Real.rpow_one]; exact_mod_cast hN.le)
  rw [he,x_mul hp'.pos (Nat.mul_pos hq.pos hr'.pos),x_mul hq.pos hr'.pos] at hx
  have rb : (r:ℝ) ≤ (N:ℝ)^b := (x_upper hn hr'.pos).mp (by linarith)
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,hN⟩,(mem_filter.mp ha).2.2.2.1,Or.inr h3,?_⟩
  intro s hs
  rw [he,pfs_tri hp' hq hr',mem_insert,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · exact (Nat.cast_le.mpr (hpq.trans hqr).le).trans rb
  · exact (Nat.cast_le.mpr hqr.le).trans rb
  · exact rb

private theorem upper_incl {N : ℕ} {b δ : ℝ} (hn : 4 ≤ N) (hd' : δ ≤ 1/100)
    (hsize : (Real.log N)^3 ≤ (N:ℝ)^δ) (hb' : b ≤ 2/5) :
    base N b \ bad N ⊆ counted N (b+δ) := by
  intro n hm
  obtain ⟨hbas,hbad⟩ := mem_sdiff.mp hm
  obtain ⟨hI,hs,hcard,hcap⟩ := mem_filter.mp hbas
  obtain ⟨h2,hN⟩ := mem_Ico.mp hI
  have hbad' : ¬((n:ℝ)*Real.log N^3 < N ∨ ((N-n:ℕ):ℝ)*Real.log N^3 < N ∨
      ∃ p ∈ N.primeFactors, (N:ℝ)^(1/10:ℝ) ≤ p ∧ p ∣ n) :=
    fun hh => hbad (mem_filter.mpr ⟨hI,hh⟩)
  have hlo : (N:ℝ) ≤ n * Real.log N^3 := le_of_not_gt fun h => hbad' (Or.inl h)
  have hhi : (N:ℝ) ≤ (N-n:ℕ) * Real.log N^3 :=
    le_of_not_gt fun h => hbad' (Or.inr (Or.inl h))
  have hw : (N:ℝ) ≤ n * (N:ℝ)^δ :=
    hlo.trans (mul_le_mul_of_nonneg_left hsize (by positivity))
  have hln := Real.log_le_log (by positivity : 0 < (N:ℝ)) hw
  rw [Real.log_mul (by positivity : (n:ℝ) ≠ 0) (by positivity),
    Real.log_rpow (by positivity : 0 < (N:ℝ))] at hln
  have hlow : 1-δ ≤ Lay.X N n := by
    rw [Lay.X,Lay.L,le_div_iff₀ (log_posN hn)]
    linarith
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  let p := n.minFac
  have hp' : p.Prime := hp
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp',Nat.minFac_dvd n,by omega⟩
  have hraw : n ∈ Lay.raw N p 1 := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hN.le⟩,rfl,hs,?_,hcard⟩
    simp only [one_mul]
    exact_mod_cast hN.le
  have hcapX : ∀ s ∈ n.primeFactors, Lay.X N s ≤ b := by
    intro s h
    exact (x_upper hn (Nat.prime_of_mem_primeFactors h).pos).mpr (hcap s h)
  have h3 : n.primeFactors.card = 3 := by
    rcases hcard with h|h
    · obtain ⟨q,hq,hpq,he⟩ := Lay.two_raw hraw h
      have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hq,by rw [he]; exact dvd_mul_left _ _,by omega⟩
      have hpx := hcapX p hpm
      have hqx := hcapX q hqm
      rw [he,x_mul hp'.pos hq.pos] at hlow
      linarith
    · exact h
  obtain ⟨q,r,hq,hr,hpq,hqr,he⟩ := Lay.three_raw hp' hraw h3
  have hqm : q ∈ n.primeFactors := by rw [he,pfs_tri hp' hq hr]; simp
  have hrm : r ∈ n.primeFactors := by rw [he,pfs_tri hp' hq hr]; simp
  have hqx := hcapX q hqm
  have hrx := hcapX r hrm
  have hsum : 1-δ ≤ Lay.X N p + (Lay.X N q + Lay.X N r) := by
    rwa [he,x_mul hp'.pos (Nat.mul_pos hq.pos hr.pos),x_mul hq.pos hr.pos] at hlow
  have hpx : 1/10 ≤ Lay.X N p := by linarith
  have hpr : (N:ℝ)^(1/10:ℝ) ≤ p := (x_log hn hp'.pos).1 hpx
  have hc : n.Coprime N := by
    by_contra hh
    obtain ⟨s,hs',hsn,hsN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have hps : p ≤ s := Nat.minFac_le_of_dvd hs'.two_le hsn
    exact hbad' (Or.inr (Or.inr ⟨s,Nat.mem_primeFactors.mpr ⟨hs',hsN,by omega⟩,
      hpr.trans (Nat.cast_le.mpr hps),hsn⟩))
  have hpnd : ¬p ∣ N := by
    intro hh
    exact hbad' (Or.inr (Or.inr ⟨p,Nat.mem_primeFactors.mpr ⟨hp',hh,by omega⟩,
      hpr,Nat.minFac_dvd n⟩))
  have hp2 : p^2 ≤ N := by
    have hpp : p*p ≤ p*q := Nat.mul_le_mul_left p hpq.le
    have hmul := Nat.le_mul_of_pos_right (p*q) hr.pos
    rw [mul_assoc,← he] at hmul
    simpa [pow_two] using hpp.trans (hmul.trans hN.le)
  have hpN : p < N := (Nat.le_of_dvd (by omega : 0 < n) (Nat.minFac_dvd n)).trans_lt hN
  have hpP : p ∈ Lay.P N (1/10) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hp'.two_le,hpN⟩,hp',hpnd,hpr,hp2⟩
  refine mem_biUnion.mpr ⟨p,hpP,mem_filter.mpr ⟨?_,h3,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hN⟩,rfl,hc,hs,hlo,hhi,Or.inr h3⟩
  · rw [he,(Lay.tri_props hp' hq hr hpq hqr).2.2.2,cut,max_le_iff]
    refine ⟨⟨?_,by linarith⟩,by linarith⟩
    rw [Lay.X,Lay.L]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)) (log_posN hn).le

theorem sandwich {N:ℕ} (hn:4 ≤ N) {δ b:ℝ} (hd:0<δ) (hd':δ ≤ 1/100)
    (hsize:(Real.log N)^3 ≤ (N:ℝ)^δ) (hb:1/3 ≤ b) (hb':b ≤ 2/5) :
    mass N b ≤ Real.log N*((base N b).card:ℝ)/(N:ℝ) ∧
    Real.log N*((base N b).card:ℝ)/(N:ℝ) ≤
      mass N (b+δ) + Real.log N*((bad N).card:ℝ)/(N:ℝ) := by
  have _ := hd
  have _ := hb
  rw [mass_eq,mass_eq]
  have hlo : (counted N b).card ≤ (base N b).card := card_le_card (lower_incl hn)
  have hup : (base N b).card ≤ (counted N (b+δ)).card + (bad N).card := by
    have hsub : base N b ⊆ counted N (b+δ) ∪ bad N := by
      intro n hn'
      by_cases h : n ∈ bad N
      · exact mem_union_right _ h
      · exact mem_union_left _ (upper_incl hn hd' hsize hb' (mem_sdiff.mpr ⟨hn',h⟩))
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hlo' : ((counted N b).card:ℝ) ≤ (base N b).card := by exact_mod_cast hlo
  have hup' : ((base N b).card:ℝ) ≤ (counted N (b+δ)).card + (bad N).card := by exact_mod_cast hup
  have hc : 0 ≤ Real.log N/(N:ℝ) := div_nonneg (log_posN hn).le (by positivity)
  constructor
  · simpa [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left hlo' hc
  · simpa [mul_add,div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left hup' hc

end CapRow
