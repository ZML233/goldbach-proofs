import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Factor
import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Mix
import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Den

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


open SelTr (S Z)
variable {N p n d : ℕ} {s C : ℝ}

theorem zsize (hp : p ∈ P N) (hd : 0 < d) (hdN : d ≤ N) :
    N ≤ N*p*d ∧ N*p*d ≤ N^3 := by
  refine ⟨(Nat.le_mul_of_pos_right _ (PP hp).2.2.1.pos).trans (Nat.le_mul_of_pos_right _ hd),?_⟩
  rw [pow_succ,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (PP hp).2.1.le) hdN

private theorem coeff_est (g : Good N) (hz : Zok N C) (hp : p ∈ P N) (hs : adm N p s)
    (hd : 0 < d) (hdN : d ≤ N) (hsf : Squarefree d) (hco : d.Coprime (N*p)) :
    |coeff N p s d - (ArithmeticFunction.moebius d:ℝ)*max (s - Real.log d / L N) 0| ≤
    C * A N^3 / L N := by
  have hnp := Nat.mul_pos g.pos (PP hp).2.2.1.pos
  have he := g.even.mul_right p
  obtain ⟨h1,h2⟩ := zsize hp hd hdN
  have hz' := hz _ d s h1 h2 (he.mul_right d) hd (adm.le g hs)
  unfold coeff
  rw [div_mul_eq_mul_div, factor _ _ _ hnp he hd hsf hco, mul_div_assoc, ← mul_sub,
    abs_mul]
  have heq : |(ArithmeticFunction.moebius d:ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsf
  rwa [heq,one_mul]

theorem coeff_bound (g : Good N) (hz : Zok N C) (hc : C * A N ^ 3 / L N ≤ 1)
    (hp : p ∈ P N) (hs : adm N p s) :
    ∀ d ∈ SelTr.D (N*p) (rad N s), |coeff N p s d| ≤ 2 := by
  intro d h
  obtain ⟨h',hsf,hco⟩ := mem_filter.mp h
  have hd := mem_Icc.mp h'
  have he := coeff_est g hz hp hs hd.1 (hd.2.trans (rad_le g (adm.le g hs))) hsf hco
  have hu : max (s - Real.log d / L N) 0 ≤ 1 :=
    max_le ((sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) g.logpos.le)).trans
      (adm.le g hs)) zero_le_one
  have heq : |(ArithmeticFunction.moebius d:ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsf
  apply (abs_le.mpr _)
  have ht := abs_le.mp (he.trans hc)
  have hf : |(ArithmeticFunction.moebius d:ℝ)*max (s - Real.log d / L N) 0| ≤ 1 := by
    rwa [abs_mul,heq,one_mul,abs_of_nonneg (le_max_right _ _)]
  constructor <;> linarith [abs_le.mp hf]

private theorem outside (_g : Good N) (hp : p ∈ P N) (hn : n ∈ I N p) (s : ℝ) :
    G N p s n = ∑ d ∈ (n/p).divisors, coeff N p s d := by
  have hpp := (PP hp).2.2.1.pos
  obtain ⟨hn',heq,hpn,hc,hsf,_⟩ := mem_filter.mp hn
  have hpN : p ∣ n := heq ▸ Nat.minFac_dvd n
  have hmul := Nat.mul_div_cancel' hpN
  have hm := Nat.div_pos hpn.le hpp
  have hc' : (n/p).Coprime (N*p) := by
    rw [← hmul] at hc hsf
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_left.mp hc).2,(Nat.squarefree_mul_iff.mp hsf).1.symm⟩
  have hsf' : Squarefree (n/p) := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpN)
  unfold G
  rw [← sum_filter]
  apply sum_subset
  · intro d h
    have h' := (mem_filter.mp h).2
    rw [← hmul,Nat.mul_dvd_mul_iff_left hpp] at h'
    exact Nat.mem_divisors.mpr ⟨h',hm.ne'⟩
  · intro d h hnot
    have hdn := (Nat.mem_divisors.mp h).1
    have hd := Nat.pos_of_dvd_of_pos hdn hm
    have hgt : rad N s < d := by
      by_contra! hle
      refine hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hle⟩,
        hsf'.squarefree_of_dvd hdn,hc'.of_dvd_left hdn⟩,?_⟩)
      exact (Nat.mul_dvd_mul_left p hdn).trans (dvd_of_eq hmul)
    have hemp : ((SelTr.D (N*p) (rad N s)).filter fun k => d ∣ k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk,hdiv⟩ := mem_filter.mp hk
      have hx := mem_Icc.mp (mem_filter.mp hk).1
      exact (not_le.mpr hgt) ((Nat.le_of_dvd hx.1 hdiv).trans hx.2)
    simp [coeff,raw,SelTr.F,hemp]

theorem u_estimate (g : Good N) (hz : Zok N C) : Uok N C := by
  intro p n t hp hn ht
  obtain ⟨hn',heq,hpn,hc,hsf,_⟩ := mem_filter.mp hn
  have hpN : p ∣ n := heq ▸ Nat.minFac_dvd n
  have hmul := Nat.mul_div_cancel' hpN
  have hpp := (PP hp).2.2.1.pos
  have hm := Nat.div_pos hpn.le hpp
  rw [outside g hp hn]
  unfold U
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d h
  have hdn := (Nat.mem_divisors.mp h).1
  have hd := Nat.pos_of_dvd_of_pos hdn hm
  have hdN := ((Nat.le_of_dvd hm hdn).trans (Nat.div_le_self _ _)).trans (mem_Ico.mp hn').2.le
  rw [← hmul] at hc hsf
  obtain ⟨hcop,_,hsq⟩ := Nat.squarefree_mul_iff.mp hsf
  rw [abs_sub_comm]
  exact coeff_est g hz hp ht hd hdN (hsq.squarefree_of_dvd hdn)
    ((Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_left.mp hc).2,hcop.symm⟩).of_dvd_left hdn)

end QMix
