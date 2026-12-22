import Conjectures.Goldbach.DswStepRoughFourthMoment.ShortRow4

section
-- ShortSplit4
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak Seat6PrimitiveRow
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def markWeight (P c:K[X]) (f:K[X]→ℂ) (ds:Multiset ℕ) :=
  if Squarefree P ∧ dt P ≤ ds ∧ IsCoprime P c then W f P else 0
theorem mask_vanish (P B:K[X]) (hB:B≠0) (hn:¬IsCoprime P B)
    (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w t:K[X]) :
    term ψ (Seat6SliceWeights.mask P f) β a H r ds u c w B t=0 := by
  have hz : ¬IsRelPrime B P := fun h=>hn h.isCoprime.symm
  have e : W (Seat6SliceWeights.mask P f) B=0 := by
    unfold W;rw [Seat6MaskContext.maskWeight P B f hB,if_neg hz]
  unfold term;simp [e]

theorem marked_term_sum (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r:ℕ)
   (ds:Multiset ℕ) (P u c w:K[X]) (hc:c∈Mi.M K r) :
   markedRow ψ f β a H d ds P u c w =
     ∑ B∈Mi.M K (a-d), ∑ t∈(Mi.V K H).erase 0,
       if IsCoprime t (P*B) then term ψ f β a H r ds u c w (P*B) t else 0 := by
  unfold markedRow
  rw [sum_product]
  apply sum_congr rfl;intro B _
  let g:=fun (t:K[X])=>wtA f β H ds (P*B,t)*rowphase ψ (X^(a-H)) u c w (P*B,t)
  have e:=Finset.sum_erase_add (Mi.V K H) g (Mi.memV.mpr (show (0:K[X]).degree<H by simp))
  have hz:g 0=0 := by simp [g,wtA]
  rw [hz,add_zero] at e
  rw [←e]
  apply sum_congr rfl;intro t ht
  simp only [g,wtA,rowphase,rowweight,term,(mem_erase.mp ht).1,ite_false,inverse_selection _ c r (Mi.miff.mp hc).1 (Mi.miff.mp hc).2]
  by_cases ht':IsCoprime t (P*B) <;> by_cases hA:Squarefree (P*B) ∧ dt (P*B)=ds <;> by_cases hM:IsCoprime (P*B) c <;> simp [ht',hA,hM,mul_assoc]

theorem short_fixed (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
    (P B c u w:K[X]) (hP:P.Monic) (hi:Irreducible P) (hpd:P.natDegree=d) (hB:B.Monic)
    (hBd:B.natDegree=a-d) (hc:c.Monic) (hcd:c.natDegree=r) (hd:0<d) (hH:0<H) (hshort:H+d≤a) :
    (∑ t∈(Mi.V K H).erase 0, if IsCoprime t (P*B) then term ψ f β a H r ds u c w (P*B) t else 0) =
      markWeight P c f ds*((∑ t∈(Mi.V K H).erase 0,if IsCoprime t B then
        term ψ (Seat6SliceWeights.mask P f) β (a-d) H r (ds-dt P)
        ((X^d*u)/P) c ((w*invC P c) % c) B t else 0) -
        (if d<H then ∑ s∈(Mi.V K (H-d)).erase 0,if IsCoprime s B then
        term ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) r (ds-dt P) u c w B s else 0 else 0)) := by
  classical
  let T:=(Mi.V K H).erase 0
  let F:=fun t=>if IsCoprime t B then term ψ f β a H r ds u c w (P*B) t else 0
  let F₁:=fun t=>if IsCoprime t B then term ψ (Seat6SliceWeights.mask P f) β (a-d) H r (ds-dt P) ((X^d*u)/P) c ((w*invC P c) % c) B t else 0
  let F₂:=fun t=>if IsCoprime t B then term ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) r (ds-dt P) u c w B t else 0
  let m:=markWeight P c f ds
  have split₀ : (∑ t∈T,if IsCoprime t (P*B) then term ψ f β a H r ds u c w (P*B) t else 0) =
      (∑ t∈T,F t)-(∑ t∈T.filter (fun t=>P∣t),F t) := by
    rw [sum_filter,←sum_sub_distrib]
    apply sum_congr rfl;intro t _
    have h : IsCoprime t P ↔ ¬P∣t := isCoprime_comm.trans hi.coprime_iff_not_dvd
    simp only [IsCoprime.mul_right_iff,h,F]
    by_cases e:P∣t <;> by_cases b:IsCoprime t B <;> simp [e,b]
  have one : (∑t∈T,F t)=m*∑t∈T,F₁ t := by
    rw [mul_sum];apply sum_congr rfl;intro t ht
    have ht' := (natDegree_lt_iff_degree_lt (mem_erase.mp ht).1).mpr (Mi.memV.mp (mem_erase.mp ht).2)
    dsimp only [F,F₁]
    by_cases tb:IsCoprime t B
    · rw [if_pos tb,if_pos tb,short_term ψ f β a H d r ds P B c t u w hP hpd hB hBd hc hcd hd hH hshort ht']
      dsimp [m,markWeight];split_ifs <;> simp
    · simp [tb]
  have two : (∑t∈T.filter (fun t=>P∣t),F t) =
     m*(if d<H then ∑s∈(Mi.V K (H-d)).erase 0,F₂ s else 0) := by
    by_cases hdH:d<H
    · rw [if_pos hdH,←Seat6MarkedDivisors.window_reindex P hP.ne_zero H F,hpd,mul_sum]
      apply sum_congr rfl;intro s hs
      have hs' := (natDegree_lt_iff_degree_lt (mem_erase.mp hs).1).mpr (Mi.memV.mp (mem_erase.mp hs).2)
      dsimp only [F,F₂]
      rw [IsCoprime.mul_left_iff,term_descent ψ f β a H d r ds u c w P B s hP hpd hB hc hcd hdH (by omega) hs']
      by_cases hBC:IsCoprime P B
      · by_cases hsc:IsCoprime s B <;> dsimp [m,markWeight] <;> split_ifs <;> simp_all
      · rw [if_neg (by tauto : ¬(IsCoprime P B ∧ IsCoprime s B))]
        simp [mask_vanish P B hB.ne_zero hBC]
    · rw [if_neg hdH, mul_zero,Seat6MarkedDivisors.window_empty P hP.ne_zero H (by omega)]
      simp
  rw [split₀,one,two,mul_sub]

theorem short_row (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
    (P c u w:K[X]) (hP:P.Monic) (hi:Irreducible P) (hpd:P.natDegree=d)
    (hc:c∈Mi.M K r) (hd:0<d) (hH:0<H) (hshort:H+d≤a) :
    markedRow ψ f β a H d ds P u c w =
    markWeight P c f ds * (Seat6ExactRow.prim ψ (Seat6SliceWeights.mask P f) β (a-d) H r (ds-dt P)
      ((X^d*u)/P) c ((w*invC P c) % c) -
      (if d<H then Seat6ExactRow.prim ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) r (ds-dt P) u c w else 0)) := by
  rw [marked_term_sum ψ f β a H d r ds P u c w hc]
  unfold Seat6ExactRow.prim
  rw [mul_sub]
  rw [mul_sum]
  split_ifs with h
  · rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro B hB
    simpa only [h,if_true,mul_sub] using short_fixed ψ f β a H d r ds P B c u w hP hi hpd (Mi.miff.mp hB).1 (Mi.miff.mp hB).2 (Mi.miff.mp hc).1 (Mi.miff.mp hc).2 hd hH hshort
  · rw [mul_zero,sub_zero];apply sum_congr rfl;intro B hB
    simpa only [h,if_false,sub_zero] using short_fixed ψ f β a H d r ds P B c u w hP hi hpd (Mi.miff.mp hB).1 (Mi.miff.mp hB).2 (Mi.miff.mp hc).1 (Mi.miff.mp hc).2 hd hH hshort
end Score4DSW
end
end
