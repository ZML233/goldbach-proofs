import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedEnd6
import Conjectures.Goldbach.DswStepRoughFourthMoment.MarkedIntegral4

section
-- LongMarkedRows6
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow DSWWeak
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma den_real (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (ds:Multiset ℕ) (u M w A:K[X]) (a H r:ℕ) (hm:M.Monic) (hd:M.natDegree=r) :
    den ψ f b ds u M w A a H r =
      ∑ t∈Mi.V K H, wtA f b H ds (A,t)*rowphase ψ (X^(a-H)) u M w (A,t) := by
  let G:=fun t:K[X]=>wtA f b H ds (A,t)*rowphase ψ (X^(a-H)) u M w (A,t)
  have he := add_sum_erase (Mi.V K H) G (Mi.memV.mpr (show (0:K[X]).degree<H by simp))
  calc
    _ = ∑ t∈(Mi.V K H).erase 0,G t := by
      apply sum_congr rfl; intro t ht
      simp only [G,wtA,(mem_erase.mp ht).1,ite_false,term,rowweight,rowphase,inverse_selection A M r hm hd]
      by_cases h:IsCoprime t A <;> by_cases h':Squarefree A ∧ dt A=ds <;> by_cases h'':IsCoprime A M <;>simp [h,h',h'',mul_assoc]
    _ = _ := by simpa [G,wtA] using he
theorem markedRow_as_den (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (ds:Multiset ℕ) (u M w P:K[X]) (a H r d:ℕ)
    (hm:M.Monic) (hr:M.natDegree=r) (hp:P.Monic) (hd:P.natDegree=d) (hda:d≤a) :
    Score4DSW.markedRow ψ f b a H d ds P u M w =
    ∑ A∈(Mi.M K a).filter (fun A=>P∣A),den ψ f b ds u M w A a H r := by
  unfold Score4DSW.markedRow;rw [sum_product]
  apply sum_bij (fun B h=>P*B)
  · intro B hB; obtain ⟨hBm,hBd⟩:=Mi.miff.mp hB
    exact mem_filter.mpr ⟨Mi.miff.mpr ⟨hp.mul hBm,by rw [natDegree_mul hp.ne_zero hBm.ne_zero,hd,hBd];omega⟩,dvd_mul_right ..⟩
  · intro B _ C _ he;exact mul_left_cancel₀ hp.ne_zero he
  · intro A hA;obtain ⟨hA,B,rfl⟩:=mem_filter.mp hA
    obtain ⟨hm,hdeg⟩:=Mi.miff.mp hA;have hb:=hp.of_mul_monic_left hm
    refine ⟨B,Mi.miff.mpr ⟨hb,?_⟩,rfl⟩; rw [natDegree_mul hp.ne_zero hb.ne_zero,hd] at hdeg;omega
  · intro B _;exact (den_real ψ f b ds u M w (P*B) a H r hm hr).symm
lemma sum_norm_den (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w:K[X]) (a H r k:ℕ)
    (hm:M.Monic) (hr:M.natDegree=r) (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hH:0<H) (hHa:H≤a) (hk:0<k) :
    ∑ A∈Mi.M K a,‖den ψ f b ds u M w A a H r‖ ≤
      (Fintype.card K:ℝ)*H*((Fintype.card K:ℝ)^(a+1)*cap u a H r k) := by
  have h:=sum_local_to_layers ψ ha hn hnt f b hb ds u M w a H r hH (fun _=>True)
  simp only [sum_filter,ite_true] at h
  refine h.trans ((sum_le_sum fun γ _=>sum_le_sum fun v hv=>all_layer ψ ha hn hnt f hf ds u M w a H r v k γ hm hr hw0 hw
    (mem_range.mp hv) hHa hk).trans (le_of_eq ?_))
  simp;ring
theorem marked_sup (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w P:K[X]) (a H r d k:ℕ)
    (hm:M.Monic) (hr:M.natDegree=r) (hp:P.Monic) (hd:P.natDegree=d) (hp':Prime P) (hl:a-H<d) (hda:d≤a)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hH:0<H) (hHa:H≤a) (hk:0<k) :
    ‖Score4DSW.markedRow ψ f b a H d ds P u M w‖ ≤
      (Fintype.card K:ℝ)*H*(2*((Fintype.card K:ℝ)^H*cap u a H r k)) := by
  rw [markedRow_as_den ψ f b ds u M w P a H r d hm hr hp hd hda]
  refine (norm_sum_le _ _).trans ((sum_local_to_layers ψ ha hn hnt f b hb ds u M w a H r hH (fun A=>P∣A)).trans ?_)
  refine (sum_le_sum fun γ _=>sum_le_sum fun v hv=>prime_layer ψ ha hn hnt f hf ds u M w P a H r v k γ hm hr hp hp'
    (hd.symm ▸ hl) hw0 hw (mem_range.mp hv) hHa hk).trans (le_of_eq ?_)
  simp;ring
end Seat6Long
end
end
