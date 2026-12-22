import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedTotal6
import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMean4
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFinalData

section
-- LongMomentExplicit6
open Finset Polynomial DSWSharedEnd Seat6Conclude Score4DSW DSWWeak
noncomputable section
namespace Seat6Long
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma sample_w {r j:ℕ} (hR:0<r) {x:K[X]×K[X]×K[X]} (hx:x∈sample K r j) :
   x.2.2≠0 ∧ x.2.2.natDegree<x.2.1.natDegree := by
  obtain ⟨_,h⟩:=mem_product.mp hx
  obtain ⟨hm,hc⟩:=mem_filter.mp h
  obtain ⟨hM,hw⟩:=mem_product.mp hm
  obtain ⟨hMon,hdeg⟩:=Mi.miff.mp hM
  have hn:x.2.2≠0 := by
    intro he;rw [he,isCoprime_zero_left] at hc
    have z:=natDegree_eq_zero_of_isUnit hc
    omega
  exact ⟨hn,hdeg.symm ▸ (natDegree_lt_iff_degree_lt hn).mpr (Mi.memV.mp hw)⟩
theorem moment_explicit (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (a H r j d k:ℕ)
    (hR:0<r) (hH:0<H) (hHa:H≤a) (hk:0<k) (hd:d≤a) (hl:a-H<d) (L:ℝ)
    (hL:∀u∈Mi.V K j,cap u a H r k≤L) :
    let q:ℝ:=Fintype.card K
    let T:ℝ:=env (Fintype.card K) k (H+(a-d))
    let U:=2*(ds.card:ℝ)*q^3*(H:ℝ)^2*L^2
    degreeMoment ψ f b a H d r j ds ≤ U/q^(a+H)*(2*T*primeConstant (2*ds.card)/q^(d+j) + q^r/q^(a+H)) := by
  intro q T U
  let Pts:=primes K d
  let pts:=sample K r j
  let S:=fun x:K[X]×K[X]×K[X]=>∑P∈Pts,‖markedRow ψ f b a H d ds P x.1 x.2.1 x.2.2‖^2
  have hq:0<q:=by dsimp [q];exact_mod_cast Fintype.card_pos (α:=K)
  have hU:0≤U:=by dsimp [U];positivity
  have hP (P) (hp:P∈Pts) := mem_filter.mp hp
  have hcap (x) (hx:x∈pts) : S x ≤ U*q^(a+H) := by
    obtain ⟨hm,hr⟩:=Mi.miff.mp (c_mem hx)
    obtain ⟨hw,hw'⟩:=sample_w hR hx
    have hCap:=hL x.1 (mem_product.mp hx).1
    have hL0:= (cap_nonneg x.1 a H r k).trans hCap
    let B:=2*q*H*q^H*L
    have hB:0≤B:=by dsimp [B];positivity
    let F:=fun P:K[X]=>‖markedRow ψ f b a H d ds P x.1 x.2.1 x.2.2‖
    have hsup (P) (hp:P∈Pts) : F P≤B := by
      obtain ⟨hP,irr⟩:=hP P hp
      obtain ⟨hmon,hdeg⟩:=Mi.miff.mp hP
      have z:=marked_sup ψ ha hn hnt f hf b hb ds x.1 x.2.1 x.2.2 P a H r d k hm hr hmon hdeg irr.prime hl hd hw hw' hH hHa hk
      refine z.trans ?_;dsimp only [B,q]
      calc _ ≤ (Fintype.card K:ℝ)*H*(2*((Fintype.card K:ℝ)^H*L)) := by gcongr
           _ = _ := by ring
    have hsum: ∑P∈Pts,F P ≤ (ds.card:ℝ)*(q*H*(q^(a+1)*L)) := by
      have z:=long_total ψ ha hn hnt f hf b hb ds x.1 x.2.1 x.2.2 a H r k hm hr hw hw' hH hHa hk Pts (by
        intro P hp;obtain ⟨hmo,hd'⟩:=Mi.miff.mp (hP P hp).1;exact ⟨hmo,(hP P hp).2.prime,hd'.trans_le hd⟩)
      have hh (P) (hp:P∈Pts) : P.natDegree=d := (Mi.miff.mp (hP P hp).1).2
      simp only [Finset.sum_congr rfl (fun P hp=>congrArg (fun e=>‖markedRow ψ f b a H e ds P x.1 x.2.1 x.2.2‖) (hh P hp))] at z
      exact z.trans (by dsimp only [q];gcongr)
    calc S x ≤ ∑ P∈Pts,B*F P := by
             apply sum_le_sum;intro P hp;change F P^2≤B*F P;rw [sq];exact mul_le_mul_of_nonneg_right (hsup P hp) (norm_nonneg _)
         _ = B*∑P∈Pts,F P := (Finset.mul_sum ..).symm
         _ ≤ B*((ds.card:ℝ)*(q*H*(q^(a+1)*L))) := mul_le_mul_of_nonneg_left hsum hB
         _ = _ := by dsimp [U,B];rw [pow_add,pow_succ];ring
  have hraw (x) (_:x∈pts): 0≤S x := sum_nonneg (fun _ _=>sq_nonneg _)
  have hs : ∑ x∈pts,S x^2 ≤ (U*q^(a+H))*(∑P∈Pts,markedIntegral ψ f b a H d r j ds P) := by
    calc _ ≤ ∑x∈pts,(U*q^(a+H))*S x := by apply sum_le_sum;intro x hx;rw [sq];exact mul_le_mul_of_nonneg_right (hcap x hx) (hraw x hx)
         _ = _ := by
             rw [←mul_sum];congr 1;dsimp only [S];rw [sum_comm]
             apply sum_congr rfl
             intro P hp
             simp only [pts,sample,markedIntegral,sum_product,sum_filter]
  have hmean:=long_mean ψ ha hn hnt f b hf hb ds Pts a H d r j k hd hHa hl (filter_subset _ _) hk
  let V:= 2*T*primeConstant (2*ds.card)/q^(d+j) + q^r/q^(a+H)
  change _/q^(2*(a+H)+r+j) ≤ V at hmean
  change (∑x∈pts,S x^2)/q^(4*(a+H)+r+j) ≤ _
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
  calc _ = U/q^(a+H)*((∑ P∈Pts,markedIntegral ψ f b a H d r j ds P)/q^(2*(a+H)+r+j)) := by
             rw [show 4*(a+H)+r+j=(a+H)+(a+H)+(2*(a+H)+r+j) by omega,pow_add,pow_add]
             field_simp <;> simp only [pow_add] <;> ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity)
end Seat6Long
end
end
