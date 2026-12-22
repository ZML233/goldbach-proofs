import Conjectures.Goldbach.DswStepSharedPrimeFourierMarker
import Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeMark

section
-- SharedRecipFast3
open Finset Polynomial
open scoped Classical
noncomputable section
namespace SharedRecip3
variable {α:Type} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 1000000 in
def mult (S:Fin 4→Finset α) (p:α):ℕ := (univ.filter (fun i:Fin 4=>p∈S i)).card
set_option maxHeartbeats 1000000 in
def hits (S:Fin 4→Finset α):ℕ := ∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),(S i∩S l).card
set_option maxHeartbeats 1000000 in
def wave (S:Fin 4→Finset α) (z:ℂ) (j:ℕ):ℂ := ∏p:α,z^(j*Nat.choose (mult S p) 2)
set_option maxHeartbeats 1000000 in
def coeff (N:ℕ) (z:ℂ) (j:ℕ) : ℂ :=
  (∑ r∈Ico 1 N,(z^(j*r))⁻¹/(r:ℂ))/(N:ℂ)

set_option maxHeartbeats 1000000 in
private lemma fin4_pair_count (P : Fin 4 → Prop) [DecidablePred P] :
    (∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
      if P i ∧ P l then 1 else 0) =
    Nat.choose (Finset.univ.filter P).card 2 := by
  have hcard : (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
  rw [hcard]
  simp_rw [Finset.sum_filter, Fin.sum_univ_four]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp only [h0, h1, h2, h3, and_self, and_false, false_and, ↓reduceIte] <;>
    decide

set_option maxHeartbeats 1000000 in
theorem hits_eq (S:Fin 4→Finset α): hits S = ∑ p:α,Nat.choose (mult S p) 2 := by
    have hcard_inter : ∀ i l : Fin 4,
        (S i ∩ S l).card = ∑ p : α, if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
      intro i l
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp [Finset.mem_inter]
    calc
      hits S = ∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            ∑ p : α, if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro l _
          exact hcard_inter i l
      _ = ∑ i : Fin 4, ∑ p : α, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            if p ∈ S i ∧ p ∈ S l then 1 else 0 := by
          apply Finset.sum_congr rfl; intro i _
          exact Finset.sum_comm
      _ = ∑ p : α, ∑ i : Fin 4, ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => i < l),
            if p ∈ S i ∧ p ∈ S l then 1 else 0 := Finset.sum_comm
      _ = ∑ p : α, Nat.choose (mult S p) 2 := by
          apply Finset.sum_congr rfl; intro p _
          exact fin4_pair_count (fun i => p ∈ S i)
set_option maxHeartbeats 1000000 in
theorem reduced (S:Fin 4→Finset α) (m N:ℕ) (hs:∀i,(S i).card≤m) (hN:24*m<N)
    (z:ℂ) (hz:IsPrimitiveRoot z N):
    (∑j∈range N,coeff N z j * wave S z j)=if hits S=0 then 0 else (hits S:ℂ)⁻¹ := by
  classical
  let M:=hits S
  have hbound: M≤16*m:=calc
    _ ≤ ∑ i:Fin 4, ∑_l∈univ.filter (fun l:Fin 4=>i<l),m := by
      unfold M hits;apply sum_le_sum;intro i _;apply sum_le_sum;intro l _
      exact (card_le_card inter_subset_left).trans (hs i)
    _ ≤ ∑_i:Fin 4, ∑_l:Fin 4,m := by
      apply sum_le_sum;intro i _
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
    _ = _ := by simp;omega
  have hM:M<N:=by omega
  have hNc:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  have wave_eq (j:ℕ):wave S z j=z^(j*M):=by
    unfold wave M
    rw [prod_pow_eq_pow_sum,←Finset.mul_sum,hits_eq]
  simp_rw [wave_eq]
  have sw (j:ℕ) :
      coeff N z j*z^(j*M) = (∑r∈Ico 1 N,(r:ℂ)⁻¹*(z^M*(z^r)⁻¹)^j)/(N:ℂ) :=by
    unfold coeff
    rw [div_mul_eq_mul_div,sum_mul]
    congr 1;apply sum_congr rfl;intro r _
    rw [mul_pow,←pow_mul,inv_pow,←pow_mul,mul_comm M j,mul_comm r j]
    ring
  simp_rw [sw]
  rw [←sum_div,sum_comm]
  have e (r:ℕ) (hr:r∈Ico 1 N):(∑j∈range N,(r:ℂ)⁻¹*(z^M*(z^r)⁻¹)^j) =
      if r=M then (r:ℂ)⁻¹*(N:ℂ) else 0 :=by
    rw [←mul_sum,Score5Filter.orth z hz (mem_Ico.mp hr).2 hM]
    by_cases h:r=M <;> simp [h,eq_comm]
  rw [sum_congr rfl e, sum_ite_eq']
  by_cases h:M=0
  · simp [h,←show M = hits S from rfl]
  · simp [show M∈Ico 1 N from mem_Ico.mpr ⟨by omega,hM⟩,←show M=hits S from rfl,h,hNc]

set_option maxHeartbeats 1000000 in
theorem coeff_l1 (N:ℕ) (hN:0<N) (z:ℂ) (hz:‖z‖=1) :
    (∑j∈range N,‖coeff N z j‖) ≤ N := by
  have h (j:ℕ) : ‖coeff N z j‖≤1 := by
    unfold coeff;rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast hN)]
    calc
      _ ≤ ∑r∈Ico 1 N,‖(z^(j*r))⁻¹/(r:ℂ)‖:=norm_sum_le _ _
      _ ≤ ∑_r∈Ico 1 N,(1:ℝ):=by
        apply sum_le_sum;intro r hr
        have h1:(1:ℝ)≤r:=by exact_mod_cast (mem_Ico.mp hr).1
        rw [norm_div,norm_inv,norm_pow,hz,one_pow,inv_one,Complex.norm_natCast,
          div_le_one (lt_of_lt_of_le zero_lt_one h1)];exact h1
      _ ≤ _ := by simp
  calc _≤∑_j∈range N,(1:ℝ):=sum_le_sum fun j _=>h j
       _=_:=by simp



set_option maxHeartbeats 1000000 in
theorem phase_law (z:ℂ) (hz:‖z‖=1) (j:ℕ) :
   ∃ (prob:(α→Fin 9)→ℝ) (mark:(α→Fin 9)→α→ℂ),
    (∀ y,0≤prob y) ∧ (∑y,prob y)=1 ∧ (∀y p,‖mark y p‖=5) ∧
    ∀ S:Fin 4→Finset α, (∑y,(prob y:ℂ)*Score5Pool.rowProd S (mark y)) =wave S z j := by
  classical
  let ω:=Complex.exp (2*Real.pi*Complex.I /9)
  have hω:IsPrimitiveRoot ω 9:=Complex.isPrimitiveRoot_exp 9 (by decide)
  let u (k:ℕ):ℂ:=z^(j*Nat.choose k 2)
  obtain ⟨d,hs,hpos,he⟩:=Score5Ref.DswRowMomentSeparation 4 u ω (by decide) hω
     (fun k _=>by simp [u,norm_pow,hz])
  let μ (y:α→Fin 9):ℝ:=∏p:α,d (y p).val
  let G (y:α→Fin 9) (p:α):ℂ:=5*ω^(y p).val
  have hsum:(∑k:Fin 9,d k.val)=1:=by simpa only [Fin.sum_univ_eq_sum_range] using hs
  have hprob (k:Fin 9):0≤d k.val := le_trans (by norm_num) (hpos k.val (mem_range.mpr k.isLt))
  refine ⟨μ,G,fun y=>Finset.prod_nonneg (fun p _=>hprob (y p)),?_,?_,?_⟩
  · unfold μ;rw [←Fintype.prod_sum (κ:=fun _:α=>Fin 9) (fun _ k=>d k.val)];simp [hsum]
  · intro y p;simp [G,norm_mul,norm_pow,hω.norm'_eq_one (by decide)]
  · intro S
    have hmt (p:α) : Score5Markers.multiplicity S p=mult S p:=by rw [mult,card_filter];rfl
    have small (p:α):mult S p ≤ 4:= (card_filter_le ..).trans (by simp)
    have eq0(p:α): (∑t:Fin 9,(d t.val:ℂ)*(5*ω^t.val)^(mult S p))=u (mult S p) := by
      by_cases h:mult S p=0
      · simp [h,←Complex.ofReal_sum,hsum,u]
      · rw [Fin.sum_univ_eq_sum_range (fun t:ℕ=>(d t:ℂ)*(5*ω^t)^(mult S p)) 9]
        exact he _ (mem_Icc.mpr ⟨by omega,small p⟩)
    simp only [Score5Pool.rowProd,μ,G,Complex.ofReal_prod,Score5Markers.defactor,hmt,
      ←prod_mul_distrib]
    rw [←Fintype.prod_sum (κ:=fun _:α=>Fin 9) (fun p (k:Fin 9)=>(d k.val:ℂ)*(5*ω^k.val)^(mult S p))]
    simp_rw [eq0];rfl
end SharedRecip3
end
end
