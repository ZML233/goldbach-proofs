import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedReindex6

section
-- LongMarkedLayer6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def exactSlice (ψ:K→ℂ) (f:K[X]→ℂ) (ds:Multiset ℕ) (u M w:K[X]) (a H r:ℕ) (γ:K) (x:Item K) : ℂ :=
  ∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀P∈x.2,P∣t),
    Mi.E ψ (X^H) (Polynomial.C γ*t)*term ψ f (fun _=>1) a H r ds u M w x.1 t
lemma env_mono (q k:ℕ) : Monotone (env q k) := by
  intro L L' hh;unfold env;exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hh))
set_option maxHeartbeats 600000 in
theorem genuine_layer (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (ds:Multiset ℕ) (u M w P:K[X]) (a H r v k s B:ℕ) (γ:K)
    (T:Finset K[X]) (hT:T⊆Mi.M K v) (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hv:v<H) (hk:0<k)
    (hcard:T.card≤(Fintype.card K)^s) (hfull:s+(H-v)+(a-v-P.natDegree+1-(H-v))≤B)
    (hzero:s+(a-v-P.natDegree)≤B) :
    ∑ x∈markItems a T P,‖exactSlice ψ f ds u M w a H r γ x‖ ≤
      (Fintype.card K:ℝ)^B*(env (Fintype.card K) k (r+max (a+1) (X^(a-H)*u).natDegree)+1) := by
  let Q:=X^(a-H)*u
  let wt:=fun (V C:K[X])=>kept f ds (V*(C*P))
  let F:=fun (y:K[X]×K[X])=>‖wt y.1 y.2 * punctured ψ M P y.1 y.2 Q (Polynomial.C γ) w r (H-v)‖
  have eqf (x:Item K) (hx:x∈markItems a T P) : ‖exactSlice ψ f ds u M w a H r γ x‖=F (idx P x) := by
    obtain ⟨hi,ht,_⟩:=mem_filter.mp hx
    obtain ⟨hA,hS⟩:=(mem_items a x).mp hi
    obtain ⟨hh,_⟩:=reconstruction a T P hP x hx
    have hd := (Mi.miff.mp (hT ht)).2
    change (chosen x.2).natDegree=v at hd
    dsimp only [F,wt,idx,Q];unfold exactSlice
    rw [actual_fourier_slice ψ f ds u M w x.1 (idx P x).2 P a H r γ x.2 (Mi.miff.mp hA).1.ne_zero hS hh,hd,if_pos hv]
    change ‖kept f ds x.1 * _‖ = ‖kept f ds ((idx P x).1*((idx P x).2*P))*_‖
    rw [hh];rfl
  rw [sum_congr rfl eqf]
  refine (cost_reindex a v T hT P hP F (fun _=>norm_nonneg _)).trans ?_
  by_cases hex:∃i,M∣P*i-1
  · obtain ⟨i,hi⟩:=hex
    have hL : r+max (a-v-P.natDegree+1-(H-v)) (Q/P).natDegree ≤ r+max (a+1) Q.natDegree :=
      Nat.add_le_add_left (max_le_max (by omega) (natDegree_le_natDegree (degree_div_le Q P))) r
    change vMass ψ M P Q (Polynomial.C γ) w r (H-v) (a-v-P.natDegree) T wt ≤ _
    exact (vMass_le ψ ha hn hnt M P Q (Polynomial.C γ) w i r (H-v) (a-v-P.natDegree) k s B T hM hr hP
      (fun V hV=>(Mi.miff.mp (hT hV)).1) hi hw0 hw (by omega) hk (by simp) hcard hfull hzero wt
      (fun V _ C _=>kept_bound f ds hf _)).trans (mul_le_mul_of_nonneg_left (add_le_add_left (env_mono (Fintype.card K) k hL) 1) (by positivity))
  · have hz (V C:K[X]) : punctured ψ M P V C Q (Polynomial.C γ) w r (H-v)=0 := by
      unfold punctured;apply sum_eq_zero;intro t ht
      have hflt : (Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr;intro z h
        apply hex;exact ⟨V*C*z,(by simpa only [mul_assoc,mul_left_comm,mul_comm] using (mem_filter.mp h).2)⟩
      simp [entry,hflt]
    have hnon : 0≤env (Fintype.card K) k (r+max (a+1) Q.natDegree) := by unfold env;positivity
    change (∑ V ∈ T, ∑ C ∈ Mi.M K (a-v-P.natDegree), ‖wt V C*punctured ψ M P V C Q (Polynomial.C γ) w r (H-v)‖) ≤ _
    simpa only [hz,mul_zero,norm_zero,sum_const_zero] using (show 0≤(Fintype.card K:ℝ)^B*(env (Fintype.card K) k (r+max (a+1) Q.natDegree)+1) by positivity)
end Seat6Long
end
end
