import Conjectures.Goldbach.DswStepRoughFourthMoment.CompleteSharedCount4
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore

section
-- GenuineCount4
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem marked_residue (M P V C w z i : K[X]) (hP : M ∣ P*i-1)
    (hA : M ∣ (V*(C*P))*z-1) :
    ∃ l : K[X], C*(w*V*z)=(w*i) % M+M*l := by
  obtain ⟨p,hp⟩ := hP
  obtain ⟨a,ha⟩ := hA
  obtain ⟨k,hk⟩ := Seat6ReducedResidue.remainder_diff (w*i) M
  refine ⟨k+w*(a*i-p*(C*V*z)),?_⟩
  linear_combination hk+w*i*ha-w*(C*V*z)*hp

theorem marked_residue_ne (M P w i : K[X]) (hP : M∣P*i-1) (hw₀:w≠0)
    (hd:w.natDegree<M.natDegree) : (w*i) % M≠0 := by
  intro hz
  obtain ⟨p,hp⟩:=hP
  obtain ⟨k,hk⟩:=Seat6ReducedResidue.remainder_diff (w*i) M
  have ht : M∣w := ⟨P*k-w*p,by rw [hz,sub_zero] at hk;linear_combination P*hk-w*hp⟩
  exact (not_le_of_gt hd) (natDegree_le_of_dvd ht hw₀)

def genuineComplete (ψ:K→ℂ) (M P V C Q b w:K[X]) (r h:ℕ) : ℂ :=
  ∑ t∈Mi.V K h, (Mi.E ψ (X^h) (b*t)*Mi.E ψ (V*(C*P)) (Q*(V*t)))*
    ∑ z∈(Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1),Mi.E ψ M (w*(V*t)*z)





theorem genuine_complete_count (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (M P V Q b w i:K[X]) (r h c k L:ℕ)
    (hM:M.Monic) (hP:P.Monic) (hV:V.Monic) (hPi:M∣P*i-1)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hp:0<h) (hk:0<k) (hb:b.natDegree=0)
    (As:Finset K[X]) (hc:∀ C∈As,C∈Mi.M K c)
    (hs:∀ C∈As, genuineComplete ψ M P V C Q b w r h ≠ 0)
    (hL:∀ S∈Mi.V K (c+1-h),(((w*i) % M)+M*(S-Q/P)).natDegree ≤ L) :
    As.card ≤ (Fintype.card K)^(c+1-h)*((L+1)^((Fintype.card K)^k)*2^(L/k)) := by
  have hwR := marked_residue_ne M P w i hPi hw0 hw
  have hmR : ((w*i) % M).natDegree<M.natDegree := by
    apply (natDegree_lt_iff_degree_lt hwR).mpr
    exact (degree_mod_lt _ hM.ne_zero).trans_eq (degree_eq_natDegree hM.ne_zero)
  have hr : Q % P=0 ∨ (Q % P).natDegree<P.natDegree := by
    by_cases hz : Q % P=0
    · exact Or.inl hz
    · exact Or.inr ((natDegree_lt_iff_degree_lt hz).mpr
         ((degree_mod_lt _ hP.ne_zero).trans_eq (degree_eq_natDegree hP.ne_zero)))
  apply complete_count ψ ha hn hnt M P ((w*i) % M) (Q/P) (Q % P) b h c k L hM hP hmR hwR hr hp hk hb As hc _ hL
  intro C hC
  have hCm := (Mi.miff.mp (hc C hC)).1
  classical
  by_contra! hf
  apply hs C hC
  unfold genuineComplete
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨l,hl⟩ := marked_residue M P V C w z i hPi (mem_filter.mp hz).2
  have hz0 := hf (w*V*z) l hl
  convert hz0 using 2
  rename_i t ht
  have hden : Mi.E ψ (V*(C*P)) (Q*(V*t))=Mi.E ψ (C*P) (Q*t) := by
    rw [show Q*(V*t)=V*(Q*t) by ring]
    exact Mi.liftE ψ V (C*P) _ hV (hCm.mul hP)
  rw [hden, EuclideanDomain.div_add_mod]
  rw [show w*(V*t)*z=(w*V*z)*t by ring]
  ring
end Score4DSW
end
end
