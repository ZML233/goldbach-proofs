import Conjectures.Erdos.P114.M0170
noncomputable section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem norm_le_of_monic_eval_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
    ‖z‖ ≤ C₀ + R + 1 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + R
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnNorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  exact_mod_cast H
theorem exists_uniform_sublevel_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hp : p.Monic) (hdp : p.natDegree = n)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ (∀ k z, ‖(P k).eval z‖ ≤ R → ‖z‖ < B) ∧
      ∀ z, ‖p.eval z‖ ≤ R → ‖z‖ < B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  have hlimit : ‖fun j : Fin n => p.coeff j‖ ≤ C₀ :=
    le_of_tendsto ha.norm (Eventually.of_forall (fun k => hbound (a k) ⟨k, rfl⟩))
  refine ⟨C₀ + R + 2, by linarith, ?_, ?_⟩
  · intro k z hz
    apply (norm_le_of_monic_eval_le (P k) (hP k) (by rw [hd k]; exact hn)
      C₀ R hC.le hR ?_ z hz).trans_lt (by linarith)
    intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · intro z hz
    apply (norm_le_of_monic_eval_le p hp (by rw [hdp]; exact hn)
      C₀ R hC.le hR ?_ z hz).trans_lt (by linarith)
    intro j hj
    have hjn : j < n := by rwa [hdp] at hj
    exact (norm_le_pi_norm (fun j : Fin n => p.coeff j) ⟨j, hjn⟩).trans hlimit
end EHP
