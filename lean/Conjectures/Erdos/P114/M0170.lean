import Conjectures.Erdos.P114.M0155
import Mathlib.Analysis.Polynomial.CauchyBound
noncomputable section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
theorem norm_le_of_monic_eval_le_one (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
    ‖z‖ ≤ C₀ + 2 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + 1, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + 1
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
  have HR : ‖z‖ ≤ (B : ℝ) + 1 := by exact_mod_cast H
  change ‖z‖ ≤ (C₀ + 1) + 1 at HR
  linarith
theorem exists_uniform_lemniscate_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ B : ℝ, 0 < B ∧ ∀ k z, z ∈ lemniscate (P k) → ‖z‖ ≤ B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro k z hz
  apply norm_le_of_monic_eval_le_one (P k) (hP k) (by rw [hd k]; exact hn) C₀ hC.le
  · intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · exact le_of_eq hz
end EHP
