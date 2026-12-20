import Conjectures.Erdos.P114.M0116
import Conjectures.Erdos.P114.M0446
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
noncomputable section
open Set
namespace EHP.Certificates.QuinticQuarter
open QuinticPaired (quarter quarter_valid)
def edge (i : ℕ) : ℝ := (i:ℝ)*(Real.pi/128)
theorem edge_mono : Monotone edge := by
  intro i j hij
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_right h (by positivity)
theorem edge_zero : edge 0 = 0 := by simp [edge]
theorem edge_last : edge 64 = Real.pi/2 := by unfold edge; norm_num; ring
theorem edge_quadrant (i : ℕ) (hi : i ≤ 64) : edge i ∈ Icc (0:ℝ) (Real.pi/2) := by
  exact ⟨edge_zero ▸ edge_mono (Nat.zero_le i), edge_last ▸ edge_mono hi⟩
theorem endpoint_approx (i : ℕ) (hi : i ≤ 64) :
    |65536*Real.sin (edge i) - (quarter (4*i):ℝ)| ≤ 2 := by
  have H := QuinticSineGrid.sample_correct quarter quarter_valid (4*i)
  have hk : 4*i≤256 := by omega
  have hmod : 4*i % 1024=4*i := Nat.mod_eq_of_lt (by omega)
  have he : QuinticSineGrid.angle (4*i)=edge i := by
    simp only [QuinticSineGrid.angle,edge,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simpa only [he,QuinticSineGrid.sample,hmod,ite_eq_left hk] using H
theorem cell_contains (i : ℕ) (hi : i < 64) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (hb : r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    (cell i).Contains (65536*r) := by
  have hl := (abs_le.mp (endpoint_approx i hi.le)).1
  have hu := (abs_le.mp (endpoint_approx (i+1) hi)).2
  simp only [cell,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_zero,Int.cast_sub,
    Int.cast_add,Int.cast_ofNat,max_le_iff,le_min_iff]
  exact ⟨⟨by linarith only [hr.1], by linarith only [hl,hb.1]⟩,
    ⟨by linarith only [hr.2], by linarith only [hu,hb.2]⟩⟩
private theorem sin_cell (i : ℕ) (hi : i < 64) (t : ℝ) (ht : t∈Icc (edge i) (edge (i+1))) :
    (cell i).Contains (65536*Real.sin t) := by
  have h0 := (edge_quadrant i hi.le).1
  have h1 := (edge_quadrant (i+1) hi).2
  have ht0 := h0.trans ht.1
  have ht1 := ht.2.trans h1
  apply cell_contains i hi
  · exact ⟨Real.sin_nonneg_of_mem_Icc ⟨ht0, by linarith only [ht1,Real.pi_pos]⟩,Real.sin_le_one _⟩
  · exact ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0,Real.pi_pos]) ht1 ht.1,
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht0,Real.pi_pos]) h1 ht.2⟩
private theorem quarter_cell (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/4)) :
    ∃ j < 32, (cell j).Contains (65536*Real.sin t) ∧
      (cell (63-j)).Contains (65536*Real.cos t) := by
  obtain ⟨j,hj,lo,hi⟩ := EHP.exists_closed_strip_cell 32 (by decide) (Real.pi/128) t ht.1 (by
    norm_num only [Nat.cast_ofNat]; linarith only [ht.2])
  refine ⟨j,hj,sin_cell j (by omega) t ⟨lo,hi⟩,?_⟩
  rw [←Real.sin_pi_div_two_sub t]
  apply sin_cell (63-j) (by omega)
  simp only [edge,Nat.cast_sub (by omega : j≤63),Nat.cast_add_one] at lo hi ⊢
  constructor <;> linarith only [lo,hi]
theorem phase_octant (ψ : ℝ) :
    ∃ t ∈ Icc (0:ℝ) (Real.pi/4),
      (Real.sin t = |Real.sin ψ| ∧ Real.cos t = |Real.cos ψ|) ∨
      (Real.sin t = |Real.cos ψ| ∧ Real.cos t = |Real.sin ψ|) := by
  let t := Real.arcsin |Real.sin ψ|
  have ht0 : 0≤t := Real.arcsin_nonneg.mpr (abs_nonneg _)
  have ht1 : t≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have hs : Real.sin t = |Real.sin ψ| := Real.sin_arcsin (by linarith only [abs_nonneg (Real.sin ψ)])
    (Real.abs_sin_le_one ψ)
  have hc : Real.cos t = |Real.cos ψ| := by
    apply (sq_eq_sq₀ (Real.cos_arcsin_nonneg _) (abs_nonneg _)).mp
    have he := Real.sin_sq_add_cos_sq t
    rw [hs,sq_abs] at he
    rw [sq_abs]
    linarith only [he,Real.sin_sq_add_cos_sq ψ]
  by_cases hsmall : t ≤ Real.pi/4
  · exact ⟨t,⟨ht0,hsmall⟩,Or.inl ⟨hs,hc⟩⟩
  · exact ⟨Real.pi/2-t,⟨by linarith only [ht1],by linarith only [hsmall]⟩,
      Or.inr ⟨(Real.sin_pi_div_two_sub t).trans hc,(Real.cos_pi_div_two_sub t).trans hs⟩⟩
theorem phase_cells (ψ : ℝ) :
    ∃ j < 32,
      ((cell j).Contains (65536*|Real.sin ψ|) ∧ (cell (63-j)).Contains (65536*|Real.cos ψ|)) ∨
      ((cell j).Contains (65536*|Real.cos ψ|) ∧ (cell (63-j)).Contains (65536*|Real.sin ψ|)) := by
  obtain ⟨t,ht,h⟩ := phase_octant ψ
  obtain ⟨j,hj,hy,hx⟩ := quarter_cell t ht
  refine ⟨j,hj,?_⟩
  rcases h with ⟨hs,hc⟩ | ⟨hs,hc⟩
  · exact Or.inl (by simpa only [hs,hc] using And.intro hy hx)
  · exact Or.inr (by simpa only [hs,hc] using And.intro hy hx)
end EHP.Certificates.QuinticQuarter
