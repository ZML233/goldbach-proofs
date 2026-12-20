import Conjectures.Erdos.P114.M2804
noncomputable section
open Polynomial MeasureTheory Set Finset
open scoped ENNReal
open EHP.Certificates.QuinticPaired
namespace EHP
private theorem lintegral_grid_floor (F : ℝ → ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a)
    (N : ℕ) (v : ℕ → ℝ≥0∞)
    (bound : ∀ i < N, ∀ x ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a), v i ≤ F x) :
    ENNReal.ofReal a * ∑ i ∈ range N, v i ≤
      ∫⁻ x in Icc (0:ℝ) ((N:ℝ)*a), F x := by
  rw [lintegral_Icc_integer_multiple F a ha N, mul_sum]
  refine sum_le_sum fun i hi => ?_
  calc
    ENNReal.ofReal a * v i = ∫⁻ x in Ioo (0:ℝ) a, v i := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    _ ≤ ∫⁻ x in Ioo (0:ℝ) a, F (x + (i:ℝ)*a) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro x hx
      apply bound i (mem_range.mp hi)
      simp only [Set.mem_Ioo, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hx ⊢
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    _ = _ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
theorem lineDeficit_ge_variable_height_grid (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (m : ℕ) (hm : 0 < m)
    (N H : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (cover : (N:ℝ)*a = Real.pi/m)
    (mass : ℕ → ℕ)
    (witness : ∀ i < N, ∀ t ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a),
      ∃ c : ℕ → ℕ, mass i ≤ ∑ j ∈ range H, c j ∧
        ∀ j < H, ∀ h ∈ Ioo ((j:ℝ)*b) (((j+1:ℕ):ℝ)*b),
          (c j : ℝ≥0∞) ≤ pairedSectorCount p m t h) :
    a * (b * ((∑ i ∈ range N, mass i : ℕ) : ℝ)) ≤ lineDeficit p := by
  let W (t : ℝ) := ∫⁻ h in Ioi (0:ℝ), pairedSectorCount p m t h
  have height (i : ℕ) (hi : i < N) (t : ℝ)
      (ht : t ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a)) :
      ENNReal.ofReal b * (mass i : ℝ≥0∞) ≤ W t := by
    obtain ⟨c,hc',cells⟩ := witness i hi t ht
    have num : (mass i : ℝ≥0∞) ≤ ∑ j ∈ range H, (c j : ℝ≥0∞) := by
      exact_mod_cast hc'
    refine (mul_le_mul_right num _).trans ?_
    apply (lintegral_grid_floor (pairedSectorCount p m t) b hb H
      (fun j => (c j : ℝ≥0∞)) cells).trans
    change _ ≤ ∫⁻ h in Ioi (0:ℝ), pairedSectorCount p m t h
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  have ang := lintegral_grid_floor W a ha N (fun i => ENNReal.ofReal b * (mass i : ℝ≥0∞)) height
  rw [cover] at ang
  have total := lineDeficit_ge_paired_sector p hp hn hc m hm (pairedSectorCount p m)
    (fun _ _ _ _ => le_rfl)
  apply (ENNReal.ofReal_le_ofReal_iff (lineDeficit_nonneg p hp (by omega))).mp
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ENNReal.ofReal_natCast, Nat.cast_sum, mul_sum]
  exact ang.trans total
theorem lineDeficit_ge_variable_height_bands (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (N H cap : ℕ)
    (hN : 0 < N) (mass : ℕ → ℕ)
    (witness : ∀ i < N, ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/N)) (((i+1:ℕ):ℝ)*(Real.pi/N)),
      ∃ two one : List Band,
        HeightBands.ordered cap 0 two = true ∧ HeightBands.ordered cap 0 one = true ∧
        mass i ≤ bandUnits two + bandUnits one ∧
        (∀ w ∈ two, ∀ h ∈ Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
          missingSlicePair p θ h = 1 ∧ missingSlicePair p θ (-h) = 1) ∧
        (∀ w ∈ one, ∀ h ∈ Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)),
          missingSlicePair p θ h = 1 ∨ missingSlicePair p θ (-h) = 1)) :
    (Real.pi/N) * ((1/(H:ℝ)) * ((∑ i ∈ range N, mass i : ℕ) : ℝ)) ≤ lineDeficit p := by
  have bpos : 0 ≤ 1/(H:ℝ) := by positivity
  have extent : (N:ℝ)*(Real.pi/N) = Real.pi/(1:ℕ) := by
    simp only [Nat.cast_one, div_one]
    field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne']
  apply lineDeficit_ge_variable_height_grid p hp hn hc 1 (by decide) N cap _ _
    (by positivity) bpos extent mass
  intro i hi θ t
  obtain ⟨two,one,ord₂,ord₁,units,both,either⟩ := witness i hi θ t
  let c (j : ℕ) := (if j ∈ HeightBands.cells two then 1 else 0 : ℕ) +
    (if j ∈ HeightBands.cells one then 1 else 0 : ℕ)
  refine ⟨c,?_,?_⟩
  · simpa only [c, sum_add_distrib, HeightBands.sum_hits cap two ord₂,
      HeightBands.sum_hits cap one ord₁] using units
  · intro j _ h hh
    have inside (w : Band) (l : w.lo ≤ j) (r : j < w.hi) :
        h ∈ Ioo ((w.lo:ℝ)*(1/H)) ((w.hi:ℝ)*(1/H)) :=
      ⟨(mul_le_mul_of_nonneg_right (by exact_mod_cast l) bpos).trans_lt hh.1,
       hh.2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt r) bpos)⟩
    have cert : HeightPairCertificate p θ h (decide (j ∈ HeightBands.cells two))
        (decide (j ∈ HeightBands.cells one)) := by
      constructor
      · intro yes
        obtain ⟨w,hw,l,r⟩ := HeightBands.mem_cells (of_decide_eq_true yes)
        exact both w hw h (inside w l r)
      · intro yes
        obtain ⟨w,hw,l,r⟩ := HeightBands.mem_cells (of_decide_eq_true yes)
        exact either w hw h (inside w l r)
    have counted := cert.count_le
    by_cases b₂ : j ∈ HeightBands.cells two <;> by_cases b₁ : j ∈ HeightBands.cells one <;>
      first | (simp [c, pairedSectorCount, b₂, b₁]; done) |
        simpa [c, pairedSectorCount, b₂, b₁] using counted
end EHP
