import Conjectures.Erdos.P114.M0177
noncomputable section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem criticalResultant_eq_zero_iff (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w = 0 ↔ w ∈ criticalValues p := by
  rw [criticalResultant_eq_product n (by omega) p hp hd, Multiset.prod_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨ζ, hζ, he⟩ := Multiset.mem_map.mp h
    exact ⟨ζ, isRoot_of_mem_roots hζ, sub_eq_zero.mp he⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact Multiset.mem_map.mpr ⟨ζ,
      (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hζ, sub_self _⟩
theorem isClosed_prescribed_critical_value (n : ℕ) (hn : 2 ≤ n) (w : ℂ) :
    IsClosed {a : Fin n → ℂ | w ∈ criticalValues (monicFromCoefficients n a)} := by
  have he : {a : Fin n → ℂ | w ∈ criticalValues (monicFromCoefficients n a)} =
      {a : Fin n → ℂ | criticalResultant n (monicFromCoefficients n a) w = 0} := by
    ext a
    exact (criticalResultant_eq_zero_iff n hn _ (monicFromCoefficients_monic n a)
      (monicFromCoefficients_natDegree n a) w).symm
  rw [he]
  exact isClosed_eq (continuousOn_univ.mp (analytic_criticalResultant n w).continuousOn) continuous_const
end EHP
