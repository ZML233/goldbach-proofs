import Conjectures.Erdos.P114.M0139
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
noncomputable section
open Polynomial Filter
open scoped Topology
namespace EHP
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + Polynomial.ofFn n a
theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using Polynomial.ofFn_degree_lt a
theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt]
theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, Polynomial.ofFn_coeff_eq_zero_of_ge a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j (by omega)
    rw [he]
    exact continuous_const
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]
theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (Polynomial.toFn p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}
theorem isClosed_criticalBoundedCoefficients (n : ℕ) (hn : 0 < n) (M : ℝ) :
    IsClosed (criticalBoundedCoefficients n M) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a v hv hlim
  have hc : ∀ j, Tendsto (fun k => (monicFromCoefficients n (a k)).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  refine ⟨?_, ?_⟩
  · change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a k)).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using (hv k).1
    exact tendsto_nhds_unique (hc (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  · exact fun ζ hζ => critical_value_bound_of_coeff_tendsto
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a k))
      (monicFromCoefficients_monic n v) (by rwa [monicFromCoefficients_natDegree])
      (fun k => monicFromCoefficients_monic n (a k))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hc M
      (fun k => (hv k).2) hζ
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv
end EHP
