import Conjectures.Erdos.P334.Endgame
import Conjectures.Erdos.P334.Mass
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor

/- Erdős problem 334. https://www.erdosproblems.com/334
   The same smoothness conclusion appears in Theorem 1.1 of Howe,
   Huffman, Kohlmeyer and Kruer, https://hexagonmath.org/2611.00787v1.
   This proof uses a centered divisor weight and a pure sieve in residue
   classes. It combines the Karalis–Cleveland arc estimates via prop33 and
   prop34 with the character estimates from KcTargetLem23CharacterSumsV2.
   The critical strip input comes from the pinned grh_show_term package.
   Helper files cite the specific adaptations of community results from
   https://github.com/CGandGameEngineLearner/goldbach-proofs . -/

open Filter

theorem Conjectures.Erdos.P334 : (
letI := Classical.propDecidable;
let Smooth (m y : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ y;
let F (n : ℕ) : ℕ := sInf {y : ℕ | ∃ a b : ℕ, n = a + b ∧ Smooth a y ∧ Smooth b y};
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (F n : ℝ) ≤ (n : ℝ) ^ ε
) := by
  classical
  intro Smooth F ε hε
  obtain ⟨h, hh, hhε⟩ := PD334.choose_height hε
  have hrep := PD334.smooth_decomposition KcThm26.prop33 KcThm26.prop34 hh hhε
    (PD334.eventually_pool_mass_lower hh hhε)
  filter_upwards [hrep] with n hn
  let S := {y : ℕ | ∃ a b : ℕ, n = a + b ∧ PD334.smooth a y ∧ PD334.smooth b y}
  have hmem : ⌊(n : ℝ) ^ ε⌋₊ ∈ S := hn
  have hle : sInf S ≤ ⌊(n : ℝ) ^ ε⌋₊ := Nat.sInf_le hmem
  exact (Nat.cast_le (α := ℝ) |>.mpr hle).trans (Nat.floor_le (by positivity))
