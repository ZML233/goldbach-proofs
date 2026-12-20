import Conjectures.Erdos.P114.M2810
noncomputable section
open Polynomial Finset Set
open scoped ENNReal
open EHP.Certificates
namespace EHP.Certificates.IntervalOverlap
def signedWindows (pos neg : ℕ → Option IntSpan) : ℕ → List IntSpan
  | 0 => []
  | j+1 => (pos j).toList ++ ((neg j).toList ++ signedWindows pos neg j)
def excluded (T : ℝ) (o : Option IntSpan) : ℕ :=
  if o.any (active T) then 0 else 1
private theorem excluded_count (T : ℝ) (o : Option IntSpan) :
    excluded T o + o.toList.countP (active T) = 1 := by
  cases o with
  | none => rfl
  | some s =>
    cases hit : active T s <;> simp [excluded, hit]
theorem signed_excluded_count (T : ℝ) (pos neg : ℕ → Option IntSpan) (H : ℕ) :
    (∑ j ∈ range H, (excluded T (pos j) + excluded T (neg j))) +
      (signedWindows pos neg H).countP (active T) = 2*H := by
  induction H with
  | zero => simp [signedWindows]
  | succ j ih =>
    rw [sum_range_succ, signedWindows, List.countP_append, List.countP_append]
    have hpos := excluded_count T (pos j)
    have hneg := excluded_count T (neg j)
    omega
theorem excluded_le (T : ℝ) (o : Option IntSpan) (v : ℝ≥0∞)
    (necessary : v ≠ 1 → o.any (active T) = true) :
    (excluded T o : ℝ≥0∞) ≤ v := by
  by_cases h : o.any (active T) = true
  · simp [excluded, h]
  · have equal : v = 1 := by
      by_contra ne
      exact h (necessary ne)
    simp [excluded, h, equal]
theorem lineDeficit_ge_common_parameter_grid (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (N H : ℕ)
    (hN : 0 < N) (b : ℝ) (hb : 0 ≤ b) (mass : ℕ → ℕ)
    (rows : ∀ i < N, ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/N)) (((i+1:ℕ):ℝ)*(Real.pi/N)),
      ∃ pos neg : ℕ → Option IntSpan, ∃ T : ℝ, ∃ k : ℕ,
        check k (signedWindows pos neg H) = true ∧ mass i + k ≤ 2*H ∧
        ∀ j < H, ∀ h ∈ Ioo ((j:ℝ)*b) (((j+1:ℕ):ℝ)*b),
          (missingSlicePair p θ h ≠ 1 → (pos j).any (active T) = true) ∧
          (missingSlicePair p θ (-h) ≠ 1 → (neg j).any (active T) = true)) :
    (Real.pi/N) * (b * ((∑ i ∈ range N, mass i : ℕ) : ℝ)) ≤ lineDeficit p := by
  have extent : (N:ℝ)*(Real.pi/N)=Real.pi/(1:ℕ) := by
    simp only [Nat.cast_one, div_one]
    field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne']
  apply lineDeficit_ge_variable_height_grid p hp hn hc 1 (by decide) N H
    (Real.pi/N) b (by positivity) hb extent mass
  intro i hi θ hθ
  obtain ⟨pos, neg, T, k, ok, mass_bound, contains⟩ := rows i hi θ hθ
  refine ⟨fun j => excluded T (pos j) + excluded T (neg j), ?_, ?_⟩
  · have used := count_le k (signedWindows pos neg H) ok T
    have total := signed_excluded_count T pos neg H
    change mass i ≤ ∑ j ∈ range H, (excluded T (pos j) + excluded T (neg j))
    omega
  · intro j hj h hh
    obtain ⟨positive,negative⟩ := contains j hj h hh
    have lower := add_le_add (excluded_le T (pos j) _ positive)
      (excluded_le T (neg j) _ negative)
    simpa [pairedSectorCount] using lower
end EHP.Certificates.IntervalOverlap
