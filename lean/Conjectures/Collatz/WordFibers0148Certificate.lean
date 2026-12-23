import Mathlib

/-! Frozen word-fiber data: https://github.com/neljaouh/uniform-syracuse-atoms-lean.
The finite support argument follows Conjectures.Collatz.WordFibers0130Certificate. -/

namespace CollatzWord0148Aux

private def words : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 243))) k
private def samples : List Nat := words 5 15
private def support : List Nat := samples.eraseDups

private theorem support_size : support.length = 162 := by decide +kernel
private theorem sample_count : samples.count 208 = 11 := by decide +kernel
private theorem support_bound : support.all (fun a => decide (samples.count a ≤ 11)) = true := by
  decide +kernel
private theorem pair_count :
    (support.map (fun a => (samples.count a) * ((samples.count a)-1) / 2)).sum = 2983 := by
  decide +kernel

private theorem all_bound (a : Nat) : samples.count a ≤ 11 := by
  by_cases ha : a ∈ samples
  · exact of_decide_eq_true (List.all_eq_true.mp support_bound a (List.mem_eraseDups.mpr ha))
  · rw [List.count_eq_zero_of_not_mem ha]
    decide

end CollatzWord0148Aux

theorem Conjectures.Collatz.WordFibers0148Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 243))) k; let xs := ws 5 15; let ys := xs.eraseDups; ys.length = 162 ∧ xs.count 208 = 11 ∧ (∀ a : Nat, xs.count a ≤ 11) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 2983) := by
  intro ws xs ys
  have hx : xs = CollatzWord0148Aux.samples := rfl
  have hy : ys = CollatzWord0148Aux.support := rfl
  rw [hx, hy]
  exact ⟨CollatzWord0148Aux.support_size, CollatzWord0148Aux.sample_count,
    CollatzWord0148Aux.all_bound, CollatzWord0148Aux.pair_count⟩
