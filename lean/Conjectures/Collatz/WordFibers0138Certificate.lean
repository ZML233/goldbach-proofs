-- Independently formalized kernel-checked finite word-fiber certificate
-- inspired by the Syracuse numerator recurrence of neljaouh/uniform-syracuse-atoms-lean.

namespace Conjectures.Collatz

private theorem wf_count_le_of_bound {xs : List Nat} {m c : Nat}
    (hlt : xs.all (fun x => decide (x < m)) = true)
    (hcnt : (List.range m).all (fun x => decide (xs.count x ≤ c)) = true)
    (a : Nat) : xs.count a ≤ c := by
  by_cases ha : a < m
  · have hmem : a ∈ List.range m := List.mem_range.mpr ha
    exact of_decide_eq_true (List.all_eq_true.mp hcnt a hmem)
  · have hnot : a ∉ xs := by
      intro hmem
      exact ha (of_decide_eq_true (List.all_eq_true.mp hlt a hmem))
    rw [List.count_eq_zero.mpr hnot]
    exact Nat.zero_le c

set_option maxHeartbeats 4000000 in
theorem WordFibers0138Certificate :
by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 81))) k; let xs := ws 5 12; let ys := xs.eraseDups; ys.length = 54 ∧ xs.count 80 = 12 ∧ (∀ a : Nat, xs.count a ≤ 12) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 1060 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · exact wf_count_le_of_bound (m := 81) (c := 12) (by decide +kernel) (by decide +kernel)
  · decide +kernel

end Conjectures.Collatz
