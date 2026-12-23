import Mathlib

namespace CollatzWordAux

def Ws (M : Nat) (k : Nat) (s : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat)
    (fun s => if s = 0 then [0] else [])
    (fun j prev s => (List.range s).flatMap (fun i => (prev (s - (i + 1))).map (fun a => (2 ^ (i + 1) * a + 3 ^ j) % M)))
    k s

lemma mem_Ws_lt (M : Nat) (hM : 0 < M) (k s x : Nat) (hx : x ∈ Ws M k s) : x < M := by
  induction k generalizing s with
  | zero =>
      change x ∈ (if s = 0 then [0] else []) at hx
      by_cases hs : s = 0
      · simp [hs] at hx
        omega
      · simp [hs] at hx
  | succ k ih =>
      change x ∈ (List.range s).flatMap (fun i => (Ws M k (s - (i + 1))).map (fun a => (2 ^ (i + 1) * a + 3 ^ k) % M)) at hx
      rw [List.mem_flatMap] at hx
      obtain ⟨i, hi, hx⟩ := hx
      rw [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact Nat.mod_lt _ hM

end CollatzWordAux

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem Conjectures.Collatz.WordFibers0122Certificate : (
by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 27))) k; let xs := ws 4 23; let ys := xs.eraseDups; ys.length = 18 ∧ xs.count 19 = 104 ∧ (∀ a : Nat, xs.count a ≤ 104) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 66361) := by
  dsimp only
  change (CollatzWordAux.Ws 27 4 23).eraseDups.length = 18 ∧ (CollatzWordAux.Ws 27 4 23).count 19 = 104 ∧ (∀ a : Nat, (CollatzWordAux.Ws 27 4 23).count a ≤ 104) ∧ ((CollatzWordAux.Ws 27 4 23).eraseDups.map (fun a => ((CollatzWordAux.Ws 27 4 23).count a) * (((CollatzWordAux.Ws 27 4 23).count a)-1) / 2)).sum = 66361
  refine ⟨by decide, by decide, ?_, by decide⟩
  have hlt : ∀ a : Nat, a < 27 → (CollatzWordAux.Ws 27 4 23).count a ≤ 104 := by decide
  intro a
  have hM : 0 < 27 := by norm_num
  by_cases ha : a < 27
  · exact hlt a ha
  · have hnot : a ∉ (CollatzWordAux.Ws 27 4 23) := by
      intro hmem
      have := CollatzWordAux.mem_Ws_lt 27 hM 4 23 a hmem
      omega
    rw [List.count_eq_zero_of_not_mem hnot]
    omega
