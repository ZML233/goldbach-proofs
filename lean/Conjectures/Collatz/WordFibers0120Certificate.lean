import Mathlib

-- The outer-first numerator uses the convention of neljaouh,
-- uniform-syracuse-atoms-lean, Words.lean, e4a195f873a991bb69333ea0dfde566ebce0efdf.
-- The counting argument below is independent of the word recursion.
namespace FiberCount0120

theorem bound (xs : List Nat) (k : Nat)
    (h : xs.eraseDups.all (fun a => decide (xs.count a ≤ k)) = true) :
    ∀ a : Nat, xs.count a ≤ k := by
  intro a
  by_cases ha : a ∈ xs
  · exact of_decide_eq_true ((List.all_eq_true.mp h) a (List.mem_eraseDups.mpr ha))
  · rw [List.count_eq_zero_of_not_mem ha]
    exact Nat.zero_le _

-- Store the nonempty fiber sizes once. These suffice for the maximum and
-- the unordered-pair count, irrespective of the bound on multiplicity.
def sizes (xs : List Nat) : List Nat := xs.eraseDups.map fun a => xs.count a
def check (xs : List Nat) (m a k b : Nat) : Bool :=
  let w := sizes xs
  decide (w.length = m) && decide (xs.count a = k) &&
    w.all (fun i => decide (i ≤ k)) &&
    decide ((w.map (fun i => i*(i-1)/2)).sum = b)

theorem certify (xs : List Nat) (m a k b : Nat)
    (h : check xs m a k b = true) :
    xs.eraseDups.length = m ∧ xs.count a = k ∧ (∀ v : Nat, xs.count v ≤ k) ∧
    (xs.eraseDups.map (fun v => xs.count v * (xs.count v - 1) / 2)).sum = b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨card, hit⟩, cap⟩, pairs⟩ := h
  refine ⟨by simpa only [sizes, List.length_map] using card, hit, bound xs k ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro v hv
    exact List.all_eq_true.mp cap _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · simpa only [sizes, List.map_map, Function.comp_def] using pairs

end FiberCount0120

theorem Conjectures.Collatz.WordFibers0120Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 81))) k; let xs := ws 4 22; let ys := xs.eraseDups; ys.length = 54 ∧ xs.count 23 = 31 ∧ (∀ a : Nat, xs.count a ≤ 31) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 16069) := by
  intro ws xs ys
  exact FiberCount0120.certify xs 54 23 31 16069 (by decide +kernel)
