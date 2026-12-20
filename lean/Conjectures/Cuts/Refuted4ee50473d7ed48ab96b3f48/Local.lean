import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.LocalBase
import Mathlib.Data.Finset.Max

/-!
The left step can enter a small set of intermediate states. Even if the
walk returns between those states, a minimum potential on this set and
its exits is attained at an exit. All eight commands retain their weights.
-/

namespace Drift.Local

open Finset

variable {n y p t d : ℕ}

private def small (k : ℕ) : Finset ℕ :=
  if k = 14 then {12} else if k = 8 then {8,12}
  else if k = 1 then {10} else {10,14}

private def label (u : ℕ) : ℕ := if u = 10 ∨ u = 12 then 3 else 5

private theorem cells (hy : y.Coprime 105) :
    let k := kind y
    let T := left y ∪ small k
    10 ∈ T ∧ 12 ∈ T ∧
    ∀ u ∈ small k, 8 ≤ u ∧ u ≤ 14 ∧ u % 2 = 0 ∧
      ((label u = 3 ∧ (k + 4 + u) % 3 = 0) ∨
        (label u = 5 ∧ (k + 4 + u) % 5 = 0 ∧ (k + 4 + u) % 3 ≠ 0)) ∧
      u - (label u - 1) ∈ T ∧ u - (label u + 1) ∈ T ∧
      u + (label u - 1) ∈ T ∧ u + (label u + 1) ∈ T := by
  rcases kind_cases hy with hk|hk|hk|hk <;>
    unfold left <;> rw [hk] <;> decide +kernel

private theorem factor {x q : ℕ} (hx : 6 ≤ x) (ho : x % 2 = 1)
    (hq : (q = 3 ∧ 3 ∣ x) ∨ (q = 5 ∧ 5 ∣ x ∧ ¬ 3 ∣ x)) :
    x.minFac = q := by
  have h2 := (Nat.minFac_prime (n := x) (by omega)).two_le
  have h3 := Nat.minFac_eq_two_iff x
  rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq, hn⟩
  · have := Nat.minFac_le_of_dvd (show 2 ≤ 3 by decide) hq
    omega
  · have := Nat.minFac_le_of_dvd (show 2 ≤ 5 by decide) hq
    have hd := Nat.minFac_dvd x
    have hne3 : x.minFac ≠ 3 := by
      intro he
      rw [he] at hd
      contradiction
    have hne4 : x.minFac ≠ 4 := by
      intro he
      rw [he] at hd
      omega
    omega

private theorem descent {x q : ℕ} {h : ℕ → ℕ} {B : ℕ} (hh : Potential n B h)
    (hx : Valid n x) (hl : 6 ≤ x) (ha : x.minFac = q) (hb : (n-x).minFac = q)
    (hq : q ≤ 5)
    (h1 : h x ≤ h (x - (q-1))) (h2 : h x ≤ h (x - (q+1)))
    (h3 : h x ≤ h (x + (q-1))) (h4 : h x ≤ h (x + (q+1))) : False := by
  have hg : ¬ Good n x := by
    intro hg
    have := hg.1.minFac_eq
    omega
  have lower (i : ℕ) : h x ≤ h (jump n x i) := by
    have hz : (if i < 4 then x else n-x).minFac = q := by split <;> assumption
    simp only [jump, hz]
    split_ifs <;> first | exact le_rfl | assumption
  have hsum : (∑ _i ∈ range 8, h x) ≤ ∑ i ∈ range 8, h (jump n x i) :=
    sum_le_sum fun i _ => lower i
  rw [sum_const, card_range] at hsum
  change 8 * h x ≤ _ at hsum
  have := hh.2 x hx hg
  omega

theorem right_stable (n y p : ℕ) (hd : d = 10 ∨ d = 12) :
    Stable n ((right y).image (fun u => y+p-11+u)) (y+p-11+d) := by
  apply stable_of_mem
  exact mem_image_of_mem _ (by simpa only [right, mem_insert, mem_singleton] using hd)

theorem left_stable (hn : 105 ∣ n) (he : 2 ∣ n) (hy : y.Coprime 105)
    (hp : p % 105 = residue y) (ho : y % 2 = 1) (hpo : p % 2 = 1)
    (hm : p+20 ≤ y) (hM : y+p+20 ≤ n) (hd : d = 10 ∨ d = 12) :
    Stable n ((left y).image (fun u => y-p-11+u)) (y-p-11+d) := by
  intro h B hh
  let a := y-p-11
  let T := left y ∪ small (kind y)
  obtain ⟨h10, h12, hstep⟩ := cells hy
  have hdT : d ∈ T := hd.elim (fun h => h.symm ▸ h10) (fun h => h.symm ▸ h12)
  obtain ⟨u, hu, hmin⟩ := exists_min_image T (fun u => h (a+u)) ⟨d, hdT⟩
  rcases mem_union.mp hu with ht | ht
  · exact ⟨a+u, mem_image_of_mem _ ht, hmin d hdT⟩
  obtain ⟨hl, hr, hu2, hc, h1, h2, h3, h4⟩ := hstep u ht
  have hk := kind_eq hp hm
  have ha : a + 11 = y-p := by unfold a; omega
  have hv : Valid n (a+u) := by unfold Valid; omega
  have hq : label u ≤ 5 := by omega
  have hs : 6 ≤ a + u := by omega
  have hm1 : (a+u).minFac = label u := factor hs (by omega) (by omega)
  have hm2 : (n-(a+u)).minFac = label u := factor (by omega) (by omega) (by omega)
  exfalso
  apply descent hh hv hs hm1 hm2 hq
  · rw [show a+u-(label u-1) = a+(u-(label u-1)) by omega]
    exact hmin _ h1
  · rw [show a+u-(label u+1) = a+(u-(label u+1)) by omega]
    exact hmin _ h2
  · rw [Nat.add_assoc]
    exact hmin _ h3
  · rw [Nat.add_assoc]
    exact hmin _ h4

end Drift.Local
