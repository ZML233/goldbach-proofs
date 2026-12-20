import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Dist

namespace Hpr18vSlotCostAux

private lemma dist_shift_eq (d e c : ℕ) :
    Nat.dist (d + e) c + 2 * min d (c - e) = Nat.dist e c + d := by
  unfold Nat.dist
  omega

private lemma pad_up (B : Finset ℕ) (cap : ℕ → ℕ) (target : ℕ) (htarget : target ≤ ∑ i ∈ B, cap i) :
    ∀ (d : ℕ) (u₀ : ℕ → ℕ),
      (∀ i ∈ B, u₀ i ≤ cap i) → (∑ i ∈ B, u₀ i) + d = target →
      ∃ u : ℕ → ℕ, (∀ i ∈ B, u₀ i ≤ u i ∧ u i ≤ cap i) ∧ ∑ i ∈ B, u i = target
  | 0, u₀, hle, hsum => ⟨u₀, fun i hi => ⟨le_rfl, hle i hi⟩, by omega⟩
  | d + 1, u₀, hle, hsum => by
    classical
    have hex : ∃ i₀ ∈ B, u₀ i₀ < cap i₀ := by
      by_contra h
      push Not at h
      have heq : ∑ i ∈ B, u₀ i = ∑ i ∈ B, cap i :=
        Finset.sum_congr rfl fun i hi => le_antisymm (hle i hi) (h i hi)
      omega
    rcases hex with ⟨i₀, hi₀, hlt⟩
    let u₁ : ℕ → ℕ := fun i => if i = i₀ then u₀ i + 1 else u₀ i
    have hle₁ : ∀ i ∈ B, u₁ i ≤ cap i := fun i hi => by
      by_cases hii : i = i₀
      · subst hii; simp only [u₁, ↓reduceIte]; omega
      · simp only [u₁, hii, ↓reduceIte]; exact hle i hi
    have hsum₁ : (∑ i ∈ B, u₁ i) = (∑ i ∈ B, u₀ i) + 1 := by
      have hterm : ∀ i ∈ B, u₁ i = u₀ i + if i = i₀ then 1 else 0 := fun i _ => by
        by_cases hii : i = i₀ <;> simp [u₁, hii]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hi₀]
    rcases pad_up B cap target htarget d u₁ hle₁ (by omega) with ⟨u, hu_bnd, hu_sum⟩
    refine ⟨u, fun i hi => ?_, hu_sum⟩
    have h01 : u₀ i ≤ u₁ i := by
      by_cases hii : i = i₀ <;> simp [u₁, hii]
    exact ⟨le_trans h01 (hu_bnd i hi).1, (hu_bnd i hi).2⟩

private lemma inc_sum_eq (B : Finset ℕ) (f : ℕ → ℕ) (i₀ : ℕ) (hi₀ : i₀ ∈ B) :
    (∑ i ∈ B, if i = i₀ then f i + 1 else f i) = (∑ i ∈ B, f i) + 1 := by
  classical
  have hterm : ∀ i ∈ B, (if i = i₀ then f i + 1 else f i) = f i + if i = i₀ then 1 else 0 :=
    fun i _ => by by_cases hii : i = i₀ <;> simp [hii]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hi₀]

private lemma swap_sum_eq (B : Finset ℕ) (f : ℕ → ℕ) {i₀ j₀ : ℕ}
    (hi₀ : i₀ ∈ B) (hj₀ : j₀ ∈ B) (hne : i₀ ≠ j₀) (hpos : 0 < f j₀) :
    (∑ i ∈ B, if i = i₀ then f i + 1 else if i = j₀ then f i - 1 else f i) = ∑ i ∈ B, f i := by
  classical
  let f' : ℕ → ℕ := fun i => if i = i₀ then f i + 1 else if i = j₀ then f i - 1 else f i
  have h1 : f' i₀ + ∑ i ∈ B.erase i₀, f' i = ∑ i ∈ B, f' i := Finset.add_sum_erase B f' hi₀
  have h2 : f i₀ + ∑ i ∈ B.erase i₀, f i = ∑ i ∈ B, f i := Finset.add_sum_erase B f hi₀
  have hj₀' : j₀ ∈ B.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, hj₀⟩
  have h3 : f' j₀ + ∑ i ∈ (B.erase i₀).erase j₀, f' i = ∑ i ∈ B.erase i₀, f' i :=
    Finset.add_sum_erase (B.erase i₀) f' hj₀'
  have h4 : f j₀ + ∑ i ∈ (B.erase i₀).erase j₀, f i = ∑ i ∈ B.erase i₀, f i :=
    Finset.add_sum_erase (B.erase i₀) f hj₀'
  have h5 : ∑ i ∈ (B.erase i₀).erase j₀, f' i = ∑ i ∈ (B.erase i₀).erase j₀, f i :=
    Finset.sum_congr rfl fun i hi => by
      rcases Finset.mem_erase.mp hi with ⟨hij, hi'⟩
      rcases Finset.mem_erase.mp hi' with ⟨hii, _⟩
      simp [f', hii, hij]
  have hf'i : f' i₀ = f i₀ + 1 := by simp [f']
  have hf'j : f' j₀ = f j₀ - 1 := by simp [f', hne.symm]
  change ∑ i ∈ B, f' i = ∑ i ∈ B, f i
  omega

private lemma split_cap_max (B : Finset ℕ) (l r c : ℕ → ℕ) (a b : ℕ)
    (ha : a ≤ ∑ i ∈ B, l i) (hb : b ≤ ∑ i ∈ B, r i) :
    let C := fun f : ℕ → ℕ => ∑ i ∈ B, min (c i) (f i)
    let M := min (min (a + b) (C (fun i => l i + r i))) (min (a + C r) (b + C l))
    (∃ u v : ℕ → ℕ, (∀ i ∈ B, u i ≤ l i ∧ v i ≤ r i) ∧
      (∑ i ∈ B, u i) = a ∧ (∑ i ∈ B, v i) = b ∧
      ∑ i ∈ B, min (u i + v i) (c i) = M) ∧
    (∀ y z : ℕ → ℕ, (∀ i ∈ B, y i ≤ l i ∧ z i ≤ r i) →
      (∑ i ∈ B, y i) = a → (∑ i ∈ B, z i) = b →
      ∑ i ∈ B, min (y i + z i) (c i) ≤ M) := by
  classical
  intro C M
  have hweak : ∀ y z : ℕ → ℕ, (∀ i ∈ B, y i ≤ l i ∧ z i ≤ r i) →
      (∑ i ∈ B, y i) = a → (∑ i ∈ B, z i) = b →
      ∑ i ∈ B, min (y i + z i) (c i) ≤ M := by
    intro y z hbnd hy hz
    have h1 : ∑ i ∈ B, min (y i + z i) (c i) ≤ a + b := by
      have := Finset.sum_le_sum (s := B) fun i _ => min_le_left (y i + z i) (c i)
      rw [Finset.sum_add_distrib, hy, hz] at this
      exact this
    have h2 : ∑ i ∈ B, min (y i + z i) (c i) ≤ C (fun i => l i + r i) :=
      Finset.sum_le_sum fun i hi => by dsimp only; have := hbnd i hi; omega
    have h3 : ∑ i ∈ B, min (y i + z i) (c i) ≤ a + C r := by
      have := Finset.sum_le_sum (s := B) fun i hi =>
        (by have := hbnd i hi; omega : min (y i + z i) (c i) ≤ y i + min (c i) (r i))
      rw [Finset.sum_add_distrib, hy] at this
      exact this
    have h4 : ∑ i ∈ B, min (y i + z i) (c i) ≤ b + C l := by
      have := Finset.sum_le_sum (s := B) fun i hi =>
        (by have := hbnd i hi; omega : min (y i + z i) (c i) ≤ z i + min (c i) (l i))
      rw [Finset.sum_add_distrib, hz] at this
      exact this
    simp only [M]
    omega
  refine ⟨?_, hweak⟩
  let SubOk : (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun u₀ v₀ =>
    (∀ i ∈ B, u₀ i ≤ l i ∧ v₀ i ≤ r i ∧ u₀ i + v₀ i ≤ c i) ∧
    (∑ i ∈ B, u₀ i) ≤ a ∧ (∑ i ∈ B, v₀ i) ≤ b
  let P_m : ℕ → Prop := fun d =>
    ∃ u₀ v₀, SubOk u₀ v₀ ∧ (a + b) - ∑ i ∈ B, (u₀ i + v₀ i) = d
  have hPm_ne : ∃ d, P_m d :=
    ⟨a + b, fun _ => 0, fun _ => 0, ⟨fun _ _ => by simp, by simp, by simp⟩, by simp⟩
  rcases Nat.find_spec hPm_ne with ⟨u₀, v₀, hsub, hval⟩
  have hmax : ∀ u₁ v₁, SubOk u₁ v₁ →
      ∑ i ∈ B, (u₁ i + v₁ i) ≤ ∑ i ∈ B, (u₀ i + v₀ i) := by
    intro u₁ v₁ hsub₁
    have hle : (a + b) - ∑ i ∈ B, (u₀ i + v₀ i) ≤ (a + b) - ∑ i ∈ B, (u₁ i + v₁ i) := by
      rw [hval]
      exact Nat.find_min' hPm_ne ⟨u₁, v₁, hsub₁, rfl⟩
    have hbound₀ : ∑ i ∈ B, (u₀ i + v₀ i) ≤ a + b := by
      rw [Finset.sum_add_distrib]; exact Nat.add_le_add hsub.2.1 hsub.2.2
    have hbound₁ : ∑ i ∈ B, (u₁ i + v₁ i) ≤ a + b := by
      rw [Finset.sum_add_distrib]; exact Nat.add_le_add hsub₁.2.1 hsub₁.2.2
    omega
  have hM_le : M ≤ ∑ i ∈ B, (u₀ i + v₀ i) := by
    by_contra hlt
    push Not at hlt
    have hlt_ab : ∑ i ∈ B, (u₀ i + v₀ i) < a + b := lt_of_lt_of_le hlt (by simp only [M]; omega)
    have hlt_lr : ∑ i ∈ B, (u₀ i + v₀ i) < C (fun i => l i + r i) :=
      lt_of_lt_of_le hlt (by simp only [M]; omega)
    have hlt_ar : ∑ i ∈ B, (u₀ i + v₀ i) < a + C r :=
      lt_of_lt_of_le hlt (by simp only [M]; omega)
    have hlt_bl : ∑ i ∈ B, (u₀ i + v₀ i) < b + C l :=
      lt_of_lt_of_le hlt (by simp only [M]; omega)
    have hsplit_sum : ∑ i ∈ B, (u₀ i + v₀ i) = (∑ i ∈ B, u₀ i) + (∑ i ∈ B, v₀ i) :=
      Finset.sum_add_distrib
    have hno_u : (∑ i ∈ B, u₀ i) < a → ∀ i ∈ B, u₀ i = l i ∨ u₀ i + v₀ i = c i := by
      intro hua i hi
      by_contra hnot
      have hi_bnd := hsub.1 i hi
      let u₁ : ℕ → ℕ := fun x => if x = i then u₀ x + 1 else u₀ x
      have hsub₁ : SubOk u₁ v₀ := by
        refine ⟨fun x hx => ?_, ?_, hsub.2.2⟩
        · by_cases hxi : x = i
          · subst hxi; simp only [u₁, ↓reduceIte]; omega
          · simp only [u₁, hxi, ↓reduceIte]; exact hsub.1 x hx
        · rw [inc_sum_eq B u₀ i hi]; omega
      have hinc := hmax u₁ v₀ hsub₁
      rw [Finset.sum_add_distrib, inc_sum_eq B u₀ i hi] at hinc
      omega
    have hno_v : (∑ i ∈ B, v₀ i) < b → ∀ i ∈ B, v₀ i = r i ∨ u₀ i + v₀ i = c i := by
      intro hvb i hi
      by_contra hnot
      have hi_bnd := hsub.1 i hi
      let v₁ : ℕ → ℕ := fun x => if x = i then v₀ x + 1 else v₀ x
      have hsub₁ : SubOk u₀ v₁ := by
        refine ⟨fun x hx => ?_, hsub.2.1, ?_⟩
        · by_cases hxi : x = i
          · subst hxi; simp only [v₁, ↓reduceIte]; omega
          · simp only [v₁, hxi, ↓reduceIte]; exact hsub.1 x hx
        · rw [inc_sum_eq B v₀ i hi]; omega
      have hinc := hmax u₀ v₁ hsub₁
      rw [Finset.sum_add_distrib, inc_sum_eq B v₀ i hi] at hinc
      omega
    by_cases hua : (∑ i ∈ B, u₀ i) < a
    · by_cases hvb : (∑ i ∈ B, v₀ i) < b
      · have heq : ∑ i ∈ B, (u₀ i + v₀ i) = C (fun i => l i + r i) :=
          Finset.sum_congr rfl fun i hi => by
            dsimp only
            have := hsub.1 i hi
            have := hno_u hua i hi
            have := hno_v hvb i hi
            omega
        omega
      · have hvb_eq : ∑ i ∈ B, v₀ i = b := by have := hsub.2.2; omega
        by_cases hex_i : ∃ i ∈ B, v₀ i < r i ∧ u₀ i + v₀ i < c i
        · rcases hex_i with ⟨i, hiB, hvi_lt, hci_lt⟩
          by_cases hex_j : ∃ j ∈ B, u₀ j < l j ∧ 0 < v₀ j
          · rcases hex_j with ⟨j, hjB, huj_lt, hvj_pos⟩
            have hij : i ≠ j := by
              intro h; subst h
              have := hno_u hua i hiB; omega
            let u₁ : ℕ → ℕ := fun x => if x = j then u₀ x + 1 else u₀ x
            let v₁ : ℕ → ℕ := fun x => if x = i then v₀ x + 1 else if x = j then v₀ x - 1 else v₀ x
            have hsub₁ : SubOk u₁ v₁ := by
              refine ⟨fun x hx => ?_, ?_, ?_⟩
              · have hxb := hsub.1 x hx
                by_cases hxi : x = i
                · subst hxi
                  simp only [u₁, v₁, hij, ↓reduceIte]; omega
                · by_cases hxj : x = j
                  · subst hxj
                    simp only [u₁, v₁, hxi, ↓reduceIte]; omega
                  · simp only [u₁, v₁, hxi, hxj, ↓reduceIte]; exact hxb
              · rw [inc_sum_eq B u₀ j hjB]; omega
              · rw [swap_sum_eq B v₀ hiB hjB hij hvj_pos]; exact hsub.2.2
            have hinc := hmax u₁ v₁ hsub₁
            rw [Finset.sum_add_distrib, inc_sum_eq B u₀ j hjB,
                swap_sum_eq B v₀ hiB hjB hij hvj_pos] at hinc
            omega
          · push Not at hex_j
            have hCl_le : C l ≤ ∑ i ∈ B, u₀ i := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxb := hsub.1 x hx
              have hnu := hno_u hua x hx
              by_cases hxl : u₀ x < l x
              · have hv0 : v₀ x = 0 := Nat.eq_zero_of_le_zero (hex_j x hx hxl)
                omega
              · omega
            omega
        · push Not at hex_i
          have heq : ∑ i ∈ B, (u₀ i + v₀ i) = C (fun i => l i + r i) :=
            Finset.sum_congr rfl fun i hi => by
              dsimp only
              have hxb := hsub.1 i hi
              have hnu := hno_u hua i hi
              by_cases hvr : v₀ i < r i
              · have := hex_i i hi hvr; omega
              · omega
          omega
    · have hua_eq : ∑ i ∈ B, u₀ i = a := by have := hsub.2.1; omega
      have hvb : (∑ i ∈ B, v₀ i) < b := by omega
      by_cases hex_i : ∃ i ∈ B, u₀ i < l i ∧ u₀ i + v₀ i < c i
      · rcases hex_i with ⟨i, hiB, hui_lt, hci_lt⟩
        by_cases hex_j : ∃ j ∈ B, v₀ j < r j ∧ 0 < u₀ j
        · rcases hex_j with ⟨j, hjB, hvj_lt, huj_pos⟩
          have hij : i ≠ j := by
            intro h; subst h
            have := hno_v hvb i hiB; omega
          let v₁ : ℕ → ℕ := fun x => if x = j then v₀ x + 1 else v₀ x
          let u₁ : ℕ → ℕ := fun x => if x = i then u₀ x + 1 else if x = j then u₀ x - 1 else u₀ x
          have hsub₁ : SubOk u₁ v₁ := by
            refine ⟨fun x hx => ?_, ?_, ?_⟩
            · have hxb := hsub.1 x hx
              by_cases hxi : x = i
              · subst hxi
                simp only [u₁, v₁, hij, ↓reduceIte]; omega
              · by_cases hxj : x = j
                · subst hxj
                  simp only [u₁, v₁, hxi, ↓reduceIte]; omega
                · simp only [u₁, v₁, hxi, hxj, ↓reduceIte]; exact hxb
            · rw [swap_sum_eq B u₀ hiB hjB hij huj_pos]; exact hsub.2.1
            · rw [inc_sum_eq B v₀ j hjB]; omega
          have hinc := hmax u₁ v₁ hsub₁
          rw [Finset.sum_add_distrib, swap_sum_eq B u₀ hiB hjB hij huj_pos,
              inc_sum_eq B v₀ j hjB] at hinc
          omega
        · push Not at hex_j
          have hCr_le : C r ≤ ∑ i ∈ B, v₀ i := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxb := hsub.1 x hx
            have hnv := hno_v hvb x hx
            by_cases hxr : v₀ x < r x
            · have hu0 : u₀ x = 0 := Nat.eq_zero_of_le_zero (hex_j x hx hxr)
              omega
            · omega
          omega
      · push Not at hex_i
        have heq : ∑ i ∈ B, (u₀ i + v₀ i) = C (fun i => l i + r i) :=
          Finset.sum_congr rfl fun i hi => by
            dsimp only
            have hxb := hsub.1 i hi
            have hnv := hno_v hvb i hi
            by_cases hul : u₀ i < l i
            · have := hex_i i hi hul; omega
            · omega
        omega
  rcases pad_up B l a ha (a - ∑ i ∈ B, u₀ i) u₀ (fun i hi => (hsub.1 i hi).1) (by have := hsub.2.1; omega) with
    ⟨u, hu_bnd, hu_sum⟩
  rcases pad_up B r b hb (b - ∑ i ∈ B, v₀ i) v₀ (fun i hi => (hsub.1 i hi).2.1) (by have := hsub.2.2; omega) with
    ⟨v, hv_bnd, hv_sum⟩
  have hmin_ge : M ≤ ∑ i ∈ B, min (u i + v i) (c i) := by
    refine le_trans hM_le (Finset.sum_le_sum fun i hi => ?_)
    have := hsub.1 i hi
    have := hu_bnd i hi
    have := hv_bnd i hi
    omega
  have hmin_eq : ∑ i ∈ B, min (u i + v i) (c i) = M :=
    le_antisymm (hweak u v (fun i hi => ⟨(hu_bnd i hi).2, (hv_bnd i hi).2⟩) hu_sum hv_sum) hmin_ge
  exact ⟨u, v, fun i hi => ⟨(hu_bnd i hi).2, (hv_bnd i hi).2⟩, hu_sum, hv_sum, hmin_eq⟩

private lemma sum_mod_buckets (U : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ Finset.range m, (U.filter (fun y => y % m = i)).card = U.card := by
  have hmaps : Set.MapsTo (fun y => y % m) ↑U ↑(Finset.range m) := by
    intro y _
    simp [Nat.mod_lt y hm]
  have h := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
  simpa using h

end Hpr18vSlotCostAux

open Hpr18vSlotCostAux in
theorem Conjectures.Goldbach.Hpr18vSlotCost : (by
  classical
  exact
    ∀ (W : Finset ℕ) (x m k t : ℕ) (c : ℕ → ℕ), x ∈ W → 0 < m → t ≤ k →
      let L := W.filter (fun y => y < x)
      let R := W.filter (fun y => x < y)
      t ≤ L.card → k-t ≤ R.card →
      let B := Finset.range m
      let n := fun (U : Finset ℕ) (i : ℕ) => (U.filter (fun y => y % m = i)).card
      let C := fun U => ∑ i ∈ B, min (c i - n {x} i) (n U i)
      let E := fun U => ∑ i ∈ B, Nat.dist (n U i) (c i)
      let M := min (min k (C (L ∪ R))) (min (t+C R) (k-t+C L))
      let ok := fun S : Finset ℕ => S ⊆ W ∧ x ∈ S ∧ S.card = k+1 ∧ (S ∩ L).card = t
      ∃ S, ok S ∧ E S + 2*M = E {x} + k ∧ ∀ T, ok T → E S ≤ E T) := by
  classical
  intro W x m k t c hxW hm htk L R htL hktR B n C E M ok
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro y hyL hyR
    have h1 := (Finset.mem_filter.mp hyL).2
    have h2 := (Finset.mem_filter.mp hyR).2
    omega
  have hxNotL : x ∉ L := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hxNotR : x ∉ R := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hn_union : ∀ U₁ U₂ : Finset ℕ, Disjoint U₁ U₂ → ∀ i, n (U₁ ∪ U₂) i = n U₁ i + n U₂ i := by
    intro U₁ U₂ hd i
    simp only [n, Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)
  have hn_LR : ∀ i, n (L ∪ R) i = n L i + n R i := hn_union L R hdisj_LR
  have hsumL : ∑ i ∈ B, n L i = L.card := sum_mod_buckets L m hm
  have hsumR : ∑ i ∈ B, n R i = R.card := sum_mod_buckets R m hm
  -- Energy formula for ANY T with ok T
  have hE_decomp : ∀ T, ok T →
      (∀ i ∈ B, n (T ∩ L) i ≤ n L i ∧ n (T ∩ R) i ≤ n R i) ∧
      (∑ i ∈ B, n (T ∩ L) i) = t ∧ (∑ i ∈ B, n (T ∩ R) i) = k - t ∧
      E T + 2 * (∑ i ∈ B, min (n (T ∩ L) i + n (T ∩ R) i) (c i - n {x} i)) = E {x} + k := by
    intro T ⟨hTW, hxT, hTcard, hTLcard⟩
    have hT_part : T = (T ∩ L ∪ T ∩ R) ∪ {x} := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      constructor
      · intro hyT
        have hyW : y ∈ W := hTW hyT
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hyT, Finset.mem_filter.mpr ⟨hyW, hlt⟩⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hyT, Finset.mem_filter.mpr ⟨hyW, hgt⟩⟩)
      · rintro ((⟨hyT, _⟩ | ⟨hyT, _⟩) | rfl)
        · exact hyT
        · exact hyT
        · exact hxT
    have hd1 : Disjoint (T ∩ L) (T ∩ R) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_LR
    have hd2 : Disjoint (T ∩ L ∪ T ∩ R) {x} := by
      rw [Finset.disjoint_singleton_right]
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hxNotL (Finset.mem_inter.mp h1).2
      · exact hxNotR (Finset.mem_inter.mp h2).2
    have hTRcard : (T ∩ R).card = k - t := by
      have hc := congrArg Finset.card hT_part
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          Finset.card_singleton, hTcard, hTLcard] at hc
      omega
    have hsum_TL : ∑ i ∈ B, n (T ∩ L) i = t := by
      rw [sum_mod_buckets (T ∩ L) m hm, hTLcard]
    have hsum_TR : ∑ i ∈ B, n (T ∩ R) i = k - t := by
      rw [sum_mod_buckets (T ∩ R) m hm, hTRcard]
    refine ⟨fun i _ => ⟨Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right),
        Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)⟩,
      hsum_TL, hsum_TR, ?_⟩
    have hnT : ∀ i, n T i = (n (T ∩ L) i + n (T ∩ R) i) + n {x} i := fun i => by
      conv_lhs => rw [hT_part]
      rw [hn_union _ _ hd2, hn_union _ _ hd1]
    have hsum_eq : ∑ i ∈ B, (Nat.dist (n T i) (c i) +
        2 * min (n (T ∩ L) i + n (T ∩ R) i) (c i - n {x} i)) =
        ∑ i ∈ B, (Nat.dist (n {x} i) (c i) + (n (T ∩ L) i + n (T ∩ R) i)) :=
      Finset.sum_congr rfl fun i _ => by rw [hnT i]; exact dist_shift_eq _ _ _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hsum_eq
    have htk_eq : t + (k - t) = k := by omega
    rw [hsum_TL, hsum_TR, htk_eq] at hsum_eq
    exact hsum_eq
  have hsplit := split_cap_max B (n L) (n R) (fun i => c i - n {x} i) t (k - t)
    (by rw [hsumL]; exact htL) (by rw [hsumR]; exact hktR)
  have hM_eq : min (min (t + (k - t)) (∑ i ∈ B, min (c i - n {x} i) (n L i + n R i)))
      (min (t + ∑ i ∈ B, min (c i - n {x} i) (n R i))
        ((k - t) + ∑ i ∈ B, min (c i - n {x} i) (n L i))) = M := by
    have htk_eq : t + (k - t) = k := by omega
    have hCLR : (∑ i ∈ B, min (c i - n {x} i) (n L i + n R i)) = C (L ∪ R) :=
      Finset.sum_congr rfl fun i _ => by rw [hn_LR i]
    simp only [M, C, htk_eq, hCLR]
  rcases hsplit with ⟨⟨u, v, huv_bnd, hu_sum, hv_sum, huv_min⟩, hweak⟩
  rw [hM_eq] at huv_min
  -- Lift u, v to subsets of L and R
  have hexSL : ∀ i : ℕ, ∃ A : Finset ℕ,
      i ∈ B → A ⊆ L.filter (fun y => y % m = i) ∧ A.card = u i := by
    intro i
    by_cases hi : i ∈ B
    · rcases Finset.exists_subset_card_eq (huv_bnd i hi).1 with ⟨A, hAsub, hAcard⟩
      exact ⟨A, fun _ => ⟨hAsub, hAcard⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  have hexSR : ∀ i : ℕ, ∃ A : Finset ℕ,
      i ∈ B → A ⊆ R.filter (fun y => y % m = i) ∧ A.card = v i := by
    intro i
    by_cases hi : i ∈ B
    · rcases Finset.exists_subset_card_eq (huv_bnd i hi).2 with ⟨A, hAsub, hAcard⟩
      exact ⟨A, fun _ => ⟨hAsub, hAcard⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose SL hSL using hexSL
  choose SR hSR using hexSR
  let S_L : Finset ℕ := B.biUnion SL
  let S_R : Finset ℕ := B.biUnion SR
  let S : Finset ℕ := insert x (S_L ∪ S_R)
  have hSL_disj : Set.PairwiseDisjoint (B : Set ℕ) SL := by
    intro i hi j hj hij
    change Disjoint (SL i) (SL j)
    rw [Finset.disjoint_left]
    intro y hyi hyj
    have h1 := (Finset.mem_filter.mp ((hSL i hi).1 hyi)).2
    have h2 := (Finset.mem_filter.mp ((hSL j hj).1 hyj)).2
    exact hij (h1.symm.trans h2)
  have hSR_disj : Set.PairwiseDisjoint (B : Set ℕ) SR := by
    intro i hi j hj hij
    change Disjoint (SR i) (SR j)
    rw [Finset.disjoint_left]
    intro y hyi hyj
    have h1 := (Finset.mem_filter.mp ((hSR i hi).1 hyi)).2
    have h2 := (Finset.mem_filter.mp ((hSR j hj).1 hyj)).2
    exact hij (h1.symm.trans h2)
  have hSL_sub : S_L ⊆ L := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨i, hiB, hyi⟩
    exact (Finset.mem_filter.mp ((hSL i hiB).1 hyi)).1
  have hSR_sub : S_R ⊆ R := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨i, hiB, hyi⟩
    exact (Finset.mem_filter.mp ((hSR i hiB).1 hyi)).1
  have hSL_card : S_L.card = t := by
    rw [Finset.card_biUnion hSL_disj]
    rw [Finset.sum_congr rfl fun i hi => (hSL i hi).2, hu_sum]
  have hSR_card : S_R.card = k - t := by
    rw [Finset.card_biUnion hSR_disj]
    rw [Finset.sum_congr rfl fun i hi => (hSR i hi).2, hv_sum]
  have hdisj_SLR : Disjoint S_L S_R := Disjoint.mono hSL_sub hSR_sub hdisj_LR
  have hxNot_SLR : x ∉ S_L ∪ S_R := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hxNotL (hSL_sub h1)
    · exact hxNotR (hSR_sub h2)
  have hS_ok : ok S := by
    refine ⟨?_, Finset.mem_insert_self x _, ?_, ?_⟩
    · refine Finset.insert_subset hxW (Finset.union_subset ?_ ?_)
      · exact Finset.Subset.trans hSL_sub (Finset.filter_subset _ _)
      · exact Finset.Subset.trans hSR_sub (Finset.filter_subset _ _)
    · rw [Finset.card_insert_of_notMem hxNot_SLR, Finset.card_union_of_disjoint hdisj_SLR,
          hSL_card, hSR_card]
      omega
    · have hinter : S ∩ L = S_L := by
        ext y
        simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hyL | hyR, hyL'⟩
          · exact absurd hyL' hxNotL
          · exact hyL
          · exact absurd hyL' (Finset.disjoint_right.mp hdisj_LR (hSR_sub hyR))
        · intro hy
          exact ⟨Or.inr (Or.inl hy), hSL_sub hy⟩
      rw [hinter, hSL_card]
  have hn_SL : ∀ i ∈ B, n S_L i = u i := by
    intro i hiB
    have hfilt : S_L.filter (fun y => y % m = i) = SL i := by
      ext y
      simp only [S_L, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨j, hjB, hyj⟩, hmod⟩
        have hmodj := (Finset.mem_filter.mp ((hSL j hjB).1 hyj)).2
        have hij : j = i := hmodj.symm.trans hmod
        subst hij; exact hyj
      · intro hyi
        exact ⟨⟨i, hiB, hyi⟩, (Finset.mem_filter.mp ((hSL i hiB).1 hyi)).2⟩
    simp only [n, hfilt, (hSL i hiB).2]
  have hn_SR : ∀ i ∈ B, n S_R i = v i := by
    intro i hiB
    have hfilt : S_R.filter (fun y => y % m = i) = SR i := by
      ext y
      simp only [S_R, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨j, hjB, hyj⟩, hmod⟩
        have hmodj := (Finset.mem_filter.mp ((hSR j hjB).1 hyj)).2
        have hij : j = i := hmodj.symm.trans hmod
        subst hij; exact hyj
      · intro hyi
        exact ⟨⟨i, hiB, hyi⟩, (Finset.mem_filter.mp ((hSR i hiB).1 hyi)).2⟩
    simp only [n, hfilt, (hSR i hiB).2]
  -- Evaluate for S
  have hS_inter_L : S ∩ L = S_L := by
    ext y
    simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hyL | hyR, hyL'⟩
      · exact absurd hyL' hxNotL
      · exact hyL
      · exact absurd hyL' (Finset.disjoint_right.mp hdisj_LR (hSR_sub hyR))
    · intro hy
      exact ⟨Or.inr (Or.inl hy), hSL_sub hy⟩
  have hS_inter_R : S ∩ R = S_R := by
    ext y
    simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hyL | hyR, hyR'⟩
      · exact absurd hyR' hxNotR
      · exact absurd hyR' (Finset.disjoint_left.mp hdisj_LR (hSL_sub hyL))
      · exact hyR
    · intro hy
      exact ⟨Or.inr (Or.inr hy), hSR_sub hy⟩
  have hES_eq : E S + 2 * M = E {x} + k := by
    have h1 := (hE_decomp S hS_ok).2.2.2
    have h2 : ∑ i ∈ B, min (n (S ∩ L) i + n (S ∩ R) i) (c i - n {x} i) = M := by
      rw [hS_inter_L, hS_inter_R, ← huv_min]
      exact Finset.sum_congr rfl fun i hi => by rw [hn_SL i hi, hn_SR i hi]
    rw [h2] at h1
    exact h1
  refine ⟨S, hS_ok, hES_eq, fun T hT => ?_⟩
  rcases hE_decomp T hT with ⟨hbnd, hsumL', hsumR', hET⟩
  have hle := hweak (n (T ∩ L)) (n (T ∩ R)) hbnd hsumL' hsumR'
  dsimp only at hle
  rw [hM_eq] at hle
  omega
