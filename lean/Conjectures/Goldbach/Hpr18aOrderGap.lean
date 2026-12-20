import Mathlib

open scoped BigOperators
open Finset

private theorem order_comparePrefix (f : ℕ → ℚ) (u v : ℕ)
    (hpre : ∀ j < u, 0 ≤ f j) (hpost : ∀ j, u ≤ j → j < v → f j ≤ 0) :
    (∑ j ∈ range v, f j) ≤ ∑ j ∈ range u, f j := by
  by_cases h : v ≤ u
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun j hj _ => hpre j (mem_range.mp hj)
  · have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => -f j)
      (range_mono (le_of_not_ge h)) (fun j hj hu =>
        neg_nonneg.mpr (hpost j (le_of_not_gt fun h => hu (mem_range.mpr h)) (mem_range.mp hj)))
    simp only [sum_neg_distrib,neg_le_neg_iff] at hh
    exact hh

theorem Conjectures.Goldbach.Hpr18aOrderGap : (by
  classical
  exact
    ∀ (I : Finset ℕ) (m : ℕ → ℕ) (g : ℕ → ℕ → ℚ),
      (∀ i ∈ I, ∀ j < m i, 0 ≤ g i j) →
      (∀ i ∈ I, ∀ j k : ℕ, j ≤ k → k < m i → g i k ≤ g i j) →
      let ok := fun u : ℕ → ℕ => ∀ i ∈ I, u i ≤ m i
      let V := fun u : ℕ → ℕ => ∑ i ∈ I, ∑ j ∈ Finset.range (u i), g i j

      ∀ (c : ℕ → ℕ) (B : ℕ), (∀ i ∈ I, 0 < c i) →
      let C := fun u : ℕ → ℕ => ∑ i ∈ I, c i * u i
      B < C m →
      ∃ (u : ℕ → ℕ) (i : ℕ) (p : ℚ), i ∈ I ∧ ok u ∧ u i < m i ∧
        C u ≤ B ∧ B < C u + c i ∧ 0 ≤ p ∧ p * c i = g i (u i) ∧
        (∀ v, ok v → V v - p * C v ≤ V u - p * C u) ∧
        ∀ v, ok v → C v ≤ B →
          V v ≤ V u + g i (u i) * ((B - C u : ℕ) : ℚ) / c i) := by
  classical
  intro I m g hnon hmono
  dsimp only
  intro c B hpos hFull
  let ok := fun u : ℕ → ℕ => ∀ i ∈ I, u i ≤ m i
  let V := fun u : ℕ → ℕ => ∑ i ∈ I, ∑ j ∈ range (u i), g i j
  let C := fun u : ℕ → ℕ => ∑ i ∈ I, c i*u i
  let ratio := fun i j => g i j/(c i:ℚ)
  let ordered := fun u : ℕ → ℕ =>
    ∀ i ∈ I, ∀ j < u i, ∀ k ∈ I, u k< m k → ratio k (u k) ≤ ratio i j
  have hCostPos (i : ℕ) (hi : i ∈ I) : 0 < (c i:ℚ) := by exact_mod_cast hpos i hi
  have hratio (i : ℕ) (hi : i ∈ I) (j k : ℕ) (hjk : j≤k) (hk : k< m i) :
      ratio i k ≤ ratio i j := div_le_div_of_nonneg_right (hmono i hi j k hjk hk) (hCostPos i hi).le
  have hgreedy (b : ℕ) : ∀ u : ℕ → ℕ, B-C u=b → ok u → C u≤B → ordered u →
      ∃ (w : ℕ → ℕ) (i : ℕ), i∈I ∧ ok w ∧ w i< m i ∧
        C w≤B ∧ B< C w+c i ∧ ordered w ∧
          ∀ k∈I,w k< m k → ratio k (w k) ≤ ratio i (w i) := by
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      intro u hb hu huC hOrd
      let A := I.filter (fun i => u i< m i)
      have hA : A.Nonempty := by
        by_contra hn
        have he : A=∅ := not_nonempty_iff_eq_empty.mp hn
        have hUC : C u=C m := by
          apply sum_congr rfl
          intro j hj
          have hh : u j=m j := by
            apply le_antisymm (hu j hj)
            apply le_of_not_gt
            intro h
            have hj' : j∈A := mem_filter.mpr ⟨hj,h⟩
            simpa [he] using hj'
          rw [hh]
        change B< C m at hFull
        omega
      obtain ⟨i,hi,hmax⟩ := exists_max_image A (fun i => ratio i (u i)) hA
      obtain ⟨hiI,hiu⟩ := mem_filter.mp hi
      by_cases hstop : B< C u+c i
      · exact ⟨u,i,hiI,hu,hiu,huC,hstop,hOrd,
          fun k hk hl => hmax k (mem_filter.mpr ⟨hk,hl⟩)⟩
      · let W := Function.update u i (u i+1)
        have hWi : W i=u i+1 := by simp [W]
        have hWo (k : ℕ) (hk : k ≠ i) : W k=u k := by simp [W,Function.update_of_ne hk]
        have hWge (k : ℕ) : u k ≤ W k := by
          by_cases hk : k=i
          · subst k; simp [hWi]
          · simp [hWo k hk]
        have hWok : ok W := by
          intro k hk
          by_cases h : k=i
          · subst k; rw [hWi]; omega
          · rw [hWo k h]; exact hu k hk
        have hWC : C W=C u+c i := by
          have hW := sum_erase_add I (fun k => c k*W k) hiI
          have hU := sum_erase_add I (fun k => c k*u k) hiI
          change (∑ k ∈ I.erase i,c k*W k)+c i*W i=C W at hW
          change (∑ k ∈ I.erase i,c k*u k)+c i*u i=C u at hU
          have hsum : (∑ k ∈ I.erase i,c k*W k) = ∑ k ∈ I.erase i,c k*u k :=
            sum_congr rfl fun k hk => by rw [hWo k (mem_erase.mp hk).1]
          rw [hsum,hWi,Nat.mul_succ] at hW
          omega
        have hWOrd : ordered W := by
          intro k hk j hj a ha haW
          have hau : u a< m a := (hWge a).trans_lt haW
          have hbelow := hratio a ha (u a) (W a) (hWge a) haW
          by_cases hj' : j<u k
          · exact hbelow.trans (hOrd k hk j hj' a ha hau)
          · have hki : k=i := by
              by_contra h
              exact hj' (hWo k h ▸ hj)
            subst k
            rw [hWi] at hj
            have hji : j=u i := by omega
            rw [hji]
            exact hbelow.trans (hmax a (mem_filter.mpr ⟨ha,hau⟩))
        have hWB : C W≤B := by omega
        have hsmall : B-C W<b := by have hp := hpos i hiI; omega
        exact ih _ hsmall W rfl hWok hWB hWOrd
  let zeroU : ℕ → ℕ := fun _ => 0
  have h0 : C zeroU = 0 := by simp [C,zeroU]
  obtain ⟨u,i,hi,hu,hiu,hC,hGap,hOrd,hMax⟩ := hgreedy (B-C zeroU) zeroU rfl
    (fun _ _ => Nat.zero_le _) (by rw [h0]; exact Nat.zero_le _) (by simp [ordered,zeroU])
  let p := ratio i (u i)
  have hp : 0 ≤ p := div_nonneg (hnon i hi _ hiu) (hCostPos i hi).le
  have hpEq : p*(c i:ℚ)=g i (u i) := div_mul_cancel₀ _ (ne_of_gt (hCostPos i hi))
  have hvalue (w : ℕ → ℕ) : V w-p*(C w:ℚ) =
      ∑ i ∈ I, ∑ j ∈ range (w i),(g i j-p*(c i:ℚ)) := by
    dsimp only [V,C]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  have hOpt (v : ℕ → ℕ) (hv : ok v) : V v-p*(C v:ℚ) ≤ V u-p*(C u:ℚ) := by
    rw [hvalue,hvalue]
    apply sum_le_sum
    intro k hk
    apply order_comparePrefix
    · intro j hj
      exact sub_nonneg.mpr ((le_div_iff₀ (hCostPos k hk)).mp (hOrd k hk j hj i hi hiu))
    · intro j hj hjv
      have hjm : j< m k := hjv.trans_le (hv k hk)
      have huk : u k< m k := hj.trans_lt hjm
      exact sub_nonpos.mpr ((div_le_iff₀ (hCostPos k hk)).mp
        ((hratio k hk (u k) j hj hjm).trans (hMax k hk huk)))
  refine ⟨u,i,p,hi,hu,hiu,hC,hGap,hp,hpEq,hOpt,?_⟩
  intro v hv hB
  have hrat : (C v:ℚ) ≤ B := by exact_mod_cast hB
  have hmul := mul_le_mul_of_nonneg_left hrat hp
  have hlin : V v ≤ V u+p*((B:ℚ)-(C u:ℚ)) := by linarith only [hOpt v hv,hmul]
  have hEq : g i (u i)*((B-C u:ℕ):ℚ)/(c i:ℚ) = p*((B:ℚ)-(C u:ℚ)) := by
    rw [Nat.cast_sub hC,← hpEq]
    field_simp [ne_of_gt (hCostPos i hi)]
  rw [hEq]
  exact hlin
