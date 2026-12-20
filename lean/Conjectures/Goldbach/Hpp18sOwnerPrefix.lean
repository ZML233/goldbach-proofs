import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

namespace Hpp18sOwnerPrefixAux

private lemma owner_threshold_proof (T X : Finset ℕ) (R : ℕ → Finset ℕ)
    (hRX : ∀ i ∈ T, R i ⊆ X) (_hXU : X = T.biUnion R)
    (f : ℕ → ℕ)
    (hf : ∀ x ∈ X, f x ∈ T ∧ x ∈ R (f x))
    (hfmin : ∀ g : ℕ → ℕ, (∀ x ∈ X, g x ∈ T ∧ x ∈ R (g x)) →
      (∑ i ∈ T, ((X.filter (fun x => f x = i)).card) ^ 2) ≤
      (∑ i ∈ T, ((X.filter (fun x => g x = i)).card) ^ 2))
    (t : ℕ) :
    ∃ S ⊆ T,
      (∀ i ∈ T, (X.filter (fun x => f x = i)).card < t → i ∈ S) ∧
      (∀ i ∈ S, (X.filter (fun x => f x = i)).card ≤ t) ∧
      ∀ x ∈ S.biUnion R, f x ∈ S := by
  classical
  let L : (ℕ → ℕ) → ℕ → ℕ := fun g i => (X.filter (fun x => g x = i)).card
  let Step : ℕ → ℕ → Prop := fun i j => i ∈ T ∧ j ∈ T ∧ ∃ x ∈ R i, f x = j
  let S : Finset ℕ := T.filter (fun j => ∃ i₀ ∈ T, L f i₀ < t ∧ Relation.ReflTransGen Step i₀ j)
  have hST : S ⊆ T := Finset.filter_subset _ T
  have hlight : ∀ i ∈ T, L f i < t → i ∈ S := fun i hiT hlt =>
    Finset.mem_filter.mpr ⟨hiT, i, hiT, hlt, Relation.ReflTransGen.refl⟩
  have hclosed : ∀ x ∈ S.biUnion R, f x ∈ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hiS, hxRi⟩
    rcases Finset.mem_filter.mp hiS with ⟨hiT, i₀, hi₀T, hlt, hreach⟩
    have hxX : x ∈ X := hRX i hiT hxRi
    have hfxT : f x ∈ T := (hf x hxX).1
    have hstep : Step i (f x) := ⟨hiT, hfxT, x, hxRi, rfl⟩
    exact Finset.mem_filter.mpr ⟨hfxT, i₀, hi₀T, hlt, Relation.ReflTransGen.tail hreach hstep⟩
  have hheavy : ∀ j ∈ S, L f j ≤ t := by
    intro j hjS
    by_contra hgt
    push Not at hgt
    rcases Finset.mem_filter.mp hjS with ⟨_, i₀, hi₀T, hlt, hreach⟩
    have hchain_of_rtg : ∀ {a b : ℕ}, a ∈ T → Relation.ReflTransGen Step a b →
        ∃ (k : ℕ) (v : ℕ → ℕ), v 0 = a ∧ v k = b ∧
          (∀ r ≤ k, v r ∈ T) ∧ (∀ r < k, ∃ x ∈ R (v r), f x = v (r + 1)) := by
      intro a b ha hrtg
      induction hrtg with
      | refl =>
        exact ⟨0, fun _ => a, rfl, rfl, fun _ _ => ha, fun _ h => by omega⟩
      | @tail b c _ hstep ih =>
        rcases ih with ⟨k, v, hv0, hvk, hvT, hvstep⟩
        refine ⟨k + 1, fun r => if r ≤ k then v r else c, by simp [hv0], by simp, ?_, ?_⟩
        · intro r hr
          by_cases hrk : r ≤ k
          · simp only [hrk, ↓reduceIte]; exact hvT r hrk
          · simp only [hrk, ↓reduceIte]; exact hstep.2.1
        · intro r hr
          by_cases hrk : r < k
          · have h1 : r ≤ k := le_of_lt hrk
            have h2 : r + 1 ≤ k := Nat.succ_le_of_lt hrk
            simp only [h1, h2, ↓reduceIte]
            exact hvstep r hrk
          · have hr_eq : r = k := by omega
            rw [hr_eq]
            have hnot : ¬ (k + 1 ≤ k) := by omega
            simp only [le_rfl, hnot, ↓reduceIte, hvk]
            exact hstep.2.2
    have hex : ∃ k : ℕ, ∃ v : ℕ → ℕ,
        (∀ r ≤ k, v r ∈ T) ∧ (∀ r < k, ∃ x ∈ R (v r), f x = v (r + 1)) ∧
        L f (v 0) < t ∧ t < L f (v k) := by
      rcases hchain_of_rtg hi₀T hreach with ⟨k, v, hv0, hvk, hvT, hvstep⟩
      exact ⟨k, v, hvT, hvstep, hv0 ▸ hlt, hvk ▸ hgt⟩
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨v, hvT, hvstep, hlt0, hgtk⟩
    change ∀ r ≤ k, v r ∈ T at hvT
    change ∀ r < k, ∃ x ∈ R (v r), f x = v (r + 1) at hvstep
    change t < L f (v k) at hgtk
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hgtk
      omega
    have hv_inj : ∀ a b, a ≤ k → b ≤ k → v a = v b → a = b := by
      intro a b ha hb heq
      by_contra hne
      have hshort : ∀ p q, p < q → q ≤ k → v p = v q → False := by
        intro p q hpq hqk hpq_eq
        let k' := k - (q - p)
        let v' : ℕ → ℕ := fun r => if r ≤ p then v r else v (r + (q - p))
        have hk'_lt : k' < k := by omega
        refine Nat.find_min hex hk'_lt ⟨v', ?_, ?_, ?_, ?_⟩
        · intro r hr
          by_cases hrp : r ≤ p
          · simp only [v', hrp, ↓reduceIte]; exact hvT r (by omega)
          · simp only [v', hrp, ↓reduceIte]; exact hvT (r + (q - p)) (by omega)
        · intro r hr
          by_cases hrp : r < p
          · have h1 : r ≤ p := le_of_lt hrp
            have h2 : r + 1 ≤ p := Nat.succ_le_of_lt hrp
            simp only [v', h1, h2, ↓reduceIte]
            exact hvstep r (by omega)
          · by_cases hreq : r = p
            · rw [hreq]
              have hnot : ¬ (p + 1 ≤ p) := by omega
              simp only [v', le_rfl, hnot, ↓reduceIte]
              have hidx : p + 1 + (q - p) = q + 1 := by omega
              rw [hidx, hpq_eq]
              exact hvstep q (by omega)
            · have hnot1 : ¬ (r ≤ p) := by omega
              have hnot2 : ¬ (r + 1 ≤ p) := by omega
              simp only [v', hnot1, hnot2, ↓reduceIte]
              have hidx : r + 1 + (q - p) = (r + (q - p)) + 1 := by omega
              rw [hidx]
              exact hvstep (r + (q - p)) (by omega)
        · simp only [v', Nat.zero_le, ↓reduceIte]; exact hlt0
        · by_cases hkp : k' ≤ p
          · have hqk' : q = k := by omega
            have hkp' : k' = p := by omega
            have hv'_eq : v' k' = v k := by
              simp only [v', hkp', le_rfl, ↓reduceIte, hpq_eq, hqk']
            rw [hv'_eq]
            exact hgtk
          · simp only [v', hkp, ↓reduceIte]
            have hidx : k' + (q - p) = k := by omega
            rw [hidx]
            exact hgtk
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hshort a b h1 hb heq
      · exact hshort b a h2 ha heq.symm
    let x : ℕ → ℕ := fun r => if hr : r < k then Classical.choose (hvstep r hr) else 0
    have hx_spec : ∀ r < k, x r ∈ R (v r) ∧ f (x r) = v (r + 1) := by
      intro r hr
      simpa only [x, hr, ↓reduceDIte] using Classical.choose_spec (hvstep r hr)
    have hx_inj : ∀ r₁ r₂, r₁ < k → r₂ < k → x r₁ = x r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ heq
      have hf1 := (hx_spec r₁ hr₁).2
      have hf2 := (hx_spec r₂ hr₂).2
      have hveq : v (r₁ + 1) = v (r₂ + 1) := by rw [← hf1, ← hf2, heq]
      have := hv_inj (r₁ + 1) (r₂ + 1) (by omega) (by omega) hveq
      omega
    let g : ℕ → ℕ := fun y => if h : ∃ r < k, x r = y then v (Classical.choose h) else f y
    have hg_at_x : ∀ r < k, g (x r) = v r := by
      intro r hr
      have hexr : ∃ r' < k, x r' = x r := ⟨r, hr, rfl⟩
      simp only [g, hexr, ↓reduceDIte]
      have hspec := Classical.choose_spec hexr
      have heq := hx_inj (Classical.choose hexr) r hspec.1 hr hspec.2
      rw [heq]
    have hg_other : ∀ y, (∀ r < k, x r ≠ y) → g y = f y := by
      intro y hy
      have hnot : ¬ ∃ r < k, x r = y := by
        rintro ⟨r, hr, heq⟩
        exact hy r hr heq
      simp only [g, hnot, ↓reduceDIte]
    have hok_g : ∀ y ∈ X, g y ∈ T ∧ y ∈ R (g y) := by
      intro y hyX
      by_cases hexr : ∃ r < k, x r = y
      · rcases hexr with ⟨r, hr, rfl⟩
        rw [hg_at_x r hr]
        exact ⟨hvT r (by omega), (hx_spec r hr).1⟩
      · push Not at hexr
        rw [hg_other y hexr]
        exact hf y hyX
    let Mx : Finset ℕ := (Finset.range k).image x
    have hMx_sub : Mx ⊆ X := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      have hrlt : r < k := Finset.mem_range.mp hr
      exact hRX (v r) (hvT r (by omega)) (hx_spec r hrlt).1
    have hload_split : ∀ (h : ℕ → ℕ) (i : ℕ),
        L h i = ((X \ Mx).filter (fun y => h y = i)).card + (Mx.filter (fun y => h y = i)).card := by
      intro h i
      have hunion : X.filter (fun y => h y = i) =
          (X \ Mx).filter (fun y => h y = i) ∪ Mx.filter (fun y => h y = i) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hyX, hval⟩
          by_cases hyM : y ∈ Mx
          · exact Or.inr ⟨hyM, hval⟩
          · exact Or.inl ⟨⟨hyX, hyM⟩, hval⟩
        · rintro (⟨⟨hyX, _⟩, hval⟩ | ⟨hyM, hval⟩)
          · exact ⟨hyX, hval⟩
          · exact ⟨hMx_sub hyM, hval⟩
      have hdisj : Disjoint ((X \ Mx).filter (fun y => h y = i)) (Mx.filter (fun y => h y = i)) := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      dsimp only [L]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hrest_eq : ∀ i, ((X \ Mx).filter (fun y => g y = i)).card = ((X \ Mx).filter (fun y => f y = i)).card := by
      intro i
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor <;> rintro ⟨⟨hyX, hyM⟩, hval⟩
      · have hnot : ∀ r < k, x r ≠ y := fun r hr heq =>
          hyM (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, heq⟩)
        rw [hg_other y hnot] at hval
        exact ⟨⟨hyX, hyM⟩, hval⟩
      · have hnot : ∀ r < k, x r ≠ y := fun r hr heq =>
          hyM (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, heq⟩)
        rw [hg_other y hnot]
        exact ⟨⟨hyX, hyM⟩, hval⟩
    have hMx_f : ∀ i, (Mx.filter (fun y => f y = i)).card = if ∃ r < k, v (r + 1) = i then 1 else 0 := by
      intro i
      by_cases hexr : ∃ r < k, v (r + 1) = i
      · rcases hexr with ⟨r, hr, hvr⟩
        simp only [show ∃ r < k, v (r + 1) = i from ⟨r, hr, hvr⟩, ↓reduceIte]
        have hsing : Mx.filter (fun y => f y = i) = {x r} := by
          ext y
          simp only [Mx, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨r', hr', rfl⟩, hfy⟩
            rw [(hx_spec r' hr').2] at hfy
            have heq := hv_inj (r' + 1) (r + 1) (by omega) (by omega) (hfy.trans hvr.symm)
            have hr_eq : r' = r := by omega
            rw [hr_eq]
          · rintro rfl
            exact ⟨⟨r, hr, rfl⟩, (hx_spec r hr).2.trans hvr⟩
        rw [hsing, Finset.card_singleton]
      · simp only [hexr, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hyM hfy
        rcases Finset.mem_image.mp hyM with ⟨r, hr, rfl⟩
        have hrlt : r < k := Finset.mem_range.mp hr
        rw [(hx_spec r hrlt).2] at hfy
        exact hexr ⟨r, hrlt, hfy⟩
    have hMx_g : ∀ i, (Mx.filter (fun y => g y = i)).card = if ∃ r < k, v r = i then 1 else 0 := by
      intro i
      by_cases hexr : ∃ r < k, v r = i
      · rcases hexr with ⟨r, hr, hvr⟩
        simp only [show ∃ r < k, v r = i from ⟨r, hr, hvr⟩, ↓reduceIte]
        have hsing : Mx.filter (fun y => g y = i) = {x r} := by
          ext y
          simp only [Mx, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨r', hr', rfl⟩, hgy⟩
            rw [hg_at_x r' hr'] at hgy
            have heq := hv_inj r' r (by omega) (by omega) (hgy.trans hvr.symm)
            rw [heq]
          · rintro rfl
            exact ⟨⟨r, hr, rfl⟩, (hg_at_x r hr).trans hvr⟩
        rw [hsing, Finset.card_singleton]
      · simp only [hexr, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hyM hgy
        rcases Finset.mem_image.mp hyM with ⟨r, hr, rfl⟩
        have hrlt : r < k := Finset.mem_range.mp hr
        rw [hg_at_x r hrlt] at hgy
        exact hexr ⟨r, hrlt, hgy⟩
    have hLg_0 : L g (v 0) = L f (v 0) + 1 := by
      rw [hload_split g (v 0), hload_split f (v 0), hrest_eq (v 0), hMx_g (v 0), hMx_f (v 0)]
      have h1 : ∃ r < k, v r = v 0 := ⟨0, by omega, rfl⟩
      have h2 : ¬ ∃ r < k, v (r + 1) = v 0 := by
        rintro ⟨r, hr, heq⟩
        have := hv_inj (r + 1) 0 (by omega) (by omega) heq
        omega
      simp only [h1, h2, ↓reduceIte]
    have hLg_k : L f (v k) = L g (v k) + 1 := by
      rw [hload_split g (v k), hload_split f (v k), hrest_eq (v k), hMx_g (v k), hMx_f (v k)]
      have h1 : ¬ ∃ r < k, v r = v k := by
        rintro ⟨r, hr, heq⟩
        have := hv_inj r k (by omega) le_rfl heq
        omega
      have h2 : ∃ r < k, v (r + 1) = v k := ⟨k - 1, by omega, by rw [Nat.sub_add_cancel hk_pos]⟩
      simp only [h1, h2, ↓reduceIte]
    have hLg_other : ∀ i, i ≠ v 0 → i ≠ v k → L g i = L f i := by
      intro i hi0 hik
      rw [hload_split g i, hload_split f i, hrest_eq i, hMx_g i, hMx_f i]
      have hiff : (∃ r < k, v r = i) ↔ (∃ r < k, v (r + 1) = i) := by
        constructor
        · rintro ⟨r, hr, hvr⟩
          have hrpos : 0 < r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0
            exact hi0 hvr.symm
          exact ⟨r - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hvr⟩
        · rintro ⟨r, hr, hvr⟩
          have hrlt : r + 1 < k := by
            by_contra hge
            have hreq : r + 1 = k := by omega
            rw [hreq] at hvr
            exact hik hvr.symm
          exact ⟨r + 1, hrlt, hvr⟩
      by_cases h : ∃ r < k, v r = i
      · have h' : ∃ r < k, v (r + 1) = i := hiff.mp h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ ∃ r < k, v (r + 1) = i := fun h'' => h (hiff.mpr h'')
        simp only [h, h', ↓reduceIte]
    have hv0_ne_vk : v 0 ≠ v k := fun h => by have := hv_inj 0 k (by omega) le_rfl h; omega
    have hv0T : v 0 ∈ T := hvT 0 (by omega)
    have hvkT : v k ∈ T := hvT k le_rfl
    have hvk_mem_erase : v k ∈ T.erase (v 0) := Finset.mem_erase.mpr ⟨hv0_ne_vk.symm, hvkT⟩
    have hEf_split :
        (∑ i ∈ T, (L f i) ^ 2) =
          (L f (v 0)) ^ 2 + (L f (v k)) ^ 2 + ∑ i ∈ (T.erase (v 0)).erase (v k), (L f i) ^ 2 := by
      rw [← Finset.add_sum_erase T (fun i => (L f i) ^ 2) hv0T,
          ← Finset.add_sum_erase (T.erase (v 0)) (fun i => (L f i) ^ 2) hvk_mem_erase]
      omega
    have hEg_split :
        (∑ i ∈ T, (L g i) ^ 2) =
          (L g (v 0)) ^ 2 + (L g (v k)) ^ 2 + ∑ i ∈ (T.erase (v 0)).erase (v k), (L g i) ^ 2 := by
      rw [← Finset.add_sum_erase T (fun i => (L g i) ^ 2) hv0T,
          ← Finset.add_sum_erase (T.erase (v 0)) (fun i => (L g i) ^ 2) hvk_mem_erase]
      omega
    have hrest_sum_eq :
        (∑ i ∈ (T.erase (v 0)).erase (v k), (L g i) ^ 2) =
          ∑ i ∈ (T.erase (v 0)).erase (v k), (L f i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ v k := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ v 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hLg_other i hi0 hik]
    have hmin_g : (∑ i ∈ T, (L f i) ^ 2) ≤ ∑ i ∈ T, (L g i) ^ 2 := hfmin g hok_g
    rw [hEf_split, hEg_split, hrest_sum_eq] at hmin_g
    have hsq_drop : (L g (v 0)) ^ 2 + (L g (v k)) ^ 2 < (L f (v 0)) ^ 2 + (L f (v k)) ^ 2 := by
      rw [hLg_0, hLg_k]
      have hdiff : L f (v 0) + 1 ≤ L g (v k) := by omega
      nlinarith
    omega
  exact ⟨S, hST, hlight, hheavy, hclosed⟩

/-! ### Prefix-sum & Capped-sum Equivalence Helpers -/

private lemma sum_load_eq_filter_mem (X U : Finset ℕ) (h : ℕ → ℕ) :
    (∑ i ∈ U, (X.filter (fun x => h x = i)).card) = (X.filter (fun x => h x ∈ U)).card := by
  classical
  have h1 : ∀ i ∈ U, (X.filter (fun x => h x = i)).card = ∑ x ∈ X, if h x = i then 1 else 0 := by
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ x ∈ X, (∑ i ∈ U, if h x = i then (1 : ℕ) else 0) = if h x ∈ U then 1 else 0 := by
    intro x _
    rw [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const]
  simp

private lemma sum_min_le_prefix (T S : Finset ℕ) (hST : S ⊆ T) (h : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ T, min t (h i)) ≤ (∑ i ∈ S, h i) + (T.card - S.card) * t := by
  classical
  have hcard : (T \ S).card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST
  have h1 : (∑ i ∈ T, min t (h i)) = (∑ i ∈ T \ S, min t (h i)) + (∑ i ∈ S, min t (h i)) :=
    (Finset.sum_sdiff hST).symm
  have h2 : (∑ i ∈ S, min t (h i)) ≤ ∑ i ∈ S, h i :=
    Finset.sum_le_sum fun i _ => min_le_right t (h i)
  have h3 : (∑ i ∈ T \ S, min t (h i)) ≤ (T \ S).card * t := by
    calc
      ∑ i ∈ T \ S, min t (h i) ≤ ∑ _i ∈ T \ S, t := Finset.sum_le_sum fun _ _ => min_le_left t _
      _ = (T \ S).card * t := by simp
  have hcd : (T \ S).card = T.card - S.card := by omega
  rw [hcd] at h3
  omega

private lemma exists_min_prefix_and_threshold (T : Finset ℕ) (h : ℕ → ℕ) (k : ℕ) (hk : k ≤ T.card) :
    ∃ C ⊆ T, C.card = k ∧
      (∀ B ⊆ T, B.card = k → (∑ i ∈ C, h i) ≤ ∑ i ∈ B, h i) ∧
      ∃ t : ℕ, (∑ i ∈ T, min t (h i)) = (∑ i ∈ C, h i) + (T.card - k) * t := by
  classical
  let P := T.powersetCard k
  have hPne : P.Nonempty := by
    rcases Finset.exists_subset_card_eq hk with ⟨W, hWT, hWc⟩
    exact ⟨W, Finset.mem_powersetCard.mpr ⟨hWT, hWc⟩⟩
  rcases Finset.exists_min_image P (fun B => ∑ i ∈ B, h i) hPne with ⟨C, hCP, hCmin⟩
  rcases Finset.mem_powersetCard.mp hCP with ⟨hCT, hCcard⟩
  have hCopt : ∀ B ⊆ T, B.card = k → (∑ i ∈ C, h i) ≤ ∑ i ∈ B, h i := fun B hBT hBc =>
    hCmin B (Finset.mem_powersetCard.mpr ⟨hBT, hBc⟩)
  refine ⟨C, hCT, hCcard, hCopt, ?_⟩
  -- Every i ∈ C has h i ≤ h j for every j ∈ T \ C (by swap optimality!)
  have hswap : ∀ i ∈ C, ∀ j ∈ T \ C, h i ≤ h j := by
    intro i hiC j hjTC
    rcases Finset.mem_sdiff.mp hjTC with ⟨hjT, hjnotC⟩
    let B := insert j (C.erase i)
    have hjnotE : j ∉ C.erase i := fun h => hjnotC (Finset.mem_of_mem_erase h)
    have hBT : B ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact hjT
      · exact hCT (Finset.mem_of_mem_erase hxE)
    have hBcard : B.card = k := by
      rw [Finset.card_insert_of_notMem hjnotE, Finset.card_erase_of_mem hiC, hCcard]
      have hpos : 0 < k := by
        rw [← hCcard]; exact Finset.card_pos.mpr ⟨i, hiC⟩
      omega
    have hle := hCopt B hBT hBcard
    have hsumC : (∑ x ∈ C, h x) = h i + ∑ x ∈ C.erase i, h x :=
      (Finset.add_sum_erase C h hiC).symm
    have hsumB : (∑ x ∈ B, h x) = h j + ∑ x ∈ C.erase i, h x :=
      Finset.sum_insert hjnotE
    omega
  by_cases hfull : (T \ C).Nonempty
  · rcases Finset.exists_min_image (T \ C) h hfull with ⟨j₀, hj₀TC, hj₀min⟩
    refine ⟨h j₀, ?_⟩
    rw [← Finset.sum_sdiff hCT]
    have h1 : (∑ i ∈ C, min (h j₀) (h i)) = ∑ i ∈ C, h i :=
      Finset.sum_congr rfl fun i hiC => min_eq_right (hswap i hiC j₀ hj₀TC)
    have h2 : (∑ j ∈ T \ C, min (h j₀) (h j)) = (T.card - k) * h j₀ := by
      have hconst : (∑ j ∈ T \ C, min (h j₀) (h j)) = ∑ _j ∈ T \ C, h j₀ :=
        Finset.sum_congr rfl fun j hj => min_eq_left (hj₀min j hj)
      rw [hconst, Finset.sum_const]
      have hcard : (T \ C).card + C.card = T.card := Finset.card_sdiff_add_card_eq_card hCT
      have : (T \ C).card = T.card - k := by omega
      simp [this]
    rw [h1, h2, add_comm]
  · rw [Finset.not_nonempty_iff_eq_empty] at hfull
    have hCeqT : C = T := Finset.Subset.antisymm hCT (Finset.sdiff_eq_empty_iff_subset.mp hfull)
    subst hCeqT
    refine ⟨C.sup h, ?_⟩
    have h1 : (∑ i ∈ C, min (C.sup h) (h i)) = ∑ i ∈ C, h i :=
      Finset.sum_congr rfl fun i hi => min_eq_right (Finset.le_sup hi)
    rw [h1, hCcard]
    simp

private lemma two_mul_sum_min_add_sq (a M : ℕ) (ha : a ≤ M) :
    2 * (∑ t ∈ Finset.range M, min (t + 1) a) + a ^ 2 = (2 * M + 1) * a := by
  induction M with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases haM : a ≤ M
    · have ihM := ih haM
      have hmin : min (M + 1) a = a := min_eq_right (by omega)
      rw [hmin]
      nlinarith
    · have ha_eq : a = M + 1 := by omega
      subst ha_eq
      have hsum : (∑ t ∈ Finset.range M, min (t + 1) (M + 1)) = ∑ t ∈ Finset.range M, (t + 1) :=
        Finset.sum_congr rfl fun t ht => min_eq_left (by have := Finset.mem_range.mp ht; omega)
      have hsum_tri : ∀ r : ℕ, 2 * (∑ t ∈ Finset.range r, (t + 1)) = r * (r + 1) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr => rw [Finset.sum_range_succ]; nlinarith
      rw [hsum, min_self]
      have := hsum_tri M
      nlinarith

private lemma owner_prefix_proof (T X : Finset ℕ) (R : ℕ → Finset ℕ)
    (hRX : ∀ i ∈ T, R i ⊆ X) (hXU : X = T.biUnion R)
    (f : ℕ → ℕ)
    (hf : ∀ x ∈ X, f x ∈ T ∧ x ∈ R (f x)) :
    ((∀ g : ℕ → ℕ, (∀ x ∈ X, g x ∈ T ∧ x ∈ R (g x)) →
        (∑ i ∈ T, ((X.filter (fun x => f x = i)).card) ^ 2) ≤
        (∑ i ∈ T, ((X.filter (fun x => g x = i)).card) ^ 2)) ↔
     (∀ k ≤ T.card, ∃ S ⊆ T, S.card = k ∧
        (∀ B ⊆ T, B.card = k →
          (∑ i ∈ S, (X.filter (fun x => f x = i)).card) ≤
          ∑ i ∈ B, (X.filter (fun x => f x = i)).card) ∧
        ∀ g : ℕ → ℕ, (∀ x ∈ X, g x ∈ T ∧ x ∈ R (g x)) →
          ∃ C ⊆ T, C.card = k ∧
            (∑ i ∈ C, (X.filter (fun x => g x = i)).card) ≤
            ∑ i ∈ S, (X.filter (fun x => f x = i)).card)) := by
  classical
  let L : (ℕ → ℕ) → ℕ → ℕ := fun h i => (X.filter (fun x => h x = i)).card
  constructor
  · intro hfmin k hk
    -- Capped-sum dominance for every threshold t and every ok g
    have hcap_dom : ∀ (g : ℕ → ℕ), (∀ x ∈ X, g x ∈ T ∧ x ∈ R (g x)) → ∀ t : ℕ,
        (∑ i ∈ T, min t (L g i)) ≤ ∑ i ∈ T, min t (L f i) := by
      intro g hg t
      rcases owner_threshold_proof T X R hRX hXU f hf hfmin t with ⟨U, hUT, hlight, hheavy, hclosed⟩
      have hUf_eq : (∑ i ∈ U, L f i) = (U.biUnion R).card := by
        rw [sum_load_eq_filter_mem]
        congr 1
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxX, hfxU⟩
          exact Finset.mem_biUnion.mpr ⟨f x, hfxU, (hf x hxX).2⟩
        · intro hxU
          rcases Finset.mem_biUnion.mp hxU with ⟨i, hiU, hxRi⟩
          exact ⟨hRX i (hUT hiU) hxRi, hclosed x hxU⟩
      have hUg_le : (∑ i ∈ U, L g i) ≤ (U.biUnion R).card := by
        rw [sum_load_eq_filter_mem]
        refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxX, hgxU⟩
        exact Finset.mem_biUnion.mpr ⟨g x, hgxU, (hg x hxX).2⟩
      have hf_split : (∑ i ∈ T, min t (L f i)) = (∑ i ∈ U, L f i) + (T \ U).card * t := by
        rw [← Finset.sum_sdiff hUT]
        have h1 : (∑ i ∈ U, min t (L f i)) = ∑ i ∈ U, L f i :=
          Finset.sum_congr rfl fun i hiU => min_eq_right (hheavy i hiU)
        have h2 : (∑ i ∈ T \ U, min t (L f i)) = (T \ U).card * t := by
          have hconst : (∑ i ∈ T \ U, min t (L f i)) = ∑ _i ∈ T \ U, t := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rcases Finset.mem_sdiff.mp hi with ⟨hiT, hinotU⟩
            have hge : t ≤ L f i := by
              by_contra hlt
              push Not at hlt
              exact hinotU (hlight i hiT hlt)
            exact min_eq_left hge
          rw [hconst, Finset.sum_const]
          simp
        rw [h1, h2, add_comm]
      have hg_split : (∑ i ∈ T, min t (L g i)) ≤ (∑ i ∈ U, L g i) + (T \ U).card * t := by
        rw [← Finset.sum_sdiff hUT]
        have h1 : (∑ i ∈ U, min t (L g i)) ≤ ∑ i ∈ U, L g i :=
          Finset.sum_le_sum fun i _ => min_le_right t (L g i)
        have h2 : (∑ i ∈ T \ U, min t (L g i)) ≤ (T \ U).card * t := by
          calc
            ∑ i ∈ T \ U, min t (L g i) ≤ ∑ _i ∈ T \ U, t := Finset.sum_le_sum fun _ _ => min_le_left t _
            _ = (T \ U).card * t := by simp
        omega
      omega
    rcases exists_min_prefix_and_threshold T (L f) k hk with ⟨S, hST, hScard, hSopt, _⟩
    refine ⟨S, hST, hScard, hSopt, ?_⟩
    intro g hg
    rcases exists_min_prefix_and_threshold T (L g) k hk with ⟨C, hCT, hCcard, _, t₀, ht₀⟩
    refine ⟨C, hCT, hCcard, ?_⟩
    have h1 := hcap_dom g hg t₀
    have h2 := sum_min_le_prefix T S hST (L f) t₀
    rw [hScard] at h2
    change (∑ i ∈ C, L g i) ≤ ∑ i ∈ S, L f i
    omega
  · intro hpref g hg
    -- Step 1: Capped-sum dominance for every threshold t
    have hcap_dom : ∀ t : ℕ, (∑ i ∈ T, min t (L g i)) ≤ ∑ i ∈ T, min t (L f i) := by
      intro t
      let B := T.filter (fun i => L f i < t)
      have hBT : B ⊆ T := Finset.filter_subset _ T
      have hBcard : B.card ≤ T.card := Finset.card_le_card hBT
      rcases hpref B.card hBcard with ⟨S, hST, hScard, hSopt, hSg⟩
      rcases hSg g hg with ⟨C, hCT, hCcard, hC_le_S⟩
      have hS_le_B : (∑ i ∈ S, L f i) ≤ ∑ i ∈ B, L f i := hSopt B hBT rfl
      have hf_eq : (∑ i ∈ T, min t (L f i)) = (∑ i ∈ B, L f i) + (T.card - B.card) * t := by
        rw [← Finset.sum_sdiff hBT]
        have h1 : (∑ i ∈ B, min t (L f i)) = ∑ i ∈ B, L f i :=
          Finset.sum_congr rfl fun i hiB => min_eq_right (le_of_lt (Finset.mem_filter.mp hiB).2)
        have h2 : (∑ i ∈ T \ B, min t (L f i)) = (T.card - B.card) * t := by
          have hconst : (∑ i ∈ T \ B, min t (L f i)) = ∑ _i ∈ T \ B, t := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rcases Finset.mem_sdiff.mp hi with ⟨hiT, hinotB⟩
            have hge : t ≤ L f i := by
              by_contra hlt
              push Not at hlt
              exact hinotB (Finset.mem_filter.mpr ⟨hiT, hlt⟩)
            exact min_eq_left hge
          rw [hconst, Finset.sum_const]
          have hcard : (T \ B).card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
          have : (T \ B).card = T.card - B.card := by omega
          simp [this]
        rw [h1, h2, add_comm]
      have hg_le := sum_min_le_prefix T C hCT (L g) t
      rw [hCcard] at hg_le
      change (∑ i ∈ C, L g i) ≤ ∑ i ∈ S, L f i at hC_le_S
      omega
    -- Step 2: Sum over t ∈ range X.card and compare energies!
    have hsum_load : ∀ h : ℕ → ℕ, (∀ x ∈ X, h x ∈ T ∧ x ∈ R (h x)) → (∑ i ∈ T, L h i) = X.card := by
      intro h hh
      rw [sum_load_eq_filter_mem]
      have hfilt : X.filter (fun x => h x ∈ T) = X := by
        rw [Finset.filter_eq_self]
        intro x hx
        exact (hh x hx).1
      rw [hfilt]
    have hident : ∀ h : ℕ → ℕ,
        2 * (∑ t ∈ Finset.range X.card, ∑ i ∈ T, min (t + 1) (L h i)) + (∑ i ∈ T, (L h i) ^ 2) =
          (2 * X.card + 1) * (∑ i ∈ T, L h i) := by
      intro h
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact two_mul_sum_min_add_sq (L h i) X.card (Finset.card_filter_le X _)
    have hif := hident f
    have hig := hident g
    rw [hsum_load f hf] at hif
    rw [hsum_load g hg] at hig
    have hsum_cap :
        (∑ t ∈ Finset.range X.card, ∑ i ∈ T, min (t + 1) (L g i)) ≤
        (∑ t ∈ Finset.range X.card, ∑ i ∈ T, min (t + 1) (L f i)) :=
      Finset.sum_le_sum fun t _ => hcap_dom (t + 1)
    change (∑ i ∈ T, (L f i) ^ 2) ≤ ∑ i ∈ T, (L g i) ^ 2
    omega

end Hpp18sOwnerPrefixAux

theorem Conjectures.Goldbach.Hpp18sOwnerPrefix : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (R : ℕ → Finset ℕ),
      (∀ i ∈ T, R i ⊆ X) → X = T.biUnion R →
      let ok := fun f : ℕ → ℕ => ∀ x ∈ X, f x ∈ T ∧ x ∈ R (f x)
      let L := fun (f : ℕ → ℕ) (i : ℕ) => (X.filter (fun x => f x = i)).card
      let E := fun f => ∑ i ∈ T, (L f i)^2

      ∀ f, ok f →
        ((∀ g, ok g → E f ≤ E g) ↔
          (∀ k ≤ T.card, ∃ S ⊆ T, S.card = k ∧
            (∀ B ⊆ T, B.card = k → (∑ i ∈ S, L f i) ≤ ∑ i ∈ B, L f i) ∧
            ∀ g, ok g → ∃ C ⊆ T, C.card = k ∧
              (∑ i ∈ C, L g i) ≤ ∑ i ∈ S, L f i))) := by
  classical
  intro T X R hRX hXU ok L E f hf
  exact Hpp18sOwnerPrefixAux.owner_prefix_proof T X R hRX hXU f hf
