import Mathlib

namespace Hpz81mOrbitAux

private def pref (σ : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ t ∈ Finset.range r, σ t

private def minVal (σ : ℕ → ℤ) (m : ℕ) : ℤ :=
  (Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (pref σ)

private lemma min_exists (σ : ℕ → ℤ) (m : ℕ) :
    ((Finset.range (m + 1)).filter fun r => pref σ r = minVal σ m).Nonempty := by
  rcases Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (pref σ) with
    ⟨r, hr, heq⟩
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, heq.symm⟩⟩

private def pickIdx (σ : ℕ → ℤ) (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun r => pref σ r = minVal σ m).max' (min_exists σ m)

private def recoverIdx (σ' : ℕ → ℤ) (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun r => pref σ' r = minVal σ' m).min' (min_exists σ' m) - 1

private lemma pref_bijection (σ : ℕ → ℤ) (m : ℕ)
    (hpm : ∀ t < m, σ t = 1 ∨ σ t = -1) (hsum1 : pref σ m = 1) :
    let idx := pickIdx σ m
    let σ' := fun t => if t = idx then -σ t else σ t
    idx < m ∧ σ idx = 1 ∧ recoverIdx σ' m = idx := by
  set idx := pickIdx σ m
  set σ' : ℕ → ℤ := fun t => if t = idx then -σ t else σ t
  set M := minVal σ m
  have hmin_le : ∀ r ≤ m, M ≤ pref σ r := fun r hr =>
    Finset.inf'_le (pref σ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  have hidx_mem : idx ∈ (Finset.range (m + 1)).filter fun r => pref σ r = M :=
    Finset.max'_mem _ (min_exists σ m)
  have hidx_le : idx ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hidx_mem).1)
  have hpref_idx : pref σ idx = M := (Finset.mem_filter.mp hidx_mem).2
  have hM_le0 : M ≤ 0 := by
    have h0 := hmin_le 0 (Nat.zero_le m)
    simpa [pref] using h0
  have hidx_lt : idx < m := by
    by_contra hge
    have heq : idx = m := by omega
    rw [heq] at hpref_idx
    omega
  have hgt_idx : ∀ r, idx < r → r ≤ m → M + 1 ≤ pref σ r := by
    intro r hlt hle
    have hge := hmin_le r hle
    have hne : pref σ r ≠ M := by
      intro heq
      have hr_mem : r ∈ (Finset.range (m + 1)).filter fun r => pref σ r = M :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), heq⟩
      have hle_max : r ≤ idx := Finset.le_max' _ r hr_mem
      omega
    omega
  have hσ_idx : σ idx = 1 := by
    have h1 : pref σ (idx + 1) = pref σ idx + σ idx := Finset.sum_range_succ σ idx
    have h2 : M + 1 ≤ pref σ (idx + 1) := hgt_idx (idx + 1) (Nat.lt_succ_self idx) (by omega)
    rcases hpm idx hidx_lt with h | h <;> omega
  have hpref'_le : ∀ r ≤ idx, pref σ' r = pref σ r := by
    intro r hr
    refine Finset.sum_congr rfl fun t ht => ?_
    have htr : t < r := Finset.mem_range.mp ht
    have hne : t ≠ idx := by omega
    simp [σ', hne]
  have hpref'_gt : ∀ r, idx < r → pref σ' r = pref σ r - 2 := by
    intro r hlt
    have hmem : idx ∈ Finset.range r := Finset.mem_range.mpr hlt
    have h1 := Finset.add_sum_erase (Finset.range r) σ' hmem
    have h2 := Finset.add_sum_erase (Finset.range r) σ hmem
    have hrest : ∑ t ∈ (Finset.range r).erase idx, σ' t =
        ∑ t ∈ (Finset.range r).erase idx, σ t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t ≠ idx := (Finset.mem_erase.mp ht).1
      simp [σ', hne]
    have hσ'idx : σ' idx = -1 := by simp [σ', hσ_idx]
    dsimp only [pref]
    omega
  have hmin'_eq : minVal σ' m = M - 1 := by
    apply le_antisymm
    · have h1 : minVal σ' m ≤ pref σ' (idx + 1) :=
        Finset.inf'_le (pref σ') (Finset.mem_range.mpr (by omega))
      have h2 := hpref'_gt (idx + 1) (Nat.lt_succ_self idx)
      have h3 : pref σ (idx + 1) = M + 1 := by
        rw [show pref σ (idx + 1) = pref σ idx + σ idx from Finset.sum_range_succ σ idx]
        omega
      omega
    · refine Finset.le_inf' _ _ fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hcmp : r ≤ idx
      · rw [hpref'_le r hcmp]
        have := hmin_le r hrm
        omega
      · rw [hpref'_gt r (by omega)]
        have := hgt_idx r (by omega) hrm
        omega
  have hmin'_idx : ((Finset.range (m + 1)).filter fun r => pref σ' r = minVal σ' m).min'
      (min_exists σ' m) = idx + 1 := by
    apply le_antisymm
    · refine Finset.min'_le _ (idx + 1) ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [hmin'_eq, hpref'_gt (idx + 1) (Nat.lt_succ_self idx),
        show pref σ (idx + 1) = pref σ idx + σ idx from Finset.sum_range_succ σ idx]
      omega
    · refine Finset.le_min' _ _ _ fun r hr => ?_
      rcases Finset.mem_filter.mp hr with ⟨hrR, hrEq⟩
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrR)
      by_contra hlt
      have hle : r ≤ idx := by omega
      rw [hpref'_le r hle, hmin'_eq] at hrEq
      have := hmin_le r hrm
      omega
  refine ⟨hidx_lt, hσ_idx, ?_⟩
  dsimp only [recoverIdx]
  rw [hmin'_idx]
  omega

private def adj (p q x y : ℤ) : Prop :=
  x ≠ y ∧ (x + y = p ∨ x + y = q)

private lemma adj_symm {p q x y : ℤ} (h : adj p q x y) : adj p q y x := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h1 | h2
  · left; omega
  · right; omega

private def step (p q : ℤ) (V : Finset ℤ) (x y : ℤ) : Prop :=
  x ∈ V ∧ y ∈ V ∧ adj p q x y

private def reach (p q : ℤ) (V : Finset ℤ) : ℤ → ℤ → Prop :=
  Relation.ReflTransGen (step p q V)

private lemma reach_symm {p q : ℤ} {V : Finset ℤ} {x y : ℤ}
    (h : reach p q V x y) : reach p q V y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    exact Relation.ReflTransGen.head ⟨hst.2.1, hst.1, adj_symm hst.2.2⟩ ih

private lemma reach_g {p q : ℤ} {U V : Finset ℤ} {g : ℤ → ℕ}
    (hg : ∀ x ∈ U, ∀ y ∈ U, (x + y = p ∨ x + y = q) → g x = g y)
    (hVU : V ⊆ U) {x y : ℤ} (h : reach p q V x y) : g x = g y := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    exact ih.trans (hg _ (hVU hst.1) _ (hVU hst.2.1) hst.2.2.2)

private noncomputable def comp (p q : ℤ) (V : Finset ℤ) (x : ℤ) : Finset ℤ := by
  classical
  exact V.filter (fun y => reach p q V x y)

private noncomputable def comps (p q : ℤ) (V : Finset ℤ) : Finset (Finset ℤ) := by
  classical
  exact V.image (comp p q V)

private noncomputable def oddComps (p q : ℤ) (V : Finset ℤ) : Finset (Finset ℤ) := by
  classical
  exact (comps p q V).filter (fun C => C.card % 2 = 1)

private lemma comp_eq_of_reach {p q : ℤ} {V : Finset ℤ} {x y : ℤ}
    (hxy : reach p q V x y) : comp p q V x = comp p q V y := by
  classical
  ext z
  simp only [comp, Finset.mem_filter]
  constructor
  · intro ⟨hz, hxz⟩
    exact ⟨hz, Relation.ReflTransGen.trans (reach_symm hxy) hxz⟩
  · intro ⟨hz, hyz⟩
    exact ⟨hz, Relation.ReflTransGen.trans hxy hyz⟩

private lemma comps_sub {p q : ℤ} {V C : Finset ℤ} (hC : C ∈ comps p q V) : C ⊆ V := by
  classical
  rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
  exact Finset.filter_subset _ _

private lemma comps_nonempty {p q : ℤ} {V C : Finset ℤ} (hC : C ∈ comps p q V) : C.Nonempty := by
  classical
  rcases Finset.mem_image.mp hC with ⟨x, hxV, rfl⟩
  exact ⟨x, Finset.mem_filter.mpr ⟨hxV, Relation.ReflTransGen.refl⟩⟩

private lemma comps_closed {p q : ℤ} {V C : Finset ℤ} (hC : C ∈ comps p q V)
    {x y : ℤ} (hxC : x ∈ C) (hyV : y ∈ V) (hadj : adj p q x y) : y ∈ C := by
  classical
  rcases Finset.mem_image.mp hC with ⟨r, _, rfl⟩
  rcases Finset.mem_filter.mp hxC with ⟨hxV, hrx⟩
  exact Finset.mem_filter.mpr ⟨hyV, Relation.ReflTransGen.tail hrx ⟨hxV, hyV, hadj⟩⟩

private lemma comps_disj {p q : ℤ} {V C1 C2 : Finset ℤ}
    (hC1 : C1 ∈ comps p q V) (hC2 : C2 ∈ comps p q V) (hne : C1 ≠ C2) : Disjoint C1 C2 := by
  classical
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases Finset.mem_image.mp hC1 with ⟨x1, _, rfl⟩
  rcases Finset.mem_image.mp hC2 with ⟨x2, _, rfl⟩
  have hr1 : reach p q V x1 z := (Finset.mem_filter.mp hz1).2
  have hr2 : reach p q V x2 z := (Finset.mem_filter.mp hz2).2
  have hr12 : reach p q V x1 x2 := Relation.ReflTransGen.trans hr1 (reach_symm hr2)
  exact hne (comp_eq_of_reach hr12)

private lemma comps_biUnion (p q : ℤ) (V : Finset ℤ) : (comps p q V).biUnion id = V := by
  classical
  ext x
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨C, hC, hxC⟩
    exact comps_sub hC hxC
  · intro hxV
    exact ⟨comp p q V x, Finset.mem_image.mpr ⟨x, hxV, rfl⟩,
      Finset.mem_filter.mpr ⟨hxV, Relation.ReflTransGen.refl⟩⟩

private lemma comp_balance {p q : ℤ} {X Y : Finset ℤ}
    (hXind : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ p ∧ x + y ≠ q)
    (hYind : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x + y ≠ p ∧ x + y ≠ q)
    {C : Finset ℤ} (hC : C ∈ comps p q ((X \ Y) ∪ (Y \ X))) :
    ((C ∩ (Y \ X)).card : ℤ) - ((C ∩ (X \ Y)).card : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  set V := (X \ Y) ∪ (Y \ X)
  set A := C ∩ (X \ Y)
  set B := C ∩ (Y \ X)
  have hCV : C ⊆ V := comps_sub hC
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzA).2).2
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzB).2).1
  have hAB_union : A ∪ B = C := by
    ext z
    simp only [A, B, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hzC
      rcases Finset.mem_union.mp (hCV hzC) with h1 | h2
      · left; exact ⟨hzC, h1⟩
      · right; exact ⟨hzC, h2⟩
  have hcardC : A.card + B.card = C.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hno_A : ∀ x ∈ A, ∀ y ∈ A, ¬ adj p q x y := by
    intro x hx y hy ⟨hne, hsum⟩
    have h := hXind x (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1
      y (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1 hne
    rcases hsum with h1 | h2
    · exact h.1 h1
    · exact h.2 h2
  have hno_B : ∀ x ∈ B, ∀ y ∈ B, ¬ adj p q x y := by
    intro x hx y hy ⟨hne, hsum⟩
    have h := hYind x (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1
      y (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1 hne
    rcases hsum with h1 | h2
    · exact h.1 h1
    · exact h.2 h2
  let E : Finset ℤ → Finset (ℤ × ℤ) := fun S =>
    (A ×ˢ B).filter fun e => e.1 ∈ S ∧ e.2 ∈ S ∧ adj p q e.1 e.2
  have hE_ge : C.card - 1 ≤ (E C).card := by
    have hgrow : ∀ m : ℕ, ∀ S : Finset ℤ,
        S ⊆ C → S.Nonempty → (C \ S).card = m → S.card - 1 ≤ (E S).card →
        C.card - 1 ≤ (E C).card := by
      intro m
      induction m with
      | zero =>
        intro S hSC _ hrem hES
        have hSC_eq : S = C := Finset.Subset.antisymm hSC
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hrem))
        rwa [hSC_eq] at hES
      | succ m ih =>
        intro S hSC hSne hrem hES
        have hdiff_ne : (C \ S).Nonempty := Finset.card_pos.mp (by omega)
        rcases hSne with ⟨u, huS⟩
        rcases hdiff_ne with ⟨v, hvdiff⟩
        have hvC : v ∈ C := (Finset.mem_sdiff.mp hvdiff).1
        have hvnotS : v ∉ S := (Finset.mem_sdiff.mp hvdiff).2
        rcases Finset.mem_image.mp hC with ⟨r, _, hCr⟩
        have hur : reach p q V r u := by
          have huC : u ∈ C := hSC huS
          rw [← hCr] at huC
          exact (Finset.mem_filter.mp huC).2
        have hvr : reach p q V r v := by
          rw [← hCr] at hvC
          exact (Finset.mem_filter.mp hvC).2
        have huv : reach p q V u v := Relation.ReflTransGen.trans (reach_symm hur) hvr
        have hcross : ∃ x ∈ S, ∃ y ∈ C \ S, adj p q x y := by
          have hwalk : ∀ a b, reach p q V a b → a ∈ S → b ∈ C → b ∉ S →
              ∃ x ∈ S, ∃ y ∈ C \ S, adj p q x y := by
            intro a b hab
            induction hab with
            | refl => intro haS _ hanotS; exact absurd haS hanotS
            | @tail b1 b2 _ hst ihw =>
              intro haS hb2C hb2notS
              have hb1C : b1 ∈ C := comps_closed hC hb2C hst.1 (adj_symm hst.2.2)
              by_cases hb1S : b1 ∈ S
              · exact ⟨b1, hb1S, b2, Finset.mem_sdiff.mpr ⟨hb2C, hb2notS⟩, hst.2.2⟩
              · exact ihw haS hb1C hb1S
          exact hwalk u v huv huS hvC hvnotS
        rcases hcross with ⟨x, hxS, y, hydiff, hxy⟩
        have hyC : y ∈ C := (Finset.mem_sdiff.mp hydiff).1
        have hynotS : y ∉ S := (Finset.mem_sdiff.mp hydiff).2
        set S' := insert y S
        have hS'C : S' ⊆ C := Finset.insert_subset_iff.mpr ⟨hyC, hSC⟩
        have hS'card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hynotS
        have hrem' : (C \ S').card = m := by
          have h1 := Finset.card_sdiff_add_card_eq_card hSC
          have h2 := Finset.card_sdiff_add_card_eq_card hS'C
          omega
        have hES_sub : E S ⊆ E S' := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heAB, h1, h2, hadj⟩
          exact Finset.mem_filter.mpr ⟨heAB, Finset.mem_insert_of_mem h1,
            Finset.mem_insert_of_mem h2, hadj⟩
        have hnew_edge : ∃ e ∈ E S', e ∉ E S := by
          have hxC : x ∈ C := hSC hxS
          rcases Finset.mem_union.mp (hAB_union.symm ▸ hxC) with hxA | hxB
          · have hyB : y ∈ B := by
              rcases Finset.mem_union.mp (hAB_union.symm ▸ hyC) with hyA | hyB
              · exact absurd hxy (hno_A x hxA y hyA)
              · exact hyB
            refine ⟨(x, y), ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyB⟩,
                Finset.mem_insert_of_mem hxS, Finset.mem_insert_self y S, hxy⟩
            · intro hmem
              exact hynotS (Finset.mem_filter.mp hmem).2.2.1
          · have hyA : y ∈ A := by
              rcases Finset.mem_union.mp (hAB_union.symm ▸ hyC) with hyA | hyB
              · exact hyA
              · exact absurd hxy (hno_B x hxB y hyB)
            refine ⟨(y, x), ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyA, hxB⟩,
                Finset.mem_insert_self y S, Finset.mem_insert_of_mem hxS, adj_symm hxy⟩
            · intro hmem
              exact hynotS (Finset.mem_filter.mp hmem).2.1
        rcases hnew_edge with ⟨e0, he0S', he0notS⟩
        have hES'_gt : (E S).card < (E S').card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hES_sub, ?_⟩)
          intro heq
          exact he0notS (heq ▸ he0S')
        have hS_pos : 1 ≤ S.card := Finset.Nonempty.card_pos ⟨x, hxS⟩
        exact ih S' hS'C ⟨y, Finset.mem_insert_self y S⟩ hrem' (by omega)
    rcases comps_nonempty hC with ⟨v0, hv0C⟩
    exact hgrow (C \ {v0}).card {v0} (Finset.singleton_subset_iff.mpr hv0C)
      ⟨v0, Finset.mem_singleton_self v0⟩ rfl (by simp)
  have hE_le_A : (E C).card ≤ 2 * A.card := by
    have hsub : E C ⊆ A.biUnion (fun a => ({p - a, q - a} : Finset ℤ).image (fun b => (a, b))) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heAB, _, _, ⟨_, hsum⟩⟩
      rcases Finset.mem_product.mp heAB with ⟨haA, _⟩
      refine Finset.mem_biUnion.mpr ⟨e.1, haA, Finset.mem_image.mpr ⟨e.2, ?_, rfl⟩⟩
      rcases hsum with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (by omega))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
    calc (E C).card
        ≤ (A.biUnion (fun a => ({p - a, q - a} : Finset ℤ).image (fun b => (a, b)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ A, (({p - a, q - a} : Finset ℤ).image (fun b => (a, b))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum fun a _ =>
          le_trans Finset.card_image_le Finset.card_le_two
      _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_le_B : (E C).card ≤ 2 * B.card := by
    have hsub : E C ⊆ B.biUnion (fun b => ({p - b, q - b} : Finset ℤ).image (fun a => (a, b))) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heAB, _, _, ⟨_, hsum⟩⟩
      rcases Finset.mem_product.mp heAB with ⟨_, hbB⟩
      refine Finset.mem_biUnion.mpr ⟨e.2, hbB, Finset.mem_image.mpr ⟨e.1, ?_, rfl⟩⟩
      rcases hsum with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (by omega))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
    calc (E C).card
        ≤ (B.biUnion (fun b => ({p - b, q - b} : Finset ℤ).image (fun a => (a, b)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ B, (({p - b, q - b} : Finset ℤ).image (fun a => (a, b))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum fun b _ =>
          le_trans Finset.card_image_le Finset.card_le_two
      _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private def sdiffU (X Y : Finset ℤ) : Finset ℤ :=
  (X \ Y) ∪ (Y \ X)

private noncomputable def signSeq (p q : ℤ) (X Y : Finset ℤ) (t : ℕ) : ℤ := by
  classical
  let lst := (oddComps p q (sdiffU X Y)).toList
  exact if ht : t < lst.length then
    let C := lst[t]'ht
    ((C ∩ (Y \ X)).card : ℤ) - ((C ∩ (X \ Y)).card : ℤ)
  else 0

private noncomputable def chosenComp (p q : ℤ) (X Y : Finset ℤ) : Finset ℤ := by
  classical
  let lst := (oddComps p q (sdiffU X Y)).toList
  let idx := pickIdx (signSeq p q X Y) lst.length
  exact if h : idx < lst.length then lst[idx]'h else ∅

private noncomputable def swapPair (p q : ℤ) (XY : Finset ℤ × Finset ℤ) : Finset ℤ × Finset ℤ :=
  let X := XY.1
  let Y := XY.2
  let C := chosenComp p q X Y
  ((X \ C) ∪ (C ∩ Y), (Y \ C) ∪ (C ∩ X))

private lemma signSeq_props {p q : ℤ} {k : ℕ} {X Y : Finset ℤ}
    (hXcard : X.card = k) (hYcard : Y.card = k + 1)
    (hXind : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ p ∧ x + y ≠ q)
    (hYind : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x + y ≠ p ∧ x + y ≠ q) :
    let lst := (oddComps p q (sdiffU X Y)).toList
    (∀ t < lst.length, signSeq p q X Y t = 1 ∨ signSeq p q X Y t = -1) ∧
    pref (signSeq p q X Y) lst.length = 1 := by
  classical
  set V := sdiffU X Y
  set lst := (oddComps p q V).toList
  have hbal : ∀ C ∈ comps p q V,
      ((C ∩ (Y \ X)).card : ℤ) - ((C ∩ (X \ Y)).card : ℤ) ∈ ({-1, 0, 1} : Set ℤ) :=
    fun C hC => comp_balance hXind hYind hC
  have hCcard_eq : ∀ C ∈ comps p q V, (C ∩ (Y \ X)).card + (C ∩ (X \ Y)).card = C.card := by
    intro C hC
    have hCV := comps_sub hC
    have hd : Disjoint (C ∩ (Y \ X)) (C ∩ (X \ Y)) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1
    have hu : (C ∩ (Y \ X)) ∪ (C ∩ (X \ Y)) = C := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases Finset.mem_union.mp (hCV hz) with h1 | h2
        · right; exact ⟨hz, h1⟩
        · left; exact ⟨hz, h2⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hsign_at : ∀ (t : ℕ) (ht : t < lst.length),
      signSeq p q X Y t = ((lst[t]'ht ∩ (Y \ X)).card : ℤ) - ((lst[t]'ht ∩ (X \ Y)).card : ℤ) := by
    intro t ht
    dsimp only [signSeq]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
  have hpm : ∀ t < lst.length, signSeq p q X Y t = 1 ∨ signSeq p q X Y t = -1 := by
    intro t ht
    have hmem : lst[t]'ht ∈ oddComps p q V := Finset.mem_toList.mp (List.getElem_mem ht)
    have hCcomp : lst[t]'ht ∈ comps p q V := (Finset.mem_filter.mp hmem).1
    have hCodd : (lst[t]'ht).card % 2 = 1 := (Finset.mem_filter.mp hmem).2
    have h1 := hbal _ hCcomp
    have h2 := hCcard_eq _ hCcomp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rw [hsign_at t ht]
    omega
  refine ⟨hpm, ?_⟩
  have hpref_eq_sum : pref (signSeq p q X Y) lst.length =
      ∑ C ∈ oddComps p q V, (((C ∩ (Y \ X)).card : ℤ) - ((C ∩ (X \ Y)).card : ℤ)) := by
    dsimp only [pref]
    refine Finset.sum_bij (fun t ht => lst[t]'(Finset.mem_range.mp ht)) ?_ ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_toList.mp (List.getElem_mem (Finset.mem_range.mp ht))
    · intro t1 ht1 t2 ht2 heq
      have hnodup : lst.Nodup := Finset.nodup_toList _
      exact (List.Nodup.getElem_inj_iff hnodup).mp heq
    · intro C hC
      have hmem : C ∈ lst := Finset.mem_toList.mpr hC
      rcases List.getElem_of_mem hmem with ⟨t, ht, heq⟩
      exact ⟨t, Finset.mem_range.mpr ht, heq⟩
    · intro t ht
      exact hsign_at t (Finset.mem_range.mp ht)
  have heven_zero : ∑ C ∈ oddComps p q V, (((C ∩ (Y \ X)).card : ℤ) - ((C ∩ (X \ Y)).card : ℤ)) =
      ∑ C ∈ comps p q V, (((C ∩ (Y \ X)).card : ℤ) - ((C ∩ (X \ Y)).card : ℤ)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hnot => ?_
    have hne1 : C.card % 2 ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨hC, h1⟩)
    have h1 := hbal C hC
    have h2 := hCcard_eq C hC
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    omega
  have hpart_count : ∀ T : Finset ℤ, T ⊆ V → ∑ C ∈ comps p q V, (C ∩ T).card = T.card := by
    intro T hTV
    have hbi : (comps p q V).biUnion (fun C => C ∩ T) = T := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, _, hzT⟩; exact hzT
      · intro hzT
        have hmem : z ∈ (comps p q V).biUnion id := by rw [comps_biUnion]; exact hTV hzT
        rcases Finset.mem_biUnion.mp hmem with ⟨C, hC, hzC⟩
        exact ⟨C, hC, hzC, hzT⟩
    have hdisj : Set.PairwiseDisjoint (↑(comps p q V) : Set (Finset ℤ)) (fun C => C ∩ T) := by
      intro C1 hC1 C2 hC2 hne
      exact (comps_disj hC1 hC2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    conv_rhs => rw [← hbi]
    exact (Finset.card_biUnion hdisj).symm
  have hYX_card : ((Y \ X).card : ℤ) - ((X \ Y).card : ℤ) = 1 := by
    have h1 := Finset.card_sdiff_add_card_inter Y X
    have h2 := Finset.card_sdiff_add_card_inter X Y
    rw [Finset.inter_comm] at h2
    omega
  rw [hpref_eq_sum, heven_zero, Finset.sum_sub_distrib]
  have h1 : ∑ C ∈ comps p q V, ((C ∩ (Y \ X)).card : ℤ) = ((Y \ X).card : ℤ) := by
    exact_mod_cast hpart_count (Y \ X) Finset.subset_union_right
  have h2 : ∑ C ∈ comps p q V, ((C ∩ (X \ Y)).card : ℤ) = ((X \ Y).card : ℤ) := by
    exact_mod_cast hpart_count (X \ Y) Finset.subset_union_left
  rw [h1, h2, hYX_card]

private lemma chosenComp_spec {p q : ℤ} {k : ℕ} {X Y : Finset ℤ}
    (hXcard : X.card = k) (hYcard : Y.card = k + 1)
    (hXind : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ p ∧ x + y ≠ q)
    (hYind : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x + y ≠ p ∧ x + y ≠ q) :
    let V := sdiffU X Y
    let lst := (oddComps p q V).toList
    let idx := pickIdx (signSeq p q X Y) lst.length
    let C := chosenComp p q X Y
    ∃ hlt : idx < lst.length,
      C = lst[idx]'hlt ∧
      C ∈ comps p q V ∧
      (C ∩ (Y \ X)).card = (C ∩ (X \ Y)).card + 1 ∧
      recoverIdx (fun t => if t = idx then -(signSeq p q X Y t) else signSeq p q X Y t)
        lst.length = idx := by
  classical
  set V := sdiffU X Y
  set lst := (oddComps p q V).toList
  rcases signSeq_props hXcard hYcard hXind hYind with ⟨hpm, hsum1⟩
  have hbij := pref_bijection (signSeq p q X Y) lst.length hpm hsum1
  set idx := pickIdx (signSeq p q X Y) lst.length
  have hlt : idx < lst.length := hbij.1
  have hC_eq : chosenComp p q X Y = lst[idx]'hlt := by
    dsimp only [chosenComp]
    exact dite_eq_left_of_eq_true (eq_true hlt)
  have hC_odd : chosenComp p q X Y ∈ oddComps p q V := by
    rw [hC_eq]; exact Finset.mem_toList.mp (List.getElem_mem hlt)
  have hC_comp : chosenComp p q X Y ∈ comps p q V := (Finset.mem_filter.mp hC_odd).1
  have hσ1 : signSeq p q X Y idx = 1 := hbij.2.1
  have hC_diff : (chosenComp p q X Y ∩ (Y \ X)).card = (chosenComp p q X Y ∩ (X \ Y)).card + 1 := by
    have hsign_at : signSeq p q X Y idx =
        ((lst[idx]'hlt ∩ (Y \ X)).card : ℤ) - ((lst[idx]'hlt ∩ (X \ Y)).card : ℤ) := by
      dsimp only [signSeq]
      exact dite_eq_left_of_eq_true (eq_true hlt)
    rw [hsign_at, ← hC_eq] at hσ1
    omega
  exact ⟨hlt, hC_eq, hC_comp, hC_diff, hbij.2.2⟩

private lemma swap_inv_left (X Y C : Finset ℤ) (h : ∀ z ∈ C, ¬ (z ∈ X ∧ z ∈ Y)) :
    ((((X \ C) ∪ (C ∩ Y)) \ C) ∪ (C ∩ ((Y \ C) ∪ (C ∩ X)))) = X := by
  ext z
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  by_cases hzC : z ∈ C
  · have := h z hzC; tauto
  · tauto

private lemma swap_inv_right (X Y C : Finset ℤ) (h : ∀ z ∈ C, ¬ (z ∈ X ∧ z ∈ Y)) :
    ((((Y \ C) ∪ (C ∩ X)) \ C) ∪ (C ∩ ((X \ C) ∪ (C ∩ Y)))) = Y := by
  ext z
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  by_cases hzC : z ∈ C
  · have := h z hzC; tauto
  · tauto

private lemma swapPair_recover {p q : ℤ} {k : ℕ} {X Y : Finset ℤ}
    (hXcard : X.card = k) (hYcard : Y.card = k + 1)
    (hXind : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ p ∧ x + y ≠ q)
    (hYind : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x + y ≠ p ∧ x + y ≠ q) :
    let PQ := swapPair p q (X, Y)
    let P := PQ.1
    let Q := PQ.2
    let lst := (oddComps p q (sdiffU P Q)).toList
    let ridx := recoverIdx (signSeq p q P Q) lst.length
    let C' := if h : ridx < lst.length then lst[ridx]'h else ∅
    ((P \ C') ∪ (C' ∩ Q), (Q \ C') ∪ (C' ∩ P)) = (X, Y) := by
  classical
  set V := sdiffU X Y
  set lst := (oddComps p q V).toList
  set idx := pickIdx (signSeq p q X Y) lst.length
  set C := chosenComp p q X Y
  rcases chosenComp_spec hXcard hYcard hXind hYind with ⟨hidx_lt, hC_eq, hC_comp, _, hrec0⟩
  have hCV : C ⊆ V := comps_sub hC_comp
  have hC_disjXY : ∀ z ∈ C, ¬ (z ∈ X ∧ z ∈ Y) := by
    intro z hzC ⟨hzX, hzY⟩
    rcases Finset.mem_union.mp (hCV hzC) with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 hzY
    · exact (Finset.mem_sdiff.mp h2).2 hzX
  set P := (X \ C) ∪ (C ∩ Y)
  set Q := (Y \ C) ∪ (C ∩ X)
  have hPQ_sdiff1 : P \ Q = ((X \ Y) \ C) ∪ (C ∩ (Y \ X)) := by
    ext z; simp only [P, Q, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    by_cases hzC : z ∈ C
    · have := hC_disjXY z hzC; tauto
    · tauto
  have hPQ_sdiff2 : Q \ P = ((Y \ X) \ C) ∪ (C ∩ (X \ Y)) := by
    ext z; simp only [P, Q, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    by_cases hzC : z ∈ C
    · have := hC_disjXY z hzC; tauto
    · tauto
  have hV_eq : sdiffU P Q = V := by
    dsimp only [sdiffU, V]
    rw [hPQ_sdiff1, hPQ_sdiff2]
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hsign_flip : signSeq p q P Q = fun t => if t = idx then -(signSeq p q X Y t) else signSeq p q X Y t := by
    funext t
    by_cases ht : t < lst.length
    · have h1 : signSeq p q P Q t =
          ((lst[t]'ht ∩ (Q \ P)).card : ℤ) - ((lst[t]'ht ∩ (P \ Q)).card : ℤ) := by
        dsimp only [signSeq]
        rw [hV_eq]
        exact dite_eq_left_of_eq_true (eq_true ht)
      have h2 : signSeq p q X Y t =
          ((lst[t]'ht ∩ (Y \ X)).card : ℤ) - ((lst[t]'ht ∩ (X \ Y)).card : ℤ) := by
        dsimp only [signSeq]
        exact dite_eq_left_of_eq_true (eq_true ht)
      rw [h1, h2]
      set D := lst[t]'ht
      have hD_comp : D ∈ comps p q V :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem ht))).1
      by_cases hti : t = idx
      · subst hti
        have hDC : D = C := hC_eq.symm
        rw [hDC, hPQ_sdiff1, hPQ_sdiff2]
        have ha : C ∩ (((Y \ X) \ C) ∪ (C ∩ (X \ Y))) = C ∩ (X \ Y) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
        have hb : C ∩ (((X \ Y) \ C) ∪ (C ∩ (Y \ X))) = C ∩ (Y \ X) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
        rw [ha, hb]
        simp only [↓reduceIte]
        ring
      · have hDneC : D ≠ C := by
          intro heq
          have hnodup : lst.Nodup := Finset.nodup_toList _
          exact hti ((List.Nodup.getElem_inj_iff hnodup).mp (heq.trans hC_eq))
        have hDdisjC : Disjoint D C := comps_disj hD_comp hC_comp hDneC
        rw [hPQ_sdiff1, hPQ_sdiff2]
        have ha : D ∩ (((Y \ X) \ C) ∪ (C ∩ (X \ Y))) = D ∩ (Y \ X) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          have hnot : z ∈ D → z ∉ C := fun hzD => Finset.disjoint_left.mp hDdisjC hzD
          tauto
        have hb : D ∩ (((X \ Y) \ C) ∪ (C ∩ (Y \ X))) = D ∩ (X \ Y) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          have hnot : z ∈ D → z ∉ C := fun hzD => Finset.disjoint_left.mp hDdisjC hzD
          tauto
        rw [ha, hb]
        simp only [hti, ↓reduceIte]
    · have h1 : signSeq p q P Q t = 0 := by
        dsimp only [signSeq]
        rw [hV_eq]
        exact dite_eq_right_of_eq_false (eq_false ht)
      have h2 : signSeq p q X Y t = 0 := by
        dsimp only [signSeq]
        exact dite_eq_right_of_eq_false (eq_false ht)
      rw [h1, h2]
      simp
  have hrec : recoverIdx (signSeq p q P Q) (oddComps p q (sdiffU P Q)).toList.length = idx := by
    rw [hsign_flip, hV_eq]
    exact hrec0
  have hC'_eq' : (if h : recoverIdx (signSeq p q P Q) (oddComps p q (sdiffU P Q)).toList.length <
        (oddComps p q (sdiffU P Q)).toList.length
      then (oddComps p q (sdiffU P Q)).toList[recoverIdx (signSeq p q P Q)
        (oddComps p q (sdiffU P Q)).toList.length]'h
      else ∅) = C := by
    have hlt : recoverIdx (signSeq p q P Q) (oddComps p q (sdiffU P Q)).toList.length <
        (oddComps p q (sdiffU P Q)).toList.length := by rw [hrec, hV_eq]; exact hidx_lt
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hget : ∀ (l1 l2 : List (Finset ℤ)) (i1 i2 : ℕ) (h1 : i1 < l1.length) (h2 : i2 < l2.length),
        l1 = l2 → i1 = i2 → l1[i1]'h1 = l2[i2]'h2 := by
      intro l1 l2 i1 i2 h1 h2 hl hi; subst hl; subst hi; rfl
    dsimp only [C]
    rw [hC_eq]
    exact hget _ _ _ _ hlt hidx_lt (by rw [hV_eq]) hrec
  dsimp only [swapPair]
  rw [hC'_eq']
  exact Prod.ext (swap_inv_left X Y C hC_disjXY) (swap_inv_right X Y C hC_disjXY)

end Hpz81mOrbitAux

theorem Conjectures.Goldbach.Hpz81mOrbit : (by
  classical
  exact
    ∀ (p q : ℤ) (U : Finset ℤ) (k : ℕ) (g : ℤ → ℕ) (w : ℤ → ℝ), p ≠ q →
      (∀ i ∈ U, 0 ≤ w i) →
      (∀ x ∈ U, ∀ y ∈ U, (x+y = p ∨ x+y = q) → g x = g y) →
      let L := fun j => (U.powersetCard j).filter fun S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ≠ p ∧ x+y ≠ q
      let c := fun (S : Finset ℤ) (i : ℕ) => (S.filter fun x => g x = i).card
      let W := fun A : Finset (Finset ℤ) => ∑ S ∈ A, ∏ x ∈ S, w x
      ∀ F ⊆ L k,
        let N := (L (k+1)).filter fun P => ∃ X ∈ F, ∃ j : ℕ,
          ∀ i, c P i = c X i + if i = j then 1 else 0
        W F * W (L (k+1)) ≤ W N * W (L k)) := by
  classical
  intro p q U k g w _hpq hw hg
  dsimp only
  intro F hFL
  set L : ℕ → Finset (Finset ℤ) := fun j =>
    (U.powersetCard j).filter fun S =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ≠ p ∧ x + y ≠ q
  set c : Finset ℤ → ℕ → ℕ := fun S i => (S.filter fun x => g x = i).card
  set W : Finset (Finset ℤ) → ℝ := fun A => ∑ S ∈ A, ∏ x ∈ S, w x
  set N : Finset (Finset ℤ) := (L (k + 1)).filter fun P =>
    ∃ X ∈ F, ∃ j : ℕ, ∀ i, c P i = c X i + if i = j then 1 else 0
  have hFL' : ∀ X ∈ F, X ∈ L k := by
    intro X hXF
    have h := hFL hXF
    simp only [L, Finset.mem_filter] at h ⊢
    exact h
  have hswap_maps : ∀ XY ∈ F ×ˢ L (k + 1), Hpz81mOrbitAux.swapPair p q XY ∈ N ×ˢ L k := by
    rintro ⟨X, Y⟩ hXY
    rcases Finset.mem_product.mp hXY with ⟨hXF, hY⟩
    dsimp only at hXF hY
    have hX : X ∈ L k := hFL' X hXF
    rcases Finset.mem_filter.mp hX with ⟨hXp, hXind⟩
    rcases Finset.mem_powersetCard.mp hXp with ⟨hXU, hXcard⟩
    rcases Finset.mem_filter.mp hY with ⟨hYp, hYind⟩
    rcases Finset.mem_powersetCard.mp hYp with ⟨hYU, hYcard⟩
    set V := Hpz81mOrbitAux.sdiffU X Y
    set C := Hpz81mOrbitAux.chosenComp p q X Y
    rcases Hpz81mOrbitAux.chosenComp_spec hXcard hYcard hXind hYind with ⟨_, _, hC_comp, hC_diff, _⟩
    change C ∈ Hpz81mOrbitAux.comps p q V at hC_comp
    change (C ∩ (Y \ X)).card = (C ∩ (X \ Y)).card + 1 at hC_diff
    have hCV : C ⊆ V := Hpz81mOrbitAux.comps_sub hC_comp
    have hC_disjXY : ∀ z ∈ C, ¬ (z ∈ X ∧ z ∈ Y) := by
      intro z hzC ⟨hzX, hzY⟩
      rcases Finset.mem_union.mp (hCV hzC) with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 hzY
      · exact (Finset.mem_sdiff.mp h2).2 hzX
    have hC_interX : C ∩ X = C ∩ (X \ Y) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro ⟨hzC, hzX⟩; exact ⟨hzC, hzX, fun hzY => hC_disjXY z hzC ⟨hzX, hzY⟩⟩
      · intro ⟨hzC, hzX, _⟩; exact ⟨hzC, hzX⟩
    have hC_interY : C ∩ Y = C ∩ (Y \ X) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro ⟨hzC, hzY⟩; exact ⟨hzC, hzY, fun hzX => hC_disjXY z hzC ⟨hzX, hzY⟩⟩
      · intro ⟨hzC, hzY, _⟩; exact ⟨hzC, hzY⟩
    set P := (X \ C) ∪ (C ∩ Y)
    set Q := (Y \ C) ∪ (C ∩ X)
    have hP_disj : Disjoint (X \ C) (C ∩ Y) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hQ_disj : Disjoint (Y \ C) (C ∩ X) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hPU : P ⊆ U := Finset.union_subset (Finset.sdiff_subset.trans hXU)
      (Finset.inter_subset_right.trans hYU)
    have hQU : Q ⊆ U := Finset.union_subset (Finset.sdiff_subset.trans hYU)
      (Finset.inter_subset_right.trans hXU)
    have hPcard : P.card = k + 1 := by
      rw [Finset.card_union_of_disjoint hP_disj]
      have h1 : (X \ C).card + (C ∩ X).card = X.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter X C
      rw [hC_interX] at h1
      rw [hC_interY]
      omega
    have hQcard : Q.card = k := by
      rw [Finset.card_union_of_disjoint hQ_disj]
      have h1 : (Y \ C).card + (C ∩ Y).card = Y.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter Y C
      rw [hC_interY] at h1
      rw [hC_interX]
      omega
    have hInd_swap : ∀ (S1 S2 : Finset ℤ),
        (∀ x ∈ S1, ∀ y ∈ S1, x ≠ y → x + y ≠ p ∧ x + y ≠ q) →
        (∀ x ∈ S2, ∀ y ∈ S2, x ≠ y → x + y ≠ p ∧ x + y ≠ q) →
        (∀ z ∈ S1, z ∉ S2 → z ∈ V) →
        ∀ x ∈ (S1 \ C) ∪ (C ∩ S2), ∀ y ∈ (S1 \ C) ∪ (C ∩ S2), x ≠ y →
          x + y ≠ p ∧ x + y ≠ q := by
      intro S1 S2 hS1 hS2 hS1V x hx y hy hne
      have hcross_not : ∀ a b, a ∈ S1 \ C → b ∈ C ∩ S2 → a ≠ b → ¬ (a + b = p ∨ a + b = q) := by
        intro a b ha hb hab hsum
        have ha1 : a ∈ S1 := (Finset.mem_sdiff.mp ha).1
        have hanotC : a ∉ C := (Finset.mem_sdiff.mp ha).2
        have hbC : b ∈ C := (Finset.mem_inter.mp hb).1
        have hb2 : b ∈ S2 := (Finset.mem_inter.mp hb).2
        by_cases ha2 : a ∈ S2
        · have h := hS2 a ha2 b hb2 hab
          rcases hsum with h1 | h2
          · exact h.1 h1
          · exact h.2 h2
        · have haV : a ∈ V := hS1V a ha1 ha2
          have haC : a ∈ C := Hpz81mOrbitAux.comps_closed hC_comp hbC haV
            (Hpz81mOrbitAux.adj_symm ⟨hab, hsum⟩)
          exact hanotC haC
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hS1 x (Finset.mem_sdiff.mp hx1).1 y (Finset.mem_sdiff.mp hy1).1 hne
      · constructor
        · intro h1; exact hcross_not x y hx1 hy2 hne (Or.inl h1)
        · intro h2; exact hcross_not x y hx1 hy2 hne (Or.inr h2)
      · constructor
        · intro h1; exact hcross_not y x hy1 hx2 hne.symm (Or.inl (by omega))
        · intro h2; exact hcross_not y x hy1 hx2 hne.symm (Or.inr (by omega))
      · exact hS2 x (Finset.mem_inter.mp hx2).2 y (Finset.mem_inter.mp hy2).2 hne
    have hP_L : P ∈ L (k + 1) := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hPU, hPcard⟩,
        hInd_swap X Y hXind hYind
          (fun z hzX hznotY => Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzX, hznotY⟩)))⟩
    have hQ_L : Q ∈ L k := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hQU, hQcard⟩,
        hInd_swap Y X hYind hXind
          (fun z hzY hznotX => Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hzY, hznotX⟩)))⟩
    have hP_N : P ∈ N := by
      refine Finset.mem_filter.mpr ⟨hP_L, X, hXF, ?_⟩
      rcases Hpz81mOrbitAux.comps_nonempty hC_comp with ⟨r0, hr0C⟩
      refine ⟨g r0, fun i => ?_⟩
      have hVU : V ⊆ U := Finset.union_subset (Finset.sdiff_subset.trans hXU)
        (Finset.sdiff_subset.trans hYU)
      have hg_const : ∀ z ∈ C, g z = g r0 := by
        intro z hzC
        rcases Finset.mem_image.mp hC_comp with ⟨r, _, hCr⟩
        rw [← hCr] at hzC hr0C
        have hrr0 : Hpz81mOrbitAux.reach p q V r r0 := (Finset.mem_filter.mp hr0C).2
        have hrz : Hpz81mOrbitAux.reach p q V r z := (Finset.mem_filter.mp hzC).2
        exact Hpz81mOrbitAux.reach_g hg hVU
          (Relation.ReflTransGen.trans (Hpz81mOrbitAux.reach_symm hrz) hrr0)
      have hP_filt : P.filter (fun x => g x = i) =
          ((X \ C).filter fun x => g x = i) ∪ ((C ∩ Y).filter fun x => g x = i) :=
        Finset.filter_union _ _ _
      have hX_filt : X.filter (fun x => g x = i) =
          ((X \ C).filter fun x => g x = i) ∪ ((C ∩ X).filter fun x => g x = i) := by
        have hXu : X = (X \ C) ∪ (C ∩ X) := by
          ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        conv_lhs => rw [hXu]
        exact Finset.filter_union _ _ _
      have hdP : Disjoint ((X \ C).filter fun x => g x = i) ((C ∩ Y).filter fun x => g x = i) :=
        hP_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hdX : Disjoint ((X \ C).filter fun x => g x = i) ((C ∩ X).filter fun x => g x = i) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
          (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).1
      dsimp only [c]
      rw [hP_filt, hX_filt, Finset.card_union_of_disjoint hdP, Finset.card_union_of_disjoint hdX]
      by_cases hi : i = g r0
      · subst hi
        have hCY : (C ∩ Y).filter (fun x => g x = g r0) = C ∩ Y :=
          Finset.filter_true_of_mem fun z hz => hg_const z (Finset.mem_inter.mp hz).1
        have hCX : (C ∩ X).filter (fun x => g x = g r0) = C ∩ X :=
          Finset.filter_true_of_mem fun z hz => hg_const z (Finset.mem_inter.mp hz).1
        rw [hCY, hCX, hC_interY, hC_interX, hC_diff]
        simp only [↓reduceIte]
        omega
      · have hCY : (C ∩ Y).filter (fun x => g x = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z hz hgz
          exact hi (hgz.symm.trans (hg_const z (Finset.mem_inter.mp hz).1))
        have hCX : (C ∩ X).filter (fun x => g x = i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro z hz hgz
          exact hi (hgz.symm.trans (hg_const z (Finset.mem_inter.mp hz).1))
        rw [hCY, hCX]
        simp only [hi, ↓reduceIte, Finset.card_empty, add_zero]
    exact Finset.mem_product.mpr ⟨hP_N, hQ_L⟩
  have hswap_inj : Set.InjOn (Hpz81mOrbitAux.swapPair p q)
      (↑(F ×ˢ L (k + 1)) : Set (Finset ℤ × Finset ℤ)) := by
    rintro ⟨X1, Y1⟩ h1 ⟨X2, Y2⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hX1F, hY1⟩
    rcases Finset.mem_product.mp h2 with ⟨hX2F, hY2⟩
    have hX1 := hFL' X1 hX1F
    have hX2 := hFL' X2 hX2F
    have hr1 := Hpz81mOrbitAux.swapPair_recover
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX1).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY1).1).2
      (Finset.mem_filter.mp hX1).2 (Finset.mem_filter.mp hY1).2
    have hr2 := Hpz81mOrbitAux.swapPair_recover
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX2).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY2).1).2
      (Finset.mem_filter.mp hX2).2 (Finset.mem_filter.mp hY2).2
    rw [← hr1, ← hr2, heq]
  have hswap_wt : ∀ XY ∈ F ×ˢ L (k + 1),
      (∏ x ∈ XY.1, w x) * (∏ y ∈ XY.2, w y) =
        (∏ x ∈ (Hpz81mOrbitAux.swapPair p q XY).1, w x) *
          (∏ y ∈ (Hpz81mOrbitAux.swapPair p q XY).2, w y) := by
    rintro ⟨X, Y⟩ hXY
    rcases Finset.mem_product.mp hXY with ⟨hXF, hY⟩
    have hX := hFL' X hXF
    set V := Hpz81mOrbitAux.sdiffU X Y
    set C := Hpz81mOrbitAux.chosenComp p q X Y
    rcases Hpz81mOrbitAux.chosenComp_spec
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).2
      (Finset.mem_filter.mp hX).2 (Finset.mem_filter.mp hY).2 with ⟨_, _, hC_comp, _, _⟩
    have hCV : C ⊆ V := Hpz81mOrbitAux.comps_sub hC_comp
    have hC_disjXY : ∀ z ∈ C, ¬ (z ∈ X ∧ z ∈ Y) := by
      intro z hzC ⟨hzX, hzY⟩
      rcases Finset.mem_union.mp (hCV hzC) with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 hzY
      · exact (Finset.mem_sdiff.mp h2).2 hzX
    set P := (X \ C) ∪ (C ∩ Y)
    set Q := (Y \ C) ∪ (C ∩ X)
    have hunion : P ∪ Q = X ∪ Y := by
      ext z; simp only [P, Q, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hinter : P ∩ Q = X ∩ Y := by
      ext z; simp only [P, Q, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      by_cases hzC : z ∈ C
      · have := hC_disjXY z hzC; tauto
      · tauto
    dsimp only [Hpz81mOrbitAux.swapPair]
    rw [← Finset.prod_union_inter (s₁ := X) (s₂ := Y),
      ← Finset.prod_union_inter (s₁ := P) (s₂ := Q), hunion, hinter]
  have hWF : W F * W (L (k + 1)) =
      ∑ XY ∈ F ×ˢ L (k + 1), (∏ x ∈ XY.1, w x) * (∏ y ∈ XY.2, w y) := by
    dsimp only [W]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ => Finset.mul_sum _ _ _
  have hWN : W N * W (L k) =
      ∑ PQ ∈ N ×ˢ L k, (∏ x ∈ PQ.1, w x) * (∏ y ∈ PQ.2, w y) := by
    dsimp only [W]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => Finset.mul_sum _ _ _
  have hmain_ineq : W F * W (L (k + 1)) ≤ W N * W (L k) := by
    rw [hWF, hWN]
    have himg_sub : (F ×ˢ L (k + 1)).image (Hpz81mOrbitAux.swapPair p q) ⊆ N ×ˢ L k := by
      intro PQ hPQ
      rcases Finset.mem_image.mp hPQ with ⟨XY, hXY, rfl⟩
      exact hswap_maps XY hXY
    have hsum_img : ∑ XY ∈ F ×ˢ L (k + 1), (∏ x ∈ XY.1, w x) * (∏ y ∈ XY.2, w y) =
        ∑ PQ ∈ (F ×ˢ L (k + 1)).image (Hpz81mOrbitAux.swapPair p q),
          (∏ x ∈ PQ.1, w x) * (∏ y ∈ PQ.2, w y) := by
      rw [Finset.sum_image (fun x hx y hy hxy => hswap_inj hx hy hxy)]
      exact Finset.sum_congr rfl fun XY hXY => hswap_wt XY hXY
    rw [hsum_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun PQ hPQ _ => ?_
    rcases Finset.mem_product.mp hPQ with ⟨hPN, hQL⟩
    have hPU : PQ.1 ⊆ U :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hPN).1).1).1
    have hQU : PQ.2 ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQL).1).1
    exact mul_nonneg (Finset.prod_nonneg fun x hx => hw x (hPU hx))
      (Finset.prod_nonneg fun y hy => hw y (hQU hy))
  convert hmain_ineq using 2
  · congr 1; ext S; simp [L]
  · congr 1; ext P; simp [N, L, c]
  · congr 1; ext S; simp [L]
