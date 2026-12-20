import Mathlib

namespace Hpr18mAux

lemma exists_bounded_sum (s : Finset ℕ) (u : ℕ → ℕ) (k : ℕ) (hk : k ≤ ∑ t∈s, u t) :
    ∃ r : ℕ → ℕ, (∀ t∈s, r t ≤ u t) ∧ ∑ t∈s, r t = k := by
  classical
  revert k
  induction s using Finset.induction_on with
  | empty =>
      intro k hk
      simp only [Finset.sum_empty, nonpos_iff_eq_zero] at hk
      exact ⟨fun _ => 0, by simp, by simp [hk]⟩
  | insert a s ha ih =>
      intro k hk
      rw [Finset.sum_insert ha] at hk
      by_cases h1 : k ≤ u a
      · refine ⟨fun t => if t = a then k else 0, ?_, ?_⟩
        · intro t ht
          rw [Finset.mem_insert] at ht
          rcases ht with rfl | ht
          · simp [h1]
          · have hne : t ≠ a := fun h => ha (h ▸ ht)
            simp [hne]
        · rw [Finset.sum_insert ha]
          have hzero : ∑ t∈s, (if t = a then k else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            have hne : t ≠ a := fun h => ha (h ▸ ht)
            simp [hne]
          simp [hzero]
      · have hk' : k - u a ≤ ∑ t∈s, u t := by omega
        obtain ⟨r, hrle, hrsum⟩ := ih (k - u a) hk'
        refine ⟨fun t => if t = a then u a else r t, ?_, ?_⟩
        · intro t ht
          rw [Finset.mem_insert] at ht
          rcases ht with rfl | ht
          · simp
          · have hne : t ≠ a := fun h => ha (h ▸ ht)
            simpa [hne] using hrle t ht
        · rw [Finset.sum_insert ha]
          have hsum' : ∑ t∈s, (if t = a then u a else r t) = ∑ t∈s, r t := by
            apply Finset.sum_congr rfl
            intro t ht
            have hne : t ≠ a := fun h => ha (h ▸ ht)
            simp [hne]
          rw [if_pos rfl, hsum', hrsum]
          omega

lemma coord_exists (n m k : ℕ) (f : Fin n → ℕ) (g : Fin m → ℕ)
    (hn : k ≤ n) (hm : k ≤ m)
    (hk : k ≤ ∑ t ∈ Finset.univ.image f, min ((Finset.univ.filter (fun x : Fin n => f x = t)).card)
        ((Finset.univ.filter (fun y : Fin m => g y = t)).card)) :
    ∃ a : Equiv.Perm (Fin n), ∃ b : Equiv.Perm (Fin m),
      ∀ j : Fin k, f (a (Fin.castLE hn j)) = g (b (Fin.castLE hm j)) := by
  classical
  let T : Finset ℕ := Finset.univ.image f
  let cf : ℕ → ℕ := fun t => (Finset.univ.filter (fun x : Fin n => f x = t)).card
  let cg : ℕ → ℕ := fun t => (Finset.univ.filter (fun y : Fin m => g y = t)).card
  let mm : ℕ → ℕ := fun t => min (cf t) (cg t)
  have hk' : k ≤ ∑ t ∈ T, mm t := hk
  obtain ⟨r, hrle, hrsum⟩ := exists_bounded_sum T mm k hk'
  have hSt_ex : ∀ t ∈ T, ∃ S : Finset (Fin n), S ⊆ Finset.univ.filter (fun x : Fin n => f x = t) ∧ S.card = r t := by
    intro t ht
    have hle : r t ≤ (Finset.univ.filter (fun x : Fin n => f x = t)).card := by
      have h1 := hrle t ht
      dsimp only [mm, cf] at h1
      exact le_trans h1 (Nat.min_le_left _ _)
    exact Finset.exists_subset_card_eq hle
  have hRt_ex : ∀ t ∈ T, ∃ R : Finset (Fin m), R ⊆ Finset.univ.filter (fun y : Fin m => g y = t) ∧ R.card = r t := by
    intro t ht
    have hle : r t ≤ (Finset.univ.filter (fun y : Fin m => g y = t)).card := by
      have h1 := hrle t ht
      dsimp only [mm, cg] at h1
      exact le_trans h1 (Nat.min_le_right _ _)
    exact Finset.exists_subset_card_eq hle
  let St : ℕ → Finset (Fin n) := fun t => if ht : t ∈ T then Classical.choose (hSt_ex t ht) else ∅
  let Rt : ℕ → Finset (Fin m) := fun t => if ht : t ∈ T then Classical.choose (hRt_ex t ht) else ∅
  have hSt_sub : ∀ t (ht : t ∈ T), St t ⊆ Finset.univ.filter (fun x : Fin n => f x = t) := by
    intro t ht
    have h : St t = Classical.choose (hSt_ex t ht) := by
      dsimp only [St]
      rw [dif_pos ht]
    rw [h]
    exact (Classical.choose_spec (hSt_ex t ht)).1
  have hRt_sub : ∀ t (ht : t ∈ T), Rt t ⊆ Finset.univ.filter (fun y : Fin m => g y = t) := by
    intro t ht
    have h : Rt t = Classical.choose (hRt_ex t ht) := by
      dsimp only [Rt]
      rw [dif_pos ht]
    rw [h]
    exact (Classical.choose_spec (hRt_ex t ht)).1
  have hSt_card : ∀ t (ht : t ∈ T), (St t).card = r t := by
    intro t ht
    have h : St t = Classical.choose (hSt_ex t ht) := by
      dsimp only [St]
      rw [dif_pos ht]
    rw [h]
    exact (Classical.choose_spec (hSt_ex t ht)).2
  have hRt_card : ∀ t (ht : t ∈ T), (Rt t).card = r t := by
    intro t ht
    have h : Rt t = Classical.choose (hRt_ex t ht) := by
      dsimp only [Rt]
      rw [dif_pos ht]
    rw [h]
    exact (Classical.choose_spec (hRt_ex t ht)).2
  let S : Finset (Fin n) := T.biUnion St
  let R : Finset (Fin m) := T.biUnion Rt
  have hdisjSt : (T : Set ℕ).PairwiseDisjoint St := by
    intro t1 ht1 t2 ht2 hne
    change Disjoint (St t1) (St t2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : f x = t1 := (Finset.mem_filter.mp (hSt_sub t1 ht1 hx1)).2
    have h2 : f x = t2 := (Finset.mem_filter.mp (hSt_sub t2 ht2 hx2)).2
    exact hne (h1.symm.trans h2)
  have hdisjRt : (T : Set ℕ).PairwiseDisjoint Rt := by
    intro t1 ht1 t2 ht2 hne
    change Disjoint (Rt t1) (Rt t2)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 : g y = t1 := (Finset.mem_filter.mp (hRt_sub t1 ht1 hy1)).2
    have h2 : g y = t2 := (Finset.mem_filter.mp (hRt_sub t2 ht2 hy2)).2
    exact hne (h1.symm.trans h2)
  have hScard : S.card = k := by
    rw [show S.card = ∑ t ∈ T, (St t).card from Finset.card_biUnion hdisjSt]
    have hsum : ∑ t ∈ T, (St t).card = ∑ t ∈ T, r t := by
      apply Finset.sum_congr rfl
      intro t ht
      exact hSt_card t ht
    rw [hsum, hrsum]
  have hRcard : R.card = k := by
    rw [show R.card = ∑ t ∈ T, (Rt t).card from Finset.card_biUnion hdisjRt]
    have hsum : ∑ t ∈ T, (Rt t).card = ∑ t ∈ T, r t := by
      apply Finset.sum_congr rfl
      intro t ht
      exact hRt_card t ht
    rw [hsum, hrsum]
  have het : ∀ t (ht : t ∈ T), {x : Fin n // x ∈ St t} ≃ {y : Fin m // y ∈ Rt t} := by
    intro t ht
    apply Fintype.equivOfCardEq
    rw [Fintype.card_coe, Fintype.card_coe, hSt_card t ht, hRt_card t ht]
  have hSt_of_S : ∀ x : Fin n, x ∈ S → x ∈ St (f x) := by
    intro x hx
    simp only [S, Finset.mem_biUnion] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    have hft : f x = t := (Finset.mem_filter.mp (hSt_sub t ht hxt)).2
    rw [hft]
    exact hxt
  have hRt_of_R : ∀ y : Fin m, y ∈ R → y ∈ Rt (g y) := by
    intro y hy
    simp only [R, Finset.mem_biUnion] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    have hgt : g y = t := (Finset.mem_filter.mp (hRt_sub t ht hyt)).2
    rw [hgt]
    exact hyt
  let eS : {x : Fin n // x ∈ S} ≃ Σ t : {t : ℕ // t ∈ T}, {x : Fin n // x ∈ St t.1} :=
  { toFun := fun x =>
      ⟨⟨f x.1, Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩⟩,
        ⟨x.1, hSt_of_S x.1 x.2⟩⟩
    invFun := fun y =>
      ⟨y.2.1, Finset.mem_biUnion.mpr ⟨y.1.1, y.1.2, y.2.2⟩⟩
    left_inv := by intro x; rfl
    right_inv := by
      intro y
      rcases y with ⟨⟨t, ht⟩, ⟨x, hxSt⟩⟩
      have hfx : f x = t := (Finset.mem_filter.mp (hSt_sub t ht hxSt)).2
      subst t
      rfl }
  have hg_of_R : ∀ y : Fin m, y ∈ R → g y ∈ T := by
    intro y hy
    simp only [R, Finset.mem_biUnion] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    have hgt : g y = t := (Finset.mem_filter.mp (hRt_sub t ht hyt)).2
    rw [hgt]
    exact ht
  let eR : {y : Fin m // y ∈ R} ≃ Σ t : {t : ℕ // t ∈ T}, {y : Fin m // y ∈ Rt t.1} :=
  { toFun := fun y =>
      ⟨⟨g y.1, hg_of_R y.1 y.2⟩,
        ⟨y.1, hRt_of_R y.1 y.2⟩⟩
    invFun := fun y =>
      ⟨y.2.1, Finset.mem_biUnion.mpr ⟨y.1.1, y.1.2, y.2.2⟩⟩
    left_inv := by intro y; rfl
    right_inv := by
      intro y
      rcases y with ⟨⟨t, ht⟩, ⟨y, hyRt⟩⟩
      have hgy : g y = t := (Finset.mem_filter.mp (hRt_sub t ht hyRt)).2
      subst t
      rfl }
  let eSum : (Σ t : {t : ℕ // t ∈ T}, {x : Fin n // x ∈ St t.1}) ≃
      (Σ t : {t : ℕ // t ∈ T}, {y : Fin m // y ∈ Rt t.1}) :=
    Equiv.sigmaCongrRight (fun t => het t.1 t.2)
  let φ : {x : Fin n // x ∈ S} ≃ {y : Fin m // y ∈ R} := eS.trans (eSum.trans eR.symm)
  have hφ_label : ∀ x : {x : Fin n // x ∈ S}, g (φ x).1 = f x.1 := by
    intro x
    have hxSt : x.1 ∈ St (f x.1) := hSt_of_S x.1 x.2
    have hval : (φ x).1 = (het (f x.1) (Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩) ⟨x.1, hxSt⟩).1 := rfl
    rw [hval]
    exact (Finset.mem_filter.mp (hRt_sub (f x.1) (Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩)
      (het (f x.1) (Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, rfl⟩) ⟨x.1, hxSt⟩).2)).2
  let s : Fin k ≃ {x : Fin n // x ∈ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, hScard])
  let rr : Fin k ≃ {y : Fin m // y ∈ R} := s.trans φ
  have hrr_label : ∀ j : Fin k, g (rr j).1 = f (s j).1 := by
    intro j
    exact hφ_label (s j)
  let stdN : Fin k → Fin n := fun j => Fin.castLE hn j
  have hstdN : Function.Injective stdN := by
    intro j1 j2 hj
    exact Fin.ext (congrArg (fun x : Fin n => x.val) hj)
  let embN : Fin k → Fin n := fun j => (s j).1
  have hembN : Function.Injective embN := by
    intro j1 j2 hj
    exact s.injective (Subtype.ext hj)
  obtain ⟨aT, haT⟩ := Equiv.Perm.exists_extending_pair stdN embN hstdN hembN
  let stdM : Fin k → Fin m := fun j => Fin.castLE hm j
  have hstdM : Function.Injective stdM := by
    intro j1 j2 hj
    exact Fin.ext (congrArg (fun x : Fin m => x.val) hj)
  let embM : Fin k → Fin m := fun j => (rr j).1
  have hembM : Function.Injective embM := by
    intro j1 j2 hj
    exact rr.injective (Subtype.ext hj)
  obtain ⟨bT, hbT⟩ := Equiv.Perm.exists_extending_pair stdM embM hstdM hembM
  refine ⟨aT, bT, fun j => ?_⟩
  change f (aT (Fin.castLE hn j)) = g (bT (Fin.castLE hm j))
  rw [haT j, hbT j]
  exact (hrr_label j).symm

end Hpr18mAux

open Hpr18mAux in
theorem Conjectures.Goldbach.Hpr18mMarginCap : (by
  classical
  exact
    ∀ (n m d k : ℕ) (f : Fin d → Fin n → ℕ) (g : Fin d → Fin m → ℕ),
      let cap := fun i : Fin d => ∑ t ∈ Finset.univ.image (f i),
        min (Finset.univ.filter (fun x => f i x = t)).card
            (Finset.univ.filter (fun y => g i y = t)).card
      ((∃ (hn : k ≤ n) (hm : k ≤ m)
          (a : Fin d → Equiv.Perm (Fin n)) (b : Fin d → Equiv.Perm (Fin m)),
          ∀ i (j : Fin k), f i (a i (Fin.castLE hn j)) = g i (b i (Fin.castLE hm j))) ↔
        (k ≤ n ∧ k ≤ m ∧ ∀ i, k ≤ cap i))) := by
  classical
  intro n m d k f g
  dsimp only
  constructor
  · rintro ⟨hn, hm, a, b, hab⟩
    refine ⟨hn, hm, fun i => ?_⟩
    let T : Finset ℕ := Finset.univ.image (f i)
    let h : Fin k → ℕ := fun j => f i (a i (Fin.castLE hn j))
    have hmaps : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).MapsTo h (T : Set ℕ) := by
      intro j hj
      exact Finset.mem_image.mpr ⟨a i (Fin.castLE hn j), Finset.mem_univ _, rfl⟩
    have hkdec : k = ∑ t ∈ T, (Finset.univ.filter (fun j : Fin k => h j = t)).card := by
      have hc := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k))) (f := h) (t := T) hmaps
      simpa using hc
    have hle : ∀ t ∈ T, (Finset.univ.filter (fun j : Fin k => h j = t)).card ≤
        min (Finset.univ.filter (fun x : Fin n => f i x = t)).card
            (Finset.univ.filter (fun y : Fin m => g i y = t)).card := by
      intro t ht
      rw [Nat.le_min]
      constructor
      · let J : Finset (Fin k) := Finset.univ.filter (fun j => h j = t)
        let af : Fin k → Fin n := fun j => a i (Fin.castLE hn j)
        have hinj : Function.Injective af := by
          intro j1 j2 hj
          have h1 := (a i).injective hj
          exact Fin.ext (congrArg (fun x : Fin n => x.val) h1)
        have hsub : J.image af ⊆ Finset.univ.filter (fun x : Fin n => f i x = t) := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨j, hjJ, rfl⟩ := hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjJ).2⟩
        calc J.card = (J.image af).card := (Finset.card_image_of_injective J hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
      · let J : Finset (Fin k) := Finset.univ.filter (fun j => h j = t)
        let bf : Fin k → Fin m := fun j => b i (Fin.castLE hm j)
        have hinj : Function.Injective bf := by
          intro j1 j2 hj
          have h1 := (b i).injective hj
          exact Fin.ext (congrArg (fun x : Fin m => x.val) h1)
        have hsub : J.image bf ⊆ Finset.univ.filter (fun y : Fin m => g i y = t) := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨j, hjJ, rfl⟩ := hy
          have hfj : h j = t := (Finset.mem_filter.mp hjJ).2
          have hgj : g i (b i (Fin.castLE hm j)) = f i (a i (Fin.castLE hn j)) := (hab i j).symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hgj]; exact hfj⟩
        calc J.card = (J.image bf).card := (Finset.card_image_of_injective J hinj).symm
          _ ≤ _ := Finset.card_le_card hsub
    have hsum_le : ∑ t ∈ T, (Finset.univ.filter (fun j : Fin k => h j = t)).card ≤
        ∑ t ∈ T, min (Finset.univ.filter (fun x : Fin n => f i x = t)).card
            (Finset.univ.filter (fun y : Fin m => g i y = t)).card := by
      exact Finset.sum_le_sum hle
    rw [hkdec]
    exact hsum_le
  · rintro ⟨hn, hm, hcap⟩
    have hcoord : ∀ i : Fin d, ∃ a : Equiv.Perm (Fin n), ∃ b : Equiv.Perm (Fin m),
        ∀ j : Fin k, f i (a (Fin.castLE hn j)) = g i (b (Fin.castLE hm j)) := by
      intro i
      exact coord_exists n m k (f i) (g i) hn hm (hcap i)
    choose a hb using hcoord
    choose b hab using hb
    exact ⟨hn, hm, a, b, hab⟩