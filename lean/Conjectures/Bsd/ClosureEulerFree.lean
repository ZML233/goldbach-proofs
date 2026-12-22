import Mathlib

namespace ClosureEulerFreeAux

open scoped Classical

private lemma clean_pow {I A : Type*} [CancelCommMonoid A] {g : I → A} {clean : I → A → Prop}
    (hdirty : ∀ (i j : I), i ≠ j → ∀ a : A, clean i a → clean i (g j * a))
    {i j : I} (hne : i ≠ j) {a : A} (ha : clean i a) (n : ℕ) :
    clean i (g j ^ n * a) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact hdirty i j hne _ ih

private lemma clean_prod {I A : Type*} [CancelCommMonoid A] {g : I → A} {clean : I → A → Prop}
    (h1 : ∀ i : I, clean i 1)
    (hdirty : ∀ (i j : I), i ≠ j → ∀ a : A, clean i a → clean i (g j * a))
    {s : Finset I} {f : I → ℕ} {i : I} (hi : i ∉ s) :
    clean i (∏ j ∈ s, g j ^ f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using h1 i
  | insert j t hjt ih =>
    rw [Finset.mem_insert, not_or] at hi
    rw [Finset.prod_insert hjt]
    exact clean_pow hdirty hi.1 (ih hi.2) (f j)

private lemma prod_inj {I A : Type*} [CancelCommMonoid A] {g : I → A} {clean : I → A → Prop}
    (h1 : ∀ i : I, clean i 1)
    (hdirty : ∀ (i j : I), i ≠ j → ∀ a : A, clean i a → clean i (g j * a))
    (havoid : ∀ (i : I) (a : A), ¬ clean i (g i * a))
    (s : Finset I) :
    Function.Injective (fun f : s → ℕ => ∏ i : s, g i.val ^ f i) := by
  intro f₁ f₂ heq
  funext ⟨i, hi⟩
  let g₁ : I → ℕ := fun j => if h : j ∈ s then f₁ ⟨j, h⟩ else 0
  let g₂ : I → ℕ := fun j => if h : j ∈ s then f₂ ⟨j, h⟩ else 0
  have hprod : ∏ j ∈ s, g j ^ g₁ j = ∏ j ∈ s, g j ^ g₂ j := by
    have h1' : ∏ j ∈ s, g j ^ g₁ j = ∏ j : s, g j.val ^ f₁ j := by
      rw [← Finset.prod_attach s (fun j => g j ^ g₁ j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [g₁, j.2]
    have h2' : ∏ j ∈ s, g j ^ g₂ j = ∏ j : s, g j.val ^ f₂ j := by
      rw [← Finset.prod_attach s (fun j => g j ^ g₂ j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [g₂, j.2]
    rw [h1', h2']
    exact heq
  have h1_split := Finset.mul_prod_erase s (fun j => g j ^ g₁ j) hi
  have h2_split := Finset.mul_prod_erase s (fun j => g j ^ g₂ j) hi
  have hsplit : g i ^ f₁ ⟨i, hi⟩ * ∏ j ∈ s.erase i, g j ^ g₁ j =
      g i ^ f₂ ⟨i, hi⟩ * ∏ j ∈ s.erase i, g j ^ g₂ j := by
    have hg1 : g₁ i = f₁ ⟨i, hi⟩ := by simp [g₁, hi]
    have hg2 : g₂ i = f₂ ⟨i, hi⟩ := by simp [g₂, hi]
    rw [← hg1, ← hg2, h1_split, h2_split, hprod]
  rcases lt_trichotomy (f₁ ⟨i, hi⟩) (f₂ ⟨i, hi⟩) with hlt | he | hgt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc] at hsplit
    have hcan := mul_left_cancel hsplit
    have hc : clean i (∏ j ∈ s.erase i, g j ^ g₁ j) :=
      clean_prod h1 hdirty (Finset.notMem_erase i s)
    rw [hcan] at hc
    exact False.elim (havoid i _ hc)
  · exact he
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
    rw [hk, add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc] at hsplit
    have hcan := mul_left_cancel hsplit
    have hc : clean i (∏ j ∈ s.erase i, g j ^ g₂ j) :=
      clean_prod h1 hdirty (Finset.notMem_erase i s)
    rw [← hcan] at hc
    exact False.elim (havoid i _ hc)

private lemma tsum_prod_finset {I : Type*} (F : I → ℕ → ENNReal) (s : Finset I) :
    (∑' f : s → ℕ, ∏ i : s, F i.val (f i)) = ∏ i ∈ s, ∑' n : ℕ, F i n := by
  induction s using Finset.induction_on with
  | empty =>
    have : Unique (({} : Finset I) → ℕ) :=
      ⟨⟨fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩,
        fun f => funext fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
    rw [tsum_eq_single (default : ({} : Finset I) → ℕ)
      (fun f hf => False.elim (hf (Subsingleton.elim f default)))]
    simp
  | insert j t hjt ih =>
    rw [Finset.prod_insert hjt, ← ih]
    let e : (↥(insert j t) → ℕ) ≃ ℕ × (↥t → ℕ) :=
      { toFun := fun f => (f ⟨j, Finset.mem_insert_self j t⟩,
          fun x => f ⟨x.val, Finset.mem_insert_of_mem x.property⟩)
        invFun := fun p x =>
          if h : x.val = j then p.1
          else p.2 ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left h⟩
        left_inv := fun f => by
          funext x
          by_cases hx : x.val = j
          · simp only [hx, ↓reduceDIte]
            congr 1; exact Subtype.ext hx.symm
          · simp only [hx, ↓reduceDIte]
        right_inv := fun ⟨n, g⟩ =>
          Prod.ext (by simp) (funext fun x => by
            have hx : x.val ≠ j := fun h => hjt (h ▸ x.property)
            simp [hx]) }
    rw [← e.symm.tsum_eq]
    have hbody : ∀ p : ℕ × (↥t → ℕ),
        (∏ i : ↥(insert j t), F i.val (e.symm p i)) =
          F j p.1 * ∏ i : ↥t, F i.val (p.2 i) := by
      intro ⟨n, g⟩
      have h1 : (∏ i : ↥(insert j t), F i.val (e.symm (n, g) i)) =
          ∏ i ∈ insert j t, F i (if h : i = j then n else if ht : i ∈ t then g ⟨i, ht⟩ else 0) := by
        rw [← Finset.prod_attach (insert j t)]
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hx : x.val = j
        · simp [e, hx]
        · have hxt : x.val ∈ t := (Finset.mem_insert.mp x.property).resolve_left hx
          simp [e, hx, hxt]
      rw [h1, Finset.prod_insert hjt]
      simp only [↓reduceDIte]
      congr 1
      rw [← Finset.prod_attach t]
      refine Finset.prod_congr rfl fun x _ => ?_
      have hx : x.val ≠ j := fun h => hjt (h ▸ x.property)
      simp [hx, x.property]
    simp_rw [hbody]
    rw [tsum_prod (f := fun (n : ℕ) (g : ↥t → ℕ) => F j n * ∏ i : ↥t, F i.val (g i))]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]

end ClosureEulerFreeAux

theorem Conjectures.Bsd.ClosureEulerFree : (by classical exact ∀ (I A : Type*) [CancelCommMonoid A] (g : I → A) (clean : I → A → Prop), (∀ i : I, clean i 1) → (∀ (i j : I), i ≠ j → ∀ a : A, clean i a → clean i (g j * a)) → (∀ (i : I) (a : A), ¬ clean i (g i * a)) → (∀ (p : A → Prop), p 1 → (∀ (i : I) (a : A), p a → p (g i * a)) → ∀ a : A, p a) → ∀ (χ : A →* ENNReal), HasProd (fun i : I => ∑' n : ℕ, (χ (g i)) ^ n) (∑' a : A, χ a)) := by
  classical
  intro I A _ g clean h1 hdirty havoid hgen χ
  let Φ : (s : Finset I) → (s → ℕ) → A := fun s f => ∏ i : s, g i.val ^ f i
  let U : Finset I → Set A := fun s => Set.range (Φ s)
  have hpiece : ∀ s : Finset I, (∏ i ∈ s, ∑' n : ℕ, (χ (g i)) ^ n) = ∑' a : U s, χ a.val := by
    intro s
    have hinj := ClosureEulerFreeAux.prod_inj h1 hdirty havoid s
    let eqv := Equiv.ofInjective (Φ s) hinj
    rw [← eqv.tsum_eq (fun a : U s => χ a.val)]
    have hbody : ∀ f : s → ℕ, χ (eqv f).val = ∏ i : s, (χ (g i.val)) ^ f i := by
      intro f
      change χ (∏ i : s, g i.val ^ f i) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => map_pow χ (g i.val) (f i)
    simp_rw [hbody]
    exact (ClosureEulerFreeAux.tsum_prod_finset (fun i n => (χ (g i)) ^ n) s).symm
  have hmono : ∀ {s t : Finset I}, s ⊆ t → U s ⊆ U t := by
    intro s t hst a ⟨f, hf⟩
    refine ⟨fun x => if h : x.val ∈ s then f ⟨x.val, h⟩ else 0, ?_⟩
    rw [← hf]
    change (∏ x : t, g x.val ^ (if h : x.val ∈ s then f ⟨x.val, h⟩ else 0)) =
      ∏ x : s, g x.val ^ f x
    have h1' : (∏ x : t, g x.val ^ (if h : x.val ∈ s then f ⟨x.val, h⟩ else 0)) =
        ∏ x ∈ t, (if h : x ∈ s then g x ^ f ⟨x, h⟩ else 1) := by
      rw [← Finset.prod_attach t]
      refine Finset.prod_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [h1', ← Finset.prod_subset hst (fun x _ hx => by simp [hx])]
    rw [← Finset.prod_attach s]
    refine Finset.prod_congr rfl fun x _ => by simp [x.2]
  have hcover : ∀ a : A, ∃ s : Finset I, a ∈ U s := by
    apply hgen
    · refine ⟨∅, fun x => False.elim (Finset.notMem_empty x.1 x.2), ?_⟩
      simp [Φ]
    · intro i a ⟨s, f, hf⟩
      refine ⟨insert i s, fun x =>
        if hx : x.val = i then (if hi : i ∈ s then f ⟨i, hi⟩ + 1 else 1)
        else f ⟨x.val, (Finset.mem_insert.mp x.2).resolve_left hx⟩, ?_⟩
      rw [← hf]
      change (∏ x : ↥(insert i s), g x.val ^ (if hx : x.val = i then (if hi : i ∈ s then f ⟨i, hi⟩ + 1 else 1)
        else f ⟨x.val, (Finset.mem_insert.mp x.2).resolve_left hx⟩)) = g i * ∏ x : s, g x.val ^ f x
      by_cases hi : i ∈ s
      · have hins : insert i s = s := Finset.insert_eq_of_mem hi
        have h1' : (∏ x : ↥(insert i s), g x.val ^ (if hx : x.val = i then (if hi : i ∈ s then f ⟨i, hi⟩ + 1 else 1)
            else f ⟨x.val, (Finset.mem_insert.mp x.2).resolve_left hx⟩)) =
            ∏ x ∈ insert i s, (if hx : x = i then g i ^ (f ⟨i, hi⟩ + 1) else if hxs : x ∈ s then g x ^ f ⟨x, hxs⟩ else 1) := by
          rw [← Finset.prod_attach (insert i s)]
          refine Finset.prod_congr rfl fun x _ => ?_
          by_cases hx : x.val = i
          · simp [hx, hi]
          · have hxs : x.val ∈ s := (Finset.mem_insert.mp x.2).resolve_left hx
            simp [hx, hxs]
        rw [h1', hins, ← Finset.mul_prod_erase s _ hi]
        simp only [↓reduceDIte, pow_succ', mul_assoc]
        congr 1
        have h2' : (∏ x : s, g x.val ^ f x) = ∏ x ∈ s, (if hxs : x ∈ s then g x ^ f ⟨x, hxs⟩ else 1) := by
          rw [← Finset.prod_attach s]
          refine Finset.prod_congr rfl fun x _ => by simp [x.2]
        rw [h2', ← Finset.mul_prod_erase s _ hi]
        simp only [hi, ↓reduceDIte]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        simp [hne]
      · have h1' : (∏ x : ↥(insert i s), g x.val ^ (if hx : x.val = i then (if hi : i ∈ s then f ⟨i, hi⟩ + 1 else 1)
            else f ⟨x.val, (Finset.mem_insert.mp x.2).resolve_left hx⟩)) =
            ∏ x ∈ insert i s, (if hx : x = i then g i else if hxs : x ∈ s then g x ^ f ⟨x, hxs⟩ else 1) := by
          rw [← Finset.prod_attach (insert i s)]
          refine Finset.prod_congr rfl fun x _ => ?_
          by_cases hx : x.val = i
          · simp [hx, hi]
          · have hxs : x.val ∈ s := (Finset.mem_insert.mp x.2).resolve_left hx
            simp [hx, hxs]
        rw [h1', Finset.prod_insert hi]
        simp only [↓reduceDIte]
        congr 1
        rw [← Finset.prod_attach s]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hne : x.val ≠ i := fun h => hi (h ▸ x.2)
        simp [hne, x.2]
  rw [HasProd, tendsto_order]
  constructor
  · intro b hb
    rw [ENNReal.tsum_eq_iSup_sum] at hb
    obtain ⟨F, hFb⟩ := lt_iSup_iff.mp hb
    let s₀ : Finset I := F.biUnion fun a => Classical.choose (hcover a)
    change ∀ᶠ s : Finset I in Filter.atTop, b < ∏ i ∈ s, ∑' n : ℕ, (χ (g i)) ^ n
    rw [Filter.eventually_atTop]
    refine ⟨s₀, fun s hs => lt_of_lt_of_le hFb ?_⟩
    rw [hpiece s]
    have hFU : ∀ a ∈ F, a ∈ U s := fun a ha =>
      hmono (le_trans (Finset.subset_biUnion_of_mem _ ha) hs) (Classical.choose_spec (hcover a))
    let F' : Finset (U s) := F.attach.map
      ⟨fun x => ⟨x.val, hFU x.val x.property⟩,
        fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hsum : ∑ a ∈ F, χ a = ∑ a ∈ F', χ a.val := by
      rw [Finset.sum_map, ← Finset.sum_attach F]
      rfl
    rw [hsum]
    exact ENNReal.sum_le_tsum F'
  · intro b hb
    refine Filter.Eventually.of_forall fun s => lt_of_le_of_lt ?_ hb
    rw [hpiece s]
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective χ
