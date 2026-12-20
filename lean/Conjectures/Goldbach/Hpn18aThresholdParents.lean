import Mathlib

namespace Hpn18aThresholdParentsAux

private def connP (A : Finset ℕ) (w : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → Prop :=
  Relation.EqvGen (fun x y => x ∈ A ∧ y ∈ A ∧ p x = y ∧ t ≤ w x y)

private def connG (A : Finset ℕ) (w : ℕ → ℕ → ℕ) (t : ℕ) : ℕ → ℕ → Prop :=
  Relation.EqvGen (fun x y => x ∈ A ∧ y ∈ A ∧ t ≤ w x y)

private lemma connP_equiv (A : Finset ℕ) (w : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (t : ℕ) :
    Equivalence (connP A w p t) :=
  Relation.EqvGen.is_equivalence _

private lemma connG_equiv (A : Finset ℕ) (w : ℕ → ℕ → ℕ) (t : ℕ) :
    Equivalence (connG A w t) :=
  Relation.EqvGen.is_equivalence _

private lemma connP_mono {A : Finset ℕ} {w : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {t₁ t₂ a b : ℕ}
    (ht : t₁ ≤ t₂) (h : connP A w p t₂ a b) : connP A w p t₁ a b := by
  induction h with
  | rel x y hxy =>
    exact Relation.EqvGen.rel x y ⟨hxy.1, hxy.2.1, hxy.2.2.1, le_trans ht hxy.2.2.2⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma connP_imp_connG {A : Finset ℕ} {w : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {t a b : ℕ}
    (h : connP A w p t a b) : connG A w t a b := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel x y ⟨hxy.1, hxy.2.1, hxy.2.2.2⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma connP_of_all_ge {A : Finset ℕ} {w : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {t a b : ℕ}
    (hall : ∀ x ∈ A, p x ≠ x → t ≤ w x (p x)) (h : connP A w p 0 a b) :
    connP A w p t a b := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨hxA, hyA, hpx, _⟩
    by_cases hxy_eq : x = y
    · rw [hxy_eq]
      exact Relation.EqvGen.refl y
    · have hne : p x ≠ x := by rw [hpx]; exact Ne.symm hxy_eq
      have hge : t ≤ w x y := by rw [← hpx]; exact hall x hxA hne
      exact Relation.EqvGen.rel x y ⟨hxA, hyA, hpx, hge⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma connP_of_connG_step {A : Finset ℕ} {w : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {t a b : ℕ}
    (hstep : ∀ x ∈ A, ∀ y ∈ A, t ≤ w x y → connP A w p t x y) (h : connG A w t a b) :
    connP A w p t a b := by
  induction h with
  | rel x y hxy => exact hstep x hxy.1 y hxy.2.1 hxy.2.2
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma connP_of_rel_imp {A : Finset ℕ} {w : ℕ → ℕ → ℕ} {p₁ p₂ : ℕ → ℕ} {t a b : ℕ}
    (hstep : ∀ x y, x ∈ A → y ∈ A → p₁ x = y → t ≤ w x y → connP A w p₂ t x y)
    (h : connP A w p₁ t a b) : connP A w p₂ t a b := by
  induction h with
  | rel x y hxy => exact hstep x y hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma reaches_imp_connP {A : Finset ℕ} {w : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {a b : ℕ}
    (h : Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ p x = y) a b) :
    connP A w p 0 a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl a
  | tail _ hstep ih =>
    exact Relation.EqvGen.trans _ _ _ ih
      (Relation.EqvGen.rel _ _ ⟨hstep.1, hstep.2.1, hstep.2.2, Nat.zero_le _⟩)

private noncomputable def comps (A : Finset ℕ) (R : ℕ → ℕ → Prop) : Finset (Finset ℕ) := by
  classical
  exact A.image (fun a => A.filter (fun b => R a b))

private lemma comps_card_congr {A : Finset ℕ} {R₁ R₂ : ℕ → ℕ → Prop}
    (h : ∀ a ∈ A, ∀ b ∈ A, R₁ a b ↔ R₂ a b) :
    (comps A R₁).card = (comps A R₂).card := by
  classical
  congr 1
  unfold comps
  refine Finset.image_congr fun a ha => ?_
  ext b
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hb, h1⟩
    exact ⟨hb, (h a ha b hb).mp h1⟩
  · rintro ⟨hb, h2⟩
    exact ⟨hb, (h a ha b hb).mpr h2⟩

private lemma comps_sum_card {A : Finset ℕ} {R : ℕ → ℕ → Prop} (hR : Equivalence R) :
    (∑ C ∈ comps A R, C.card) = A.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (comps A R : Set (Finset ℕ)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe] at hC₁ hC₂
    unfold comps at hC₁ hC₂
    rcases Finset.mem_image.mp hC₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨a₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro x hx1 hx2
    apply hne
    have h1 : R a₁ x := (Finset.mem_filter.mp hx1).2
    have h2 : R a₂ x := (Finset.mem_filter.mp hx2).2
    have h12 : R a₁ a₂ := hR.trans h1 (hR.symm h2)
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hr⟩
      exact ⟨hy, hR.trans (hR.symm h12) hr⟩
    · rintro ⟨hy, hr⟩
      exact ⟨hy, hR.trans h12 hr⟩
  have hbi : (comps A R).biUnion id = A := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨C, hC, hxC⟩
      unfold comps at hC
      rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp hxC).1
    · intro hx
      refine ⟨A.filter (fun b => R x b), ?_, Finset.mem_filter.mpr ⟨hx, hR.refl x⟩⟩
      exact Finset.mem_image_of_mem (fun a => A.filter (fun b => R a b)) hx
  have hcard := Finset.card_biUnion hdisj
  rw [hbi] at hcard
  simpa using hcard.symm

private lemma comps_merge_card {A : Finset ℕ} {R R' : ℕ → ℕ → Prop}
    (hR : Equivalence R) {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (hnuv : ¬ R u v)
    (hR' : ∀ x y, R' x y ↔ R x y ∨ (R x u ∧ R y v) ∨ (R x v ∧ R y u)) :
    (comps A R').card + 1 = (comps A R).card := by
  classical
  let cls : (ℕ → ℕ → Prop) → ℕ → Finset ℕ := fun Q a => A.filter (fun b => Q a b)
  let Cu := cls R u
  let Cv := cls R v
  have hCu_mem : Cu ∈ comps A R := Finset.mem_image_of_mem (cls R) hu
  have hCv_mem : Cv ∈ comps A R := Finset.mem_image_of_mem (cls R) hv
  have hCu_ne_Cv : Cu ≠ Cv := by
    intro h
    have hu_in : u ∈ Cu := Finset.mem_filter.mpr ⟨hu, hR.refl u⟩
    rw [h] at hu_in
    exact hnuv (hR.symm (Finset.mem_filter.mp hu_in).2)
  have hcls_eq : ∀ a ∈ A, cls R' a =
      if R a u ∨ R a v then Cu ∪ Cv else cls R a := by
    intro a _
    split_ifs with h
    · ext b
      simp only [cls, Cu, Cv, Finset.mem_union, Finset.mem_filter, hR']
      constructor
      · rintro ⟨hb, h1 | ⟨_, hbv⟩ | ⟨_, hbu⟩⟩
        · rcases h with hau | hav
          · exact Or.inl ⟨hb, hR.trans (hR.symm hau) h1⟩
          · exact Or.inr ⟨hb, hR.trans (hR.symm hav) h1⟩
        · exact Or.inr ⟨hb, hR.symm hbv⟩
        · exact Or.inl ⟨hb, hR.symm hbu⟩
      · rintro (⟨hb, hub⟩ | ⟨hb, hvb⟩)
        · rcases h with hau | hav
          · exact ⟨hb, Or.inl (hR.trans hau hub)⟩
          · exact ⟨hb, Or.inr (Or.inr ⟨hav, hR.symm hub⟩)⟩
        · rcases h with hau | hav
          · exact ⟨hb, Or.inr (Or.inl ⟨hau, hR.symm hvb⟩)⟩
          · exact ⟨hb, Or.inl (hR.trans hav hvb)⟩
    · have hnau : ¬ R a u := fun h' => h (Or.inl h')
      have hnav : ¬ R a v := fun h' => h (Or.inr h')
      ext b
      simp only [cls, Finset.mem_filter, hR']
      constructor
      · rintro ⟨hb, h1 | ⟨hau, _⟩ | ⟨hav, _⟩⟩
        · exact ⟨hb, h1⟩
        · exact absurd hau hnau
        · exact absurd hav hnav
      · rintro ⟨hb, h1⟩
        exact ⟨hb, Or.inl h1⟩
  have hcomps_eq : comps A R' = insert (Cu ∪ Cv) (((comps A R).erase Cu).erase Cv) := by
    ext C
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hC
      unfold comps at hC
      rcases Finset.mem_image.mp hC with ⟨a, ha, rfl⟩
      change cls R' a = Cu ∪ Cv ∨ cls R' a ≠ Cv ∧ cls R' a ≠ Cu ∧ cls R' a ∈ comps A R
      rw [hcls_eq a ha]
      split_ifs with h
      · exact Or.inl rfl
      · have hnau : ¬ R a u := fun h' => h (Or.inl h')
        have hnav : ¬ R a v := fun h' => h (Or.inr h')
        refine Or.inr ⟨?_, ?_, Finset.mem_image_of_mem (cls R) ha⟩
        · intro heq
          have ha_in : a ∈ cls R a := Finset.mem_filter.mpr ⟨ha, hR.refl a⟩
          rw [heq] at ha_in
          exact hnav (hR.symm (Finset.mem_filter.mp ha_in).2)
        · intro heq
          have ha_in : a ∈ cls R a := Finset.mem_filter.mpr ⟨ha, hR.refl a⟩
          rw [heq] at ha_in
          exact hnau (hR.symm (Finset.mem_filter.mp ha_in).2)
    · rintro (rfl | ⟨hC_ne_v, hC_ne_u, hC_mem⟩)
      · have hcu : cls R' u = Cu ∪ Cv := by
          rw [hcls_eq u hu]
          simp [hR.refl u]
        rw [← hcu]
        exact Finset.mem_image_of_mem (cls R') hu
      · unfold comps at hC_mem
        rcases Finset.mem_image.mp hC_mem with ⟨a, ha, rfl⟩
        have hnau : ¬ R a u := by
          intro hau
          apply hC_ne_u
          ext b
          simp only [Cu, cls, Finset.mem_filter]
          exact ⟨fun ⟨hb, hr⟩ => ⟨hb, hR.trans (hR.symm hau) hr⟩,
                 fun ⟨hb, hr⟩ => ⟨hb, hR.trans hau hr⟩⟩
        have hnav : ¬ R a v := by
          intro hav
          apply hC_ne_v
          ext b
          simp only [Cv, cls, Finset.mem_filter]
          exact ⟨fun ⟨hb, hr⟩ => ⟨hb, hR.trans (hR.symm hav) hr⟩,
                 fun ⟨hb, hr⟩ => ⟨hb, hR.trans hav hr⟩⟩
        have hca : cls R' a = cls R a := by
          rw [hcls_eq a ha]
          simp [hnau, hnav]
        change cls R a ∈ comps A R'
        rw [← hca]
        exact Finset.mem_image_of_mem (cls R') ha
  have hnot_mem : Cu ∪ Cv ∉ ((comps A R).erase Cu).erase Cv := by
    intro h
    rw [Finset.mem_erase, Finset.mem_erase] at h
    rcases h with ⟨_, _, hmem⟩
    unfold comps at hmem
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha_eq⟩
    have hu_in : u ∈ Cu ∪ Cv := Finset.mem_union_left Cv (Finset.mem_filter.mpr ⟨hu, hR.refl u⟩)
    rw [← ha_eq] at hu_in
    have hau : R a u := (Finset.mem_filter.mp hu_in).2
    have hv_in : v ∈ Cu ∪ Cv := Finset.mem_union_right Cu (Finset.mem_filter.mpr ⟨hv, hR.refl v⟩)
    rw [← ha_eq] at hv_in
    have hav : R a v := (Finset.mem_filter.mp hv_in).2
    exact hnuv (hR.trans (hR.symm hau) hav)
  have hCv_in_erase : Cv ∈ (comps A R).erase Cu :=
    Finset.mem_erase.mpr ⟨hCu_ne_Cv.symm, hCv_mem⟩
  rw [hcomps_eq, Finset.card_insert_of_notMem hnot_mem,
    Finset.card_erase_of_mem hCv_in_erase, Finset.card_erase_of_mem hCu_mem]
  have h2 : 2 ≤ (comps A R).card := by
    have hsub : ({Cu, Cv} : Finset (Finset ℕ)) ⊆ comps A R := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hCu_ne_Cv] at hle
    exact hle
  omega

private lemma upper_bound_ok (A : Finset ℕ) (w : ℕ → ℕ → ℕ) (q h : ℕ → ℕ) (t : ℕ)
    (hq : ∀ a ∈ A, q a = a ∨ (q a ∈ A ∧ h (q a) < h a)) :
    (A.filter (fun a => q a ≠ a ∧ t ≤ w a (q a))).card + (comps A (connG A w t)).card ≤
      A.card := by
  classical
  let F := A.filter (fun a => q a ≠ a ∧ t ≤ w a (q a))
  have hC_bound : ∀ C ∈ comps A (connG A w t), (C ∩ F).card + 1 ≤ C.card := by
    intro C hC
    unfold comps at hC
    rcases Finset.mem_image.mp hC with ⟨a₀, ha₀, rfl⟩
    have hne : (A.filter (fun b => connG A w t a₀ b)).Nonempty :=
      ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, Relation.EqvGen.refl a₀⟩⟩
    obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image _ h hne
    have hm_not : m ∉ A.filter (fun b => connG A w t a₀ b) ∩ F := by
      intro hmem
      have hmF : m ∈ F := (Finset.mem_inter.mp hmem).2
      have hmA : m ∈ A := (Finset.mem_filter.mp hmF).1
      have hqm_ne : q m ≠ m := (Finset.mem_filter.mp hmF).2.1
      have hwt : t ≤ w m (q m) := (Finset.mem_filter.mp hmF).2.2
      rcases hq m hmA with heq | ⟨hqmA, hlt⟩
      · exact hqm_ne heq
      · have hconn_m : connG A w t a₀ m := (Finset.mem_filter.mp hm_mem).2
        have hconn_qm : connG A w t a₀ (q m) :=
          Relation.EqvGen.trans _ _ _ hconn_m (Relation.EqvGen.rel m (q m) ⟨hmA, hqmA, hwt⟩)
        have hqm_in : q m ∈ A.filter (fun b => connG A w t a₀ b) :=
          Finset.mem_filter.mpr ⟨hqmA, hconn_qm⟩
        have hle := hm_min (q m) hqm_in
        omega
    have hsub : insert m (A.filter (fun b => connG A w t a₀ b) ∩ F) ⊆
        A.filter (fun b => connG A w t a₀ b) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hm_mem
      · exact (Finset.mem_inter.mp hx').1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hm_not] at hcard
    exact hcard
  have hsum_inter : (∑ C ∈ comps A (connG A w t), (C ∩ F).card) = F.card := by
    have hdisj : Set.PairwiseDisjoint (comps A (connG A w t) : Set (Finset ℕ)) (fun C => C ∩ F) := by
      intro C₁ hC₁ C₂ hC₂ hne
      rw [Finset.mem_coe] at hC₁ hC₂
      unfold comps at hC₁ hC₂
      rcases Finset.mem_image.mp hC₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨a₂, _, rfl⟩
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      apply hne
      have h1 : connG A w t a₁ x := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).1).2
      have h2 : connG A w t a₂ x := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).1).2
      have h12 : connG A w t a₁ a₂ :=
        Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hy, hr⟩ => ⟨hy, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h12) hr⟩,
             fun ⟨hy, hr⟩ => ⟨hy, Relation.EqvGen.trans _ _ _ h12 hr⟩⟩
    have hbi : (comps A (connG A w t)).biUnion (fun C => C ∩ F) = F := by
      ext x
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨_, _, hxCF⟩
        exact (Finset.mem_inter.mp hxCF).2
      · intro hxF
        have hxA : x ∈ A := (Finset.mem_filter.mp hxF).1
        refine ⟨A.filter (fun b => connG A w t x b),
          Finset.mem_image_of_mem (fun a => A.filter (fun b => connG A w t a b)) hxA,
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hxA, Relation.EqvGen.refl x⟩, hxF⟩⟩
    rw [← Finset.card_biUnion hdisj, hbi]
  have hsum_le :
      (∑ C ∈ comps A (connG A w t), ((C ∩ F).card + 1)) ≤
        ∑ C ∈ comps A (connG A w t), C.card :=
    Finset.sum_le_sum hC_bound
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_inter,
    comps_sum_card (connG_equiv A w t)] at hsum_le
  exact hsum_le

private lemma reroot (A : Finset ℕ) (w : ℕ → ℕ → ℕ)
    (hw : ∀ a ∈ A, ∀ b ∈ A, w a b = w b a) :
    ∀ (m : ℕ) (p h : ℕ → ℕ) (u : ℕ),
      (∀ a ∈ A, p a = a ∨ (p a ∈ A ∧ h (p a) < h a)) →
      u ∈ A → h u ≤ m →
      ∃ (p' h' : ℕ → ℕ),
        (∀ a ∈ A, p' a = a ∨ (p' a ∈ A ∧ h' (p' a) < h' a)) ∧
        p' u = u ∧
        (∀ a ∈ A, h u < h a → p' a = p a) ∧
        (∀ t : ℕ, (A.filter (fun a => p' a ≠ a ∧ t ≤ w a (p' a))).card =
                  (A.filter (fun a => p a ≠ a ∧ t ≤ w a (p a))).card) ∧
        (∀ t a b, connP A w p' t a b ↔ connP A w p t a b) ∧
        (∀ a ∈ A, p' a ≠ a → ∃ b ∈ A, p b ≠ b ∧ w a (p' a) = w b (p b)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro p h u hp hu hle
    have hpu : p u = u := by
      rcases hp u hu with heq | ⟨_, hlt⟩
      · exact heq
      · omega
    exact ⟨p, h, hp, hpu, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => Iff.rfl,
      fun a ha hne => ⟨a, ha, hne, rfl⟩⟩
  | succ m ih =>
    intro p h u hp hu hle
    by_cases hpu : p u = u
    · exact ⟨p, h, hp, hpu, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => Iff.rfl,
        fun a ha hne => ⟨a, ha, hne, rfl⟩⟩
    · rcases hp u hu with heq | ⟨hvA, hlt_v⟩
      · exact absurd heq hpu
      · set v := p u
        have huv : u ≠ v := fun heq => hpu heq.symm
        obtain ⟨p₁, h₁, hp₁, hp₁v, hpres₁, hcard₁, hconn₁, hedge₁⟩ :=
          ih p h v hp hvA (by omega)
        have hp₁u : p₁ u = v := hpres₁ u hu hlt_v
        let p₂ : ℕ → ℕ := fun z => if z = u then u else if z = v then u else p₁ z
        let h₂ : ℕ → ℕ := fun z => if z = u then 0 else if z = v then 1 else h₁ z + 2
        have hp₂u : p₂ u = u := by simp [p₂]
        have hp₂v : p₂ v = u := by simp [p₂, huv.symm]
        have hp₂ : ∀ a ∈ A, p₂ a = a ∨ (p₂ a ∈ A ∧ h₂ (p₂ a) < h₂ a) := by
          intro a ha
          by_cases hau : a = u
          · rw [hau]
            exact Or.inl hp₂u
          · by_cases hav : a = v
            · rw [hav, hp₂v]
              right
              refine ⟨hu, ?_⟩
              simp [h₂, huv.symm]
            · have hp₂a : p₂ a = p₁ a := by simp [p₂, hau, hav]
              rw [hp₂a]
              rcases hp₁ a ha with heq | ⟨hp1A, hlt1⟩
              · exact Or.inl heq
              · right
                refine ⟨hp1A, ?_⟩
                have hh2a : h₂ a = h₁ a + 2 := by simp [h₂, hau, hav]
                rw [hh2a]
                dsimp [h₂]
                split_ifs <;> omega
        have hpres₂ : ∀ a ∈ A, h u < h a → p₂ a = p a := by
          intro a ha hgt
          have hau : a ≠ u := fun h' => by rw [h'] at hgt; omega
          have hav : a ≠ v := fun h' => by rw [h'] at hgt; omega
          have hgt_v : h v < h a := lt_trans hlt_v hgt
          have : p₂ a = p₁ a := by simp [p₂, hau, hav]
          rw [this, hpres₁ a ha hgt_v]
        have hcard₂ : ∀ t : ℕ,
            (A.filter (fun a => p₂ a ≠ a ∧ t ≤ w a (p₂ a))).card =
            (A.filter (fun a => p a ≠ a ∧ t ≤ w a (p a))).card := by
          intro t
          rw [← hcard₁ t]
          refine Finset.card_bij (fun a _ => if a = v then u else a) ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter] at ha ⊢
            rcases ha with ⟨haA, hne, hwt⟩
            have hau : a ≠ u := fun h' => hne (by rw [h', hp₂u])
            by_cases hav : a = v
            · rw [hav, hp₂v] at hwt
              simp only [hav, ↓reduceIte]
              refine ⟨hu, ?_, ?_⟩
              · rw [hp₁u]
                exact huv.symm
              · rw [hp₁u, hw u hu v hvA]
                exact hwt
            · simp only [hav, ↓reduceIte]
              have hp₂a : p₂ a = p₁ a := by simp [p₂, hau, hav]
              rw [hp₂a] at hne hwt
              exact ⟨haA, hne, hwt⟩
          · intro a₁ ha₁ a₂ ha₂ heq
            simp only [Finset.mem_filter] at ha₁ ha₂
            have ha₁u : a₁ ≠ u := fun h' => ha₁.2.1 (by rw [h', hp₂u])
            have ha₂u : a₂ ≠ u := fun h' => ha₂.2.1 (by rw [h', hp₂u])
            by_cases h1 : a₁ = v <;> by_cases h2 : a₂ = v
            · rw [h1, h2]
            · simp only [h1, h2, ↓reduceIte] at heq
              exact absurd heq.symm ha₂u
            · simp only [h1, h2, ↓reduceIte] at heq
              exact absurd heq ha₁u
            · simp only [h1, h2, ↓reduceIte] at heq
              exact heq
          · intro b hb
            simp only [Finset.mem_filter] at hb
            rcases hb with ⟨hbA, hne, hwt⟩
            have hbv : b ≠ v := fun h' => hne (by rw [h', hp₁v])
            by_cases hbu : b = u
            · rw [hbu, hp₁u] at hwt
              refine ⟨v, ?_, by simp [hbu]⟩
              simp only [Finset.mem_filter, hp₂v]
              refine ⟨hvA, huv, ?_⟩
              rw [hw v hvA u hu]
              exact hwt
            · refine ⟨b, ?_, by simp [hbv]⟩
              simp only [Finset.mem_filter]
              have hp₂b : p₂ b = p₁ b := by simp [p₂, hbu, hbv]
              rw [hp₂b]
              exact ⟨hbA, hne, hwt⟩
        have hconn₂ : ∀ t a b, connP A w p₂ t a b ↔ connP A w p t a b := by
          intro t a b
          rw [← hconn₁ t a b]
          constructor
          · exact connP_of_rel_imp fun x y hxA hyA hpx hwt => by
              by_cases hxu : x = u
              · rw [hxu, hp₂u] at hpx
                rw [hxu, ← hpx]
                exact Relation.EqvGen.refl u
              · by_cases hxv : x = v
                · rw [hxv, hp₂v] at hpx
                  rw [hxv, ← hpx] at hwt ⊢
                  rw [hw v hvA u hu] at hwt
                  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel u v ⟨hu, hvA, hp₁u, hwt⟩)
                · have hp₂x : p₂ x = p₁ x := by simp [p₂, hxu, hxv]
                  rw [hp₂x] at hpx
                  exact Relation.EqvGen.rel x y ⟨hxA, hyA, hpx, hwt⟩
          · exact connP_of_rel_imp fun x y hxA hyA hpx hwt => by
              by_cases hxu : x = u
              · rw [hxu, hp₁u] at hpx
                rw [hxu, ← hpx] at hwt ⊢
                rw [hw u hu v hvA] at hwt
                exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel v u ⟨hvA, hu, hp₂v, hwt⟩)
              · by_cases hxv : x = v
                · rw [hxv, hp₁v] at hpx
                  rw [hxv, ← hpx]
                  exact Relation.EqvGen.refl v
                · have hp₂x : p₂ x = p₁ x := by simp [p₂, hxu, hxv]
                  exact Relation.EqvGen.rel x y ⟨hxA, hyA, hp₂x.trans hpx, hwt⟩
        have hedge₂ : ∀ a ∈ A, p₂ a ≠ a → ∃ b ∈ A, p b ≠ b ∧ w a (p₂ a) = w b (p b) := by
          intro a ha hne
          have hau : a ≠ u := fun h' => hne (by rw [h', hp₂u])
          by_cases hav : a = v
          · rw [hav, hp₂v]
            obtain ⟨b, hbA, hpb, hwb⟩ := hedge₁ u hu (by rw [hp₁u]; exact huv.symm)
            refine ⟨b, hbA, hpb, ?_⟩
            rw [hw v hvA u hu, ← hp₁u, hwb]
          · have hp₂a : p₂ a = p₁ a := by simp [p₂, hau, hav]
            rw [hp₂a] at hne ⊢
            exact hedge₁ a ha hne
        exact ⟨p₂, h₂, hp₂, hp₂u, hpres₂, hcard₂, hconn₂, hedge₂⟩

private lemma kruskal_build (A : Finset ℕ) (w : ℕ → ℕ → ℕ)
    (hw : ∀ a ∈ A, ∀ b ∈ A, w a b = w b a) :
    ∀ (n : ℕ) (p h : ℕ → ℕ),
      (comps A (connP A w p 0)).card ≤ n →
      (∀ a ∈ A, p a = a ∨ (p a ∈ A ∧ h (p a) < h a)) →
      (∀ x ∈ A, p x ≠ x → ∀ a ∈ A, ∀ b ∈ A, ¬ connP A w p 0 a b → w a b ≤ w x (p x)) →
      (∀ a ∈ A, ∀ b ∈ A, connP A w p 0 a b → connP A w p (w a b) a b) →
      (∀ t : ℕ, (A.filter (fun a => p a ≠ a ∧ t ≤ w a (p a))).card +
                  (comps A (connP A w p t)).card = A.card) →
      ∃ (p' h' : ℕ → ℕ),
        (∀ a ∈ A, p' a = a ∨ (p' a ∈ A ∧ h' (p' a) < h' a)) ∧
        (∀ t : ℕ, (A.filter (fun a => p' a ≠ a ∧ t ≤ w a (p' a))).card +
                    (comps A (connG A w t)).card = A.card) := by
  classical
  intro n
  induction n with
  | zero =>
    intro p h hcn hp _ hI2 hI3
    have hall : ∀ a ∈ A, ∀ b ∈ A, connP A w p 0 a b := by
      intro a ha
      have hmem : A.filter (fun b => connP A w p 0 a b) ∈ comps A (connP A w p 0) :=
        Finset.mem_image_of_mem _ ha
      have hpos : 0 < (comps A (connP A w p 0)).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    refine ⟨p, h, hp, fun t => ?_⟩
    have heq : ∀ a ∈ A, ∀ b ∈ A, connP A w p t a b ↔ connG A w t a b := by
      intro a _ b _
      refine ⟨connP_imp_connG, connP_of_connG_step fun x hx y hy hwt => ?_⟩
      exact connP_mono hwt (hI2 x hx y hy (hall x hx y hy))
    rw [← comps_card_congr heq]
    exact hI3 t
  | succ n ih =>
    intro p h hcn hp hI1 hI2 hI3
    let U := (A ×ˢ A).filter (fun z => ¬ connP A w p 0 z.1 z.2)
    by_cases hU : U.Nonempty
    · obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ := Finset.exists_max_image U (fun z => w z.1 z.2) hU
      have hu : u ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp huv_mem).1).1
      have hv : v ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp huv_mem).1).2
      have hnuv : ¬ connP A w p 0 u v := (Finset.mem_filter.mp huv_mem).2
      have hmax : ∀ a ∈ A, ∀ b ∈ A, ¬ connP A w p 0 a b → w a b ≤ w u v := by
        intro a ha b hb hnab
        have hmem : (a, b) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hnab⟩
        exact huv_max (a, b) hmem
      obtain ⟨p₁, h₁, hp₁, hp₁u, _, hcard₁, hconn₁, hedge₁⟩ := reroot A w hw (h u) p h u hp hu le_rfl
      have hnuv₁ : ¬ connP A w p₁ 0 u v := fun h' => hnuv ((hconn₁ 0 u v).mp h')
      have huv_ne : u ≠ v := fun h' => hnuv₁ (h' ▸ Relation.EqvGen.refl u)
      let reaches : ℕ → Prop := fun z =>
        Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ p₁ x = y) z u
      have hreaches_step : ∀ z ∈ A, z ≠ u → p₁ z ∈ A → (reaches z ↔ reaches (p₁ z)) := by
        intro z hz hzu hp1z
        constructor
        · intro hr
          cases hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact absurd rfl hzu
          | head hstep hrest _ =>
            rw [hstep.2.2]
            exact hrest
        · intro hr
          exact Relation.ReflTransGen.head ⟨hz, hp1z, rfl⟩ hr
      have hv_not_reaches : ¬ reaches v := fun hrv =>
        hnuv₁ (Relation.EqvGen.symm _ _ (reaches_imp_connP hrv))
      let p₂ : ℕ → ℕ := fun z => if z = u then v else p₁ z
      let h₂ : ℕ → ℕ := fun z => if reaches z then h₁ z + (h₁ v + 1) else h₁ z
      have hp₂u : p₂ u = v := by simp [p₂]
      have hp₂ : ∀ a ∈ A, p₂ a = a ∨ (p₂ a ∈ A ∧ h₂ (p₂ a) < h₂ a) := by
        intro a ha
        by_cases hau : a = u
        · rw [hau, hp₂u]
          right
          refine ⟨hv, ?_⟩
          have hu_r : reaches u := Relation.ReflTransGen.refl
          simp only [h₂, hv_not_reaches, hu_r, ↓reduceIte]
          omega
        · have hp₂a : p₂ a = p₁ a := by simp [p₂, hau]
          rw [hp₂a]
          rcases hp₁ a ha with heq | ⟨hp1A, hlt1⟩
          · exact Or.inl heq
          · right
            refine ⟨hp1A, ?_⟩
            have hr_iff := hreaches_step a ha hau hp1A
            dsimp [h₂]
            by_cases hra : reaches a
            · have hrp : reaches (p₁ a) := hr_iff.mp hra
              simp only [hra, hrp, ↓reduceIte]
              omega
            · have hrp : ¬ reaches (p₁ a) := fun h' => hra (hr_iff.mpr h')
              simp only [hra, hrp, ↓reduceIte]
              exact hlt1
      have hconn₂_imp : ∀ t a b, connP A w p₁ t a b → connP A w p₂ t a b := by
        intro t a b
        exact connP_of_rel_imp fun x y hxA hyA hpx hwt => by
          by_cases hxu : x = u
          · rw [hxu, hp₁u] at hpx
            rw [hxu, ← hpx]
            exact Relation.EqvGen.refl u
          · exact Relation.EqvGen.rel x y ⟨hxA, hyA, by simp [p₂, hxu, hpx], hwt⟩
      have hI1' : ∀ x ∈ A, p₂ x ≠ x → ∀ a ∈ A, ∀ b ∈ A, ¬ connP A w p₂ 0 a b → w a b ≤ w x (p₂ x) := by
        intro x hx hne a ha b hb hnab₂
        have hnab : ¬ connP A w p 0 a b := fun h' =>
          hnab₂ (hconn₂_imp 0 a b ((hconn₁ 0 a b).mpr h'))
        by_cases hxu : x = u
        · rw [hxu, hp₂u]
          exact hmax a ha b hb hnab
        · have hp₂x : p₂ x = p₁ x := by simp [p₂, hxu]
          rw [hp₂x] at hne ⊢
          obtain ⟨y, hyA, hpy, hwy⟩ := hedge₁ x hx hne
          rw [hwy]
          exact hI1 y hyA hpy a ha b hb hnab
      have hI2' : ∀ a ∈ A, ∀ b ∈ A, connP A w p₂ 0 a b → connP A w p₂ (w a b) a b := by
        intro a ha b hb hab₂
        by_cases hab : connP A w p 0 a b
        · exact hconn₂_imp (w a b) a b ((hconn₁ (w a b) a b).mpr (hI2 a ha b hb hab))
        · apply connP_of_all_ge _ hab₂
          intro x hx hne
          by_cases hxu : x = u
          · rw [hxu, hp₂u]
            exact hmax a ha b hb hab
          · have hp₂x : p₂ x = p₁ x := by simp [p₂, hxu]
            rw [hp₂x] at hne ⊢
            obtain ⟨y, hyA, hpy, hwy⟩ := hedge₁ x hx hne
            rw [hwy]
            exact hI1 y hyA hpy a ha b hb hab
      have hstep_t : ∀ t : ℕ,
          (A.filter (fun a => p₂ a ≠ a ∧ t ≤ w a (p₂ a))).card +
            (comps A (connP A w p₂ t)).card = A.card ∧
          (t ≤ w u v → (comps A (connP A w p₂ t)).card + 1 = (comps A (connP A w p₁ t)).card) := by
        intro t
        have hI3₁ : (A.filter (fun a => p₁ a ≠ a ∧ t ≤ w a (p₁ a))).card +
            (comps A (connP A w p₁ t)).card = A.card := by
          rw [hcard₁ t, comps_card_congr (fun a _ b _ => hconn₁ t a b)]
          exact hI3 t
        by_cases hwt : t ≤ w u v
        · have hF_eq : A.filter (fun a => p₂ a ≠ a ∧ t ≤ w a (p₂ a)) =
              insert u (A.filter (fun a => p₁ a ≠ a ∧ t ≤ w a (p₁ a))) := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_filter]
            by_cases hxu : x = u
            · rw [hxu, hp₂u, hp₁u]
              simp [hu, huv_ne.symm, hwt]
            · simp [p₂, hxu]
          have hu_not : u ∉ A.filter (fun a => p₁ a ≠ a ∧ t ≤ w a (p₁ a)) := by
            simp [hp₁u]
          have hcard_inc : (A.filter (fun a => p₂ a ≠ a ∧ t ≤ w a (p₂ a))).card =
              (A.filter (fun a => p₁ a ≠ a ∧ t ≤ w a (p₁ a))).card + 1 := by
            rw [hF_eq, Finset.card_insert_of_notMem hu_not]
          have hnuv_t : ¬ connP A w p₁ t u v := fun h' => hnuv₁ (connP_mono (Nat.zero_le t) h')
          have hconn_merge : ∀ x y, connP A w p₂ t x y ↔
              connP A w p₁ t x y ∨
                (connP A w p₁ t x u ∧ connP A w p₁ t y v) ∨
                (connP A w p₁ t x v ∧ connP A w p₁ t y u) := by
            let R := connP A w p₁ t
            let R' : ℕ → ℕ → Prop := fun x y => R x y ∨ (R x u ∧ R y v) ∨ (R x v ∧ R y u)
            have hR : Equivalence R := connP_equiv A w p₁ t
            have hR'_eqv : Equivalence R' := by
              refine ⟨fun x => Or.inl (hR.refl x), ?_, ?_⟩
              · rintro x y (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact Or.inl (hR.symm h1)
                · exact Or.inr (Or.inr ⟨h2, h1⟩)
                · exact Or.inr (Or.inl ⟨h2, h1⟩)
              · rintro x y z (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩)
                · exact Or.inl (hR.trans h1 h3)
                · exact Or.inr (Or.inl ⟨hR.trans h1 h3, h4⟩)
                · exact Or.inr (Or.inr ⟨hR.trans h1 h3, h4⟩)
                · exact Or.inr (Or.inl ⟨h1, hR.trans (hR.symm h3) h2⟩)
                · exact Or.inr (Or.inl ⟨h1, h4⟩)
                · exact Or.inl (hR.trans h1 (hR.symm h4))
                · exact Or.inr (Or.inr ⟨h1, hR.trans (hR.symm h3) h2⟩)
                · exact Or.inl (hR.trans h1 (hR.symm h4))
                · exact Or.inr (Or.inr ⟨h1, h4⟩)
            intro x y
            constructor
            · intro hxy
              induction hxy with
              | rel a b hab =>
                rcases hab with ⟨haA, hbA, hpa, hwa⟩
                by_cases hau : a = u
                · rw [hau, hp₂u] at hpa
                  rw [hau, ← hpa]
                  exact Or.inr (Or.inl ⟨hR.refl u, hR.refl v⟩)
                · have hp₂a : p₂ a = p₁ a := by simp [p₂, hau]
                  rw [hp₂a] at hpa
                  exact Or.inl (Relation.EqvGen.rel a b ⟨haA, hbA, hpa, hwa⟩)
              | refl a => exact hR'_eqv.refl a
              | symm a b _ ih' => exact hR'_eqv.symm ih'
              | trans a b c _ _ ih1 ih2 => exact hR'_eqv.trans ih1 ih2
            · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hconn₂_imp t x y h1
              · have huv₂ : connP A w p₂ t u v :=
                  Relation.EqvGen.rel u v ⟨hu, hv, hp₂u, hwt⟩
                exact Relation.EqvGen.trans _ _ _ (hconn₂_imp t x u h1)
                  (Relation.EqvGen.trans _ _ _ huv₂ (Relation.EqvGen.symm _ _ (hconn₂_imp t y v h2)))
              · have huv₂ : connP A w p₂ t u v :=
                  Relation.EqvGen.rel u v ⟨hu, hv, hp₂u, hwt⟩
                exact Relation.EqvGen.trans _ _ _ (hconn₂_imp t x v h1)
                  (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ huv₂)
                    (Relation.EqvGen.symm _ _ (hconn₂_imp t y u h2)))
          have hdrop := comps_merge_card (connP_equiv A w p₁ t) hu hv hnuv_t hconn_merge
          exact ⟨by omega, fun _ => hdrop⟩
        · have hF_eq : A.filter (fun a => p₂ a ≠ a ∧ t ≤ w a (p₂ a)) =
              A.filter (fun a => p₁ a ≠ a ∧ t ≤ w a (p₁ a)) := by
            ext x
            simp only [Finset.mem_filter]
            by_cases hxu : x = u
            · rw [hxu, hp₂u, hp₁u]
              simp [hwt]
            · simp [p₂, hxu]
          have hconn_eq : ∀ a ∈ A, ∀ b ∈ A, connP A w p₂ t a b ↔ connP A w p₁ t a b := by
            intro a _ b _
            refine ⟨connP_of_rel_imp fun x y hxA hyA hpx hwa => ?_, hconn₂_imp t a b⟩
            by_cases hxu : x = u
            · rw [hxu, hp₂u] at hpx
              rw [hxu, ← hpx] at hwa
              exact absurd hwa hwt
            · have hp₂x : p₂ x = p₁ x := by simp [p₂, hxu]
              rw [hp₂x] at hpx
              exact Relation.EqvGen.rel x y ⟨hxA, hyA, hpx, hwa⟩
          rw [hF_eq, comps_card_congr hconn_eq]
          exact ⟨hI3₁, fun hle => absurd hle hwt⟩
      have hdrop0 : (comps A (connP A w p₂ 0)).card + 1 = (comps A (connP A w p 0)).card := by
        rw [← comps_card_congr (fun a _ b _ => hconn₁ 0 a b)]
        exact (hstep_t 0).2 (Nat.zero_le _)
      exact ih p₂ h₂ (by omega) hp₂ hI1' hI2' (fun t => (hstep_t t).1)
    · have hall : ∀ a ∈ A, ∀ b ∈ A, connP A w p 0 a b := by
        intro a ha b hb
        by_contra hnab
        exact hU ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hnab⟩⟩
      refine ⟨p, h, hp, fun t => ?_⟩
      have heq : ∀ a ∈ A, ∀ b ∈ A, connP A w p t a b ↔ connG A w t a b := by
        intro a _ b _
        refine ⟨connP_imp_connG, connP_of_connG_step fun x hx y hy hwt => ?_⟩
        exact connP_mono hwt (hI2 x hx y hy (hall x hx y hy))
      rw [← comps_card_congr heq]
      exact hI3 t

private lemma layer_cake (A : Finset ℕ) (w : ℕ → ℕ → ℕ) (q h : ℕ → ℕ) (M : ℕ)
    (hq : ∀ a ∈ A, q a = a ∨ (q a ∈ A ∧ h (q a) < h a))
    (hM : ∀ a ∈ A, ∀ b ∈ A, w a b ≤ M) :
    (∑ a ∈ A.filter (fun a => q a ≠ a), w a (q a)) =
      ∑ t ∈ Finset.Icc 1 M, (A.filter (fun a => q a ≠ a ∧ t ≤ w a (q a))).card := by
  classical
  have hinner : ∀ a ∈ A.filter (fun a => q a ≠ a),
      w a (q a) = ∑ t ∈ Finset.Icc 1 M, if t ≤ w a (q a) then 1 else 0 := by
    intro a ha
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have hne : q a ≠ a := (Finset.mem_filter.mp ha).2
    have hqaA : q a ∈ A := by
      rcases hq a haA with heq | ⟨h1, _⟩
      · exact absurd heq hne
      · exact h1
    have hleM : w a (q a) ≤ M := hM a haA (q a) hqaA
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.Icc 1 M).filter (fun t => t ≤ w a (q a)) = Finset.Icc 1 (w a (q a)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  calc
    (∑ a ∈ A.filter (fun a => q a ≠ a), w a (q a))
      = ∑ a ∈ A.filter (fun a => q a ≠ a),
          ∑ t ∈ Finset.Icc 1 M, if t ≤ w a (q a) then 1 else 0 :=
          Finset.sum_congr rfl hinner
    _ = ∑ t ∈ Finset.Icc 1 M,
          ∑ a ∈ A.filter (fun a => q a ≠ a), if t ≤ w a (q a) then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ t ∈ Finset.Icc 1 M, (A.filter (fun a => q a ≠ a ∧ t ≤ w a (q a))).card := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_filter]

end Hpn18aThresholdParentsAux

theorem Conjectures.Goldbach.Hpn18aThresholdParents : (by
  classical
  exact
    ∀ (A : Finset ℕ) (w : ℕ → ℕ → ℕ), (∀ a ∈ A, ∀ b ∈ A, w a b = w b a) →
    let ok := fun p : ℕ → ℕ => ∃ h : ℕ → ℕ,
      ∀ a ∈ A, p a = a ∨ (p a ∈ A ∧ h (p a) < h a)
    let N := fun (p : ℕ → ℕ) (t : ℕ) =>
      (A.filter (fun a => p a ≠ a ∧ t ≤ w a (p a))).card
    let W := fun p : ℕ → ℕ => ∑ a ∈ A.filter (fun a => p a ≠ a), w a (p a)
    ∃ p, ok p ∧ ∀ q, ok q → W q ≤ W p ∧ (∀ t, N q t ≤ N p t) ∧
      (W q = W p → ∀ t, 0 < t → N q t = N p t)) := by
  classical
  intro A w hw
  dsimp only
  let ok := fun p : ℕ → ℕ => ∃ h : ℕ → ℕ,
    ∀ a ∈ A, p a = a ∨ (p a ∈ A ∧ h (p a) < h a)
  let N := fun (p : ℕ → ℕ) (t : ℕ) =>
    (A.filter (fun a => p a ≠ a ∧ t ≤ w a (p a))).card
  let W := fun p : ℕ → ℕ => ∑ a ∈ A.filter (fun a => p a ≠ a), w a (p a)
  change ∃ p, ok p ∧ ∀ q, ok q → W q ≤ W p ∧ (∀ t, N q t ≤ N p t) ∧
    (W q = W p → ∀ t, 0 < t → N q t = N p t)
  have hinit_conn : ∀ t a b, Hpn18aThresholdParentsAux.connP A w id t a b ↔ a = b := by
    intro t a b
    constructor
    · intro hab
      induction hab with
      | rel x y hxy => exact hxy.2.2.1
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl
      exact Relation.EqvGen.refl a
  have hinit_comps : ∀ t : ℕ,
      (Hpn18aThresholdParentsAux.comps A (Hpn18aThresholdParentsAux.connP A w id t)).card =
        A.card := by
    intro t
    have h1 : Hpn18aThresholdParentsAux.comps A (Hpn18aThresholdParentsAux.connP A w id t) =
        A.image (fun a => ({a} : Finset ℕ)) := by
      unfold Hpn18aThresholdParentsAux.comps
      refine Finset.image_congr fun a ha => ?_
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton, hinit_conn t a b]
      constructor
      · rintro ⟨_, rfl⟩
        rfl
      · rintro rfl
        exact ⟨ha, rfl⟩
    rw [h1, Finset.card_image_of_injective A Finset.singleton_injective]
  obtain ⟨p, hp_h, hp_ok, hp_eq⟩ :=
    Hpn18aThresholdParentsAux.kruskal_build A w hw A.card id (fun _ => 0)
      (by rw [hinit_comps 0])
      (fun a _ => Or.inl rfl)
      (fun x _ hne => absurd rfl hne)
      (fun a _ b _ hab => (hinit_conn _ a b).mpr ((hinit_conn 0 a b).mp hab))
      (fun t => by
        have h0 : A.filter (fun a => id a ≠ a ∧ t ≤ w a (id a)) = ∅ := by
          ext a
          simp
        rw [h0, Finset.card_empty, zero_add, hinit_comps t])
  refine ⟨p, ⟨hp_h, hp_ok⟩, ?_⟩
  intro q ⟨hq_h, hq_ok⟩
  have hN_le : ∀ t : ℕ, N q t ≤ N p t := by
    intro t
    have hub := Hpn18aThresholdParentsAux.upper_bound_ok A w q hq_h t hq_ok
    have heq := hp_eq t
    exact Nat.le_of_add_le_add_right (hub.trans_eq heq.symm)
  let M : ℕ := ∑ a ∈ A, ∑ b ∈ A, w a b
  have hM : ∀ a ∈ A, ∀ b ∈ A, w a b ≤ M := by
    intro a ha b hb
    have h1 : w a b ≤ ∑ b' ∈ A, w a b' :=
      Finset.single_le_sum (f := fun b' => w a b') (fun _ _ => Nat.zero_le _) hb
    have h2 : (∑ b' ∈ A, w a b') ≤ M :=
      Finset.single_le_sum (f := fun a' => ∑ b' ∈ A, w a' b') (fun _ _ => Nat.zero_le _) ha
    exact le_trans h1 h2
  have hWp : W p = ∑ t ∈ Finset.Icc 1 M, N p t :=
    Hpn18aThresholdParentsAux.layer_cake A w p hp_h M hp_ok hM
  have hWq : W q = ∑ t ∈ Finset.Icc 1 M, N q t :=
    Hpn18aThresholdParentsAux.layer_cake A w q hq_h M hq_ok hM
  have hW_le : W q ≤ W p := by
    rw [hWq, hWp]
    exact Finset.sum_le_sum fun t _ => hN_le t
  refine ⟨hW_le, hN_le, ?_⟩
  intro hWeq t ht
  by_cases htM : t ≤ M
  · have ht_mem : t ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨ht, htM⟩
    by_contra hne
    have hlt : N q t < N p t := lt_of_le_of_ne (hN_le t) hne
    have hsum_lt : (∑ s ∈ Finset.Icc 1 M, N q s) < ∑ s ∈ Finset.Icc 1 M, N p s :=
      Finset.sum_lt_sum (fun s _ => hN_le s) ⟨t, ht_mem, hlt⟩
    rw [← hWq, ← hWp] at hsum_lt
    omega
  · have hzero : ∀ (r h_r : ℕ → ℕ),
        (∀ a ∈ A, r a = a ∨ (r a ∈ A ∧ h_r (r a) < h_r a)) → N r t = 0 := by
      intro r h_r hr
      dsimp [N]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hcond
      rcases hr a ha with heq | ⟨hraA, _⟩
      · exact hcond.1 heq
      · have hle := hM a ha (r a) hraA
        omega
    rw [hzero q hq_h hq_ok, hzero p hp_h hp_ok]
