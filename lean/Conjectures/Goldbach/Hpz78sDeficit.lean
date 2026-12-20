import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 750000 in

theorem Conjectures.Goldbach.Hpz78sDeficit : (by
  classical
  exact
    ∀ (U A B : Finset ℕ) (l r : ℕ → ℕ), A ⊆ U → B ⊆ U →
      let c := fun (f : ℕ → ℕ) (X : Finset ℕ) (i : ℕ) => (X.filter fun x => f x = i).card
      let ok := fun (f : ℕ → ℕ) (X Y : Finset ℕ) => Y ⊆ U ∧ ∀ i, c f X i = c f Y i
      let D := fun C : Finset ℕ => (U.image l).powerset.sup fun S =>
        (U.image r).powerset.sup fun T =>
          (A.filter fun x => l x ∈ S).card + (C.filter fun x => r x ∈ T).card -
          (U.filter fun x => l x ∈ S ∨ r x ∈ T).card
      IsLeast {k : ℕ | ∃ X Y, ok l A X ∧ ok r B Y ∧ (X ∩ Y).card = k} (D B)) := by
  classical
  intro U A B l r ha hb c ok D
  have cnt (f : ℕ → ℕ) (X T : Finset ℕ) :
      (X.filter fun x => f x ∈ T).card = ∑ i ∈ T,c f X i := by
    unfold c
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have lower (X Y) (h : ok l A X) (g : ok r B Y) : D B ≤ (X ∩ Y).card := by
    apply Finset.sup_le
    intro S _
    apply Finset.sup_le
    intro T _
    let L := X.filter fun x => l x ∈ S
    let R := Y.filter fun x => r x ∈ T
    have i : L ∩ R ⊆ X ∩ Y := Finset.inter_subset_inter
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have j : L ∪ R ⊆ U.filter fun x => l x ∈ S ∨ r x ∈ T := by
      intro x hx
      rcases Finset.mem_union.mp hx with a|a
      · obtain ⟨b,d⟩ := Finset.mem_filter.mp a
        exact Finset.mem_filter.mpr ⟨h.1 b,Or.inl d⟩
      obtain ⟨b,d⟩ := Finset.mem_filter.mp a
      exact Finset.mem_filter.mpr ⟨g.1 b,Or.inr d⟩
    have u := Finset.card_union_add_card_inter L R
    have a := Finset.card_le_card i
    have b := Finset.card_le_card j
    have z : (A.filter fun x => l x ∈ S).card = L.card := by
      unfold L
      rw [cnt,cnt]
      exact Finset.sum_congr rfl fun i _ => h.2 i
    have w : (B.filter fun x => r x ∈ T).card = R.card := by
      unfold R
      rw [cnt,cnt]
      exact Finset.sum_congr rfl fun i _ => g.2 i
    omega
  refine ⟨?_,?_⟩
  case refine_2 =>
    rintro _ ⟨X,Y,h,g,rfl⟩
    exact lower X Y h g
  let d := D B
  let V := fun (f : ℕ → ℕ) i => U.filter fun x => f x = i
  let J := (Finset.univ : Finset (Fin d))
  let G := fun i : ↥A ⊕ ↥B => (Sum.elim (fun x : ↥A => V l (l x)) (fun x : ↥B => V r (r x)) i).disjSum J
  have cap (P : Finset (↥A ⊕ ↥B)) : P.card ≤ (P.biUnion G).card := by
    rcases P.eq_empty_or_nonempty with e|p
    · simp [e]
    let S := P.toLeft.image fun i => l i.val
    let T := P.toRight.image fun i => r i.val
    let R := U.filter fun x => l x ∈ S ∨ r x ∈ T
    have a : S ⊆ U.image l := by
      intro i h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (ha j.property)
    have b : T ⊆ U.image r := by
      intro i h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (hb j.property)
    have q : (A.filter fun x => l x ∈ S).card + (B.filter fun x => r x ∈ T).card - R.card ≤ d :=
      (Finset.le_sup (s := (U.image r).powerset) (f := fun T =>
        (A.filter fun x => l x ∈ S).card + (B.filter fun x => r x ∈ T).card -
        (U.filter fun x => l x ∈ S ∨ r x ∈ T).card) (Finset.mem_powerset.mpr b)).trans
        (Finset.le_sup (f := fun S => (U.image r).powerset.sup fun T =>
        (A.filter fun x => l x ∈ S).card + (B.filter fun x => r x ∈ T).card -
        (U.filter fun x => l x ∈ S ∨ r x ∈ T).card) (Finset.mem_powerset.mpr a))
    have e : P.toLeft.card ≤ (A.filter fun x => l x ∈ S).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun i hi => Finset.mem_filter.mpr ⟨i.property,Finset.mem_image_of_mem _ hi⟩) Subtype.val_injective.injOn
    have t : P.toRight.card ≤ (B.filter fun x => r x ∈ T).card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun i hi => Finset.mem_filter.mpr ⟨i.property,Finset.mem_image_of_mem _ hi⟩) Subtype.val_injective.injOn
    have sub : R.disjSum J ⊆ P.biUnion G := by
      rintro (x|j) m
      · obtain ⟨u,v⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp m)
        rcases v with v|v
        · obtain ⟨i,w,h⟩ := Finset.mem_image.mp v
          exact Finset.mem_biUnion.mpr ⟨.inl i,Finset.mem_toLeft.mp w,
            Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨u,h.symm⟩)⟩
        obtain ⟨i,w,h⟩ := Finset.mem_image.mp v
        exact Finset.mem_biUnion.mpr ⟨.inr i,Finset.mem_toRight.mp w,
          Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨u,h.symm⟩)⟩
      obtain ⟨i,h⟩ := p
      exact Finset.mem_biUnion.mpr ⟨i,h,Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
    have z := Finset.card_le_card sub
    have w := P.card_toLeft_add_card_toRight
    unfold J at z
    rw [Finset.card_disjSum,Finset.card_univ,Fintype.card_fin] at z
    omega
  obtain ⟨F,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' G).mp cap
  have extend (X : Finset ℕ) (u : X ⊆ U) (f : ℕ → ℕ)
      (g : ↥X → ℕ ⊕ Fin d) (h : ∀ i : ↥X, g i ∈ (V f (f i)).disjSum J) :
      ∃ Y, ok f X Y ∧ Y.card=X.card ∧ ∀ i j,g i = .inl j → j ∈ Y := by
    let W := (Finset.univ.image g).toLeft
    have src (i : ↥X) (j : ℕ) (e : g i = .inl j) : j ∈ U ∧ f j = f i :=
      Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp (e ▸ h i))
    have sub : W ⊆ U := by
      intro j hj
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hj)
      exact (src i j e).1
    have part (a) : ∃ T, W.filter (fun j => f j=a) ⊆ T ∧ T ⊆ V f a ∧ T.card=c f X a := by
      let S := W.filter fun j => f j=a
      have b : S ⊆ V f a := Finset.filter_subset_filter _ sub
      have l : S.card ≤ c f X a := by
        let Z := (X.filter fun j => f j=a).attach
        let m := fun i : ↥(X.filter fun j => f j=a) => g ⟨i.val,(Finset.mem_filter.mp i.property).1⟩
        have r : S ⊆ (Z.image m).toLeft := by
          intro j hj
          obtain ⟨w,e⟩ := Finset.mem_filter.mp hj
          obtain ⟨i,_,p⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp w)
          let z : ↥(X.filter fun j => f j=a) := ⟨i.val,Finset.mem_filter.mpr
            ⟨i.property,(src i j p).2.symm.trans e⟩⟩
          exact Finset.mem_toLeft.mpr (Finset.mem_image.mpr ⟨z,Finset.mem_attach _ _,p⟩)
        exact (Finset.card_le_card r).trans (Finset.card_toLeft_le.trans
          (Finset.card_image_le.trans (by simp [Z,c])))
      have r : c f X a ≤ (V f a).card := Finset.card_le_card (Finset.filter_subset_filter _ u)
      have z := Finset.card_sdiff_add_card_eq_card b
      obtain ⟨T,t,m⟩ := Finset.exists_subset_card_eq (show c f X a - S.card ≤ (V f a \ S).card by omega)
      obtain ⟨p,q⟩ := Finset.subset_sdiff.mp t
      exact ⟨T ∪ S,Finset.subset_union_right,Finset.union_subset p b,by rw [Finset.card_union_of_disjoint q];omega⟩
    choose T t m p using part
    let Y := (U.image f).biUnion T
    have y : Y ⊆ U := by
      intro j hj
      obtain ⟨i,_,l⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp (m i l)).1
    have z (i) : c f X i = c f Y i := by
      have eq : Y.filter (fun j => f j=i) = T i := by
        ext j
        constructor
        · intro l
          obtain ⟨a,e⟩ := Finset.mem_filter.mp l
          obtain ⟨k,_,w⟩ := Finset.mem_biUnion.mp a
          rwa [← e,(Finset.mem_filter.mp (m k w)).2]
        intro l
        obtain ⟨a,e⟩ := Finset.mem_filter.mp (m i l)
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_image.mpr ⟨j,a,e⟩,l⟩,e⟩
      exact (p i).symm.trans (congrArg Finset.card eq.symm)
    have size (Z) (s : Z ⊆ U) : Z.card = ∑ i ∈ U.image f,c f Z i := by
      rw [← cnt,Finset.filter_true_of_mem (fun i hi => Finset.mem_image_of_mem f (s hi))]
    refine ⟨Y,⟨y,z⟩,by rw [size Y y,size X u];exact Finset.sum_congr rfl fun i _ => (z i).symm,?_⟩
    intro i j e
    have w : j ∈ W := Finset.mem_toLeft.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
    exact Finset.mem_biUnion.mpr ⟨f j,Finset.mem_image_of_mem _ (sub w),t _ (Finset.mem_filter.mpr ⟨w,rfl⟩)⟩
  obtain ⟨X,hx,x,px⟩ := extend A ha l (fun i => F (.inl i)) (fun i => mem (.inl i))
  obtain ⟨Y,hy,y,py⟩ := extend B hb r (fun i => F (.inr i)) (fun i => mem (.inr i))
  have sub : Finset.univ.image F ⊆ (X ∪ Y).disjSum J := by
    rintro (j|j) m
    · obtain ⟨i,_,e⟩ := Finset.mem_image.mp m
      apply Finset.inl_mem_disjSum.mpr
      cases i with
      | inl i => exact Finset.mem_union_left _ (px i j e)
      | inr i => exact Finset.mem_union_right _ (py i j e)
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
  have e := Finset.card_le_card sub
  unfold J at e
  rw [Finset.card_image_of_injective _ inj,Finset.card_disjSum,Finset.card_univ,Finset.card_univ,
    Fintype.card_fin,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at e
  have z := Finset.card_union_add_card_inter X Y
  have b := lower X Y hx hy
  exact ⟨X,Y,hx,hy,by unfold d at e;omega⟩
