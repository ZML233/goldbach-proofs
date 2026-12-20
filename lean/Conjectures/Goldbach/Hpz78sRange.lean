import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 1100000 in

theorem Conjectures.Goldbach.Hpz78sRange : (by
  classical
  exact
    ∀ (U A B : Finset ℕ) (l r : ℕ → ℕ), A ⊆ U → B ⊆ U →
      let c := fun (f : ℕ → ℕ) (X : Finset ℕ) (i : ℕ) => (X.filter fun x => f x = i).card
      let ok := fun (f : ℕ → ℕ) (X Y : Finset ℕ) => Y ⊆ U ∧ ∀ i, c f X i = c f Y i
      let D := fun C : Finset ℕ => (U.image l).powerset.sup fun S =>
        (U.image r).powerset.sup fun T =>
          (A.filter fun x => l x ∈ S).card + (C.filter fun x => r x ∈ T).card -
          (U.filter fun x => l x ∈ S ∨ r x ∈ T).card
      ∀ k : ℕ, ((∃ X Y, ok l A X ∧ ok r B Y ∧ (X ∩ Y).card = k) ↔
        D B ≤ k ∧ k + D (U.filter fun x => x ∉ B) ≤ A.card)) := by
  classical
  have lower :
    ∀ (U A B : Finset ℕ) (l r : ℕ → ℕ), A ⊆ U → B ⊆ U →
      let c := fun (f : ℕ → ℕ) (X : Finset ℕ) (i : ℕ) => (X.filter fun x => f x = i).card
      let ok := fun (f : ℕ → ℕ) (X Y : Finset ℕ) => Y ⊆ U ∧ ∀ i, c f X i = c f Y i
      let D := fun C : Finset ℕ => (U.image l).powerset.sup fun S =>
        (U.image r).powerset.sup fun T =>
          (A.filter fun x => l x ∈ S).card + (C.filter fun x => r x ∈ T).card -
          (U.filter fun x => l x ∈ S ∨ r x ∈ T).card
      IsLeast {k : ℕ | ∃ X Y, ok l A X ∧ ok r B Y ∧ (X ∩ Y).card = k} (D B) := by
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
  intro U A B l r ha hb c ok D k
  let V := U.filter fun i => i ∉ B
  have vv : V ⊆ U := Finset.filter_subset _ _
  have fs (X Y : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (X \ Y).filter p = X.filter p \ Y.filter p := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  have dual (Y : Finset ℕ) : ok r B Y → ok r V (U \ Y) := by
    intro h
    refine ⟨Finset.sdiff_subset,?_⟩
    intro i
    have e : V = U \ B := by ext;simp [V]
    rw [e]
    unfold c
    rw [fs,fs,Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hb),
      Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ h.1),show
        (B.filter fun j => r j = i).card = (Y.filter fun j => r j = i).card from h.2 i]
  have comp (Y) (y : ok r V Y) : ok r B (U \ Y) := by
    refine ⟨Finset.sdiff_subset,?_⟩
    intro i
    have b := (dual B ⟨hb,fun _ => rfl⟩).2 i
    have t := y.2 i
    unfold c at *
    rw [fs,Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hb)] at b
    rw [fs,Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ y.1)]
    have := Finset.card_le_card (Finset.filter_subset_filter (fun j => r j=i) hb)
    omega
  have size (f X Y) (h : ok f X Y) (x : X ⊆ U) : X.card = Y.card := by
    have cnt (Z : Finset ℕ) (p : Z ⊆ U) : Z.card = ∑ i ∈ U.image f,c f Z i := by
      unfold c
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_image_of_mem _ (p hi)]
    rw [cnt X x,cnt Y h.1]
    exact Finset.sum_congr rfl fun i _ => h.2 i
  have total (X) (x : ok l A X) (Y : Finset ℕ) : (X ∩ Y).card + (X ∩ (U \ Y)).card = A.card := by
    have e : X ∩ (U \ Y) = X \ (X ∩ Y) := by
      ext i
      have a : i ∈ X → i ∈ U := fun h => x.1 h
      simp only [Finset.mem_inter,Finset.mem_sdiff]
      tauto
    rw [e,add_comm,Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left,← size _ _ _ x ha]
  have lo := lower U A B l r ha hb
  have hi := lower U A V l r ha vv
  constructor
  · rintro ⟨X,Y,x,y,rfl⟩
    exact ⟨lo.2 ⟨X,Y,x,y,rfl⟩,(Nat.add_le_add_left (hi.2 ⟨X,U \ Y,x,dual Y y,rfl⟩) _).trans_eq (total X x Y)⟩
  rintro ⟨le,ge⟩
  obtain ⟨X,Y,x,y,e⟩ := lo.1
  obtain ⟨Z,T,z,t,j⟩ := hi.1
  have small : (X ∩ Y).card ≤ k := e.le.trans le
  have large : k ≤ (Z ∩ (U \ T)).card := by
    change k + D V ≤ A.card at ge
    have r := total Z z T
    change (Z ∩ T).card = D V at j
    omega
  have path (f : ℕ → ℕ) (L I J W : Finset ℕ) (a : L ⊆ U) (i : ok f L I) (b : ok f L J)
      (s : (I ∩ W).card ≤ k) (p : k ≤ (J ∩ W).card) : ∃ S,ok f L S ∧ (S ∩ W).card=k := by
    let K := U.powerset.filter fun S => ok f L S ∧ (S ∩ W).card ≤ k
    obtain ⟨S,h,maxi⟩ := Finset.exists_max_image K (fun S => (S ∩ J).card)
      ⟨I,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr i.1,i,s⟩⟩
    obtain ⟨v,l⟩ := (Finset.mem_filter.mp h).2
    refine ⟨S,v,?_⟩
    by_contra n
    have sub : ¬ J ⊆ S := fun u => n (le_antisymm l (p.trans
      (Finset.card_le_card (Finset.inter_subset_inter u (Finset.Subset.refl _)))))
    obtain ⟨m,mj,ms⟩ := Finset.not_subset.mp sub
    let A := S.filter fun y => f y=f m
    let B := J.filter fun y => f y=f m
    have eq : A.card=B.card := (v.2 (f m)).symm.trans (b.2 (f m))
    have bad : ¬ A ⊆ B := by
      intro w
      have d := Finset.eq_of_subset_of_card_le w eq.ge
      exact ms (Finset.mem_filter.mp (show m ∈ A by rw [d];exact Finset.mem_filter.mpr ⟨mj,rfl⟩)).1
    obtain ⟨u,hu,notu⟩ := Finset.not_subset.mp bad
    obtain ⟨us,fu⟩ := Finset.mem_filter.mp hu
    have uj : u ∉ J := fun q => notu (Finset.mem_filter.mpr ⟨q,fu⟩)
    let P := insert m (S.erase u)
    have fP : ok f L P := by
      refine ⟨Finset.insert_subset (b.1 mj) ((Finset.erase_subset _ _).trans v.1),?_⟩
      intro j
      rw [v.2 j]
      unfold P c
      rw [Finset.filter_insert,Finset.filter_erase]
      split
      next q =>
        have hi : u ∈ S.filter fun y => f y=j := Finset.mem_filter.mpr ⟨us,fu.trans q⟩
        rw [Finset.card_insert_of_notMem (by simp [ms]),Finset.card_erase_add_one hi]
      next q =>
        rw [Finset.erase_eq_of_notMem (by simp [fu,q])]
    have upper : P ∩ W ⊆ insert m (S ∩ W) := by
      intro j hj
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hj
      rcases Finset.mem_insert.mp a with e|e
      · exact Finset.mem_insert.mpr (Or.inl e)
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp e).2,b⟩)
    have u1 := (Finset.card_le_card upper).trans (Finset.card_insert_le _ _)
    have v1 := maxi P (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fP.1,fP,by omega⟩)
    have d : P ∩ J = insert m (S ∩ J) := by
      ext i
      by_cases w : i=m
      · simp [P,w,mj]
      by_cases o : i=u
      · subst i;simp [P,uj,w]
      simp [P,w,o]
    rw [d,Finset.card_insert_of_notMem (by simp [ms])] at v1
    omega
  rcases le_total k (Z ∩ Y).card with w|w
  · obtain ⟨S,u,a⟩ := path l A X Z Y ha x z small w
    exact ⟨S,Y,u,y,a⟩
  rw [Finset.inter_comm] at w large
  obtain ⟨S,u,a⟩ := path r B Y (U \ T) Z hb y (comp T t) w large
  exact ⟨Z,S,z,u,by rwa [Finset.inter_comm]⟩
