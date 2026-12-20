import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 600000 in

theorem Conjectures.Goldbach.Hpz77mSaving : (by
  classical
  exact
    ∀ (n t : ℕ) (w : Fin (n+1) → ℤ),
      let V := Fin (n+1)
      let ok := fun x : V → ℤ => x 0 = 0 ∧ ∀ i, x i = 0 ∨ x i = 1
      let D := fun (x : V → ℤ) (p : V × V) => x p.1 - x p.2
      let W := fun x : V → ℤ => ∑ i, w i*x i
      ((∃ q : (V → ℤ) → Fin t → V × V,
        (∀ x y, ok x → ok y → ∀ j, (∀ k < j, D x (q x k) = D y (q y k)) → q x j = q y j) ∧
        (∀ x y, ok x → ok y → (∀ j, D x (q x j) = D y (q y j)) → W x = W y)) ↔
       (∃ P : Finset (Finset V), n ≤ t + P.card ∧
        (∀ A ∈ P, A.Nonempty ∧ 0 ∉ A ∧ (∑ i ∈ A, w i) = 0) ∧
        ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B))) := by
  classical
  have components :
    ∀ (n t : ℕ) (f : Fin (n+1) → Fin (n+1)),
      ((∃ q : Fin t → Fin (n+1) × Fin (n+1),
        ∀ x : Fin (n+1) → ℤ,
          ((∀ j, x (q j).1 = x (q j).2) ↔
            (∀ i k, f i = f k → x i = x k))) ↔
        n+1 ≤ (Finset.univ.image f).card + t) := by
    intro n t f
    let V := Fin (n+1)
    let U := (Finset.univ : Finset V)
    constructor
    · rintro ⟨q,h⟩
      have build (S : Finset (Fin t)) : ∃ g : V → V,
          U.card ≤ (U.image g).card + S.card ∧ ∀ j ∈ S, g (q j).1 = g (q j).2 := by
        induction S using Finset.induction_on with
        | empty => exact ⟨id,by simp⟩
        | @insert j S m ih =>
          obtain ⟨g,b,a⟩ := ih
          let x := g (q j).1
          let y := g (q j).2
          let r := fun i => if i=x then y else i
          have sub : U.image g ⊆ insert x (U.image (r ∘ g)) := by
            intro v hv
            obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
            by_cases e : g i = x
            · simp [e]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,by simp [r,e]⟩)
          refine ⟨r ∘ g,?_,?_⟩
          · have l := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
            rw [Finset.card_insert_of_notMem m]
            omega
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl|e
          · change r x = r y
            simp [r]
          simp [a i e]
      obtain ⟨g,b,a⟩ := build Finset.univ
      have eq (i j) (e : f i = f j) : g i = g j := by
        have v := (h (fun i => ((g i).val:ℤ))).mp (fun l => by rw [a l (Finset.mem_univ _)]) i j e
        exact Fin.ext (by exact_mod_cast v)
      let W := U.image f
      have ex (y : V) : ∃ i, y ∈ W → f i = y := by
        by_cases l : y ∈ W
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
          exact ⟨i,fun _ => rfl⟩
        exact ⟨y,fun u => (l u).elim⟩
      choose r hr using ex
      have sub : U.image g ⊆ W.image (g ∘ r) := by
        intro y hy
        obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hy
        have u : f i ∈ W := Finset.mem_image_of_mem _ m
        exact Finset.mem_image.mpr ⟨f i,u,eq _ _ (hr _ u)⟩
      have l := (Finset.card_le_card sub).trans Finset.card_image_le
      simpa [U,W,V] using b.trans (Nat.add_le_add_right l _)
    intro count
    let W := U.image f
    have ex (y : V) : ∃ i, y ∈ W → f i = y := by
      by_cases l : y ∈ W
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
        exact ⟨i,fun _ => rfl⟩
      exact ⟨y,fun u => (l u).elim⟩
    choose r hr using ex
    have rf (i) : f (r (f i)) = f i := hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    let S := U \ W.image r
    have small : S.card ≤ t := by
      have inj : Set.InjOn r ↑W := fun i hi j hj e =>
        (hr i hi).symm.trans ((congrArg f e).trans (hr j hj))
      unfold S
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_image_of_injOn inj,
        Finset.card_univ,Fintype.card_fin]
      exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm t];exact count)
    let e := S.equivFin
    let g := fun j : Fin t => if l : j.val < S.card then (e.symm ⟨j.val,l⟩).val else 0
    refine ⟨fun j => (g j,r (f (g j))),?_⟩
    intro x
    constructor
    · intro a
      have form (i) : x i = x (r (f i)) := by
        by_cases m : i ∈ W.image r
        · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp m
          rw [hr _ hy]
        have u : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,m⟩
        let j := e ⟨i,u⟩
        let k : Fin t := ⟨j.val,j.isLt.trans_le small⟩
        have l : g k = i := by
          change (if h : j.val < S.card then (e.symm ⟨j.val,h⟩).val else 0) = i
          rw [dite_eq_left j.isLt]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨i,u⟩)
        have v : x (g k) = x (r (f (g k))) := a k
        rwa [l] at v
      exact fun i j h => (form i).trans (by rw [h];exact (form j).symm)
    exact fun h j => h _ _ (rf _).symm
  intro n t w V ok D W
  let U := (Finset.univ : Finset V)
  constructor
  · rintro ⟨Q,det,win⟩
    let q := Q 0
    have build (S : Finset (Fin t)) : ∃ g : V → V,
        U.card ≤ (U.image g).card + S.card ∧ ∀ j ∈ S, g (q j).1 = g (q j).2 := by
      induction S using Finset.induction_on with
      | empty => exact ⟨id,by simp⟩
      | @insert j S m ih =>
        obtain ⟨g,b,a⟩ := ih
        let x := g (q j).1
        let y := g (q j).2
        let r := fun i => if i=x then y else i
        have sub : U.image g ⊆ insert x (U.image (r ∘ g)) := by
          intro v hv
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
          by_cases e : g i = x
          · simp [e]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,by simp [r,e]⟩)
        refine ⟨r ∘ g,?_,?_⟩
        · have l := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
          rw [Finset.card_insert_of_notMem m]
          omega
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|e
        · change r x = r y
          simp [r]
        simp [a i e]
    obtain ⟨g,b,a⟩ := build Finset.univ
    let C := fun i => U.filter fun j => g j=i
    let S := (U.image g).erase (g 0)
    have s (i) (h : i ∈ S) : (C i).Nonempty ∧ 0 ∉ C i ∧ (∑ j ∈ C i,w j)=0 := by
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp h
      obtain ⟨u,v,e⟩ := Finset.mem_image.mp m
      let x := fun j => if g j=i then (1:ℤ) else 0
      have z : ok 0 := ⟨rfl,fun _ => Or.inl rfl⟩
      have y : ok x := by
        refine ⟨by simp [x,ne.symm],?_⟩
        intro j
        unfold x
        split <;> simp
      have p (j) : D x (Q x j)=D 0 (Q 0 j) := by
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          rw [det x 0 y z j ih]
          change x (q j).1-x (q j).2 = (0:ℤ)-0
          simp [x,a j (Finset.mem_univ _)]
      refine ⟨⟨u,Finset.mem_filter.mpr ⟨v,e⟩⟩,by simp [C,ne.symm],?_⟩
      simpa [W,C,x,Finset.sum_filter,U,mul_ite] using win x 0 y z p
    have dis (i j) (d : i ≠ j) : Disjoint (C i) (C j) :=
      Finset.disjoint_left.mpr fun _ h k => d ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp k).2)
    have inj : Set.InjOn C ↑S := by
      intro i hi j _ e
      obtain ⟨m,p⟩ := (s i hi).1
      by_contra d
      exact Finset.disjoint_left.mp (dis i j d) p (e ▸ p)
    refine ⟨S.image C,?_,?_,?_⟩
    · rw [Finset.card_image_of_injOn inj]
      have p : g 0 ∈ U.image g := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have l : S.card+1=(U.image g).card := Finset.card_erase_add_one p
      have r : U.card=n+1 := by simp [U,V]
      rw [show (Finset.univ : Finset (Fin t)).card=t by simp] at b
      omega
    · intro A h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact s i hi
    intro A h B l ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp l
    exact dis _ _ (fun e => ne (congrArg C e))
  rintro ⟨P,h,u,dis⟩
  let T := ↥P
  choose r hr using fun i : T => (u _ i.property).1
  have unique (i j : T) (x) (a : x ∈ i.val) (b : x ∈ j.val) : i=j := by
    by_contra n
    exact Finset.disjoint_left.mp (dis _ i.property _ j.property (fun e => n (Subtype.ext e))) a b
  have inj : Function.Injective r := fun i j e => unique i j _ (hr i) (e.symm ▸ hr j)
  have nz (i) : r i ≠ 0 := fun e => (u _ i.property).2.1 (e ▸ hr i)
  let f := fun x : V => if a : ∃ i : T,x ∈ i.val then r a.choose else 0
  have eq (i : T) (x) (a : x ∈ i.val) : f x = r i := by
    have e : ∃ j : T,x ∈ j.val := ⟨i,a⟩
    unfold f
    rw [dite_eq_left e,unique _ _ x e.choose_spec a]
  have cover : U.image f = insert 0 (Finset.univ.image r) := by
    ext x
    constructor
    · intro m
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
      unfold f
      split
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simp
    intro l
    rcases Finset.mem_insert.mp l with e|e
    · subst x
      refine Finset.mem_image.mpr ⟨0,Finset.mem_univ _,?_⟩
      have z : ¬ ∃ i : T,0 ∈ i.val := by
        rintro ⟨i,v⟩
        exact (u _ i.property).2.1 v
      simp [f,z]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
    exact Finset.mem_image.mpr ⟨r i,Finset.mem_univ _,eq i _ (hr i)⟩
  have size : n+1 ≤ (U.image f).card+t := by
    rw [cover,Finset.card_insert_of_notMem (by simp [nz]),Finset.card_image_of_injective _ inj,
      Finset.card_univ,show Fintype.card T = P.card from Fintype.card_coe P]
    omega
  obtain ⟨q,c⟩ := (components n t f).mpr size
  refine ⟨fun _ => q,by intros;rfl,?_⟩
  intro x y ox oy ans
  let z := fun i => x i-y i
  have zero : z 0=0 := sub_eq_zero.mpr (ox.1.trans oy.1.symm)
  have cons := (c z).mp (fun j => by
    have e := ans j
    dsimp [D] at e
    unfold z
    omega)
  have val : ∑ i,w i*z i=0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := U.image f)
      (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))]
    apply Finset.sum_eq_zero
    intro j hj
    rw [cover] at hj
    rcases Finset.mem_insert.mp hj with m|m
    · subst j
      apply Finset.sum_eq_zero
      intro i l
      have e : f 0=0 := by
        unfold f
        split
        next p => exact False.elim ((u _ p.choose.property).2.1 p.choose_spec)
        rfl
      rw [cons i 0 ((Finset.mem_filter.mp l).2.trans e.symm),zero,mul_zero]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    have e : (Finset.univ.filter fun j => f j = r i) = i.val := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨?_,eq i j⟩
      unfold f
      split
      next p =>
        intro h
        exact inj h ▸ p.choose_spec
      exact fun h => False.elim (nz i h.symm)
    rw [e]
    calc
      _ = ∑ j ∈ i.val,w j*z (r i) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [cons j (r i) ((eq i j hj).trans (eq i _ (hr i)).symm)]
      _ = _ := by rw [← Finset.sum_mul,(u _ i.property).2.2,zero_mul]
  simpa only [z,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using val
