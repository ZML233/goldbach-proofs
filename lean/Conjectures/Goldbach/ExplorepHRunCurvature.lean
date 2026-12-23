import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Tauto

theorem Conjectures.Goldbach.ExplorepHRunCurvature : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let G := (Finset.range N).filter (fun x => 3 < x ∧ 2*x < N ∧ x.Prime ∧ (N-x).Prime)
    ∀ h k : ℕ, 0 < h →
    let C := fun m : ℕ => G.filter (fun x => ∀ j ≤ m, x+j*h ∈ G)
    let R := (C k).filter (fun x => (x < h ∨ x-h ∉ G) ∧ x+(k+1)*h ∉ G)
    (C k).card + (C (k+2)).card = 2 * (C (k+1)).card + R.card) := by
  classical
  intro N _hN _hEven G h k _hh C R
  let Ext := fun m : ℕ => (C m).filter (fun x => h ≤ x ∧ x-h ∈ G)
  let L := Ext k
  let T := C (k+1)
  have mem_C {m x : ℕ} : x ∈ C m ↔ ∀ j ≤ m, x+j*h ∈ G := by
    change x ∈ G.filter (fun x => ∀ j ≤ m, x+j*h ∈ G) ↔ _
    constructor
    · intro ha
      exact (Finset.mem_filter.mp ha).2
    · intro ha
      exact Finset.mem_filter.mpr ⟨by simpa using ha 0 (Nat.zero_le _), ha⟩
  have image_ext (m : ℕ) : (C (m+1)).image (fun x => x+h) = Ext m := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨mem_C.mpr ?_, by omega, ?_⟩
      · intro j hj
        have he : x+h+j*h = x+(j+1)*h := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [he]
        exact mem_C.mp hx (j+1) (by omega)
      · have he : x+h-h=x := by omega
        rw [he]
        simpa using mem_C.mp hx 0 (Nat.zero_le _)
    · intro hy
      obtain ⟨hyC,hh,hyG⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_image.mpr ⟨y-h,mem_C.mpr ?_,by omega⟩
      intro j hj
      cases j with
      | zero => simpa using hyG
      | succ j =>
        have he : y-h+j.succ*h = y+j*h := by rw [Nat.succ_mul]; omega
        rw [he]
        exact mem_C.mp hyC j (by omega)
  have card_ext (m : ℕ) : (Ext m).card = (C (m+1)).card := by
    rw [← image_ext m]
    exact Finset.card_image_of_injOn (fun _ _ _ _ he => Nat.add_right_cancel he)
  have hRight {x : ℕ} :
      x ∈ T ↔ x ∈ C k ∧ x+(k+1)*h ∈ G := by
    change x ∈ C (k+1) ↔ _
    rw [mem_C, mem_C]
    constructor
    · intro hx
      exact ⟨fun j hj => hx j (by omega), hx (k+1) le_rfl⟩
    · rintro ⟨hx,hLast⟩ j hj
      by_cases hSmall : j ≤ k
      · exact hx j hSmall
      · have he : j=k+1 := by omega
        rwa [he]
  have hInter : L ∩ T = Ext (k+1) := by
    ext x
    simp only [L, Ext, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_,hl⟩,ht⟩
      exact ⟨ht,hl⟩
    · rintro ⟨ht,hl⟩
      exact ⟨⟨(hRight.mp ht).1,hl⟩,ht⟩
  have hSub : L ∪ T ⊆ C k := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (hRight.mp hx).1
  have hR : R = C k \ (L ∪ T) := by
    ext x
    have hLeft : x ∈ L ↔ x ∈ C k ∧ h ≤ x ∧ x-h ∈ G := Finset.mem_filter
    have hRun : x ∈ R ↔ x ∈ C k ∧ (x < h ∨ x-h ∉ G) ∧ x+(k+1)*h ∉ G :=
      Finset.mem_filter
    rw [hRun, Finset.mem_sdiff, Finset.mem_union, hLeft, hRight]
    rw [show x < h ↔ ¬ h ≤ x from lt_iff_not_ge]
    tauto
  have hComp := Finset.card_sdiff_add_card_eq_card hSub
  rw [← hR] at hComp
  have hL : L.card = (C (k+1)).card := card_ext k
  have hT : T.card = (C (k+1)).card := rfl
  have hI : (L ∩ T).card = (C (k+2)).card := by
    rw [hInter]
    exact card_ext (k+1)
  have hUnion := Finset.card_union_add_card_inter L T
  rw [hL, hT, hI] at hUnion
  omega
