import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 900000 in

theorem Conjectures.Goldbach.Hpz73aLedger : (by
  classical
  exact
    ∀ (P U : Finset ℕ) (q : ℕ → ℕ) (C H : ℕ) (w err : ℕ × ℕ → ℕ) (k : ℕ → ℕ),
      (∀ p ∈ P, Nat.Prime p) → (∀ i ∈ U, 0 < q i) →
      let A := fun p : ℕ => U.filter fun i => p ∣ q i
      let E := (P ×ˢ P).filter fun e => e.1 < e.2
      (∀ p ∈ P, p * (A p).card ≤ C) →
      (∀ e ∈ E, w e ≤ H ∧ w e ≤ (A e.1 ∩ A e.2).card + err e) →
      (∀ t < H, IsGreatest {m : ℕ | ∃ g : ℕ → ℕ, m = (P.image g).card ∧
        ∀ e ∈ E, t < w e → g e.1 = g e.2} (k t)) →
      let D := ∑ t ∈ Finset.range H, (P.card - k t)
      let B := ((E.powerset.filter fun F => F.card ≤ P.card - 1).sup fun F => ∑ e ∈ F, err e)
      ((P.biUnion A).card : ℚ) + D ≤ (C:ℚ) * (∑ p ∈ P, 1 / (p:ℚ)) + B) := by
  classical
  have forest :
    ∀ (P : Finset ℕ) (w : ℕ × ℕ → ℕ),
      let E := (P ×ˢ P).filter fun e => e.1 < e.2
      let sparse := fun F : Finset (ℕ × ℕ) => ∀ S ⊆ P,
        (F.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card ≤ S.card - 1
      ∃ F ⊆ E, sparse F ∧ ∀ t : ℕ,
        let ok := fun g : ℕ → ℕ => ∀ e ∈ E, t < w e → g e.1 = g e.2
        IsGreatest {k : ℕ | ∃ g, ok g ∧ k = (P.image g).card}
          (P.card - (F.filter fun e => t < w e).card) := by
    intro P w E sparse
    let good := fun (F : Finset (ℕ × ℕ)) t (g : ℕ → ℕ) =>
      ∀ e ∈ F,t < w e → g e.1 = g e.2
    have bound (F) (sub : F ⊆ E) (s : sparse F) (t g) (h : good F t g) :
        (P.image g).card + (F.filter fun e => t < w e).card ≤ P.card := by
      let T := F.filter fun e => t < w e
      have pair (e) (a : e ∈ T) : e.1 ∈ P ∧ e.2 ∈ P :=
        Finset.mem_product.mp (Finset.mem_filter.mp (sub (Finset.mem_filter.mp a).1)).1
      have r := Finset.sum_fiberwise_of_maps_to (s := T) (t := P.image g)
        (g := fun e => g e.1) (fun e he => Finset.mem_image_of_mem _ (pair e he).1) (fun _ => (1:ℕ))
      have u := Finset.sum_fiberwise_of_maps_to (s := P) (t := P.image g)
        (g := g) (fun i hi => Finset.mem_image_of_mem _ hi) (fun _ => (1:ℕ))
      simp only [Finset.sum_const,smul_eq_mul,mul_one] at r u
      change _ + T.card ≤ _
      rw [← r,← u,show (P.image g).card = ∑ _i ∈ P.image g,(1:ℕ) by simp,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      let A := P.filter fun j => g j=i
      have p : 0 < A.card := by
        obtain ⟨j,a,e⟩ := Finset.mem_image.mp hi
        exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨a,e⟩⟩
      have inc : (T.filter fun e => g e.1=i) ⊆ F.filter fun e => e.1 ∈ A ∧ e.2 ∈ A := by
        intro e he
        obtain ⟨a,b⟩ := Finset.mem_filter.mp he
        obtain ⟨l,r⟩ := pair e a
        obtain ⟨m,n⟩ := Finset.mem_filter.mp a
        exact Finset.mem_filter.mpr ⟨m,Finset.mem_filter.mpr ⟨l,b⟩,
          Finset.mem_filter.mpr ⟨r,(h _ m n).symm.trans b⟩⟩
      have l := (Finset.card_le_card inc).trans (s A (Finset.filter_subset _ _))
      change _ ≤ A.card
      exact le_trans (Nat.add_le_add_left l 1) (by omega)
    have add (F) (s : sparse F) (e : ℕ × ℕ) (g : ℕ → ℕ)
        (h : ∀ a ∈ F,g a.1=g a.2) (ne : g e.1 ≠ g e.2) : sparse (insert e F) := by
      intro S sub
      rw [Finset.filter_insert]
      split
      next a =>
        let A := S.filter fun i => g i=g e.1
        let B := S.filter fun i => g i≠g e.1
        have x : 0 < A.card := Finset.card_pos.mpr ⟨e.1,Finset.mem_filter.mpr ⟨a.1,rfl⟩⟩
        have y : 0 < B.card := Finset.card_pos.mpr ⟨e.2,Finset.mem_filter.mpr ⟨a.2,ne.symm⟩⟩
        let I := fun Z : Finset ℕ => F.filter fun i => i.1 ∈ Z ∧ i.2 ∈ Z
        have u := s A ((Finset.filter_subset _ _).trans sub)
        have v := s B ((Finset.filter_subset _ _).trans sub)
        have r : I S ⊆ I A ∪ I B := by
          intro z hz
          obtain ⟨l,p,q⟩ := Finset.mem_filter.mp hz
          by_cases c : g z.1=g e.1
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨l,Finset.mem_filter.mpr ⟨p,c⟩,
              Finset.mem_filter.mpr ⟨q,(h z l).symm.trans c⟩⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨l,Finset.mem_filter.mpr ⟨p,c⟩,
            Finset.mem_filter.mpr ⟨q,fun d => c ((h z l).trans d)⟩⟩)
        have t := (Finset.card_le_card r).trans (Finset.card_union_le _ _)
        have m : A.card+B.card=S.card := Finset.card_filter_add_card_filter_not _
        have n := Finset.card_insert_le e (I S)
        change (I A).card ≤ _ at u
        change (I B).card ≤ _ at v
        change (insert e (I S)).card ≤ _
        omega
      exact s _ sub
    have aux (A) (a : A ⊆ E) : ∃ F ⊆ A,sparse F ∧ ∀ t : ℕ, ∃ g,
        good A t g ∧ P.card ≤ (P.image g).card + (F.filter fun e => t < w e).card := by
      induction A using Finset.strongInductionOn with
      | _ A ih =>
        rcases A.eq_empty_or_nonempty with rfl|ex
        · exact ⟨∅,by simp,by simp [sparse],fun _ => ⟨id,by simp [good]⟩⟩
        obtain ⟨e,he,low⟩ := Finset.exists_min_image A w ex
        let B := A.erase e
        have sub : B ⊆ A := Finset.erase_subset _ _
        have n : e ∉ B := Finset.notMem_erase _ _
        obtain ⟨F,f,s,h⟩ := ih B (Finset.erase_ssubset he) (sub.trans a)
        have inc : F ⊆ A := f.trans sub
        have zero (t) (u : w e ≤ t) : ∃ g,good A t g ∧
            P.card ≤ (P.image g).card + (F.filter fun e => t < w e).card := by
          obtain ⟨g,p,l⟩ := h t
          exact ⟨g,fun i hi w => p i (Finset.mem_erase.mpr ⟨by rintro rfl;omega,hi⟩) w,l⟩
        by_cases y : w e=0
        · exact ⟨F,inc,s,fun t => zero t (by omega)⟩
        obtain ⟨g,p,l⟩ := h 0
        have m (i) (hi : i ∈ B) : g i.1=g i.2 := p _ hi (lt_of_lt_of_le (by omega : 0 < w e) (low i (sub hi)))
        have eq (t) (z : t < w e) : (F.filter fun i => t < w i) = F :=
          Finset.filter_true_of_mem fun i hi => z.trans_le (low _ (inc hi))
        rw [eq 0 (by omega)] at l
        by_cases d : g e.1=g e.2
        · refine ⟨F,inc,s,fun t => ?_⟩
          rcases le_or_gt (w e) t with u|u
          · exact zero _ u
          refine ⟨g,?_,by rwa [eq t u]⟩
          intro i hi _
          by_cases z : i=e
          · exact z.symm ▸ d
          exact m _ (Finset.mem_erase.mpr ⟨z,hi⟩)
        refine ⟨insert e F,Finset.insert_subset he inc,add _ s _ g (fun i hi => m i (f hi)) d,fun t => ?_⟩
        rw [Finset.filter_insert]
        split
        next u =>
          let r := fun i => if i=g e.1 then g e.2 else i
          refine ⟨r ∘ g,?_,?_⟩
          · intro i hi _
            by_cases z : i=e
            · subst i;simp [r]
            simp [m _ (Finset.mem_erase.mpr ⟨z,hi⟩)]
          have z : P.image g ⊆ insert (g e.1) (P.image (r ∘ g)) := by
            intro b hb
            obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
            by_cases k : g i=g e.1
            · simp [k]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,by simp [r,k]⟩)
          have b := (Finset.card_le_card z).trans (Finset.card_insert_le _ _)
          rw [eq t u,Finset.card_insert_of_notMem (fun c => n (f c))]
          omega
        exact zero t (by omega)
    obtain ⟨F,sub,s,h⟩ := aux E (Finset.Subset.refl _)
    refine ⟨F,sub,s,fun t => ?_⟩
    obtain ⟨g,r,p⟩ := h t
    constructor
    · have z := bound F sub s t g (fun i hi => r i (sub hi))
      exact ⟨g,r,by omega⟩
    rintro _ ⟨j,m,rfl⟩
    have z := bound F sub s t j (fun i hi => m i (sub hi))
    omega
  have threshold (P : Finset ℕ) (w : ℕ × ℕ → ℕ) (H : ℕ) (k : ℕ → ℕ)
      (E : Finset (ℕ × ℕ)) (e : E = (P ×ˢ P).filter fun e => e.1 < e.2)
      (bound : ∀ i ∈ E,w i ≤ H)
      (hk : ∀ t < H, IsGreatest {m : ℕ | ∃ g : ℕ → ℕ, m = (P.image g).card ∧
        ∀ a ∈ E,t < w a → g a.1=g a.2} (k t)) :
      ∃ F ⊆ E, (∀ S ⊆ P,(F.filter fun a => a.1 ∈ S ∧ a.2 ∈ S).card ≤ S.card-1) ∧
        (∑ t ∈ Finset.range H,(P.card-k t)) = ∑ i ∈ F,w i := by
    subst E
    obtain ⟨F,sub,s,h⟩ := forest P w
    have l : F.card ≤ P.card-1 := by
      have a := s P (Finset.Subset.refl _)
      rwa [Finset.filter_true_of_mem (fun i hi => Finset.mem_product.mp (Finset.mem_filter.mp (sub hi)).1)] at a
    refine ⟨F,sub,s,?_⟩
    calc
      _ = ∑ t ∈ Finset.range H,∑ i ∈ F,if t < w i then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨⟨g,a,b⟩,u⟩ := h t
        obtain ⟨⟨j,m,n⟩,v⟩ := hk t (Finset.mem_range.mp ht)
        have c := u ⟨j,n,m⟩
        have d := v ⟨g,b,a⟩
        have p := Finset.card_filter_le F (fun i => t < w i)
        rw [Finset.sum_boole,Nat.cast_id]
        omega
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_boole,Nat.cast_id,show (Finset.range H).filter (fun t => t < w i) =
          Finset.range (w i) by
            ext t
            simp only [Finset.mem_filter,Finset.mem_range]
            have := bound i (sub hi)
            omega,Finset.card_range]
  have cost (P U : Finset ℕ) (A : ℕ → Finset ℕ) (h : ∀ p ∈ P,A p ⊆ U)
      (F : Finset (ℕ × ℕ)) (sub : F ⊆ P ×ˢ P)
      (s : ∀ S ⊆ P,(F.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card ≤ S.card-1) :
      (P.biUnion A).card + (∑ e ∈ F,(A e.1 ∩ A e.2).card) ≤ (∑ p ∈ P,(A p).card) ∧
      (((P.biUnion A).card + (∑ e ∈ F,(A e.1 ∩ A e.2).card) = ∑ p ∈ P,(A p).card) ↔
      ∀ x ∈ U,let S := P.filter fun p => x ∈ A p
              (F.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card = S.card-1) := by
    let S := fun x => P.filter fun p => x ∈ A p
    let N := fun x => (F.filter fun e => e.1 ∈ S x ∧ e.2 ∈ S x).card
    let Z := fun x => if x ∈ P.biUnion A then (1:ℕ) else 0
    have a : (P.biUnion A).card = ∑ x ∈ U,Z x := by
      unfold Z
      rw [Finset.sum_boole,Nat.cast_id]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      refine ⟨fun u => ⟨?_,u⟩,And.right⟩
      obtain ⟨i,p,r⟩ := Finset.mem_biUnion.mp u
      exact h i p r
    have cnt (T : Finset ℕ) (t : T ⊆ U) : T.card = ∑ x ∈ U, if x ∈ T then (1:ℕ) else 0 := by
      rw [Finset.sum_boole,Nat.cast_id]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun e => ⟨t e,e⟩,And.right⟩
    have b : (∑ p ∈ P,(A p).card) = ∑ x ∈ U,(S x).card := by
      calc
        _ = ∑ p ∈ P,∑ x ∈ U,if x ∈ A p then (1:ℕ) else 0 :=
          Finset.sum_congr rfl fun p hp => cnt _ (h p hp)
        _ = _ := by rw [Finset.sum_comm];simp [Finset.sum_boole,S]
    have c : (∑ e ∈ F,(A e.1 ∩ A e.2).card) = ∑ x ∈ U,N x := by
      calc
        _ = ∑ e ∈ F,∑ x ∈ U,if x ∈ A e.1 ∩ A e.2 then (1:ℕ) else 0 :=
          Finset.sum_congr rfl fun e he => cnt _ (Finset.inter_subset_left.trans (h _ (Finset.mem_product.mp (sub he)).1))
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_boole,Nat.cast_id]
          unfold N
          congr 1
          ext e
          by_cases m : e ∈ F
          · obtain ⟨l,r⟩ := Finset.mem_product.mp (sub m)
            simp [m,S,l,r]
          simp [m]
    have point (x) : Z x + ((S x).card-1) = (S x).card := by
      have e : x ∈ P.biUnion A ↔ (S x).Nonempty := by simp [S,Finset.Nonempty]
      unfold Z
      rw [← Finset.card_pos] at e
      split
      next m => have := e.mp m;omega
      next m => have := mt e.mpr m;omega
    have le (x) (_ : x ∈ U) : N x ≤ (S x).card-1 := s _ (Finset.filter_subset _ _)
    rw [a,b,c,show (∑ x ∈ U,(S x).card) = (∑ x ∈ U,Z x) + ∑ x ∈ U,((S x).card-1) by
      rw [← Finset.sum_add_distrib];exact Finset.sum_congr rfl fun x _ => (point x).symm]
    exact ⟨Nat.add_le_add_left (Finset.sum_le_sum le) _,by rw [Nat.add_left_cancel_iff];exact Finset.sum_eq_sum_iff_of_le le⟩
  intro P U q C H w err k primes _ A E ha hw hk D B
  obtain ⟨F,sub,s,e⟩ := threshold P w H k E rfl (fun i hi => (hw i hi).1) hk
  have f : F ⊆ P ×ˢ P := sub.trans (Finset.filter_subset _ _)
  have r := (cost P U A (fun _ _ => Finset.filter_subset _ _) F f s).1
  have l := s P (Finset.Subset.refl _)
  rw [Finset.filter_true_of_mem (fun i hi => Finset.mem_product.mp (f hi))] at l
  have b : (∑ i ∈ F,err i) ≤ B := Finset.le_sup (f := fun Z => ∑ i ∈ Z,err i)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,l⟩)
  have v := Finset.sum_le_sum (s := F) fun i hi => (hw i (sub hi)).2
  rw [Finset.sum_add_distrib] at v
  have m : ((P.biUnion A).card : ℚ) + D ≤ (↑(∑ i ∈ P,(A i).card):ℚ)+B := by
    unfold D
    exact_mod_cast (show (P.biUnion A).card + (∑ t ∈ Finset.range H,(P.card-k t)) ≤
      (∑ i ∈ P,(A i).card)+B by omega)
  apply m.trans
  apply add_le_add_left
  rw [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (by exact_mod_cast (primes p hp).pos : (0:ℚ) < p)).mpr
    (by rw [mul_comm];exact_mod_cast ha p hp)
