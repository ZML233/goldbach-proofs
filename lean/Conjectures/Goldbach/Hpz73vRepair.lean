import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.Hpz73vRepair : (by
  classical
  exact
    ∀ (I : Finset ℕ) (a : ℕ → ℕ) (A : ℕ → Finset ℕ)
        (f : ℕ → ℕ) (D : Finset ℕ) (d : ℕ) (r : ℕ → ℕ),
      0 < d → Set.InjOn f I → (∀ i ∈ I, f i ∈ A (a i)) →
      (∀ x : ℕ, ((I.image a).filter (fun j => x ∈ A j)).card ≤ d) →
      (∀ j ∈ I.image a, 2*d*(I.filter (fun i => a i = j)).card + D.card ≤ (A j).card) →
      let k := (I.filter (fun i => f i ∈ D)).card
      (∀ h ∈ Finset.Icc 1 k, I.card < h*(2^(r h+2)-1)) →
      ∃ g : ℕ → ℕ, Set.InjOn g I ∧ (∀ i ∈ I, g i ∈ A (a i) \ D) ∧
        (I.filter (fun i => f i ≠ g i)).card ≤ k + ∑ h ∈ Finset.Icc 1 k, r h) := by
  classical
  have augment (I M : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℕ) (r : ℕ)
      (sub : M ⊆ I) (inj : Set.InjOn f ↑M) (valid : ∀ i ∈ M,f i ∈ A i)
      (exp : ∀ S ⊆ I, 2*S.card ≤ (S.biUnion A).card)
      (size : I.card < (I \ M).card*(2^(r+2)-1)) :
      ∃ x ∈ I \ M, ∃ g : ℕ → ℕ, Set.InjOn g ↑(insert x M) ∧
          (∀ i ∈ insert x M,g i ∈ A i) ∧ (M.filter fun i => g i ≠ f i).card ≤ r := by
    by_contra! no
    let H := I \ M
    let reach := fun (S : Finset ℕ) (k i : ℕ) =>
      ∃ x ∈ H, ∃ g : ℕ → ℕ,
        let T := (insert x M).erase i
        Set.InjOn g ↑T ∧ (∀ l ∈ T,g l ∈ A l ∧ g l ∈ M.image f ∧ ((l ∈ M ∧ g l=f l) ∨ g l ∈ (M ∩ S).image f)) ∧
          (∀ l ∈ M, l ∉ S → g l=f l) ∧ ((M.erase i).filter fun l => g l ≠ f l).card + (if i ∈ M then 1 else 0) ≤ k
    have act (S k i) (hi : i ∈ S) (p : reach S k i) (y) (hy : y ∈ A i) :
        ∃ x ∈ H, ∃ a : ℕ → ℕ, (∀ l ∈ M,l ∉ S → a l=f l) ∧
          (M.filter fun l => a l ≠ f l).card ≤ k ∧ a i=y ∧
          (∀ l ∈ insert x M,a l ∈ A l) ∧
          (∀ l ∈ (insert x M).erase i,a l ∈ M.image f ∧ ((l ∈ M ∧ a l=f l) ∨ a l ∈ (M ∩ S).image f)) ∧
          Set.InjOn a ↑((insert x M).erase i) := by
      obtain ⟨x,xh,g,u,v,w,t⟩ := p
      let a := fun l => if l=i then y else g l
      refine ⟨x,xh,a,?_,?_,by simp [a],?_,?_,?_⟩
      · intro l m n
        simpa [a,show l ≠ i from fun e => n (e.symm ▸ hi)] using w l m n
      · let Z := (M.erase i).filter fun l => g l ≠ f l
        have b : (M.filter fun l => a l ≠ f l) ⊆ Z ∪ (M.filter fun l => l=i) := by
          intro l m
          obtain ⟨q,d⟩ := Finset.mem_filter.mp m
          by_cases e : l=i
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨q,e⟩)
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e,q⟩,by simpa [a,e] using d⟩)
        have z := (Finset.card_le_card b).trans (Finset.card_union_le _ _)
        have m : (M.filter fun l => l=i).card = if i ∈ M then 1 else 0 := by
          by_cases e : i ∈ M <;> simp [Finset.filter_eq',e]
        rw [m] at z
        exact z.trans t
      · intro l m
        unfold a
        split
        next e => subst l;exact hy
        next e => exact (v l (Finset.mem_erase.mpr ⟨e,m⟩)).1
      · intro l h
        simpa only [a,ite_eq_right (Finset.mem_erase.mp h).1] using (v l h).2
      intro l m j n e
      exact u m n (by simpa only [a,ite_eq_right (Finset.mem_erase.mp m).1,ite_eq_right (Finset.mem_erase.mp n).1] using e)
    have grow (k) (b : k ≤ r+1) : ∃ S ⊆ I,H ⊆ S ∧ H.card*(2^(k+1)-1) ≤ S.card ∧
        (∀ i ∈ S,reach S k i) := by
      induction k with
      | zero =>
        refine ⟨H,Finset.sdiff_subset,Finset.Subset.refl _,by simp,?_⟩
        intro i h
        have n := (Finset.mem_sdiff.mp h).2
        refine ⟨i,h,f,?_⟩
        simp only [Finset.erase_insert n]
        exact ⟨inj,fun l m => ⟨valid l m,Finset.mem_image_of_mem _ m,Or.inl ⟨m,trivial⟩⟩,
          fun _ _ _ => trivial,by simp [n]⟩
      | succ k ih =>
        obtain ⟨S,s,m,t,u⟩ := ih (by omega)
        let T := M.filter fun j => f j ∈ S.biUnion A
        have cover : S.biUnion A ⊆ T.image f := by
          intro y hy
          obtain ⟨i,l,w⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨x,xh,g,_,v,e,h,g1,g2⟩ := act S k i l (u i l) y w
          by_cases z : y ∈ M.image f
          · obtain ⟨j,p,rfl⟩ := Finset.mem_image.mp z
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨p,hy⟩)
          have d (j) (a : j ∈ insert x M) (c : g j=y) : j=i := by
            by_contra n
            exact z (c ▸ (g1 j (Finset.mem_erase.mpr ⟨n,a⟩)).1)
          have q : Set.InjOn g ↑(insert x M) := by
            intro a ha j hj p
            by_cases x1 : a=i
            · exact x1.trans (d j hj (p.symm.trans (x1.symm ▸ e))).symm
            by_cases x2 : j=i
            · exact (d a ha (p.trans (x2.symm ▸ e))).trans x2.symm
            exact g2 (Finset.mem_erase.mpr ⟨x1,ha⟩) (Finset.mem_erase.mpr ⟨x2,hj⟩) p
          have := no x xh g q h
          omega
        let Z := H ∪ T
        have ss : S ⊆ Z := by
          intro i hi
          by_cases j : i ∈ M
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨j,
              Finset.mem_biUnion.mpr ⟨i,hi,valid _ j⟩⟩)
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨s hi,j⟩)
        refine ⟨Z,Finset.union_subset Finset.sdiff_subset ((Finset.filter_subset _ _).trans sub),
          Finset.subset_union_left,?_,?_⟩
        · have e : Disjoint H T := Finset.disjoint_left.mpr fun _ a h =>
            (Finset.mem_sdiff.mp a).2 (Finset.mem_filter.mp h).1
          have q := (exp S s).trans ((Finset.card_le_card cover).trans Finset.card_image_le)
          unfold Z
          rw [Finset.card_union_of_disjoint e,pow_succ]
          have z : 2^(k+1)-1+1=2^(k+1) := Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega))
          have a := congrArg (fun v : ℕ => H.card*v) z
          rw [Nat.mul_add,Nat.mul_one] at a
          have p : 2^(k+1)*2-1=(2^(k+1)-1)*2+1 := by omega
          rw [p,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
          omega
        intro j hj
        by_cases d : j ∈ S
        · obtain ⟨x,a,g,h1,h2,h3,h4⟩ := u j d
          refine ⟨x,a,g,h1,?_,fun l p q => h3 l p (fun z => q (ss z)),h4.trans (by omega)⟩
          intro l p
          obtain ⟨e,f1,f2⟩ := h2 l p
          exact ⟨e,f1,f2.imp_right fun v => Finset.image_subset_image
            (Finset.inter_subset_inter (Finset.Subset.refl _) ss) v⟩
        have jt : j ∈ T := (Finset.mem_union.mp hj).resolve_left fun v => d (m v)
        obtain ⟨jm,jf⟩ := Finset.mem_filter.mp jt
        obtain ⟨i,l,w⟩ := Finset.mem_biUnion.mp jf
        obtain ⟨x,xh,g,r1,v,e,h,g1,g2⟩ := act S k i l (u i l) (f j) w
        have q (a) (ha : a ∈ (insert x M).erase j) (p : g a=f j) : a=i := by
          obtain ⟨n,c⟩ := Finset.mem_erase.mp ha
          by_contra z
          have b := (g1 a (Finset.mem_erase.mpr ⟨z,c⟩)).2
          rcases b with b|b
          · exact n (inj b.1 jm (b.2.symm.trans p))
          obtain ⟨b,hb,t⟩ := Finset.mem_image.mp b
          obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hb
          exact d ((inj h1 jm (t.trans p)) ▸ h2)
        refine ⟨x,xh,g,?_,?_,fun l p m => r1 l p (fun z => m (ss z)),?_⟩
        · intro a ha b hb eq
          by_cases l1 : a=i
          · exact l1.trans (q b hb (eq.symm.trans (l1.symm ▸ e))).symm
          by_cases l2 : b=i
          · exact (q a ha (eq.trans (l2.symm ▸ e))).trans l2.symm
          exact g2 (Finset.mem_erase.mpr ⟨l1,(Finset.mem_erase.mp ha).2⟩)
            (Finset.mem_erase.mpr ⟨l2,(Finset.mem_erase.mp hb).2⟩) eq
        · intro a ha
          have p := (Finset.mem_erase.mp ha).2
          refine ⟨h _ p,?_⟩
          by_cases n : a=i
          · rw [n,e]
            exact ⟨Finset.mem_image_of_mem _ jm,Or.inr (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨jm,hj⟩))⟩
          obtain ⟨v,l⟩ := g1 a (Finset.mem_erase.mpr ⟨n,p⟩)
          exact ⟨v,l.imp_right fun b => Finset.image_subset_image
            (Finset.inter_subset_inter (Finset.Subset.refl _) ss) b⟩
        rw [ite_eq_left jm]
        exact Nat.add_le_add_right ((Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.erase_subset j M))).trans v) _
    obtain ⟨S,s,_,l,_⟩ := grow (r+1) le_rfl
    exact (not_le.mpr size) (l.trans (Finset.card_le_card s))
  intro I a A f D d r hd inj valid freq bound k h
  let B := fun i => A (a i) \ D
  have expand (S) (s : S ⊆ I) : 2*S.card ≤ (S.biUnion B).card := by
    let P := S.image a
    let U := S.biUnion B
    have low (j) (p : j ∈ P) : 2*d*(S.filter fun i => a i=j).card ≤ (A j \ D).card := by
      have l := bound j (Finset.image_subset_image s p)
      have m := Finset.card_sdiff_add_card (A j) D
      have n := Finset.card_le_card (show A j ⊆ A j ∪ D from Finset.subset_union_left)
      have t := Nat.mul_le_mul_left (2*d) (Finset.card_le_card (Finset.filter_subset_filter (fun i => a i=j) s))
      omega
    have t : 2*d*S.card ≤ U.card*d := by
      have e := Finset.sum_fiberwise_of_maps_to (s := S) (t := P) (g := a)
        (fun i hi => Finset.mem_image_of_mem _ hi) (fun _ => (1:ℕ))
      simp only [Finset.sum_const,smul_eq_mul,mul_one] at e
      rw [← e,Finset.mul_sum]
      calc
        _ ≤ ∑ j ∈ P,∑ x ∈ U,if x ∈ A j then (1:ℕ) else 0 := by
          apply Finset.sum_le_sum
          intro j p
          rw [Finset.sum_boole,Nat.cast_id]
          refine (low j p).trans (Finset.card_le_card ?_)
          obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp p
          exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,m,hx⟩,(Finset.mem_sdiff.mp hx).1⟩
        _ ≤ ∑ _x ∈ U,d := by
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro x _
          rw [Finset.sum_boole,Nat.cast_id]
          exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image s))).trans (freq x)
        _ = _ := by simp
    rw [mul_right_comm] at t
    exact Nat.le_of_mul_le_mul_right t hd
  have work (n : ℕ) (l : n ≤ k) (M : Finset ℕ) (s : M ⊆ I) (c : (I \ M).card=n)
      (g : ℕ → ℕ) (u : Set.InjOn g ↑M) (v : ∀ i ∈ M,g i ∈ B i) :
      ∃ y, Set.InjOn y ↑I ∧ (∀ i ∈ I,y i ∈ B i) ∧
        (M.filter fun i => g i ≠ y i).card ≤ ∑ j ∈ Finset.Icc 1 n, r j := by
    induction n generalizing M g with
    | zero =>
      have eq := Finset.Subset.antisymm s (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp c))
      subst M
      exact ⟨g,u,v,by simp⟩
    | succ n ih =>
      have t := h (n+1) (Finset.mem_Icc.mpr ⟨by omega,l⟩)
      obtain ⟨x,p,y,m,b,e⟩ := augment I M B g (r (n+1)) s u v expand (by rwa [c])
      obtain ⟨q,w⟩ := Finset.mem_sdiff.mp p
      have z := Finset.insert_subset q s
      have a : (I \ insert x M).card=n := by
        have i := Finset.card_sdiff_add_card_eq_card z
        rw [Finset.card_insert_of_notMem w] at i
        have j := Finset.card_sdiff_add_card_eq_card s
        omega
      obtain ⟨Y,j,d1,d2⟩ := ih (by omega) _ z a _ m b
      refine ⟨Y,j,d1,?_⟩
      have sub : (M.filter fun i => g i ≠ Y i) ⊆
          (M.filter fun i => y i ≠ g i) ∪ ((insert x M).filter fun i => y i ≠ Y i) := by
        intro i hi
        obtain ⟨v,h⟩ := Finset.mem_filter.mp hi
        by_cases k : y i=g i
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem v,k.symm ▸ h⟩)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨v,k⟩)
      have t := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      rw [show Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) by ext;simp;omega,Finset.sum_insert (by simp)]
      omega
  let M := I.filter fun i => f i ∉ D
  have s : M ⊆ I := Finset.filter_subset _ _
  have c : I \ M = I.filter fun i => f i ∈ D := by ext;simp [M];tauto
  obtain ⟨g,l,p,u⟩ := work k le_rfl M s (by rw [c]) f (inj.mono s)
    (fun i h => Finset.mem_sdiff.mpr ⟨valid _ (s h),(Finset.mem_filter.mp h).2⟩)
  refine ⟨g,l,p,?_⟩
  have sub : (I.filter fun i => f i ≠ g i) ⊆ (I \ M) ∪ M.filter fun i => f i ≠ g i := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff] at *
    tauto
  have t := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [c] at t
  exact t.trans (Nat.add_le_add_left u _)
