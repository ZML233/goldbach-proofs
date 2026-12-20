import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz67sCell : (by
  classical
  exact
    ∀ (n : ℕ) (w : Fin n → ℝ) (a L t B : ℝ),
      2 ≤ n → 0 ≤ a → 0 ≤ t → 0 ≤ B →
      (∀ i, a ≤ w i) → (∑ i, w i) ≤ L →
      let c := fun k : ℕ => (-1 : ℝ)^k * (Nat.choose n k : ℝ)
      (∀ r ∈ Finset.Icc 1 n, ((n-r : ℕ) : ℝ)*a ≤ L-t →
        ∀ j ∈ Finset.Icc r n,
          (n : ℝ) * (Nat.choose (n-2) (r-1) : ℝ) * a +
          |∑ k ∈ Finset.Icc r j, c k| * (L-t-((n-r : ℕ) : ℝ)*a) ≤ B) →
      let W := fun S : Finset (Fin n) => ∑ i ∈ S, w i
      |∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (if t < W S then (-1 : ℝ)^S.card * (L-W S) else 0)| ≤ B) := by
  classical
  have average :
    ∀ (n : ℕ) (f : Finset (Fin n) → ℝ),
      let P := fun (e : Equiv.Perm (Fin n)) (k : ℕ) =>
        (Finset.univ.filter (fun i : Fin n => i.val < k)).image e
      (∑ e : Equiv.Perm (Fin n), ∑ k ∈ Finset.range (n+1),
        (Nat.choose n k : ℝ) * f (P e k)) =
        (Nat.factorial n : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S := by
    intro n f P
    let I := (Finset.univ : Finset (Fin n))
    let K := Finset.range (n+1)
    have size : I.card=n := by simp [I]
    have parts : I.powerset = K.biUnion (fun k => I.powersetCard k) := by
      rw [Finset.powerset_card_biUnion,size]
    have dj : Set.PairwiseDisjoint ↑K (fun k => I.powersetCard k) := by
      intro i _ j _ h
      exact Finset.disjoint_left.mpr fun _ u v => h ((Finset.mem_powersetCard.mp u).2.symm.trans
        (Finset.mem_powersetCard.mp v).2)
    rw [Finset.sum_comm,show (Finset.univ : Finset (Fin n)).powerset = _ from parts,Finset.sum_biUnion dj,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    let J := I.filter fun i => i.val < k
    have l : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have jsize : J.card=k := by
      rw [← Finset.card_range k]
      apply Finset.card_bij (fun i _ => i.val)
      · exact fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · exact fun _ _ _ _ e => Fin.ext e
      intro i hi
      have a := Finset.mem_range.mp hi
      exact ⟨⟨i,a.trans_le l⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,rfl⟩
    let T := I.powersetCard k
    have perm (S) (h : S ∈ T) :
        (∑ e : Equiv.Perm (Fin n), f (S.image e)) = ∑ e : Equiv.Perm (Fin n), f (P e k) := by
      have eq := (Finset.mem_powersetCard.mp h).2.trans jsize.symm
      let u : {x // x ∈ J} ≃ {x // x ∈ S} := Fintype.equivOfCardEq (by simpa using eq.symm)
      let p := u.extendSubtype
      have im : J.image p = S := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.image_subset_iff.mpr fun x hx => Equiv.extendSubtype_mem u x hx
        rw [Finset.card_image_of_injective _ p.injective,eq]
      let E : Equiv.Perm (Equiv.Perm (Fin n)) :=
        ⟨fun e => p.trans e,fun e => p.symm.trans e,by intro e;ext;simp,by intro e;ext;simp⟩
      rw [← Equiv.sum_comp E (fun e => f (P e k))]
      apply Finset.sum_congr rfl
      intro e _
      rw [← im,Finset.image_image]
      rfl
    have each (e : Equiv.Perm (Fin n)) :
        (∑ S ∈ T, f (S.image e)) = ∑ S ∈ T, f S := by
      have mem (e : Equiv.Perm (Fin n)) (S) (h : S ∈ T) : S.image e ∈ T := by
        apply Finset.mem_powersetCard.mpr
        rw [Finset.card_image_of_injective _ e.injective]
        exact ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp h).2⟩
      apply Finset.sum_bij' (fun S _ => S.image e) (fun S _ => S.image e.symm) (mem e) (mem e.symm)
      · intro S _
        simp [Finset.image_image]
      · intro S _
        simp [Finset.image_image]
      exact fun _ _ => rfl
    have a := Finset.sum_congr (s₁ := T) rfl perm
    rw [Finset.sum_comm] at a
    simp only [each,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at a
    rw [← Finset.mul_sum,← show T.card = n.choose k by unfold T;rw [Finset.card_powersetCard,size]]
    exact a.symm
  have slope :
    ∀ (n r : ℕ) (a C : ℝ) (h : ℕ → ℝ),
      2 ≤ n → 1 ≤ r → r ≤ n → 0 ≤ a → 0 ≤ C → 0 ≤ h n →
      (∀ k, r ≤ k → k < n → h (k+1) + a ≤ h k) →
      let c := fun k : ℕ => (-1 : ℝ)^k * (Nat.choose n k : ℝ)
      (∀ j ∈ Finset.Icc r n, |∑ k ∈ Finset.Icc r j, c k| ≤ C) →
      |(∑ k ∈ Finset.Icc r n, c k * h k) -
        (-1 : ℝ)^r * (n : ℝ) * (Nat.choose (n-2) (r-1) : ℝ) * a| ≤
        C * (h r - ((n-r : ℕ) : ℝ)*a) := by
    intro n r a C h hn hr rn _ cpos endh step c prefixBd
    let T := fun k => (-1:ℝ)^k*n*(Nat.choose (n-2) (k-1):ℝ)
    have diff (k) (hk : 1 ≤ k) : c k * ((n-k:ℕ):ℝ) = T k - T (k+1) := by
      have e := Nat.choose_mul_succ_eq (n-1) k
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at e
      have u : Nat.choose (n-1) k = Nat.choose (n-2) (k-1) + Nat.choose (n-2) k := by
        simpa only [show (n-2).succ=n-1 by omega,show (k-1).succ=k by omega] using Nat.choose_succ_succ (n-2) (k-1)
      unfold T c
      rw [mul_assoc,← Nat.cast_mul,← e,u,Nat.cast_mul,Nat.cast_add,pow_succ,Nat.add_sub_cancel]
      ring
    have basic (k) (l : r ≤ k) :
        (∑ i ∈ Finset.Icc r k, c i*((n-i:ℕ):ℝ)) = T r-T (k+1) := by
      induction k, l using Nat.le_induction with
      | base => simpa using diff r hr
      | succ k l ih =>
        rw [show Finset.Icc r (k+1) = insert (k+1) (Finset.Icc r k) by
          ext i
          simp
          omega,Finset.sum_insert (by simp),ih,diff _ (by omega)]
        ring
    have exactSum := basic n rn
    have z : T (n+1)=0 := by
      unfold T
      rw [Nat.add_sub_cancel,Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [z,sub_zero] at exactSum
    let g := fun i => h i - ((n-i:ℕ):ℝ)*a
    have dec (i) (l : r ≤ i) (u : i < n) : g (i+1) ≤ g i := by
      unfold g
      rw [show n-i=n-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one]
      linarith [step i l u]
    let S := fun j => ∑ k ∈ Finset.Icc r j, c k
    let V := fun j => ∑ k ∈ Finset.Icc r j, c k * g k
    have bound (j) (lo : r ≤ j) (hi : j ≤ n) : |V j-S j*g j| ≤ C*(g r-g j) := by
      induction j, lo using Nat.le_induction with
      | base => simp [V,S]
      | succ j lo ih =>
        have eq : Finset.Icc r (j+1) = insert (j+1) (Finset.Icc r j) := by ext k;simp;omega
        have l : V (j+1)-S (j+1)*g (j+1) = V j-S j*g j + S j*(g j-g (j+1)) := by
          unfold V S
          rw [eq,Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
          ring
        rw [l]
        apply (abs_add_le _ _).trans
        have p := sub_nonneg.mpr (dec j lo hi)
        rw [abs_mul,abs_of_nonneg p]
        have v : |S j| ≤ C := prefixBd j (Finset.mem_Icc.mpr ⟨lo,by omega⟩)
        linarith [ih (by omega),mul_le_mul_of_nonneg_right v p]
    have l : |V n| ≤ C*g r := by
      have e : 0 ≤ g n := by simpa [g] using endh
      have b := abs_add_le (V n-S n*g n) (S n*g n)
      rw [sub_add_cancel,abs_mul,abs_of_nonneg e] at b
      have u : |S n| ≤ C := prefixBd n (Finset.mem_Icc.mpr ⟨rn,le_rfl⟩)
      linarith [bound n rn le_rfl,mul_le_mul_of_nonneg_right u e]
    unfold V g at l
    simp only [mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul,exactSum] at l
    rw [mul_sub C,← mul_assoc C]
    exact l
  intro n w a L t B hn ha ht hb lo total c H W
  let f := fun S => if t < W S then (-1:ℝ)^S.card*(L-W S) else 0
  let P := fun (e : Equiv.Perm (Fin n)) (k : ℕ) =>
    (Finset.univ.filter (fun i : Fin n => i.val < k)).image e
  let K := Finset.range (n+1)
  let T := fun e => ∑ k ∈ K, (Nat.choose n k:ℝ)*f (P e k)
  have each (e : Equiv.Perm (Fin n)) : |T e| ≤ B := by
    have z : P e 0 = ∅ := by simp [P]
    have step (k) (hk : k < n) : P e (k+1) = insert (e ⟨k,hk⟩) (P e k) ∧ e ⟨k,hk⟩ ∉ P e k := by
      have a1 : (Finset.univ.filter (fun i : Fin n => i.val < k+1)) =
          insert ⟨k,hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
        ext i
        simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
        omega
      simp [P,a1,e.injective.eq_iff]
    have card (k) (hk : k ≤ n) : (P e k).card = k := by
      induction k with
      | zero => simp [z]
      | succ k ih =>
        obtain ⟨u,v⟩ := step k hk
        rw [u,Finset.card_insert_of_notMem v,ih (by omega)]
    have inc (k) (hk : k < n) : W (P e k)+a ≤ W (P e (k+1)) := by
      obtain ⟨u,v⟩ := step k hk
      unfold W
      rw [u,Finset.sum_insert v,add_comm]
      exact add_le_add_left (lo _) _
    have endh : W (P e n) ≤ L := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => ha.trans (lo i))).trans total
    let J := K.filter (fun k => t < W (P e k))
    by_cases non : J.Nonempty
    · let r := J.min' non
      have m : r ∈ J := Finset.min'_mem _ _
      obtain ⟨k0,tr⟩ := Finset.mem_filter.mp m
      have rn := Nat.le_of_lt_succ (Finset.mem_range.mp k0)
      have hr : 1 ≤ r := by
        by_contra! h
        rw [show r=0 by omega,z] at tr
        simp [W] at tr
        exact ht.not_gt tr
      have lower (k) (l : r ≤ k) (u : k ≤ n) :
          W (P e r)+((k-r:ℕ):ℝ)*a ≤ W (P e k) := by
        induction k, l using Nat.le_induction with
        | base => simp
        | succ k l ih =>
          rw [show k+1-r=k-r+1 by omega,Nat.cast_add,Nat.cast_one]
          linarith [inc k u,ih (by omega)]
      have eq : T e = ∑ k ∈ Finset.Icc r n, c k*(L-W (P e k)) := by
        have d : J = Finset.Icc r n := by
          ext k
          constructor
          · intro h
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ h,Nat.le_of_lt_succ
              (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩
          intro h
          obtain ⟨l,u⟩ := Finset.mem_Icc.mp h
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
          linarith [lower k l u,mul_nonneg (Nat.cast_nonneg (α := ℝ) (k-r)) ha]
        rw [← d]
        unfold T J
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k h
        unfold f c
        rw [card k (Nat.le_of_lt_succ (Finset.mem_range.mp h))]
        split <;> ring
      let D := fun j => |∑ k ∈ Finset.Icc r j, c k|
      obtain ⟨j,hj,maxD⟩ := Finset.exists_max_image (Finset.Icc r n) D ⟨r,Finset.mem_Icc.mpr ⟨le_rfl,rn⟩⟩
      have top := H r (Finset.mem_Icc.mpr ⟨hr,rn⟩) (by linarith [lower n rn le_rfl]) j hj
      have h := slope n r a (D j) (fun k => L-W (P e k)) hn hr rn ha (abs_nonneg _)
        (sub_nonneg.mpr endh) (fun k _ u => by linarith [inc k u]) maxD
      let b := (n:ℝ)*(Nat.choose (n-2) (r-1):ℝ)*a
      have e1 : |(-1:ℝ)^r * b| = b := by
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ha
      rw [eq]
      let y := ∑ k ∈ Finset.Icc r n, c k*(L-W (P e k))
      have v := abs_add_le (y-(-1:ℝ)^r*b) ((-1:ℝ)^r*b)
      rw [sub_add_cancel,e1] at v
      have p : 0 ≤ D j := abs_nonneg _
      unfold b y at v
      unfold D at p h
      unfold c at v top p h ⊢
      simp only [mul_assoc] at v h ⊢
      linarith [mul_nonneg p (sub_nonneg.mpr tr.le)]
    have zz : T e = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have h : ¬t < W (P e k) := fun u => non ⟨k,Finset.mem_filter.mpr ⟨hk,u⟩⟩
      simp [f,h]
    rwa [zz,abs_zero]
  have u := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun e _ => each e))
  have a1 : (∑ e, T e) = (n.factorial:ℝ)*∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S := average n f
  rw [a1,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul] at u
  exact le_of_mul_le_mul_left u (by exact_mod_cast Nat.factorial_pos n)
