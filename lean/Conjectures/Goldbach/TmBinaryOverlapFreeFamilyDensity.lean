import Mathlib
theorem binUpper (n m : ℕ) (X : Fin m → ℕ → Bool)
    (inj : ∀ a b, (∀ i, i < n → X a i = X b i) → a = b)
    (dis : ∀ a b, ∀ r : ℕ, 0 < r → r < n → ∃ j, j < r ∧ X a j ≠ X b (n-r+j)) :
    n*m ≤ 2^n := by
  by_cases hn : n = 0
  · simp [hn]
  let _ : NeZero n := ⟨hn⟩
  let F (p : Fin n × Fin m) (q : Fin n) := X p.2 (q+p.1).val
  have ng (s t : Fin n) (a b : Fin m) (e : F (s,a) = F (t,b)) (lt : s.val < t.val) : False := by
    obtain ⟨j,hj,ne⟩ := dis a b (n-(t.val-s.val)) (by omega) (by omega)
    let u : Fin n := ⟨j,by omega⟩
    have eq := congrFun e (u-s)
    change X a (u-s+s).val = X b (u-s+t).val at eq
    rw [sub_add_cancel,show u-s+t = u+(t-s) by abel] at eq
    have v : (t-s).val = t.val-s.val := by
      rw [Fin.sub_val_of_le (show s ≤ t from le_of_lt lt)]
    have h : (u+(t-s)).val = n-(n-(t.val-s.val))+j := by
      rw [Fin.val_add,v,Nat.mod_eq_of_lt (by dsimp [u]; omega)]
      dsimp [u]; omega
    rw [h] at eq
    exact ne eq
  have h : Function.Injective F := by
    rintro ⟨s,a⟩ ⟨t,b⟩ e
    obtain lt|eq|gt := lt_trichotomy s t
    · exact (ng s t a b e lt).elim
    · subst t
      suffices a = b by rw [this]
      apply inj
      intro i hi
      have r := congrFun e ((⟨i,hi⟩ : Fin n)-s)
      simpa [F] using r
    · exact (ng t s b a e.symm gt).elim
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective F h
def safeB (k l : ℕ) (x : Fin l → Bool) : Prop :=
  (∃ i : Fin l, i.val < k ∧ x i = true) ∧
  ∀ j : ℕ, j+k < l → ¬ (∀ i : Fin l, j ≤ i.val → i.val ≤ j+k → x i = decide (i.val = j))
def encodeB (k l : ℕ) (x : Fin l → Bool) (i : ℕ) : Bool :=
  if i < k then false else if i = k then true else if h : i-k-1 < l then x ⟨i-k-1,h⟩ else true
theorem buildB (k l n : ℕ) (hk : 3 ≤ k) (hn : n = k+2+l) (hl : k ≤ l)
    (x y : Fin l → Bool) (hx : safeB k l x) (hy : safeB k l y) :
    ((∀ i, i < n → encodeB k l x i = encodeB k l y i) → x = y) ∧
    ∀ r : ℕ, 0 < r → r < n → ∃ j, j < r ∧ encodeB k l x j ≠ encodeB k l y (n-r+j) := by
  classical
  have atPos (w : Fin l → Bool) (i : Fin l) : encodeB k l w (k+1+i.val) = w i := by
    unfold encodeB
    rw [ite_eq_right (by omega),ite_eq_right (by omega),dif_pos (by omega)]
    congr 1
    ext
    simp only [Fin.val_mk]
    omega
  constructor
  · intro eq
    funext i
    rw [← atPos x i,← atPos y i]
    exact eq _ (by omega)
  intro r hr rn
  by_contra! eq
  have zeros (i : ℕ) (a : i < k) (b : i < r) : encodeB k l y (n-r+i) = false := by
    rw [← eq i b]
    simp [encodeB,a]
  have kr : k < r := by
    by_contra! h
    have a := zeros (r-1) (by omega) (by omega)
    unfold encodeB at a
    rw [ite_eq_right (by omega),ite_eq_right (by omega),dif_neg (by omega)] at a
    contradiction
  have off : k < n-r := by
    by_contra! h
    have a := zeros (k-(n-r)) (by omega) (by omega)
    rw [Nat.add_sub_of_le h] at a
    simp [encodeB] at a
  have run : ∃ j : ℕ, j+k ≤ l ∧ ∀ i : Fin l, j ≤ i.val → i.val < j+k → y i = false := by
    have a := zeros (k-1) (by omega) (by omega)
    have fit : n-r+(k-1)-k-1 < l := by
      by_contra h
      unfold encodeB at a
      rw [ite_eq_right (by omega),ite_eq_right (by omega),dif_neg h] at a
      contradiction
    refine ⟨n-r-k-1,by omega,?_⟩
    intro i le lt
    rw [← atPos y i, show k+1+i.val = n-r+(k+1+i.val-(n-r)) by omega]
    exact zeros _ (by omega) (by omega)
  let j := Nat.find run
  have a : j+k ≤ l ∧ ∀ i : Fin l, j ≤ i.val → i.val < j+k → y i = false := Nat.find_spec run
  have jp : 0 < j := by
    obtain ⟨i,ik,t⟩ := hy.1
    by_contra h
    have := a.2 i (by omega) (by omega)
    exact Bool.noConfusion (t.symm.trans this)
  apply hy.2 (j-1) (by omega)
  intro i le lt
  by_cases b : i.val = j-1
  · rw [decide_eq_true b]
    by_contra! h
    have f : y i = false := by cases e : y i <;> simp [e] at *
    have small : j ≤ j-1 := by
      apply Nat.find_min' run
      refine ⟨by omega,?_⟩
      intro u p q
      by_cases c : u.val = i.val
      · rw [Fin.ext c];exact f
      exact a.2 u (by omega) (by omega)
    omega
  rw [decide_eq_false b]
  exact a.2 i (by omega) (by omega)
open Finset
open scoped Classical
def fixedB (l j t : ℕ) (p : Fin l → Bool) :=
  (univ : Finset (Fin l → Bool)).filter fun x => ∀ i : Fin l, j ≤ i.val → i.val < j+t → x i = p i
lemma boundB (l j t : ℕ) (p : Fin l → Bool) (hl : j+t ≤ l) :
    (fixedB l j t p).card ≤ 2^(l-t) := by
  let f (x : ↥(fixedB l j t p)) (a : Fin (l-t)) :=
    if a.val < j then x.val ⟨a.val,by omega⟩ else x.val ⟨a.val+t,by omega⟩
  have h : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    funext i
    by_cases a : i.val < j
    · by_cases b : i.val < l-t
      · simpa [f,a] using congrFun eq ⟨i.val,b⟩
      · omega
    by_cases b : i.val < j+t
    · rw [(mem_filter.mp x.property).2 i (by omega) b,(mem_filter.mp y.property).2 i (by omega) b]
    have r := congrFun eq ⟨i.val-t,by omega⟩
    simp only [f,ite_eq_right (show ¬ i.val-t < j by omega)] at r
    exact (show (⟨i.val-t+t,by omega⟩ : Fin l) = i by ext; simp;omega) ▸ r
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f h
noncomputable def goodB (k l : ℕ) := univ.filter (safeB k l)
theorem sizeB (k l n : ℕ) (hn : n = k+2+l) (he : n = 2^k) (hl : k ≤ l) :
    2^n ≤ 8*n*(goodB k l).card := by
  let F := fixedB l 0 k (fun _ => false)
  let T := fun j => fixedB l j (k+1) (fun i => decide (i.val = j))
  have cov : univ ⊆ goodB k l ∪ (F ∪ (range (l-k)).biUnion T) := by
    intro x _
    by_cases h : safeB k l x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply mem_union_right
    unfold safeB at h
    by_cases a : ∃ i : Fin l, i.val < k ∧ x i = true
    · have b := fun u => h ⟨a,u⟩
      obtain ⟨j,hh⟩ := not_forall.mp b
      obtain ⟨hj,hs⟩ := not_imp.mp hh
      have s := not_not.mp hs
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_univ _,fun i hi he => s i hi (by omega)⟩⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro i _ hi
      cases e : x i with
      | false => rfl
      | true => exact (a ⟨i,by omega,e⟩).elim
  have c := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le) _)) _))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at c
  have fc : F.card*n ≤ 2^l := by
    have e : 2^(l-k)*n = 2^l := by rw [he,← pow_add,Nat.sub_add_cancel hl]
    exact (Nat.mul_le_mul_right _ (boundB l 0 k _ (by omega))).trans e.le
  have tc : (∑ j ∈ range (l-k), (T j).card)*(2*n) ≤ (l-k)*2^l := by
    rw [sum_mul]
    have su : (∑ _j ∈ range (l-k), (2:ℕ)^l) = (l-k)*2^l := by simp
    rw [← su]
    apply sum_le_sum
    intro j hj
    have h := mem_range.mp hj
    have e : 2^(l-(k+1))*(2*n) = 2^l := by
      rw [he,Nat.mul_comm 2 (2^k),← pow_succ,← pow_add,Nat.sub_add_cancel (by omega)]
    exact (Nat.mul_le_mul_right _ (boundB l j (k+1) _ (by omega))).trans e.le
  have z := Nat.mul_le_mul_right ((2:ℕ)^l) (show l-k+2 ≤ n by omega)
  have e : (2:ℕ)^n = 4*n*2^l := by rw [hn,pow_add,pow_add,← hn,he];ring
  rw [e]
  nlinarith only [fc,tc,z,Nat.mul_le_mul_right (2*n) c]

theorem Conjectures.Goldbach.TmBinaryOverlapFreeFamilyDensity : (by
  exact
    ∀ k : ℕ, 3 ≤ k →
      let n := 2^k
      let family := fun m : ℕ =>
        ∃ X : Fin m → ℕ → Bool,
          (∀ a b, (∀ i, i < n → X a i = X b i) → a = b) ∧
          (∀ a b, ∀ r : ℕ, 0 < r → r < n → ∃ j, j < r ∧ X a j ≠ X b (n-r+j))
      (∀ m, family m → n*m ≤ 2^n) ∧
      (∃ m, family m ∧ 2^n ≤ 8*n*m)) := by
  classical
  intro k hk n family
  constructor
  · rintro m ⟨X,inj,dis⟩
    exact binUpper n m X inj dis
  have lb (a : ℕ) (ha : 3 ≤ a) : 2*a+2 ≤ 2^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ];omega
  let l := n-(k+2)
  have hu : 2*k+2 ≤ n := lb k hk
  have hn : n = k+2+l := by dsimp [l];omega
  have hl : k ≤ l := by omega
  let e := (Fintype.equivFinOfCardEq (α := ↥(goodB k l)) (Fintype.card_coe _)).symm
  refine ⟨(goodB k l).card,⟨fun a => encodeB k l (e a).val,?_,?_⟩,sizeB k l n hn rfl hl⟩
  · intro a b h
    apply e.injective
    apply Subtype.ext
    exact (buildB k l n hk hn hl _ _ (mem_filter.mp (e a).property).2
      (mem_filter.mp (e b).property).2).1 h
  · intro a b
    exact (buildB k l n hk hn hl _ _ (mem_filter.mp (e a).property).2
      (mem_filter.mp (e b).property).2).2
