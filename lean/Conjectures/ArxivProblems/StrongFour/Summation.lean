import Conjectures.ArxivProblems.StrongFour.Eliminate

namespace FourBlocks
open Function Finset

variable {V : Type} [DecidableEq V]

def along (i : V) (A : Form V) : Form V := fun x y =>
  ∑ r, ∑ s, A (update x i r) (update y i s)

def originPart (i : V) (A : Form V) : Form V := fun x y =>
  if x i = 0 ∧ y i = 0 then along i A x y else 0

variable [Fintype V]

lemma at_origin (i : V) (A : Form V) : total A = total (originPart i A) := by
  unfold total
  rw [split_sum i (fun x => ∑ y, A x y)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x i = 0
  · simp only [hx,ite_true,originPart,true_and,along]
    conv_lhs =>
      arg 2
      ext r
      rw [split_sum i (A (update x i r))]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [sum_ite_irrel,sum_const_zero]
  simp [originPart,hx]

lemma two_slot_total {i j : V} (hne : i ≠ j) (A B : Form V)
    (h : ∀ x y, along j (along i A) x y = along j (along i B) x y) :
    total A = total B := by
  rw [at_origin i A,at_origin i B, at_origin j (originPart i A),at_origin j (originPart i B)]
  have d (D : Form V) (x y : V → R) :
      along j (originPart i D) x y =
      if x i = 0 ∧ y i = 0 then along j (along i D) x y else 0 := by
    simp only [along,originPart,update_of_ne hne,sum_ite_irrel,sum_const_zero]
  congr 1
  funext x y
  change (if x j = 0 ∧ y j = 0 then along j (originPart i A) x y else 0) =
    (if x j = 0 ∧ y j = 0 then along j (originPart i B) x y else 0)
  rw [d,d,h]

def cell (n : ℕ) (a b : R) := skew a b * (a-b)^n

def link (a b c d : R) := (a-c)*(b-d)*((a-d)*(b-c))

lemma cell_sum : (∑ a, ∑ b, cell 3 a b) = 3 := by decide +kernel

lemma link_sum :
    (∑ c, ∑ d, ∑ a, ∑ b, cell 1 a b * cell 1 c d * link a b c d) = 1 := by
  decide +kernel

def isolated (M : Edges V) (a : V → ℕ) : Form V := fun x y =>
  (∏ k, cell (a k) (x k) (y k)) * ∏ e ∈ M, band e x y

lemma isolated_eq (M : Edges V) (a : V → ℕ) :
    test (network M ∅ a) = total (isolated M a) := by
  unfold test
  congr 1
  funext x y
  simp only [network,weight,isolated,pillars,cell,prod_empty,mul_one,prod_mul_distrib,mul_assoc]

lemma empty_total (V : Type) [Fintype V] [DecidableEq V] :
    total (isolated (∅ : Edges V) (fun _ => 3)) = 3 ^ Fintype.card V := by
  simp only [isolated,total,prod_empty,mul_one]
  have h (x : V → R) : (∑ y : V → R, ∏ k, cell 3 (x k) (y k)) =
      ∏ k, ∑ b : R, cell 3 (x k) b :=
    (Fintype.prod_sum (fun k => cell 3 (x k))).symm
  simp only [h]
  rw [← Fintype.prod_sum (fun (_ : V) (a : R) => ∑ b, cell 3 a b)]
  simp only [cell_sum,prod_const,card_univ]

def pin (i j : V) (x : V → R) (a c : R) : V → R := update (update x j c) i a

def outside (i j : V) (M : Edges V) (a : V → ℕ) : Form V := fun x y =>
  (∏ k ∈ (univ.erase i).erase j, cell (a k) (x k) (y k)) * ∏ e ∈ M, band e x y

omit [Fintype V] in
lemma pin_off {i j k : V} (hi : k ≠ i) (hj : k ≠ j) (x : V → R) (a c : R) :
    pin i j x a c k = x k := by simp [pin,hi,hj]

lemma isolated_pin {i j : V} {M : Edges V} (hne : i ≠ j)
    (hi : deg M i = 0) (hj : deg M j = 0) (a : V → ℕ) (x y : V → R) (r s t u : R) :
    isolated M a (pin i j x r t) (pin i j y s u) =
    cell (a i) r s * cell (a j) t u * outside i j M a x y := by
  have hj' : j ∈ (univ : Finset V).erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have h₁ :
      (∏ k ∈ (univ.erase i).erase j, cell (a k) (pin i j x r t k) (pin i j y s u k)) =
      ∏ k ∈ (univ.erase i).erase j, cell (a k) (x k) (y k) := by
    refine prod_congr rfl fun k hk => ?_
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1
    have hkj := (mem_erase.mp hk).1
    rw [pin_off hki hkj, pin_off hki hkj]
  have h₂ : (∏ e ∈ M, band e (pin i j x r t) (pin i j y s u)) =
      ∏ e ∈ M, band e x y := by
    refine prod_congr rfl fun e he => ?_
    obtain ⟨h₁,h₂⟩ := miss_of_zero hi he
    obtain ⟨h₃,h₄⟩ := miss_of_zero hj he
    simp only [band,rail,crossLink,pin_off h₁.symm h₃.symm,pin_off h₂.symm h₄.symm]
  unfold isolated outside
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj', h₁, h₂]
  simp only [pin,update_self,update_of_ne hne.symm, mul_assoc]

lemma insert_pin {i j : V} {M : Edges V} (hne : i ≠ j)
    (hi : deg M i = 0) (hj : deg M j = 0) (he : (i,j) ∉ M)
    (a : V → ℕ) (x y : V → R) (r s t u : R) :
    isolated (insert (i,j) M) a (pin i j x r t) (pin i j y s u) =
    (cell (a i) r s * cell (a j) t u * link r s t u) * outside i j M a x y := by
  have ins (X Y : V → R) : isolated (insert (i,j) M) a X Y = isolated M a X Y *
      band (i,j) X Y := by
    simp only [isolated,prod_insert he]
    ring
  rw [ins, isolated_pin hne hi hj]
  simp only [band,rail,crossLink,link,pin,update_self,update_of_ne hne.symm]
  ring

end FourBlocks
