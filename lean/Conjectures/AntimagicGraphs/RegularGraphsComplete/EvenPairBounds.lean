import Mathlib

namespace AntimagicResearch.RegularEven

def pairBudget (B b : ℕ) := 2*B+b+1
def upperLabel (B b c : ℕ) := B+b+c
def slots (o : Option ℕ) := o.toList.length
def amount (o : Option ℕ) := o.getD 0

theorem far_ordinary (B b c k m n p q : ℕ) (e a : Option ℕ)
    (hcnt : 2*m+n+slots e+slots a=2*k+1)
    (hp : p ≤ m*pairBudget B b) (hq : q ≤ n*B)
    (he : ∀ x∈e, x ≤ B+b) (ha : ∀ x∈a, x ≤ upperLabel B b c) :
    p+q+amount e+amount a ≤ k*pairBudget B b+upperLabel B b c := by
  unfold pairBudget upperLabel at *
  cases e with
  | none =>
      cases a with
      | none =>
          simp [slots,amount] at hcnt ⊢
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
          subst k
          have hn : n=2*j+1 := by omega
          subst n
          nlinarith [Nat.zero_le (j*b)]
      | some A =>
          have ha' := ha A (by simp)
          simp [slots,amount] at hcnt ⊢
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
          subst k
          have hn : n=2*j := by omega
          subst n
          nlinarith [Nat.zero_le (j*b)]
  | some E =>
      have he' := he E (by simp)
      cases a with
      | none =>
          simp [slots,amount] at hcnt ⊢
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
          subst k
          have hn : n=2*j := by omega
          subst n
          nlinarith [Nat.zero_le (j*b)]
      | some A =>
          have ha' := ha A (by simp)
          simp [slots,amount] at hcnt ⊢
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ k by omega)
          subst k
          have hn : n=2*j+1 := by omega
          subst n
          nlinarith [Nat.zero_le (j*b)]

theorem far_wrap (B b c k m n p q t : ℕ) (a : Option ℕ)
    (hcnt : 2*(m+1)+n+slots a=2*k+1)
    (h2 : ∀ x∈a, 2 ≤ n) (hp : p ≤ m*pairBudget B b) (hq : q ≤ n*B)
    (ht : t ≤ 2*(B+b)) (ha : ∀ x∈a, x ≤ upperLabel B b c) :
    p+q+t+amount a ≤ k*pairBudget B b+upperLabel B b c := by
  unfold pairBudget upperLabel at *
  cases a with
  | none =>
      simp [slots,amount] at hcnt ⊢
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ k by omega)
      subst k
      have hn : n=2*j+1 := by omega
      subst n
      nlinarith [Nat.zero_le (j*b)]
  | some A =>
      have ha' := ha A (by simp)
      have hh := h2 A (by simp)
      simp [slots,amount] at hcnt ⊢
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+2 ≤ k by omega)
      subst k
      have hn : n=2*j+2 := by omega
      subst n
      nlinarith [Nat.zero_le (j*b)]

theorem far_bad (B b c k p a : ℕ)
    (hp : p ≤ k*(pairBudget B b+1)) (ha : a+k ≤ upperLabel B b c) :
    p+a ≤ k*pairBudget B b+upperLabel B b c := by
  rw [Nat.mul_succ] at hp
  omega

theorem near_ordinary (B b c k m n p q : ℕ) (e a : Option ℕ)
    (hcnt : 2*m+n+slots e+2*slots a=2*k+1) (hcover : 0 < n ∨ a.isSome)
    (hp : m*pairBudget B b ≤ p) (hq : n*(upperLabel B b c+1) ≤ q)
    (he : ∀ x∈e, B+1 ≤ x) (ha : ∀ x∈a, 2*(B+b)+c+1 ≤ x) :
    k*pairBudget B b+upperLabel B b c ≤ p+q+amount e+amount a := by
  unfold pairBudget upperLabel at *
  cases e with
  | none =>
      cases a with
      | none =>
          simp [slots,amount] at hcnt ⊢
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
          subst k
          have hn : n=2*j+1 := by omega
          subst n
          nlinarith [Nat.zero_le (j*b),Nat.zero_le (j*c)]
      | some A =>
          have ha' := ha A (by simp)
          simp [slots,amount] at hcnt ⊢
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ k by omega)
          subst k
          have hn : n=2*j+1 := by omega
          subst n
          nlinarith [Nat.zero_le (j*b),Nat.zero_le (j*c)]
  | some E =>
      have he' := he E (by simp)
      cases a with
      | none =>
          simp [slots,amount] at hcnt ⊢
          have hh : 0 < n := by simpa using hcover
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ k by omega)
          subst k
          have hn : n=2*j+2 := by omega
          subst n
          nlinarith [Nat.zero_le (j*b),Nat.zero_le (j*c)]
      | some A =>
          have ha' := ha A (by simp)
          simp [slots,amount] at hcnt ⊢
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ k by omega)
          subst k
          have hn : n=2*j := by omega
          subst n
          nlinarith [Nat.zero_le (j*b),Nat.zero_le (j*c)]

theorem near_wrap (B b c k m n p q t : ℕ) (a : Option ℕ)
    (hcnt : 2*(m+1)+n+2*slots a=2*k+1) (h2 : 2 ≤ n+2*slots a)
    (hp : m*pairBudget B b ≤ p) (hq : n*(upperLabel B b c+1) ≤ q)
    (ht : 2*B+1 ≤ t) (ha : ∀ x∈a, 2*(B+b)+c+1 ≤ x) :
    k*pairBudget B b+upperLabel B b c ≤ p+q+t+amount a := by
  unfold pairBudget upperLabel at *
  cases a with
  | none =>
      simp [slots,amount] at hcnt h2 ⊢
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+2 ≤ k by omega)
      subst k
      have hn : n=2*j+3 := by omega
      subst n
      nlinarith [Nat.zero_le (j*b),Nat.zero_le (j*c)]
  | some A =>
      have ha' := ha A (by simp)
      simp [slots,amount] at hcnt h2 ⊢
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+2 ≤ k by omega)
      subst k
      have hn : n=2*j+1 := by omega
      subst n
      nlinarith [Nat.zero_le (j*b),Nat.zero_le (j*c)]

end AntimagicResearch.RegularEven
