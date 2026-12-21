import Mathlib

namespace AntimagicResearch.RegularOdd

/-- Sum over pairs made by internal trail visits. An edge at a trail
endpoint contributes a singleton instead. -/
def pairWeight (P : List (ℕ × ℕ)) : ℕ := (P.map fun p => p.1 + p.2).sum

lemma pairWeight_le (P : List (ℕ × ℕ)) (c : ℕ)
    (h : ∀ p ∈ P, p.1+p.2 ≤ c) : pairWeight P ≤ P.length*c := by
  induction P with
  | nil => simp [pairWeight]
  | cons p P ih =>
    have h0 : p.1+p.2≤c := h p (by simp)
    have h1 := ih (fun q hq => h q (by simp [hq]))
    simp only [pairWeight,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

lemma le_pairWeight (P : List (ℕ × ℕ)) (c : ℕ)
    (h : ∀ p ∈ P, c ≤ p.1+p.2) : P.length*c ≤ pairWeight P := by
  induction P with
  | nil => simp [pairWeight]
  | cons p P ih =>
    have h0 : c≤p.1+p.2 := h p (by simp)
    have h1 := ih (fun q hq => h q (by simp [hq]))
    simp only [pairWeight,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

lemma list_twice_le (P : List ℕ) (c : ℕ) (h : ∀ z ∈ P, 2*z≤c) :
    2*P.sum ≤ P.length*c := by
  induction P with
  | nil => simp
  | cons z P ih =>
    have h0 : 2*z≤c := h z (by simp)
    have h1 := ih (fun q hq => h q (by simp [hq]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega

lemma le_list_twice (P : List ℕ) (c : ℕ) (h : ∀ z ∈ P, c≤2*z) :
    P.length*c ≤ 2*P.sum := by
  induction P with
  | nil => simp
  | cons z P ih =>
    have h0 : c≤2*z := h z (by simp)
    have h1 := ih (fun q hq => h q (by simp [hq]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega

lemma odd_local_upper_double (s l t : ℕ) (P : List (ℕ × ℕ)) (Q : List ℕ)
    (E : Option ℕ) (hsl : s ≤ l)
    (hP : ∀ p ∈ P, p.1+p.2 ≤ s+l) (hQ : ∀ x ∈ Q, x ≤ s)
    (hE : ∀ x ∈ E, x ≤ l)
    (hsize : 2*P.length+Q.length+E.toList.length=2*t) :
    2*(pairWeight P + Q.sum + E.getD 0) ≤ 2*t*(s+l) := by
  have hp := pairWeight_le P (s+l) hP
  cases E with
  | none =>
    have hs := list_twice_le Q (s+l) (fun z hz => by have := hQ z hz; omega)
    simp only [Option.toList_none,List.length_nil,Nat.add_zero,Option.getD_none] at hsize ⊢
    rw [← hsize]
    simp only [Nat.add_mul,Nat.mul_assoc]
    nlinarith
  | some e =>
    have he := hE e (by simp)
    cases Q with
    | nil => simp at hsize; omega
    | cons z Q =>
      have hz := hQ z (by simp)
      have hs := list_twice_le Q (s+l) (fun u hu => by have := hQ u (by simp [hu]); omega)
      have hpair : 2*(e+z) ≤ 2*(s+l) := by omega
      simp only [Option.toList_some,List.length_nil,List.length_cons,Option.getD_some,
        List.sum_cons] at hsize ⊢
      rw [← hsize]
      simp only [Nat.add_mul,Nat.mul_assoc]
      nlinarith

lemma odd_local_lower_double (s l t : ℕ) (P : List (ℕ × ℕ)) (Q : List ℕ)
    (E : Option ℕ) (hsl : s ≤ l)
    (hP : ∀ p ∈ P, s+l ≤ p.1+p.2) (hQ : ∀ x ∈ Q, l ≤ x)
    (hE : ∀ x ∈ E, s ≤ x)
    (hsize : 2*P.length+Q.length+E.toList.length=2*t) :
    2*t*(s+l) ≤ 2*(pairWeight P + Q.sum + E.getD 0) := by
  have hp := le_pairWeight P (s+l) hP
  cases E with
  | none =>
    have hs := le_list_twice Q (s+l) (fun z hz => by have := hQ z hz; omega)
    simp only [Option.toList_none,List.length_nil,Nat.add_zero,Option.getD_none] at hsize ⊢
    rw [← hsize]
    simp only [Nat.add_mul,Nat.mul_assoc]
    nlinarith
  | some e =>
    have he := hE e (by simp)
    cases Q with
    | nil => simp at hsize; omega
    | cons z Q =>
      have hz := hQ z (by simp)
      have hs := le_list_twice Q (s+l) (fun u hu => by have := hQ u (by simp [hu]); omega)
      have hpair : 2*(s+l) ≤ 2*(e+z) := by omega
      simp only [Option.toList_some,List.length_nil,List.length_cons,Option.getD_some,
        List.sum_cons] at hsize ⊢
      rw [← hsize]
      simp only [Nat.add_mul,Nat.mul_assoc]
      nlinarith

theorem crossLayer (s l t : ℕ)
    (P₀ P₁ : List (ℕ × ℕ)) (Q₀ Q₁ : List ℕ)
    (E₀ E₁ : Option ℕ) (a b : ℕ)
    (hsl : s ≤ l) (hab : a < b)
    (hP₀ : ∀ p ∈ P₀, p.1+p.2 ≤ s+l)
    (hP₁ : ∀ p ∈ P₁, s+l ≤ p.1+p.2)
    (hQ₀ : ∀ x ∈ Q₀, x ≤ s) (hQ₁ : ∀ x ∈ Q₁, l ≤ x)
    (hE₀ : ∀ x ∈ E₀, x ≤ l) (hE₁ : ∀ x ∈ E₁, s ≤ x)
    (hn₀ : 2*P₀.length+Q₀.length+E₀.toList.length=2*t)
    (hn₁ : 2*P₁.length+Q₁.length+E₁.toList.length=2*t) :
    pairWeight P₀ + Q₀.sum + E₀.getD 0 + a <
      pairWeight P₁ + Q₁.sum + E₁.getD 0 + b := by
  have h0 := odd_local_upper_double s l t P₀ Q₀ E₀ hsl hP₀ hQ₀ hE₀ hn₀
  have h1 := odd_local_lower_double s l t P₁ Q₁ E₁ hsl hP₁ hQ₁ hE₁ hn₁
  omega

/-- The absolute coordinate r counts labels already removed from each end. -/
theorem even_from_near (s l r j : ℕ) (h : r+j+1 ≤ l) :
    (s+r+j)+(l-(r+j)) = s+l ∧
    (l-(r+j))+(s+r+j+1)=s+l+1 := by omega

theorem even_from_far (s l r j : ℕ) (h : r+j+1 ≤ l) :
    (l-(r+j))+(s+r+j)=s+l ∧
    (s+r+j)+(l-(r+j+1))+1=s+l := by omega

theorem odd_second (s l r a j : ℕ) (h : r+a+j+1 ≤ l) :
    (s+r+a+j)+(l-(r+a+j+1))+1=s+l ∧
    (l-(r+a+j+1))+(s+r+a+j+1)=s+l := by omega

end AntimagicResearch.RegularOdd
