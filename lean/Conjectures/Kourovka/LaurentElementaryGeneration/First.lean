import Conjectures.Kourovka.LaurentElementaryGeneration.SplitFactors

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

variable {A B P Q : Poly} {a b : ℤ} {m n : ℕ}

lemma le_sum (a : A.natDegree ≤ n) (b : B.natDegree ≤ n) :
    (A+B).natDegree ≤ n := (natDegree_add_le _ _).trans (max_le a b)

lemma le_diff (a : A.natDegree ≤ n) (b : B.natDegree ≤ n) :
    (A-B).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le a b)

lemma le_X (b : B.natDegree ≤ n) : (X*B).natDegree ≤ n+1 := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X]
  omega

lemma deg_down (h : A.natDegree ≤ n+1) (e : A.coeff (n+1) = 0) :
    A.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rcases (show n+1 ≤ k by omega).eq_or_lt with v|v
  · exact v ▸ e
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt v)

lemma zero_if (h : A.natDegree ≤ 0) (e : A.coeff 0 = 0) : A = 0 := by
  ext k
  cases k with
  | zero => simpa using e
  | succ k => rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_zero]

lemma coeff_drop (h : A.natDegree ≤ m) (e : A.coeff m = 0) (hm : 0 < m) :
    A.natDegree < m := by
  cases m with
  | zero => omega
  | succ n => exact Nat.lt_succ_of_le (deg_down h e)

lemma degree_from (ha : A.natDegree ≤ m) (h : A.coeff m ≠ 0) :
    A.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero ha h

lemma coeff_to_lead (ha : A.natDegree ≤ m) (h : A.coeff m ≠ 0) :
    A.leadingCoeff = A.coeff m := by
  rw [leadingCoeff,degree_from ha h]

lemma bad_min (h : Bad A B) :
    ∃ m : ℕ, Tight m ∧ ∃ P Q : Poly, Bad P Q ∧ P.natDegree ≤ m ∧ Q.natDegree ≤ m := by
  classical
  let f (m : ℕ) := ∃ P Q : Poly, Bad P Q ∧ P.natDegree ≤ m ∧ Q.natDegree ≤ m
  have ex : ∃ m, f m := ⟨_,A,B,h,le_max_left _ _,le_max_right _ _⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  intro P Q hp u v
  exact Nat.find_min ex (max_lt u v) ⟨P,Q,hp,le_max_left _ _,le_max_right _ _⟩

lemma Bad.left_pos (h : Bad A B) (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m)
    (w : A.coeff m ≠ 0) :
    ∃ P Q : Poly, Bad P Q ∧ P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧ 0 < P.coeff m := by
  rcases lt_or_gt_of_ne w with r|r
  · exact ⟨-A,B,h.opposite,by simpa using ha,hb,by simpa using r⟩
  · exact ⟨A,B,h,ha,hb,r⟩

lemma Bad.left_exists (h : Bad A B) (t : Tight m) (ha : A.natDegree ≤ m)
    (hb : B.natDegree ≤ m) :
    ∃ P Q : Poly, Bad P Q ∧ P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧ 0 < P.coeff m := by
  by_cases a : A.coeff m = 0
  · by_cases b : B.coeff m = 0
    · by_cases r : m = 0
      · subst m
        have h0 := h.nonzero rat
        simp [zero_if ha a,zero_if hb b] at h0
      exact (t h (coeff_drop ha a (Nat.pos_of_ne_zero r))
        (coeff_drop hb b (Nat.pos_of_ne_zero r))).elim
    exact h.flip.left_pos hb ha b
  exact h.left_pos ha hb a

structure First (m : ℕ) (A : Poly) : Prop where
  low : A.natDegree ≤ m
  pos : 0 < A.coeff m
  least : ∀ {P Q : Poly}, Bad P Q → P.natDegree ≤ m → Q.natDegree ≤ m →
    0 < P.coeff m → A.coeff m ≤ P.coeff m

lemma choose_first (h : Bad A B) :
    ∃ (m : ℕ) (P Q : Poly), Tight m ∧ First m P ∧ Bad P Q ∧ Q.natDegree ≤ m := by
  obtain ⟨k,t,U,V,g,u,v⟩ := bad_min h
  obtain ⟨M,N,s,a,b,y⟩ := g.left_exists t u v
  obtain ⟨_,⟨P,Q,j,l,r,z,rfl⟩,least⟩ := @Int.exists_least_of_bdd
    (fun i => ∃ P Q : Poly, Bad P Q ∧ P.natDegree ≤ k ∧ Q.natDegree ≤ k ∧
      0 < P.coeff k ∧ P.coeff k = i)
    (by
      refine ⟨0,?_⟩
      rintro _ ⟨_,_,_,_,_,e,rfl⟩
      exact e.le)
    ⟨_,M,N,s,a,b,y,rfl⟩
  exact ⟨k,P,Q,t,⟨l,z,fun {D E} d e f i => least _ ⟨D,E,d,e,f,i,rfl⟩⟩,j,r⟩

lemma First.trim (f : First m A) (h : Bad A B) (b : B.natDegree ≤ m) :
    ∃ k : ℤ, Bad A (B-C k*A) ∧ (B-C k*A).natDegree ≤ m ∧ (B-C k*A).coeff m = 0 := by
  let k := B.coeff m / A.coeff m
  have g := h.minus (C k)
  have d := le_diff b ((natDegree_C_mul_le k A).trans f.low)
  refine ⟨k,g,d,?_⟩
  have y : (B-C k*A).coeff m = B.coeff m % A.coeff m := by
    rw [coeff_sub,coeff_C_mul,Int.emod_def,mul_comm k]
  have u := Int.emod_nonneg (B.coeff m) f.pos.ne'
  have v := Int.emod_lt_of_pos (B.coeff m) f.pos
  by_contra w
  have r := f.least g.flip d f.low (by omega)
  omega

lemma pos_one (ha : 0 < a) (h : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ a) :
    a = 1 := by
  by_contra e
  obtain ⟨p,f,d⟩ := Nat.exists_prime_and_dvd (show a.toNat ≠ 1 by omega)
  have : Fact p.Prime := ⟨f⟩
  apply h p
  rw [← Int.toNat_of_nonneg ha.le]
  exact_mod_cast d

lemma first_short (h : Bad A B) :
    ∃ (n : ℕ) (P Q : Poly), Tight (n+1) ∧ First (n+1) P ∧ Bad P Q ∧ Q.natDegree ≤ n := by
  obtain ⟨k,P,Q,t,f,g,b⟩ := choose_first h
  obtain ⟨i,w,d,y⟩ := f.trim g b
  cases k with
  | zero =>
    have u : P.coeff 0 = 1 := by
      apply pos_one f.pos
      intro p _ x
      have z := w.nonzero (Int.castRingHom (ZMod p))
      rw [zero_if d y,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero f.low)] at z
      have v : (Int.castRingHom (ZMod p)) (P.coeff 0) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr x
      rw [map_C,v,C_0,Polynomial.map_zero] at z
      simp at z
    have r : P = 1 := by
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero f.low),u,C_1]
    rw [r] at g
    exact (no_one g).elim
  | succ n => exact ⟨n,P,_,t,f,w,deg_down d y⟩

end Reduction
end LaurentSteps

