import Conjectures.Kourovka.LaurentElementaryGeneration.Moves
import Conjectures.Kourovka.LaurentElementaryGeneration.FinishBezout

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

variable {A B P Q : Poly} {a b : ℤ} {m n : ℕ}

variable {K : Type} [Field K]

lemma lin_degree (ha : a ≠ 0) : (lin a b).natDegree = 1 := by
  rw [lin,natDegree_add_C,natDegree_C_mul_X a ha]

lemma lin_short (a b : ℤ) : (lin a b).natDegree ≤ 1 := by
  rw [lin,natDegree_add_C]
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

lemma Split.good (h : Split P) (f : ℤ →+* K) :
    P.map f ≠ 0 ∧ (P.map f).Splits := by
  induction h with
  | one => simp
  | @cons a b e Q _ ih =>
    have y : (lin a b).map f ≠ 0 := by
      intro k
      rw [lin,Polynomial.map_add,Polynomial.map_mul,map_C,map_C,map_X] at k
      have u := congrArg (fun p : Polynomial K => p.coeff 1) k
      have v := congrArg (fun p : Polynomial K => p.coeff 0) k
      simp only [coeff_add,coeff_C_mul_X,coeff_C,coeff_zero] at u v
      norm_num at u v
      obtain ⟨i,j,w⟩ := e
      have z := congrArg f w
      simp [u,v] at z
    rw [Polynomial.map_mul]
    exact ⟨mul_ne_zero y ih.1,(Splits.of_natDegree_le_one
      (natDegree_map_le.trans (lin_short a b))).mul ih.2⟩

lemma Bad.nonzero (h : Bad A B) (f : ℤ →+* K) :
    A.map f ≠ 0 ∨ B.map f ≠ 0 := by
  obtain ⟨U,V,d,_⟩ := h
  by_contra! k
  have t := (d.good f).1
  simp [k.1,k.2] at t

lemma Bad.splits (h : Bad A B) (f : ℤ →+* K) (y : B.map f = 0) :
    (A.map f).Splits := by
  obtain ⟨U,V,d,_⟩ := h
  obtain ⟨e,s⟩ := d.good f
  apply s.of_dvd e
  simp [y]

abbrev rat := Int.castRingHom ℚ

lemma Split.factor {Z : Polynomial ℚ} (hz : Irreducible Z)
    (h : Split P) (d : Z ∣ P.map rat) :
    ∃ a b : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ (lin a b).map rat ∣ Z := by
  induction h with
  | one => exact (hz.not_dvd_one (by simpa using d)).elim
  | @cons a b e Q _ ih =>
    rw [Polynomial.map_mul] at d
    rcases hz.prime.dvd_or_dvd d with k|k
    · by_cases ha : a = 0
      · have en := (Split.good (Split.cons e Split.one) rat).1
        have hb : rat b ≠ 0 := by
          intro u
          simp [lin,ha] at en
          exact en (by simpa [rat] using u)
        exact (hz.not_dvd_isUnit (by
          simpa [lin,ha] using (isUnit_iff_ne_zero.mpr hb).map (C : ℚ →+* Polynomial ℚ)) k).elim
      have u : Irreducible ((lin a b).map rat) := by
        apply Polynomial.irreducible_of_degree_eq_one
        have v : rat a ≠ 0 := by simpa [rat] using ha
        simp only [lin,Polynomial.map_add,Polynomial.map_mul,map_C,map_X]
        rw [degree_add_C (by rw [degree_C_mul_X v]; exact zero_lt_one),degree_C_mul_X v]
      exact ⟨a,b,e,ha,(hz.associated_of_dvd u k).symm.dvd⟩
    · exact ih k

def Tight (m : ℕ) : Prop := ∀ {A B : Poly}, Bad A B →
  A.natDegree < m → B.natDegree < m → False

lemma lin_drop (ha : a ≠ 0) (h : (lin a b * P).natDegree ≤ m) (hm : 0 < m) :
    P.natDegree < m := by
  by_cases k : P = 0
  · simpa [k]
  rw [natDegree_mul (by intro w; simpa [w] using (lin_degree (b:=b) ha)) k,lin_degree ha] at h
  omega

lemma Bad.bezout (h : Bad A B) (t : Tight m) (hm : 0 < m)
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m) :
    ∃ (c : ℤ) (U V : Poly), c ≠ 0 ∧ A * U + B * V = C c := by
  apply constWitness
  apply isCoprime_of_irreducible_dvd
  · exact fun w => (h.nonzero rat).elim (· w.1) (· w.2)
  intro Z hz x y
  obtain ⟨U,V,d,_⟩ := id h
  obtain ⟨a,b,e,r,g⟩ := d.factor hz (by
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul]
    exact dvd_sub (dvd_mul_of_dvd_left x _) (dvd_mul_of_dvd_left y _))
  obtain ⟨A',rfl⟩ := linearPull e (g.trans x)
  obtain ⟨B',rfl⟩ := linearPull e (g.trans y)
  exact t (h.cancel e) (lin_drop r ha hm) (lin_drop r hb hm)

end Reduction
end LaurentSteps

