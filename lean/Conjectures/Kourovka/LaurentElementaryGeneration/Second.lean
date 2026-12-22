import Conjectures.Kourovka.LaurentElementaryGeneration.First

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

variable {A B P Q : Poly} {a b : ℤ} {m n : ℕ}

structure Main (n : ℕ) (A : Poly) : Prop where
  low : A.natDegree ≤ n+1
  top : A.coeff (n+1) = 1

structure Best (n : ℕ) (A : Poly) (b : ℤ) : Prop where
  pos : 0 < b
  least : ∀ {B : Poly}, Bad A B → B.natDegree ≤ n → 0 < B.coeff n → b ≤ B.coeff n

structure Choice (n : ℕ) (A : Poly) (b : ℤ) (B : Poly) : Prop where
  bad : Bad A B
  low : B.natDegree ≤ n
  top : B.coeff n = b

lemma Bad.pow (h : Bad A B) (i : ℕ) : Bad A (X^i*B) := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [pow_succ',mul_assoc]; exact ih.mulX

lemma choose_second (h : Bad A B) (u : B.natDegree ≤ n) (z : B ≠ 0) :
    ∃ (b : ℤ) (W : Poly), Best n A b ∧ Choice n A b W := by
  let D : Poly := X^(n-B.natDegree)*B
  have d : D.natDegree = n := by
    dsimp only [D]
    rw [natDegree_X_pow_mul _ z]
    omega
  have e : Bad A D := h.pow _
  have w : D.coeff n ≠ 0 := by
    have r : D ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) z
    rw [← d,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr r
  have ex : ∃ i, ∃ P : Poly, Bad A P ∧ P.natDegree ≤ n ∧ 0 < P.coeff n ∧ P.coeff n = i := by
    rcases lt_or_gt_of_ne w with v|v
    · exact ⟨_,-D,e.flip.opposite.flip,by simp [d],by simpa using v,rfl⟩
    · exact ⟨_,D,e,d.le,v,rfl⟩
  obtain ⟨_,⟨W,g,l,p,rfl⟩,least⟩ := Int.exists_least_of_bdd (by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,y,rfl⟩
    exact y.le) ex
  exact ⟨_,W,⟨p,fun {U} f q y => least _ ⟨U,f,q,y,rfl⟩⟩,⟨g,l,rfl⟩⟩

lemma Choice.step (e : Choice n A b B) (f : Main n A) (j : ℤ) :
    Bad A (X*B-C b*A+C j*B) ∧ (X*B-C b*A+C j*B).natDegree ≤ n := by
  constructor
  · have g := e.bad.transform (show IsCoprime (1:ℤ) j from ⟨1,0,by ring⟩) (C b)
    convert g using 1
    simp only [lin,C_1,one_mul]
    ring
  apply le_sum _ ((natDegree_C_mul_le _ _).trans e.low)
  apply deg_down (le_diff (le_X e.low) ((natDegree_C_mul_le _ _).trans f.low))
  rw [coeff_sub,coeff_X_mul,coeff_C_mul,e.top,f.top,mul_one,sub_self]

lemma Choice.shift (e : Choice n A b B) (f : Main n A) (r : Best n A b) :
    ∃ j : ℤ, Choice n A b (X*B-C b*A+C j*B) := by
  let c := (X*B-C b*A).coeff n
  let k := c / b
  have y (j : ℤ) : (X*B-C b*A+C j*B).coeff n = c+j*b := by
    rw [coeff_add,coeff_C_mul,e.top]
  have m : c-k*b = c % b := by rw [Int.emod_def,mul_comm k]
  have z : c-k*b = 0 := by
    have u := Int.emod_nonneg c r.pos.ne'
    have v := Int.emod_lt_of_pos c r.pos
    by_contra w
    obtain ⟨g,d⟩ := e.step f (-k)
    have l := r.least g d (by rw [y,neg_mul]; omega)
    rw [y,neg_mul] at l
    omega
  obtain ⟨g,d⟩ := e.step f (1-k)
  exact ⟨1-k,g,d,by rw [y]; linear_combination z⟩

lemma Choice.coeff_dvd (e : Choice n A b B) (f : Main n A) (r : Best n A b)
    (i : ℕ) : b ∣ B.coeff i := by
  by_cases y : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (e.low.trans_lt y)]
    exact dvd_zero _
  suffices t : ∀ k : ℕ, ∀ (D : Poly), Choice n A b D → ∀ j, j ≤ n →
      n ≤ j+k → b ∣ D.coeff j from t n B e i (by omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro D s j u v
    rw [show j=n by omega,s.top]
  | succ k ih =>
    intro D s j u v
    by_cases z : j = n
    · rw [z,s.top]
    obtain ⟨a,g⟩ := s.shift f r
    have l := ih _ g (j+1) (by omega) (by omega)
    have q := ih _ s (j+1) (by omega) (by omega)
    rw [coeff_add,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_C_mul] at l
    have t := dvd_add (dvd_sub l (dvd_mul_of_dvd_right q a)) (dvd_mul_right b (A.coeff (j+1)))
    simpa using t

lemma Choice.content (e : Choice n A b B) (f : Main n A) (r : Best n A b) :
    ∃ Y : Poly, B = C b*Y ∧ Y.natDegree ≤ n ∧ Y.coeff n = 1 := by
  obtain ⟨Y,w⟩ := (C_dvd_iff_dvd_coeff b B).mpr (e.coeff_dvd f r)
  have d := e.low
  have z := e.top
  rw [w,natDegree_C_mul r.pos.ne'] at d
  rw [w,coeff_C_mul] at z
  exact ⟨Y,w,d,mul_left_cancel₀ r.pos.ne' (z.trans (mul_one b).symm)⟩

end Reduction
end LaurentSteps

