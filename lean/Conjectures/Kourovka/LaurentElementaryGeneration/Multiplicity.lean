import Conjectures.Kourovka.LaurentElementaryGeneration.Ratio

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

variable {A B P Q : Poly} {a b : ℤ} {m n : ℕ}

variable {K : Type} [Field K] {φ : ℤ →+* K}

lemma coprime_offset (u v : K) (hv : v ≠ 0) (D : Polynomial K) :
    IsCoprime D (C u*D+C v) := by
  refine ⟨-C (v⁻¹)*C u, C (v⁻¹), ?_⟩
  have y : (C (v⁻¹) : Polynomial K) * C v = 1 := by rw [← map_mul,inv_mul_cancel₀ hv,C_1]
  linear_combination y

lemma nonzero_ratio {r z : ℤ} (g : IsCoprime r (b*z)) (hb : φ b = 0) :
    φ (r*r) ≠ 0 := by
  have h : φ r ≠ 0 := by
    intro e
    obtain ⟨i,j,w⟩ := g
    have q := congrArg φ w
    simp only [map_add,map_mul,e,hb,mul_zero,zero_mul,add_zero,map_one] at q
    exact zero_ne_one q
  rw [map_mul]
  exact mul_ne_zero h h

/-- All powers of a linear factor of the first polynomial divide every
normalized second polynomial, after reduction modulo a divisor of b. -/
lemma Choice.force_power {Y : Poly} (e : Choice n A b (C b*Y))
    (f : Main n A) (v : Best n A b) (hb : φ b = 0) (s : ℤ) (k : ℕ)
    (d : (X-C (φ s))^k ∣ A.map φ) : (X-C (φ s))^k ∣ Y.map φ := by
  induction k generalizing Y with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    obtain ⟨r,z,W,g,w,eq⟩ := e.adjust f v s
    have h := ih w ((pow_dvd_pow _ (Nat.le_succ _)).trans d)
    have l : (X-C (φ s))^(k+1) ∣ (X-C (φ s))*W.map φ := by
      rw [pow_succ']
      exact mul_dvd_mul dvd_rfl h
    have t := congrArg (Polynomial.map φ) eq
    simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,map_X,map_C] at t
    rw [t] at l
    have q := dvd_sub l (dvd_mul_of_dvd_right d (C (φ (r*z))))
    rw [add_sub_cancel_right] at q
    exact (coprime_offset _ _ (nonzero_ratio g hb) _).pow_left.dvd_of_dvd_mul_left q

lemma leading_map (h : P.natDegree ≤ m) (e : P.coeff m = 1) (φ : ℤ →+* K) :
    P.map φ ≠ 0 ∧ (P.map φ).natDegree = m := by
  have y : (P.map φ).coeff m = 1 := by rw [coeff_map,e,map_one]
  have t := y.trans_ne one_ne_zero
  exact ⟨fun z => t (by rw [z,coeff_zero]),natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_map_le.trans h) t⟩

lemma Choice.one (e : Choice n A b B) (f : Main n A) (v : Best n A b) : b = 1 := by
  obtain ⟨Y,rfl,d,y⟩ := e.content f v
  apply pos_one v.pos
  intro p _ h
  let φ := Int.castRingHom (ZMod p)
  have hb : φ b = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have split := e.bad.splits φ (by rw [Polynomial.map_mul,map_C,hb,C_0,zero_mul])
  have hn := (leading_map d y φ).1
  have l : (A.map φ).roots ≤ (Y.map φ).roots := by
    refine Multiset.le_iff_count.mpr ?_
    intro a
    rw [count_roots,count_roots,le_rootMultiplicity_iff hn]
    have s : φ (a.val : ℤ) = a := by
      change ((a.val : ℤ) : ZMod p) = a
      rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    have w := e.force_power f v hb a.val (rootMultiplicity a (A.map φ))
    rw [s] at w
    exact w (pow_rootMultiplicity_dvd _ _)
  have r := (Multiset.card_le_card l).trans (card_roots' _)
  rw [← split.natDegree_eq_card_roots,(leading_map f.low f.top φ).2,
    (leading_map d y φ).2] at r
  omega

lemma Choice.impossible (e : Choice n A b B) (f : Main n A) (v : Best n A b)
    (t : Tight (n+1)) : False := by
  have g := (e.bad.flip.minus X).flip
  have d := le_diff f.low (le_X e.low)
  apply t g _ (Nat.lt_succ_of_le e.low)
  apply Nat.lt_succ_of_le (deg_down d _)
  rw [coeff_sub,coeff_X_mul,f.top,e.top,e.one f v,sub_self]

end Reduction
end LaurentSteps

