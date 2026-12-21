import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Jets

section
/-
SPDX-License-Identifier: Apache-2.0
Reduced bases and nontrivial twists in the residue field.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02
open Polynomial

omit [DecidableEq 𝕂] in
theorem basis_cube_of_derivative_zero {F : (Polynomial 𝕂)} (h : derivative F = 0) :
    ∃ c : (Polynomial 𝕂), F = c^3 := by
  obtain ⟨g,hg⟩ := Polynomial.map_surjective (frobenius 𝕂 3)
    (Finite.surjective_of_injective (frobenius_inj 𝕂 3)) (contract 3 F)
  exact ⟨g, by rw [← map_frobenius_expand 3, map_expand, hg, expand_contract' 3 h]⟩

end Chowla02

namespace Chowla02
open Polynomial

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
private theorem coeff_mul_derivative_top (f g : Polynomial 𝕂) :
    (f * derivative g).coeff (f.natDegree + g.natDegree - 1) =
      f.leadingCoeff * (g.leadingCoeff * g.natDegree) := by
  by_cases hg : g.natDegree = 0
  · simp [derivative_of_natDegree_zero hg, hg]
  rw [show f.natDegree + g.natDegree - 1 = f.natDegree + (g.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le g),
    coeff_derivative, ← Nat.cast_succ, Nat.sub_add_cancel (show 1 ≤ g.natDegree by omega),
    coeff_natDegree, coeff_natDegree, show (g.natDegree-1).succ = g.natDegree by omega]

variable {L K : Polynomial 𝕂}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem W_top_coeff (L K : Polynomial 𝕂) :
    (W L K).coeff (L.natDegree + K.natDegree - 1) =
      L.leadingCoeff * K.leadingCoeff * ((K.natDegree : 𝕂) - L.natDegree) := by
  rw [W, hasseDeriv_one, coeff_sub, coeff_mul_derivative_top, mul_comm (derivative L) K,
    Nat.add_comm L.natDegree K.natDegree, coeff_mul_derivative_top]
  ring

theorem W_top_coeff_ne_zero (hL : L ≠ 0) (hK : K ≠ 0)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3) :
    (W L K).coeff (L.natDegree + K.natDegree - 1) ≠ 0 := by
  rw [W_top_coeff]
  refine mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hL) (leadingCoeff_ne_zero.mpr hK))
    (sub_ne_zero.mpr ?_)
  rw [Ne, CharP.natCast_eq_natCast 𝕂 3]
  exact Ne.symm hd

theorem W_natDegree_add_one (hL : L ≠ 0) (hK : K ≠ 0)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3) :
    (W L K).natDegree + 1 = L.natDegree + K.natDegree := by
  have hlo := le_natDegree_of_ne_zero (W_top_coeff_ne_zero hL hK hd)
  have hhi := W_natDegree_le L K
  omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem cube_basis_natDegree (hL : L ≠ 0) (hK : K ≠ 0)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3)
    {c d : Polynomial 𝕂} (hc : c ≠ 0) (hd' : d ≠ 0) :
    (c^3 * L + d^3 * K).natDegree =
      max (3*c.natDegree + L.natDegree) (3*d.natDegree + K.natDegree) := by
  have hl : (c^3 * L).natDegree = 3*c.natDegree + L.natDegree := by
    rw [natDegree_mul (pow_ne_zero 3 hc) hL, natDegree_pow]
  have hk : (d^3 * K).natDegree = 3*d.natDegree + K.natDegree := by
    rw [natDegree_mul (pow_ne_zero 3 hd') hK, natDegree_pow]
  rcases lt_or_gt_of_ne (show (c^3 * L).natDegree ≠ (d^3 * K).natDegree by omega) with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt h]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt h]
    omega

end Chowla02

namespace Chowla02
open Polynomial

variable {Z L K : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem basis_minimal (hex : ∃ L K : (Polynomial 𝕂), W L K = Z) :
    ∃ L K : (Polynomial 𝕂), W L K = Z ∧ L.natDegree ≤ K.natDegree ∧
      ∀ U V : (Polynomial 𝕂), W U V = Z → L.natDegree + K.natDegree ≤ U.natDegree + V.natDegree := by
  classical
  have hs : ∃ s : ℕ, ∃ L K : (Polynomial 𝕂), W L K = Z ∧ L.natDegree + K.natDegree = s := by
    obtain ⟨L, K, h⟩ := hex
    exact ⟨_, L, K, h, rfl⟩
  obtain ⟨L, K, hw, hd⟩ := Nat.find_spec hs
  have hmin (U V : (Polynomial 𝕂)) (h : W U V = Z) :
      L.natDegree + K.natDegree ≤ U.natDegree + V.natDegree := by
    rw [hd]
    exact Nat.find_min' hs ⟨U, V, h, rfl⟩
  rcases le_total L.natDegree K.natDegree with h | h
  · exact ⟨L, K, hw, h, hmin⟩
  refine ⟨K, -L, ?_, by rw [natDegree_neg]; exact h, ?_⟩
  · rw [← hw]
    simp only [W, map_neg]
    ring
  · rw [natDegree_neg, Nat.add_comm K.natDegree]
    exact hmin

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem basis_reduce_step (hz : Z ≠ 0) (hw : W L K = Z)
    (hle : L.natDegree ≤ K.natDegree) (he : L.natDegree % 3 = K.natDegree % 3) :
    ∃ R : (Polynomial 𝕂), W L R = Z ∧ R.natDegree < K.natDegree := by
  have hL : L ≠ 0 := by
    intro h
    apply hz
    rw [← hw, h]
    simp [W]
  have hK : K ≠ 0 := by
    intro h
    apply hz
    rw [← hw, h]
    simp [W]
  let i := (K.natDegree - L.natDegree) / 3
  have hi : i*3 + L.natDegree = K.natDegree := by unfold i; omega
  let c := K.leadingCoeff / L.leadingCoeff
  have hl : L.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hL
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hK) hl
  let T : (Polynomial 𝕂) := C c * X^(i*3)
  have ht : T ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  have hd : derivative T = 0 := by
    have hcube (u : (Polynomial 𝕂)) : derivative (u^3) = 0 := by
      rw [derivative_pow, CharP.cast_eq_zero 𝕂 3, map_zero, zero_mul, zero_mul]
    rw [show T = C c * (X^i)^3 by unfold T; rw [pow_mul], derivative_mul,
      derivative_C, hcube, zero_mul, mul_zero, add_zero]
  have hw' : W L (K - T*L) = Z := by
    rw [← hw]
    simp only [W, hasseDeriv_one, map_sub, derivative_mul, hd]
    ring
  have hr : K - T*L ≠ 0 := by
    intro h
    apply hz
    rw [← hw', h]
    simp [W]
  have hdeg : K.degree = (T*L).degree := by
    rw [degree_eq_natDegree hK, degree_eq_natDegree (mul_ne_zero ht hL),
      natDegree_mul ht hL]
    unfold T
    rw [natDegree_C_mul hc, natDegree_X_pow, hi]
  have hlc : K.leadingCoeff = (T*L).leadingCoeff := by
    unfold T c
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow,
      mul_one, div_mul_cancel₀ _ hl]
  have hlt := degree_sub_lt_left hdeg hK hlc
  rw [degree_eq_natDegree hr, degree_eq_natDegree hK, Nat.cast_lt] at hlt
  exact ⟨_, hw', hlt⟩

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem basisReduce (hz : Z ≠ 0) (hex : ∃ L K : (Polynomial 𝕂), W L K = Z) :
    ∃ L K : (Polynomial 𝕂), W L K = Z ∧ L.natDegree ≤ K.natDegree ∧
      L.natDegree % 3 ≠ K.natDegree % 3 := by
  obtain ⟨L, K, hw, hle, hmin⟩ := basis_minimal hex
  refine ⟨L, K, hw, hle, ?_⟩
  intro he
  obtain ⟨R, hr, hlt⟩ := basis_reduce_step hz hw hle he
  exact (not_le_of_gt (Nat.add_lt_add_left hlt _)) (hmin L R hr)

end Chowla02

namespace Chowla02
open Polynomial

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem basis_mul_size_iff {L c : (Polynomial 𝕂)} {m : ℕ} (hL : L ≠ 0) :
    (c^3*L).degree < ↑m ↔ c.degree < ↑((m+2-L.natDegree)/3) := by
  by_cases hc : c = 0
  · simp [hc]
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero 3 hc) hL),
    natDegree_mul (pow_ne_zero 3 hc) hL, natDegree_pow, ← natDegree_lt_iff_degree_lt hc]
  omega

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem basis_size_iff {L K c d : (Polynomial 𝕂)} {m : ℕ} (hL : L ≠ 0) (hK : K ≠ 0)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3) :
    (c^3*L+d^3*K).degree < ↑m ↔
      c.degree < ↑((m+2-L.natDegree)/3) ∧ d.degree < ↑((m+2-K.natDegree)/3) := by
  by_cases hc : c = 0
  · simpa [hc] using (basis_mul_size_iff (m := m) (c := d) hK)
  by_cases hd' : d = 0
  · simpa [hd'] using (basis_mul_size_iff (m := m) (c := c) hL)
  have he := cube_basis_natDegree hL hK hd hc hd'
  have hn : c^3*L+d^3*K ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at he
    omega
  rw [← natDegree_lt_iff_degree_lt hn, he, ← natDegree_lt_iff_degree_lt hc,
    ← natDegree_lt_iff_degree_lt hd']
  omega

end Chowla02

namespace Chowla02
open Polynomial

variable {Z L K V F G : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem basis_second {A : (Polynomial 𝕂)} (h : hasseDeriv 2 A = 0) :
    derivative (derivative A) = 0 := by
  rw [← hasseDeriv_one, ← LinearMap.comp_apply, hasseDeriv_comp,
    LinearMap.smul_apply, h, smul_zero]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem basis_W_constant (hf : hasseDeriv 2 (Z*F) = 0)
    (hg : hasseDeriv 2 (Z*G) = 0) : derivative (Z^2*W F G) = 0 := by
  rw [← W_mul_both, W, hasseDeriv_one, map_sub,
    derivative_mul (f := Z*F), derivative_mul (f := derivative (Z*F)),
    basis_second hf, basis_second hg]
  ring

theorem basis_divides (hz : Z ≠ 0) (hc : IsCoprime Z (derivative Z))
    (hf : hasseDeriv 2 (Z*F) = 0) (hg : hasseDeriv 2 (Z*G) = 0) :
    ∃ A : (Polynomial 𝕂), W F G = Z*A ∧ derivative A = 0 := by
  have h := basis_W_constant hf hg
  have hd : Z ∣ W F G := by
    have hw : Z*(Z * derivative (W F G) - derivative Z * W F G) = 0 := by
      rw [derivative_mul, derivative_sq,
        two_eq 𝕂, map_neg, map_one] at h
      convert h using 1
      ring
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hz)
    apply hc.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right _ _
  obtain ⟨A,ha⟩ := hd
  rw [ha, ← mul_assoc, ← pow_succ, derivative_mul, jet_derivative_cube, zero_mul,
    zero_add] at h
  exact ⟨A,ha,(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)⟩

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem basis_kernel (he : W L K = Z) :
    hasseDeriv 2 (Z*L) = 0 ∧ hasseDeriv 2 (Z*K) = 0 := by
  constructor
  · rw [← he, mul_comm]
    exact res_W_kernel L K
  · rw [show Z*K = -(K * W K L) by rw [← he, W, W]; ring, map_neg, res_W_kernel, neg_zero]

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem basis_coords (he : W L K = Z) (c d : (Polynomial 𝕂)) :
    W (c^3*L+d^3*K) K = Z*c^3 ∧ W L (c^3*L+d^3*K) = Z*d^3 := by
  rw [← he]
  simp only [W, hasseDeriv_one, map_add, derivative_mul, jet_derivative_cube]
  constructor <;> ring

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem basis_unique (hz : Z ≠ 0) (he : W L K = Z) :
    Function.Injective (fun t : (Polynomial 𝕂) × (Polynomial 𝕂) => t.1^3*L + t.2^3*K) := by
  intro a b hab
  dsimp only at hab
  obtain ⟨ha,hb⟩ := basis_coords he a.1 a.2
  rw [hab, (basis_coords he b.1 b.2).1] at ha
  rw [hab, (basis_coords he b.1 b.2).2] at hb
  exact Prod.ext (frobenius_inj (Polynomial 𝕂) 3 (mul_left_cancel₀ hz ha.symm))
    (frobenius_inj (Polynomial 𝕂) 3 (mul_left_cancel₀ hz hb.symm))

theorem basis_iff (hz : Z ≠ 0) (hc : IsCoprime Z (derivative Z)) (he : W L K = Z) :
    hasseDeriv 2 (Z*V) = 0 ↔ ∃! t : (Polynomial 𝕂) × (Polynomial 𝕂), V = t.1^3*L + t.2^3*K := by
  obtain ⟨hl,hk⟩ := basis_kernel he
  constructor
  · intro hv
    obtain ⟨A,hA,ha⟩ := basis_divides hz hc hv hk
    obtain ⟨B,hB,hb⟩ := basis_divides hz hc hl hv
    obtain ⟨c,rfl⟩ := basis_cube_of_derivative_zero ha
    obtain ⟨d,rfl⟩ := basis_cube_of_derivative_zero hb
    have hrepr : V = c^3*L+d^3*K := by
      apply mul_left_cancel₀ hz
      rw [mul_add, ← mul_assoc, ← mul_assoc Z, ← hA, ← hB, ← he, W, W, W]
      ring
    exact ⟨(c,d), hrepr, fun _ ht => basis_unique hz he (ht.symm.trans hrepr)⟩
  · rintro ⟨⟨c,d⟩,rfl,_⟩
    change hasseDeriv 2 (Z*(c^3*L + d^3*K)) = 0
    rw [mul_add, mul_left_comm Z, mul_left_comm Z (d^3), map_add,
      res_hasse_cube, res_hasse_cube, hl, hk, mul_zero, mul_zero, zero_add]

end Chowla02

namespace Chowla02
open Polynomial Finset

variable {a l : ℕ} {Z : (Polynomial 𝕂)} {S : Finset (Polynomial 𝕂)}

noncomputable def basisBox (m : ℕ) : Finset (Polynomial 𝕂) :=
  let _ := boxFintype (𝕂 := 𝕂) m
  univ.image (fun v : Polynomial.degreeLT 𝕂 m => v.val)

omit [CharP 𝕂 3] in
theorem basisBox_mem (m : ℕ) (F : (Polynomial 𝕂)) :
    F ∈ basisBox m ↔ F.degree < ↑m := by
  let _ := boxFintype (𝕂 := 𝕂) m
  rw [basisBox, mem_image]
  constructor
  · rintro ⟨v, _, rfl⟩
    exact mem_degreeLT.mp v.property
  · intro h
    exact ⟨⟨F, mem_degreeLT.mpr h⟩, mem_univ _, rfl⟩

omit [CharP 𝕂 3] in
theorem basisBox_card (m : ℕ) : (basisBox (𝕂 := 𝕂) m).card = (Fintype.card 𝕂)^m := by
  let _ := boxFintype (𝕂 := 𝕂) m
  have h : Function.Injective (fun v : Polynomial.degreeLT 𝕂 m => v.val) := fun _ _ he => Subtype.ext he
  rw [basisBox, card_image_of_injective _ h, card_univ, degreeLT_card_three]

omit [CharP 𝕂 3] in
theorem basisBox_sum {E : Type*} [AddCommMonoid E] (m : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)] (f : (Polynomial 𝕂) → E) :
    ∑ x ∈ basisBox m, f x = ∑ v : Polynomial.degreeLT 𝕂 m, f v.val := by
  have h : Function.Injective (fun v : Polynomial.degreeLT 𝕂 m => v.val) := fun _ _ he => Subtype.ext he
  unfold basisBox
  rw [sum_image h.injOn]
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y p q L K : (Polynomial 𝕂)} {N j : ℕ}

noncomputable def basisValue (L K : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : (Polynomial 𝕂) :=
  t.1^3*L + t.2^3*K

noncomputable def basisLength (Z Y p : (Polynomial 𝕂)) (j : ℕ) : ℕ :=
  (p*Y).natDegree + (2*(Z*Y).natDegree - j)

noncomputable def basisParams (L K : (Polynomial 𝕂)) (m : ℕ) : Finset ((Polynomial 𝕂) × (Polynomial 𝕂)) :=
  (basisBox ((m+2-L.natDegree)/3)) ×ˢ (basisBox ((m+2-K.natDegree)/3))

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem basis_ne (hz : Z ≠ 0) (he : W L K = Z) : L ≠ 0 ∧ K ≠ 0 := by
  constructor
  · rintro rfl
    exact hz (by rw [← he]; simp [W])
  · rintro rfl
    exact hz (by rw [← he]; simp [W])

theorem basisParams_mem (hz : Z ≠ 0) (he : W L K = Z)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3) (m : ℕ) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) :
    t ∈ basisParams L K m ↔ (basisValue L K t).degree < ↑m := by
  obtain ⟨hL,hK⟩ := basis_ne hz he
  rw [basisParams, mem_product, basisBox_mem, basisBox_mem, basisValue,
    basis_size_iff hL hK hd]

noncomputable def basisSet (Z Y p q L K : (Polynomial 𝕂)) (j : ℕ) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) :=
  (basisParams L K (basisLength Z Y p j)).filter fun t =>
    let V := basisValue L K t
    V ≠ 0 ∧ p*Y ∣ V ∧ resTest (Z*Y) q (V /ₘ (p*Y)) χ

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem basisLength_lt (hp : p.Monic) (hy : Y.Monic) {B : (Polynomial 𝕂)} (hb : B ≠ 0) :
    (p*Y*B).degree < ↑(basisLength Z Y p j) ↔ B.natDegree + j < 2*(Z*Y).natDegree := by
  rw [degree_eq_natDegree (mul_ne_zero (hp.mul hy).ne_zero hb), Nat.cast_lt,
    natDegree_mul (hp.mul hy).ne_zero hb, basisLength]
  omega

theorem basisSet_iff (hz : Z ≠ 0) (hc : IsCoprime Z (derivative Z))
    (he : W L K = Z) (hd : L.natDegree % 3 ≠ K.natDegree % 3)
    (hp : p.Monic) (hy : Y.Monic) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (j : ℕ) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) :
    t ∈ basisSet Z Y p q L K j χ ↔
      ∃ B ∈ resBox Z Y p q j χ, basisValue L K t = p*Y*B := by
  simp only [basisSet, mem_filter, basisParams_mem hz he hd, resBox_mem]
  constructor
  · rintro ⟨hdeg, hv, ⟨B,hB⟩, ht⟩
    have hb : B ≠ 0 := fun hb => hv (by rw [hB,hb,mul_zero])
    rw [hB, mul_divByMonic_cancel_left B (hp.mul hy)] at ht
    rw [hB] at hdeg
    refine ⟨B, ⟨hb,(basisLength_lt hp hy hb).mp hdeg,?_,ht⟩, hB⟩
    rw [← hB, basis_iff hz hc he]
    exact ⟨t,rfl,fun _ ht' => basis_unique hz he ht'.symm⟩
  · rintro ⟨B,⟨hb,hdeg,_,ht⟩,hB⟩
    rw [hB, mul_divByMonic_cancel_left B (hp.mul hy)]
    exact ⟨(basisLength_lt hp hy hb).mpr hdeg, mul_ne_zero (hp.mul hy).ne_zero hb,
      dvd_mul_right _ _,ht⟩

theorem sum_resBox_basis (hz : Z ≠ 0) (hc : IsCoprime Z (derivative Z))
    (he : W L K = Z) (hd : L.natDegree % 3 ≠ K.natDegree % 3)
    (hp : p.Monic) (hy : Y.Monic) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (j : ℕ) (f : (Polynomial 𝕂) → ℂ) :
    ∑ B ∈ resBox Z Y p q j χ, f B =
      ∑ t ∈ basisSet Z Y p q L K j χ, f (basisValue L K t /ₘ (p*Y)) := by
  symm
  apply sum_bij (fun t _ => basisValue L K t /ₘ (p*Y))
  · intro t ht
    obtain ⟨B,hb,he'⟩ := (basisSet_iff hz hc he hd hp hy χ j t).mp ht
    rwa [he',mul_divByMonic_cancel_left B (hp.mul hy)]
  · intro t ht u hu h
    obtain ⟨B,_,hb⟩ := (basisSet_iff hz hc he hd hp hy χ j t).mp ht
    obtain ⟨C,_,hc'⟩ := (basisSet_iff hz hc he hd hp hy χ j u).mp hu
    rw [hb,hc',mul_divByMonic_cancel_left B (hp.mul hy),
      mul_divByMonic_cancel_left C (hp.mul hy)] at h
    apply basis_unique hz he
    change basisValue L K t = basisValue L K u
    rw [hb,hc',h]
  · intro B hB
    obtain ⟨t,ht,_⟩ := (basis_iff hz hc he).mp ((resBox_mem _ _ _ _ _ _ _).mp hB).2.2.1
    have ht' : basisValue L K t = p*Y*B := ht.symm
    exact ⟨t,(basisSet_iff hz hc he hd hp hy χ j t).mpr ⟨B,hB,ht'⟩,
      by rw [ht', mul_divByMonic_cancel_left B (hp.mul hy)]⟩
  · exact fun _ _ => rfl

end Chowla02

namespace Chowla02
open Polynomial

theorem pack3_surj (Z : (Polynomial 𝕂)) : ∃ z₀ z₁ z₂ : (Polynomial 𝕂), pack3 z₀ z₁ z₂ = Z := by
  have h : Z ∈ Polynomial.degreeLT 𝕂 (3 * (Z.natDegree + 1)) := by
    apply mem_degreeLT.mpr
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt]
    omega
  obtain ⟨b, hb⟩ := pack3_box_surj (Z.natDegree + 1) ⟨Z, h⟩
  exact ⟨(b 0).val, (b 1).val, (b 2).val, hb⟩

variable {z₀ z₁ z₂ : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem pack3_primitive (hc : IsCoprime (pack3 z₀ z₁ z₂) (derivative (pack3 z₀ z₁ z₂))) :
    ∀ d : (Polynomial 𝕂), d ∣ z₀ → d ∣ z₁ → d ∣ z₂ → IsUnit d := by
  rintro d ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩
  have h : pack3 (d * u) (d * v) (d * w) = d ^ 3 * pack3 u v w := by
    unfold pack3
    ring
  have hd : derivative (d ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero 𝕂 3, map_zero, zero_mul, zero_mul]
  rw [h, derivative_mul, hd, zero_mul, zero_add] at hc
  have hdiv : d ∣ d ^ 3 := dvd_pow_self _ (by decide)
  exact hc.isUnit_of_dvd' (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_left hdiv _)

theorem squarefree_W_exists (Z : (Polynomial 𝕂)) (hc : IsCoprime Z (derivative Z)) :
    ∃ L K : (Polynomial 𝕂), W L K = Z := by
  obtain ⟨z₀, z₁, z₂, rfl⟩ := pack3_surj Z
  exact primitive_pack_exists z₀ z₁ z₂ (pack3_primitive hc)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y p q M L E F : (Polynomial 𝕂)} {N j : ℕ}

noncomputable def basisPhase (Z Y M L a b p I U E F : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : ℂ :=
  let V := basisValue E F t
  (standard 𝕂) (-res3 ((Z*Y)^2) ((V /ₘ (p*Y))*U) -
    res3 Y (I * (t.1^3 * derivative E + t.2^3 * derivative F) * W (M*L*p) (M*b-L*a)))

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem basisValue_deriv (E F : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) :
    derivative (basisValue E F t) =
      t.1^3 * derivative E + t.2^3 * derivative F := by
  simp only [basisValue, map_add, derivative_mul, jet_derivative_cube, zero_mul, zero_add]

omit [DecidableEq 𝕂] in
theorem basisPhase_eq (hp : p.Monic) (hy : Y.Monic)
    (Z M L a b I U E F : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (ht : p*Y ∣ basisValue E F t) :
    resPhase Z Y M L a b p I U (basisValue E F t /ₘ (p*Y)) =
      basisPhase Z Y M L a b p I U E F t := by
  have he : p*Y*(basisValue E F t /ₘ (p*Y)) = basisValue E F t := by
    obtain ⟨B,hB⟩ := ht
    rw [hB, mul_divByMonic_cancel_left B (hp.mul hy)]
  rw [resPhase, he, basisValue_deriv]
  rfl

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem basis_coprime_left (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) :
    IsCoprime Z (derivative Z) := by
  rw [mul_comm Z Y, derivative_mul] at hQ
  have hd : IsCoprime Z (Y * derivative Z) :=
    hQ.of_mul_left_right.of_mul_add_right_right
  exact hd.of_mul_right_right

theorem dualRemainder_basis (hZ : Z.Monic) (hY : Y.Monic) (hpm : p.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) (hM : IsCoprime (Z*Y) M)
    (hL : IsCoprime Y L) (hu : IsCoprime (Z*Y) (p*q))
    (he : W E F = Z) (hd : E.natDegree % 3 ≠ F.natDegree % 3)
    (a b : (Polynomial 𝕂)) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ)
    (hp : p.natDegree ≤ j) (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    ∃ I U : (Polynomial 𝕂), Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1 ∧
      (Z*Y)^2 ∣ M*q^3*U - (M*X^N+a) ∧
      dualRemainder p M L a b (⟨Z,hZ⟩, ⟨Y,hY⟩) χ =
        ∑ t ∈ basisSet Z Y p q E F j χ, basisPhase Z Y M L a b p I U E F t := by
  obtain ⟨I,U,hI,hU,hs⟩ := dualRemainder_short hZ hY hQ hM hL hu a b χ hp hj hχ
  refine ⟨I,U,hI,hU,?_⟩
  rw [hs, sum_resBox_basis hZ.ne_zero (basis_coprime_left hQ) he hd hpm hY]
  refine sum_congr rfl fun t ht => ?_
  exact basisPhase_eq hpm hY Z M L a b I U E F t (mem_filter.mp ht).2.2.1

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y p q M L E F I : (Polynomial 𝕂)} {N : ℕ} {K : Type} [Field K]

end Chowla02

namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

end Chowla02

namespace Chowla02
open Finset CubicJet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

noncomputable def slopeMode (ψ : AddChar K ℂ) (z u v l k α β : K) : ℂ :=
  ∑ a : K, ∑ b : K, ∑ c : K, ∑ d : K,
    if a*d-c*b ≠ 0 ∧ u*a+v*b = 0 then
      ψ (z*(u*c+v*d)/(a*d-c*b)^2 + l*a + k*b + α*c + β*d) else 0

theorem slopeMode_shear (ψ : AddChar K ℂ) (z u v l k α β t : K) :
    slopeMode ψ z u v l k α β = slopeMode ψ z u (v-u*t) l (k-l*t) α (β-α*t) := by
  let e : (K × K × K × K) ≃ (K × K × K × K) :=
    { toFun := fun x => (x.1 - t*x.2.1, x.2.1, x.2.2.1 - t*x.2.2.2, x.2.2.2)
      invFun := fun x => (x.1 + t*x.2.1, x.2.1, x.2.2.1 + t*x.2.2.2, x.2.2.2)
      left_inv := by rintro ⟨a,b,c,d⟩; simp
      right_inv := by rintro ⟨a,b,c,d⟩; simp }
  let f (x : K × K × K × K) :=
    let a := x.1
    let b := x.2.1
    let c := x.2.2.1
    let d := x.2.2.2
    if a*d-c*b ≠ 0 ∧ u*a+v*b = 0 then
      ψ (z*(u*c+v*d)/(a*d-c*b)^2 + l*a+k*b+α*c+β*d) else 0
  have he : slopeMode ψ z u v l k α β = ∑ x, f (e x) := by
    rw [Equiv.sum_comp]
    simp only [Fintype.sum_prod_type, f, slopeMode]
  rw [he]
  simp only [Fintype.sum_prod_type, f, e, Equiv.coe_fn_mk, slopeMode]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [show (a-t*b)*d-(c-t*d)*b = a*d-c*b by ring,
    show u*(a-t*b)+v*b = u*a+(v-u*t)*b by ring]
  split
  · congr 1
    ring
  · rfl

theorem slopeMode_swap (ψ : AddChar K ℂ) (z u v l k α β : K) :
    slopeMode ψ z u v l k α β = slopeMode ψ z v u k l β α := by
  unfold slopeMode
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  rw [show a*d-c*b = -(b*c-d*a) by ring, neg_sq, add_comm (u*a) (v*b)]
  simp only [ne_eq, neg_eq_zero]
  split
  · congr 1
    ring
  · rfl

theorem slopeMode_axis (ψ : AddChar K ℂ) (z u l k α β : K) (hu : u ≠ 0) :
    slopeMode ψ z u 0 l k α β = lineMode ψ (z*u) k α β := by
  unfold slopeMode
  rw [sum_eq_single (0:K) _ (by simp)]
  · rw [lineMode, nz, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = 0
    · simp [hb]
    rw [ite_eq_left hb, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : c = 0
    · simp [hc]
    rw [ite_eq_left hc]
    simp [hc, hb, mul_assoc]
  · intro a _ ha
    simp [mul_ne_zero hu ha]

theorem slopeMode_bound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z u v l k α β : K) (hz : z ≠ 0) (hne : u ≠ 0 ∨ v ≠ 0) :
    ‖slopeMode ψ z u v l k α β‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  by_cases hu : u = 0
  · have hv := hne.resolve_left (not_not.mpr hu)
    rw [slopeMode_swap, hu, slopeMode_axis ψ z v k l β α hv]
    exact lineMode_bound ψ hp _ _ _ _ (mul_ne_zero hz hv)
  rw [slopeMode_shear ψ z u v l k α β (v/u), mul_div_cancel₀ _ hu, sub_self,
    slopeMode_axis ψ z u l _ α _ hu]
  exact lineMode_bound ψ hp _ _ _ _ (mul_ne_zero hz hu)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y Y' p q M L E F I P : (Polynomial 𝕂)} {N j : ℕ} {K : Type} [Field K]

end Chowla02

namespace Chowla02
open Polynomial

noncomputable def jetUnit (B R ξ : (Polynomial 𝕂)) : (Polynomial 𝕂) := (R*ξ) %ₘ (B^2)

variable {B R Y D : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem jetUnit_dvd_of_dvd_sq (hc : IsCoprime B R) (hD : D ∣ B^2) (c d ξ ζ : (Polynomial 𝕂)) :
    D ∣ d^3*jetUnit B R ξ - c^3*jetUnit B R ζ ↔ D ∣ d^3*ξ - c^3*ζ := by
  have hR : IsCoprime D R :=
    (show IsCoprime (B^2) R from hc.pow_left).of_isCoprime_of_dvd_left hD
  have he (t : (Polynomial 𝕂)) : D ∣ jetUnit B R t - R*t := hD.trans (dvd_modByMonic_sub _ _)
  refine Iff.trans ?_ hR.dvd_mul_left_iff
  apply dvd_iff_dvd_of_dvd_sub
  convert dvd_sub (dvd_mul_of_dvd_right (he ξ) (d^3))
    (dvd_mul_of_dvd_right (he ζ) (c^3)) using 1
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem jetUnit_dvd (hc : IsCoprime B R) (hY : Y ∣ B) (c d ξ ζ : (Polynomial 𝕂)) :
    Y ∣ d^3*jetUnit B R ξ - c^3*jetUnit B R ζ ↔ Y ∣ d^3*ξ - c^3*ζ :=
  jetUnit_dvd_of_dvd_sq hc (hY.trans (dvd_pow_self _ (by decide))) c d ξ ζ

omit [CharP 𝕂 3] in
theorem jetUnit_bijective (hB : B.Monic) (hc : IsCoprime B R) :
    Function.Bijective (fun ξ : Polynomial.degreeLT 𝕂 (B^2).natDegree => residue3 (hB.pow 2) (R*ξ.val)) := by
  let _ := boxFintype (𝕂 := 𝕂) (B^2).natDegree
  apply Function.Injective.bijective_of_finite
  intro ξ ζ he
  have hd : B^2 ∣ R*ξ.val - R*ζ.val := by
    rw [← residue3_zero (hB.pow 2), map_sub, sub_eq_zero]
    exact he
  rw [← mul_sub] at hd
  have hR : IsCoprime (B^2) R := hc.pow_left
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hlow := natDegree_le_of_dvd (hR.dvd_of_dvd_mul_left hd) hn
  have hhi : (ξ.val - ζ.val).natDegree < (B^2).natDegree :=
    (natDegree_lt_iff_degree_lt hn).mpr
      (mem_degreeLT.mp ((Polynomial.degreeLT 𝕂 _).sub_mem ξ.property ζ.property))
  exact hhi.not_ge hlow

end Chowla02

namespace Chowla02
open Polynomial

variable {K : Type*} [Field K] {R : (Polynomial 𝕂)}

end Chowla02

namespace Chowla02
open Polynomial
variable {B : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem jetUnit_affine (hB : B.Monic) (R ξ A x : (Polynomial 𝕂)) :
    res3 (B^2) (ξ*(A+R*x)) =
      res3 (B^2) (ξ*A) + res3 (B^2) (jetUnit B R ξ * x) := by
  rw [mul_add, res3_add, mul_left_comm ξ R x, ← mul_assoc R]
  congr 1
  symm
  apply res3_congr (hB.pow 2)
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) x

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem jetUnit_short (hB : B.Monic) (R ξ A : (Polynomial 𝕂)) (m : ℕ) :
    (∀ x : Polynomial.degreeLT 𝕂 m, res3 (B^2) (ξ*(A+R*x.val)) = res3 (B^2) (ξ*A)) ↔
    jetUnit B R ξ = 0 ∨ (jetUnit B R ξ).natDegree + m < 2*B.natDegree := by
  constructor
  · intro h
    rw [← hB.natDegree_pow]
    refine res3_short (hB.pow 2) (degree_modByMonic_lt _ (hB.pow 2)) ?_
    intro x hx
    have he := h ⟨x,mem_degreeLT.mpr hx⟩
    rw [jetUnit_affine hB, add_eq_left] at he
    exact he
  · intro hs x
    rw [jetUnit_affine hB, add_eq_left]
    rcases hs with hz | hs
    · rw [hz, zero_mul, res3_zero]
    by_cases hx : x.val = 0
    · rw [hx, mul_zero, res3_zero]
    have h := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
    apply res3_zero_of_degree
    rw [natDegree_pow]
    have : (jetUnit B R ξ * x.val).natDegree ≤ (jetUnit B R ξ).natDegree + x.val.natDegree :=
      natDegree_mul_le
    omega

end Chowla02

namespace Chowla02
open Finset CubicJet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem lineMode_vanish (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z k α β : K) (hb : β ≠ 0) :
    lineMode ψ z k α β = 0 := by
  have hv : ∑ d : K, ψ (β*d) = 0 := by
    have hψ : ψ ≠ 0 := hp
    exact (Equiv.sum_comp (Equiv.mulLeft₀ β hb) ψ).trans
      ((AddChar.sum_eq_ite ψ).trans (ite_eq_right hψ))
  unfold lineMode
  refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
  simp only [AddChar.map_add_eq_mul, ← mul_sum, hv, mul_zero]

theorem slopeMode_support (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z u v l k α β : K)
    (h : slopeMode ψ z u v l k α β ≠ 0) : v*α-u*β = 0 := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · simp [hu,hv]
    by_cases ha : α = 0
    · simp [ha,hu]
    rw [slopeMode_swap, hu, slopeMode_axis ψ z v k l β α hv,
      lineMode_vanish ψ hp _ _ _ _ ha] at h
    exact (h rfl).elim
  have hs : β-α*(v/u) = 0 := by
    by_contra hb
    rw [slopeMode_shear ψ z u v l k α β (v/u), mul_div_cancel₀ _ hu, sub_self,
      slopeMode_axis ψ z u l _ α _ hu, lineMode_vanish ψ hp _ _ _ _ hb] at h
    exact h rfl
  rw [sub_eq_zero.mp hs, sub_eq_zero, mul_left_comm u, mul_div_cancel₀ _ hu, mul_comm]

end Chowla02

namespace Chowla02
open Polynomial

variable {P T : (Polynomial 𝕂)}

end Chowla02

namespace Chowla02
open Polynomial

variable {P T ξ ζ J l k α β : (Polynomial 𝕂)}

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem jetLocal_expand (hP : P.Monic) (hd : P ∣ ξ-derivative P*α) :
    ∃ l : (Polynomial 𝕂), ∀ x : (Polynomial 𝕂),
      res3 (P^2) (ξ*x) = res3 P (l*x+α*derivative x) := by
  obtain ⟨C,hC⟩ := hd
  refine ⟨C+derivative α, fun x => ?_⟩
  have he : P*((C+derivative α)*x + α*derivative x) = ξ*x + W P (α*x) := by
    rw [W, hasseDeriv_one, derivative_mul, sub_eq_iff_eq_add.mp hC]
    ring
  rw [← res3_scale hP hP, ← sq, he, res3_add, res3_W_zero hP, add_zero]

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem jetLocal_choice (hP : P.Monic) (hd : IsCoprime P (derivative P))
    (hJ : P^2 ∣ T^2*J-1) (ξ : (Polynomial 𝕂)) :
    ∃ l α : (Polynomial 𝕂), P ∣ ξ-T^2*derivative P*α ∧
      ∀ x : (Polynomial 𝕂), res3 (P^2) (J*ξ*x) = res3 P (l*x+α*derivative x) := by
  obtain ⟨u,v,hu⟩ := hd
  let α := v*(J*ξ)
  have ha : P ∣ J*ξ - derivative P*α := by
    refine ⟨u*(J*ξ), ?_⟩
    have ht := congrArg (fun s : (Polynomial 𝕂) => s*(J*ξ)) hu
    unfold α
    linear_combination -ht
  obtain ⟨l,hl⟩ := jetLocal_expand hP ha
  refine ⟨l,α,?_,hl⟩
  have hJ' : P ∣ T^2*J-1 := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hJ
  convert dvd_sub (dvd_mul_of_dvd_right ha (T^2)) (dvd_mul_of_dvd_left hJ' ξ) using 1
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem jetLocal_dvd (hξ : P ∣ ξ-T^2*derivative P*α)
    (hζ : P ∣ ζ-T^2*derivative P*β)
    {c d : (Polynomial 𝕂)} (hd : P ∣ d^3*α-c^3*β) :
    P ∣ d^3*ξ-c^3*ζ := by
  have ht := dvd_add (dvd_sub (dvd_mul_of_dvd_right hξ (d^3))
    (dvd_mul_of_dvd_right hζ (c^3))) (dvd_mul_of_dvd_right hd (T^2*derivative P))
  convert ht using 1
  ring

end Chowla02

namespace Chowla02
open Polynomial

variable {P : (Polynomial 𝕂)}

noncomputable def jetResidueChar (hP : P.Monic) : AddChar (AdjoinRoot P) ℂ :=
  (standard 𝕂).compAddMonoidHom
    (((lcoeff 𝕂 (P.natDegree-1)).comp (AdjoinRoot.modByMonicHom hP)).toAddMonoidHom)

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem jetResidueChar_mk (hP : P.Monic) (x : (Polynomial 𝕂)) :
    jetResidueChar hP (AdjoinRoot.mk P x) = (standard 𝕂) (res3 P x) := by
  change (standard 𝕂) ((AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P x)).coeff
    (P.natDegree-1)) = _
  rw [AdjoinRoot.modByMonicHom_mk]
  rfl

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem jetResidueChar_ne_one (hP : P.Monic) (hd : 0 < P.natDegree) :
    jetResidueChar hP ≠ 1 := by
  have hlt : ((X : (Polynomial 𝕂))^(P.natDegree-1)).degree < P.degree := by
    rw [degree_X_pow, degree_eq_natDegree hP.ne_zero, Nat.cast_lt]
    omega
  intro he
  apply standard_ne 𝕂
  ext a
  have h := DFunLike.congr_fun he (AdjoinRoot.mk P (a • X^(P.natDegree-1)))
  rw [jetResidueChar_mk, res3_smul, res3, (modByMonic_eq_self_iff hP).mpr hlt,
    coeff_X_pow_self, mul_one, one_apply] at h
  exact h

end Chowla02

namespace Chowla02
open Polynomial
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

end Chowla02

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Dependence of the phase on boundary coefficients.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02
open Polynomial

variable {Q Q' V V' F : (Polynomial 𝕂)} {n m f : ℕ}

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_eq_of_cross_degree (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hd : (V*Q' - V'*Q).natDegree + 1 < (Q*Q').natDegree) :
    res3 Q V = res3 Q' V' := by
  rw [← res3_scale hQ hQ' V, ← res3_scale hQ' hQ V', mul_comm Q' Q,
    ← sub_eq_zero, ← res3_sub, mul_comm Q' V, mul_comm Q V']
  exact res3_zero_of_degree hd

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_eq_of_top (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hn : Q.natDegree = n) (hn' : Q'.natDegree = n)
    (hv : V.natDegree ≤ m) (hv' : V'.natDegree ≤ m)
    (hV : (V - V').natDegree + 1 < n)
    (hD : (Q - Q').natDegree + m + 1 < 2*n) :
    res3 Q V = res3 Q' V' := by
  apply res3_eq_of_cross_degree hQ hQ'
  rw [natDegree_mul hQ.ne_zero hQ'.ne_zero, hn, hn',
    show V*Q' - V'*Q = (V - V')*Q' - V'*(Q - Q') by ring]
  have hmax := max_le hv hv'
  have hu := natDegree_sub_le_of_le
    (natDegree_mul_le_of_le (le_refl (V - V').natDegree) hn'.le)
    (natDegree_mul_le_of_le ((le_max_right _ _).trans hmax) (le_refl (Q - Q').natDegree))
  omega

theorem res3_mul_eq_of_top (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hn : Q.natDegree = n) (hn' : Q'.natDegree = n)
    (hv : V.natDegree ≤ m) (hv' : V'.natDegree ≤ m) (hf : F.natDegree ≤ f)
    (hV : (V - V').natDegree + f + 1 < n)
    (hD : (Q - Q').natDegree + m + f + 1 < 2*n) :
    res3 Q (V*F) = res3 Q' (V'*F) := by
  apply res3_eq_of_top hQ hQ' hn hn' (natDegree_mul_le_of_le hv hf)
    (natDegree_mul_le_of_le hv' hf)
  · rw [← sub_mul]
    exact (Nat.add_le_add_right (natDegree_mul_le_of_le le_rfl hf) 1).trans_lt hV
  · omega

end Chowla02

namespace Chowla02
open Polynomial

variable {Q H R Q' R' U F T T' V V' : (Polynomial 𝕂)}

theorem boundRecip_mul (hQ : Q.Monic) (hH : H.Monic) (hR : R.Monic)
    (hc : IsCoprime Q H) (hU : Q ∣ H*U-F) (hT : H ∣ Q*R*T-F) (B : (Polynomial 𝕂)) :
    res3 Q (B*U) = res3 (Q*H*R) ((R*B)*F) - res3 H ((R*B)*T) := by
  rw [mul_assoc Q R T] at hT
  rw [res3_reciprocity hQ hH B U F (R*T) hU hT hc, res3_extend hQ hH hR,
    mul_left_comm B R T, ← mul_assoc R B T]

theorem boundRecip (hQ : Q.Monic) (hH : H.Monic) (hR : R.Monic)
    (hc : IsCoprime Q H) (hU : Q ∣ H*U-F) (hT : H ∣ Q*R*T-F) (hV : R ∣ V) :
    res3 Q ((V /ₘ R)*U) = res3 (Q*H*R) (V*F) - res3 H (V*T) := by
  obtain ⟨B, rfl⟩ := hV
  rw [mul_divByMonic_cancel_left B hR]
  exact boundRecip_mul hQ hH hR hc hU hT B

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundRecip_exists (hc : IsCoprime H (Q*R)) (F : (Polynomial 𝕂)) :
    ∃ T : (Polynomial 𝕂), H ∣ Q*R*T-F := by
  obtain ⟨u,v,h⟩ := hc
  refine ⟨v*F, -u*F, ?_⟩
  calc
    _ = Q*R*(v*F) - 1*F := by rw [one_mul]
    _ = _ := by rw [← h]; ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundRecip_lift_congr (hc : IsCoprime H (Q*R))
    (hD : H ∣ Q*R-Q'*R') (hT : H ∣ Q*R*T-F) (hT' : H ∣ Q'*R'*T'-F) :
    H ∣ T-T' := by
  apply hc.dvd_of_dvd_mul_left
  have hd := dvd_sub (dvd_sub hT hT') (dvd_mul_of_dvd_left hD T')
  convert hd using 1
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundRecip_congr (hH : H.Monic) (hc : IsCoprime H (Q*R)) (hV : H ∣ V-V')
    (hD : H ∣ Q*R-Q'*R') (hT : H ∣ Q*R*T-F) (hT' : H ∣ Q'*R'*T'-F) :
    res3 H (V*T) = res3 H (V'*T') := by
  apply res3_congr hH
  have ht := boundRecip_lift_congr hc hD hT hT'
  rw [show V*T - V'*T' = (V-V')*T + V'*(T-T') by ring]
  exact dvd_add (dvd_mul_of_dvd_left hV T) (dvd_mul_of_dvd_right ht V')

end Chowla02

namespace Chowla02
open Polynomial

variable {Q Q' H R R' V V' U U' F : (Polynomial 𝕂)} {n j N : ℕ}

structure BoundaryEq (H D D' V V' : (Polynomial 𝕂)) (n j N : ℕ) : Prop where
  size : D.natDegree = n
  size' : D'.natDegree = n
  low : H ∣ V - V'
  lowD : H ∣ D - D'
  high : (V-V').natDegree + N + 1 < n
  highD : (D-D').natDegree + N < n + j
  hv : V.natDegree + j < n
  hv' : V'.natDegree + j < n

theorem boundStable (hQ : Q.Monic) (hQ' : Q'.Monic) (hH : H.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime H (Q*R)) (hc' : IsCoprime H (Q'*R'))
    (hU : Q ∣ H*U-F) (hU' : Q' ∣ H*U'-F)
    (hV : R ∣ V) (hV' : R' ∣ V') (hf : F.natDegree ≤ N + H.natDegree)
    (h : BoundaryEq H (Q*R) (Q'*R') V V' n j N) :
    res3 Q ((V /ₘ R)*U) = res3 Q' ((V' /ₘ R')*U') := by
  obtain ⟨T,hT⟩ := boundRecip_exists hc F
  obtain ⟨T',hT'⟩ := boundRecip_exists hc' F
  rw [boundRecip hQ hH hR hc.of_mul_right_left.symm hU hT hV,
    boundRecip hQ' hH hR' hc'.of_mul_right_left.symm hU' hT' hV',
    boundRecip_congr hH hc h.low h.lowD hT hT', mul_right_comm Q H R, mul_right_comm Q' H R']
  congr 1
  have hn : (Q*R*H).natDegree = n+H.natDegree := by
    rw [natDegree_mul (hQ.mul hR).ne_zero hH.ne_zero, h.size]
  have hn' : (Q'*R'*H).natDegree = n+H.natDegree := by
    rw [natDegree_mul (hQ'.mul hR').ne_zero hH.ne_zero, h.size']
  have hv := h.hv
  have hv' := h.hv'
  refine res3_mul_eq_of_top ((hQ.mul hR).mul hH) ((hQ'.mul hR').mul hH) hn hn'
    (m := n-j-1) (by omega) (by omega) hf ?_ ?_
  · have := h.high
    omega
  · have := h.highD
    rw [← sub_mul]
    have hd : ((Q*R-Q'*R')*H).natDegree ≤
        (Q*R-Q'*R').natDegree + H.natDegree := natDegree_mul_le
    omega

theorem boundTest {q : (Polynomial 𝕂)} (hQ : Q.Monic) (hQ' : Q'.Monic) (hq : q.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime (q^3) (Q^2*R)) (hc' : IsCoprime (q^3) (Q'^2*R'))
    (hV : R ∣ V) (hV' : R' ∣ V')
    (h : BoundaryEq (q^3) (Q^2*R) (Q'^2*R') V V' n j N)
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) :
    resTest Q q (V /ₘ R) χ ↔ resTest Q' q (V' /ₘ R') χ := by
  have lift {P : (Polynomial 𝕂)} (hp : IsCoprime (q^3) (P^2)) (x : (Polynomial 𝕂)) :
      ∃ u : (Polynomial 𝕂), P^2 ∣ q^3*u-x := by
    obtain ⟨a,b,he⟩ := hp
    refine ⟨a*x, -b*x, ?_⟩
    calc
      _ = q^3*(a*x) - 1*x := by rw [one_mul]
      _ = _ := by rw [← he]; ring
  have he (x : Polynomial.degreeLT 𝕂 N) {u v : (Polynomial 𝕂)} (hu : Q^2 ∣ q^3*u - x.val)
      (hv : Q'^2 ∣ q^3*v - x.val) :
      res3 (Q^2) ((V /ₘ R)*u) = res3 (Q'^2) ((V' /ₘ R')*v) := by
    refine boundStable (hQ.pow 2) (hQ'.pow 2) (hq.pow 3) hR hR' hc hc' hu hv hV hV' ?_ h
    by_cases hx : x.val = 0
    · simp [hx]
    have hs := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
    omega
  constructor
  · intro ht x v hv
    obtain ⟨u,hu⟩ := lift hc.of_mul_right_left x.val
    rw [← he x hu hv]
    exact ht x u hu
  · intro ht x u hu
    obtain ⟨v,hv⟩ := lift hc'.of_mul_right_left x.val
    rw [he x hu hv]
    exact ht x v hv

end Chowla02

namespace Chowla02
open Polynomial

variable {Q Q' H R R' V V' U U' M q a : (Polynomial 𝕂)} {n j N : ℕ}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem BoundaryEq.of_dvd {D D' H' : (Polynomial 𝕂)} (h : BoundaryEq H D D' V V' n j N) (hd : H' ∣ H) :
    BoundaryEq H' D D' V V' n j N :=
  ⟨h.size,h.size',hd.trans h.low,hd.trans h.lowD,h.high,h.highD,h.hv,h.hv'⟩

theorem boundary_joint (hQ : Q.Monic) (hQ' : Q'.Monic) (hM : M.Monic) (hq : q.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime (M*q^3) (Q^2*R)) (hc' : IsCoprime (M*q^3) (Q'^2*R'))
    (hU : Q^2 ∣ M*q^3*U - (M*X^N+a)) (hU' : Q'^2 ∣ M*q^3*U' - (M*X^N+a))
    (hV : R ∣ V) (hV' : R' ∣ V') (ha : a.natDegree ≤ N + M.natDegree)
    (h : BoundaryEq (M*q^3) (Q^2*R) (Q'^2*R') V V' n j N)
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) :
    res3 (Q^2) ((V /ₘ R)*U) = res3 (Q'^2) ((V' /ₘ R')*U') ∧
    (resTest Q q (V /ₘ R) χ ↔ resTest Q' q (V' /ₘ R') χ) := by
  have hf : (M*X^N+a).natDegree ≤ N+(M*q^3).natDegree := by
    rw [natDegree_mul hM.ne_zero (hq.pow 3).ne_zero]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by omega))
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  exact ⟨boundStable (hQ.pow 2) (hQ'.pow 2) (hM.mul (hq.pow 3)) hR hR' hc hc'
      hU hU' hV hV' hf h,
    boundTest hQ hQ' hq hR hR' hc.of_mul_left_right hc'.of_mul_left_right hV hV'
      (h.of_dvd (dvd_mul_left _ _)) χ⟩

end Chowla02

namespace Chowla02
open Polynomial

variable {E F E' F' c d : (Polynomial 𝕂)} {l k a δ j n : ℕ}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundHeight_W (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : E-E' = 0 ∨ (E-E').natDegree + δ ≤ l) (hDF : F-F' = 0 ∨ (F-F').natDegree + δ ≤ k)
    (ha : a+1 = l+k) (hδ : δ ≤ a) :
    (W E F - W E' F').natDegree + δ ≤ a := by
  have he : W E F - W E' F' = W (E-E') F + W E' (F-F') := by
    simp only [W, map_sub]
    ring
  rw [he]
  have hcols := And.intro (max_le hE hE') (max_le hF hF')
  have hw₁ : (W (E-E') F).natDegree + δ ≤ a := by
    rcases hDE with h | h
    · simpa [h,W] using hδ
    have := W_natDegree_le (E-E') F
    omega
  have hw₂ : (W E' (F-F')).natDegree + δ ≤ a := by
    rcases hDF with h | h
    · simpa [h,W] using hδ
    have := W_natDegree_le E' (F-F')
    omega
  have := natDegree_add_le (W (E-E') F) (W E' (F-F'))
  omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
private theorem boundHeight_term {P : (Polynomial 𝕂)} (hp : P = 0 ∨ P.natDegree + δ ≤ l)
    (hn : δ+j < n) (hc : c = 0 ∨ 3*c.natDegree+l+j < n) :
    (c^3 * P).natDegree + δ + j < n := by
  rcases hp with rfl | hp
  · simpa using hn
  rcases hc with rfl | hc
  · simpa using hn
  · have hpow : (c^3).natDegree ≤ 3*c.natDegree := natDegree_pow_le
    have hprod := natDegree_mul_le_of_le hpow (le_refl P.natDegree)
    omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundHeight_cube (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : E-E' = 0 ∨ (E-E').natDegree + δ ≤ l) (hDF : F-F' = 0 ∨ (F-F').natDegree + δ ≤ k)
    (hn : δ+j < n) (hc : c = 0 ∨ 3*c.natDegree+l+j < n)
    (hd : d = 0 ∨ 3*d.natDegree+k+j < n) :
    ((c^3*E+d^3*F)-(c^3*E'+d^3*F')).natDegree + δ + j < n ∧
      (c^3*E+d^3*F).natDegree + j < n ∧ (c^3*E'+d^3*F').natDegree + j < n := by
  have hsum {P R : (Polynomial 𝕂)} {t : ℕ} (hp : P = 0 ∨ P.natDegree + t ≤ l)
      (hr : R = 0 ∨ R.natDegree + t ≤ k) (ht : t+j < n) :
      (c^3*P + d^3*R).natDegree + t + j < n := by
    have hu := boundHeight_term hp ht hc
    have hv := boundHeight_term hr ht hd
    have hs := natDegree_add_le (c^3*P) (d^3*R)
    omega
  rw [show (c^3*E+d^3*F)-(c^3*E'+d^3*F') = c^3*(E-E')+d^3*(F-F') by ring]
  exact ⟨hsum hDE hDF hn, hsum (t := 0) (Or.inr hE) (Or.inr hF) (by omega),
    hsum (t := 0) (Or.inr hE') (Or.inr hF') (by omega)⟩

end Chowla02

namespace Chowla02
open Polynomial

variable {H E F E' F' : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundJet_W (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') :
    H ∣ W E F - W E' F' := by
  have hd := dvd_sub (W_congr_sq E hF) (W_congr_sq F' hE)
  convert hd using 1
  unfold W
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundJet_value (hE : H ∣ E-E') (hF : H ∣ F-F') (c d : (Polynomial 𝕂)) :
    H ∣ (c^3*E + d^3*F) - (c^3*E' + d^3*F') := by
  rw [show (c^3*E + d^3*F) - (c^3*E' + d^3*F') =
    c^3*(E-E') + d^3*(F-F') by ring]
  exact dvd_add (dvd_mul_of_dvd_right hE _) (dvd_mul_of_dvd_right hF _)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundJet_value_sq (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') (c d : (Polynomial 𝕂)) :
    H ∣ (c^3*E + d^3*F) - (c^3*E' + d^3*F') := by
  have hh : H ∣ H^2 := by rw [sq]; exact dvd_mul_right _ _
  exact boundJet_value (hh.trans hE) (hh.trans hF) c d

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundJet_denom (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') (Y R : (Polynomial 𝕂)) :
    H ∣ (W E F*Y)^2*R - (W E' F'*Y)^2*R := by
  rw [← sub_mul, sq_sub_sq, ← sub_mul]
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (boundJet_W hE hF) Y) _) R

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundJet_dvd_iff (hE : H ∣ E-E') (hF : H ∣ F-F') (c d : (Polynomial 𝕂)) :
    H ∣ c^3*E + d^3*F ↔ H ∣ c^3*E' + d^3*F' :=
  dvd_iff_dvd_of_dvd_sub (boundJet_value hE hF c d)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {R F G : (Polynomial 𝕂)} {m δ : ℕ}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundFiber_coeff (m δ : ℕ) (F G : (Polynomial 𝕂)) :
    (G-F).degree < ↑(m-δ) ↔ ∀ i : ℕ, m-δ ≤ i → G.coeff i = F.coeff i := by
  simp only [degree_lt_iff_coeff_zero, coeff_sub, sub_eq_zero]

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem boundFiber_mul (hR : R ≠ 0) (m δ : ℕ) (t : Polynomial.degreeLT 𝕂 (m-δ-R.natDegree)) :
    (R*t.val).degree < ↑(m-δ) := by
  by_cases hz : t.val = 0
  · simp [hz]
  have ht : t.val.natDegree < m-δ-R.natDegree :=
    (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp t.property)
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hR hz), natDegree_mul hR hz]
  omega

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem boundFiber_iff (hR : R ≠ 0) (m δ : ℕ) (F G : (Polynomial 𝕂)) :
    (R ∣ G-F ∧ (G-F).degree < ↑(m-δ)) ↔
      ∃! t : Polynomial.degreeLT 𝕂 (m-δ-R.natDegree), G = F + R*t.val := by
  constructor
  · rintro ⟨⟨u, hu⟩, hd⟩
    have hm : u ∈ Polynomial.degreeLT 𝕂 (m-δ-R.natDegree) := by
      by_cases hz : u = 0
      · rw [hz]; exact Submodule.zero_mem _
      rw [hu, ← natDegree_lt_iff_degree_lt (mul_ne_zero hR hz), natDegree_mul hR hz] at hd
      rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hz]
      omega
    have he : G = F + R*u := by rw [← hu, add_sub_cancel]
    refine ⟨⟨u,hm⟩, he, ?_⟩
    intro t ht
    exact Subtype.ext (mul_left_cancel₀ hR (add_left_cancel (ht.symm.trans he)))
  · rintro ⟨t, rfl, _⟩
    rw [add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _, boundFiber_mul hR m δ t⟩

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundFiber_mem_box (hF : F ∈ Polynomial.degreeLT 𝕂 m) (hd : (G-F).degree < ↑(m-δ)) : G ∈ Polynomial.degreeLT 𝕂 m := by
  have hg : G-F ∈ Polynomial.degreeLT 𝕂 m :=
    mem_degreeLT.mpr (hd.trans_le (Nat.cast_le.mpr (Nat.sub_le m δ)))
  simpa only [sub_add_cancel] using (Polynomial.degreeLT 𝕂 m).add_mem hg hF

noncomputable def boundFiber (R : (Polynomial 𝕂)) (m δ : ℕ) (F : (Polynomial 𝕂)) : Finset (Polynomial 𝕂) :=
  let _ := boxFintype (𝕂 := 𝕂) (m-δ-R.natDegree)
  univ.image (fun t : Polynomial.degreeLT 𝕂 (m-δ-R.natDegree) => F + R*t.val)

theorem boundFiber_mem (hR : R ≠ 0) (m δ : ℕ) (F G : (Polynomial 𝕂)) :
    G ∈ boundFiber R m δ F ↔ R ∣ G-F ∧ (G-F).degree < ↑(m-δ) := by
  let _ := boxFintype (𝕂 := 𝕂) (m-δ-R.natDegree)
  rw [boundFiber, mem_image]
  constructor
  · rintro ⟨t, _, rfl⟩
    rw [add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _, boundFiber_mul hR m δ t⟩
  · intro h
    obtain ⟨t, ht, _⟩ := (boundFiber_iff hR m δ F G).mp h
    exact ⟨t, mem_univ _, ht.symm⟩

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundFiber_inj (hR : R ≠ 0) (m δ : ℕ) (F : (Polynomial 𝕂)) :
    Function.Injective (fun t : Polynomial.degreeLT 𝕂 (m-δ-R.natDegree) => F + R*t.val) :=
  fun _ _ he => Subtype.ext (mul_left_cancel₀ hR (add_left_cancel he))

omit [CharP 𝕂 3] in
theorem boundFiber_card (hR : R ≠ 0) (m δ : ℕ) (F : (Polynomial 𝕂)) :
    (boundFiber R m δ F).card = (Fintype.card 𝕂)^(m-δ-R.natDegree) := by
  let _ := boxFintype (𝕂 := 𝕂) (m-δ-R.natDegree)
  rw [boundFiber, card_image_of_injective _ (boundFiber_inj hR m δ F), card_univ,
    degreeLT_card_three]

omit [CharP 𝕂 3] in
theorem boundFiber_sum {A : Type*} [AddCommMonoid A] (hR : R ≠ 0) (m δ : ℕ)
    [Fintype (Polynomial.degreeLT 𝕂 (m-δ-R.natDegree))] (F : (Polynomial 𝕂)) (f : (Polynomial 𝕂) → A) :
    ∑ G ∈ boundFiber R m δ F, f G = ∑ t : Polynomial.degreeLT 𝕂 (m-δ-R.natDegree), f (F + R*t.val) := by
  rw [boundFiber, sum_image (boundFiber_inj hR m δ F).injOn]
  exact sum_congr (by ext; simp) fun _ _ => rfl

end Chowla02

namespace Chowla02

namespace Window

variable {n d e r k g l k' : ℕ}

def boundDelta (n d e r k : ℕ) : ℕ :=
  (n-d-e) - resLength r (m n d e r) k + 1

def boundCost (n d e r k g : ℕ) : ℕ :=
  boundDelta n d e r k + 2*(r+e+3*g)

theorem boundWindow_delta (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r/1000) :
    boundDelta n d e r k ≤ 18*k+4 ∧ boundDelta n d e r k ≤ r := by
  have hm := H.rounding.2.2.1
  unfold boundDelta resLength
  omega

theorem boundWindow_thirty (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) :
    6*v d e r + 2*(30*r+2*(r+e+3*g)) + 200*r ≤ a n d e r := by
  have hb := H.budget
  rw [min_eq_right he] at hb
  unfold a s m v Δ
  omega

theorem boundWindow_budget (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) :
    6*v d e r + 2*boundCost n d e r k g + 200*r ≤ a n d e r := by
  have hδ := (H.boundWindow_delta hr hk).2
  have hb := H.boundWindow_thirty he hr hk hq
  unfold boundCost
  omega

end Window
end Chowla02

namespace Chowla02
open Polynomial

variable {E E' F F' c d Y R H Z Z' : (Polynomial 𝕂)} {l k a δ n j N : ℕ}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem boundHeight_denom (hZ : Z.natDegree = a) (hZ' : Z'.natDegree = a)
    (hd : (Z-Z').natDegree + δ ≤ a)
    (hn : n = 2*(a+Y.natDegree)+R.natDegree) :
    ((Z*Y)^2*R - (Z'*Y)^2*R).natDegree + δ ≤ n := by
  rw [← sub_mul, sq_sub_sq, ← sub_mul]
  have h₁ := natDegree_mul_le_of_le hZ.le (le_refl Y.natDegree)
  have h₂ := natDegree_mul_le_of_le hZ'.le (le_refl Y.natDegree)
  have h₃ := natDegree_mul_le_of_le (le_refl (Z-Z').natDegree) (le_refl Y.natDegree)
  have h₄ := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_add_le_of_le h₁ h₂) h₃)
    (le_refl R.natDegree)
  omega

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem boundHeight_part {G G' : (Polynomial 𝕂)} {m : ℕ}
    (h : (G-G').degree < ↑(m+1-δ)) :
    G-G' = 0 ∨ (G-G').natDegree + δ ≤ m := by
  by_cases he : G-G' = 0
  · exact Or.inl he
  have := (natDegree_lt_iff_degree_lt he).mpr h
  exact Or.inr (by omega)

theorem boundary_columns (hY : Y.Monic) (hR : R.Monic)
    (hz : (W E F).Monic) (hz' : (W E' F').Monic)
    (hl : (W E F).natDegree = a) (hl' : (W E' F').natDegree = a)
    (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : (E-E').degree < ↑(l+1-δ)) (hDF : (F-F').degree < ↑(k+1-δ))
    (hmE : H^2 ∣ E-E') (hmF : H^2 ∣ F-F')
    (ha : a+1 = l+k) (hδ : δ ≤ a) (hN : N < δ+j)
    (hn : n = 2*(a+Y.natDegree)+R.natDegree) (hs : δ+j < n)
    (hc : c = 0 ∨ 3*c.natDegree+l+j < n) (hd : d = 0 ∨ 3*d.natDegree+k+j < n) :
    BoundaryEq H ((W E F*Y)^2*R) ((W E' F'*Y)^2*R)
      (c^3*E+d^3*F) (c^3*E'+d^3*F') n j N := by
  have h₁ := boundHeight_part hDE
  have h₂ := boundHeight_part hDF
  have hw := boundHeight_W hE hF hE' hF' h₁ h₂ ha hδ
  have hD := boundHeight_denom hl hl' hw hn
  obtain ⟨hV,hv,hv'⟩ := boundHeight_cube hE hF hE' hF' h₁ h₂ hs hc hd
  refine ⟨?_,?_,boundJet_value_sq hmE hmF c d,boundJet_denom hmE hmF Y R,
    by omega,by omega,hv,hv'⟩
  · rw [natDegree_mul ((hz.mul hY).pow 2).ne_zero hR.ne_zero, natDegree_pow,
      natDegree_mul hz.ne_zero hY.ne_zero, hl, hn]
  · rw [natDegree_mul ((hz'.mul hY).pow 2).ne_zero hR.ne_zero, natDegree_pow,
      natDegree_mul hz'.ne_zero hY.ne_zero, hl', hn]

end Chowla02

namespace Chowla02
open Finset Polynomial

theorem bound_average_shift {G T : Type*} [AddCommGroup G] [Fintype G]
    [Fintype T] [Nonempty T] (f : G → ℂ) (shift : T → G) (C : ℝ)
    (h : ∀ x : G, ‖∑ t : T, f (x + shift t)‖ ≤ Fintype.card T * C) :
    ‖∑ x : G, f x‖ ≤ Fintype.card G * C := by
  have hT : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have he : (∑ x : G, ∑ t : T, f (x + shift t)) =
      (Fintype.card T : ℂ) * ∑ x : G, f x := by
    rw [sum_comm]
    have htr (t : T) : (∑ x : G, f (x + shift t)) = ∑ x : G, f x :=
      Equiv.sum_comp (Equiv.addRight (shift t)) f
    simp only [htr, sum_const, card_univ, nsmul_eq_mul]
  have hu := (norm_sum_le univ (fun x : G => ∑ t : T, f (x + shift t))).trans
    (sum_le_sum (fun x _ => h x))
  rw [he, norm_mul, Complex.norm_natCast, sum_const, card_univ, nsmul_eq_mul,
    mul_left_comm (Fintype.card G : ℝ)] at hu
  exact le_of_mul_le_mul_left hu hT

noncomputable def boundShift {R : (Polynomial 𝕂)} (hr : R ≠ 0) (m δ : ℕ)
    (t : Polynomial.degreeLT 𝕂 (m-δ-R.natDegree)) : Polynomial.degreeLT 𝕂 m :=
  ⟨R*t.val, mem_degreeLT.mpr ((boundFiber_mul hr m δ t).trans_le
    (Nat.cast_le.mpr (Nat.sub_le m δ)))⟩

theorem bound_average_columns {R : (Polynomial 𝕂)} (hr : R ≠ 0) (m k δ : ℕ)
    [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 k)]
    [Fintype (Polynomial.degreeLT 𝕂 (m-δ-R.natDegree))] [Fintype (Polynomial.degreeLT 𝕂 (k-δ-R.natDegree))]
    (f : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (C : ℝ)
    (h : ∀ (x : Polynomial.degreeLT 𝕂 m) (y : Polynomial.degreeLT 𝕂 k),
      ‖∑ a ∈ boundFiber R m δ x.val, ∑ b ∈ boundFiber R k δ y.val, f a b‖ ≤
        (Fintype.card 𝕂 : ℝ)^((m-δ-R.natDegree)+(k-δ-R.natDegree))*C) :
    ‖∑ x : Polynomial.degreeLT 𝕂 m, ∑ y : Polynomial.degreeLT 𝕂 k, f x.val y.val‖ ≤ (Fintype.card 𝕂 : ℝ)^(m+k)*C := by
  let T := Polynomial.degreeLT 𝕂 (m-δ-R.natDegree) × Polynomial.degreeLT 𝕂 (k-δ-R.natDegree)
  have hu := bound_average_shift
    (fun x : Polynomial.degreeLT 𝕂 m × Polynomial.degreeLT 𝕂 k => f x.1.val x.2.val)
    (fun t : T => (boundShift hr m δ t.1, boundShift hr k δ t.2)) C
  have hinner (x : Polynomial.degreeLT 𝕂 m × Polynomial.degreeLT 𝕂 k) := h x.1 x.2
  simp only [T, Fintype.sum_prod_type, Fintype.card_prod, degreeLT_card_three,
    Nat.cast_pow, ← pow_add] at hu
  apply hu
  intro x
  have hs := hinner x
  simp_rw [boundFiber_sum hr] at hs
  exact hs

end Chowla02

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Bounds for moments on short polynomial boxes.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02

open Finset

variable {ι : Type*} {G : Finset ι} {d : ι → ℕ} {m : ℕ}

end Chowla02

namespace Chowla02

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {n r : ℕ}

theorem tuple_card_of_small_support [Fintype X] (hn : 0 < n)
    (S : Finset (Fin n → X)) (hs : ∀ a ∈ S, (univ.image a).card ≤ r) :
    S.card ≤ r^n * (Fintype.card X)^r := by
  let decode := fun z : (Fin n → Fin r) × (Fin r → X) => z.2 ∘ z.1
  have hsub : S ⊆ univ.image decode := by
    intro a ha
    let T := univ.image a
    have hT : Fintype.card T ≤ Fintype.card (Fin r) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hs a ha
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hT
    let f := fun i : Fin n => (⟨a i, mem_image_of_mem a (mem_univ i)⟩ : T)
    let base := fun _ : Fin r => a ⟨0, hn⟩
    let g : Fin r → X := Function.extend e Subtype.val base
    refine mem_image.mpr ⟨(e ∘ f, g), mem_univ _, ?_⟩
    funext i
    exact e.injective.extend_apply Subtype.val base (f i)
  calc
    S.card ≤ (univ.image decode).card := card_le_card hsub
    _ ≤ (univ : Finset ((Fin n → Fin r) × (Fin r → X))).card := card_image_le
    _ = _ := by rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]

theorem moment_support_card (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X => (univ.image a).card ≤ r)).card ≤
        r^(2 * r) * (Fintype.card X)^r := by
  by_cases h : r = 0
  · subst r
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · refine tuple_card_of_small_support (by omega) _ ?_
    exact fun _ ha => (mem_filter.mp ha).2

end Chowla02

namespace Chowla02

open Finset
open scoped Classical

theorem moment_lift_card {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {r K : ℕ} (π : X → Y) (hπ : ∀ y : Y, (univ.filter fun x => π x = y).card ≤ K)
    (S : Finset (Fin (2*r) → X))
    (hs : ∀ a ∈ S, (univ.image (π ∘ a)).card ≤ r) :
    S.card ≤ r^(2*r) * (univ.image π).card^r * K^(2*r) := by
  let T := univ.image π
  let B := univ.filter (fun b : Fin (2*r) → T => (univ.image b).card ≤ r)
  let lifts := fun b : Fin (2*r) → T =>
    Fintype.piFinset (fun i => univ.filter (fun x : X => π x = (b i).val))
  have hsub : S ⊆ B.biUnion lifts := by
    intro a ha
    let b := fun i => (⟨π (a i), mem_image_of_mem π (mem_univ _)⟩ : T)
    have hb : (univ.image b).card ≤ r := by
      rw [← card_image_of_injective _ (Subtype.val_injective (p := fun y => y ∈ T)),
        image_image]
      exact hs a ha
    refine mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩, ?_⟩
    exact Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _, rfl⟩)
  have hcount : B.card ≤ r^(2*r) * T.card^r := by
    rw [← Fintype.card_coe T]
    exact moment_support_card T r
  refine (card_le_card hsub).trans
    ((card_biUnion_le_card_mul B lifts (K^(2*r)) ?_).trans (Nat.mul_le_mul_right _ hcount))
  intro b _
  unfold lifts
  rw [Fintype.card_piFinset]
  exact (prod_le_pow_card _ _ K fun i _ => hπ (b i).val).trans_eq
    (by rw [card_univ, Fintype.card_fin])

end Chowla02

namespace Chowla02
open Finset
open scoped Classical

variable {X Y F ι : Type} [DecidableEq Y] [DecidableEq F] [Fintype ι] [Nonempty ι]
    {r : ℕ}

theorem grid_support (π : X → Y) (w : X → ι → F)
    (hin : ∀ x, Function.Injective (w x))
    (heq : ∀ x x' j j', w x j = w x' j' → π x = π x')
    (a : Fin (2*r) → X)
    (hp : ∀ y : F, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        w (a ij.1) ij.2 = y).card)) :
    (univ.image (π ∘ a)).card ≤ r := by
  let f := π ∘ a
  have hr (y : Y) (hy : y ∈ univ.image f) :
      2 ≤ (univ.filter fun i => f i = y).card := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    obtain ⟨j⟩ := ‹Nonempty ι›
    have htwo : ∃ i' : Fin (2*r), i' ≠ i ∧ f i' = f i := by
      by_contra! hu
      have hs : (univ.filter fun ij : Fin (2*r) × ι =>
          w (a ij.1) ij.2 = w (a i) j) = {(i, j)} := by
        ext ⟨k,l⟩
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
        constructor
        · intro h
          have hk : k = i := by
            by_contra hki
            exact hu k hki (heq _ _ _ _ h)
          subst k
          exact ⟨rfl, hin _ h⟩
        · rintro ⟨rfl,rfl⟩
          rfl
      have he := hp (w (a i) j)
      rw [hs, card_singleton] at he
      exact Nat.not_even_one he
    obtain ⟨k, hki, hk⟩ := htwo
    have hsub : ({k,i} : Finset _) ⊆ univ.filter (fun u => f u = f i) := by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [*]
    exact (card_pair hki).symm.le.trans (card_le_card hsub)
  have hc : (univ.image f).card * 2 ≤ 2 * r := by
    calc
      _ = ∑ _y ∈ univ.image f, 2 := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.image f, (univ.filter fun i => f i = y).card := sum_le_sum hr
      _ = _ := by rw [← card_eq_sum_card_image, card_univ, Fintype.card_fin]
  change (univ.image f).card ≤ r
  omega

theorem grid_paired_card [Fintype X] [AddCommGroup F] [Fintype F] {K : ℕ}
    (φ : X → F) (hφ : ∀ y, (univ.filter fun x => φ x = y).card ≤ K)
    (H : AddSubgroup F) [Fintype H] (s : ι → F) (hs : Function.Injective s)
    (hm : ∀ j, s j ∈ H) (S : Finset (Fin (2*r) → X))
    (hp : ∀ a ∈ S, ∀ y : F, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        φ (a ij.1) + s ij.2 = y).card)) :
    S.card ≤ r^(2*r) * (univ.image φ).card^r * (Fintype.card H * K)^(2*r) := by
  let q : F → F ⧸ H := QuotientAddGroup.mk
  let _ : Fintype (F ⧸ H) := Fintype.ofSurjective q QuotientAddGroup.mk_surjective
  let π := q ∘ φ
  have heq (x x' : X) (j j' : ι) (he : φ x + s j = φ x' + s j') : π x = π x' := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [show φ x - φ x' = s j' - s j from sub_eq_sub_iff_add_eq_add.mpr
      (by rw [add_comm (s j')]; exact he)]
    exact H.sub_mem (hm j') (hm j)
  have hπ (y : F ⧸ H) : (univ.filter fun x => π x = y).card ≤ Fintype.card H * K := by
    obtain ⟨z, rfl⟩ := (show Function.Surjective q from QuotientAddGroup.mk_surjective) y
    let T := fun h : H => univ.filter (fun x => φ x = h.val + z)
    have hsub : (univ.filter fun x => π x = q z) ⊆ univ.biUnion T := by
      intro x hx
      have hh : φ x - z ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨⟨_, hh⟩, mem_univ _, mem_filter.mpr
        ⟨mem_univ _, (sub_add_cancel (φ x) z).symm⟩⟩
    rw [← card_univ (α := H)]
    exact (card_le_card hsub).trans (card_biUnion_le_card_mul univ T K (fun h _ => hφ _))
  have hcount := moment_lift_card π hπ S (fun a ha =>
    grid_support π (fun x j => φ x + s j) (fun _ _ _ h => hs (add_left_cancel h)) heq a (hp a ha))
  have hcard : (univ.image π).card ≤ (univ.image φ).card := by
    unfold π
    rw [← image_image]
    exact card_image_le
  exact hcount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _)))

end Chowla02

namespace Chowla02

open Finset
open scoped Classical

omit [DecidableEq 𝕂] in
theorem moment_shift_subgroup {F J : Type*} [Field F] [Fintype J]
    (hF : ringChar F = 3) (h : J → F) :
    ∃ H : AddSubgroup F, Nat.card H ≤ (Fintype.card 𝕂)^(Fintype.card J) ∧
      ∀ S : Finset J, (∑ j ∈ S, h j) ∈ H := by
  let : CharP F 3 := ringChar.of_eq hF
  let c : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  let f : (J → ZMod 3) →+ F :=
    { toFun := fun v => ∑ j, c (v j) * h j
      map_zero' := by simp
      map_add' := by
        intro u v
        simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib] }
  refine ⟨f.range, ?_, ?_⟩
  · have hc := Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    rw [Nat.card_eq_fintype_card (α := J → ZMod 3), Fintype.card_fun, ZMod.card] at hc
    exact hc.trans (Nat.pow_le_pow_left (card_min 𝕂) _)
  · intro S
    refine ⟨(fun j => if j ∈ S then 1 else 0), ?_⟩
    change (∑ j, c (if j ∈ S then 1 else 0) * h j) = ∑ j ∈ S, h j
    simp [apply_ite, ite_mul]

end Chowla02

namespace Chowla02

open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

def momentMultiplicity (a : Fin (2 * r) → F) (y : F) : ℕ :=
  (univ.filter fun i => -a i = y).card

noncomputable def momentOddRoots (a : Fin (2 * r) → F) : Finset F :=
  univ.filter fun y => ¬ Even (momentMultiplicity a y)

noncomputable def momentEvenRoots (a : Fin (2 * r) → F) : Finset F :=
  univ.filter fun y => 0 < momentMultiplicity a y ∧ Even (momentMultiplicity a y)

theorem momentOddRoots_empty_iff (a : Fin (2 * r) → F) :
    momentOddRoots a = ∅ ↔ ∀ y : F, Even ((univ.filter fun i => a i = y).card) := by
  constructor
  · intro he y
    have h : Even (momentMultiplicity a (-y)) := by
      by_contra hn
      have hm : -y ∈ momentOddRoots a := mem_filter.mpr ⟨mem_univ _, hn⟩
      rw [he] at hm
      exact (notMem_empty _ hm).elim
    simpa only [momentMultiplicity, neg_inj] using h
  · intro he
    apply eq_empty_of_forall_notMem
    intro y hy
    apply (mem_filter.mp hy).2
    simpa only [momentMultiplicity, neg_eq_iff_eq_neg] using he (-y)

theorem momentMultiplicity_sum (a : Fin (2 * r) → F) :
    ∑ y : F, momentMultiplicity a y = 2 * r := by
  simpa only [momentMultiplicity, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin]
    using sum_fiberwise' (univ : Finset (Fin (2 * r))) (fun i => -a i) (fun _ => (1 : ℕ))

theorem moment_root_cards (a : Fin (2 * r) → F) :
    (momentOddRoots a).card ≤ 2 * r ∧ (momentEvenRoots a).card ≤ r := by
  have count (s : Finset F) (m : ℕ) (hm : ∀ y ∈ s, m ≤ momentMultiplicity a y) :
      s.card * m ≤ 2 * r := by
    calc
      _ = ∑ _y ∈ s, m := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ s, momentMultiplicity a y := sum_le_sum hm
      _ ≤ ∑ y : F, momentMultiplicity a y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = _ := momentMultiplicity_sum a
  have hu := count (momentOddRoots a) 1 (by
    intro y hy
    have h := (mem_filter.mp hy).2
    rw [Nat.even_iff] at h
    omega)
  have he := count (momentEvenRoots a) 2 (by
    intro y hy
    obtain ⟨hp, hh⟩ := (mem_filter.mp hy).2
    rw [Nat.even_iff] at hh
    omega)
  omega

private theorem quad_power_restrict (z : F) (m : ℕ) :
    quadraticChar F (z ^ m) =
      quadraticChar F ((if ¬ Even m then z else 1) *
        (if 0 < m ∧ Even m then z else 1) ^ 2) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases he : Even m
  · rw [ite_eq_right (not_not.mpr he), ite_eq_left (And.intro (Nat.pos_of_ne_zero hm) he), one_mul]
    by_cases hz : z = 0
    · simp [hz, hm]
    have h : m = 2 * (m / 2) := by rw [Nat.even_iff] at he; omega
    rw [h, pow_mul, map_pow, quadraticChar_sq_one' hz, one_pow]
  · rw [ite_eq_left he, ite_eq_right (fun h => he h.2), one_pow, mul_one]
    by_cases hz : z = 0
    · simp [hz, hm]
    have h : m = 2 * (m / 2) + 1 := by rw [Nat.even_iff] at he; omega
    rw [h, pow_succ, pow_mul, map_mul, map_pow, quadraticChar_sq_one' hz, one_pow, one_mul]

theorem moment_char_factor (a : Fin (2 * r) → F) (x : F) :
    quadraticChar F (∏ i, (x + a i)) =
      quadraticChar F ((∏ y ∈ momentOddRoots a, (x - y)) *
        (∏ y ∈ momentEvenRoots a, (x - y)) ^ 2) := by
  have hg : (∏ i, (x + a i)) = ∏ y : F, (x - y) ^ momentMultiplicity a y := by
    simpa only [momentMultiplicity, prod_const, sub_neg_eq_add] using
      (prod_fiberwise' (univ : Finset (Fin (2 * r))) (fun i => -a i) (fun y => x - y)).symm
  rw [hg, momentOddRoots, momentEvenRoots, prod_filter, prod_filter,
    ← prod_pow, ← prod_mul_distrib, map_prod, map_prod]
  exact prod_congr rfl fun y _ => quad_power_restrict (x - y) (momentMultiplicity a y)

theorem moment_local_roots (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (hU : (momentOddRoots a).Nonempty) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      16 * ((momentOddRoots a).card : ℝ) * Real.sqrt (Fintype.card F) +
        (momentEvenRoots a).card := by
  have hsq := TgfqtLongProof.Stepanov.FiniteField.abs_sum_quadraticChar_prod_sub_le
    (by omega : ringChar F ≠ 2) hU
  simp_rw [moment_char_factor a]
  let g (x : F) := ∏ y ∈ momentEvenRoots a, (x - y)
  have hg (x : F) (hx : g x = 0) : x ∈ momentEvenRoots a := by
    obtain ⟨y, hy, he⟩ := prod_eq_zero_iff.mp hx
    exact (sub_eq_zero.mp he).symm ▸ hy
  exact (quad_remove_square (fun x => ∏ y ∈ momentOddRoots a, (x - y))
    g (momentEvenRoots a) hg).trans (add_le_add hsq le_rfl)

theorem moment_local (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (ha : ¬ ∀ y : F, Even ((univ.filter fun i => a i = y).card)) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      33 * (r : ℝ) * Real.sqrt (Fintype.card F) := by
  have hu := nonempty_iff_ne_empty.mpr (mt (momentOddRoots_empty_iff a).mp ha)
  obtain ⟨ho, he⟩ := moment_root_cards a
  have ho' : ((momentOddRoots a).card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast ho
  have he' : ((momentEvenRoots a).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast he
  have hs : 1 ≤ Real.sqrt (Fintype.card F) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fintype.card_pos (α := F)))
  refine (moment_local_roots hF a hu).trans ?_
  calc
    _ ≤ 16 * (2 * (r : ℝ)) * Real.sqrt (Fintype.card F) +
        (r : ℝ) * Real.sqrt (Fintype.card F) :=
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho' (by norm_num))
        (Real.sqrt_nonneg _)) (he'.trans (le_mul_of_one_le_right (Nat.cast_nonneg r) hs)))
    _ = _ := by ring

end Chowla02

namespace Chowla02

open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {ι : Type*} [Fintype ι] {r : ℕ}

omit [Field F] [Fintype F] in

private theorem moment_grid_mult (a : Fin (2 * r) → ι → F)
    (e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι))) (y : F) :
    (univ.filter fun ij : Fin (2 * r) × ι => a ij.1 ij.2 = y).card =
      (univ.filter fun k => a (e.symm k).1 (e.symm k).2 = y).card := by
  calc
    _ = ∑ ij : Fin (2 * r) × ι, if a ij.1 ij.2 = y then (1 : ℕ) else 0 := by simp
    _ = ∑ k, if a (e.symm k).1 (e.symm k).2 = y then (1 : ℕ) else 0 :=
      Fintype.sum_equiv e _ _ fun ij => by simp only [e.symm_apply_apply]
    _ = _ := by simp

private theorem moment_grid_sum (a : Fin (2 * r) → ι → F)
    (e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι))) :
    (∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)) =
      ∑ x : F, (quadraticChar F (∏ k, (x + a (e.symm k).1 (e.symm k).2)) : ℝ) := by
  refine sum_congr rfl fun x _ => ?_
  rw [map_prod, Int.cast_prod, ← Fintype.prod_prod_type'
    (fun i j => (quadraticChar F (x + a i j) : ℝ))]
  exact Fintype.prod_equiv e _ _ fun ij => by simp only [e.symm_apply_apply]

theorem moment_grid (hF : ringChar F = 3) (a : Fin (2 * r) → ι → F)
    (ha : ¬ ∀ y : F, Even ((univ.filter fun ij : Fin (2 * r) × ι => a ij.1 ij.2 = y).card)) :
    |∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)| ≤
      33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card F) := by
  let e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, mul_assoc])
  rw [moment_grid_sum a e, mul_assoc (33 : ℝ) (r : ℝ), ← Nat.cast_mul]
  apply moment_local hF (fun k => a (e.symm k).1 (e.symm k).2)
  intro he
  apply ha
  intro y
  rw [moment_grid_mult a e y]
  exact he y

end Chowla02

namespace Chowla02

open Finset

variable {A : Type*} [Fintype A]

theorem moment_expand_eq {X : Type*} [Fintype X] (f : X → A → ℝ) (p : ℕ) :
    ∑ x : X, |∑ a : A, f x a| ^ (2 * p) =
      ∑ u : Fin (2 * p) → A, ∑ x : X, ∏ i, f x (u i) := by
  simp_rw [pow_abs_two_mul, Fintype.sum_pow]
  rw [Finset.sum_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

theorem moment_crt_factor (f : (i : ι) → X i → ℝ) :
    (∑ x : (i : ι) → X i, ∏ i, f i (x i)) = ∏ i, ∑ y : X i, f i y :=
  (Fintype.prod_sum f).symm

omit [Fintype A] in
theorem moment_crt_term (f : (i : ι) → X i → A → ℝ) {n : ℕ} (u : Fin n → A) :
    (∑ x : (i : ι) → X i, ∏ j, ∏ i, f i (x i) (u j)) =
      ∏ i, ∑ y : X i, ∏ j, f i y (u j) := by
  calc
    _ = ∑ x : (i : ι) → X i, ∏ i, ∏ j, f i (x i) (u j) :=
      sum_congr rfl fun _ _ => Finset.prod_comm
    _ = _ := moment_crt_factor (fun i y => ∏ j, f i y (u j))

theorem moment_crt_eq (f : (i : ι) → X i → A → ℝ) (p : ℕ) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) =
      ∑ u : Fin (2 * p) → A, ∏ i, ∑ y : X i, ∏ j, f i y (u j) := by
  rw [moment_expand_eq (fun x : (i : ι) → X i => fun a => ∏ i, f i (x i) a)]
  exact sum_congr rfl fun u _ => moment_crt_term f u

theorem moment_crt_le (f : (i : ι) → X i → A → ℝ) (p : ℕ) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      ∑ u : Fin (2 * p) → A, ∏ i, |∑ y : X i, ∏ j, f i y (u j)| := by
  rw [moment_crt_eq]
  refine sum_le_sum fun u _ => ?_
  rw [← Finset.abs_prod]
  exact le_abs_self _

theorem moment_crt_exceptional (f : (i : ι) → X i → A → ℝ) (p : ℕ)
    (S : Finset (Fin (2 * p) → A)) (B : ι → ℝ)
    (hf : ∀ i y a, |f i y a| ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hgood : ∀ u : Fin (2 * p) → A, u ∉ S →
      ∀ i, |∑ y : X i, ∏ j, f i y (u j)| ≤ B i) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      (S.card : ℝ) * (∏ i, (Fintype.card (X i) : ℝ)) +
      (Fintype.card A : ℝ) ^ (2 * p) * (∏ i, B i) := by
  classical
  refine (moment_crt_le f p).trans ?_
  rw [← sum_add_sum_compl S]
  apply add_le_add
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u _ =>
      prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _y : X i, (1 : ℝ) := by
        refine sum_le_sum fun y _ => ?_
        rw [Finset.abs_prod]
        exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf i y (u j))
      _ = _ := by simp
  · calc
      _ ≤ ∑ _u ∈ Sᶜ, ∏ i, B i :=
        sum_le_sum fun u hu => prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => hgood u (mem_compl.mp hu) i)
      _ ≤ ∑ _u : Fin (2 * p) → A, ∏ i, B i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          prod_nonneg fun i _ => hB i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]

theorem moment_crt_average [Nonempty A] (f : (i : ι) → X i → A → ℝ) (p : ℕ)
    (S : Finset (Fin (2 * p) → A)) (B : ι → ℝ)
    (hf : ∀ i y a, |f i y a| ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hgood : ∀ u : Fin (2 * p) → A, u ∉ S →
      ∀ i, |∑ y : X i, ∏ j, f i y (u j)| ≤ B i) :
    ∑ x : (i : ι) → X i,
      |(Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      (S.card : ℝ) / (Fintype.card A : ℝ) ^ (2 * p) * (∏ i, (Fintype.card (X i) : ℝ)) +
      ∏ i, B i := by
  have ha : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [abs_mul, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow, ← Finset.mul_sum]
  apply (inv_mul_le_iff₀ (pow_pos ha (2 * p))).mpr
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (pow_pos ha (2 * p)).ne']
  exact moment_crt_exceptional f p S B hf hB hgood

end Chowla02

namespace Chowla02

open Finset

variable {X : Type*} [Fintype X]

end Chowla02

namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {B : ℕ} [Fintype (Polynomial.degreeLT 𝕂 B)] {P : (Polynomial 𝕂)}

omit [CharP 𝕂 3] in
theorem moment_box_fiber_eq (hP : P ≠ 0) (x : Polynomial.degreeLT 𝕂 B) :
    (univ.filter fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P v.val = AdjoinRoot.mk P x.val).card =
      (Fintype.card 𝕂) ^ (B - P.natDegree) := by
  let _ := boxFintype (𝕂 := 𝕂) (B - P.natDegree)
  let S := univ.filter fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P v.val = AdjoinRoot.mk P x.val
  let g : Polynomial.degreeLT 𝕂 (B - P.natDegree) → (Polynomial 𝕂) := fun q => x.val + P * q.val
  have hg : Function.Injective g := by
    intro a b he
    exact Subtype.ext (mul_left_cancel₀ hP (add_left_cancel he))
  have he : S.image (fun v => v.val) = univ.image g := by
    ext u
    constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      have hd : P ∣ v.val - x.val := AdjoinRoot.mk_eq_mk.mp (mem_filter.mp hv).2
      obtain ⟨q, hq⟩ := hd
      have hmem : q ∈ degreeLT 𝕂 (B - P.natDegree) := by
        by_cases hz : q = 0
        · rw [hz]
          exact Submodule.zero_mem _
        have hsub := (degreeLT 𝕂 B).sub_mem v.property x.property
        rw [hq, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hP hz),
          natDegree_mul hP hz] at hsub
        rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hz]
        omega
      refine mem_image.mpr ⟨⟨q, hmem⟩, mem_univ _, ?_⟩
      change x.val + P * q = v.val
      rw [← hq, add_sub_cancel]
    · intro hu
      obtain ⟨q, _, rfl⟩ := mem_image.mp hu
      have hm : P * q.val ∈ degreeLT 𝕂 B := by
        by_cases hz : q.val = 0
        · rw [hz, mul_zero]
          exact Submodule.zero_mem _
        have hqd : q.val.natDegree < B - P.natDegree :=
          (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp q.property)
        rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hP hz),
          natDegree_mul hP hz]
        omega
      let v : Polynomial.degreeLT 𝕂 B := ⟨g q, (degreeLT 𝕂 B).add_mem x.property hm⟩
      refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      change AdjoinRoot.mk P (x.val + P * q.val) = AdjoinRoot.mk P x.val
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hcard := congrArg Finset.card he
  rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ hg,
    card_univ, degreeLT_card_three] at hcard
  exact hcard

omit [CharP 𝕂 3] in
theorem moment_box_fiber_card (B : ℕ) [Fintype (Polynomial.degreeLT 𝕂 B)] (hP : Irreducible P)
    (y : AdjoinRoot P) :
    (univ.filter fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P v.val = y).card ≤
      (Fintype.card 𝕂) ^ (B - P.natDegree) := by
  let S := univ.filter fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P v.val = y
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · change S.card ≤ _
    rw [he, card_empty]
    exact Nat.zero_le _
  have hy : AdjoinRoot.mk P v.val = y := (mem_filter.mp hv).2
  rw [← hy]
  exact (moment_box_fiber_eq hP.ne_zero v).le

omit [CharP 𝕂 3] in
theorem moment_box_image_eq (B : ℕ) [Fintype (Polynomial.degreeLT 𝕂 B)] (hP : P ≠ 0) :
    (univ.image fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P v.val).card = (Fintype.card 𝕂) ^ min B P.natDegree := by
  let f : Polynomial.degreeLT 𝕂 B → AdjoinRoot P := fun v => AdjoinRoot.mk P v.val
  have htotal : (univ.image f).card * (Fintype.card 𝕂) ^ (B - P.natDegree) = (Fintype.card 𝕂) ^ B := by
    calc
      _ = ∑ _y ∈ univ.image f, (Fintype.card 𝕂) ^ (B - P.natDegree) := by rw [sum_const, smul_eq_mul]
      _ = ∑ y ∈ univ.image f, (univ.filter fun v => f v = y).card := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨v, _, rfl⟩ := mem_image.mp hy
        exact (moment_box_fiber_eq hP v).symm
      _ = (univ : Finset (Polynomial.degreeLT 𝕂 B)).card := (card_eq_sum_card_image f univ).symm
      _ = _ := by rw [card_univ, degreeLT_card_three]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (Fintype.card 𝕂) ^ (B - P.natDegree) by positivity)
  rw [← pow_add, show min B P.natDegree + (B - P.natDegree) = B by omega]
  exact htotal

theorem moment_box_image_card (B : ℕ) [Fintype (Polynomial.degreeLT 𝕂 B)] (hP : Irreducible P) :
    (univ.image fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P v.val).card ≤ (Fintype.card 𝕂) ^ min B P.natDegree :=
  (moment_box_image_eq B hP.ne_zero).le

end Chowla02

namespace Chowla02
open Finset
open scoped Classical

variable {I X ι : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  [Fintype ι] [Nonempty ι] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  [∀ i, DecidableEq (F i)]

theorem shifted_moment_bound (r : ℕ) (hF : ∀ i, ringChar (F i) = 3)
    (φ : X → (i : I) → F i) (K : I → ℕ)
    (hφ : ∀ i y, (univ.filter fun x => φ x i = y).card ≤ K i)
    (H : ∀ i, AddSubgroup (F i)) [∀ i, Fintype (H i)]
    (s : ∀ i, ι → F i) (hs : ∀ i, Function.Injective (s i))
    (hm : ∀ i j, s i j ∈ H i) :
    ∑ x : (i : I) → F i,
      |(Fintype.card X : ℝ)⁻¹ * ∑ a : X, ∏ i, ∏ j,
        (quadraticChar (F i) (x i + (φ a i + s i j)) : ℝ)| ^ (2 * r) ≤
      (↑(∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
        (Fintype.card (H i) * K i)^(2*r)) : ℝ) / (Fintype.card X : ℝ)^(2*r) *
        (∏ i, (Fintype.card (F i) : ℝ)) +
      ∏ i, 33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card (F i)) := by
  let T (i : I) := univ.filter fun a : Fin (2*r) → X =>
    ∀ y : F i, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        φ (a ij.1) i + s i ij.2 = y).card)
  let S := univ.biUnion T
  have hc : S.card ≤ ∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
      (Fintype.card (H i) * K i)^(2*r) := by
    refine (card_biUnion_le).trans (sum_le_sum fun i _ => ?_)
    exact grid_paired_card (fun a => φ a i) (hφ i) (H i) (s i) (hs i) (hm i)
      (T i) fun a ha => (mem_filter.mp ha).2
  let f (i : I) (y : F i) (a : X) :=
    ∏ j, (quadraticChar (F i) (y + (φ a i + s i j)) : ℝ)
  let B (i : I) := 33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card (F i))
  have hf (i : I) (y : F i) (a : X) : |f i y a| ≤ 1 := by
    unfold f
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => quad_abs_le_one _
  have hb (i : I) : 0 ≤ B i := by unfold B; positivity
  have hg (u : Fin (2*r) → X) (hu : u ∉ S) (i : I) :
      |∑ y : F i, ∏ j, f i y (u j)| ≤ B i := by
    refine moment_grid (hF i) (fun k l => φ (u k) i + s i l) ?_
    intro he
    exact hu (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  refine (moment_crt_average f r S B hf hb hg).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hc) (by positivity)) (by positivity)

end Chowla02

namespace Chowla02
open Finset
open scoped Classical

theorem paired_budget {Y K H C D A : ℕ} (r : ℕ)
    (ha : Y * K ≤ A) (hd : D * K ≤ A) (hh : H ≤ C) :
    r^(2*r) * Y^r * (H*K)^(2*r) * D^r ≤ (r*C)^(2*r) * A^(2*r) := by
  calc
    _ = (r*H)^(2*r) * ((Y*K)*(D*K))^r := by simp only [mul_pow, pow_mul, pow_two]; ring
    _ ≤ (r*C)^(2*r) * (A*A)^r := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _)
      (Nat.pow_le_pow_left (Nat.mul_le_mul ha hd) _)
    _ = _ := by rw [← sq A, ← pow_mul]

theorem density_sqrt {N A D : ℕ} {Q C : ℝ} (r : ℕ)
    (ha : 0 < A) (hq : 0 ≤ Q) (hd : Q ≤ (D : ℝ)^(2*r))
    (hc : (N : ℝ) * (D : ℝ)^r ≤ C * (A : ℝ)^(2*r)) :
    (N : ℝ) / (A : ℝ)^(2*r) * Q ≤ C * Real.sqrt Q := by
  have hroot : Real.sqrt Q ≤ (D : ℝ)^r := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by rw [← pow_mul, mul_comm r 2]; exact hd⟩
  have h1 : (N : ℝ) / (A : ℝ)^(2*r) * Real.sqrt Q ≤ C := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (A : ℝ)^(2*r))).mpr
    exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans hc
  simpa only [mul_assoc, Real.mul_self_sqrt hq] using
    mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Q)

variable {I X ι : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  [Fintype ι] [Nonempty ι] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  [∀ i, DecidableEq (F i)]

theorem shifted_sqrt_moment (r : ℕ) (hF : ∀ i, ringChar (F i) = 3)
    (φ : X → (i : I) → F i) (K : I → ℕ)
    (hφ : ∀ i y, (univ.filter fun x => φ x i = y).card ≤ K i)
    (H : ∀ i, AddSubgroup (F i)) [∀ i, Fintype (H i)]
    (s : ∀ i, ι → F i) (hs : ∀ i, Function.Injective (s i))
    (hm : ∀ i j, s i j ∈ H i) (C D : ℕ)
    (ha : ∀ i, (univ.image fun a => φ a i).card * K i ≤ Fintype.card X)
    (hd : ∀ i, D * K i ≤ Fintype.card X) (hh : ∀ i, Fintype.card (H i) ≤ C)
    (hq : (∏ i, (Fintype.card (F i) : ℝ)) ≤ (D : ℝ)^(2*r)) :
    ∑ x : (i : I) → F i,
      |(Fintype.card X : ℝ)⁻¹ * ∑ a : X, ∏ i, ∏ j,
        (quadraticChar (F i) (x i + (φ a i + s i j)) : ℝ)| ^ (2 * r) ≤
      ((Fintype.card I : ℝ) * ((r : ℝ)*C)^(2*r) +
        (33 * (r : ℝ) * Fintype.card ι)^Fintype.card I) *
          Real.sqrt (∏ i, (Fintype.card (F i) : ℝ)) := by
  have hc : (∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
          (Fintype.card (H i) * K i)^(2*r)) * D^r ≤
      Fintype.card I * (r*C)^(2*r) * (Fintype.card X)^(2*r) := by
    rw [sum_mul, mul_assoc, ← card_univ (α := I), ← Nat.nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => paired_budget r (ha i) (hd i) (hh i)
  refine (shifted_moment_bound r hF φ K hφ H s hs hm).trans ?_
  rw [add_mul]
  apply add_le_add
  · exact density_sqrt r Fintype.card_pos (by positivity) hq (by exact_mod_cast hc)
  · rw [prod_mul_distrib, prod_const, card_univ, Real.sqrt_prod univ (fun i _ => Nat.cast_nonneg _)]

end Chowla02

namespace Chowla02
open Finset
open scoped Classical

variable {J F : Type} [Fintype J] [DecidableEq J] [AddCommGroup F] [DecidableEq F]
  {X : J → Type} [∀ j, Fintype (X j)]
  (v : ∀ j, X j → F) (D : ℕ)
  (hv : ∀ j y, (univ.filter fun x => v j x = y).card * D ≤ Fintype.card (X j))
include hv

private theorem collisionLeft (S T : Finset J) (i : J) (hi : i ∈ S) (ht : i ∉ T) :
    (univ.filter fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)).card * D ≤
      Fintype.card (∀ j, X j) := by
  let e := Equiv.piSplitAt i X
  let R := (j : {j : J // j ≠ i}) → X j.val
  let P := fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)
  have hslice (b : R) :
      (univ.filter fun z : X i => P (e.symm (z,b))).card * D ≤ Fintype.card (X i) := by
    let g : J → F := fun j => if h : j = i then 0 else v j (b ⟨j,h⟩)
    have hother (U : Finset J) (hu : i ∉ U) (z : X i) :
        (∑ j ∈ U, v j (e.symm (z,b) j)) = ∑ j ∈ U, g j := by
      refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; exact hu hj
      simp [e, Equiv.piSplitAt, g, hji]
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      (hv i ((∑ j ∈ T, g j) - ∑ j ∈ S.erase i, g j))
    intro z hz
    have he := (mem_filter.mp hz).2
    unfold P at he
    rw [← add_sum_erase S _ hi, hother _ (notMem_erase _ _) z, hother T ht z] at he
    refine mem_filter.mpr ⟨mem_univ _, eq_sub_iff_add_eq.mpr ?_⟩
    simpa [e, Equiv.piSplitAt] using he
  have hcount : (univ.filter P).card = ∑ b : R, (univ.filter fun z : X i => P (e.symm (z,b))).card := by
    simp only [card_filter]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  change (univ.filter P).card * D ≤ _
  rw [hcount, sum_mul, Fintype.card_congr e, Fintype.card_prod]
  refine le_trans (sum_le_sum (fun b _ => hslice b)) ?_
  rw [sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm]

theorem moment_collision_card (S T : Finset J) (hne : S ≠ T) :
    (univ.filter fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)).card * D ≤
      Fintype.card (∀ j, X j) := by
  by_cases h : S ⊆ T
  · have ht : ¬ T ⊆ S := fun h' => hne (Subset.antisymm h h')
    obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp ht
    refine le_trans (Nat.mul_le_mul_right D (card_le_card ?_)) (collisionLeft v D hv T S i hi hj)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.symm⟩
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp h
    exact collisionLeft v D hv S T i hi hj

theorem moment_collision_union_card :
    (univ.filter fun x : ∀ j, X j =>
      ¬ Function.Injective (fun S : Finset J => ∑ j ∈ S, v j (x j))).card * D ≤
      4 ^ Fintype.card J * Fintype.card (∀ j, X j) := by
  let L := (univ : Finset (Finset J × Finset J)).filter (fun z => z.1 ≠ z.2)
  let B := fun z : Finset J × Finset J => univ.filter (fun x : ∀ j, X j =>
     (∑ j ∈ z.1, v j (x j)) = ∑ j ∈ z.2, v j (x j))
  have hsub : (univ.filter fun x : ∀ j, X j =>
      ¬ Function.Injective (fun S : Finset J => ∑ j ∈ S, v j (x j))) ⊆ L.biUnion B := by
    intro x hx
    by_contra h
    apply (mem_filter.mp hx).2
    intro S T he
    by_contra hne
    exact h (mem_biUnion.mpr ⟨(S,T), mem_filter.mpr ⟨mem_univ _,hne⟩, mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  refine le_trans (Nat.mul_le_mul_right D ((card_le_card hsub).trans card_biUnion_le)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum fun z hz => moment_collision_card v D hv z.1 z.2 (mem_filter.mp hz).2) ?_
  rw [sum_const, Nat.nsmul_eq_mul]
  apply Nat.mul_le_mul_right
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  exact le_rfl

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {F₁ F₂ M L p P h : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem common_support_dvd (hd : M*F₂ - L*F₁ = h)
    (h₁ : P ∣ W (M*p) F₁) (h₂ : P ∣ W (L*p) F₂) :
    P ∣ W (p*(M*L)) h := by
  rw [witness_det p hd]
  exact dvd_sub (h₂.mul_left _) (h₁.mul_left _)

theorem step_fiber_card (B : ℕ) [Fintype (Polynomial.degreeLT 𝕂 B)] (hi : Irreducible P)
    (S : (Polynomial 𝕂)) (hs : ¬ P ∣ S) (y : AdjoinRoot P) :
    (univ.filter fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P (S*v.val) = y).card *
      (Fintype.card 𝕂)^(min B P.natDegree) ≤ Fintype.card (Polynomial.degreeLT 𝕂 B) := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  have hn : AdjoinRoot.mk P S ≠ 0 := fun hz => hs (AdjoinRoot.mk_eq_zero.mp hz)
  rw [degreeLT_card_three]
  have he : (univ.filter fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P (S*v.val) = y) =
      (univ.filter fun v : Polynomial.degreeLT 𝕂 B => AdjoinRoot.mk P v.val = y / AdjoinRoot.mk P S) := by
    ext v
    rw [mem_filter, mem_filter, map_mul, eq_div_iff hn, mul_comm]
  rw [he]
  apply (Nat.mul_le_mul_right _ (moment_box_fiber_card B hi (y / AdjoinRoot.mk P S))).trans
  rw [← pow_add, show B - P.natDegree + min B P.natDegree = B by omega]

end Chowla02

end PureThree
end
