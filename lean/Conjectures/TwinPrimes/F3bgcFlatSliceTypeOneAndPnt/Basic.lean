import Conjectures.TwinPrimes.F31p1BagshawReciprocalEnergyAndType1Optimality.DivisorAndDuality
import Conjectures.TwinPrimes.FqtPelletDerivativeFiber
import Conjectures.TwinPrimes.F3bgcSl2JacobiReciprocity

/-
SPDX-License-Identifier: Apache-2.0
Cartier coordinates on the flat slice over the field of three elements.
Following Du, Wang and Shen, §§5–6 (2612.02854).
-/

open Polynomial UniqueFactorizationMonoid
open Finset hiding normalize_gcd
open scoped Classical
noncomputable section
namespace FlatThree

abbrev R := Polynomial (ZMod 3)
abbrev Pt := R × R

def V (d : ℕ) : Finset R :=
  @Finset.image (Fin d → ZMod 3) R (Classical.decEq _)
    (fun c => ∑ i : Fin d, C (c i) * X ^ (i : ℕ)) univ

def M (d : ℕ) : Finset R :=
  @Finset.image (Fin d → ZMod 3) R (Classical.decEq _)
    (fun c => X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)) univ

def flat (n : ℕ) : Finset R :=
  @Finset.filter R (fun p => ∀ i : ℕ, i % 3 = 2 → p.coeff i = 0) (Classical.decPred _) (M n)

def size (n : ℕ) := if n % 3 = 0 then 2 * (n / 3) else 2 * (n / 3) + 1
def ok (n : ℕ) : Prop := n % 3 = 0 ∨ n % 3 = 1

def mu (p : R) : ℝ := by
  classical
  exact if ¬p.Monic then 0 else if ¬Squarefree p then 0
    else if (normalizedFactors p).card % 2 = 0 then 1 else -1

def lam (p : R) : ℝ := by
  classical
  exact if ¬p.Monic then 0 else if (normalizedFactors p).card % 2 = 0 then 1 else -1

def wt (t : Bool) (p : R) : ℝ := if t then lam p else mu p

open FqtBezoutUnitsAndProgressionAvgAux

theorem V_eq (k : ℕ) : V k = low k := by
  unfold V low
  congr 1
  exact Subsingleton.elim _ _

theorem M_eq (k : ℕ) : M k = mon k := by
  unfold M mon low
  rw [image_image]
  congr 1
  exact Subsingleton.elim _ _

variable {a b m n d : ℕ} {x y z : R}

theorem vMem : x ∈ V n ↔ x.degree < n := by rw [V_eq, mem_low_iff_degree_lt]
theorem vIff : x ∈ V n ↔ x = 0 ∨ x.natDegree < n := by
  rw [vMem, Conjectures.TwinPrimes.F31p1BagshawAux.degree_lt_iff_zero_or_natDegree_lt]
theorem vCoeff : x ∈ V n ↔ ∀ i ≥ n, x.coeff i = 0 := by rw [V_eq, mem_low_iff]
theorem mMem : x ∈ M n ↔ x.Monic ∧ x.natDegree = n := by rw [M_eq, mem_mon_iff]
theorem vCard (k : ℕ) : (V k).card = 3 ^ k := by rw [V_eq, card_low, ZMod.card]
theorem mCard (k : ℕ) : (M k).card = 3 ^ k := by rw [M_eq, card_mon, ZMod.card]
theorem vZero (k : ℕ) : (0 : R) ∈ V k := vIff.mpr (.inl rfl)
theorem vLe (h : x ∈ V n) : x.natDegree ≤ n := by
  rcases vIff.mp h with h|h
  · rw [h, natDegree_zero]; omega
  · exact h.le

theorem vLt (h : x ∈ V n) (hx : x ≠ 0) : x.natDegree < n := (vIff.mp h).resolve_left hx

theorem vMono (h : x ∈ V m) (hm : m ≤ n) : x ∈ V n :=
  vCoeff.mpr fun i hi => vCoeff.mp h i (hm.trans hi)
theorem vAdd (hx : x ∈ V n) (hy : y ∈ V n) : x+y ∈ V n :=
  vMem.mpr (degree_add_le _ _ |>.trans_lt (max_lt (vMem.mp hx) (vMem.mp hy)))
theorem vSub (hx : x ∈ V n) (hy : y ∈ V n) : x-y ∈ V n :=
  vMem.mpr (degree_sub_le _ _ |>.trans_lt (max_lt (vMem.mp hx) (vMem.mp hy)))
theorem vMul (hx : x.natDegree ≤ m) (hy : y ∈ V n) (hd : m+n ≤ d) : x*y ∈ V d := by
  rcases vIff.mp hy with h|h
  · rw [h, mul_zero]; exact vZero _
  exact vIff.mpr (.inr (natDegree_mul_le.trans_lt (by omega)))
theorem vOfLe (hx : x.natDegree ≤ m) : x ∈ V (m+1) := vIff.mpr (.inr (by omega))

theorem vMod (hx : x.Monic) (y : R) : y % x ∈ V x.natDegree := by
  rw [V_eq]
  exact mod_mem_low hx y

theorem mCoeff : x ∈ M n ↔ x.coeff n = 1 ∧ ∀ i > n, x.coeff i = 0 := by
  rw [mMem, ← natDegree_le_iff_coeff_eq_zero]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.coeff_natDegree, le_rfl⟩
  · rintro ⟨h, hd⟩
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd h,
      natDegree_eq_of_le_of_coeff_ne_zero hd (h ▸ one_ne_zero)⟩

theorem mAdd (hx : x ∈ M n) (hy : y ∈ V n) : x + y ∈ M n := by
  rw [mCoeff] at hx ⊢
  rw [vCoeff] at hy
  exact ⟨by rw [coeff_add, hx.1, hy n le_rfl, add_zero],
    fun i hi => by rw [coeff_add, hx.2 i hi, hy i hi.le, add_zero]⟩

theorem mSub (hx : x ∈ M n) (hy : y ∈ M n) : x-y ∈ V n := by
  rw [mCoeff] at hx hy
  rw [vCoeff]
  intro i hi
  rcases hi.eq_or_lt with rfl | hl
  · rw [coeff_sub, hx.1, hy.1, sub_self]
  · rw [coeff_sub, hx.2 i hl, hy.2 i hl, sub_self]

def G (p : Pt) : R := p.1 ^ 3 + X * p.2 ^ 3

def box (n : ℕ) : Finset Pt :=
  if n % 3 = 0 then M (n/3) ×ˢ V (n/3) else V (n/3+1) ×ˢ M (n/3)

def scale (b : R) (p : Pt) : Pt := (b*p.1,b*p.2)
def area (p q : Pt) : R := p.1*q.2 - p.2*q.1
def height (p : Pt) : ℕ := max p.1.natDegree p.2.natDegree

theorem G_add (p q : Pt) : G (p+q) = G p + G q := by
  change (p.1 + q.1)^3 + X * (p.2 + q.2)^3 = _
  rw [add_pow_char _ _ 3, add_pow_char _ _ 3]
  unfold G
  ring

theorem G_sub (p q : Pt) : G (p-q) = G p - G q := by
  change (p.1 - q.1)^3 + X * (p.2 - q.2)^3 = _
  rw [sub_pow_char, sub_pow_char]
  unfold G
  ring

theorem G_scale (b : R) (p : Pt) : G (scale b p) = b^3 * G p := by
  simp only [G, scale]; ring

theorem G_zero : G 0 = 0 := by simp [G]

theorem cube_coeff (x : R) (i : ℕ) : (x^3).coeff i = if 3 ∣ i then x.coeff (i/3) else 0 := by
  rw [← map_frobenius_expand 3, coeff_map, coeff_expand (by decide : 0 < 3)]
  exact (show ∀ u : ZMod 3, frobenius (ZMod 3) 3 u = u from by decide) _

theorem G_x (p : Pt) (i : ℕ) : (G p).coeff (i*3) = p.1.coeff i := by
  rw [G, coeff_add, cube_coeff, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (by decide : 0 < 3)]
  rcases i with _|i
  · rw [zero_mul, coeff_X_mul_zero, add_zero]
  · rw [show (i+1)*3 = i*3+2+1 by omega, coeff_X_mul, cube_coeff, ite_eq_right (by omega), add_zero]

theorem G_y (p : Pt) (i : ℕ) : (G p).coeff (i*3+1) = p.2.coeff i := by
  rw [G, coeff_add, coeff_X_mul, cube_coeff, ite_eq_right (by omega), zero_add, cube_coeff,
    ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (by decide : 0 < 3)]

theorem G_flat (p : Pt) (i : ℕ) (hi : i % 3 = 2) : (G p).coeff i = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  rw [G, coeff_add, coeff_X_mul, cube_coeff, ite_eq_right (by omega), cube_coeff, ite_eq_right (by omega), add_zero]

theorem p_ext {p q : R} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  ext i
  exact h i

theorem G_inj : Function.Injective G := by
  intro p q h
  exact Prod.ext (p_ext fun i => by rw [← G_x p, h, G_x])
    (p_ext fun i => by rw [← G_y p, h, G_y])

theorem G_ne {p : Pt} (h : p ≠ 0) : G p ≠ 0 :=
  fun e => h (G_inj (e.trans G_zero.symm))

theorem exists_G {f : R} (h : ∀ i : ℕ, i % 3 = 2 → f.coeff i = 0) : ∃ p : Pt, G p = f := by
  let p : Pt := (contract 3 f, contract 3 (divX f))
  refine ⟨p, p_ext fun i => ?_⟩
  rcases (show i = i/3*3 ∨ i = i/3*3+1 ∨ i % 3 = 2 by omega) with e|e|e
  · generalize i/3 = j at e
    rw [e, G_x, show p.1 = contract 3 f from rfl, coeff_contract (by decide : 3 ≠ 0)]
  · generalize i/3 = j at e
    rw [e, G_y, show p.2 = contract 3 (divX f) from rfl, coeff_contract (by decide : 3 ≠ 0), coeff_divX]
  · rw [G_flat p _ e, h _ e]

theorem G_box {p : Pt} (hn : ok n) : G p ∈ M n ↔ p ∈ box n := by
  unfold box
  rw [mCoeff]
  unfold ok at hn
  rcases hn with hn | hn
  · rw [ite_eq_left hn, mem_product, mCoeff, vCoeff]
    have he : n/3*3 = n := by omega
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨⟨by rw [← G_x p, he, h], fun i hi => by rw [← G_x p, h' _ (by omega)]⟩,
        fun i hi => by rw [← G_y p, h' _ (by omega)]⟩
    · rintro ⟨⟨h,hx⟩,hy⟩
      refine ⟨by rw [← he, G_x, h], fun i hi => ?_⟩
      rcases (show i = i/3*3 ∨ i = i/3*3+1 ∨ i % 3 = 2 by omega) with e|e|e
      · exact e.symm ▸ (G_x p (i/3)).trans (hx _ (by omega))
      · exact e.symm ▸ (G_y p (i/3)).trans (hy _ (by omega))
      · exact G_flat _ _ e
  · rw [ite_eq_right (by omega), mem_product, vCoeff, mCoeff]
    have he : n/3*3+1 = n := by omega
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨fun i hi => by rw [← G_x p, h' _ (by omega)],
        ⟨by rw [← G_y p, he, h], fun i hi => by rw [← G_y p, h' _ (by omega)]⟩⟩
    · rintro ⟨hx,h,hy⟩
      refine ⟨by rw [← he, G_y, h], fun i hi => ?_⟩
      rcases (show i = i/3*3 ∨ i = i/3*3+1 ∨ i % 3 = 2 by omega) with e|e|e
      · exact e.symm ▸ (G_x p (i/3)).trans (hx _ (by omega))
      · exact e.symm ▸ (G_y p (i/3)).trans (hy _ (by omega))
      · exact G_flat _ _ e

theorem flat_eq (hn : ok n) : flat n = (box n).image G := by
  ext f
  rw [flat, mem_filter, mem_image]
  constructor
  · rintro ⟨hf,h⟩
    obtain ⟨p,rfl⟩ := exists_G h
    exact ⟨p,(G_box hn).mp hf,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(G_box hn).mpr hp,G_flat _⟩

theorem box_card (n : ℕ) : (box n).card = 3 ^ size n := by
  unfold box size
  split <;> rw [card_product, mCard, vCard, ← pow_add] <;> congr 1 <;> omega

theorem flat_card (hn : ok n) : (flat n).card = 3 ^ size n := by
  rw [flat_eq hn, card_image_of_injective _ G_inj, box_card]


theorem size_low (n : ℕ) : 2 * (n/3) ≤ size n := by unfold size; split <;> omega
theorem size_high (n : ℕ) : size n ≤ 2 * (n/3) + 1 := by unfold size; split <;> omega

def sq (m : ℕ) : Finset Pt := V m ×ˢ V m

theorem sq_card (m : ℕ) : (sq m).card = 3 ^ (2*m) := by
  rw [sq, card_product, vCard, ← pow_add, two_mul]

theorem htL (p : Pt) : p.1.natDegree ≤ height p := le_max_left _ _
theorem htR (p : Pt) : p.2.natDegree ≤ height p := le_max_right _ _

variable {p q t : Pt}

theorem sq_iff : p ∈ sq m ↔ p = 0 ∨ height p < m := by
  rw [sq, mem_product, vIff, vIff, height, max_lt_iff]
  constructor
  · rintro ⟨h,k⟩
    by_cases hm : m = 0
    · subst m
      exact .inl (Prod.ext (h.resolve_right (Nat.not_lt_zero _)) (k.resolve_right (Nat.not_lt_zero _)))
    right
    constructor
    · rcases h with h|h
      · rw [h,natDegree_zero]; omega
      exact h
    · rcases k with k|k
      · rw [k,natDegree_zero]; omega
      exact k
  · rintro (rfl|⟨h,k⟩)
    · exact ⟨.inl rfl,.inl rfl⟩
    exact ⟨.inr h,.inr k⟩

theorem sq_le (hp : p ∈ sq m) : height p ≤ m := by
  rcases sq_iff.mp hp with h|h
  · simp [h, height]
  · exact h.le

theorem sq_mono (hp : p ∈ sq m) (h : m ≤ n) : p ∈ sq n :=
  sq_iff.mpr ((sq_iff.mp hp).imp_right fun e => e.trans_le h)
theorem sq_add (hp : p ∈ sq m) (hq : q ∈ sq m) : p+q ∈ sq m :=
  mem_product.mpr ⟨vAdd (mem_product.mp hp).1 (mem_product.mp hq).1,
    vAdd (mem_product.mp hp).2 (mem_product.mp hq).2⟩
theorem sq_sub (hp : p ∈ sq m) (hq : q ∈ sq m) : p-q ∈ sq m :=
  mem_product.mpr ⟨vSub (mem_product.mp hp).1 (mem_product.mp hq).1,
    vSub (mem_product.mp hp).2 (mem_product.mp hq).2⟩

theorem sq_scale (hx : x ∈ V m) (hd : height p + m ≤ n) : scale x p ∈ sq n := by
  refine mem_product.mpr ⟨?_,?_⟩
  · change x * p.1 ∈ V n
    rw [mul_comm]
    exact vMul (htL p) hx hd
  · change x * p.2 ∈ V n
    rw [mul_comm]
    exact vMul (htR p) hx hd

theorem box_ht (hp : p ∈ box n) : height p ≤ n/3 := by
  unfold box at hp
  split at hp
  · obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact max_le (mMem.mp hx).2.le (vLe hy)
  · obtain ⟨hx,hy⟩ := mem_product.mp hp
    refine max_le ?_ (mMem.mp hy).2.le
    rcases vIff.mp hx with h|h
    · rw [h,natDegree_zero]; omega
    · omega

theorem box_sq (hp : p ∈ box n) : p ∈ sq (n/3+1) := sq_iff.mpr (.inr (Nat.lt_succ_of_le (box_ht hp)))

theorem box_add (hp : p ∈ box n) (hq : q ∈ sq (n/3)) : p+q ∈ box n := by
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  unfold box at hp ⊢
  split at hp <;> rename_i h
  · rw [ite_eq_left h]
    exact mem_product.mpr ⟨mAdd (mem_product.mp hp).1 hx,vAdd (mem_product.mp hp).2 hy⟩
  · rw [ite_eq_right h]
    exact mem_product.mpr ⟨vAdd (mem_product.mp hp).1 (vMono hx (by omega)),
      mAdd (mem_product.mp hp).2 hy⟩

theorem area_degree (p q : Pt) : (area p q).natDegree ≤ height p + height q :=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le_of_le (htL p) (htR q))
    (natDegree_mul_le_of_le (htR p) (htL q)))

theorem G_degree (p : Pt) : (G p).natDegree ≤ 3 * height p + 1 := by
  refine natDegree_add_le _ _ |>.trans (max_le ?_ (natDegree_mul_le.trans ?_))
  · rw [natDegree_pow]
    have := htL p
    omega
  · rw [natDegree_X, natDegree_pow]
    have := htR p
    omega

theorem height_scale (hx : x ≠ 0) (hp : p ≠ 0) :
    height (scale x p) = x.natDegree + height p := by
  change max (x*p.1).natDegree (x*p.2).natDegree = x.natDegree + max p.1.natDegree p.2.natDegree
  by_cases h : p.1 = 0
  · have h' : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
    rw [h, mul_zero, natDegree_zero, natDegree_mul hx h']; omega
  by_cases h' : p.2 = 0
  · rw [h', mul_zero, natDegree_zero, natDegree_mul hx h]; omega
  rw [natDegree_mul hx h, natDegree_mul hx h']; omega

theorem area_add (p q t : Pt) : area p (q+t) = area p q + area p t := by
  simp only [area, Prod.fst_add, Prod.snd_add]; ring

theorem area_sub (p q t : Pt) : area p (q-t) = area p q - area p t := by
  simp only [area, Prod.fst_sub, Prod.snd_sub]; ring

theorem area_scale (p q : Pt) (x : R) : area p (scale x q) = x * area p q := by
  simp only [area, scale]; ring

theorem area_sc (p q : Pt) (x : R) : area (scale x p) q = x * area p q := by
  simp only [area, scale]; ring

theorem area_self (p : Pt) : area p p = 0 := sub_eq_zero.mpr (mul_comm _ _)

theorem area_dvd_cube {d : R} (hp : d ∣ G p) (hq : d ∣ G q) : d ∣ area p q ^ 3 := by
  have e : area p q ^ 3 = G p * q.2^3 - p.2^3 * G q := by
    rw [area, sub_pow_char, mul_pow, mul_pow]; unfold G; ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hq _)

theorem scale_mul (x y : R) (p : Pt) : scale x (scale y p) = scale (x*y) p := by
  simp only [scale, mul_assoc]

theorem scale_zero (p : Pt) : scale 0 p = 0 := by simp [scale]
theorem scale_one (p : Pt) : scale 1 p = p := by simp [scale]
theorem scale_add (x y : R) (p : Pt) : scale (x+y) p = scale x p + scale y p := by
  ext <;> simp [scale,add_mul]
theorem scale_sub (x y : R) (p : Pt) : scale (x-y) p = scale x p - scale y p := by
  ext <;> simp [scale,sub_mul]

theorem area_expand (h : area p t = 1) (q : Pt) :
    scale (area q t) p + scale (area p q) t = q := by
  unfold area at h
  apply Prod.ext
  · simp only [Prod.fst_add, scale, area]
    linear_combination q.1 * h
  · simp only [Prod.snd_add, scale, area]
    linear_combination q.2 * h

theorem coord_shift (h : area p t = 1) (q : Pt) (x : R) :
    area (q + scale x p) t = area q t + x := by
  simp only [area, scale, Prod.fst_add, Prod.snd_add] at *
  linear_combination x * h

theorem area_basis {p : Pt} (hp : IsCoprime p.1 p.2) : ∃ t, area p t = 1 := by
  obtain ⟨u,v,huv⟩ := hp
  exact ⟨(-v,u), by simp only [area]; linear_combination huv⟩

theorem isprim (h : area p t = 1) : IsCoprime p.1 p.2 :=
  ⟨t.2,-t.1,by unfold area at h; linear_combination h⟩

theorem basis_ne (h : area p t = 1) : p ≠ 0 := by
  rintro rfl
  simp [area] at h

abbrev common (p : Pt) : R := GCDMonoid.gcd p.1 p.2

theorem common_ne (hp : p ≠ 0) : common p ≠ 0 := by
  by_cases h : p.1 = 0
  · exact gcd_ne_zero_of_right (fun he => hp (Prod.ext h he))
  exact gcd_ne_zero_of_left h

theorem common_mon (hp : p ≠ 0) : (common p).Monic := by
  have h := monic_normalize (common_ne hp)
  rwa [common, normalize_gcd] at h

theorem primitive (hp : p ≠ 0) : ∃ u t : Pt, area u t = 1 ∧ p = scale (common p) u := by
  have hg := common_ne hp
  let u : Pt := (p.1 / common p, p.2 / common p)
  obtain ⟨t,ht⟩ := area_basis (p := u) (isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg)
  exact ⟨u,t,ht,Prod.ext (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)).symm
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)).symm⟩

theorem deriv_cube (x : R) : derivative (x^3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]

theorem deriv_G (p : Pt) : derivative (G p) = p.2^3 := by
  rw [G, derivative_add, derivative_mul, deriv_cube, deriv_cube, derivative_X, zero_add,
    one_mul, mul_zero, add_zero]

theorem G_sf (p : Pt) : Squarefree (G p) ↔ IsCoprime p.1 p.2 := by
  rw [← PerfectField.separable_iff_squarefree, separable_def, deriv_G]
  constructor
  · intro h
    have h' := h.add_mul_right_left (-X)
    rw [show G p + -X * p.2^3 = p.1^3 by unfold G; ring,
      IsCoprime.pow_left_iff (by decide), IsCoprime.pow_right_iff (by decide)] at h'
    exact h'
  · intro h
    exact (h.pow_left.pow_right).add_mul_right_left X

theorem sf_sq_dvd {a b s : R} (ha : Squarefree a) (h : s^2 ∣ a*b) : s ∣ b := by
  obtain ⟨c,hc⟩ := h
  have hd : a ∣ s*c := ha.isRadical 2 _ ⟨b*c, by rw [← mul_assoc, hc]; ring⟩
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,mul_left_cancel₀ ha.ne_zero ?_⟩
  rw [hc]
  linear_combination s * hu

theorem sf_pow_dvd {s x y : R} (hs : Squarefree s) (h : s ∣ x^3*y) : s ∣ x*y := by
  apply hs.isRadical 3
  rw [mul_pow, show y^3 = y*y^2 by ring, ← mul_assoc]
  exact dvd_mul_of_dvd_left h _

theorem eq_mod_iff {d : R} : x % d = y % d ↔ d ∣ x-y := by
  rw [← EuclideanDomain.mod_eq_zero, Polynomial.sub_mod, sub_eq_zero]

theorem sub_mod_dvd (x d : R) : d ∣ x - x % d := by
  exact ⟨x/d, by rw [sub_eq_iff_eq_add, EuclideanDomain.div_add_mod]⟩

theorem sub_smol {d : R} (h : d ∣ x-y) (hx : x ∈ V d.natDegree)
    (hy : y ∈ V d.natDegree) : x = y := by
  by_contra he
  have e := sub_ne_zero.mpr he
  exact (vLt (vSub hx hy) e).not_ge (natDegree_le_of_dvd h e)

end FlatThree
