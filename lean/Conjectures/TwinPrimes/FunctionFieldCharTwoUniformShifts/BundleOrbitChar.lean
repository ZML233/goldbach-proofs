import Conjectures.Goldbach.TgfqtShort.Counting
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBBerlekamp
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarMDS
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleShortDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarHelpers

/- OrbitChar -/
section
/-!
Bare additive character and orthogonality over the Frobenius fixed spaces.
This uses the descent pairing from TgfqtShort.Counting in Goldbach Proofs
(Apache-2.0) and the characteristic-two trace from SignBBerlekamp.
-/

noncomputable section
namespace TgfqtShortProof.Toric.Gale

open Finset Dwork Descent ChowlaAndTwinPrimeOverFqT
open scoped Classical

variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {σ : Equiv.Perm Y} {τ : Equiv.Perm Z}
variable {d : ℕ} [NeZero d] (ι : ℂ_[2] ≃+* ℂ)

theorem charAt_psi {x : Bar 2} (hx : x ^ (2^d) = x) :
    charAt ι d x = (psi2 d x : ℂ) := by
  have hθ : ι (dworkTheta 2 1) = -1 := by
    rw [← map_one ι,← map_neg]
    exact congrArg ι ((sq_eq_one_iff.mp (dworkTheta_one_pow_p (p:=2))).resolve_left
      dworkTheta_one_ne_one)
  have hmem := (fixed_std (NeZero.pos d)).mpr hx
  let y : Toric.Ext 2 d 1 := ⟨x,hmem⟩
  have htr : algebraMap (ZMod 2) (Bar 2) (fqTrace 2 d 1 y) = trace2 d x := by
    rw [algebraMap_fqTrace,max_eq_right (NeZero.pos d),max_self,mul_one]
    rfl
  rw [charAt,dite_eq_left hmem,phaseChar,canonicalAddChar_apply,map_pow,hθ,psi2,← htr]
  change (-1:ℂ) ^ (fqTrace 2 d 1 y).val = _
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (fqTrace 2 d 1 y) with h|h <;>
    simp [h,ZMod.val_one_eq_one_mod]

theorem charAt_add {x y : Bar 2} (hx : x ^ (2^d) = x) (hy : y ^ (2^d) = y) :
    charAt ι d (x+y) = charAt ι d x * charAt ι d y := by
  rw [charAt_psi ι (show (x+y)^(2^d)=x+y by rw [add_pow_two_pow,hx,hy]),
    charAt_psi ι hx,charAt_psi ι hy,psi2_add d x y hx hy,Int.cast_mul]

theorem phase_sq (x : Toric.Ext 2 d 1) :
    Spin.castPhase ι d 1 (x^2) = Spin.castPhase ι d 1 x := by
  rw [← charAt_val,← charAt_val,charAt_psi ι ((fixed_std (NeZero.pos d)).mp (x^2).property),
    charAt_psi ι ((fixed_std (NeZero.pos d)).mp x.property)]
  exact congrArg (Int.cast : ℤ → ℂ) (psi2_sq d x.val ((fixed_std (NeZero.pos d)).mp x.property))

/-- The quadratic Artin–Schreier sum forces the homogenizing coordinate to one. -/
theorem scalar_cut (t : (Toric.Ext 2 d 1)ˣ) :
    (∑ a : Toric.Ext 2 d 1, Spin.castPhase ι d 1 ((a^2+a)/t.val)) =
      if t = 1 then ((2^d:ℕ):ℂ) else 0 := by
  by_cases ht : t = 1
  · subst t
    simp only [Units.val_one,div_one,AddChar.map_add_eq_mul,phase_sq,ite_true]
    simp only [← AddChar.map_add_eq_mul,CharTwo.add_self_eq_zero,AddChar.map_zero_eq_one,
      sum_const,card_univ,std_card 2 (NeZero.pos d),nsmul_eq_mul,mul_one]
  have hc : t.val + 1 ≠ 0 := fun h => ht (Units.ext (CharTwo.add_eq_zero.mp h))
  let f (a : Toric.Ext 2 d 1) := (t.val + 1) * (a/t.val)^2
  have hfinj : Function.Injective f := fun a b h =>
    (div_left_inj₀ t.ne_zero).mp (frobenius_inj (Toric.Ext 2 d 1) 2 (mul_left_cancel₀ hc h))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have he (a : Toric.Ext 2 d 1) :
      Spin.castPhase ι d 1 ((a^2+a)/t.val) = Spin.castPhase ι d 1 (e a) := by
    change _ = Spin.castPhase ι d 1 ((t.val + 1) * (a/t.val)^2)
    rw [show (t.val + 1) * (a/t.val)^2 = a^2/t.val + (a/t.val)^2 by field_simp,add_div,
      AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,phase_sq]
  rw [ite_eq_right ht,← AddChar.sum_eq_zero_of_ne_one (Spin.nontriv ι d 1)]
  exact (sum_congr rfl fun a _ => he a).trans (Equiv.sum_comp e _)

def dualChar {x : Z → Bar 2} (hx : invariant τ (2^d) x) : AddChar (V τ 2 d) ℂ where
  toFun z := charAt ι d (Descent.value x z.val)
  map_zero_eq_one' := by simp [Descent.value,Table.at_zero]
  map_add_eq_mul' z w := by
    have hadd : Descent.value x (z+w).val = Descent.value x z.val + Descent.value x w.val := by
      simp [Descent.value,add_mul,sum_add_distrib]
    rw [hadd,charAt_add ι (value_fixed τ hx z.property) (value_fixed τ hx w.property)]

theorem dual_sum {x : Z → Bar 2} (hx : invariant τ (2^d) x) :
    (∑ z : V τ 2 d, charAt ι d (Descent.value x z.val)) =
      if ∀ j, x j = 0 then ((2^d:ℕ):ℂ)^Fintype.card Z else 0 := by
  split
  · next h =>
    simp only [Descent.value,h,mul_zero,sum_const_zero,Table.at_zero,
      sum_const,card_univ,card_V,nsmul_eq_mul,mul_one,Nat.cast_pow]
  next h =>
    change (∑ z, dualChar ι hx z) = 0
    apply AddChar.sum_eq_zero_of_ne_one
    intro he
    apply Spin.nontriv ι d 1
    apply AddChar.ext
    intro a
    obtain ⟨z,hz⟩ := value_onto τ (NeZero.pos d) hx (not_forall.mp h) a
    have hh := DFunLike.congr_fun he z
    rw [one_apply] at hh ⊢
    change charAt ι d (Descent.value x z.val) = 1 at hh
    rwa [hz,charAt_val] at hh

end TgfqtShortProof.Toric.Gale
end
end

/- OrbitDefs -/
section
/-!
The two intermediate character sums, before and after expressing a slice
of the Vandermonde arrangement as the solutions of linear equations.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole

open Finset TgfqtShortProof.Toric
open scoped Classical

def SimpleMoment (D d : ℕ) {J : Type} [Fintype J] (β u γ : J → Bar 2) : ℤ :=
  ∑ x ∈ univ.filter (fun x : Fin D → Ext 2 d 1 =>
      ∀ j, (∑ i : Fin D, (x i).val * β j ^ (i : ℕ)) + u j ≠ 0),
    psi2 d (∑ j, γ j / ((∑ i : Fin D, (x i).val * β j ^ (i : ℕ)) + u j))

def SimpleWeak : Prop :=
  ∀ D K : ℕ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d] {J : Type} [Fintype J], Fintype.card J ≤ K →
    ∀ (β u γ : J → Bar 2) (σ : Equiv.Perm J),
      (∀ j, β (σ j) = β j ^ (2 ^ d) ∧ u (σ j) = u j ^ (2 ^ d) ∧ γ (σ j) = γ j ^ (2 ^ d)) →
      Function.Injective (fun j => (β j,u j)) → (∀ j, γ j ≠ 0) →
      D ≤ (univ.image β).card →
      (∀ x : Fin D → Bar 2,
        ((univ.filter fun j => (∑ i : Fin D, x i * β j ^ (i : ℕ)) + u j = 0).image β).card ≤ D) →
      |(SimpleMoment D d β u γ : ℝ)| ≤ C * Real.sqrt ((2^d:ℕ):ℝ)^D

end ChowlaAndTwinPrimeOverFqT.Pole
end

noncomputable section
namespace TgfqtShortProof.Toric.Gale

open Finset Dwork Descent ChowlaAndTwinPrimeOverFqT
open scoped Classical

variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {σ : Equiv.Perm Y} {τ : Equiv.Perm Z}
variable {d : ℕ} [NeZero d] (ι : ℂ_[2] ≃+* ℂ)

def slicedSum (σ : Equiv.Perm Y) (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2)
    (d : ℕ) [NeZero d] : ℤ :=
  ∑ y ∈ univ.filter (fun y : V σ 2 d =>
    (∀ i, g i ≠ 0 → y.val i ≠ 0) ∧ ∀ j, b j + ∑ i, A j i * y.val i = 0),
    psi2 d (∑ i, g i / y.val i)

def sliceCost (m n : ℕ) : ℕ := 2^n * (2^m * (2 * cost m n))

def Sliced : Prop :=
  ∀ {Y Z : Type} [Fintype Y] [Fintype Z]
    (σ : Equiv.Perm Y) (τ : Equiv.Perm Z)
    (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2) (c : Bar 2)
    (d : ℕ) [NeZero d],
    (∀ j i, A (τ j) (σ i) = A j i ^ (2^d)) →
    (∀ j, b (τ j) = b j ^ (2^d)) →
    (∀ i, g (σ i) = g i ^ (2^d)) →
    c ^ (2^d) = c →
    (∀ j, b j ≠ 0) → c ≠ 0 → Clean A b → Avoid A b g c →
    (∃ u : {i : Y // g i = 0} → Z, Function.Injective u ∧ ∀ i, A (u i) i.val ≠ 0) →
    |(slicedSum σ A b g d : ℝ)| ≤ (sliceCost (Fintype.card Y) (Fintype.card Z) : ℝ) *
      Real.sqrt ((2^d : ℕ) : ℝ) ^ (Fintype.card Y - Fintype.card Z)

end TgfqtShortProof.Toric.Gale
end
end

/- OrbitForcedDefs -/
section
/-!
Auxiliary affine slice with prescribed vanishing in the inactive part of a pole arrangement.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole

open Finset TgfqtShortProof.Toric
open scoped Classical

def ForcedMoment (D d : ℕ) {J S : Type} [Fintype J] (β u γ : J → Bar 2) (β' u' : S → Bar 2) : ℤ :=
  ∑ x ∈ univ.filter (fun x : Fin D → Ext 2 d 1 =>
      (∀ j, (∑ i : Fin D, (x i).val * β j ^ (i : ℕ)) + u j ≠ 0) ∧
      (∀ j, (∑ i : Fin D, (x i).val * β' j ^ (i : ℕ)) + u' j = 0)),
    psi2 d (∑ j, γ j / ((∑ i : Fin D, (x i).val * β j ^ (i : ℕ)) + u j))

def ForcedWeak : Prop :=
  ∀ D K : ℕ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d] {J S : Type} [Fintype J] [Fintype S], Fintype.card J ≤ K →
    ∀ (β u γ : J → Bar 2) (β' u' : S → Bar 2) (σ : Equiv.Perm J) (τ : Equiv.Perm S),
      (∀ j, β (σ j) = β j ^ (2 ^ d) ∧ u (σ j) = u j ^ (2 ^ d) ∧ γ (σ j) = γ j ^ (2 ^ d)) →
      (∀ j, β' (τ j) = β' j ^ (2 ^ d) ∧ u' (τ j) = u' j ^ (2 ^ d)) →
      Function.Injective (fun j => (β j,u j)) → Function.Injective β' →
      (∀ j k, (β j,u j) ≠ (β' k,u' k)) → (∀ j, γ j ≠ 0) →
      D ≤ (univ.image β).card →
      (∀ x : Fin D → Bar 2,
        (((univ.filter fun j => (∑ i : Fin D, x i * β j ^ (i : ℕ)) + u j = 0).image β) ∪
        ((univ.filter fun j => (∑ i : Fin D, x i * β' j ^ (i : ℕ)) + u' j = 0).image β')).card ≤ D) →
      (∃ x : Fin D → Ext 2 d 1, ∀ j, (∑ i : Fin D, (x i).val * β' j ^ (i : ℕ)) + u' j = 0) →
      |(ForcedMoment D d β u γ β' u' : ℝ)| ≤ C * Real.sqrt ((2^d:ℕ):ℝ)^D

end ChowlaAndTwinPrimeOverFqT.Pole
end
end

/- OrbitFourier -/
section
/-!
Sum the two auxiliary variables and then use additive orthogonality on the
twisted equation space. This gives an exact formula for the desired slice.
-/

noncomputable section
namespace TgfqtShortProof.Toric.Gale

open Finset Dwork Descent ChowlaAndTwinPrimeOverFqT
open scoped Classical

variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {σ : Equiv.Perm Y} {τ : Equiv.Perm Z}
variable {d : ℕ} [NeZero d] (ι : ℂ_[2] ≃+* ℂ)

variable (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2) (c : Bar 2)
variable (hA : ∀ j i, A (τ j) (σ i) = A j i ^ (2^d))
variable (hb : ∀ j, b (τ j) = b j ^ (2^d)) (hg : ∀ i, g (σ i) = g i ^ (2^d))
variable (hc : c ^ (2^d) = c)

def linear (y : Y → Bar 2) (t : Bar 2) (j : Z) :=
  b j * t + ∑ i, A j i * y i

omit [Fintype Z] in
theorem linear_one (y : Y → Bar 2) : linear A b y 1 = fun j => b j + ∑ i, A j i * y i := by
  funext j
  rw [linear,mul_one]

def rat (y : Y → Bar 2) := ∑ i, g i / y i

def kernel (d : ℕ) (y : Y → Bar 2) (z : Z → Bar 2) : ℂ :=
  ∑ t : (Toric.Ext 2 d 1)ˣ, ∑ a : Toric.Ext 2 d 1,
    charAt ι d (rat g y + Descent.value (linear A b y t.val.val) z +
      (c + (a.val ^ 2 + a.val)) / t.val.val)

def good (y : Y → Bar 2) := ∀ i, g i ≠ 0 → y i ≠ 0

def raw (σ : Equiv.Perm Y) (τ : Equiv.Perm Z) (d : ℕ) [NeZero d] :=
  ∑ z : V τ 2 d, ∑ y ∈ univ.filter (fun y : V σ 2 d => good g y.val),
    kernel ι A b g c d y.val z.val

omit [Fintype Z] in
include hA hb in
theorem linear_fixed (y : V σ 2 d) (t : Toric.Ext 2 d 1) :
    invariant τ (2^d) (linear A b y.val t.val) := by
  intro j
  rw [linear,linear,add_pow_char_pow,mul_pow,hb,(fixed_std (NeZero.pos d)).mp t.property,
    sum_pow_char_pow,← Equiv.sum_comp σ (fun i => A (τ j) i * y.val i)]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mul_pow,hA,move]

omit [NeZero d] in
include hg in
theorem rat_fixed (y : V σ 2 d) :
    (rat g y.val) ^ (2^d) = rat g y.val := by
  rw [rat,sum_pow_char_pow,← Equiv.sum_comp σ (fun i => g i / y.val i)]
  exact sum_congr rfl fun i _ => by rw [div_pow,hg,move]

include hA hb hg hc in
theorem kernel_eq (y : V σ 2 d) (z : V τ 2 d) :
    kernel ι A b g c d y.val z.val =
      charAt ι d (rat g y.val) * charAt ι d c * ((2^d:ℕ):ℂ) *
        charAt ι d (Descent.value (fun j => b j + ∑ i, A j i * y.val i) z.val) := by
  let f (t : (Toric.Ext 2 d 1)ˣ) :=
    rat g y.val + Descent.value (linear A b y.val t.val.val) z.val + c/t.val.val
  have hr := rat_fixed g hg y
  have hv (t : (Toric.Ext 2 d 1)ˣ) :=
    value_fixed τ (linear_fixed A b hA hb y t.val) z.property
  have hf (t : (Toric.Ext 2 d 1)ˣ) : f t ^ (2^d) = f t := by
    unfold f
    rw [add_pow_char_pow,add_pow_char_pow,hr,hv,div_pow,hc,
      (fixed_std (NeZero.pos d)).mp t.val.property]
  have eq (t : (Toric.Ext 2 d 1)ˣ) (a : Toric.Ext 2 d 1) :
      charAt ι d (rat g y.val + Descent.value (linear A b y.val t.val.val) z.val +
        (c + (a.val ^ 2 + a.val)) / t.val.val) =
      charAt ι d (f t) * Spin.castPhase ι d 1 ((a^2+a)/t.val) := by
    rw [add_div,← add_assoc,← charAt_val]
    exact charAt_add ι (hf t) ((fixed_std (NeZero.pos d)).mp ((a^2+a)/t.val).property)
  rw [kernel]
  simp only [eq,← mul_sum,scalar_cut,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  unfold f
  have hv1 := hv 1
  simp only [Units.val_one,Subfield.coe_one,linear_one,div_one] at hv1 ⊢
  rw [charAt_add ι (show (rat g y.val +
    Descent.value (fun j => b j + ∑ i, A j i * y.val i) z.val) ^ (2^d) = _ by
    rw [add_pow_char_pow,hr,hv1]) hc,charAt_add ι hr hv1]
  ring

include hA hb hg hc in
theorem kernel_sum (y : V σ 2 d) :
    (∑ z : V τ 2 d, kernel ι A b g c d y.val z.val) =
      if ∀ j, b j + ∑ i, A j i * y.val i = 0 then
        (psi2 d (rat g y.val) : ℂ) * charAt ι d c * ((2^d:ℕ):ℂ) ^ (Fintype.card Z + 1)
      else 0 := by
  have hl := linear_fixed A b hA hb y 1
  simp only [Subfield.coe_one,linear_one] at hl
  simp only [kernel_eq ι A b g c hA hb hg hc,← mul_sum,dual_sum ι hl]
  rw [charAt_psi ι (rat_fixed g hg y)]
  split <;> ring

include hA hb hg hc in
theorem raw_eq :
    raw ι A b g c σ τ d =
      (slicedSum σ A b g d : ℂ) * charAt ι d c * ((2^d:ℕ):ℂ) ^ (Fintype.card Z + 1) := by
  rw [raw,sum_comm,slicedSum,Int.cast_sum,sum_mul,sum_mul]
  simp only [kernel_sum ι A b g c hA hb hg hc,← sum_filter,rat]
  refine sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [mem_filter,mem_univ,true_and]
  rfl

end TgfqtShortProof.Toric.Gale
end
end

/- OrbitRegions -/
section
/-!
Partition Frobenius spaces by support on any stable set of coordinates.
Omitted rows and columns are reinstated by zero to check the face hypotheses.
-/

noncomputable section
namespace TgfqtShortProof.Toric.Gale

open Finset Dwork Descent ChowlaAndTwinPrimeOverFqT
open scoped Classical

variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {σ : Equiv.Perm Y} {τ : Equiv.Perm Z}
variable {d : ℕ} [NeZero d] (ι : ℂ_[2] ≃+* ℂ)

section

variable {K : Type} [Field K] {r : Finset Y} {s : Finset Z}

def put (r : Finset Y) (x : ↥r → K) (i : Y) : K :=
  if hi : i ∈ r then x ⟨i,hi⟩ else 0

omit [Fintype Y] in
theorem put_in (x : ↥r → K) (i : ↥r) : put r x i.val = x i := by
  simp [put,i.property]

omit [Fintype Y] in
theorem put_out (x : ↥r → K) {i : Y} (hi : i ∉ r) : put r x i = 0 := by
  simp [put,hi]

theorem sum_put (x : ↥r → K) (a : Y → K) :
    (∑ i, a i * put r x i) = ∑ i : ↥r, a i.val * x i := by
  rw [← Fintype.sum_subset (s:=r) (f:=fun i => a i * put r x i) (by
    intro i hh;by_contra hi;rw [put_out x hi,mul_zero] at hh;exact hh rfl)]
  rw [← sum_coe_sort]
  exact sum_congr rfl fun i _ => by rw [put_in]

variable {A : Z → Y → K} {b : Z → K} {g : Y → K} {c : K}

theorem Clean.cut (h : Clean A b) (r : Finset Y) (s : Finset Z) :
    Clean (fun j : ↥s => fun i : ↥r => A j.val i.val) (fun j => b j.val) := by
  intro u v t hu hv
  obtain ⟨h₁,h₂⟩ := h (put s u) (put r v) t (by
    intro j
    by_cases hj : j ∈ s
    · rw [sum_put,put_in u ⟨j,hj⟩]
      exact hu ⟨j,hj⟩
    rw [put_out u hj,zero_mul]) (by
    intro i
    by_cases hi : i ∈ r
    · rw [sum_put,put_in v ⟨i,hi⟩]
      exact hv ⟨i,hi⟩
    rw [put_out v hi,zero_mul])
  exact ⟨fun j => by simpa only [put_in] using h₁ j.val,
    fun j i => by simpa only [put_in] using h₂ j.val i.val⟩

theorem Avoid.cut (h : Avoid A b g c) (r : Finset Y) (s : Finset Z)
    (hr : ∀ i, g i ≠ 0 → i ∈ r) :
    Avoid (fun j : ↥s => fun i : ↥r => A j.val i.val) (fun j => b j.val) (fun i => g i.val) c := by
  intro u v hu hv hn
  rw [← sum_put u b]
  apply h (put s u) (put r v)
  · intro j
    by_cases hj : j ∈ s
    · rw [sum_put,put_in u ⟨j,hj⟩]
      exact hu ⟨j,hj⟩
    rw [put_out u hj,zero_mul]
  · intro i hi
    have hi' : i ∈ r := by by_contra h';exact hi (put_out v h')
    rw [put_in v ⟨i,hi'⟩,sum_put]
    rw [put_in v ⟨i,hi'⟩] at hi
    exact hv ⟨i,hi'⟩ hi
  intro j i hj ha hg
  have hj' : j ∈ s := by by_contra h';exact hj (put_out u h')
  rw [put_in u ⟨j,hj'⟩] at hj
  rw [put_in v ⟨i,hr i hg⟩]
  exact hn ⟨j,hj'⟩ ⟨i,hr i hg⟩ hj ha hg

end

def closed (σ : Equiv.Perm Y) (r : Finset Y) := ∀ i, i ∈ r ↔ σ i ∈ r

variable {r t : Finset Y}

def twist (σ : Equiv.Perm Y) (hr : closed σ r) : Equiv.Perm ↥r :=
  σ.subtypeEquiv hr

omit [Fintype Y] [NeZero d] in
theorem put_fixed (hr : closed σ r) (x : V (twist σ hr) 2 d) :
    invariant σ (2^d) (put r x.val) := by
  intro i
  by_cases hi : i ∈ r
  · have hm := move (twist σ hr) x ⟨i,hi⟩
    rw [put_in x.val ⟨i,hi⟩,put_in x.val ⟨σ i,(hr i).mp hi⟩]
    exact hm
  rw [put_out x.val (mt (hr i).mpr hi),put_out x.val hi,zero_pow (by positivity : 2^d ≠ 0)]

abbrev Region (σ : Equiv.Perm Y) (t : Finset Y) :=
  {r : Finset Y // closed σ r ∧ Disjoint r t}

def band (ht : closed σ t) (x : V σ 2 d) : Region σ t :=
  ⟨univ.filter (fun i => i ∉ t ∧ x.val i ≠ 0),by
    constructor
    · intro i
      simp only [mem_filter,mem_univ,true_and,move,← ht i,
        ne_eq,pow_eq_zero_iff (by positivity : 2^d ≠ 0)]
    exact disjoint_left.mpr fun _ hi => (mem_filter.mp hi).2.1⟩

def place (ht : closed σ t) (s : Region σ t) (x : Open (twist σ s.property.1) d)
    (y : V (twist σ ht) 2 d) : V σ 2 d :=
  ⟨put s.val x.val.val + put t y.val,
    (space σ 2 d).add_mem (put_fixed s.property.1 x.val) (put_fixed ht y)⟩

omit [NeZero d] [Fintype Y] in
theorem place_in (ht : closed σ t) (s : Region σ t) (x : Open (twist σ s.property.1) d)
    (y : V (twist σ ht) 2 d) (i : ↥s.val) :
    (place ht s x y).val i.val = x.val.val i := by
  change put s.val x.val.val i.val + put t y.val i.val = _
  rw [put_in,put_out y.val (disjoint_left.mp s.property.2 i.property),add_zero]

omit [NeZero d] [Fintype Y] in
theorem place_hidden (ht : closed σ t) (s : Region σ t) (x : Open (twist σ s.property.1) d)
    (y : V (twist σ ht) 2 d) (i : ↥t) :
    (place ht s x y).val i.val = y.val i := by
  change put s.val x.val.val i.val + put t y.val i.val = _
  rw [put_in,put_out x.val.val (disjoint_right.mp s.property.2 i.property),zero_add]

omit [NeZero d] in
theorem band_place (ht : closed σ t) (s : Region σ t) (x : Open (twist σ s.property.1) d)
    (y : V (twist σ ht) 2 d) : band ht (place ht s x y) = s := by
  apply Subtype.ext
  ext i
  change i ∈ univ.filter _ ↔ i ∈ s.val
  rw [mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨hn,hi⟩
    by_contra he
    apply hi
    change put s.val x.val.val i + put t y.val i = 0
    rw [put_out _ he,put_out _ hn,add_zero]
  intro hi
  refine ⟨disjoint_left.mp s.property.2 hi,?_⟩
  rw [place_in ht s x y ⟨i,hi⟩]
  exact x.property _


def bandEquiv (ht : closed σ t) (d : ℕ) :
    (Σ s : Region σ t, Open (twist σ s.property.1) d × V (twist σ ht) 2 d) ≃ V σ 2 d :=
  Equiv.ofBijective (fun v => place ht v.1 v.2.1 v.2.2) (by
    constructor
    · rintro ⟨s,x,y⟩ ⟨s',x',y'⟩ he
      change place ht s x y = place ht s' x' y' at he
      have hs : s = s' := by rw [← band_place ht s x y,he,band_place]
      subst s'
      have hx : x = x' := by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        rw [← place_in ht s x y i,he,place_in]
      have hy : y = y' := by
        apply Subtype.ext
        funext i
        rw [← place_hidden ht s x y i,he,place_hidden]
      rw [hx,hy]
    intro z
    let s := band ht z
    let x : Open (twist σ s.property.1) d :=
      ⟨⟨fun i => z.val i.val,fun i => move σ z i.val⟩,fun i => (mem_filter.mp i.property).2.2⟩
    let y : V (twist σ ht) 2 d := ⟨fun i => z.val i.val,fun i => move σ z i.val⟩
    refine ⟨⟨s,x,y⟩,?_⟩
    change place ht s x y = z
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ t
    · exact place_hidden ht s x y ⟨i,hi⟩
    by_cases hz : z.val i = 0
    · have hn : i ∉ s.val := fun h => (mem_filter.mp h).2.2 hz
      change put s.val x.val.val i + put t y.val i = z.val i
      rw [put_out _ hn,put_out _ hi,add_zero,hz]
    exact place_in ht s x y ⟨i,mem_filter.mpr ⟨mem_univ i,hi,hz⟩⟩)

theorem sum_bands (ht : closed σ t) (f : V σ 2 d → ℂ) :
    ∑ x, f x = ∑ s : Region σ t, ∑ x : Open (twist σ s.property.1) d,
      ∑ y : V (twist σ ht) 2 d, f (place ht s x y) := by
  rw [← Equiv.sum_comp (bandEquiv ht d) f,Fintype.sum_sigma]
  exact sum_congr rfl fun s _ => by rw [Fintype.sum_prod_type];rfl

theorem sum_nonzero (σ : Equiv.Perm Y) (d : ℕ) [NeZero d] (f : (Y → Bar 2) → ℂ) :
    (∑ x : V σ 2 d, f x.val) = ∑ s : Region σ ∅,
      ∑ x : Open (twist σ s.property.1) d, f (put s.val x.val.val) := by
  have h : closed σ ∅ := fun _ => by simp
  rw [sum_bands h]
  refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
  have he (y : V (twist σ h) 2 d) : (place h s x y).val = put s.val x.val.val := by
    funext i
    change put s.val x.val.val i + put ∅ y.val i = _
    rw [put_out _ (notMem_empty i),add_zero]
  simp only [he,sum_const,card_univ,card_V,Fintype.card_coe,card_empty,pow_zero,one_smul]

omit [Fintype Y] in
theorem card_region_le (σ : Equiv.Perm Y) (t : Finset Y) [Fintype Y] :
    Fintype.card (Region σ t) ≤ 2 ^ Fintype.card Y := by
  simpa only [Fintype.card_finset] using Fintype.card_le_of_injective
    (fun s : Region σ t => s.val) Subtype.val_injective

end TgfqtShortProof.Toric.Gale
end
end

/- OrbitKernel -/
section
/-!
Bounds on a stratum. The Artin–Schreier auxiliary coordinate is separated
into the zero stratum and its complement. Rows not in the chosen support
are zero, so the unobserved columns give only an explicit counting factor.
-/

noncomputable section
namespace TgfqtShortProof.Toric.Gale

open Finset Dwork Descent ChowlaAndTwinPrimeOverFqT
open scoped Classical

variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {σ : Equiv.Perm Y} {τ : Equiv.Perm Z}
variable {d : ℕ} [NeZero d] (ι : ℂ_[2] ≃+* ℂ)

omit [NeZero d] in
theorem sum_zero_units (f : Toric.Ext 2 d 1 → ℂ) :
    (∑ a, f a) = f 0 + ∑ a : (Toric.Ext 2 d 1)ˣ, f a.val := by
  rw [← add_sum_erase _ _ (mem_univ (0:Toric.Ext 2 d 1))]
  congr 1
  symm
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_erase.mpr ⟨a.ne_zero,mem_univ _⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  exact fun a ha => ⟨Units.mk0 a (mem_erase.mp ha).1,mem_univ _,rfl⟩

variable (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2) (c : Bar 2)
variable (hA : ∀ j i, A (τ j) (σ i) = A j i ^ (2^d))
variable (hb : ∀ j, b (τ j) = b j ^ (2^d)) (hg : ∀ i, g (σ i) = g i ^ (2^d))
variable (hc : c ^ (2^d) = c)

theorem open_kernel (σ : Equiv.Perm Y) (τ : Equiv.Perm Z) (d : ℕ) [NeZero d] :
    (∑ y : Open σ d, ∑ z : Open τ d, kernel ι A b g c d y.val.val z.val.val) =
      total σ τ A b g c ι d Empty + total σ τ A b g c ι d Unit := by
  rw [total,total,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [kernel,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_zero_units]
  congr 1
  · rw [Fintype.sum_unique]
    simp only [value,rat,Descent.value,linear,Subfield.coe_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
      Fintype.sum_empty]
  symm
  let : DecidableEq Unit := fun x y => Classical.propDecidable (x = y)
  refine Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ (fun a => ?_)
  simp only [value,rat,Descent.value,linear,Fintype.sum_unique]
  rfl

def root (d : ℕ) := Real.sqrt ((2^d : ℕ) : ℝ)

theorem root_ge (d : ℕ) : 1 ≤ root d := by
  apply Real.one_le_sqrt.mpr
  exact_mod_cast (show 1 ≤ 2^d from Nat.one_le_pow d 2 (by decide))

theorem root_nonneg (d : ℕ) : 0 ≤ root d := le_trans zero_le_one (root_ge d)

theorem cost_mono {i j m n : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    cost i j ≤ cost m n := by
  unfold cost
  refine (Nat.pow_le_pow_left ?_ (i+j+2)).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  gcongr

include hA hb hg hc in
theorem open_bound (h : Goal)
    (hb0 : ∀ j, b j ≠ 0) (hc0 : c ≠ 0) (hall : ∀ i, g i ≠ 0 ∨ ∃ j, A j i ≠ 0)
    (hclean : Clean A b) (havoid : Avoid A b g c) :
    ‖∑ y : Open σ d, ∑ z : Open τ d, kernel ι A b g c d y.val.val z.val.val‖ ≤
      2 * (cost (Fintype.card Y) (Fintype.card Z) : ℝ) *
        root d ^ (Fintype.card Y + Fintype.card Z + 2) := by
  rw [open_kernel,two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (h (H:=Empty) σ τ A b g c ι d hA hb hg hc hb0 hc0 hall hclean havoid).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact pow_le_pow_right₀ (root_ge d) (by simp)
  simpa only [Fintype.card_unit,Nat.add_assoc,root,one_add_one_eq_two] using
    h (H:=Unit) σ τ A b g c ι d hA hb hg hc hb0 hc0 hall hclean havoid

def hidden (s : Finset Z) : Finset Y := univ.filter fun i => g i = 0 ∧ ∀ j ∈ s, A j i = 0

variable {s : Finset Z} {r : Finset Y}

theorem mem_hidden {i : Y} :
    i ∈ hidden A g s ↔ g i = 0 ∧ ∀ j ∈ s, A j i = 0 := by
  rw [hidden,mem_filter,and_iff_right (mem_univ _)]

omit [NeZero d] in
include hA hg in
theorem hidden_closed (hs : closed τ s) :
    closed σ (hidden A g s) := by
  intro i
  rw [mem_hidden,mem_hidden,hg,pow_eq_zero_iff (by positivity : 2^d ≠ 0)]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h j hj
    obtain ⟨k,rfl⟩ := τ.surjective j
    rw [hA,h k ((hs k).mpr hj),zero_pow (by positivity : 2^d ≠ 0)]
  intro h j hj
  exact (pow_eq_zero_iff (by positivity : 2^d ≠ 0)).mp ((hA j i).symm.trans (h _ ((hs j).mp hj)))

theorem hidden_size (s : Finset Z)
    (hmatch : ∃ u : {i : Y // g i = 0} → Z, Function.Injective u ∧ ∀ i, A (u i) i.val ≠ 0) :
    (hidden A g s).card + s.card ≤ Fintype.card Z := by
  obtain ⟨u,hu,hA'⟩ := hmatch
  let f (i : ↥(hidden A g s)) : {i : Y // g i = 0} := ⟨i.val,((mem_hidden A g).mp i.property).1⟩
  let v (i : ↥(hidden A g s)) : ↥(sᶜ : Finset Z) := ⟨u (f i),mem_compl.mpr (fun h =>
    hA' (f i) (((mem_hidden A g).mp i.property).2 _ h))⟩
  have hv : Function.Injective v := fun _ _ h =>
    Subtype.ext (congrArg (fun i : {i : Y // g i = 0} => i.val) (hu (congrArg Subtype.val h)))
  have e := Fintype.card_le_of_injective v hv
  rw [Fintype.card_coe,Fintype.card_coe,card_compl] at e
  have h := card_le_univ s
  omega

theorem relevant (hdis : Disjoint r (hidden A g s)) :
    ∀ i : ↥r, g i.val ≠ 0 ∨ ∃ j : ↥s, A j.val i.val ≠ 0 := by
  intro i
  by_contra! hn
  exact disjoint_left.mp hdis i.property ((mem_hidden A g).mpr
    ⟨hn.1,fun j hj => hn.2 ⟨j,hj⟩⟩)


theorem cut_sum (r : Finset Y) (f : Y → Bar 2) (hf : ∀ i, i ∉ r → f i = 0) :
    (∑ i, f i) = ∑ i : ↥r, f i.val := by
  rw [← Fintype.sum_subset (s:=r) (f:=f) (fun i h => by by_contra hn;exact h (hf i hn)),
    ← sum_coe_sort]

variable {t : Finset Y}

omit [NeZero d] in
theorem good_place (ht : closed σ (hidden A g s))
    (w : Region σ (hidden A g s)) (x : Open (twist σ w.property.1) d)
    (y : V (twist σ ht) 2 d) :
    good g (place ht w x y).val ↔ ∀ i, g i ≠ 0 → i ∈ w.val := by
  constructor
  · intro h i hi
    by_contra hn
    apply h i hi
    have hh : i ∉ hidden A g s := fun h' => hi ((mem_hidden A g).mp h').1
    change put w.val x.val.val i + put (hidden A g s) y.val i = 0
    rw [put_out _ hn,put_out _ hh,add_zero]
  intro h i hi
  rw [place_in ht w x y ⟨i,h i hi⟩]
  exact x.property _

omit [NeZero d] in
theorem kernel_place (ht : closed σ (hidden A g s))
    (w : Region σ (hidden A g s)) (x : Open (twist σ w.property.1) d)
    (y : V (twist σ ht) 2 d) (z : ↥s → Bar 2) (hw : ∀ i, g i ≠ 0 → i ∈ w.val) :
    kernel ι A b g c d (place ht w x y).val (put s z) =
      kernel ι (fun j : ↥s => fun i : ↥w.val => A j.val i.val) (fun j => b j.val)
        (fun i => g i.val) c d x.val.val z := by
  have hr : rat g (place ht w x y).val = rat (fun i : ↥w.val => g i.val) x.val.val := by
    rw [rat,rat,cut_sum w.val _ (by
      intro i hi
      rw [not_ne_iff.mp (mt (hw i) hi),zero_div])]
    exact sum_congr rfl fun i _ => by rw [place_in]
  have hl (j : ↥s) :
      (∑ i, A j.val i * (place ht w x y).val i) =
        ∑ i : ↥w.val, A j.val i.val * x.val.val i := by
    rw [cut_sum w.val _ (by
      intro i hi
      by_cases hi' : i ∈ hidden A g s
      · rw [((mem_hidden A g).mp hi').2 j.val j.property,zero_mul]
      change A j.val i * (put w.val x.val.val i + put (hidden A g s) y.val i) = 0
      rw [put_out _ hi,put_out _ hi',add_zero,mul_zero])]
    exact sum_congr rfl fun i _ => by rw [place_in]
  have hv (u : Bar 2) :
      Descent.value (linear A b (place ht w x y).val u) (put s z) =
        Descent.value (linear (fun j : ↥s => fun i : ↥w.val => A j.val i.val)
          (fun j => b j.val) x.val.val u) z := by
    rw [Descent.value,Descent.value,cut_sum s _ (by intro j hj;rw [put_out _ hj,zero_mul])]
    exact sum_congr rfl fun j _ => by rw [put_in,linear,linear,hl]
  simp only [kernel,hr,hv]

theorem scale_bound {s : Finset Z} {r : Finset Y}
    (hdis : Disjoint r (hidden A g s))
    (hmatch : ∃ u : {i : Y // g i = 0} → Z, Function.Injective u ∧ ∀ i, A (u i) i.val ≠ 0)
    (d : ℕ) :
    (((2^d:ℕ):ℝ) ^ (hidden A g s).card) *
      (2 * (cost r.card s.card : ℝ) * root d ^ (r.card + s.card + 2)) ≤
      2 * (cost (Fintype.card Y) (Fintype.card Z) : ℝ) *
        root d ^ (Fintype.card Y + Fintype.card Z + 2) := by
  have ha : r.card + (hidden A g s).card ≤ Fintype.card Y := by
    rw [← card_union_of_disjoint hdis]
    exact card_le_univ _
  have hb' := hidden_size A g s hmatch
  have hsq : ((2^d:ℕ):ℝ) = root d ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [hsq,← pow_mul,mul_left_comm,← pow_add]
  apply mul_le_mul _ (pow_le_pow_right₀ (root_ge d) (by omega))
    (pow_nonneg (root_nonneg d) _) (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cost_mono (card_le_univ _) (card_le_univ _)))
    (by norm_num)

end TgfqtShortProof.Toric.Gale
end
end

/- OrbitBound -/
section
/-!
Summation over the row supports and visible column supports. The injection
on unweighted columns pays for each free column by a missing row.
-/

noncomputable section
namespace TgfqtShortProof.Toric.Gale

open Finset Dwork Descent ChowlaAndTwinPrimeOverFqT
open scoped Classical

variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {σ : Equiv.Perm Y} {τ : Equiv.Perm Z}
variable {d : ℕ} [NeZero d] (ι : ℂ_[2] ≃+* ℂ)

variable (A : Z → Y → Bar 2) (b : Z → Bar 2) (g : Y → Bar 2) (c : Bar 2)
variable (hA : ∀ j i, A (τ j) (σ i) = A j i ^ (2^d))
variable (hb : ∀ j, b (τ j) = b j ^ (2^d)) (hg : ∀ i, g (σ i) = g i ^ (2^d))
variable (hc : c ^ (2^d) = c)

variable (hb0 : ∀ j, b j ≠ 0) (hc0 : c ≠ 0) (hclean : Clean A b) (havoid : Avoid A b g c)
variable (hmatch : ∃ u : {i : Y // g i = 0} → Z, Function.Injective u ∧ ∀ i, A (u i) i.val ≠ 0)
variable (h : Goal)

theorem norm_pieces {I : Type} [Fintype I] (f : I → ℂ) {n : ℕ} {M : ℝ}
    (hc' : Fintype.card I ≤ n) (hm : 0 ≤ M) (hf : ∀ i, ‖f i‖ ≤ M) :
    ‖∑ i, f i‖ ≤ (n:ℝ) * M := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') hm

include h hA hb hg hc hb0 hc0 hclean havoid hmatch in
set_option maxHeartbeats 2000000 in
theorem piece_bound {s : Finset Z} (hs : closed τ s)
    (ht : closed σ (hidden A g s)) (w : Region σ (hidden A g s)) :
    ‖∑ x : Open (twist σ w.property.1) d, ∑ y : V (twist σ ht) 2 d,
      if good g (place ht w x y).val then
        ∑ z : Open (twist τ hs) d, kernel ι A b g c d (place ht w x y).val (put s z.val.val)
      else 0‖ ≤
      2 * (cost (Fintype.card Y) (Fintype.card Z) : ℝ) *
        root d ^ (Fintype.card Y + Fintype.card Z + 2) := by
  have hroot := root_nonneg d
  by_cases hw : ∀ i, g i ≠ 0 → i ∈ w.val
  · have H := open_bound ι
      (σ:=twist σ w.property.1) (τ:=twist τ hs)
      (fun j : ↥s => fun i : ↥w.val => A j.val i.val)
      (fun j => b j.val) (fun i => g i.val) c (d:=d)
      (fun j i => hA j.val i.val) (fun j => hb j.val) (fun i => hg i.val)
      hc h (fun j => hb0 j.val) hc0 (relevant A g w.property.2)
      (hclean.cut w.val s) (havoid.cut w.val s hw)
    simp only [good_place A g ht,ite_eq_left hw,
      kernel_place ι A b g c ht w _ _ _ hw,sum_const,card_univ,card_V,
      Fintype.card_coe,nsmul_eq_mul,← mul_sum,norm_mul,Complex.norm_natCast] at H ⊢
    refine le_trans (mul_le_mul_of_nonneg_left H (by positivity)) ?_
    simpa only [Nat.cast_pow] using scale_bound A g w.property.2 hmatch d
  simp only [good_place A g ht,ite_eq_right hw,sum_const_zero,norm_zero]
  positivity

include h hA hb hg hc hb0 hc0 hclean havoid hmatch in
theorem row_bound {s : Finset Z} (hs : closed τ s) :
    ‖∑ z : Open (twist τ hs) d, ∑ y ∈ univ.filter (fun y : V σ 2 d => good g y.val),
      kernel ι A b g c d y.val (put s z.val.val)‖ ≤
      ((2 ^ Fintype.card Y : ℕ):ℝ) *
      (2 * (cost (Fintype.card Y) (Fintype.card Z) : ℝ) *
        root d ^ (Fintype.card Y + Fintype.card Z + 2)) := by
  have ht := hidden_closed A g hA hg hs
  have hroot := root_nonneg d
  rw [sum_comm,sum_filter,sum_bands ht]
  apply norm_pieces _ (card_region_le _ _) (by positivity)
  intro w
  exact piece_bound ι A b g c hA hb hg hc hb0 hc0 hclean havoid hmatch h hs ht w

include h hA hb hg hc hb0 hc0 hclean havoid hmatch in
theorem raw_bound :
    ‖raw ι A b g c σ τ d‖ ≤
      (sliceCost (Fintype.card Y) (Fintype.card Z) : ℝ) *
        root d ^ (Fintype.card Y + Fintype.card Z + 2) := by
  have hroot := root_nonneg d
  rw [raw,sum_nonzero τ d (fun z => ∑ y ∈ univ.filter (fun y : V σ 2 d => good g y.val),
    kernel ι A b g c d y.val z),sliceCost,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_ofNat (n:=2),mul_assoc,mul_assoc]
  apply norm_pieces _ (card_region_le _ _) (by positivity)
  intro s
  exact row_bound ι A b g c hA hb hg hc hb0 hc0 hclean havoid hmatch h s.property.1

theorem charAt_abs {c : Bar 2} (hc : c ^ (2^d) = c) :
    ‖charAt ι d c‖ = 1 := by
  rw [charAt_psi ι hc,psi2]
  split <;> simp

theorem sliced_bound (h : Goal) : Sliced := by
  intro Y Z _ _ σ τ A b g c d _ hA hb hg hc hb0 hc0 hclean havoid hmatch
  obtain ⟨ι⟩ := PhasePath.cp_equiv 2
  have H := raw_bound ι A b g c hA hb hg hc hb0 hc0 hclean havoid hmatch h
  have hsq : ((2^d:ℕ):ℝ) = root d ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [raw_eq ι A b g c hA hb hg hc,norm_mul,norm_mul,charAt_abs ι hc,mul_one,
    norm_pow,Complex.norm_natCast,Complex.norm_intCast,hsq,← pow_mul] at H
  have hp : 0 < root d := lt_of_lt_of_le zero_lt_one (root_ge d)
  apply le_of_mul_le_mul_right _ (pow_pos hp (2 * (Fintype.card Z + 1)))
  change _ ≤ (sliceCost (Fintype.card Y) (Fintype.card Z) : ℝ) *
    root d ^ (Fintype.card Y - Fintype.card Z) * _
  rw [mul_assoc,← pow_add]
  exact H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (root_ge d) (by omega))
    (Nat.cast_nonneg _))

end TgfqtShortProof.Toric.Gale
end
end

/- ShortDSliceDefs -/
section
/-!
# General position for slices of a Vandermonde arrangement

A slice is in general position if the poles at any point involve at most
as many distinct evaluation parameters as the dimension of the slice.
-/

namespace ChowlaAndTwinPrimeOverFqT.Pole
open TgfqtShortProof.Toric
open scoped Classical

noncomputable section

variable {D K : ℕ}

def Full (A : Data D K) : Prop :=
  D ≤ ((Finset.univ.image A.β).filter (fun b =>
    ∃ c : Bar 2, (∑ j ∈ Finset.univ.filter (fun j => A.β j = b ∧ A.u j = c), A.γ j) ≠ 0)).card

def General (A : Data D K) : Prop :=
  ∀ x : Fin D → Bar 2, ((Finset.univ.filter (fun j => factor A x j = 0)).image A.β).card ≤ D

def GenericWeak : Prop :=
  ∀ D K : ℕ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ), 1 ≤ d → ∀ A : Data D K, Stable A d → Full A → General A →
      |(moment A d : ℝ)| ≤ C * Real.sqrt ((2^d:ℕ):ℝ) ^ D

end
end ChowlaAndTwinPrimeOverFqT.Pole
end

/- OrbitGroupBase -/
section
/-!
Group identical affine factors before applying the nonzero residue estimate.
The inactive lines are retained in the domain and removed by inclusion-exclusion.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole

open Finset TgfqtShortProof.Toric
open scoped Classical

namespace Grouping

open TgfqtShortProof.Toric.Descent

variable {D K d : ℕ} (A : Data D K)

abbrev Pair := Bar 2 × Bar 2

def label (j : Fin K) : Pair := (A.β j,A.u j)

def labels := univ.image (label A)

def residue (p : Pair) := ∑ j ∈ univ.filter (fun j => label A j = p), A.γ j

def active := (labels A).filter fun p => residue A p ≠ 0

def inactive := (labels A).filter fun p => residue A p = 0

def line (x : Fin D → Bar 2) (p : Pair) := (∑ i, x i * p.1 ^ (i : ℕ)) + p.2

def coeff (x : Fin D → Ext 2 d 1) := fun i => (x i).val

def phase (x : Fin D → Bar 2) := ∑ p : ↥(active A), residue A p.val / line x p.val

def regular (x : Fin D → Bar 2) := ∀ p : ↥(active A), line x p.val ≠ 0

def vanishes (T : Finset Pair) (x : Fin D → Bar 2) := ∀ p ∈ T, line x p = 0


theorem sieve {I X : Type} [Fintype X] (s : Finset I) (P : X → Prop) (V : X → I → Prop)
    (f : X → ℤ) :
    (∑ x ∈ univ.filter (fun x => P x ∧ ∀ i ∈ s, ¬V x i), f x) =
    ∑ t ∈ s.powerset, (-1:ℤ)^t.card * ∑ x ∈ univ.filter (fun x => P x ∧ ∀ i ∈ t, V x i), f x := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : P x
  · have hs : s.powerset.filter (fun t => ∀ i ∈ t, V x i) = (s.filter (V x)).powerset := by
      ext t
      rw [mem_filter,mem_powerset,mem_powerset]
      exact ⟨fun h i hi => mem_filter.mpr ⟨h.1 hi,h.2 i hi⟩,
        fun h => ⟨fun _ hi => (mem_filter.mp (h hi)).1,fun _ hi => (mem_filter.mp (h hi)).2⟩⟩
    simp only [hp,true_and,mul_ite,mul_zero,← sum_filter,← sum_mul]
    rw [hs,sum_powerset_neg_one_pow_card]
    simp only [filter_eq_empty_iff,ite_mul,one_mul,zero_mul]
  simp only [hp,false_and,ite_false,mul_zero,sum_const_zero]

theorem count_labels : (labels A).card ≤ K := by
  unfold labels
  simpa only [card_univ,Fintype.card_fin] using
    (card_image_le (s:=univ) (f:=label A))

theorem count_active : Fintype.card ↥(active A) ≤ K := by
  rw [Fintype.card_coe]
  exact le_trans (card_filter_le _ _) (count_labels A)

theorem count_inactive : (inactive A).card ≤ K :=
  le_trans (card_filter_le _ _) (count_labels A)

theorem line_label (x : Fin D → Bar 2) (j : Fin K) :
    line x (label A j) = factor A x j := rfl

theorem label_active (p : ↥(active A)) :
    p.val ∈ labels A ∧ residue A p.val ≠ 0 := mem_filter.mp p.property

theorem label_inactive {T : Finset Pair} (ht : T ⊆ inactive A) (p : ↥T) :
    p.val ∈ labels A ∧ residue A p.val = 0 := mem_filter.mp (ht p.property)

theorem grouped_value (x : Fin D → Bar 2) : value A x = phase A x := by
  have hm : ((univ : Finset (Fin K)) : Set (Fin K)).MapsTo (label A) (labels A) :=
    fun j hj => mem_image_of_mem (label A) (mem_univ _)
  rw [value,← sum_fiberwise_of_maps_to hm,phase,
    sum_coe_sort (active A) (fun p => residue A p / line x p)]
  trans ∑ p ∈ labels A, residue A p / line x p
  · refine sum_congr rfl fun p _ => ?_
    rw [residue,sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [← (mem_filter.mp hj).2,line_label]
  symm
  exact sum_subset (filter_subset _ _) fun p hp hn => by
    have h : residue A p = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hp,h⟩)
    rw [h,zero_div]

theorem grouped_filter (x : Fin D → Bar 2) :
    (∀ j, factor A x j ≠ 0) ↔ regular A x ∧ ∀ p ∈ inactive A, ¬line x p = 0 := by
  constructor
  · intro h
    have hl : ∀ p ∈ labels A, line x p ≠ 0 := by
      intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact h j
    exact ⟨fun p => hl p.val (label_active A p).1,fun p hp => hl p (mem_filter.mp hp).1⟩
  rintro ⟨hr,hi⟩ j
  have hj : label A j ∈ labels A := mem_image_of_mem _ (mem_univ _)
  rw [← line_label]
  by_cases h : residue A (label A j) = 0
  · exact hi _ (mem_filter.mpr ⟨hj,h⟩)
  exact hr ⟨_,mem_filter.mpr ⟨hj,h⟩⟩

def restricted (d : ℕ) (T : Finset Pair) :=
  ∑ x ∈ univ.filter (fun x : Fin D → Ext 2 d 1 =>
      regular A (coeff x) ∧ ∀ p ∈ T, line (coeff x) p = 0), psi2 d (phase A (coeff x))

theorem grouped_moment (d : ℕ) :
    moment A d = ∑ t ∈ (inactive A).powerset, (-1:ℤ)^t.card * restricted A d t := by
  refine Eq.trans ?_ (sieve (inactive A)
    (fun x : Fin D → Ext 2 d 1 => regular A (coeff x))
    (fun x p => line (coeff x) p = 0) (fun x => psi2 d (phase A (coeff x))))
  rw [moment]
  refine sum_congr ?_ (fun x _ => congrArg (psi2 d) (grouped_value A (coeff x)))
  ext x
  rw [mem_filter,mem_filter]
  exact and_congr_right fun _ => grouped_filter A (coeff x)

theorem full_active (h : Full A) : D ≤ (univ.image fun p : ↥(active A) => p.val.1).card := by
  apply h.trans
  apply card_le_card
  intro b hb
  obtain ⟨_,u,hu⟩ := mem_filter.mp hb
  have h : residue A (b,u) ≠ 0 := by
    simpa only [residue,label,Prod.mk.injEq] using hu
  have hm : (b,u) ∈ labels A := by
    by_contra hn
    apply h
    exact sum_eq_zero fun j hj => False.elim
      (hn ((mem_filter.mp hj).2 ▸ mem_image_of_mem (label A) (mem_univ j)))
  exact mem_image.mpr ⟨⟨(b,u),mem_filter.mpr ⟨hm,h⟩⟩,mem_univ _,rfl⟩

theorem general_subset {T : Finset Pair} (ht : T ⊆ labels A) (x : Fin D → Bar 2) :
    (univ.filter (fun p : ↥T => line x p.val = 0)).image (fun p => p.val.1) ⊆
      (univ.filter (fun j => factor A x j = 0)).image A.β := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨j,hj,he⟩ := mem_image.mp (ht p.property)
  refine mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,?_⟩,congrArg Prod.fst he⟩
  rw [← line_label,he]
  exact (mem_filter.mp hp).2

end Grouping

end ChowlaAndTwinPrimeOverFqT.Pole
end
end

/- OrbitGroup -/
section
/-!
Pass from forced vanishing on inactive lines to the unabridged moment.
For rational points one may saturate any forced set by all inactive lines
through its common zero set. That yields a Frobenius permutation, even
for terms of inclusion-exclusion indexed by non-stable subsets.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole

open Finset TgfqtShortProof.Toric
open scoped Classical

namespace Grouping

open TgfqtShortProof.Toric.Descent

variable {D K d : ℕ} (A : Data D K)


def power (d : ℕ) (p : Pair) : Pair := (p.1 ^ (2^d), p.2 ^ (2^d))

theorem power_inj (d : ℕ) : Function.Injective (power d) := by
  intro p q he
  exact Prod.ext (iterateFrobenius_inj (Bar 2) 2 d (congrArg Prod.fst he))
    (iterateFrobenius_inj (Bar 2) 2 d (congrArg Prod.snd he))

def perm {T : Finset Pair} (h : ∀ p ∈ T, power d p ∈ T) : Equiv.Perm ↥T :=
  Equiv.ofBijective (fun p => ⟨power d p.val,h _ p.property⟩)
    (Finite.injective_iff_bijective.mp (fun _ _ he =>
      Subtype.ext (power_inj d (congrArg Subtype.val he))))

theorem stable_labels (h : Stable A d) (p : Pair) (hp : p ∈ labels A) :
    power d p ∈ labels A := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨σ j,mem_univ _,Prod.ext (hσ j).1 (hσ j).2.1⟩

theorem stable_residue (h : Stable A d) (p : Pair) :
    residue A (power d p) = residue A p ^ (2^d) := by
  obtain ⟨σ,hσ⟩ := h
  have hl (j : Fin K) : label A (σ j) = power d (label A j) :=
    Prod.ext (hσ j).1 (hσ j).2.1
  rw [residue,residue,sum_pow_char_pow]
  symm
  refine sum_bij (fun j _ => σ j) ?_ (fun _ _ _ _ he => σ.injective he) ?_
    (fun j _ => (hσ j).2.2.symm)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(hl j).trans (congrArg (power d) (mem_filter.mp hj).2)⟩
  intro k hk
  obtain ⟨j,rfl⟩ := σ.surjective k
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,power_inj d ((hl j).symm.trans (mem_filter.mp hk).2)⟩,rfl⟩

theorem stable_active (h : Stable A d) : ∀ p ∈ active A, power d p ∈ active A := by
  intro p hp
  obtain ⟨hm,hr⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨stable_labels A h p hm,?_⟩
  rw [stable_residue A h p]
  exact pow_ne_zero _ hr

theorem stable_inactive (h : Stable A d) : ∀ p ∈ inactive A, power d p ∈ inactive A := by
  intro p hp
  obtain ⟨hm,hr⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨stable_labels A h p hm,?_⟩
  rw [stable_residue A h p,hr,zero_pow (by positivity : 2^d ≠ 0)]

variable [NeZero d] {T : Finset Pair}

theorem line_power (x : Fin D → Ext 2 d 1) (p : Pair) :
    line (coeff x) (power d p) = line (coeff x) p ^ (2^d) := by
  rw [line,line,add_pow_char_pow,sum_pow_char_pow]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change (x i).val * (p.1 ^ (2^d)) ^ (i:ℕ) = ((x i).val * p.1 ^ (i:ℕ)) ^ (2^d)
  rw [mul_pow,(fixed_std (NeZero.pos d)).mp (x i).property,pow_right_comm]

def saturated (d : ℕ) (T : Finset Pair) :=
  (inactive A).filter (fun p =>
    ∀ x : Fin D → Ext 2 d 1, vanishes T (coeff x) → line (coeff x) p = 0)

omit [NeZero d] in
theorem sat_subset : saturated A d T ⊆ inactive A := filter_subset _ _

theorem stable_saturated (h : Stable A d) (T : Finset Pair) :
    ∀ p ∈ saturated A d T, power d p ∈ saturated A d T := by
  intro p hp
  obtain ⟨hm,hr⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨stable_inactive A h p hm,fun x hx => ?_⟩
  rw [line_power,hr x hx,zero_pow (by positivity : 2^d ≠ 0)]

omit [NeZero d] in
theorem sat_iff (ht : T ⊆ inactive A) (x : Fin D → Ext 2 d 1) :
    vanishes T (coeff x) ↔ ∀ p : ↥(saturated A d T), line (coeff x) p.val = 0 := by
  refine ⟨fun h p => (mem_filter.mp p.property).2 x h,?_⟩
  exact fun h p hp => h ⟨p,mem_filter.mpr ⟨ht hp,fun _ h' => h' p hp⟩⟩

theorem same_filter {X : Type} {s : Finset X} {P Q : X → Prop}
    {f : DecidablePred P} {g : DecidablePred Q} (h : ∀ x, P x ↔ Q x) :
    @Finset.filter X P f s = @Finset.filter X Q g s := by
  let : DecidablePred P := f
  let : DecidablePred Q := g
  exact filter_congr (fun x _ => h x)

omit [NeZero d] in
theorem into_forced (ht : T ⊆ inactive A) :
    restricted A d T = ForcedMoment D d
      (fun p : ↥(active A) => p.val.1) (fun p => p.val.2) (fun p => residue A p.val)
      (fun p : ↥(saturated A d T) => p.val.1) (fun p => p.val.2) := by
  rw [restricted,ForcedMoment]
  refine sum_congr ?_ (fun _ _ => rfl)
  apply same_filter
  intro x
  exact and_congr_right fun _ => sat_iff A ht x

omit [NeZero d] in
theorem forced_inj (x : Fin D → Ext 2 d 1) (hx : vanishes T (coeff x)) :
    Function.Injective (fun p : ↥T => p.val.1) := by
  intro p q hp
  apply Subtype.ext
  refine Prod.ext hp ?_
  have h₁ := hx _ p.property
  have h₂ := hx _ q.property
  unfold line at h₁ h₂
  change p.val.1 = q.val.1 at hp
  rw [hp] at h₁
  exact add_left_cancel (h₁.trans h₂.symm)

theorem restricted_bound {C : ℝ} (hc : 0 < C)
    (H : ∀ (d : ℕ) [NeZero d] {J S : Type} [Fintype J] [Fintype S], Fintype.card J ≤ K →
    ∀ (β u γ : J → Bar 2) (β' u' : S → Bar 2) (σ : Equiv.Perm J) (τ : Equiv.Perm S),
      (∀ j, β (σ j) = β j ^ (2 ^ d) ∧ u (σ j) = u j ^ (2 ^ d) ∧ γ (σ j) = γ j ^ (2 ^ d)) →
      (∀ j, β' (τ j) = β' j ^ (2 ^ d) ∧ u' (τ j) = u' j ^ (2 ^ d)) →
      Function.Injective (fun j => (β j,u j)) → Function.Injective β' →
      (∀ j k, (β j,u j) ≠ (β' k,u' k)) → (∀ j, γ j ≠ 0) →
      D ≤ (univ.image β).card →
      (∀ x : Fin D → Bar 2,
        (((univ.filter fun j => (∑ i : Fin D, x i * β j ^ (i : ℕ)) + u j = 0).image β) ∪
        ((univ.filter fun j => (∑ i : Fin D, x i * β' j ^ (i : ℕ)) + u' j = 0).image β')).card ≤ D) →
      (∃ x : Fin D → Ext 2 d 1, ∀ j, (∑ i : Fin D, (x i).val * β' j ^ (i : ℕ)) + u' j = 0) →
      |(ForcedMoment D d β u γ β' u' : ℝ)| ≤ C * Real.sqrt ((2^d:ℕ):ℝ)^D)
    (h : Stable A d) (hf : Full A) (hg : General A) (ht : T ⊆ inactive A) :
    |(restricted A d T : ℝ)| ≤ C * Real.sqrt ((2^d:ℕ):ℝ)^D := by
  by_cases ht' : ∃ x : Fin D → Ext 2 d 1, vanishes T (coeff x)
  · obtain ⟨x,hx⟩ := ht'
    have he := (sat_iff A ht x).mp hx
    have hs : vanishes (saturated A d T) (coeff x) := fun p hp => he ⟨p,hp⟩
    rw [into_forced A ht]
    refine H d (count_active A) _ _ _ _ _ (perm (stable_active A h))
      (perm (stable_saturated A h T))
      (fun p => ⟨rfl,rfl,stable_residue A h p.val⟩) (fun _ => ⟨rfl,rfl⟩)
      (fun _ _ e => Subtype.ext e) (forced_inj x hs) ?_ (fun p => (label_active A p).2)
      (full_active A hf) ?_ ⟨x,he⟩
    · intro p q e
      apply (label_active A p).2
      have heq : p.val = q.val := e
      rw [heq]
      exact (label_inactive A (sat_subset A) q).2
    intro y
    apply le_trans _ (hg y)
    apply card_le_card
    exact union_subset (general_subset A (filter_subset _ _) y)
      (general_subset A (Subset.trans (sat_subset A) (filter_subset _ _)) y)
  have hz : restricted A d T = 0 := by
    refine sum_eq_zero (fun x hx => ?_)
    exact False.elim (ht' ⟨x,(mem_filter.mp hx).2.2⟩)
  rw [hz,Int.cast_zero,abs_zero]
  positivity

end Grouping

open Grouping

theorem genericWeak_of_forcedWeak (h : ForcedWeak) : GenericWeak := by
  intro D K hD
  obtain ⟨C,hc,H⟩ := h D K hD
  refine ⟨(2:ℝ)^K * C,by positivity,?_⟩
  intro d hd A ha hf hg
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  rw [grouped_moment,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ (inactive A).powerset, C * Real.sqrt ((2^d:ℕ):ℝ)^D := by
      apply sum_le_sum
      intro t ht
      rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,abs_mul,abs_pow,abs_neg,
        abs_one,one_pow,one_mul]
      exact restricted_bound A hc H ha hf hg (mem_powerset.mp ht)
    _ ≤ _ := by
      rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (count_inactive A)) (by positivity)

end ChowlaAndTwinPrimeOverFqT.Pole
end
end

/- ShortDSlice -/
section
/-!
# A single generic slice recovers arbitrary arrangements

Fixing the top coefficient leaves the lower Vandermonde coordinates
unchanged. Each exceptional slice contains a point with more coincident
poles than the new dimension. Its set of vanishing indices determines
the full polynomial by interpolation and in particular determines the
slice. This gives a bound independent of the field.
-/

namespace ChowlaAndTwinPrimeOverFqT.Pole
open TgfqtShortProof.Toric Polynomial Finset
open scoped Classical Polynomial

noncomputable section
variable {D K d : ℕ}

def lower (A : Data (D+1) K) (t : Bar 2) : Data D K :=
  ⟨A.β, fun j => t * A.β j ^ D + A.u j, A.γ⟩

lemma lower_factor (A : Data (D+1) K) (t : Bar 2) (x : Fin D → Bar 2) (j : Fin K) :
    factor (lower A t) x j = factor A (Fin.snoc x t) j := by
  simp only [factor,lower,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,
    Fin.val_castSucc,Fin.val_last,add_assoc]

lemma lower_stable {A : Data (D+1) K} (h : Stable A d) (hd : 1 ≤ d)
    (t : Ext 2 d 1) : Stable (lower A t.val) d := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ,fun j => ⟨(hσ j).1,?_,(hσ j).2.2⟩⟩
  simp only [lower,add_pow_char_pow,mul_pow,(hσ j).1,(hσ j).2.1,
    (Descent.fixed_std hd).mp t.property,pow_right_comm]

lemma lower_full {A : Data (D+1) K} (h : Active A) (t : Bar 2) :
    Full (lower A t) := by
  rw [Active,Nat.add_sub_cancel] at h
  unfold Full
  refine h.trans (card_le_card ?_)
  intro b hb
  obtain ⟨hb,c,hc⟩ := mem_filter.mp hb
  have he : (univ.filter fun j => (lower A t).β j = b ∧
      (lower A t).u j = t * b ^ D + c) =
      univ.filter fun j => A.β j = b ∧ A.u j = c := by
    ext j
    rw [mem_filter,mem_filter]
    by_cases hj : A.β j = b
    · simp [lower,hj]
    simp [lower,hj]
  refine mem_filter.mpr ⟨hb,t * b ^ D + c,?_⟩
  rw [he]
  exact hc

lemma full_active {A : Data D K} (h : Full A) : Active A :=
  (Nat.sub_le _ _).trans h

lemma lowered_moment (A : Data (D+1) K) (d : ℕ) :
    moment A d = ∑ t : Ext 2 d 1, moment (lower A t.val) d := by
  let e := Fin.snocEquiv (fun _ : Fin (D+1) => Ext 2 d 1)
  rw [moment,sum_filter,← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [moment,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have he : (fun i => (e (t,x) i).val) =
      (Fin.snoc (fun i => (x i).val) t.val : Fin (D+1) → Bar 2) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [e,Fin.snocEquiv_apply]
    · simp [e,Fin.snocEquiv_apply]
  simp only [he,value,lower_factor]
  rfl

def cuts (A : Data (D+1) K) (t : Bar 2) (x : Fin D → Bar 2) :=
  univ.filter (fun j => factor (lower A t) x j = 0)

lemma pinned (A : Data (D+1) K) {s t : Bar 2} {x y : Fin D → Bar 2}
    (h : D < ((cuts A s x).image A.β).card) (he : cuts A s x = cuts A t y) : s = t := by
  let E := (degreeLTEquiv (Bar 2) (D+1)).symm
  let p := E (Fin.snoc x s)
  let q := E (Fin.snoc y t)
  have hpq : p.val = q.val := by
    apply eq_of_eval_eq_on_finset (S:=(cuts A s x).image A.β)
      (Polynomial.mem_degreeLT.mp p.property) (Polynomial.mem_degreeLT.mp q.property) h
    intro β hβ
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hβ
    have hk := he ▸ hj
    have h1 := (mem_filter.mp hj).2
    have h2 := (mem_filter.mp hk).2
    rw [lower_factor,factor] at h1 h2
    rw [show p.val = _ from rfl,show q.val = _ from rfl,
      eval₂_degreeLTEquiv_symm,eval₂_degreeLTEquiv_symm]
    simp only [Algebra.algebraMap_self_apply]
    exact add_right_cancel (h1.trans h2.symm)
  have hw := E.injective (show p = q from Subtype.ext hpq)
  simpa only [Fin.snoc_last] using congrFun hw (Fin.last D)

lemma few_exceptions (A : Data (D+1) K) (d : ℕ) :
    (univ.filter (fun t : Ext 2 d 1 => ¬ General (lower A t.val))).card ≤ 2^K := by
  let B := univ.filter (fun t : Ext 2 d 1 => ¬ General (lower A t.val))
  have hw (t : B) : ∃ x, D < ((cuts A t.val.val x).image A.β).card := by
    have hh : ¬ General (lower A t.val.val) := (mem_filter.mp t.property).2
    unfold General at hh
    push Not at hh
    exact hh
  choose x hx using hw
  let f (t : B) := cuts A t.val.val (x t)
  have hi : Function.Injective f := by
    intro s t he
    exact Subtype.ext (Subtype.ext (pinned A (hx s) he))
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_finset,Fintype.card_fin] at hh
  exact hh

end
end ChowlaAndTwinPrimeOverFqT.Pole
end

/- ShortDWeak -/
section
/-!
# Extension bound for arbitrary shifts by induction on dimension

We use the general-position estimate on ordinary slices, and induction
on the exceptional slices. The latter have uniformly bounded cardinality.
-/

namespace ChowlaAndTwinPrimeOverFqT.Pole
open TgfqtShortProof.Toric Finset
open scoped Classical

noncomputable section

lemma moment_one (K d : ℕ) (hd : 1 ≤ d) (A : Data 1 K) :
    |(moment A d : ℝ)| ≤ Real.sqrt ((2^d : ℕ) : ℝ) ^ (1+1) := by
  have ha (x : Bar 2) : |(psi2 d x : ℝ)| = 1 := by
    unfold psi2
    split <;> simp
  unfold moment
  rw [Int.cast_sum,show 1+1=2 from rfl,Real.sq_sqrt (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [ha,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  refine (card_filter_le _ _).trans ?_
  rw [card_univ,Fintype.card_fun,Descent.std_card _ hd,Fintype.card_fin,pow_one]

lemma slice_bound {D K d : ℕ} (A : Data (D+1) K) (hd : 1 ≤ d)
    (C B : ℝ) (hC : 0 < C) (hB : 0 < B)
    (good : ∀ t : Ext 2 d 1, General (lower A t.val) →
      |(moment (lower A t.val) d : ℝ)| ≤ C * Real.sqrt ((2^d:ℕ):ℝ) ^ D)
    (bad : ∀ t : Ext 2 d 1,
      |(moment (lower A t.val) d : ℝ)| ≤ B * Real.sqrt ((2^d:ℕ):ℝ) ^ (D+1)) :
    |(moment A d : ℝ)| ≤ (C + (2:ℝ)^K * B) * Real.sqrt ((2^d:ℕ):ℝ) ^ (D+1+1) := by
  let R := Real.sqrt ((2^d:ℕ):ℝ)
  have hR : 1 ≤ R := by
    have h : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
    exact Real.one_le_sqrt.mpr (by exact_mod_cast h)
  let E := univ.filter (fun t : Ext 2 d 1 => ¬ General (lower A t.val))
  have hE : (E.card:ℝ) ≤ 2^K := by exact_mod_cast few_exceptions A d
  have hs : ((2^d:ℕ):ℝ) = R^2 := (Real.sq_sqrt (by positivity)).symm
  rw [lowered_moment,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t : Ext 2 d 1, (C * R^D +
        if ¬ General (lower A t.val) then B * R^(D+1+1) else 0) := by
      refine sum_le_sum fun t _ => ?_
      split
      · refine (bad t).trans (le_add_of_nonneg_of_le (by positivity) ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ _)) hB.le
      · rename_i h
        rw [add_zero]
        exact good t (not_not.mp h)
    _ = ((2^d:ℕ):ℝ) * (C * R^D) + E.card * (B * R^(D+1+1)) := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,
        Descent.std_card _ hd,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ ((2^d:ℕ):ℝ) * (C * R^D) + 2^K * (B * R^(D+1+1)) :=
      by exact add_le_add_right (mul_le_mul_of_nonneg_right hE (by positivity)) _
    _ = _ := by
      change ((2^d:ℕ):ℝ) * (C * R^D) + 2^K * (B * R^(D+1+1)) =
        (C + 2^K * B) * R^(D+1+1)
      rw [hs]
      ring

theorem weak_of_generic (h : GenericWeak) : Weak := by
  intro D K hD
  induction D, hD using Nat.le_induction with
  | base =>
    refine ⟨1,one_pos,fun d hd A _ _ => ?_⟩
    rw [one_mul]
    exact moment_one K d hd A
  | succ D hD ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨C,hC,hc⟩ := h D K hD
    refine ⟨C + 2^K * B, by positivity, fun d hd A hs ha => ?_⟩
    apply slice_bound A hd C B hC hB
    · exact fun t => hc d hd _ (lower_stable hs hd t) (lower_full ha t.val)
    exact fun t => hb d hd _ (lower_stable hs hd t) (full_active (lower_full ha t.val))

end
end ChowlaAndTwinPrimeOverFqT.Pole
end
