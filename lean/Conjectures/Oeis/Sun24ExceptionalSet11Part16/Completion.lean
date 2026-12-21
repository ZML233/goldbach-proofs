import Conjectures.Oeis.Sun24ExceptionalSet11Part16.PrimePowers
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Progressions

/-!
# Completion of centered box counts

The two centered factors remove the zero frequency in each pair.
We apply the cone estimate and the bound on interval coefficients
on multiples of each divisor.

Proof by allezgavin with Codex (GPT-6.2-Sol).
-/

section XVTransformPart

-- Linear change of coordinates from S24.F0 to the S24Cone cone.
noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

def xvF {R : Type} [CommRing R] (a t : R) : R := a^4 + (t*(a+6*t))^2

lemma xvForm {R : Type} [CommRing R] (a t : R) :
    form a (a+12*t) = 576*xvF a t := by unfold form xvF; ring

lemma xvF_natCast {q : ℕ} (a t : ℕ) : (F0 a t : ZMod q) = xvF (a:ZMod q) (t:ZMod q) := by
  simp [F0,xvF]

def xvHit {R : Type} [CommRing R] (x : Vec R) : Prop :=
  xvF (x 0) (x 1) = xvF (x 2) (x 3)

def xvFKernel (q : ℕ) [NeZero q] (h : Vec (ZMod q)) : ℂ :=
  ∑ x : Vec (ZMod q), if xvHit x then ZMod.stdAddChar (∑ i, h i*x i) else 0

lemma xvCoprime12 {q : ℕ} (hc : q.Coprime (6*577)) : (12:ℕ).Coprime q := by
  have h := hc.of_dvd_right (dvd_mul_right 6 577)
  exact (h.mul_right h).symm.of_dvd_left (by decide : 12 ∣ 6*6)

def xvUnit (q : ℕ) (hc : q.Coprime (6*577)) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime 12 (xvCoprime12 hc)

def xvMap {q : ℕ} (hc : q.Coprime (6*577)) : Vec (ZMod q) ≃ Vec (ZMod q) where
  toFun x := ![x 0, x 0 + (xvUnit q hc:ZMod q)*x 1, x 2, x 2 + (xvUnit q hc:ZMod q)*x 3]
  invFun x := ![x 0, (↑((xvUnit q hc)⁻¹):ZMod q)*(x 1-x 0),
    x 2, (↑((xvUnit q hc)⁻¹):ZMod q)*(x 3-x 2)]
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv x := by
    funext i
    fin_cases i <;> simp

def xvDual {q : ℕ} (hc : q.Coprime (6*577)) (h : Vec (ZMod q)) : Vec (ZMod q) :=
  ![h 0-(↑((xvUnit q hc)⁻¹):ZMod q)*h 1, (↑((xvUnit q hc)⁻¹):ZMod q)*h 1,
    h 2-(↑((xvUnit q hc)⁻¹):ZMod q)*h 3, (↑((xvUnit q hc)⁻¹):ZMod q)*h 3]

lemma xvDual_dot {q : ℕ} (hc : q.Coprime (6*577)) (h x : Vec (ZMod q)) :
    (∑ i, xvDual hc h i*xvMap hc x i) = ∑ i, h i*x i := by
  simp only [Fin.sum_univ_four,xvDual,xvMap,Equiv.coe_fn_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  generalize hu : xvUnit q hc = u
  have he : (↑u:ZMod q)*↑u⁻¹=1 := Units.mul_inv u
  linear_combination (h 1*x 1+h 3*x 3)*he

lemma xvMap_hit {q : ℕ} (hc : q.Coprime (6*577)) (x : Vec (ZMod q)) :
    hit (xvMap hc x) ↔ xvHit x := by
  have hu : (xvUnit q hc:ZMod q) = 12 := by simp [xvUnit,ZMod.coe_unitOfCoprime]
  have hu576 : IsUnit (576 : ZMod q) := by
    have h := (xvUnit q hc).isUnit.pow 2
    -- 576 = 4*12^2; 4 can also be cancelled since q is odd.
    have h2 : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr
      ((xvCoprime12 hc).of_dvd_left (by decide : 2 ∣ 12))
    convert (h2.pow 2).mul h using 1
    rw [hu]
    norm_num
  simp only [hit,xvHit,xvMap,Equiv.coe_fn_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,hu,xvForm]
  exact hu576.mul_right_inj

lemma xvFKernel_eq {q : ℕ} [NeZero q] (hc : q.Coprime (6*577)) (h : Vec (ZMod q)) :
    xvFKernel q h = kernel q (xvDual hc h) := by
  unfold xvFKernel kernel
  conv_rhs => rw [← (xvMap hc).sum_comp]
  apply sum_congr rfl
  intro x hx
  rw [xvMap_hit hc,xvDual_dot hc]

lemma xvVal_dvd {q d : ℕ} [NeZero q] (hd : d ∣ q) (z : ZMod q) :
    d ∣ z.val ↔ ZMod.castHom hd (ZMod d) z = 0 := by
  conv_rhs => rw [← ZMod.natCast_zmod_val z,map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).symm

lemma xvDual_dvd {q d : ℕ} [NeZero q] (hd : d ∣ q) (hc : q.Coprime (6*577))
    (h : Vec (ZMod q)) : (∀ i, d ∣ (xvDual hc h i).val) ↔ (∀ i, d ∣ (h i).val) := by
  simp only [xvVal_dvd hd]
  let f := ZMod.castHom hd (ZMod d)
  let u := (xvUnit q hc)⁻¹
  have hu : IsUnit (f (u:ZMod q)) := u.isUnit.map f
  change (∀ i, f (xvDual hc h i)=0) ↔ ∀ i, f (h i)=0
  constructor
  · intro hh
    have h1 := hh 1
    have h3 := hh 3
    change f ((u:ZMod q)*h 1) = 0 at h1
    change f ((u:ZMod q)*h 3) = 0 at h3
    rw [map_mul,← mul_zero (f (u:ZMod q)),hu.mul_right_inj] at h1 h3
    have h0 := hh 0
    have h2 := hh 2
    change f (h 0-(u:ZMod q)*h 1)=0 at h0
    change f (h 2-(u:ZMod q)*h 3)=0 at h2
    rw [map_sub,map_mul,h1,mul_zero,sub_zero] at h0
    rw [map_sub,map_mul,h3,mul_zero,sub_zero] at h2
    intro i
    fin_cases i <;> assumption
  · intro hh i
    fin_cases i
    · change f (h 0-(u:ZMod q)*h 1)=0
      rw [map_sub,map_mul,hh 0,hh 1,mul_zero,sub_zero]
    · change f ((u:ZMod q)*h 1)=0
      rw [map_mul,hh 1,mul_zero]
    · change f (h 2-(u:ZMod q)*h 3)=0
      rw [map_sub,map_mul,hh 2,hh 3,mul_zero,sub_zero]
    · change f ((u:ZMod q)*h 3)=0
      rw [map_mul,hh 3,mul_zero]

lemma xvFKernel_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.Coprime (6*577) → ∀ h : Vec (ZMod q),
      ‖xvFKernel q h‖ ≤ C * (q:ℝ)^(3+ε) * (xvRad q:ℝ)⁻¹ *
        ∑ d ∈ (xvRad q).divisors, if ∀ i, d ∣ (h i).val then (d:ℝ) else 0 := by
  obtain ⟨C,hC,hker⟩ := xvKernel_eps hε
  refine ⟨C,hC,fun q _ hc h => ?_⟩
  let z : Vec ℤ := fun i => (xvDual hc h i).val
  have he : (fun i => (z i : ZMod q)) = xvDual hc h := by
    funext i
    simp [z]
  have hh := hker q hc z
  rw [he] at hh
  rw [xvFKernel_eq hc]
  refine hh.trans (le_of_eq ?_)
  congr 1
  apply sum_congr rfl
  intro d hd
  have hdq := (Nat.dvd_of_mem_divisors hd).trans (xvRad_dvd q)
  simp only [z,Int.natCast_dvd_natCast,xvDual_dvd hdq hc]

end S24
end

end XVTransformPart

section XVCenterPart

-- Finite-character inversion and exact removal of the zero pair frequency.
noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

def xvResidue (q : ℕ) [NeZero q] (B : Finset ℕ) (z : ZMod q) : ℂ :=
  ∑ x ∈ B, if (x:ZMod q)=z then 1 else 0

lemma xvResidue_real (q : ℕ) [NeZero q] (B : Finset ℕ) (z : ZMod q) :
    (starRingEnd ℂ) (xvResidue q B z) = xvResidue q B z := by
  unfold xvResidue
  rw [map_sum]
  apply sum_congr rfl
  intro x hx
  split <;> simp

lemma xvCoeff_zero (q : ℕ) [NeZero q] (B : Finset ℕ) :
    xvSegCoeff q B 0 = (B.card:ℂ)/(q:ℂ) := by
  simp [xvSegCoeff,div_eq_mul_inv,mul_comm]

lemma xvResidue_inv (q : ℕ) [NeZero q] (B : Finset ℕ) (z : ZMod q) :
    xvResidue q B z = ∑ h : ZMod q, xvSegCoeff q B h * ZMod.stdAddChar (h*z) := by
  unfold xvResidue xvSegCoeff
  simp only [mul_assoc,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum]
  simp_rw [← AddChar.map_add_eq_mul,show ∀ h : ZMod q, -(h*(x:ZMod q))+h*z=h*(z-(x:ZMod q)) from fun h => by ring,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card,sub_eq_zero]
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  by_cases he : (x:ZMod q)=z
  · simp [he,hq]
  · simp [he,Ne.symm he]

lemma xvResidue_sum (q : ℕ) [NeZero q] (B : Finset ℕ) (f : ZMod q → ℂ) :
    ∑ z : ZMod q, xvResidue q B z * f z = ∑ x ∈ B, f (x:ZMod q) := by
  unfold xvResidue
  simp_rw [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

lemma xvSum_range {M : Type} [AddCommMonoid M] (q : ℕ) [NeZero q] (f : ZMod q → M) :
    ∑ x ∈ range q, f (x:ZMod q) = ∑ x : ZMod q, f x := by
  apply sum_bij' (fun x : ℕ => fun _ => (x:ZMod q)) (fun z _ => z.val)
  · simp
  · exact fun z _ => mem_range.mpr z.val_lt
  · intro x hx
    exact ZMod.val_natCast_of_lt (mem_range.mp hx)
  · exact fun z _ => ZMod.natCast_zmod_val z
  · exact fun _ _ => rfl

abbrev XVPair (q : ℕ) := ZMod q × ZMod q

def xvCentered (q : ℕ) [NeZero q] (B C : Finset ℕ) (z : XVPair q) : ℂ :=
  xvResidue q B z.1 * xvResidue q C z.2 - xvSegCoeff q B 0 * xvSegCoeff q C 0

def xvPairCoeff (q : ℕ) [NeZero q] (B C : Finset ℕ) (h : XVPair q) : ℂ :=
  if h = (0,0) then 0 else xvSegCoeff q B h.1 * xvSegCoeff q C h.2

lemma xvCentered_inv (q : ℕ) [NeZero q] (B C : Finset ℕ) (z : XVPair q) :
    xvCentered q B C z = ∑ h : XVPair q,
      xvPairCoeff q B C h * ZMod.stdAddChar (h.1*z.1+h.2*z.2) := by
  let f (h : XVPair q) := xvSegCoeff q B h.1 * xvSegCoeff q C h.2 *
    ZMod.stdAddChar (h.1*z.1+h.2*z.2)
  have hz : f (0,0) = xvSegCoeff q B 0*xvSegCoeff q C 0 := by simp [f]
  have hsum : ∑ h : XVPair q, f h = xvResidue q B z.1*xvResidue q C z.2 := by
    rw [xvResidue_inv q B z.1,xvResidue_inv q C z.2,sum_mul]
    simp_rw [mul_sum]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    simp only [f,AddChar.map_add_eq_mul]
    ring
  unfold xvCentered xvPairCoeff
  rw [← hsum,← hz]
  have hsplit : ∑ h : XVPair q, f h = f (0,0)+∑ h ∈ univ.erase ((0,0):XVPair q), f h := by
    rw [add_comm,sum_erase_add _ _ (mem_univ _)]
  rw [hsplit,add_sub_cancel_left]
  simp only [ite_mul,zero_mul]
  rw [show (univ.erase ((0,0):XVPair q)) = univ.filter (fun h : XVPair q => h ≠ (0,0)) by ext; simp,sum_filter]
  apply sum_congr rfl
  intro h hh
  by_cases he : h=(0,0) <;> simp [he,f]

end S24
end

end XVCenterPart

section XVEnergyPart

noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

lemma xvResidue_pair (q : ℕ) [NeZero q] (B C : Finset ℕ) (f : XVPair q → ℂ) :
    ∑ z : XVPair q, xvResidue q B z.1*xvResidue q C z.2*f z =
      ∑ x ∈ B ×ˢ C, f ((x.1:ZMod q),(x.2:ZMod q)) := by
  rw [Fintype.sum_prod_type,sum_product]
  simp_rw [mul_assoc,← mul_sum,xvResidue_sum]

lemma xvRho_sum (q : ℕ) [NeZero q] (n : ℕ) :
    (rho q n:ℂ) = ∑ z : XVPair q, if xvF z.1 z.2=(n:ZMod q) then 1 else 0 := by
  unfold rho
  rw [card_filter,Nat.cast_sum,sum_product,Fintype.sum_prod_type]
  simp_rw [← xvSum_range q (fun t : ZMod q => if xvF _ t=(n:ZMod q) then (1:ℂ) else 0)]
  rw [← xvSum_range q (fun a : ZMod q => ∑ t ∈ range q, if xvF a (t:ZMod q)=(n:ZMod q) then (1:ℂ) else 0)]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro t ht
  simp only [← xvF_natCast, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  split <;> simp_all

lemma xvV_center (q : ℕ) [NeZero q] (B C : Finset ℕ) (n : ℕ) :
    V q (B ×ˢ C) (fun _ => 1) n =
      ∑ z : XVPair q, xvCentered q B C z * (if xvF z.1 z.2 = (n:ZMod q) then 1 else 0) := by
  unfold V xvCentered
  simp only [one_mul,sub_mul,sum_sub_distrib]
  rw [xvResidue_pair,← mul_sum,← xvRho_sum,xvCoeff_zero,xvCoeff_zero]
  congr 1
  · apply sum_congr rfl
    intro x hx
    simp only [← xvF_natCast,ZMod.natCast_eq_natCast_iff,Nat.ModEq]
  · rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    ring

lemma xvV_real (q : ℕ) (B : Finset (ℕ × ℕ)) (n : ℕ) :
    (starRingEnd ℂ) (V q B (fun _ => 1) n) = V q B (fun _ => 1) n := by
  unfold V
  rw [map_sum]
  apply sum_congr rfl
  intro x hx
  split <;> simp

def xvVecPair {R : Type} : Vec R ≃ (R × R) × (R × R) where
  toFun x := ((x 0,x 1),(x 2,x 3))
  invFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

def xvPairForm {q : ℕ} (z : XVPair q) : ZMod q := xvF z.1 z.2

lemma xvCollision_indicator (q : ℕ) [NeZero q] (z w : XVPair q) :
    ∑ n ∈ range q, (if xvPairForm z=(n:ZMod q) then (1:ℂ) else 0) *
        (if xvPairForm w=(n:ZMod q) then (1:ℂ) else 0) =
      if xvPairForm z=xvPairForm w then 1 else 0 := by
  rw [xvSum_range q (fun n => (if xvPairForm z=n then (1:ℂ) else 0) *
        (if xvPairForm w=n then (1:ℂ) else 0))]
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq]
  simp [eq_comm]

lemma xvEnergy_center (q : ℕ) [NeZero q] (B C : Finset ℕ) :
    (∑ n ∈ range q, (‖V q (B ×ˢ C) (fun _ => 1) n‖^2:ℂ)) =
      ∑ x : Vec (ZMod q), if xvHit x then
        xvCentered q B C (x 0,x 1)*xvCentered q B C (x 2,x 3) else 0 := by
  simp_rw [← Complex.mul_conj',xvV_real,xvV_center]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← (xvVecPair.symm).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z hz
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  have he (n : ℕ) :
      (xvCentered q B C z * (if xvPairForm z=(n:ZMod q) then (1:ℂ) else 0)) *
      (xvCentered q B C w * (if xvPairForm w=(n:ZMod q) then (1:ℂ) else 0)) =
      (xvCentered q B C z*xvCentered q B C w)*
      ((if xvPairForm z=(n:ZMod q) then (1:ℂ) else 0)*
      (if xvPairForm w=(n:ZMod q) then (1:ℂ) else 0)) := by ring
  change (∑ n ∈ range q, (xvCentered q B C z * (if xvPairForm z=(n:ZMod q) then 1 else 0)) * (xvCentered q B C w * (if xvPairForm w=(n:ZMod q) then 1 else 0))) = _
  simp_rw [he,← mul_sum,xvCollision_indicator,mul_ite,mul_one,mul_zero]
  by_cases hh : xvPairForm z=xvPairForm w
  · rw [ite_eq_left hh,ite_eq_left (show xvHit (xvVecPair.symm (z,w)) from hh)]
    rfl
  · rw [ite_eq_right hh,ite_eq_right (show ¬xvHit (xvVecPair.symm (z,w)) from hh)]

end S24
end

end XVEnergyPart

section XVCompletionPart

noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

def xvFourCoeff (q : ℕ) [NeZero q] (B C : Finset ℕ) (h : Vec (ZMod q)) : ℂ :=
  xvPairCoeff q B C (h 0,h 1)*xvPairCoeff q B C (h 2,h 3)

lemma xvCentered_product (q : ℕ) [NeZero q] (B C : Finset ℕ) (x : Vec (ZMod q)) :
    xvCentered q B C (x 0,x 1)*xvCentered q B C (x 2,x 3) =
      ∑ h : Vec (ZMod q), xvFourCoeff q B C h * ZMod.stdAddChar (∑ i,h i*x i) := by
  rw [xvCentered_inv,xvCentered_inv,sum_mul]
  simp_rw [mul_sum]
  conv_rhs => rw [← (xvVecPair.symm).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have he : ∑ i, xvVecPair.symm (a,b) i*x i =
      (a.1*x 0+a.2*x 1)+(b.1*x 2+b.2*x 3) := by
    rw [Fin.sum_univ_four]
    change a.1*x 0+a.2*x 1+b.1*x 2+b.2*x 3=_
    ring
  rw [he,show xvFourCoeff q B C (xvVecPair.symm (a,b))=xvPairCoeff q B C a*xvPairCoeff q B C b from rfl]
  simp only [AddChar.map_add_eq_mul]
  ring

lemma xvCompletion_eq (q : ℕ) [NeZero q] (B C : Finset ℕ) :
    (∑ n ∈ range q, (‖V q (B ×ˢ C) (fun _ => 1) n‖^2:ℂ)) =
      ∑ h : Vec (ZMod q), xvFourCoeff q B C h*xvFKernel q h := by
  rw [xvEnergy_center]
  simp_rw [xvCentered_product]
  have he (x : Vec (ZMod q)) :
      (if xvHit x then ∑ h : Vec (ZMod q), xvFourCoeff q B C h*ZMod.stdAddChar (∑ i,h i*x i) else 0) =
        ∑ h : Vec (ZMod q), xvFourCoeff q B C h *
          (if xvHit x then ZMod.stdAddChar (∑ i,h i*x i) else 0) := by
    by_cases hx : xvHit x <;> simp [hx]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum,xvFKernel]

lemma xvCompletion_bound (q : ℕ) [NeZero q] (B C : Finset ℕ) :
    ∑ n ∈ range q, ‖V q (B ×ˢ C) (fun _ => 1) n‖^2 ≤
      ∑ h : Vec (ZMod q), ‖xvFourCoeff q B C h‖ * ‖xvFKernel q h‖ := by
  have he := congrArg norm (xvCompletion_eq q B C)
  have hcast : (∑ n ∈ range q, (‖V q (B ×ˢ C) (fun _ => 1) n‖^2:ℂ)) =
      ((∑ n ∈ range q, ‖V q (B ×ˢ C) (fun _ => 1) n‖^2:ℝ):ℂ) := by push_cast; rfl
  rw [hcast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at he
  rw [he]
  exact (norm_sum_le _ _).trans_eq (by simp)

lemma xvFourCoeff_sum (q d : ℕ) [NeZero q] (B C : Finset ℕ) :
    ∑ h : Vec (ZMod q), (if ∀ i, d ∣ (h i).val then ‖xvFourCoeff q B C h‖ else 0) =
      (∑ a : XVPair q, if d ∣ a.1.val ∧ d ∣ a.2.val then ‖xvPairCoeff q B C a‖ else 0)^2 := by
  rw [← (xvVecPair.symm).sum_comp,Fintype.sum_prod_type,pow_two,sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have he : (∀ i, d ∣ (xvVecPair.symm (a,b) i).val) ↔
      (d ∣ a.1.val ∧ d ∣ a.2.val) ∧ (d ∣ b.1.val ∧ d ∣ b.2.val) := by
    constructor
    · intro hh
      exact ⟨⟨hh 0,hh 1⟩,⟨hh 2,hh 3⟩⟩
    · rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩⟩ i
      fin_cases i <;> assumption
  simp only [he]
  change (if (d ∣ a.1.val ∧ d ∣ a.2.val) ∧ (d ∣ b.1.val ∧ d ∣ b.2.val) then
      ‖xvPairCoeff q B C a*xvPairCoeff q B C b‖ else 0) = _
  by_cases ha' : d ∣ a.1.val ∧ d ∣ a.2.val <;>
      by_cases hb' : d ∣ b.1.val ∧ d ∣ b.2.val <;> simp [ha',hb']

end S24
end

end XVCompletionPart

section XVPairL1Part

noncomputable section
open Finset
open scoped Classical Real
namespace S24

def xvNZ (q d : ℕ) [NeZero q] (B : Finset ℕ) : ℝ :=
  ∑ h ∈ (univ : Finset (ZMod q)).filter (fun h => h ≠ 0 ∧ d ∣ h.val),
    ‖xvSegCoeff q B h‖

def xvZero (q : ℕ) [NeZero q] (B : Finset ℕ) : ℝ := ‖xvSegCoeff q B 0‖

def xvPairL1 (q d : ℕ) [NeZero q] (B C : Finset ℕ) : ℝ :=
  ∑ a : XVPair q, if d ∣ a.1.val ∧ d ∣ a.2.val then ‖xvPairCoeff q B C a‖ else 0

lemma xvNZ_nonneg (q d : ℕ) [NeZero q] (B : Finset ℕ) : 0 ≤ xvNZ q d B :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma xvPairL1_nonneg (q d : ℕ) [NeZero q] (B C : Finset ℕ) : 0 ≤ xvPairL1 q d B C := by
  unfold xvPairL1
  apply sum_nonneg
  intro x hx
  split <;> positivity

lemma xvPairL1_eq (q d : ℕ) [NeZero q] (B C : Finset ℕ) :
    xvPairL1 q d B C = xvZero q B*xvNZ q d C + xvNZ q d B*xvZero q C + xvNZ q d B*xvNZ q d C := by
  unfold xvPairL1 xvZero xvNZ
  rw [Fintype.sum_prod_type,sum_filter,sum_filter]
  let z (D : Finset ℕ) (h : ZMod q) := if h=0 then ‖xvSegCoeff q D h‖ else 0
  let nz (D : Finset ℕ) (h : ZMod q) := if h≠0 ∧ d ∣ h.val then ‖xvSegCoeff q D h‖ else 0
  have hz (D : Finset ℕ) : ∑ h : ZMod q, z D h = ‖xvSegCoeff q D 0‖ := by simp [z]
  have he (a b : ZMod q) :
      (if d ∣ a.val ∧ d ∣ b.val then ‖xvPairCoeff q B C (a,b)‖ else 0) =
        z B a*nz C b+nz B a*z C b+nz B a*nz C b := by
    by_cases ha : a=0 <;> by_cases hb : b=0 <;>
      by_cases hda : d ∣ a.val <;> by_cases hdb : d ∣ b.val <;>
      simp_all [xvPairCoeff,z,nz]
  simp_rw [he,sum_add_distrib,← mul_sum,← sum_mul,hz]
  rfl

lemma xvZero_bound (q L a u P : ℕ) [NeZero q] (hP : 1 ≤ P) (hu : u ≤ P) :
    xvZero q (seg L a u) ≤ 2*(P:ℝ)/(q:ℝ) := by
  unfold xvZero
  rw [xvCoeff_zero,norm_div]
  simp only [Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard : (seg L a u).card ≤ u+1 := by unfold seg; exact (card_filter_le _ _).trans_eq (card_range _)
  have h : (seg L a u).card ≤ 2*P := by omega
  exact_mod_cast h

lemma xvPairL1_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q L a b u v P d : ℕ) [NeZero q],
      1 ≤ L → q.Coprime L → 1 ≤ P → u ≤ P → v ≤ P → 1 ≤ d → d ∣ q →
      xvPairL1 q d (seg L a u) (seg L b v) ≤ C*(q:ℝ)^(2*ε)*((P:ℝ)+(q:ℝ))/((q:ℝ)*(d:ℝ)) := by
  obtain ⟨C,hC,hCbound⟩ := xvProgressionL1 ε hε
  refine ⟨4*C+C^2,by positivity,fun q L a b u v P d _ hL hcop hP hu hv hd hdq => ?_⟩
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1:ℝ)≤q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hd0 : (0:ℝ)<d := by linarith
  have hQ : 1 ≤ (q:ℝ)^ε := Real.one_le_rpow hq1 hε.le
  have hR : (q:ℝ)^ε ≤ (q:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hA := hCbound q L a u d hL hcop hd hdq
  have hB := hCbound q L b v d hL hcop hd hdq
  change xvNZ q d (seg L a u) ≤ _ at hA
  change xvNZ q d (seg L b v) ≤ _ at hB
  have hzA := xvZero_bound q L a u P hP hu
  have hzB := xvZero_bound q L b v P hP hv
  rw [xvPairL1_eq]
  calc
    _ ≤ (2*(P:ℝ)/q)*(C*(q:ℝ)^ε/d)+(C*(q:ℝ)^ε/d)*(2*(P:ℝ)/q)+
        (C*(q:ℝ)^ε/d)*(C*(q:ℝ)^ε/d) := by
      exact add_le_add (add_le_add (mul_le_mul hzA hB (xvNZ_nonneg q d _) (by positivity))
        (mul_le_mul hA hzB (norm_nonneg _) (by positivity)))
        (mul_le_mul hA hB (xvNZ_nonneg q d _) (by positivity))
    _ = 4*C*(q:ℝ)^ε*(P:ℝ)/((q:ℝ)*(d:ℝ)) + C^2*(q:ℝ)^(2*ε)/((d:ℝ)^2) := by
      rw [show 2*ε=ε+ε by ring,Real.rpow_add hq]
      ring
    _ ≤ 4*C*(q:ℝ)^(2*ε)*(P:ℝ)/((q:ℝ)*(d:ℝ)) + C^2*(q:ℝ)^(2*ε)/(d:ℝ) := by
      apply add_le_add
      · gcongr
      · apply div_le_div_of_nonneg_left (by positivity) hd0
        nlinarith
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = 4*C*(q:ℝ)^(2*ε)*(P:ℝ) + C^2*(q:ℝ)^(2*ε)*(q:ℝ) := by field_simp
        _ ≤ _ := by
          have h₁ : 0 ≤ 4*C*(q:ℝ)^(2*ε)*(q:ℝ) := by positivity
          have h₂ : 0 ≤ C^2*(q:ℝ)^(2*ε)*(P:ℝ) := by positivity
          linarith only [h₁,h₂]

end S24
end

end XVPairL1Part

section XVMinorPart

noncomputable section
open Finset
open scoped Classical Real
namespace S24
open S24Cone

lemma xvMinor_divisor {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.Coprime (6*577) → ∀ B D : Finset ℕ,
      ∑ n ∈ range q, ‖V q (B ×ˢ D) (fun _ => 1) n‖^2 ≤
        C*(q:ℝ)^(3+ε)*(xvRad q:ℝ)⁻¹ *
          ∑ d ∈ (xvRad q).divisors, (d:ℝ)*(xvPairL1 q d B D)^2 := by
  obtain ⟨C,hC,hker⟩ := xvFKernel_eps hε
  refine ⟨C,hC,fun q _ hc B D => ?_⟩
  apply (xvCompletion_bound q B D).trans
  let A := C*(q:ℝ)^(3+ε)*(xvRad q:ℝ)⁻¹
  calc
    _ ≤ ∑ h : Vec (ZMod q), ‖xvFourCoeff q B D h‖ *
        (A*∑ d ∈ (xvRad q).divisors, if ∀ i, d ∣ (h i).val then (d:ℝ) else 0) := by
      exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hker q hc h) (norm_nonneg _)
    _ = _ := by
      change _ = A * ∑ d ∈ (xvRad q).divisors, (d:ℝ)*(xvPairL1 q d B D)^2
      have he (h : Vec (ZMod q)) (d : ℕ) :
          ‖xvFourCoeff q B D h‖ * (A*(if ∀ i, d ∣ (h i).val then (d:ℝ) else 0)) =
            A*((d:ℝ)*(if ∀ i, d ∣ (h i).val then ‖xvFourCoeff q B D h‖ else 0)) := by
        split <;> simp_all; ring
      simp_rw [mul_sum,he]
      rw [sum_comm]
      simp_rw [← mul_sum,xvFourCoeff_sum]
      rfl

theorem minor_bound : MinorBound := by
  intro L hL hLd ε hε
  let δ := ε/6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hker⟩ := xvMinor_divisor hδ
  obtain ⟨K,hK,hpair⟩ := xvPairL1_bound hδ
  obtain ⟨D,hD,hdiv⟩ := bxDivisorBound hδ
  refine ⟨C*K^2*D,by positivity,fun q P a b u v hq hc hP hu hv => ?_⟩
  let : NeZero q := ⟨by omega⟩
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr0 : 0 < (xvRad q:ℝ) := by exact_mod_cast xvRad_pos q
  have hc' := hc.of_dvd_right hLd
  have hdiv' : ((xvRad q).divisors.card:ℝ) ≤ D*(q:ℝ)^δ := by
    refine (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) (xvRad_dvd q)))).trans (hdiv q (NeZero.ne q))
  let B := seg L a u
  let E := seg L b v
  have hsum : ∑ d ∈ (xvRad q).divisors, (d:ℝ)*(xvPairL1 q d B E)^2 ≤
      D*(q:ℝ)^δ * (K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2) := by
    calc
      _ ≤ ∑ d ∈ (xvRad q).divisors, K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2 := by
        apply sum_le_sum
        intro d hd
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdreal : 0 < (d:ℝ) := by exact_mod_cast hdpos
        have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hdpos
        have hdq := (Nat.dvd_of_mem_divisors hd).trans (xvRad_dvd q)
        have hp := hpair q L a b u v P d hL hc hP hu hv hdpos hdq
        change xvPairL1 q d B E ≤ _ at hp
        calc
          _ ≤ (d:ℝ)*(K*(q:ℝ)^(2*δ)*((P:ℝ)+q)/((q:ℝ)*d))^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xvPairL1_nonneg _ _ _ _) hp 2) (by positivity)
          _ = (K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2)/(d:ℝ) := by field_simp
          _ ≤ _ := div_le_self (by positivity) hd1
      _ = ((xvRad q).divisors.card:ℝ)*(K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv' (by positivity)
  change ∑ n ∈ range q, ‖V q (B ×ˢ E) (fun _ => 1) n‖^2 ≤
    C*K^2*D*(q:ℝ)^(1+ε)*((P:ℝ)+q)^2/(xvRad q:ℝ)
  calc
    _ ≤ C*(q:ℝ)^(3+δ)*(xvRad q:ℝ)⁻¹ * ∑ d ∈ (xvRad q).divisors, (d:ℝ)*(xvPairL1 q d B E)^2 :=
      hker q hc' B E
    _ ≤ C*(q:ℝ)^(3+δ)*(xvRad q:ℝ)⁻¹ * (D*(q:ℝ)^δ * (K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hq0.le]
      norm_num only [Nat.cast_ofNat]
      rw [show 2*δ*(2:ℝ)=4*δ by ring]
      have hpow : (q:ℝ)^(3+δ)*(q:ℝ)^δ*(q:ℝ)^(4*δ) =
          (q:ℝ)^(1+ε)*(q:ℝ)^2 := by
        rw [← Real.rpow_add hq0,← Real.rpow_add hq0,← Real.rpow_natCast,← Real.rpow_add hq0]
        congr 1
        dsimp [δ]
        ring
      calc
        _ = C*K^2*D*((P:ℝ)+q)^2/((xvRad q:ℝ)*(q:ℝ)^2)*
            ((q:ℝ)^(3+δ)*(q:ℝ)^δ*(q:ℝ)^(4*δ)) := by field_simp
        _ = _ := by rw [hpow]; field_simp

end S24
end

end XVMinorPart
