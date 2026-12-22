import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeCRTPair
import Conjectures.Goldbach.FerrLagBalancedClass.WheelOrbit

/- Factor the activity of a fixed exponent parity. As in Goldbach
   Proofs CRTActive, all auxiliary periods are coprime to the first
   period, which here is even. -/
noncomputable section
open Finset Five.Aux Five.Contract GBLin.Alias
open scoped BigOperators Classical
namespace LagBalanced.Pivot
open LagBalanced.Moment

variable {Q d A e : ℕ}

def index (d : ℕ) (b : Bool) (i : Fin d) : Fin (2*d) :=
  ⟨b.toNat+2*i.val, by cases b <;> simp; omega⟩

def split (d : ℕ) : (Bool × Fin d) ≃ Fin (2*d) :=
  Equiv.ofBijective (fun p => index d p.1 p.2) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have hv := congrArg Fin.val h
    cases b <;> cases c <;> simp [index,Fin.ext_iff] at hv ⊢ <;> omega)

theorem index_val (d : ℕ) (b : Bool) (i : Fin d) :
    (index d b i).val = b.toNat + 2*i.val := rfl

theorem index_par (d : ℕ) (b : Bool) (i : Fin d) :
    (index d b i).val % 2 = b.toNat := by rw [index_val]; cases b <;> simp

theorem pow_index (Q d : ℕ) (b : Bool) (i : Fin d) :
    (2:ZMod Q)^(index d b i).val = pos Q d b i := by
  rw [index_val,pow_add,pow_mul,show (2:ZMod Q)^2 = 4 by norm_num,pos]

def flag (Q d : ℕ) (b : Bool) (x : ZMod Q) (i : Fin d) : ℝ :=
  if i.val % 2 = b.toNat ∧ IsUnit (x - 2^i.val) then 1 else 0

def cut (Q d : ℕ) (b : Bool) (x : ZMod Q) : ℝ :=
  (Q:ℝ) / Q.totient * (𝔼 i, flag Q d b x i)

theorem cut_prod (h : Q.Coprime A) (hd : d.Coprime e) (he : 2 ∣ d)
    (hQ : 2^d ≡ 1 [MOD Q]) (hA : 2^e ≡ 1 [MOD A]) (z : ZMod (Q*A)) (b : Bool) :
    cut (Q*A) (d*e) b z = cut Q d b (ZMod.chineseRemainder h z).1 *
      active A e (ZMod.chineseRemainder h z).2 := by
  unfold cut flag active
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
    mul_mul_mul_comm ((Q:ℝ) / Q.totient) (𝔼 i : Fin d,
      if i.val % 2 = b.toNat ∧ IsUnit ((ZMod.chineseRemainder h z).1 - 2^i.val) then (1:ℝ) else 0)]
  congr 1
  rw [Fintype.expect_mul_expect, ← expect_product', univ_product_univ]
  refine Fintype.expect_equiv (labelCRT hd) _ _ fun i => ?_
  have hp : (labelCRT hd i).1.val % 2 = i.val % 2 := by
    rw [labelCRT_fst,Nat.mod_mod_of_dvd _ he]
  simp only [unit_sub_pow_iff h hd hQ hA z i,hp]
  split_ifs <;> norm_num <;> tauto

def lift (h : Nat.Coprime 3 Q) (p : ZMod 3) (b : Bool) (x : ZMod Q) : ZMod (3*Q) :=
  (ZMod.chineseRemainder h).symm (p+2^b.toNat,x)

theorem lift_unit (h : Nat.Coprime 3 Q) {p : ZMod 3} (hp : p ≠ 0)
    (x : ZMod Q) (b : Bool) (i : Fin d) :
    IsUnit (lift h p b x - 2^(index d b i).val) ↔ IsUnit (x - pos Q d b i) := by
  have h3 : (2:ZMod 3)^(index d b i).val = 2^b.toNat := by
    rw [index_val,pow_add,pow_mul, show (2:ZMod 3)^2 = 1 by decide,one_pow,mul_one]
  rw [← isUnit_map_iff (ZMod.chineseRemainder h), map_sub, lift,
    RingEquiv.apply_symm_apply, map_pow,map_ofNat,Prod.isUnit_iff]
  change IsUnit (p + 2^b.toNat - (2:ZMod 3)^(index d b i).val) ∧
    IsUnit (x - (2:ZMod Q)^(index d b i).val) ↔ _
  rw [h3, pow_index, add_sub_cancel_right]
  exact and_iff_right (isUnit_iff_ne_zero.mpr hp)

theorem cut_lift [NeZero Q] (h : Nat.Coprime 3 Q) {p : ZMod 3} (hp : p ≠ 0)
    (x : ZMod Q) (b : Bool) :
    cut (3*Q) (2*d) b (lift h p b x) = 3/4 * sideD Q d b x := by
  let f := flag (3*Q) (2*d) b (lift h p b x)
  let g (i : Fin d) : ℝ := if IsUnit (x - pos Q d b i) then 1 else 0
  have he : (𝔼 i, f i) = (𝔼 i, g i) / 2 := by
    have hh : (𝔼 t : Bool × Fin d, f (index d t.1 t.2)) = 𝔼 i, f i :=
      Fintype.expect_equiv (split d) _ _ (fun _ => rfl)
    rw [← hh, prod_mean]
    have hf (a : Bool) (i : Fin d) : f (index d a i) = if a = b then g i else 0 := by
      by_cases h' : a = b
      · subst a; simp [f,flag,g,index_par,lift_unit h hp]
      have hn : a.toNat ≠ b.toNat := by cases a <;> cases b <;> simp at h' ⊢
      simp [f,flag,h',index_par,hn]
    simp_rw [hf]
    rw [expect_eq_sum_div_card,Fintype.sum_bool,card_univ,Fintype.card_bool]
    cases b <;> simp
  have hv : sideD Q d b x = (Q:ℝ) / Q.totient * 𝔼 i, g i := by
    rw [sideD,d2,mul_expect]
    refine expect_congr rfl fun i _ => ?_
    by_cases hu : IsUnit (x - pos Q d b i) <;> simp [baseWeight,g,hu]
  change ((3*Q:ℕ):ℝ) / (3*Q).totient * (𝔼 i, f i) = _
  rw [he,hv,Nat.totient_mul h,show (3:ℕ).totient = 2 by decide]
  push_cast
  ring

end LagBalanced.Pivot
