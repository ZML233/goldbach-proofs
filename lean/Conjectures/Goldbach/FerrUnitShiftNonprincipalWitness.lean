import Mathlib
import Conjectures.Goldbach.MultiplicativeLargeSieve

section
noncomputable section
namespace FU
open Finset
open scoped Classical
open Conjectures.Goldbach.MultiplicativeLargeSieve_aux
variable (N : ℕ) [NeZero N]

def f (a : (ZMod N)ˣ) : ℂ := if Nat.Prime (a : ZMod N).val then (1 : ℂ) else 0
def F (χ : DirichletCharacter ℂ N) : ℂ := ∑ a : (ZMod N)ˣ, f N a * χ (a : ZMod N)
def T (η : DirichletCharacter ℂ N) : ℂ :=
  ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F N χ) * F N (χ * η)


omit [NeZero N] in
lemma star_f (a : (ZMod N)ˣ) : star (f N a) = f N a := by
  unfold f
  split <;> simp

lemma orthF (a : (ZMod N)ˣ) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F N χ) * χ (a : ZMod N)) =
      (N.totient : ℂ) * f N (-a) := by
  unfold F
  simp_rw [star_sum, star_mul, star_f, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  have he (χ : DirichletCharacter ℂ N) (b : (ZMod N)ˣ) :
      χ (-1) * (star (χ (b : ZMod N)) * f N b) * χ (a : ZMod N) =
      f N b * (star (χ (b : ZMod N)) * χ ((-a : (ZMod N)ˣ) : ZMod N)) := by
    rw [show ((-a : (ZMod N)ˣ) : ZMod N) = -1 * (a : ZMod N) by simp, map_mul]
    ring
  simp_rw [he, ← mul_sum, charOrthUnits]
  simp [mul_ite, mul_comm]

theorem valT (η : DirichletCharacter ℂ N) : T N η =
    (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, f N a * f N (-a) * η (a : ZMod N) := by
  have he (χ : DirichletCharacter ℂ N) :
      χ (-1) * star (F N χ) * F N (χ * η) =
      ∑ a : (ZMod N)ˣ, f N a * η (a : ZMod N) * (χ (-1) * star (F N χ) * χ (a : ZMod N)) := by
    unfold F
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [MulChar.mul_apply]
    ring
  unfold T
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← mul_sum, orthF]
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by ring

end FU
end
end

section
open Finset Conjectures.Goldbach.MultiplicativeLargeSieve_aux
namespace FU
theorem pointwise (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    (∑ η : DirichletCharacter ℂ N, star (η (a : ZMod N)) * T N η) =
      (N.totient : ℂ)^2 * f N a * f N (-a) := by
  classical
  have he (η : DirichletCharacter ℂ N) :
      star (η (a : ZMod N)) * T N η =
        ∑ b : (ZMod N)ˣ, (N.totient:ℂ) * (f N b * f N (-b)) *
          (star (η (a:ZMod N)) * η (b:ZMod N)) := by
    rw [valT, mul_sum, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← mul_sum, charOrthUnits]
  simp [mul_ite]
  ring
end FU
end

section
noncomputable section
namespace FU
open Finset
open scoped Classical

theorem nonzero_even (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N)
    (h : T N η ≠ 0) : η (-1) = 1 := by
  apply (mul_eq_right₀ h).mp
  rw [valT,mul_left_comm, mul_sum (s := univ) (a := η (-1))]
  congr 1
  refine sum_equiv (Equiv.neg _) (by simp) fun a _ => ?_
  simp only [Equiv.neg_apply,neg_neg]
  rw [show ((-a : (ZMod N)ˣ) : ZMod N) = -1 * (a : ZMod N) by simp,map_mul]
  ring

end FU
end
end

section
noncomputable section
namespace FU
open Finset
open scoped Classical
variable (N : ℕ) [NeZero N]

private lemma neg_units (hN : 4 ≤ N) (a : (ZMod N)ˣ) :
    (a : ZMod N).val + ((-a : (ZMod N)ˣ) : ZMod N).val = N := by
  have : Fact (1 < N) := ⟨by omega⟩
  have : NeZero (a : ZMod N) := ⟨a.ne_zero⟩
  rw [show ((-a : (ZMod N)ˣ) : ZMod N) = -(a : ZMod N) from rfl,
    ZMod.val_neg_of_ne_zero]
  exact Nat.add_sub_of_le (ZMod.val_lt _).le

private lemma rep_of_t (hN : 4 ≤ N) (η : DirichletCharacter ℂ N) (he : T N η ≠ 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p+q=N := by
  by_contra h
  apply he
  rw [valT]
  suffices (∑ a : (ZMod N)ˣ, f N a * f N (-a) * η (a : ZMod N)) = 0 by
    rw [this,mul_zero]
  refine sum_eq_zero fun a _ => ?_
  unfold f
  split
  · rename_i hp
    split
    · rename_i hq
      exfalso
      have hcop : (a : ZMod N).val.Coprime N :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact a.isUnit)
      have heq := neg_units N hN a
      have hc : (a : ZMod N).val.Coprime ((-a : (ZMod N)ˣ) : ZMod N).val := by
        apply Nat.coprime_add_self_right.mp
        rw [add_comm,heq]
        exact hcop
      exact h ⟨_,_,hp,hq,(Nat.coprime_primes hp hq).mp hc,heq⟩
    · simp
  · simp

private lemma inv_constant (h : ∀ η : DirichletCharacter ℂ N, η ≠ 1 → T N η = 0)
    (a : (ZMod N)ˣ) :
    (N.totient:ℂ)^2 * f N a * f N (-a) = T N 1 := by
  rw [← pointwise]
  rw [sum_eq_single (1:DirichletCharacter ℂ N)]
  · rw [MulChar.one_apply_coe,star_one,one_mul]
  · exact fun η _ hη => by rw [h η hη,mul_zero]
  · simp

theorem nonprincipal_witness (hN : 4 ≤ N) :
    (∃ η : DirichletCharacter ℂ N, η ≠ 1 ∧ η (-1) = 1 ∧ T N η ≠ 0) ↔
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p+q=N := by
  constructor
  · rintro ⟨η,_,_,he⟩
    exact rep_of_t N hN η he
  rintro ⟨p,q,hp,hq,hne,he⟩
  by_contra h
  have hall : ∀ η : DirichletCharacter ℂ N, η ≠ 1 → T N η = 0 := by
    intro η hη
    by_contra h'
    exact h ⟨η,hη,nonzero_even N η h',h'⟩
  have : Fact (1 < N) := ⟨by omega⟩
  have h1 : f N 1 = 0 := by simp [f,ZMod.val_one,Nat.not_prime_one]
  have hz := inv_constant N hall 1
  rw [h1,mul_zero,zero_mul] at hz
  have hc : p.Coprime N := by
    have ht := Nat.coprime_add_self_right.mpr ((Nat.coprime_primes hp hq).mpr hne)
    rwa [add_comm,he] at ht
  let a := ZMod.unitOfCoprime p hc
  have hv : (a : ZMod N).val = p := by
    have := hq.pos
    rw [show (a:ZMod N) = (p:ZMod N) from ZMod.coe_unitOfCoprime _ _,ZMod.val_natCast_of_lt (by omega)]
  have hv' : ((-a : (ZMod N)ˣ) : ZMod N).val = q := by
    have := neg_units N hN a
    omega
  have ha : f N a = 1 := by simp [f,hv,hp]
  have ha' : f N (-a) = 1 := by rw [f,hv',ite_eq_left hq]
  have hs := inv_constant N hall a
  rw [ha,ha',mul_one,mul_one,← hz] at hs
  have hn : (N.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega)).ne'
  exact (pow_ne_zero 2 hn) hs

end FU
end

theorem Conjectures.Goldbach.FerrUnitShiftNonprincipalWitness : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      let f := fun a : (ZMod N)ˣ => if Nat.Prime (a : ZMod N).val then (1 : ℂ) else 0
      let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, f a * χ (a : ZMod N)
      let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
      (∃ η : DirichletCharacter ℂ N, η ≠ 1 ∧ η (-1) = 1 ∧ T η ≠ 0) ↔ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ p + q = N)) := by
  intro N _ hN _
  exact FU.nonprincipal_witness N hN
end
