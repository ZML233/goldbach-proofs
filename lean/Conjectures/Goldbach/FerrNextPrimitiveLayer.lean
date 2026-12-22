import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Conductor filtration by reduction of units, followed by character orthogonality.
The collision argument applies to any subset of the units.
-/

noncomputable section
namespace PL
open Finset
open scoped Classical

theorem level {N d:ℕ} [NeZero N] [NeZero d] (hd:d∣N)
    (f:DirichletCharacter ℂ N→ℝ) :
    (∑ χ:DirichletCharacter ℂ N with χ.conductor∣d,f χ) =
      ∑ χ:DirichletCharacter ℂ d,f (DirichletCharacter.changeLevel hd χ) := by
  have h : (univ.filter (fun χ:DirichletCharacter ℂ N => χ.conductor∣d)) =
      univ.image (DirichletCharacter.changeLevel (R:=ℂ) hd) := by
    ext χ
    rw [mem_filter,mem_image,χ.mem_conductorSet_iff_conductor_dvd hd |>.symm]
    constructor
    · rintro ⟨_,_,ψ,hψ⟩
      exact ⟨ψ,mem_univ _,hψ.symm⟩
    · rintro ⟨ψ,_,rfl⟩
      exact ⟨mem_univ _,hd,ψ,rfl⟩
  rw [h,sum_image (DirichletCharacter.changeLevel_injective hd).injOn]

theorem value {N d:ℕ} [NeZero N] [NeZero d] (hd:d∣N)
    (χ:DirichletCharacter ℂ d) (a:(ZMod N)ˣ) :
    DirichletCharacter.changeLevel hd χ (a:ZMod N)=χ (↑(ZMod.unitsMap hd a):ZMod d) := by
  simp [DirichletCharacter.changeLevel_def]

end PL
end

noncomputable section
namespace PL
open Finset
open scoped Classical

theorem layer {N d:ℕ} [NeZero N] (hd:d∣N) (f:DirichletCharacter ℂ N→ℝ) :
    (∑ χ:DirichletCharacter ℂ N with χ.conductor=d,f χ)+
    (∑ e∈d.properDivisors,∑ χ:DirichletCharacter ℂ N with χ.conductor=e,f χ) =
    ∑ χ:DirichletCharacter ℂ N with χ.conductor∣d,f χ := by
  have hd0 : d ≠ 0 := fun h => NeZero.ne N (zero_dvd_iff.mp (h ▸ hd))
  rw [← sum_insert (f:=fun e => ∑ χ:DirichletCharacter ℂ N with χ.conductor=e,f χ) (Nat.self_notMem_properDivisors (n:=d)), Nat.insert_self_properDivisors hd0]
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun χ _ => by simp only [sum_ite_eq, Nat.mem_divisors, hd0, ne_eq, not_false_eq_true, and_true]

end PL
end

noncomputable section
namespace PL
open Finset
open scoped Classical
variable {N d:ℕ} [NeZero N] [NeZero d]
omit [NeZero d] in
lemma repr (hd:d∣N) (a:(ZMod N)ˣ) :
    (↑(ZMod.unitsMap hd a):ZMod d).val = (a:ZMod N).val % d := by
  change (ZMod.castHom hd (ZMod d) (a:ZMod N)).val = _
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

lemma delta (hd:d∣N) (a b:(ZMod N)ˣ) :
    (∑ χ:DirichletCharacter ℂ d,star (χ (↑(ZMod.unitsMap hd a):ZMod d)) *
      χ (↑(ZMod.unitsMap hd b):ZMod d)) =
    if (b:ZMod N).val % d=(a:ZMod N).val % d then (d.totient:ℂ) else 0 := by
  let u:=ZMod.unitsMap hd a
  let v:=ZMod.unitsMap hd b
  have he (χ:DirichletCharacter ℂ d) : star (χ (u:ZMod d))=χ (u:ZMod d)⁻¹ := by
    rw [← MulChar.star_apply,MulChar.star_eq_inv,MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
  change (∑ χ:DirichletCharacter ℂ d, star (χ (u:ZMod d))*χ (v:ZMod d))= _
  simp_rw [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  have e : (u:ZMod d)=(v:ZMod d) ↔ (b:ZMod N).val % d=(a:ZMod N).val % d := by
    rw [←repr hd a,←repr hd b,eq_comm]
    exact ⟨fun h => by rw [show (↑(ZMod.unitsMap hd b):ZMod d)=(↑(ZMod.unitsMap hd a):ZMod d) from h],
      fun h => by simpa only [ZMod.natCast_zmod_val] using congrArg (fun x:ℕ => (x:ZMod d)) h⟩
  simp only [←e]

theorem energy (hd:d∣N) (P:Finset (ZMod N)ˣ) :
    (∑ χ:DirichletCharacter ℂ d,‖∑ a∈P,χ (↑(ZMod.unitsMap hd a):ZMod d)‖^2) =
      (d.totient:ℝ)*∑ a∈P, ((P.filter (fun b:(ZMod N)ˣ=>(b:ZMod N).val % d=(a:ZMod N).val % d)).card:ℝ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast]
  have aux (x:ℂ) : (↑‖x‖:ℂ)^2=star x*x := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,mul_comm,Complex.star_def,Complex.mul_conj]
  simp_rw [aux,star_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _=>?_
  rw [sum_comm]
  simp_rw [delta hd]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
end PL
end

open PL Finset in
theorem Conjectures.Goldbach.FerrNextPrimitiveLayer : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ d : ℕ, d ∣ N → (∑ χ ∈ X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor = d), ‖S χ‖^2) + (∑ e ∈ d.properDivisors, ∑ χ ∈ X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor = e), ‖S χ‖^2) = (d.totient : ℝ) * ∑ u ∈ P, (B d u : ℝ))) := by
  classical
  intro N nz _ _ P X S D B d hd
  let : NeZero d:=⟨fun h=> NeZero.ne N (zero_dvd_iff.mp (h ▸ hd))⟩
  have red : (∑ χ∈D d,‖S χ‖^2) = ∑ χ:DirichletCharacter ℂ d,‖S (DirichletCharacter.changeLevel hd χ)‖^2 := PL.level hd (fun χ=>‖S χ‖^2)
  refine (PL.layer hd (fun χ=>‖S χ‖^2)).trans (red.trans ?_)
  unfold S
  simp_rw [PL.value]
  rw [PL.energy hd P]
  unfold B
  congr 1
  refine sum_congr rfl fun u hu=>?_
  have hcoe : (do let a ← P; pure (a:ZMod N) : Finset (ZMod N)) = P.image (fun a:(ZMod N)ˣ => (a:ZMod N)) := by
    ext b
    simp
  rw [hcoe]
  change (_:ℝ) = ↑(((P.image (fun a:(ZMod N)ˣ => (a:ZMod N))).filter (fun a:ZMod N => a.val % d = (u:ZMod N).val % d)).card)
  rw [filter_image,card_image_of_injective _ Units.val_injective]
