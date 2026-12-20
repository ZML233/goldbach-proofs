import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDHorizontalIff
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDTrans
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDProjBasic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassD
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDTransverse

/- PassMaskBase -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

def meekSpace (j : Fin K) : Submodule ℂ_[2] A.FormsP := {
  carrier := {x | ∀ s a T (u : Index (Var n)), (x (s,a,T)).coeff (expn u) ≠ 0 → A.meek s T u j}
  zero_mem' := fun _ _ _ _ h => False.elim (h rfl), add_mem' := by
    intro x y hx hy s a T u h
    change (x (s,a,T)).coeff (expn u) + (y (s,a,T)).coeff (expn u) ≠ 0 at h
    by_cases he : (x (s,a,T)).coeff (expn u) = 0
    · rw [he,zero_add] at h
      exact hy s a T u h
    exact hx s a T u he
  smul_mem' := by
    intro c x hx s a T u h
    rw [Pi.smul_apply,coeff_smul] at h
    exact hx s a T u (fun he => h (by rw [he,smul_zero])) }

theorem meek_all (x : A.FormsP) : A.low_poly x ↔ ∀ j, x ∈ A.meekSpace j :=
  ⟨fun h j s a T u hu => h s a T u hu j,fun h s a T u hu j => h j s a T u hu⟩

theorem meek_atom (s : A.FaceT) (a : MonicBase.Tag N) (T : Finset (Fin n))
    (u : Index (Var n)) (j : Fin K) (h : A.meek s T u j) :
    atom (s,a,T) u ∈ A.meekSpace j := by
  intro v b W e he
  rw [atom_coefficient] at he
  have heq : (v,b,W) = (s,a,T) ∧ u = e := of_not_not fun hh => he (ite_eq_right hh)
  obtain ⟨h₁,h₂⟩ := heq
  obtain ⟨rfl,rfl,rfl⟩ : v = s ∧ b = a ∧ W = T := by simpa using h₁
  exact h₂ ▸ h

abbrev Criteria := A.Tag → Index (Var n) → Prop

def maskCoords (p : A.Criteria) : Module.End ℂ_[2] A.FormsP :=
  columns (fun b u => if p b u then atom b u else 0)

theorem maskCoords_atom (p : A.Criteria) (t : A.Tag) (u : Index (Var n)) :
    A.maskCoords p (atom t u) = if p t u then atom t u else 0 := columns_atom _ _ _

theorem maskCoords_tame (p : A.Criteria) : TameMap (A.maskCoords p) := by
  apply columns_tame (r:=1) (s:=1) (p:=0)
  intro a m b
  rw [maskCoords_atom]
  split
  · exact (atom_tame _ _ _).mono (by simp) (by omega)
  · exact Tame.zero (by positivity)

def termAt (t : A.Tag) (u : Index (Var n)) : A.FormsP →ₗ[ℂ_[2]] ℂ_[2] where
  toFun f := (f t).coeff (expn u)
  map_add' _ _ := rfl
  map_smul' c f := by rw [Pi.smul_apply,coeff_smul];rfl

theorem maskCoords_coeff (p : A.Criteria) (x : A.FormsP) (t : A.Tag) (u : Index (Var n)) :
    (A.maskCoords p x t).coeff (expn u) = if p t u then (x t).coeff (expn u) else 0 := by
  have he : (A.termAt t u).comp (A.maskCoords p) = if p t u then A.termAt t u else 0 := by
    apply by_columns
    intro b v
    rw [LinearMap.comp_apply,maskCoords_atom]
    by_cases hh : t = b ∧ v = u
    · obtain ⟨rfl,rfl⟩ := hh
      split <;> simp
    have hz : A.termAt t u (atom b v) = 0 := (atom_coefficient _ _ _ _).trans (ite_eq_right hh)
    split <;> split <;> simp [hz]
  have h := DFunLike.congr_fun he x
  split at h
  · next hp => rw [ite_eq_left hp];exact h
  · next hp => rw [ite_eq_right hp];exact h

theorem maskCoords_le (p : A.Criteria) (x : A.FormsP) (t : A.Tag) (u : Index (Var n))
    (h : (A.maskCoords p x t).coeff (expn u) ≠ 0) :
    p t u ∧ (x t).coeff (expn u) ≠ 0 := by
  rw [maskCoords_coeff] at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact False.elim (h rfl)

theorem maskCoords_filtration (p : A.Criteria) (d : ℕ) (x : A.FormsP)
    (h : x ∈ A.filtration d) : A.maskCoords p x ∈ A.filtration d := by
  rw [filtration] at h ⊢
  by_cases hd : d % 2 = 0
  · rw [ite_eq_left hd,rankForms_iff] at h ⊢
    exact fun s a T u hu => h s a T u (A.maskCoords_le p x _ _ hu).2
  · rw [ite_eq_right hd] at h ⊢
    exact fun s a T u hu => h s a T u (A.maskCoords_le p x _ _ hu).2

theorem meek_projector (i : Fin K) :
    ∃ M : Module.End ℂ_[2] A.FormsP, TameMap M ∧ (∀ x, M x ∈ A.meekSpace i) ∧
      (∀ x ∈ A.meekSpace i, M x = x) ∧ (∀ j, ∀ x ∈ A.meekSpace j, M x ∈ A.meekSpace j) ∧
      (∀ r, ∀ x ∈ A.filtration r, M x ∈ A.filtration r) := by
  let p : A.Criteria := fun t u => A.meek t.1 t.2.2 u i
  refine ⟨A.maskCoords p,A.maskCoords_tame p,?_,?_,?_,A.maskCoords_filtration p⟩
  · exact fun x s a T u h => (A.maskCoords_le p x (s,a,T) u h).1
  · intro x hx
    funext ⟨s,a,T⟩
    apply coeff_ext
    intro u
    rw [maskCoords_coeff]
    split
    · rfl
    · next h =>
        exact Eq.symm (Classical.byContradiction fun he => h (hx s a T u he))
  · exact fun j x hx s a T u hu => hx s a T u (A.maskCoords_le p x _ _ hu).2

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- PassMask -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

def blockedBy (S : Finset (Fin K)) : A.Criteria :=
  fun t u => ∀ j ∈ S, ¬ A.meek t.1 t.2.2 u j

def exclude (S : Finset (Fin K)) := A.maskCoords (A.blockedBy S)

theorem exclude_tame (S : Finset (Fin K)) : TameMap (A.exclude S) :=
  A.maskCoords_tame _

theorem exclude_filtration (S : Finset (Fin K)) (d : ℕ) (x : A.FormsP) (h : x ∈ A.filtration d) :
    A.exclude S x ∈ A.filtration d := A.maskCoords_filtration _ d x h

theorem exclude_atom (S : Finset (Fin K)) (s : A.FaceT) (a : MonicBase.Tag N)
    (T : Finset (Fin n)) (u : Index (Var n)) :
    A.exclude S (atom (s,a,T) u) = if (∀ j ∈ S, ¬ A.meek s T u j) then atom (s,a,T) u else 0 := by
  rw [exclude,maskCoords_atom]
  unfold blockedBy
  split <;> rfl

theorem exclude_coeff (S : Finset (Fin K)) (x : A.FormsP) (s : A.FaceT)
    (a : MonicBase.Tag N) (T : Finset (Fin n)) (u : Index (Var n)) :
    (A.exclude S x (s,a,T)).coeff (expn u) =
      if (∀ j ∈ S, ¬ A.meek s T u j) then (x (s,a,T)).coeff (expn u) else 0 := by
  rw [exclude,maskCoords_coeff]
  unfold blockedBy
  split <;> rfl

theorem exclude_zero (S : Finset (Fin K)) (i : Fin K) (hi : i ∈ S)
    (x : A.FormsP) (hx : x ∈ A.meekSpace i) : A.exclude S x = 0 := by
  funext ⟨s,a,T⟩
  apply coeff_ext_zero
  intro u
  rw [exclude_coeff]
  split
  · next h => exact Classical.byContradiction fun he => h i hi (hx s a T u he)
  · rfl

theorem exclude_difference (S : Finset (Fin K)) (x : A.FormsP) :
    x - A.exclude S x ∈ ⨆ j ∈ S, A.meekSpace j := by
  change (LinearMap.id - A.exclude S : Module.End ℂ_[2] A.FormsP) x ∈ _
  apply poly_induction
  rintro ⟨s,a,T⟩ u _
  rw [LinearMap.sub_apply,LinearMap.id_apply,exclude_atom]
  split
  · rw [sub_self]
    exact Submodule.zero_mem _
  · next h =>
      rw [sub_zero]
      push Not at h
      obtain ⟨j,hj,hm⟩ := h
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (A.meek_atom s a T u j hm))

theorem exclude_support (S : Finset (Fin K)) (x : A.FormsP) (s : A.FaceT)
    (a : MonicBase.Tag N) (T : Finset (Fin n)) (u : Index (Var n))
    (hu : (A.exclude S x (s,a,T)).coeff (expn u) ≠ 0) : S ⊆ s.val := by
  intro j hj
  have h : ¬ A.meek s T u j := (A.maskCoords_le _ x (s,a,T) u hu).1 j hj
  exact Classical.byContradiction fun hn => h (fun h' => False.elim (hn h'))

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- RelDDeriv -/
section
/-!
Action of a directional derivative on the numerator, the denominator,
and the additive twist. A transverse derivative contributes at most one
extra pole from the ordinary part and two from a nonzero twist.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

variable (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2])

theorem drift_dot (j : Fin K) : A.drift w j = -(A.slope j ⬝ᵥ w) := by
  rw [drift,dotProduct]
  simp only [slope,mul_comm]

theorem flow_den (d : Fin K → ℕ) :
    flow w (put (A.den d)) =
      ∑ j, ((d j:ℂ_[2]) * (A.slope j ⬝ᵥ w)) • ((put (A.L j))⁻¹ * put (A.den d)) := by
  rw [flow_apply]
  simp only [den,Ratio.multi_rule _ A.L A.L_ne,A.deriv_L,Ratio.putC,
    Finset.sum_mul,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct,Finset.mul_sum,Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  simp only [slope,Algebra.smul_def,map_mul,map_natCast,div_eq_mul_inv]
  ring

theorem flow_inv_den (d : Fin K → ℕ) :
    flow w (put (A.den d))⁻¹ =
      -∑ j, ((d j:ℂ_[2]) * (A.slope j ⬝ᵥ w)) • ((put (A.L j))⁻¹ * (put (A.den d))⁻¹) := by
  rw [Derivation.leibniz_inv,A.flow_den,smul_eq_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hn : put (A.den d) ≠ 0 := A.multi_ne d
  rw [mul_smul_comm,← smul_neg]
  congr 1
  field_simp

def polyFlow (w : Fin n → ℂ_[2]) (p : RingPoly n) := ∑ i, w i • pderiv (some i) p

theorem flow_fraction (p : RingPoly n) (k : ℕ) (d : Fin K → ℕ) :
    flow w (A.fraction p k d) = A.fraction (polyFlow w p) k d -
      ∑ j, ((d j:ℂ_[2]) * (A.slope j ⬝ᵥ w)) •
        ((put (A.L j)^1)⁻¹ * A.fraction p k d) := by
  have hp : flow w (put p) = put (polyFlow w p) := by
    simp only [polyFlow,flow_apply,Ratio.apply_put,map_sum,map_smul]
  simp only [fraction,div_eq_mul_inv,pow_one]
  rw [Derivation.leibniz,Derivation.leibniz,A.flow_inv_den,A.flow_base,smul_zero,zero_add,hp,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_neg,Finset.mul_sum,add_comm,sub_eq_add_neg]
  congr 1
  · ring
  apply congrArg Neg.neg
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_smul_comm]
  congr 1
  ring

theorem direction_fraction (p : RingPoly n) (k : ℕ) (d : Fin K → ℕ) :
    A.direction w γ (A.fraction p k d) = A.fraction (polyFlow w p) k d -
      (∑ j, ((d j:ℂ_[2]) * (A.slope j ⬝ᵥ w)) •
        ((put (A.L j)^1)⁻¹ * A.fraction p k d)) -
      ∑ j, (dworkGamma 2 * γ j * (A.slope j ⬝ᵥ w)) •
        ((put (A.L j)^2)⁻¹ * A.fraction p k d) := by
  rw [direction_apply,A.flow_fraction,map_sum,Finset.smul_sum,Finset.sum_mul,
    sub_eq_add_neg (a:=_ - _),← Finset.sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [(flow w).map_smul,A.flow_pole,A.drift_dot,neg_smul,smul_neg,smul_neg,neg_mul,
    smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_smul,smul_smul,inv_pow,mul_assoc]

theorem derive_atom (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.derive w γ (atom (s,a) u) =
      A.repack (A.fraction (polyFlow w (A.numer s a u)) (MonicBase.den none a (A.free s u))
        (A.pole s u)) -
      (∑ j, ((A.pole s u j:ℂ_[2]) * (A.slope j ⬝ᵥ w)) •
        A.divide j 1 (atom (s,a) u)) -
      ∑ j, (dworkGamma 2 * γ j * (A.slope j ⬝ᵥ w)) • A.divide j 2 (atom (s,a) u) := by
  change A.repack (A.direction w γ (A.unpackScalar (atom (s,a) u))) = _
  simp only [A.unpackScalar_atom,A.fraction_scalar,A.direction_fraction,map_sub,map_sum,
    map_smul,divide,LinearMap.comp_apply,LinearMap.mulLeft_apply]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDControl -/
section
/-! Tangential directions do not increase the order of a normal pole. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

theorem divide_guard {i j : Fin K} (hij : i ≠ j) (k m : ℕ) (x : A.ScalarP)
    (h : x ∈ A.control i m) : A.divide j k x ∈ A.control i m := by
  apply poly_induction
  rintro ⟨s,a⟩ u hu
  change A.repack ((put (A.L j)^k)⁻¹ * A.unpackScalar (atom (s,a) u)) ∈ _
  rw [A.unpackScalar_atom,A.fraction_scalar,A.divide_fraction]
  apply A.repack_control
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bit_at,ite_eq_right hij,Nat.mul_zero,Nat.add_zero]
  exact h s a u hu

theorem derive_control (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2])
    (_hw : ∀ i, ‖w i‖ ≤ 1) (_hγ : ∀ j, ‖γ j‖ ≤ 1) (j : Fin K) (k : ℕ) (x : A.ScalarP)
    (h : x ∈ A.control j k) :
    A.derive w γ x ∈ A.control j
      (if A.slope j ⬝ᵥ w = 0 then k else if γ j = 0 then (if k = 0 then 0 else k+1) else k+2) := by
  let m := if A.slope j ⬝ᵥ w = 0 then k else
    if γ j = 0 then (if k = 0 then 0 else k+1) else k+2
  have hkm : k ≤ m := by dsimp [m];split_ifs <;> omega
  change A.derive w γ x ∈ A.control j m
  apply poly_induction
  rintro ⟨s,a⟩ u hu
  have h₀ := h s a u hu
  have h₁ := A.atom_control s a u j k h₀
  rw [A.derive_atom]
  refine (A.control j m).sub_mem ((A.control j m).sub_mem
    (A.repack_control _ _ _ _ (h₀.trans hkm)) ?_) ?_
  · apply Submodule.sum_mem
    intro l _
    by_cases hjl : j = l
    · subst l
      by_cases hw : A.slope j ⬝ᵥ w = 0
      · rw [hw,mul_zero,zero_smul]; exact Submodule.zero_mem _
      by_cases hk : k = 0
      · rw [Nat.eq_zero_of_le_zero (h₀.trans hk.le),Nat.cast_zero,zero_mul,zero_smul]
        exact Submodule.zero_mem _
      have hl : k+1 ≤ m := by dsimp [m];split_ifs <;> omega
      exact Submodule.smul_mem _ _ (A.control_mono j hl (A.divide_control j 1 k _ h₁))
    exact Submodule.smul_mem _ _ (A.control_mono j hkm (A.divide_guard hjl 1 k _ h₁))
  apply Submodule.sum_mem
  intro l _
  by_cases hjl : j = l
  · subst l
    by_cases hw : A.slope j ⬝ᵥ w = 0
    · rw [hw,mul_zero,zero_smul];exact Submodule.zero_mem _
    by_cases hg : γ j = 0
    · rw [hg,mul_zero,zero_mul,zero_smul];exact Submodule.zero_mem _
    have hl : k+2 ≤ m := by dsimp [m];split_ifs <;> omega
    exact Submodule.smul_mem _ _ (A.control_mono j hl (A.divide_control j 2 k _ h₁))
  exact Submodule.smul_mem _ _ (A.control_mono j hkm (A.divide_guard hjl 2 k _ h₁))

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDDiff -/
section
/-!
The relative twisted differential. Its anticommutator with contraction
is the twisted derivative in the corresponding constant direction.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

theorem derive_tame {w : Fin n → ℂ_[2]} {γ : Fin K → ℂ_[2]} (hw : ∀ i, ‖w i‖ ≤ 1)
    (hγ : ∀ i, ‖γ i‖ ≤ 1) : TameMap (A.derive w γ) := by
  refine ⟨orderCost K N,orderCost K N*2+1,0,fun f m c hc ht a => ?_⟩
  have h := A.wide_divided w γ hw hγ 1 f m c hc ht a
  rw [Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one,Nat.mul_add,Nat.mul_one] at h
  refine h.mono ?_ (by omega)
  rw [pow_zero,mul_one]
  exact le_mul_of_one_le_left hc (by exact_mod_cast Nat.succ_pos _)

def coeffP (i : Fin n) : A.ScalarEnd := A.derive (Pi.single i 1) A.γ

theorem coeffP_tame (i : Fin n) : TameMap (A.coeffP i) :=
  A.derive_tame (single_norm_le i) A.norm_gamma

theorem unpack_coeffP (i : Fin n) (x : A.ScalarP) :
    A.unpackScalar (A.coeffP i x) = A.conn i (A.unpackScalar x) := by
  rw [coeffP,A.unpack_derive _ _ (single_norm_le _) A.norm_gamma,A.direction_single]

theorem derive_sum (w : Fin n → ℂ_[2]) (hw : ∀ i, ‖w i‖ ≤ 1) (x : A.ScalarP) :
    A.derive w A.γ x = ∑ i, w i • A.coeffP i x := by
  apply A.unpackScalar_inj
  rw [A.unpack_derive _ _ hw A.norm_gamma,direction_apply,flow_apply,flow_apply]
  simp only [map_sum,map_smul,A.unpack_coeffP,conn,twist_at,potential,smul_add,
    Finset.sum_add_distrib,Finset.smul_sum,Finset.sum_mul,smul_mul_assoc,smul_smul]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by rw [mul_comm])

theorem conn_comm (i j : Fin n) (x : Rat n) : A.conn i (A.conn j x) = A.conn j (A.conn i x) := by
  apply twice (Ratio.comm (some i) (some j))
  rw [(Ratio.diff _).map_smul,(Ratio.diff _).map_smul,Ratio.comm]

def differential : A.FormEnd :=
  ∑ i : Fin n, A.rotate (wedge 2 i) * A.sweep (A.coeffP i)

theorem differential_tame : TameMap A.differential :=
  TameMap.sum _ _ fun i _ => (A.rotate_tame _).mul (A.sweep_tame (A.coeffP_tame i))

theorem differential_stamp (z : Sheet 2 (Fin n)) (x : A.ScalarP) :
    A.differential (A.stamp z x) = ∑ i, A.stamp (wedge 2 i z) (A.coeffP i x) := by
  simp only [differential,LinearMap.sum_apply,mul_apply_eq_comp,A.sweep_stamp,A.rotate_stamp]

theorem unpack_differential (x : A.FormsP) :
    A.unpack (A.differential x) = A.delta (A.unpack x) := by
  suffices A.unpack.comp A.differential = A.delta.comp A.unpack from DFunLike.congr_fun this x
  apply by_columns
  rintro ⟨s,a,T⟩ u
  rw [← A.stamp_atom]
  simp only [LinearMap.comp_apply,A.differential_stamp,map_sum,A.unpack_stamp,
    A.unpack_coeffP,delta,exterior_simple]

theorem differential_sq (x : A.FormsP) : A.differential (A.differential x) = 0 := by
  suffices A.differential * A.differential = 0 from DFunLike.congr_fun this x
  apply A.form_ext
  intro z y
  apply A.unpack_inj
  rw [mul_apply_eq_comp,A.unpack_differential,A.unpack_differential,A.unpack_stamp,
    LinearMap.zero_apply,map_zero,delta]
  exact exterior_twice A.conn A.conn_comm z _

theorem wedge_dn (i : Fin n) (w : Fin n → ℂ_[2]) (z : Sheet 2 (Fin n)) :
    wedge 2 i (dn w z) + dn w (wedge 2 i z) = w i • z := by
  have h := swap (Pi.single i 1) w z
  have h₁ : up (Pi.single i (1:ℂ_[2])) = wedge 2 i := by
    simp [up,Pi.single_apply,ite_smul]
  rw [h₁,single_dotProduct,one_mul] at h
  exact h

theorem contract_diff (w : Fin n → ℂ_[2]) (hw : ∀ i, ‖w i‖ ≤ 1) (x : A.FormsP) :
    A.differential (A.rotate (dn w) x) + A.rotate (dn w) (A.differential x) =
      A.sweep (A.derive w A.γ) x := by
  suffices A.differential * A.rotate (dn w) + A.rotate (dn w) * A.differential =
      A.sweep (A.derive w A.γ) from DFunLike.congr_fun this x
  apply A.form_ext
  intro z y
  simp only [LinearMap.add_apply,mul_apply_eq_comp,A.rotate_stamp,A.differential_stamp,
    map_sum,A.sweep_stamp,A.derive_sum w hw,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← A.stamp_add,wedge_dn,A.stamp_smul,map_smul]

theorem component_wedge (i : Fin n) (x : A.FormsP) (U : Finset (Fin n)) :
    A.component U (A.rotate (wedge 2 i) x) =
      if i ∈ U then sgn 2 U i • A.component (U.erase i) x else 0 := by
  rw [A.component_rotate]
  by_cases hi : i ∈ U
  · simp [wedge_def,hi,unitSheet_at,ite_smul,mul_ite]
  simp [wedge_def,hi]

theorem component_cut (i : Fin n) (x : A.FormsP) (U : Finset (Fin n)) :
    A.component U (A.rotate (cut 2 i) x) =
      if i ∈ U then 0 else sgn 2 U i • A.component (insert i U) x := by
  rw [A.component_rotate]
  by_cases hi : i ∈ U
  · simp [cut_def,hi]
  simp [cut_def,hi,unitSheet_at,ite_smul,mul_ite]

theorem component_dn (w : Fin n → ℂ_[2]) (x : A.FormsP) (U : Finset (Fin n)) :
    A.component U (A.rotate (dn w) x) =
      ∑ i, w i • A.component U (A.rotate (cut 2 i) x) := by
  simp only [A.component_rotate,dn,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FreeAFiltration -/
section
/-!
# Relative operators at a horizontal cut

Scalar operators preserving support rank and wedge operators preserve
each cut. Contraction preserves an odd cut provided the direction
is normal on that layer or the layer is absent.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


variable (A : Family n K N)

theorem sweep_filtration (F : A.ScalarEnd) (hF : ∀ r x, A.rankGe r x → A.rankGe r (F x))
    (d : ℕ) (x : A.FormsP) (hx : x ∈ A.filtration d) : A.sweep F x ∈ A.filtration d := by
  rw [filtration] at hx ⊢
  by_cases hd : d % 2 = 0
  · rw [ite_eq_left hd,A.mem_rankForms] at hx ⊢
    intro U
    rw [A.component_sweep]
    exact hF _ _ (hx U)
  rw [ite_eq_right hd,A.horizontal_iff] at hx ⊢
  intro U
  rw [A.component_sweep]
  exact ⟨hF _ _ (hx U).1,fun i hi h => hF _ _ ((hx U).2 i hi h)⟩

theorem wedge_filtration (i : Fin n) (d : ℕ) (x : A.FormsP) (hx : x ∈ A.filtration d) :
    A.rotate (wedge 2 i) x ∈ A.filtration d := by
  rw [filtration] at hx ⊢
  by_cases hd : d % 2 = 0
  · rw [ite_eq_left hd,A.mem_rankForms] at hx ⊢
    intro U
    rw [A.component_wedge]
    split
    · exact (hx _).smul _
    exact rankGe.zero _ _
  rw [ite_eq_right hd,A.horizontal_iff] at hx ⊢
  intro U
  rw [A.component_wedge]
  split
  · exact ⟨(hx _).1.smul _,fun j hj h =>
      ((hx _).2 j hj (fun h' => h (mem_erase.mp h').2)).smul _⟩
  exact ⟨rankGe.zero _ _,fun _ _ _ => rankGe.zero _ _⟩

theorem differential_filtration (d : ℕ) (x : A.FormsP) (hx : x ∈ A.filtration d) :
    A.differential x ∈ A.filtration d := by
  rw [differential,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => A.wedge_filtration i d _
    (A.sweep_filtration (A.coeffP i) ?_ d x hx)
  exact A.rank_derive _ _ (single_norm_le i) A.norm_gamma

theorem cut_rank (i : Fin n) (x : A.FormsP) (U : Finset (Fin n))
    (hx : A.rankGe r (A.component (insert i U) x)) :
    A.rankGe r (A.component U (A.rotate (cut 2 i) x)) := by
  rw [A.component_cut]
  split
  · exact rankGe.zero _ _
  exact hx.smul _

theorem cut_filtration (w : Fin n → ℂ_[2]) (d : ℕ) (x : A.FormsP) (hx : x ∈ A.filtration d)
    (hw : (∀ i : Fin n, d / 2 ≤ i.val → w i = 0) ∨ x ∈ A.rankForms (d / 2 + 1)) :
    A.rotate (dn w) x ∈ A.filtration d := by
  rw [filtration] at hx ⊢
  by_cases hd : d % 2 = 0
  · rw [ite_eq_left hd,A.mem_rankForms] at hx ⊢
    intro U
    rw [A.component_dn]
    exact (A.rankSpace _).sum_mem fun i _ => (A.cut_rank i x U (hx _)).smul _
  rw [ite_eq_right hd,A.horizontal_iff] at hx ⊢
  intro U
  rw [A.component_dn]
  refine ⟨(A.rankSpace _).sum_mem (fun i _ => (A.cut_rank i x U (hx _).1).smul _),?_⟩
  intro j hj hjU
  apply (A.rankSpace _).sum_mem
  intro i _
  rcases hw with h|h
  · by_cases hij : i = j
    · subst i
      rw [h j hj,zero_smul]
      exact rankGe.zero _ _
    exact (A.cut_rank i x U ((hx _).2 j hj (fun h' => hjU
      ((mem_insert.mp h').resolve_left (Ne.symm hij))))).smul _
  exact (A.cut_rank i x U ((A.mem_rankForms _ _).mp h _)).smul _

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- RelDPrincipal -/
section
/-!
Principal order conditions for forms. A form of bounded order can be
tested in either the original exterior coordinates or a face chart.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

def formBound (j : Fin K) (k : ℕ) : Submodule ℂ_[2] A.FormsP :=
  ⨅ U, (A.control j k).comap (A.component U)

abbrev formReg (j : Fin K) := A.formBound j 0

theorem formBound_iff (j : Fin K) (k : ℕ) (x : A.FormsP) :
    x ∈ A.formBound j k ↔ ∀ U, A.component U x ∈ A.control j k := by
  simp only [formBound,Submodule.mem_iInf,Submodule.mem_comap]

def localSheet (x : A.FormsP) (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) :
    Sheet 2 (Fin n) := fun T => (x (s,a,T)).coeff (expn e)

def globalSheet (x : A.FormsP) (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) :
    Sheet 2 (Fin n) := fun T => (A.component T x (s,a)).coeff (expn e)

theorem globalSheet_eq (x : A.FormsP) (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.globalSheet x s a e = TgfqtLongProof.Polar.assemble (A.chart s).a (A.localSheet x s a e) :=
  funext fun U => Fibre.pair (TgfqtLongProof.Polar.assemble (A.chart s).a)
    (lcoeff ℂ_[2] (expn e)) (fun T => x (s,a,T)) U

theorem globalSheet_eq_zero (x : A.FormsP) (s : A.FaceT) (a : MonicBase.Tag N)
    (e : Index (Var n)) :
    A.globalSheet x s a e = 0 ↔ A.localSheet x s a e = 0 := by
  rw [A.globalSheet_eq]
  constructor
  · intro h
    rw [← dual_word _ _ (A.chart s).dual (A.localSheet x s a e),h,map_zero]
  exact fun h => by rw [h,map_zero]

theorem globalSheet_rotate (P : Act 2 (Fin n)) (x : A.FormsP) (s : A.FaceT)
    (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.globalSheet (A.rotate P x) s a e = P (A.globalSheet x s a e) := by
  funext U
  have h := congrFun (Fibre.eval P (A.globalSheet x s a e)) U
  rw [Fibre.act_with] at h
  rw [← h]
  simp only [globalSheet,A.component_rotate,Finset.sum_apply,Pi.smul_apply,
    coeff_sum,coeff_smul,unitSheet]

theorem formBound_local (j : Fin K) (k : ℕ) (x : A.FormsP) :
    x ∈ A.formBound j k ↔
      ∀ s a e, k < A.pole s e j → A.localSheet x s a e = 0 := by
  rw [A.formBound_iff]
  constructor
  · intro h s a e he
    apply (A.globalSheet_eq_zero x s a e).mp
    funext U
    exact by_contra fun hn => (Nat.not_le.mpr he) (h U s a e hn)
  intro h U s a e hn
  exact le_of_not_gt fun he => hn (congrFun ((A.globalSheet_eq_zero x s a e).mpr
    (h s a e he)) U)

theorem formReg_local (j : Fin K) (x : A.FormsP) :
    x ∈ A.formReg j ↔ ∀ s a e, j ∈ s.val → A.localSheet x s a e = 0 := by
  rw [formReg,A.formBound_local]
  constructor
  · intro h s a e he
    exact h s a e (by rw [pole,ite_eq_left he];exact Nat.succ_pos _)
  intro h s a e he
  apply h
  by_contra hh
  rw [pole,ite_eq_right hh] at he
  exact (lt_irrefl _ he)

theorem formBound_rotate (P : Act 2 (Fin n)) {j : Fin K} {k : ℕ} {x : A.FormsP}
    (h : x ∈ A.formBound j k) : A.rotate P x ∈ A.formBound j k := by
  rw [A.formBound_iff] at h ⊢
  intro U
  rw [A.component_rotate]
  exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (h T)

theorem formBound_sweep {F : A.ScalarEnd} {j : Fin K} {k : ℕ}
    (hF : ∀ y ∈ A.control j k, F y ∈ A.control j k)
    {x : A.FormsP} (h : x ∈ A.formBound j k) :
    A.sweep F x ∈ A.formBound j k := by
  rw [A.formBound_iff] at h ⊢
  intro U
  rw [A.component_sweep]
  exact hF _ (h U)

theorem stamp_bound (z : Sheet 2 (Fin n)) {j : Fin K} {k : ℕ} {x : A.ScalarP}
    (h : x ∈ A.control j k) : A.stamp z x ∈ A.formBound j k := by
  rw [A.formBound_iff]
  intro U
  rw [A.component_stamp]
  exact Submodule.smul_mem _ _ h

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDMeek -/
section
/-!
One-divisor order conditions are intrinsic. On the principal part of
a form the normal differential must already occur, and the allowed
orders are one for an inactive pole and two for an active pole.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

theorem principal_wedge (j : Fin K) (x : A.FormsP) (s : A.FaceT) (hj : j ∈ s.val)
    (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.localSheet (A.rotate (up (A.slope j)) x) s a e =
      wedge 2 ((A.chart s).pl j) (A.localSheet x s a e) := by
  apply Function.LeftInverse.injective (dual_word _ _ (A.chart s).dual)
  rw [← A.globalSheet_eq,A.globalSheet_rotate,A.slope_chart s j hj,A.globalSheet_eq,
    assemble_wedge]

theorem wedge_zero_iff (i : Fin n) (z : Sheet 2 (Fin n)) :
    wedge 2 i z = 0 ↔ ∀ T, z T ≠ 0 → i ∈ T := by
  constructor
  · intro h T hT
    by_contra hi
    have he := congrFun h (insert i T)
    rw [wedge_def,ite_eq_left (mem_insert_self ..),erase_insert hi] at he
    exact hT ((mul_eq_zero.mp he).resolve_left (by simp [sgn]))
  intro h
  funext U
  have he : z (U.erase i) = 0 := by_contra fun hn => notMem_erase i U (h _ hn)
  rw [wedge_def,he,mul_zero,ite_self]
  rfl

theorem meek_iff (j : Fin K) (x : A.FormsP) :
    x ∈ A.meekSpace j ↔ x ∈ A.formBound j (A.limit j+1) ∧
      A.rotate (up (A.slope j)) x ∈ A.formReg j := by
  rw [A.formBound_local,A.formReg_local]
  constructor
  · intro h
    constructor
    · intro s a e he
      funext T
      by_contra hn
      rw [pole] at he
      split at he
      · next hj => exact (not_le.mpr he) (Nat.succ_le_succ (h s a T e hn hj).2)
      omega
    intro s a e hj
    rw [A.principal_wedge j x s hj,wedge_zero_iff]
    exact fun T hT => (h s a T e hT hj).1
  rintro ⟨hb,hw⟩ s a T e he hj
  have hw' := hw s a e hj
  rw [A.principal_wedge j x s hj,wedge_zero_iff] at hw'
  refine ⟨hw' T he,?_⟩
  by_contra! hn
  have hl : A.limit j + 1 < A.pole s e j := by
    rw [pole,ite_eq_left hj]
    omega
  exact he (congrFun (hb s a e hl) T)

theorem reg_meek (j : Fin K) : A.formReg j ≤ A.meekSpace j := by
  intro x h
  rw [A.formReg_local] at h
  exact fun s a T e he hj => (he (congrFun (h s a e hj) T)).elim

theorem raise_meek (j : Fin K) {x : A.FormsP} (h : x ∈ A.formBound j (A.limit j+1)) :
    A.rotate (up (A.slope j)) x ∈ A.meekSpace j := by
  rw [A.meek_iff,← A.rotate_mul,up_sq,A.rotate_zero]
  exact ⟨A.formBound_rotate _ h,Submodule.zero_mem _⟩

theorem stamp_meek (j : Fin K) {z : Sheet 2 (Fin n)} {x : A.ScalarP}
    (hb : x ∈ A.control j (A.limit j+1))
    (hw : x ∈ A.reg j ∨ up (A.slope j) z = 0) : A.stamp z x ∈ A.meekSpace j := by
  rcases hw with h|h
  · exact A.reg_meek j (A.stamp_bound z h)
  rw [A.meek_iff,A.rotate_stamp,h,A.stamp_zero]
  exact ⟨A.stamp_bound z hb,Submodule.zero_mem _⟩

theorem contract_meek (j : Fin K) {w : Fin n → ℂ_[2]} (hw : A.slope j ⬝ᵥ w = 0)
    (x : A.FormsP) (hx : x ∈ A.meekSpace j) : A.rotate (dn w) x ∈ A.meekSpace j := by
  rw [A.meek_iff] at hx ⊢
  refine ⟨A.formBound_rotate _ hx.1,?_⟩
  have he := A.rotate_swap (A.slope j) w x
  rw [hw,zero_smul] at he
  rw [eq_neg_of_add_eq_zero_left he]
  exact Submodule.neg_mem _ (A.formBound_rotate _ hx.2)

theorem sweep_meek (j : Fin K) {F : A.ScalarEnd}
    (hF : ∀ k, ∀ y ∈ A.control j k, F y ∈ A.control j k)
    (x : A.FormsP) (hx : x ∈ A.meekSpace j) : A.sweep F x ∈ A.meekSpace j := by
  rw [A.meek_iff] at hx ⊢
  rw [A.rotate_sweep]
  exact ⟨A.formBound_sweep (hF _) hx.1,A.formBound_sweep (hF _) hx.2⟩

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
