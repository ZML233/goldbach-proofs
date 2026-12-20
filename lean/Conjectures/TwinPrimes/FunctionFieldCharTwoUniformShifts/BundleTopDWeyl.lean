import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDivided
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDTrans
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassMaskBase

/- TopDWeyl -/
section
/-! The two polynomial inverses modulo regular terms follow from the
commutator of the directional derivative with the transverse coordinate. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Weyl

open Finset
open scoped Classical

variable {M : Type} [AddCommGroup M] [Module ℂ_[2] M]
variable {H T : Module.End ℂ_[2] M} (h : H*T=T*H+1)

include h

theorem Hpow_T (r : ℕ) :
    H^(r+1) * T = T * H^(r+1) + ((r+1:ℕ):ℂ_[2]) • H^r := by
  rw [Newton.power_move H T (by rw [h,add_sub_cancel_left,sub_self,mul_zero]) r,
    h,Nat.cast_succ,add_smul,one_smul,pow_succ' H r,add_mul,add_mul,one_mul,
    smul_mul_assoc,one_mul]
  rw [mul_assoc T H]
  abel

theorem H_Tpow (r : ℕ) :
    H * T^(r+1) = T^(r+1) * H + ((r+1:ℕ):ℂ_[2]) • T^r := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ' T (r+1),← mul_assoc,h,add_mul,one_mul,mul_assoc T H,ih,
      mul_add,mul_smul_comm,← mul_assoc T (T^(r+1)) H,← pow_succ' T r,
      Nat.cast_succ (r+1),add_smul,one_smul]
    abel

lemma normal_shift (r : ℕ) :
    H^r * T^(r+1) * H = T * H^(r+1) * T^r := by
  calc
    _ = H^r * (H * T^(r+1) - ((r+1:ℕ):ℂ_[2]) • T^r) := by
      rw [H_Tpow h,add_sub_cancel_right,mul_assoc]
    _ = _ := by
      rw [mul_sub,← mul_assoc,← pow_succ H,mul_smul_comm,pow_succ' T,← mul_assoc,
        Hpow_T h,add_mul,smul_mul_assoc,add_sub_cancel_right]

theorem square_power (r : ℕ) : (T^2*H)^(r+1) = T^(r+1+1)*H^(r+1)*T^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ _ (r+1),ih,← mul_assoc,mul_assoc (T^(r+1+1)*H^(r+1)),
      ← pow_add,show r+2=r+1+1 by rfl,mul_assoc,mul_assoc (T^(r+1+1))]
    rw [← mul_assoc (H^(r+1)),normal_shift h]
    simp only [← mul_assoc,← pow_succ]

theorem paired_next (r : ℕ) :
    H^(r+1)*T^(r+1) = (T*H)*(H^r*T^r) + ((r+1:ℕ):ℂ_[2]) • (H^r*T^r) := by
  rw [pow_succ' T,← mul_assoc,Hpow_T h,add_mul,smul_mul_assoc,pow_succ' H]
  simp only [mul_assoc]

omit h

def core (H T : Module.End ℂ_[2] M) (g : ℂ_[2]) : Module.End ℂ_[2] M :=
  if g=0 then T*H else T^2*H - g • 1

def edge (H T : Module.End ℂ_[2] M) (g : ℂ_[2]) (r : ℕ) : Module.End ℂ_[2] M :=
  if g=0 then (r.factorial:ℂ_[2])⁻¹ • (H^r*T^r)
  else (g⁻¹)^r • (T^2*H)^r

def weight (g : ℂ_[2]) (r : ℕ) := if g=0 then -((r+1:ℕ):ℂ_[2])⁻¹ else -g⁻¹

def row (H T : Module.End ℂ_[2] M) (g : ℂ_[2]) (r : ℕ) : Module.End ℂ_[2] M :=
  weight g r • edge H T g r

def trunc (H T : Module.End ℂ_[2] M) (g : ℂ_[2]) (m : ℕ) :=
  ∑ r ∈ range m, row H T g r

theorem edge_zero (g : ℂ_[2]) : edge H T g 0 = 1 := by
  simp [edge]

include h

theorem telescoping (g : ℂ_[2]) (r : ℕ) :
    core H T g * row H T g r = edge H T g r - edge H T g (r+1) := by
  by_cases hg : g=0
  · have hr : ((r+1:ℕ):ℂ_[2]) ≠ 0 := by exact_mod_cast r.succ_ne_zero
    rw [row,weight,core,edge,edge,ite_eq_left hg,ite_eq_left hg,ite_eq_left hg,
      ite_eq_left hg,paired_next h,Nat.factorial_succ,Nat.cast_mul,mul_inv,
      mul_smul_comm,mul_smul_comm,smul_add,smul_smul,smul_smul,
      mul_right_comm _ _ ((r+1:ℕ):ℂ_[2]),inv_mul_cancel₀ hr,one_mul,neg_mul,neg_smul]
    abel
  rw [row,weight,core,edge,edge,ite_eq_right hg,ite_eq_right hg,ite_eq_right hg,
    ite_eq_right hg,mul_smul_comm,mul_smul_comm,sub_mul,smul_mul_assoc,one_mul,
    ← pow_succ',smul_sub,smul_sub,smul_smul,smul_smul,smul_smul,neg_mul,
    neg_mul,mul_right_comm _ _ g,inv_mul_cancel₀ hg,one_mul,neg_smul,neg_smul,pow_succ' g⁻¹]
  abel

theorem edge_comm (g : ℂ_[2]) (r : ℕ) : Commute (core H T g) (edge H T g r) := by
  induction r with
  | zero => rw [edge_zero];exact Commute.one_right _
  | succ r ih =>
    have he := telescoping h g r
    have hs : edge H T g (r+1) = edge H T g r - core H T g * row H T g r := by rw [he];abel
    rw [hs]
    exact ih.sub_right ((Commute.refl _).mul_right (ih.smul_right _))

theorem trunc_right (g : ℂ_[2]) (m : ℕ) :
    core H T g * trunc H T g m = 1 - edge H T g m := by
  induction m with
  | zero => simp [trunc,edge_zero]
  | succ m ih =>
    rw [trunc,sum_range_succ,mul_add,telescoping h]
    rw [trunc] at ih
    rw [ih]
    abel

theorem trunc_left (g : ℂ_[2]) (m : ℕ) :
    trunc H T g m * core H T g = 1 - edge H T g m := by
  rw [← trunc_right h,trunc,mul_sum,sum_mul]
  exact sum_congr rfl fun r _ => ((edge_comm h g r).smul_right (weight g r)).eq.symm

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Weyl
end
end

/- TopDTransAlign -/
section
/-! Identification of the scaled transverse derivative with the
one-dimensional commutator formulas. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family.Transverse

variable (A : Family n K N) (j : Fin K) (w : Fin n → ℂ_[2])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hj : A.slope j ⬝ᵥ w = 1)

abbrev H := A.derive w (A.removeGamma j)
abbrev T := A.times j 1
def g := dworkGamma 2 * A.γ j

lemma Tpow (r : ℕ) : T A j ^ r = A.times j r := by
  apply LinearMap.ext
  intro x
  induction r generalizing x with
  | zero => rw [pow_zero,one_apply_eq_self,A.times_zero]
  | succ r ih => rw [pow_succ,mul_apply_eq_comp,ih,A.times_add]

lemma phase_eq :
    (∑ k, A.γ k • (put (A.L k))⁻¹) =
      (∑ k, A.removeGamma j k • (put (A.L k))⁻¹) + A.γ j • (put (A.L j))⁻¹ := by
  have hs : A.γ j • (put (A.L j))⁻¹ =
      ∑ k, if k=j then A.γ k • (put (A.L k))⁻¹ else 0 := by simp
  rw [hs,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases he : k=j <;> simp [removeGamma,he]

include hj

lemma slope_one : flow w (put (A.L j)) = 1 := by
  have h : (∑ i, w i * A.β j ^ i.val) = 1 := (dotProduct_comm w (A.slope j)).trans hj
  rw [flow_apply]
  simp only [Ratio.apply_put,A.deriv_L,Ratio.putC,Algebra.smul_def,← map_mul,← map_sum]
  rw [h,map_one]

lemma direction_sub (x : Rat n) :
    A.direction w A.γ x =
      A.direction w (A.removeGamma j) x - g A j • (((put (A.L j))⁻¹)^2 * x) := by
  rw [direction_apply,direction_apply,phase_eq,map_add,Derivation.map_smul,
    Derivation.leibniz_inv,slope_one A j w hj,smul_eq_mul,mul_one,smul_neg,smul_add,
    smul_neg,smul_smul,add_mul,neg_mul,smul_mul_assoc,smul_mul_assoc,g]
  abel

include hw

lemma weyl : H A j w * T A j = T A j * H A j w + 1 := by
  apply LinearMap.ext
  intro x
  apply A.unpackScalar_inj
  rw [mul_apply_eq_comp,LinearMap.add_apply,mul_apply_eq_comp,one_apply_eq_self,map_add]
  simp only [H,T,A.unpack_derive w _ hw (A.norm_remove j),A.unpack_times,pow_one,
    direction_apply,Derivation.leibniz,slope_one A j w hj,smul_eq_mul,mul_one]
  ring

lemma scaled_eq : A.scaled j w = Weyl.core (H A j w) (T A j) (g A j) := by
  rw [scaled,Weyl.core]
  by_cases h : A.γ j=0
  · have h₁ : A.removeGamma j = A.γ := by
      funext k
      by_cases he : k=j <;> simp [removeGamma,he,h]
    rw [limit,ite_eq_left h,ite_eq_left (show g A j = 0 by simp [g,h]),H,h₁]
  have h₁ : g A j ≠ 0 := mul_ne_zero (gamma_nz 2) h
  rw [limit,ite_eq_right h,ite_eq_right h₁,Tpow]
  apply LinearMap.ext
  intro x
  apply A.unpackScalar_inj
  rw [mul_apply_eq_comp,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,
    one_apply_eq_self,map_sub,map_smul,A.unpack_times,A.unpack_times,H,
    A.unpack_derive w A.γ hw A.norm_gamma,A.unpack_derive w _ hw (A.norm_remove j),
    direction_sub A j w hj,mul_sub,mul_smul_comm,← mul_assoc (put (A.L j)^2),inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (put_ne (A.L_ne j))),one_mul]

end Family.Transverse

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDWeylSize -/
section
/-! Normal ordering of each summand with a polynomial bound on the
coefficient of the divided directional derivative. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Weyl

open Finset
open scoped Classical

variable {M : Type} [AddCommGroup M] [Module ℂ_[2] M]
variable {H T : Module.End ℂ_[2] M} (h : H*T=T*H+1)

open Dwork TgfqtLongProof.Polar

lemma ladder_size (r : ℕ) : ‖(ladder 2 r)⁻¹‖ ≤ 2*((r:ℝ)+1) := by
  have hh := inv_ladder (p:=2) (Nat.lt_pow_succ_log_self Nat.one_lt_two r)
  refine hh.trans ?_
  have hn := Nat.pow_log_le_add_one 2 r
  rw [pow_succ',Nat.cast_ofNat]
  gcongr
  exact_mod_cast hn

lemma coeff_size {g : ℂ_[2]} (hg : ‖g‖ = (2:ℝ)⁻¹) (r : ℕ) :
    ‖-g⁻¹ * (g⁻¹)^r * (r.factorial:ℂ_[2])‖ ≤ 4*((r:ℝ)+1) := by
  have hp : ‖dworkGamma 2‖ = (2:ℝ)⁻¹ := by simpa using (norm_dworkGamma_pow (p:=2))
  have he : ‖-g⁻¹ * (g⁻¹)^r * (r.factorial:ℂ_[2])‖ = 2*‖(ladder 2 r)⁻¹‖ := by
    rw [ladder,norm_mul,norm_mul,norm_neg,norm_pow,norm_inv,hg,norm_inv,norm_div,
      norm_pow,hp,inv_inv,inv_div,inv_pow,div_eq_mul_inv,inv_inv]
    ring
  rw [he]
  linarith [ladder_size r]

include h

theorem row_formula (g : ℂ_[2]) (hg : g ≠ 0 → ‖g‖=(2:ℝ)⁻¹) (r : ℕ) :
    ∃ (p q : ℕ) (c : ℂ_[2]), p ≤ r+1 ∧ q ≤ r ∧ ‖c‖ ≤ 4*((r:ℝ)+1) ∧
      ∀ x : M, row H T g r x = c • (T^p) ((r.factorial:ℂ_[2])⁻¹ • (H^r) ((T^q) x)) := by
  by_cases he : g=0
  · refine ⟨0,r,-((r+1:ℕ):ℂ_[2])⁻¹,Nat.zero_le _,le_rfl,?_,?_⟩
    · rw [norm_neg]
      refine (Newton.scalar_norm _).trans ?_
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) r]
    intro x
    simp only [row,edge,weight,ite_eq_left he,LinearMap.smul_apply,
      mul_apply_eq_comp,pow_zero,one_apply_eq_self]
  have ht : (T^2*H)^r = T^(if r=0 then 0 else r+1)*H^r*T^(r-1) := by
    cases r with
    | zero => simp
    | succ r => simpa only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using square_power h r
  refine ⟨if r=0 then 0 else r+1,r-1,-g⁻¹ * (g⁻¹)^r * (r.factorial:ℂ_[2]),
    by split <;> omega,Nat.sub_le _ _,coeff_size (hg he) r,?_⟩
  intro x
  have hfac : (r.factorial:ℂ_[2]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [row,weight,edge,ite_eq_right he,ite_eq_right he,ht,LinearMap.smul_apply,
    LinearMap.smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_smul,smul_smul,smul_smul,
    mul_assoc _ (r.factorial:ℂ_[2]),mul_inv_cancel₀ hfac,mul_one]

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Weyl
end
end

/- TopDTransBound -/
section
/-! A columnwise truncation justified by the pole order in a coordinate.
Normal ordering of each term leaves only one divided derivative. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family.Transverse

variable (A : Family n K N) (j : Fin K) (w : Fin n → ℂ_[2])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hj : A.slope j ⬝ᵥ w = 1)

abbrev edge := Weyl.edge (H A j w) (T A j) (g A j)
abbrev row := Weyl.row (H A j w) (T A j) (g A j)
abbrev trunc := Weyl.trunc (H A j w) (T A j) (g A j)

def inverseMap : Module.End ℂ_[2] A.ScalarP :=
  columns (fun a u => trunc A j w (A.pole a.1 u j) (atom a u))

lemma inverse_atom (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n)) :
    inverseMap A j w (atom (s,a) u) = trunc A j w (A.pole s u j) (atom (s,a) u) :=
  columns_atom _ _ _

def stageDeg (C D : ℕ) := C * (D+2)

def truncDeg (C : ℕ) := stageDeg C (stageDeg C (stageDeg C 1)) + 4

lemma stage_bound (C D m d k : ℕ) (hd : d ≤ D*(m+1)) (hk : k ≤ m+1) :
    C*(d+k)+C ≤ stageDeg C D * (m+1) := by
  calc
    _ ≤ C*(D*(m+1)+(m+1))+C := by gcongr
    _ ≤ C*(D*(m+1)+(m+1))+C*(m+1) := by gcongr;exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
    _ = _ := by unfold stageDeg;ring

lemma gnorm (hg : g A j ≠ 0) : ‖g A j‖ = (2:ℝ)⁻¹ := by
  have hn : A.γ j ≠ 0 := fun h => hg (by simp [g,h])
  rw [g,norm_mul,A.normγ _ hn,mul_one]
  simpa using norm_dworkGamma_pow (p:=2)

include hw hj

lemma row_bound (x : A.ScalarP) (m : ℕ) (hx : A.WideBound x 1 m) (r : ℕ)
    (hr : r ≤ m) (a : A.Label) :
    Tame (row A j w r x a) (4*((m:ℝ)+1)) (truncDeg (orderCost K N) * (m+1)) := by
  obtain ⟨p,q,c,hp,hq,hc,he⟩ := Weyl.row_formula (weyl A j w hw hj) _ (gnorm A j) r
  rw [row,he,Tpow,Tpow,Pi.smul_apply]
  let C := orderCost K N
  have hq' := A.wide_times j q x m 1 zero_le_one hx
  have h₁ := A.wide_divided w _ hw (A.norm_remove j) r _ _ 1 zero_le_one hq'
  have h₂ := A.wide_times j p _ _ 1 zero_le_one h₁ a
  refine (h₂.smul c).mono ?_ ?_
  · rw [mul_one]
    exact hc.trans (by gcongr)
  have t₁ := stage_bound C 1 m m q (by simp) (by omega)
  have t₂ := stage_bound C _ m _ r t₁ (by omega)
  exact (stage_bound C _ m _ p t₂ (by omega)).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

lemma inverse_tame : TameMap (inverseMap A j w) := by
  let b := truncDeg (orderCost K N)
  apply columns_tame (r:=b) (s:=b) (p:=1)
  rintro ⟨s,a⟩ u t
  rw [inverse_atom,trunc,Weyl.trunc,LinearMap.sum_apply,Finset.sum_apply]
  refine Tame.tsum _ _ (by positivity) ?_
  intro r hr
  have hm : r ≤ total u := by
    have h := mem_range.mp hr
    rw [pole] at h
    split at h
    · exact (Nat.le_of_lt_succ h).trans
        (single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ _))
    exact (Nat.not_lt_zero _ h).elim
  have he : A.WideBound (atom (s,a) u) 1 (total u) := atom_tame _ _
  refine (row_bound A j w hw hj _ _ he r hm t).mono ?_ ?_
  · rw [pow_one]
    have hb : 4 ≤ b := Nat.le_add_left _ _
    gcongr
    exact_mod_cast hb
  rw [Nat.mul_succ]

end Family.Transverse

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDTransResidue -/
section
/-! Terms above the initial pole order are regular. This makes the
columnwise truncation equivalent to any sufficiently long finite sum. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family.Transverse

variable (A : Family n K N) (j : Fin K) (w : Fin n → ℂ_[2])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hj : A.slope j ⬝ᵥ w = 1)

lemma pow_mem {V : Submodule ℂ_[2] A.ScalarP} {F : Module.End ℂ_[2] A.ScalarP}
    (hF : ∀ x ∈ V, F x ∈ V) (k : ℕ) (x : A.ScalarP) (hx : x ∈ V) :
    (F^k) x ∈ V := by
  induction k with
  | zero => rwa [pow_zero,one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact hF _ ih

lemma trunc_mem (V : Submodule ℂ_[2] A.ScalarP) (hT : ∀ x ∈ V, T A j x ∈ V)
    (hH : ∀ x ∈ V, H A j w x ∈ V) (k : ℕ) (x : A.ScalarP) (hx : x ∈ V) :
    trunc A j w k x ∈ V := by
  rw [trunc,Weyl.trunc,LinearMap.sum_apply]
  apply V.sum_mem
  intro r _
  rw [Weyl.row,LinearMap.smul_apply]
  apply V.smul_mem
  rw [Weyl.edge]
  split
  · rw [LinearMap.smul_apply,mul_apply_eq_comp]
    exact V.smul_mem _ (pow_mem A hH _ _ (pow_mem A hT _ _ hx))
  rw [LinearMap.smul_apply]
  apply V.smul_mem
  refine pow_mem A ?_ _ _ hx
  intro y hy
  rw [mul_apply_eq_comp]
  exact pow_mem A hT _ _ (hH y hy)

lemma control_exists (x : A.ScalarP) : ∃ k : ℕ, x ∈ A.control j k := by
  obtain ⟨m,hm⟩ := A.wide_exists x
  refine ⟨m+1,?_⟩
  intro s a e he
  rw [pole]
  split
  · have h := (hm (s,a)).order (mem_support_iff.mpr he)
    rw [Finsupp.degree_eq_sum] at h
    exact Nat.succ_le_succ ((single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans h)
  exact Nat.zero_le _

include hw hj

lemma scaled_control (k : ℕ) (x : A.ScalarP) (hx : x ∈ A.control j k) :
    A.scaled j w x ∈ A.control j k := by
  have hy := A.derive_control w _ hw A.norm_gamma j k x hx
  rw [hj,ite_eq_right one_ne_zero] at hy
  rw [scaled,mul_apply_eq_comp]
  refine A.control_mono j ?_ (A.times_control j _ _ _ hy)
  unfold limit
  split_ifs <;> omega

lemma H_control (k : ℕ) (x : A.ScalarP) (hx : x ∈ A.control j k) :
    H A j w x ∈ A.control j (if k=0 then 0 else k+1) := by
  have hy := A.derive_control w _ hw (A.norm_remove j) j k x hx
  rw [hj,ite_eq_right one_ne_zero,ite_eq_left (show A.removeGamma j j = 0 by
    simp [removeGamma])] at hy
  exact hy

lemma H_regular (x : A.ScalarP) (hx : x ∈ A.reg j) : H A j w x ∈ A.reg j :=
  H_control A j w hw hj 0 x hx

lemma active_edge (k : ℕ) (x : A.ScalarP) (hx : x ∈ A.control j k) :
    ((T A j ^ 2 * H A j w)^k) x ∈ A.reg j := by
  induction k generalizing x with
  | zero => rwa [pow_zero,one_apply_eq_self]
  | succ k ih =>
    have hH := H_control A j w hw hj (k+1) x hx
    rw [ite_eq_right (Nat.succ_ne_zero _)] at hH
    rw [pow_succ,mul_apply_eq_comp]
    apply ih
    rw [mul_apply_eq_comp,Tpow]
    simpa only [show k+1+1-2=k by omega] using A.times_control j 2 (k+1+1) _ hH

lemma edge_regular (k : ℕ) (x : A.ScalarP) (hx : x ∈ A.control j k) :
    edge A j w k x ∈ A.reg j := by
  rw [edge,Weyl.edge]
  split
  · rw [LinearMap.smul_apply,mul_apply_eq_comp,Tpow]
    exact (A.reg j).smul_mem _ (pow_mem A (H_regular A j w hw hj) _ _
      ((A.control_iff j k x).mp hx))
  rw [LinearMap.smul_apply]
  exact (A.reg j).smul_mem _ (active_edge A j w hw hj k x hx)

lemma trunc_difference {k m : ℕ} (le : k ≤ m) (x : A.ScalarP) (hx : x ∈ A.control j k) :
    trunc A j w k x - trunc A j w m x ∈ A.reg j := by
  induction m,le using Nat.le_induction with
  | base => rw [sub_self];exact Submodule.zero_mem _
  | succ m hkm ih =>
    have hr : row A j w m x ∈ A.reg j := by
      rw [row,Weyl.row,LinearMap.smul_apply]
      exact (A.reg j).smul_mem _ (edge_regular A j w hw hj m x (A.control_mono j hkm hx))
    have hs : trunc A j w (m+1) = trunc A j w m + row A j w m := by
      rw [trunc,Weyl.trunc,sum_range_succ]
      rfl
    rw [hs,LinearMap.add_apply,← sub_sub]
    exact (A.reg j).sub_mem ih hr

lemma approx (m : ℕ) (x : A.ScalarP) (hx : x ∈ A.control j m) :
    inverseMap A j w x - trunc A j w m x ∈ A.reg j := by
  refine poly_induction (inverseMap A j w - trunc A j w m) x (A.reg j) ?_
  rintro ⟨s,a⟩ u hu
  rw [LinearMap.sub_apply,inverse_atom]
  exact trunc_difference A j w hw hj (hx s a u hu) _ (A.atom_control s a u j _ le_rfl)

end Family.Transverse

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDInverse -/
section
/-! Inversion of the scaled transverse derivative on principal parts. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family.Transverse

variable (A : Family n K N) (j : Fin K) (w : Fin n → ℂ_[2])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hj : A.slope j ⬝ᵥ w = 1)

include hw hj

lemma left (x : A.ScalarP) :
    inverseMap A j w (A.scaled j w x) - x ∈ A.reg j := by
  obtain ⟨k,hk⟩ := control_exists A j x
  have ha := approx A j w hw hj k _ (scaled_control A j w hw hj _ _ hk)
  have he : trunc A j w k (A.scaled j w x) = x - edge A j w k x := by
    rw [scaled_eq A j w hw hj,trunc,← mul_apply_eq_comp,Weyl.trunc_left (weyl A j w hw hj),
      LinearMap.sub_apply,one_apply_eq_self]
  rw [he] at ha
  have hs := (A.reg j).sub_mem ha (edge_regular A j w hw hj _ _ hk)
  rw [sub_sub_eq_add_sub,add_sub_right_comm,add_sub_cancel_right] at hs
  exact hs

lemma right (x : A.ScalarP) :
    A.scaled j w (inverseMap A j w x) - x ∈ A.reg j := by
  obtain ⟨k,hk⟩ := control_exists A j x
  have ha := scaled_control A j w hw hj 0 _ (approx A j w hw hj k x hk)
  have he : A.scaled j w (trunc A j w k x) = x - edge A j w k x := by
    rw [scaled_eq A j w hw hj,trunc,← mul_apply_eq_comp,Weyl.trunc_right (weyl A j w hw hj),
      LinearMap.sub_apply,one_apply_eq_self]
  rw [map_sub,he] at ha
  have hs := (A.reg j).sub_mem ha (edge_regular A j w hw hj _ _ hk)
  rw [sub_sub_eq_add_sub,add_sub_right_comm,add_sub_cancel_right] at hs
  exact hs

lemma regular (x : A.ScalarP) (hx : x ∈ A.reg j) : inverseMap A j w x ∈ A.reg j := by
  simpa [trunc,Weyl.trunc] using approx A j w hw hj 0 x hx

lemma preserves (V : Submodule ℂ_[2] A.ScalarP) (hV : A.reg j ≤ V)
    (hT : ∀ x ∈ V, T A j x ∈ V) (hH : ∀ x ∈ V, H A j w x ∈ V)
    (x : A.ScalarP) (hx : x ∈ V) : inverseMap A j w x ∈ V := by
  obtain ⟨k,hk⟩ := control_exists A j x
  have hh := V.add_mem (hV (approx A j w hw hj k x hk)) (trunc_mem A j w V hT hH k x hx)
  rwa [sub_add_cancel] at hh

end Family.Transverse

namespace Family

theorem inverse (A : Family n K N) (j : Fin K) (w : Fin n → ℂ_[2])
    (hw : ∀ i, ‖w i‖ ≤ 1) (hj : A.slope j ⬝ᵥ w = 1) : Nonempty (A.Inverse j w) :=
  ⟨Transverse.inverseMap A j w,Transverse.inverse_tame A j w hw hj,
    Transverse.left A j w hw hj,Transverse.right A j w hw hj,
    Transverse.regular A j w hw hj,Transverse.preserves A j w hw hj⟩

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDOperatorChop -/
section
/-! Projection to the principal parts on a single divisor. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family

variable (A : Family n K N) (j : Fin K)

def chop : Module.End ℂ_[2] A.ScalarP where
  toFun x t := if j ∈ t.1.val then x t else 0
  map_add' x y := by funext t;split <;> simp_all
  map_smul' c x := by funext t;split <;> simp_all

lemma chop_apply (x : A.ScalarP) (s : A.FaceT) (a : MonicBase.Tag N) :
    A.chop j x (s,a) = if j ∈ s.val then x (s,a) else 0 := rfl

lemma chop_tame : TameMap (A.chop j) := by
  refine ⟨1,1,0,?_⟩
  rintro f m c hc ht ⟨s,a⟩
  rw [A.chop_apply,pow_zero,Nat.cast_one,mul_one,one_mul,Nat.one_mul]
  split
  · exact (ht _).mono le_rfl (Nat.le_succ _)
  exact Tame.zero hc

lemma chop_regular (x : A.ScalarP) : A.chop j x - x ∈ A.reg j := by
  intro s a u hu
  by_cases hs : j ∈ s.val
  · rw [Pi.sub_apply,A.chop_apply,ite_eq_left hs,sub_self] at hu
    exact (hu rfl).elim
  rw [pole,ite_eq_right hs]

lemma chop_zero (x : A.ScalarP) (hx : x ∈ A.reg j) : A.chop j x = 0 := by
  funext ⟨s,a⟩
  rw [A.chop_apply]
  split
  · next hs =>
      apply coeff_ext_zero
      intro u
      by_contra hu
      have hm := hx s a u hu
      rw [pole,ite_eq_left hs] at hm
      exact Nat.not_succ_le_zero _ hm
  rfl

lemma chop_control (i : Fin K) (k : ℕ) (x : A.ScalarP) (hx : x ∈ A.control i k) :
    A.chop j x ∈ A.control i k := by
  intro s a u hu
  rw [A.chop_apply] at hu
  split at hu
  · exact hx s a u hu
  exact (hu rfl).elim

lemma chop_rank (r : ℕ) (x : A.ScalarP) (hx : A.rankGe r x) :
    A.rankGe r (A.chop j x) := by
  intro s a hs
  rw [A.chop_apply,hx s a hs,ite_self]

lemma times_rank_mod (r : ℕ) (x : A.ScalarP) (hx : A.rankGe r x) :
    A.times j 1 x ∈ A.rankSpace r ⊔ A.reg j := by
  apply poly_induction
  rintro ⟨s,a⟩ u hu
  have hs : r ≤ s.val.card := by
    by_contra! h
    rw [hx s a h] at hu
    exact hu rfl
  rw [A.times_atom,pow_one]
  by_cases hp : A.pole s u j = 0
  · exact Submodule.mem_sup_right (A.repack_control _ _ _ _ hp.le)
  rw [A.frac_cancel hp]
  let d := A.pole s u - bit j
  by_cases hd : d j = 0
  · exact Submodule.mem_sup_right (A.repack_control _ _ d _ hd.le)
  apply Submodule.mem_sup_left
  change A.rankGe r (A.repack _)
  refine A.rankGe_of_fraction A.detect r (hs.trans s.property.1) d (A.numer s a u) _
    (fun i hi => A.numer_degree s a u i (hi.trans_le hs)) ?_ _ (A.unpack_repack _ _ _)
  have ht : s.val ⊆ univ.filter (fun i => d i ≠ 0) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases hij : i=j
    · exact hij ▸ hd
    rw [show d i = A.pole s u i - bit j i from rfl,bit_at,ite_eq_right hij,Nat.sub_zero,
      pole,ite_eq_left hi]
    exact Nat.succ_ne_zero _
  apply hs.trans
  rw [← card_image_of_injOn s.property.2]
  exact card_le_card (image_mono A.β ht)

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDOperator -/
section
/-! The primitive on principal parts with scalar control at every
other tangent divisor, and preservation of the rank filtration. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

namespace Family.Inverse

variable {A : Family n K N} {j : Fin K} {w : Fin n → ℂ_[2]}
variable (h : A.Inverse j w)

def operator : Module.End ℂ_[2] A.ScalarP :=
  A.chop j * h.R * A.times j (A.limit j+1)

lemma operator_apply (x : A.ScalarP) :
    h.operator x = A.chop j (h.R (A.times j (A.limit j+1) x)) := rfl

lemma operator_tame : TameMap h.operator :=
  ((A.chop_tame j).mul h.tame).mul (A.times_tame j _)

lemma operator_right (hw : ∀ i, ‖w i‖ ≤ 1) (hj : A.slope j ⬝ᵥ w = 1) (x : A.ScalarP) :
    A.times j (A.limit j+1) (A.derive w A.γ (h.operator x) - x) ∈ A.reg j := by
  let y := A.times j (A.limit j+1) x
  have hR := h.right y
  have he := Transverse.scaled_control A j w hw hj 0 _ (A.chop_regular j (h.R y))
  have ha := (A.reg j).add_mem he hR
  rw [map_sub,sub_add_sub_cancel] at ha
  rw [map_sub]
  exact ha

lemma operator_left (x : A.ScalarP) :
    h.operator (A.derive w A.γ x) - x ∈ A.reg j := by
  have ha := (A.reg j).add_mem (A.chop_regular j (h.R (A.scaled j w x))) (h.left x)
  rw [sub_add_sub_cancel] at ha
  exact ha

lemma operator_zero (x : A.ScalarP) (hx : x ∈ A.control j (A.limit j+1)) :
    h.operator x = 0 :=
  A.chop_zero j _ (h.regular _ ((A.control_iff j _ x).mp hx))

lemma operator_preserves (hw : ∀ i, ‖w i‖ ≤ 1) (V : Submodule ℂ_[2] A.ScalarP)
    (hch : ∀ x ∈ V, A.chop j x ∈ V)
    (ht : ∀ x ∈ V, A.times j 1 x ∈ V ⊔ A.reg j)
    (hd : ∀ x ∈ V, A.derive w (A.removeGamma j) x ∈ V)
    (x : A.ScalarP) (hx : x ∈ V) : h.operator x ∈ V := by
  let W := V ⊔ A.reg j
  have ht' : ∀ y ∈ W, A.times j 1 y ∈ W := by
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact W.add_mem (ht u hu) (Submodule.mem_sup_right (A.times_guard j j 1 0 v hv))
  have hd' : ∀ y ∈ W, A.derive w (A.removeGamma j) y ∈ W := by
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    have hr := A.derive_control w _ hw (A.norm_remove j) j 0 v hv
    have hz : A.removeGamma j j = 0 := by simp [removeGamma]
    rw [ite_eq_left hz,ite_eq_left rfl,ite_self] at hr
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hd u hu,_,hr,rfl⟩
  have hp := Transverse.pow_mem A ht' (A.limit j+1) x (Submodule.mem_sup_left hx)
  rw [show A.times j 1 ^ (A.limit j+1) = A.times j (A.limit j+1)
    from Transverse.Tpow A j _] at hp
  have hh := h.preserves W le_sup_right ht' hd' _ hp
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hh
  rw [operator_apply,← he,map_add,A.chop_zero j v hv,add_zero]
  exact hch _ hu

lemma operator_control (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin K) (_hij : i ≠ j)
    (hi : A.slope i ⬝ᵥ w = 0) (k : ℕ) (x : A.ScalarP) (hx : x ∈ A.control i k) :
    h.operator x ∈ A.control i k := by
  refine h.operator_preserves hw (A.control i k) (A.chop_control j i k)
    (fun y hy => Submodule.mem_sup_left (A.times_guard i j 1 k y hy)) ?_ x hx
  intro y hy
  have he := A.derive_control w _ hw (A.norm_remove j) i k y hy
  rwa [ite_eq_left hi] at he

lemma operator_rank (hw : ∀ i, ‖w i‖ ≤ 1) (r : ℕ) (x : A.ScalarP) (hx : A.rankGe r x) :
    A.rankGe r (h.operator x) :=
  h.operator_preserves hw (A.rankSpace r) (A.chop_rank j r) (A.times_rank_mod j r)
    (A.rank_derive w _ hw (A.norm_remove j) r) x hx

end Family.Inverse

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
