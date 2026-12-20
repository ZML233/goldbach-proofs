import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDProjBasic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDivDefs

/- RelDTrans -/
section
/-!
Scalar transverse operators. Inversion will be performed modulo the
regular terms on one divisor, with the other poles constrained separately.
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

def control (j : Fin K) (k : ℕ) : Submodule ℂ_[2] A.ScalarP := {
  carrier := {f | ∀ s a (e : Index (Var n)), (f (s,a)).coeff (expn e) ≠ 0 → A.pole s e j ≤ k}
  zero_mem' := fun _ _ _ h => (h rfl).elim, add_mem' := by
    intro f g hf hg s a e he
    by_cases h : (f (s,a)).coeff (expn e) = 0
    · exact hg s a e fun h' => he (by
        change (f (s,a)).coeff (expn e) + (g (s,a)).coeff (expn e) = 0
        rw [h,h',add_zero])
    exact hf s a e h
  smul_mem' := by
    intro c f hf s a e he
    exact hf s a e fun h => he (by rw [Pi.smul_apply,coeff_smul,h,smul_zero]) }

abbrev reg (j : Fin K) := A.control j 0

def times (j : Fin K) (k : ℕ) : Module.End ℂ_[2] A.ScalarP :=
  A.repack.comp ((LinearMap.mulLeft ℂ_[2] (put (A.L j)^k)).comp A.unpackScalar)

def derive (w : Fin n → ℂ_[2]) (γ : Fin K → ℂ_[2]) : Module.End ℂ_[2] A.ScalarP :=
  A.repack.comp ((A.direction w γ).comp A.unpackScalar)

def scaled (j : Fin K) (w : Fin n → ℂ_[2]) : Module.End ℂ_[2] A.ScalarP :=
  A.times j (A.limit j + 1) * A.derive w A.γ

def removeGamma (j i : Fin K) := if i = j then 0 else A.γ i

structure Inverse (j : Fin K) (w : Fin n → ℂ_[2]) where
  R : Module.End ℂ_[2] A.ScalarP
  tame : TameMap R
  left : ∀ x, R (A.scaled j w x) - x ∈ A.reg j
  right : ∀ x, A.scaled j w (R x) - x ∈ A.reg j
  regular : ∀ x ∈ A.reg j, R x ∈ A.reg j
  preserves : ∀ V : Submodule ℂ_[2] A.ScalarP, A.reg j ≤ V →
    (∀ x ∈ V, A.times j 1 x ∈ V) →
    (∀ x ∈ V, A.derive w (A.removeGamma j) x ∈ V) →
    ∀ x ∈ V, R x ∈ V

theorem norm_gamma (j : Fin K) : ‖A.γ j‖ ≤ 1 := by
  by_cases hj : A.γ j = 0
  · simp [hj]
  exact (A.normγ j hj).le

theorem norm_remove (j i : Fin K) : ‖A.removeGamma j i‖ ≤ 1 := by
  rw [removeGamma]
  split
  · simp
  exact A.norm_gamma _
end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDTimes -/
section
/-!
Multiplication by a divisor lowers its pole order. Conversely pole
order at most k is equivalent to regularity after multiplying by its
k-th power. All degree estimates here are linear.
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

theorem mem_control (j : Fin K) (k : ℕ) (x : A.ScalarP) :
    x ∈ A.control j k ↔
      ∀ s a (e : Index (Var n)), (x (s,a)).coeff (expn e) ≠ 0 → A.pole s e j ≤ k := Iff.rfl

theorem control_mono (j : Fin K) {k m : ℕ} (h : k ≤ m) : A.control j k ≤ A.control j m :=
  fun _ hx s a e he => (hx s a e he).trans h

theorem atom_control (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n))
    (j : Fin K) (k : ℕ) (h : A.pole s e j ≤ k) : atom (s,a) e ∈ A.control j k := by
  intro t b u hu
  rw [atom_coefficient] at hu
  obtain ⟨h₁,h₂⟩ := of_not_not fun h => hu (ite_eq_right h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
  subst u
  exact h

theorem repack_control (p : RingPoly n) (k : ℕ) (d : Fin K → ℕ) (j : Fin K)
    {m : ℕ} (hd : d j ≤ m) : A.repack (A.fraction p k d) ∈ A.control j m :=
  fun s a e he => (A.repack_support p k d s a e he j).trans hd

theorem times_atom (j : Fin K) (k : ℕ) (s : A.FaceT) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.times j k (atom (s,a) e) =
    A.repack (A.fraction (A.L j ^ k * A.numer s a e)
      (MonicBase.den none a (A.free s e)) (A.pole s e)) := by
  change A.repack (put (A.L j)^k * A.unpackScalar (atom (s,a) e)) = _
  rw [A.unpackScalar_atom,A.fraction_scalar,fraction,fraction,map_mul put,map_pow put,
    mul_div_assoc,mul_div_assoc]

theorem unpack_times (j : Fin K) (k : ℕ) (x : A.ScalarP) :
    A.unpackScalar (A.times j k x) = put (A.L j)^k * A.unpackScalar x := by
  suffices A.unpackScalar.comp (A.times j k) =
      (LinearMap.mulLeft ℂ_[2] (put (A.L j)^k)).comp A.unpackScalar from
    DFunLike.congr_fun this x
  apply by_columns
  rintro ⟨s,a⟩ u
  rw [LinearMap.comp_apply,A.times_atom,A.unpack_repack,LinearMap.comp_apply,
    LinearMap.mulLeft_apply,A.unpackScalar_atom,A.fraction_scalar,fraction,fraction,map_mul put,map_pow put,
    mul_div_assoc,mul_div_assoc]

theorem times_zero (j : Fin K) (x : A.ScalarP) : A.times j 0 x = x := by
  apply A.unpackScalar_inj
  rw [A.unpack_times,pow_zero,one_mul]

theorem times_add (j : Fin K) (k m : ℕ) (x : A.ScalarP) :
    A.times j (k+m) x = A.times j k (A.times j m x) := by
  apply A.unpackScalar_inj
  rw [A.unpack_times,A.unpack_times,A.unpack_times,pow_add,mul_assoc]

theorem times_column (j : Fin K) (k : ℕ) (s : A.FaceT) (a : MonicBase.Tag N)
    (u : Index (Var n)) (m : ℕ) (hm : total u ≤ m) (t : A.Label) :
    Tame (A.times j k (atom (s,a) u) t) 1 (orderCost K N * (m+k) + orderCost K N) := by
  rw [A.times_atom]
  have hn : Tame (A.numer s a u) 1 (total (MonicBase.idx none a (A.free s u))) :=
    Tame.multi_good Tame.variable' _
  have h := A.order_repack s a u 0 m hm (A.pole s u) (fun i => Nat.le_add_right ..)
  refine (A.repack_tame _ _ (((A.linear_tame j).pow k).mul hn) t).mono (one_mul _).le ?_
  rw [Nat.one_mul,Nat.mul_add]
  simp only [Nat.add_zero] at h
  have hk : k ≤ orderCost K N * k := Nat.le_mul_of_pos_left _ (by unfold orderCost;omega)
  omega

theorem wide_times (j : Fin K) (k : ℕ) (f : A.ScalarP) (m : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (ht : A.WideBound f c m) :
    A.WideBound (A.times j k f) c (orderCost K N * (m+k) + orderCost K N) := by
  intro t
  rw [on_columns (A.times j k)]
  simp only [Finset.sum_apply,Pi.smul_apply]
  refine Tame.tsum _ _ hc ?_
  rintro ⟨s,a⟩ _
  refine Tame.tsum _ _ hc ?_
  intro u hu
  have hm : total (⇑u) ≤ m := by
    have hu' := (ht (s,a)).order hu
    rwa [Finsupp.degree_eq_sum] at hu'
  exact ((A.times_column j k s a u m hm t).smul _).mono
    (by rw [mul_one];exact (ht (s,a)).size _) le_rfl

theorem times_tame (j : Fin K) (k : ℕ) : TameMap (A.times j k) := by
  refine ⟨orderCost K N,orderCost K N*k+orderCost K N+1,0,fun x m c hc ht t => ?_⟩
  refine (A.wide_times j k x m c hc ht t).mono ?_ ?_
  · rw [pow_zero,mul_one]
    apply le_mul_of_one_le_left hc
    exact_mod_cast Nat.succ_pos _
  rw [Nat.mul_add]
  omega

theorem times_guard (i j : Fin K) (k m : ℕ) (x : A.ScalarP) (h : x ∈ A.control i m) :
    A.times j k x ∈ A.control i m := by
  apply poly_induction
  rintro ⟨s,a⟩ u hu
  rw [A.times_atom]
  exact A.repack_control _ _ _ _ (h s a u hu)

theorem times_one_control (j : Fin K) (m : ℕ) (x : A.ScalarP) (h : x ∈ A.control j m) :
    A.times j 1 x ∈ A.control j (m-1) := by
  apply poly_induction
  rintro ⟨s,a⟩ u hu
  rw [A.times_atom,pow_one]
  by_cases hj : A.pole s u j = 0
  · exact A.repack_control _ _ _ _ (by rw [hj];exact Nat.zero_le _)
  rw [A.frac_cancel hj]
  apply A.repack_control
  rw [Pi.sub_apply,bit_at,ite_eq_left rfl]
  exact Nat.sub_le_sub_right (h s a u hu) _

theorem times_control (j : Fin K) (k m : ℕ) (x : A.ScalarP) (h : x ∈ A.control j m) :
    A.times j k x ∈ A.control j (m-k) := by
  induction k with
  | zero => rw [A.times_zero,Nat.sub_zero];exact h
  | succ k ih =>
    rw [Nat.add_comm k 1,A.times_add,Nat.add_comm 1 k,← Nat.sub_sub]
    exact A.times_one_control _ _ _ ih

def divide (j : Fin K) (k : ℕ) : Module.End ℂ_[2] A.ScalarP :=
  A.repack.comp ((LinearMap.mulLeft ℂ_[2] (put (A.L j)^k)⁻¹).comp A.unpackScalar)

theorem divide_times (j : Fin K) (k : ℕ) (x : A.ScalarP) : A.divide j k (A.times j k x) = x := by
  change A.repack ((put (A.L j)^k)⁻¹ * A.unpackScalar (A.times j k x)) = _
  rw [A.unpack_times,inv_mul_cancel_left₀ (pow_ne_zero _ (put_ne (A.L_ne j))),A.repack_unpack]

theorem divide_fraction (j : Fin K) (k : ℕ) (p : RingPoly n) (m : ℕ) (d : Fin K → ℕ) :
    (put (A.L j)^k)⁻¹ * A.fraction p m d = A.fraction p m (d+k • bit j) := by
  have he : A.den (d+k • bit j) = A.den d * (A.L j)^k := by
    rw [den,den,multi_add]
    congr 1
    rw [← multi_bit (L:=A.L) j]
    simp only [multi,← Finset.prod_pow,Pi.smul_apply,smul_eq_mul,Nat.mul_comm k,← pow_mul]
  simp only [fraction,he,map_mul,map_pow,div_eq_mul_inv,mul_inv]
  ring

theorem divide_control (j : Fin K) (k m : ℕ) (x : A.ScalarP) (h : x ∈ A.control j m) :
    A.divide j k x ∈ A.control j (m+k) := by
  apply poly_induction
  rintro ⟨s,a⟩ u hu
  change A.repack ((put (A.L j)^k)⁻¹ * A.unpackScalar (atom (s,a) u)) ∈ _
  rw [A.unpackScalar_atom,A.fraction_scalar,A.divide_fraction]
  apply A.repack_control
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bit_at,ite_eq_left rfl,Nat.mul_one]
  exact Nat.add_le_add_right (h s a u hu) _

theorem control_iff (j : Fin K) (k : ℕ) (x : A.ScalarP) :
    x ∈ A.control j k ↔ A.times j k x ∈ A.reg j := by
  constructor
  · intro hx
    simpa only [Nat.sub_self,reg] using A.times_control j k k x hx
  intro hx
  simpa only [Nat.zero_add,A.divide_times] using A.divide_control j k 0 _ hx

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
