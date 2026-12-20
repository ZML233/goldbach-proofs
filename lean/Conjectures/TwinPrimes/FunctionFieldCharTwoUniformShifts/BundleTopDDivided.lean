import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeARead
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual

/- TopDDivided -/
section
/-! Divided powers after projection to the first free coordinate. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N}

namespace Comparison

variable (C : A.Comparison) (i : Fin n) (B : Module.End ℂ_[2] (A.Layer i.val))
    (hB : ∀ f : A.Layer i.val, (B f).val = C.block i.val i f.val)

include hB

lemma power_vertical (k : ℕ) (f : A.Layer i.val) :
    A.vertical i.val (A.unpackScalar ((B^k) f).val - (A.conn i ^ k) (A.unpackScalar f.val)) := by
  induction k with
  | zero =>
    simp only [pow_zero,one_apply_eq_self,sub_self]
    exact vertical.zero _ _
  | succ k ih =>
    rw [pow_succ',pow_succ' (A.conn i),mul_apply_eq_comp,mul_apply_eq_comp,hB]
    have he := (C.block_vertical i ((B^k) f).property).add (C.conn_vertical i ih)
    rw [map_sub,sub_add_sub_cancel] at he
    exact he

theorem divided_block :
    ∃ b d : ℕ, ∀ k : ℕ, ∀ f : A.Layer i.val, ∀ m : ℕ, ∀ c : ℝ, 0 ≤ c →
      A.WideBound f.val c m →
      A.WideBound ((k.factorial : ℂ_[2])⁻¹ • ((B ^ k) f).val)
        ((b:ℝ) * ((m:ℝ)+k+1)^d * c) (b*(m+k)+b) := by
  obtain ⟨a,e,ha⟩ := C.vertical i.val i.isLt.le
  obtain ⟨b,d,hd⟩ := C.divided
  let s := a*(b+1)^e*b + a*(b+1)
  refine ⟨s,e+d,?_⟩
  intro k f m c hc hf
  let u := (k.factorial : ℂ_[2])⁻¹
  have hr : A.scalarLayer i.val f.val := f.property
  obtain ⟨g,hg,he,ht⟩ := hd i.val i k f.val hr.ge
  have hv : A.vertical i.val
      (A.unpackScalar (u • ((B^k) f).val) - A.unpackScalar g) := by
    rw [map_smul,he]
    have hh := (C.power_vertical i B hB k f).smul u
    rw [smul_sub] at hh
    exact hh
  have hw := ha (u • ((B^k) f).val) g ((A.Layer _).smul_mem u ((B^k) f).property)
    hg hv _ _ (by positivity) (ht m c hc hf)
  intro t
  refine (hw t).mono ?_ ?_
  · have h₁ : ((b*(m+k)+b:ℕ):ℝ)+1 ≤ ((b:ℝ)+1)*((m:ℝ)+k+1) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) k]
    have h₂ : (↑(a*(b+1)^e*b:ℕ):ℝ) ≤ (s:ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
    calc
      _ ≤ (a:ℝ)*(((b:ℝ)+1)*((m:ℝ)+k+1))^e * ((b:ℝ)*((m:ℝ)+k+1)^d*c) := by gcongr
      _ = (↑(a*(b+1)^e*b:ℕ):ℝ)*((m:ℝ)+k+1)^(e+d)*c := by
        push_cast
        rw [mul_pow,pow_add]
        ring
      _ ≤ _ := by gcongr
  · have hs : a*(b+1) ≤ s := Nat.le_add_left _ _
    calc
      _ ≤ a*(b+1)*(m+k)+a*(b+1) := by nlinarith [Nat.zero_le (a*(m+k))]
      _ ≤ _ := by gcongr

end Comparison

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- TopDRisingNewton -/
section
/-! Interpolation on nonpositive integers by rising binomials. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open Finset
open scoped Classical

namespace Newton

open Polynomial IsUltrametricDist

def rise : ℕ → Polynomial ℂ_[2]
  | 0 => 1
  | j+1 => C (((j+1:ℕ):ℂ_[2])⁻¹) * ((X + C (j:ℂ_[2])) * rise j)

lemma rise_deg (j : ℕ) : (rise j).natDegree ≤ j := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [rise]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_add_C]
    omega

lemma rise_eval (k j : ℕ) :
    (rise j).eval (-(k:ℂ_[2])) = (-1)^j * (k.choose j : ℂ_[2]) := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [rise,eval_mul,eval_C,eval_mul,eval_add,eval_X,eval_C,ih,pow_succ]
    by_cases h : j ≤ k
    · have hj : ((j+1:ℕ):ℂ_[2]) ≠ 0 := by exact_mod_cast j.succ_ne_zero
      have ht := congrArg (Nat.cast : ℕ → ℂ_[2]) (Nat.choose_succ_right_eq k j)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at ht
      apply mul_left_cancel₀ hj
      rw [mul_inv_cancel_left₀ hj]
      calc
        _ = -(-1:ℂ_[2])^j * ((k.choose j:ℂ_[2]) * ((k:ℂ_[2]) - j)) := by ring
        _ = _ := by rw [← ht]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < j),
        Nat.choose_eq_zero_of_lt (by omega : k < j+1)]
      simp

lemma rise_norm (k j : ℕ) : ‖(rise j).eval (-(k:ℂ_[2]))‖ ≤ 1 := by
  rw [rise_eval,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact norm_natCast_le_one _ _

lemma rise_diag (j : ℕ) : (rise j).eval (-(j:ℂ_[2])) = (-1)^j := by
  rw [rise_eval,Nat.choose_self,Nat.cast_one,mul_one]

lemma combine_le (n k : ℕ) (b : ℕ → ℂ_[2]) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ j, ‖b j‖ ≤ D) :
    ‖∑ j ∈ range n, b j * (rise j).eval (-(k:ℂ_[2]))‖ ≤ D := by
  apply norm_sum_le_of_forall_le_of_nonneg hD
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (rise_norm k j)).trans (hb j)

lemma interpolate (f : Polynomial ℂ_[2]) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ k : ℕ, ‖f.eval (-(k:ℂ_[2]))‖ ≤ D) (n : ℕ) :
    ∃ b : ℕ → ℂ_[2], (∀ j, ‖b j‖ ≤ D) ∧
      ∀ k < n, ∑ j ∈ range n, b j * (rise j).eval (-(k:ℂ_[2])) = f.eval (-(k:ℂ_[2])) := by
  induction n with
  | zero => exact ⟨0,fun j => by simpa,fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := ih
    let c := f.eval (-(n:ℂ_[2])) - ∑ j ∈ range n, b j * (rise j).eval (-(n:ℂ_[2]))
    have hc : ‖c‖ ≤ D := by
      unfold c
      rw [sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans (max_le (hf n)
        (by rw [norm_neg];exact combine_le n n b hD hb))
    let b' := fun j => if j=n then c * (-1:ℂ_[2])^n else b j
    refine ⟨b',fun j => ?_,fun k hk => ?_⟩
    · unfold b'
      split
      · simpa [norm_mul] using hc
      exact hb j
    · have hu : ∑ j ∈ range n, b' j * (rise j).eval (-(k:ℂ_[2])) =
          ∑ j ∈ range n, b j * (rise j).eval (-(k:ℂ_[2])) := by
        refine sum_congr rfl fun j hj => ?_
        simp only [b',ite_eq_right (mem_range.mp hj).ne]
      rw [sum_range_succ,hu]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h|h
      · rw [rise_eval,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,mul_zero,add_zero,
          he _ h]
      · subst k
        rw [rise_diag,show b' n = c * (-1:ℂ_[2])^n by simp [b'],mul_assoc,← mul_pow]
        simp [c]

lemma expansion (f : Polynomial ℂ_[2]) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ k : ℕ, ‖f.eval (-(k:ℂ_[2]))‖ ≤ D) (n : ℕ) (hn : f.natDegree ≤ n) :
    ∃ b : ℕ → ℂ_[2], (∀ j, ‖b j‖ ≤ D) ∧
      f = ∑ j ∈ range (n+1), C (b j) * rise j := by
  obtain ⟨b,hb,he⟩ := interpolate f hD hf (n+1)
  refine ⟨b,hb,eq_of_natDegree_lt_card_of_eval_eq _ _
    (f:=fun k : Fin (n+1) => -(k.val:ℂ_[2])) ?_ ?_ ?_⟩
  · intro i j h
    exact Fin.ext (Nat.cast_injective (neg_injective h))
  · intro k
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C]
    exact (he k.val k.isLt).symm
  · rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    refine max_le hn (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
    exact (natDegree_C_mul_le _ _).trans
      ((rise_deg j).trans (Nat.le_of_lt_succ (mem_range.mp hj)))

end Newton

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDRisingBezout -/
section
/-! A reciprocal modulo the normalized falling product. The recursion controls
the value at zero as well as the values on the negative integers. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open Finset
open scoped Classical

namespace Newton

open Polynomial IsUltrametricDist

def project : ℕ → Polynomial ℂ_[2]
  | 0 => 1
  | m+1 => project m * (1 - X * C (((m+1:ℕ):ℂ_[2])⁻¹))

def recip : ℕ → Polynomial ℂ_[2]
  | 0 => 0
  | m+1 => recip m + C (((m+1:ℕ):ℂ_[2])⁻¹) * project m

def inversePower (m : ℕ) : ℕ → Polynomial ℂ_[2]
  | 0 => 0
  | r+1 => inversePower m r + recip m * project m ^ r

lemma project_deg (m : ℕ) : (project m).natDegree ≤ m := by
  induction m with
  | zero => simp [project]
  | succ m ih =>
    rw [project]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    refine (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    simp

lemma recip_deg (m : ℕ) : (recip m).natDegree ≤ m := by
  induction m with
  | zero => simp [recip]
  | succ m ih =>
    rw [recip]
    refine (natDegree_add_le _ _).trans ?_
    exact (max_le ih ((natDegree_C_mul_le _ _).trans (project_deg m))).trans (Nat.le_succ _)

lemma inversePower_deg (m r : ℕ) : (inversePower m r).natDegree ≤ m*r := by
  induction r with
  | zero => simp [inversePower]
  | succ r ih =>
    rw [inversePower,Nat.mul_succ]
    refine (natDegree_add_le _ _).trans (max_le (ih.trans (Nat.le_add_right _ _))
      (natDegree_mul_le.trans ?_))
    rw [Nat.add_comm (m*r),Nat.mul_comm m r]
    exact Nat.add_le_add (recip_deg m)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (project_deg m)))

lemma recip_spec (m : ℕ) : X * recip m = 1 - project m := by
  induction m with
  | zero => simp [recip,project]
  | succ m ih =>
    rw [recip,project,mul_add,ih]
    ring

lemma inversePower_spec (m r : ℕ) : X * inversePower m r = 1 - project m ^ r := by
  induction r with
  | zero => simp [inversePower]
  | succ r ih =>
    rw [inversePower,mul_add,ih,← mul_assoc,recip_spec,pow_succ]
    ring

lemma project_eval (m k : ℕ) :
    (project m).eval (-(k:ℂ_[2])) = ((k+m).choose k : ℂ_[2]) := by
  induction m with
  | zero => simp [project]
  | succ m ih =>
    rw [project,eval_mul,ih,eval_sub,eval_one,eval_mul,eval_X,eval_C]
    have hm : ((m+1:ℕ):ℂ_[2]) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have ht := congrArg (Nat.cast : ℕ → ℂ_[2]) (Nat.choose_mul_succ_eq (k+m) k)
    rw [show k+m+1-k=m+1 by omega,Nat.cast_mul,Nat.cast_mul] at ht
    apply mul_right_cancel₀ hm
    rw [← Nat.add_assoc,← ht,mul_assoc,sub_mul,mul_assoc,inv_mul_cancel₀ hm]
    push_cast
    ring

lemma project_norm (m k : ℕ) : ‖(project m).eval (-(k:ℂ_[2]))‖ ≤ 1 := by
  rw [project_eval]
  exact norm_natCast_le_one _ _

lemma scalar_norm (m : ℕ) : ‖((m:ℂ_[2])⁻¹)‖ ≤ (m:ℝ) := by
  by_cases h : m = 0
  · simp [h]
  have hm : (m:ℚ_[2]) ≠ 0 := by exact_mod_cast h
  have he : (m:ℂ_[2]) = ((m:ℚ_[2]) : ℂ_[2]) :=
    (map_natCast (algebraMap ℚ_[2] ℂ_[2]) _).symm
  rw [norm_inv,he,PadicComplex.norm_extends',Padic.norm_eq_zpow_neg_valuation hm,
    Padic.valuation_natCast,zpow_neg,inv_inv,zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h) (pow_multiplicity_dvd 2 m)

lemma recip_norm (m k : ℕ) : ‖(recip m).eval (-(k:ℂ_[2]))‖ ≤ (m:ℝ) := by
  induction m with
  | zero => simp [recip]
  | succ m ih =>
    rw [recip,eval_add,eval_mul,eval_C]
    apply (norm_add_le_max _ _).trans
    refine max_le (ih.trans (by exact_mod_cast Nat.le_succ _)) ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (project_norm m k)).trans (scalar_norm _)

lemma inversePower_norm (m r k : ℕ) : ‖(inversePower m r).eval (-(k:ℂ_[2]))‖ ≤ (m:ℝ) := by
  induction r with
  | zero => simp [inversePower]
  | succ r ih =>
    rw [inversePower,eval_add,eval_mul,eval_pow]
    apply (norm_add_le_max _ _).trans
    refine max_le ih ?_
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (project_norm m k))).trans (recip_norm m k)

lemma inverse_expansion (m r : ℕ) :
    ∃ b : ℕ → ℂ_[2], (∀ j, ‖b j‖ ≤ (m:ℝ)) ∧
      inversePower m r = ∑ j ∈ range (m*r+1), C (b j) * rise j :=
  expansion _ (Nat.cast_nonneg m) (inversePower_norm m r) _ (inversePower_deg m r)

end Newton

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDIntegral -/
section
/-! Termwise integration in an untwisted free coordinate. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} (A : Family n K N) (i : Fin n)

def integrate : Module.End ℂ_[2] A.ScalarP :=
  columns (fun a u => ((u (some i)+1:ℕ):ℂ_[2])⁻¹ • atom a (Pi.single (some i) 1 + u))

theorem integrate_atom (a : A.Label) (u : Index (Var n)) :
    A.integrate i (atom a u) = ((u (some i)+1:ℕ):ℂ_[2])⁻¹ •
      atom a (Pi.single (some i) 1 + u) := columns_atom _ _ _

theorem integrate_tame : TameMap (A.integrate i) := by
  apply columns_tame (r:=1) (s:=1) (p:=1)
  intro a u z
  rw [integrate_atom,Pi.smul_apply]
  refine ((atom_tame a (Pi.single (some i) 1 + u) z).smul _).mono ?_ ?_
  · rw [mul_one,Nat.cast_one,one_mul,pow_one]
    refine (Newton.scalar_norm _).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    have h : u (some i) ≤ total u :=
      single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ _)
    gcongr
  rw [total_add]
  simp [total,Pi.single_apply,Nat.add_comm]

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- TopDRising -/
section
/-! Inverting a filtered Euler operator using divided powers. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open Finset
open scoped Classical

open Polynomial hiding smul_pow
variable {M : Type} [AddCommGroup M] [Module ℂ_[2] M]

namespace Newton

lemma project_multiple (T : Module.End ℂ_[2] M) (m : ℕ) :
    ∃ c : ℂ_[2], aeval T (project m) = c • falling T m := by
  induction m with
  | zero => exact ⟨1,by simp [project,falling]⟩
  | succ m ih =>
    obtain ⟨c,hc⟩ := ih
    let u := ((m+1:ℕ):ℂ_[2])
    have hu : u ≠ 0 := by unfold u; exact_mod_cast m.succ_ne_zero
    have he : 1 - T * algebraMap ℂ_[2] (Module.End ℂ_[2] M) u⁻¹ =
        (-u⁻¹) • (T - u • 1) := by
      rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,neg_smul,smul_sub,
        smul_smul,inv_mul_cancel₀ hu,one_smul,neg_sub]
    refine ⟨c * -u⁻¹,?_⟩
    rw [project,map_mul,hc,map_sub,map_one,map_mul,aeval_X,aeval_C,he,
      smul_mul_assoc,mul_smul_comm,smul_smul,falling]

lemma project_annihilates (T : Module.End ℂ_[2] M) (m r : ℕ) (x : M)
    (h : (falling T m ^ r) x = 0) : aeval T (project m ^ r) x = 0 := by
  obtain ⟨c,hc⟩ := project_multiple T m
  rw [map_pow,hc,smul_pow,LinearMap.smul_apply,h,smul_zero]

lemma inverse_on (T : Module.End ℂ_[2] M) (m r : ℕ) (x : M)
    (h : (falling T m ^ r) x = 0) : T (aeval T (inversePower m r) x) = x := by
  have he := congrArg (aeval T) (inversePower_spec m r)
  rw [map_mul,aeval_X,map_sub,map_one] at he
  rw [← mul_apply_eq_comp,he,LinearMap.sub_apply,project_annihilates _ _ _ _ h,sub_zero]
  rfl

lemma move_euler (B Y : Module.End ℂ_[2] M) (h : B * (B * Y - Y * B - 1) = 0) :
    B * (B * Y) = (B * Y + 1) * B := by
  rw [mul_sub,mul_sub,mul_one,sub_eq_zero,sub_eq_iff_eq_add,← mul_assoc B Y B] at h
  rw [h,add_mul,one_mul,add_comm]

lemma power_move (B Y : Module.End ℂ_[2] M) (h : B * (B * Y - Y * B - 1) = 0) (j : ℕ) :
    B^(j+1) * Y = (B * Y + (j:ℂ_[2]) • 1) * B^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' B (j+1),mul_assoc,ih,← mul_assoc,mul_add,move_euler B Y h,
      mul_smul_comm,mul_one,pow_succ' B j,← mul_assoc,Nat.cast_succ,add_smul,one_smul]
    congr 1
    simp only [add_mul,smul_mul_assoc,one_mul]
    abel

lemma rise_operator (B Y : Module.End ℂ_[2] M) (h : B * (B * Y - Y * B - 1) = 0) (j : ℕ) :
    aeval (B*Y) (rise j) = (j.factorial:ℂ_[2])⁻¹ • (B^j * Y^j) := by
  induction j with
  | zero => simp [rise]
  | succ j ih =>
    rw [rise,map_mul,map_mul,map_add,aeval_X,aeval_C,aeval_C,ih,
      ← Algebra.smul_def,Algebra.algebraMap_eq_smul_one,mul_smul_comm,← mul_assoc,
      ← power_move B Y h,mul_assoc,← pow_succ',smul_smul,Nat.factorial_succ,Nat.cast_mul,
      mul_inv]

end Newton

theorem invert_rising (B Y : Module.End ℂ_[2] M)
    (h : B * (B * Y - Y * B - 1) = 0) (m r : ℕ) :
    ∃ b : ℕ → ℂ_[2], (∀ j, ‖b j‖ ≤ (m:ℝ) + 1) ∧
      ∀ x : M, (falling (B*Y) m ^ r) x = 0 →
        B (Y (∑ j ∈ range (m*r+1), b j • ((j.factorial:ℂ_[2])⁻¹ • ((B^j) ((Y^j) x))))) = x := by
  obtain ⟨b,hb,he⟩ := Newton.inverse_expansion m r
  refine ⟨b,fun j => (hb j).trans (le_add_of_nonneg_right zero_le_one),?_⟩
  intro x hx
  have hi := Newton.inverse_on (B*Y) m r x hx
  rw [he,map_sum,LinearMap.sum_apply,mul_apply_eq_comp] at hi
  simp only [map_mul,aeval_C,← Algebra.smul_def,LinearMap.smul_apply,
    Newton.rise_operator B Y h,mul_apply_eq_comp] at hi
  exact hi

theorem invertRising (M : Type) [AddCommGroup M] [Module ℂ_[2] M] : InvertRising M :=
  invert_rising

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDRisingLayer -/
section
/-! The filtration by kernels of the powers of the horizontal derivative. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open Finset
open scoped Classical

namespace Newton

variable {M : Type} [AddCommGroup M] [Module ℂ_[2] M]
variable {B Y : Module.End ℂ_[2] M} (h : B * (B * Y - Y * B - 1) = 0)

include h

lemma vanishing_monomial (x : M) (hx : B x = 0) (k : ℕ) :
    (B^(k+1)) ((Y^k) x) = 0 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ' Y,mul_apply_eq_comp,← mul_apply_eq_comp (B^(k+1+1)),power_move B Y h,
      mul_apply_eq_comp,ih,map_zero]

lemma commute_offset (m : ℕ) : SemiconjBy (B^m)
    (B*Y - ((m+1:ℕ):ℂ_[2]) • 1) (B*Y - 1) := by
  change B^m * _ = _ * B^m
  rw [mul_sub,← mul_assoc,← pow_succ,power_move B Y h,sub_mul,add_mul,mul_smul_comm,
    mul_one,smul_mul_assoc,one_mul,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  abel

lemma defect_kernel (s : ℕ) (x : M) (hx : B x = 0) :
    ((B*Y-1)^s) x = ((B*Y-Y*B-1)^s) x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    have h1 : (B*Y-1) x = (B*Y-Y*B-1) x := by
      simp only [LinearMap.sub_apply,mul_apply_eq_comp,hx,map_zero,sub_zero]
    have h2 : B ((B*Y-Y*B-1) x) = 0 := by
      rw [← mul_apply_eq_comp,h,LinearMap.zero_apply]
    rw [pow_succ,pow_succ (B*Y-Y*B-1),mul_apply_eq_comp,mul_apply_eq_comp,h1,ih _ h2]

lemma vanishing_falling (s : ℕ) (hK : ∀ x, ((B*Y-Y*B-1)^s) x = 0)
    (m : ℕ) (x : M) (hx : (B^m) x = 0) : (falling (B*Y) m ^ s) x = 0 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero] at hx
    change x=0 at hx
    rw [hx,map_zero]
  | succ m ih =>
    rw [falling_succ_pow,mul_apply_eq_comp]
    apply ih
    have hb : B ((B^m) x) = 0 := by rw [← mul_apply_eq_comp,← pow_succ',hx]
    rw [← mul_apply_eq_comp,((commute_offset h m).pow_right s).eq,mul_apply_eq_comp,
      defect_kernel h s _ hb,hK]

lemma euler_bijective (s : ℕ) (hK : ∀ x, ((B*Y-Y*B-1)^s) x = 0)
    (hB : ∀ x, ∃ m : ℕ, (B^m) x = 0) : Function.Bijective (B*Y) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨m,hm⟩ := hB x
    have hi := inverse_on (B*Y) m s x (vanishing_falling h s hK m x hm)
    have hc : Commute (B*Y) (Polynomial.aeval (B*Y) (inversePower m s)) := by
      have hc := (Commute.all (Polynomial.X : Polynomial ℂ_[2]) (inversePower m s)).map
        (Polynomial.aeval (B*Y))
      rwa [Polynomial.aeval_X] at hc
    rw [← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,hx,map_zero] at hi
    exact hi.symm
  · intro x
    obtain ⟨m,hm⟩ := hB x
    exact ⟨_,inverse_on (B*Y) m s x (vanishing_falling h s hK m x hm)⟩

end Newton

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- TopDLayer -/
section
/-! Projection to a scalar layer, and the filtration by degree in a free coordinate. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {i : Fin n}
variable {B : Module.End ℂ_[2] (A.Layer i.val)}

namespace Primitive

def project (A : Family n K N) (i : Fin n) :
    A.ScalarP →ₗ[ℂ_[2]] A.Layer i.val :=
  columns (fun a u => if h : atom a u ∈ A.Layer i.val then ⟨atom a u,h⟩ else 0)

lemma project_atom (a : A.Label) (u : Index (Var n)) (h : atom a u ∈ A.Layer i.val) :
    project A i (atom a u) = ⟨atom a u,h⟩ := by
  rw [project,columns_atom,dite_eq_left h]

lemma project_zero (a : A.Label) (u : Index (Var n)) (h : atom a u ∉ A.Layer i.val) :
    project A i (atom a u) = 0 := by
  rw [project,columns_atom,dite_eq_right h]

lemma project_id (x : A.Layer i.val) : project A i x.val = x := by
  apply Subtype.ext
  change ((A.Layer i.val).subtype.comp (project A i)) x.val =
    (LinearMap.id (R:=ℂ_[2]) (M:=A.ScalarP)) x.val
  apply poly_eq
  rintro ⟨s,a⟩ u hu
  obtain ⟨hs,hm⟩ := x.property s a u hu
  have h : atom (s,a) u ∈ A.Layer i.val := layer_atom hs hm
  rw [LinearMap.comp_apply,project_atom _ _ h]
  rfl

lemma free_power_val (k : ℕ) (x : A.Layer i.val) (a : A.Label) :
    ((A.LayerY i ^ k) x).val a = X (some i)^k * x.val a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change X (some i) * ((A.LayerY i ^ k) x).val a = _
    rw [ih,pow_succ',mul_assoc]

lemma decompose (a : A.Label) (u : Index (Var n)) (h : atom a u ∈ A.Layer i.val) :
    ∃ x : A.Layer i.val, A.flat i x.val ∧
      (A.LayerY i ^ u (some i)) x = ⟨atom a u,h⟩ := by
  let v := fun t => if t=some i then 0 else u t
  have hv : atom a v ∈ A.Layer i.val := by
    obtain ⟨s,z⟩ := a
    obtain ⟨hs,hm⟩ := h s z u (by rw [atom_coefficient]; simp)
    apply layer_atom hs
    intro j hj
    unfold v
    split
    · exact Nat.zero_le _
    exact hm j hj
  refine ⟨⟨atom a v,hv⟩,fun b => ?_,?_⟩
  · change (atom a v b).degreeOf (some i) = 0
    rw [mono_at]
    split
    · rw [multi_X,degreeOf_monomial_eq _ _ one_ne_zero,expn_at]
      simp [v]
    exact degreeOf_zero _
  · apply Subtype.ext
    funext b
    rw [free_power_val]
    change X (some i) ^ u (some i) * atom a v b = atom a u b
    rw [mono_at,mono_at]
    split
    · have he : Finsupp.single (some i) (u (some i)) + expn v = expn u := by
        ext t
        rw [Finsupp.add_apply,Finsupp.single_apply,expn_at,expn_at]
        by_cases ht : t = some i
        · simp [ht,v]
        simp [v,ht,Ne.symm ht]
      rw [X_pow_eq_monomial,multi_X,monomial_mul_monomial,he,one_mul,multi_X]
    rw [mul_zero]

end Primitive

namespace Bounds

lemma error_zero (h : A.Bounds i B) : B * (B*A.LayerY i-A.LayerY i*B-1) = 0 := by
  apply LinearMap.ext
  intro x
  exact h.zero _ (h.const x)

lemma error_pow (h : A.Bounds i B) (x : A.Layer i.val) :
    ((B*A.LayerY i-A.LayerY i*B-1) ^ (i.val+2)) x = 0 := by
  rw [pow_succ,mul_apply_eq_comp]
  exact h.nil _ (h.const _)

lemma atom_killed (h : A.Bounds i B) (a : A.Label) (u : Index (Var n))
    (hu : atom a u ∈ A.Layer i.val) (m : ℕ) (hm : u (some i) < m) :
    (B^m) ⟨atom a u,hu⟩ = 0 := by
  obtain ⟨x,hx,he⟩ := Primitive.decompose a u hu
  have hk := Newton.vanishing_monomial h.error_zero x (h.zero x hx) (u (some i))
  rw [he] at hk
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm,pow_add,mul_apply_eq_comp,hk,map_zero]

lemma locally_nil (h : A.Bounds i B) (x : A.Layer i.val) : ∃ m : ℕ, (B^m) x = 0 := by
  let m := univ.sup (fun a => (x.val a).degreeOf (some i))
  refine ⟨m+1,?_⟩
  rw [← Primitive.project_id x]
  change ((B^(m+1)).comp (Primitive.project A i)) x.val =
    (0 : A.ScalarP →ₗ[ℂ_[2]] A.Layer i.val) x.val
  apply poly_eq
  rintro ⟨s,a⟩ u hu
  obtain ⟨hs,hm⟩ := x.property s a u hu
  have ht : atom (s,a) u ∈ A.Layer i.val := layer_atom hs hm
  rw [LinearMap.comp_apply,Primitive.project_atom _ _ ht,LinearMap.zero_apply]
  apply h.atom_killed
  apply Nat.lt_succ_of_le
  exact (monomial_le_degreeOf _ (mem_support_iff.mpr hu)).trans (le_sup
    (f:=fun z => (x.val z).degreeOf (some i)) (mem_univ (s,a)))

lemma bijective (h : A.Bounds i B) : Function.Bijective (fun x : A.Layer i.val => B (A.LayerY i x)) :=
  Newton.euler_bijective (B:=B) (Y:=A.LayerY i) h.error_zero (i.val+2) h.error_pow h.locally_nil

end Bounds

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- TopDLayerInv -/
section
/-! A primitive with zero constant term in the free coordinate. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {i : Fin n}
variable {B : Module.End ℂ_[2] (A.Layer i.val)}

namespace Primitive

def flatSpace (A : Family n K N) (i : Fin n) : Submodule ℂ_[2] A.ScalarP := by
  refine {
    carrier := {f | A.flat i f}, zero_mem' := fun _ => degreeOf_zero _,
    smul_mem' := ?_, add_mem' := ?_ }
  · intro f g hf hg t
    rw [Pi.add_apply]
    exact Nat.eq_zero_of_le_zero
      ((degreeOf_add_le _ _ _).trans (max_le (hf t).le (hg t).le))
  · intro c f hf t
    rw [Pi.smul_apply,← C_mul']
    exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans (hf t).le)

end Primitive

namespace Bounds

variable (h : A.Bounds i B)

def solve : Module.End ℂ_[2] (A.Layer i.val) :=
  (LinearEquiv.ofBijective (B.comp (A.LayerY i)) h.bijective).symm.toLinearMap

lemma solve_right (x : A.Layer i.val) : B (A.LayerY i (h.solve x)) = x :=
  (LinearEquiv.ofBijective (B.comp (A.LayerY i)) h.bijective).apply_symm_apply x

lemma solve_left (x : A.Layer i.val) : h.solve (B (A.LayerY i x)) = x :=
  (LinearEquiv.ofBijective (B.comp (A.LayerY i)) h.bijective).symm_apply_apply x

def primitiveMap : Module.End ℂ_[2] A.ScalarP :=
  (A.Layer i.val).subtype.comp ((A.LayerY i).comp (h.solve.comp (Primitive.project A i)))

lemma primitive_mem (f : A.ScalarP) : A.scalarLayer i.val (h.primitiveMap f) :=
  (A.LayerY i (h.solve (Primitive.project A i f))).property

lemma primitive_layer (x : A.Layer i.val) :
    (⟨h.primitiveMap x.val,h.primitive_mem x.val⟩ : A.Layer i.val) =
      A.LayerY i (h.solve x) := by
  apply Subtype.ext
  change (A.LayerY i (h.solve (Primitive.project A i x.val))).val = _
  rw [Primitive.project_id]

lemma primitive_right (x : A.Layer i.val) :
    B ⟨h.primitiveMap x.val,h.primitive_mem x.val⟩ = x := by
  rw [h.primitive_layer,h.solve_right]

lemma primitive_left_Y (x : A.Layer i.val) :
    h.primitiveMap (B (A.LayerY i x)).val = (A.LayerY i x).val := by
  have he := h.primitive_layer (B (A.LayerY i x))
  rw [h.solve_left] at he
  exact congrArg Subtype.val he

lemma primitive_difference (a : A.Label) (u : Index (Var n)) (hu : atom a u ∈ A.Layer i.val) :
    A.flat i (atom a u - h.primitiveMap (B ⟨atom a u,hu⟩).val) := by
  obtain ⟨x,hx,he⟩ := Primitive.decompose a u hu
  change A.flat i ((⟨atom a u,hu⟩ : A.Layer i.val).val - _)
  rw [← he]
  cases u (some i) with
  | zero =>
    rw [pow_zero,one_apply_eq_self,h.zero x hx]
    change A.flat i (x.val - h.primitiveMap 0)
    rw [map_zero,sub_zero]
    exact hx
  | succ k =>
    rw [pow_succ',mul_apply_eq_comp,h.primitive_left_Y,sub_self]
    exact fun _ => degreeOf_zero _

lemma primitive_left (x : A.Layer i.val) :
    A.flat i (x.val - h.primitiveMap (B x).val) := by
  let L := (A.Layer i.val).subtype.comp (B.comp (Primitive.project A i))
  have he : L x.val = (B x).val := by
    change (B (Primitive.project A i x.val)).val = _
    rw [Primitive.project_id]
  rw [← he]
  refine poly_induction (LinearMap.id - h.primitiveMap.comp L) x.val (Primitive.flatSpace A i) ?_
  rintro ⟨s,a⟩ u hu
  obtain ⟨hs,hm⟩ := x.property s a u hu
  have ht : atom (s,a) u ∈ A.Layer i.val := layer_atom hs hm
  change A.flat i (atom (s,a) u - h.primitiveMap (B (Primitive.project A i (atom (s,a) u))).val)
  rw [Primitive.project_atom _ _ ht]
  exact h.primitive_difference _ _ ht

lemma solve_formula (m : ℕ) :
    ∃ b : ℕ → ℂ_[2], (∀ j, ‖b j‖ ≤ (m:ℝ)+1) ∧
      ∀ x : A.Layer i.val, (B^m) x = 0 →
        h.solve x = ∑ j ∈ range (m*(i.val+2)+1),
          b j • ((j.factorial:ℂ_[2])⁻¹ • ((B^j) ((A.LayerY i ^ j) x))) := by
  obtain ⟨b,hb,he⟩ := invert_rising B (A.LayerY i) h.error_zero m (i.val+2)
  refine ⟨b,hb,?_⟩
  intro x hx
  apply h.bijective.1
  exact (h.solve_right x).trans
    (he _ (Newton.vanishing_falling h.error_zero _ h.error_pow m x hx)).symm

end Bounds

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- TopDPrimitive -/
section
/-! Polynomial growth of a primitive in a free coordinate. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {i : Fin n}
variable {B : Module.End ℂ_[2] (A.Layer i.val)}

namespace Primitive

def cost (b d p : ℕ) := b*(1+2*p)+1 + 2*b*(1+2*p)^d

lemma radius_cost (b d p m j : ℕ) (hj : j ≤ (m+1)*p) :
    b*(m+j+j)+b+1 ≤ cost b d p * m + cost b d p := by
  have hs : m+j+j+1 ≤ (1+2*p)*(m+1) := by
    calc m+j+j+1 ≤ m+(m+1)*p+(m+1)*p+1 := by gcongr
    _ = (1+2*p)*(m+1) := by ring
  calc
    _ = b*(m+j+j+1)+1 := by ring
    _ ≤ b*((1+2*p)*(m+1))+(m+1) := by gcongr;omega
    _ = (b*(1+2*p)+1)*(m+1) := by ring
    _ ≤ cost b d p * (m+1) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ = _ := by ring

lemma size_cost (b d p m j : ℕ) (hj : j ≤ (m+1)*p) :
    (((m+1:ℕ):ℝ)+1) * ((b:ℝ)*((((m+j:ℕ):ℝ)+j+1)^d)*1) ≤
      (cost b d p:ℝ)*((m:ℝ)+1)^(d+1) := by
  have hs : (((m+j:ℕ):ℝ)+j+1) ≤ (↑(1+2*p:ℕ):ℝ)*((m:ℝ)+1) := by
    have h : m+j+j+1 ≤ (1+2*p)*(m+1) := by
      calc m+j+j+1 ≤ m+(m+1)*p+(m+1)*p+1 := by gcongr
      _ = (1+2*p)*(m+1) := by ring
    exact_mod_cast h
  have hm : (((m+1:ℕ):ℝ)+1) ≤ 2*((m:ℝ)+1) := by push_cast;linarith
  calc
    _ ≤ (2*((m:ℝ)+1)) * ((b:ℝ)*(((↑(1+2*p:ℕ):ℝ)*((m:ℝ)+1))^d)*1) := by gcongr
    _ = (↑(2*b*(1+2*p)^d:ℕ):ℝ)*((m:ℝ)+1)^(d+1) := by
      push_cast
      rw [mul_pow,pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_left _ _)) (by positivity)

lemma free_bound {m : ℕ} {x : A.Layer i.val} (hx : A.WideBound x.val 1 m)
    (j : ℕ) : A.WideBound ((A.LayerY i ^ j) x).val 1 (m+j) := by
  intro a
  rw [free_power_val]
  have ht := ((Tame.variable' (p:=2) (some i)).pow j).mul (hx a)
  simpa only [one_mul,Nat.add_comm j m] using ht

end Primitive

namespace Bounds

lemma primitive_tame (h : A.Bounds i B) : TameMap h.primitiveMap := by
  obtain ⟨b,d,hd⟩ := h.divided
  let p := i.val+2
  let s := Primitive.cost b d p
  apply columns_tame (r:=s) (s:=s) (p:=d+1)
  intro a u z
  by_cases hu : atom a u ∈ A.Layer i.val
  case neg =>
    have he : h.primitiveMap (atom a u) = 0 := by
      rw [primitiveMap,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        Primitive.project_zero _ _ hu,map_zero,map_zero,map_zero]
    rw [he]
    exact Tame.zero (by positivity)
  let x : A.Layer i.val := ⟨atom a u,hu⟩
  let m := total u
  have hx : A.WideBound x.val 1 m := atom_tame a u
  have hm : u (some i) < m+1 := Nat.lt_succ_of_le
    (single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hk : (B^(m+1)) x = 0 := h.atom_killed _ _ hu _ hm
  obtain ⟨c,hc,hformula⟩ := h.solve_formula (m+1)
  have he : h.primitiveMap (atom a u) = (A.LayerY i (h.solve x)).val :=
    congrArg Subtype.val (h.primitive_layer x)
  rw [he,hformula x hk,map_sum,Submodule.coe_sum,Finset.sum_apply]
  refine Tame.tsum _ _ (by positivity) fun j hj => ?_
  have hj' : j ≤ (m+1)*p := Nat.le_of_lt_succ (mem_range.mp hj)
  have hdj := hd j ((A.LayerY i ^ j) x) (m+j) 1 zero_le_one
    (Primitive.free_bound hx j) z
  change Tame (X (some i) * (c j •
    (((j.factorial:ℂ_[2])⁻¹ • ((B^j) ((A.LayerY i ^ j) x)).val) z))) _ _
  have ht := (Tame.variable' (p:=2) (some i)).mul (hdj.smul (c j))
  refine ht.mono ?_ ?_
  · rw [one_mul]
    exact (mul_le_mul_of_nonneg_right (hc j) hdj.pos).trans
      (Primitive.size_cost b d p m j hj')
  rw [Nat.add_comm]
  exact Primitive.radius_cost b d p m j hj'

end Bounds

theorem primitive (A : Family n K N) (i : Fin n) (B : Module.End ℂ_[2] (A.Layer i.val))
    (h : A.Bounds i B) : Nonempty (A.Primitive i B) :=
  ⟨h.primitiveMap,h.primitive_tame,h.primitive_mem,h.primitive_right,h.primitive_left⟩

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end
