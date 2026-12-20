import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinTameDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs
import Mathlib.Algebra.MvPolynomial.Division

/- GysinDiv -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Splitting off the constant coefficient in one polynomial variable. -/

def strip (t : I) : Module.End ℂ_[2] (Pol 2 I) where
  toFun f := divMonomial f (Finsupp.single t 1)
  map_add' f g := add_divMonomial _ _ _
  map_smul' c f := by
    ext u
    simp

def cut (t : I) : Module.End ℂ_[2] (Pol 2 I) :=
  LinearMap.id - (LinearMap.mul ℂ_[2] (Pol 2 I) (X t)).comp (strip t)

theorem coeff_strip (t : I) (f : Pol 2 I) (u : I →₀ ℕ) :
    (strip t f).coeff u = f.coeff (u+Finsupp.single t 1) := by
  rw [add_comm]
  rfl

theorem cut_apply (t : I) (f : Pol 2 I) : cut t f = f - X t * strip t f := rfl

theorem cut_add (t : I) (f : Pol 2 I) : cut t f + X t * strip t f = f := sub_add_cancel ..

@[simp] theorem strip_X_mul (t : I) (f : Pol 2 I) : strip t (X t*f) = f :=
  X_mul_divMonomial t f

@[simp] theorem cut_X_mul (t : I) (f : Pol 2 I) : cut t (X t*f) = 0 := by
  rw [cut_apply,strip_X_mul,sub_self]

@[simp] theorem strip_cut (t : I) (f : Pol 2 I) : strip t (cut t f) = 0 := by
  rw [cut_apply,map_sub,strip_X_mul,sub_self]

theorem strip_eq_zero (t : I) (f : Pol 2 I) : strip t f = 0 ↔ pderiv t f = 0 := by
  constructor
  · intro h
    ext u
    rw [coeff_pderiv,← coeff_strip t,h]
    simp
  · intro h
    ext u
    have hh := congrArg (fun f : Pol 2 I => f.coeff u) h
    change (pderiv t f).coeff u = 0 at hh
    rw [coeff_pderiv,← coeff_strip t] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.succ_ne_zero (u t))

@[simp] theorem pderiv_cut (t : I) (f : Pol 2 I) : pderiv t (cut t f) = 0 :=
  (strip_eq_zero t _).mp (strip_cut t f)

theorem strip_X_ne {i t : I} (hi : i ≠ t) (f : Pol 2 I) :
    strip t (X i*f) = X i * strip t f := by
  have h : strip t (X i * cut t f) = 0 := by
    rw [strip_eq_zero,pderiv_mul,pderiv_X_of_ne hi,pderiv_cut,zero_mul,mul_zero,zero_add]
  conv => lhs; rw [← cut_add t f,mul_add,← mul_assoc,mul_comm (X i) (X t),mul_assoc]
  rw [map_add,h,zero_add,strip_X_mul]

theorem cut_X_ne {i t : I} (hi : i ≠ t) (f : Pol 2 I) :
    cut t (X i*f) = X i * cut t f := by
  rw [cut_apply,strip_X_ne hi,cut_apply,mul_sub,mul_left_comm]

theorem strip_der_ne {i t : I} (hi : i ≠ t) (f : Pol 2 I) :
    strip t (pderiv i f) = pderiv i (strip t f) := by
  ext u
  simp only [coeff_pderiv,coeff_strip,Finsupp.add_apply,Finsupp.single_eq_of_ne hi,add_zero]
  rw [add_right_comm]

theorem cut_der_ne {i t : I} (hi : i ≠ t) (f : Pol 2 I) :
    cut t (pderiv i f) = pderiv i (cut t f) := by
  rw [cut_apply,strip_der_ne hi,cut_apply,map_sub,pderiv_mul,pderiv_X_of_ne (Ne.symm hi),zero_mul,zero_add]

theorem strip_ins (t : I) (f : Pol 2 I) :
    strip (some t) (GD.ins f) = GD.ins (strip t f) := by
  have h : strip (some t) (GD.ins (cut t f)) = 0 := by
    rw [strip_eq_zero,GD.ins_der,pderiv_cut,map_zero]
  conv => lhs; rw [← cut_add t f,map_add,map_mul]
  rw [map_add,h,zero_add,GD.ins,rename_X,strip_X_mul]

theorem cut_ins (t : I) (f : Pol 2 I) :
    cut (some t) (GD.ins f) = GD.ins (cut t f) := by
  rw [cut_apply,strip_ins,cut_apply,map_sub,map_mul,GD.ins,rename_X]

theorem tame_strip (t : I) {f : Pol 2 I} {c : ℝ} {n : ℕ} (hf : Tame f c n) :
    Tame (strip t f) c (n-1) := by
  refine ⟨hf.pos,fun u => by rw [coeff_strip]; exact hf.size _,Finset.sup_le fun u hu => ?_⟩
  rw [mem_support_iff,coeff_strip,← mem_support_iff] at hu
  have hd := hf.order hu
  rw [map_add,Finsupp.degree_single] at hd
  change Finsupp.degree u ≤ n - 1
  omega

theorem tame_cut (t : I) {f : Pol 2 I} {c : ℝ} {n : ℕ} (hf : Tame f c n) :
    Tame (cut t f) c n := by
  have eq : cut t f = modMonomial f (Finsupp.single t 1) := by
    exact add_right_cancel ((cut_add t f).trans (modMonomial_add_divMonomial_single f t).symm)
  rw [eq]
  have hc (u : I →₀ ℕ) : (modMonomial f (Finsupp.single t 1)).coeff u = 0 ∨
      (modMonomial f (Finsupp.single t 1)).coeff u = f.coeff u := by
    by_cases h : Finsupp.single t 1 ≤ u
    · exact .inl (coeff_modMonomial_of_le f h)
    · exact .inr (coeff_modMonomial_of_not_le f h)
  refine ⟨hf.pos,fun u => ?_,Finset.sup_le fun u hu => ?_⟩
  · rcases hc u with h|h
    · rw [h,norm_zero]; exact hf.pos
    · rw [h]; exact hf.size _
  · rw [mem_support_iff] at hu
    exact hf.order (mem_support_iff.mpr (by rwa [← (hc u).resolve_left hu]))

theorem tame_der (t : I) {f : Pol 2 I} {c : ℝ} {n : ℕ} (hf : Tame f c n) :
    Tame (pderiv t f) c n := by
  refine ⟨hf.pos,fun u => ?_,Finset.sup_le fun u hu => ?_⟩
  · rw [coeff_pderiv,norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans (hf.size _)
    rw [← Nat.cast_succ]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[2] _
  · rw [mem_support_iff,coeff_pderiv] at hu
    have hd := hf.order (mem_support_iff.mpr (left_ne_zero_of_mul hu))
    rw [map_add,Finsupp.degree_single] at hd
    exact (Nat.le_add_right _ _).trans hd


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinPP -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Principal parts in the variable t.  At a finite pole a, the formal power X t ^ n
    denotes the reciprocal power (X t - α a) ^ (−n−1). -/

variable [Fintype A] (t : I) (α : A → ℂ_[2])

def ppX (i : I) : Module.End ℂ_[2] (Poly (Option A) I) where
  toFun f tag := if i = t then
      match tag with
      | none => X t * f none + ∑ a, cut t (f (some a))
      | some a => strip t (f (some a)) + α a • f (some a)
    else X i * f tag
  map_add' f g := by
    funext tag
    cases tag <;> by_cases hi : i = t <;>
      simp [hi,mul_add,sum_add_distrib,smul_add,add_add_add_comm]
  map_smul' c f := by
    funext tag
    cases tag <;> by_cases hi : i = t <;>
      simp [hi,smul_sum,smul_add,smul_comm _ c]

theorem der_smul (i : I) (c : ℂ_[2]) (f : Pol 2 I) :
    pderiv i (c • f) = c • pderiv i f := (pderiv i).toLinearMap.map_smul c f

set_option maxHeartbeats 600000 in
def ppD (t : I) (A : Type) (i : I) : Module.End ℂ_[2] (Poly (Option A) I) where
  toFun f tag := if i = t then
      match tag with
      | none => pderiv t (f none)
      | some a => -(X t * pderiv t (X t * f (some a)))
    else pderiv i (f tag)
  map_add' f g := by
    funext tag
    cases tag <;> by_cases hi : i = t <;> simp only [hi,ite_true,ite_false,Pi.add_apply,map_add,mul_add,neg_add]
  map_smul' c f := by
    funext tag
    cases tag <;> by_cases hi : i = t <;> simp only [hi,ite_true,ite_false,Pi.smul_apply,RingHom.id_apply, der_smul,mul_smul_comm,smul_neg]

theorem ppX_ne {t i : I} (hi : i ≠ t) (f : Poly (Option A) I) (a : Option A) :
    ppX t α i f a = X i * f a := by
  simp [ppX,hi]

omit [Fintype A] in
theorem ppD_ne {t i : I} (hi : i ≠ t) (f : Poly (Option A) I) (a : Option A) :
    ppD t A i f a = pderiv i (f a) := by
  simp [ppD,hi]

@[simp] theorem ppX_none (f : Poly (Option A) I) :
    ppX t α t f none = X t * f none + ∑ a, cut t (f (some a)) := by
  simp [ppX]

@[simp] theorem ppX_some (f : Poly (Option A) I) (a : A) :
    ppX t α t f (some a) = strip t (f (some a)) + α a • f (some a) := by
  simp [ppX]

omit [Fintype A] in
@[simp] theorem ppD_none (f : Poly (Option A) I) :
    ppD t A t f none = pderiv t (f none) := by
  simp [ppD]

omit [Fintype A] in
@[simp] theorem ppD_some (f : Poly (Option A) I) (a : A) :
    ppD t A t f (some a) = -(X t * pderiv t (X t * f (some a))) := by
  simp [ppD]

theorem ppX_comm_ne {t i : I} (hi : i ≠ t) (j : I) (f : Poly (Option A) I) :
    ppX t α i (ppX t α j f) = ppX t α j (ppX t α i f) := by
  funext a
  rw [ppX_ne α hi]
  by_cases hj : j = t
  · subst j
    cases a <;> simp only [ppX_none,ppX_some,ppX_ne α hi,cut_X_ne hi,strip_X_ne hi,
      mul_add,mul_sum,mul_smul_comm,mul_left_comm (X i) (X t)]
  · rw [ppX_ne α hj,ppX_ne α hj,ppX_ne α hi,mul_left_comm]

theorem ppX_comm (i j : I) : Commute (ppX t α i) (ppX t α j) := by
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · exact hj.symm ▸ Commute.refl _
    exact (show Commute (ppX t α j) (ppX t α t) from LinearMap.ext (ppX_comm_ne α hj t)).symm
  exact LinearMap.ext (ppX_comm_ne α hi j)

open scoped IsMulCommutative

def actPoly {M : Type} [AddCommGroup M] [Module ℂ_[2] M]
    (V : I → Module.End ℂ_[2] M) (hV : ∀ i j, Commute (V i) (V j)) :
    Pol 2 I →ₐ[ℂ_[2]] Module.End ℂ_[2] M := by
  let S := Algebra.adjoin ℂ_[2] (Set.range V)
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ_[2] (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hV i j)
  exact S.val.comp (aeval fun i => (⟨V i, Algebra.subset_adjoin ⟨i,rfl⟩⟩ : S))

theorem actPoly_X {M : Type} [AddCommGroup M] [Module ℂ_[2] M]
    (V : I → Module.End ℂ_[2] M) (hV : ∀ i j, Commute (V i) (V j)) (i : I) :
    actPoly V hV (X i) = V i := by
  let : IsMulCommutative (Algebra.adjoin ℂ_[2] (Set.range V)) :=
    Algebra.isMulCommutative_adjoin ℂ_[2] (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
      exact hV i j)
  unfold actPoly
  rw [AlgHom.comp_apply,aeval_X]
  rfl

omit [Fintype A] in
theorem ppD_comm_ne {t i : I} (hi : i ≠ t) (j : I) (f : Poly (Option A) I) :
    ppD t A i (ppD t A j f) = ppD t A j (ppD t A i f) := by
  funext a
  rw [ppD_ne hi]
  by_cases hj : j = t
  · subst j
    cases a with
    | none => rw [ppD_none,ppD_none,ppD_ne hi,pderiv_comm]
    | some a =>
      rw [ppD_some,ppD_some,ppD_ne hi,map_neg,pderiv_mul,pderiv_X_of_ne (Ne.symm hi),
        zero_mul,zero_add,pderiv_comm i t,pderiv_mul,pderiv_X_of_ne (Ne.symm hi),zero_mul,zero_add]
  · rw [ppD_ne hj,ppD_ne hj,ppD_ne hi,pderiv_comm]

omit [Fintype A] in
theorem ppD_comm (i j : I) (f : Poly (Option A) I) :
    ppD t A i (ppD t A j f) = ppD t A j (ppD t A i f) := by
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · subst j; rfl
    exact (ppD_comm_ne hj t f).symm
  exact ppD_comm_ne hi j f

set_option maxHeartbeats 1500000 in
theorem ppD_X (i j : I) (f : Poly (Option A) I) :
    ppD t A i (ppX t α j f) =
      (if j = i then f else 0) + ppX t α j (ppD t A i f) := by
  funext a
  by_cases hi : i = t
  · subst i
    by_cases hj : j = t
    · subst j
      cases a with
      | none =>
        simp only [ite_true,Pi.add_apply,ppD_none,ppX_none,map_add,map_sum,
          pderiv_mul,pderiv_X_self,one_mul,pderiv_cut,ppD_some,map_neg,cut_X_mul,
          neg_zero,sum_const_zero,add_zero]
      | some a =>
        have hx : pderiv t (X t * strip t (f (some a))) = pderiv t (f (some a)) := by
          conv => rhs; rw [← cut_add t (f (some a)),map_add,pderiv_cut,zero_add]
        simp only [ite_true,Pi.add_apply,ppD_some,ppX_some,mul_add,mul_smul_comm,
          map_add,der_smul,map_neg,strip_X_mul,hx]
        simp only [pderiv_mul,pderiv_X_self,one_mul,smul_neg,neg_add]
        abel
    · cases a with
      | none => rw [ite_eq_right hj,zero_add,ppD_none,ppX_ne α hj,ppX_ne α hj,ppD_none,
          pderiv_mul,pderiv_X_of_ne hj,zero_mul,zero_add]
      | some a =>
        rw [ite_eq_right hj,zero_add,ppD_some,ppX_ne α hj,ppX_ne α hj,ppD_some,
          mul_left_comm (X t) (X j),pderiv_mul,pderiv_X_of_ne hj,zero_mul,zero_add,
          mul_left_comm (X t) (X j),mul_neg]
  · by_cases hj : j = t
    · subst j
      rw [ite_eq_right (Ne.symm hi),zero_add,ppD_ne hi]
      cases a <;> simp only [ppX_none,ppX_some,ppD_ne hi,cut_der_ne hi,strip_der_ne hi,
          map_add,map_sum,der_smul,pderiv_mul,pderiv_X_of_ne (Ne.symm hi),zero_mul,zero_add]
    · rw [ppD_ne hi,ppX_ne α hj,Pi.add_apply,ppX_ne α hj,ppD_ne hi,pderiv_mul]
      by_cases h : j = i
      · subst j
        rw [pderiv_X_self,one_mul,ite_eq_left rfl]
      · rw [pderiv_X_of_ne h,zero_mul,ite_eq_right h,Pi.zero_apply]

theorem actPoly_C {M : Type} [AddCommGroup M] [Module ℂ_[2] M]
    (V : I → Module.End ℂ_[2] M) (hV : ∀ i j, Commute (V i) (V j)) (c : ℂ_[2]) (f : M) :
    actPoly V hV (MvPolynomial.C c) f = c • f := by
  change actPoly V hV (algebraMap ℂ_[2] (Pol 2 I) c) f = _
  rw [AlgHom.commutes]
  rfl

set_option maxHeartbeats 1000000 in
def ppPoly : GD.Base I (Poly (Option A) I) where
  mul := actPoly (ppX t α) (ppX_comm t α)
  der := ppD t A
  comm := ppD_comm t
  leibniz i P f := by
    induction P using MvPolynomial.induction_on generalizing f with
    | C c =>
      rw [actPoly_C,pderiv_C,map_zero,LinearMap.zero_apply,zero_add,map_smul,actPoly_C]
    | add P Q hP hQ =>
      simp only [map_add,LinearMap.add_apply,hP,hQ,add_add_add_comm]
    | mul_X P j hP =>
      simp only [map_mul,actPoly_X,mul_apply_eq_comp,hP,ppD_X,pderiv_mul,
        map_add,map_mul,actPoly_X,LinearMap.add_apply,mul_apply_eq_comp]
      by_cases h : j = i
      · subst j
        rw [pderiv_X_self,map_one,one_apply_eq_self,ite_eq_left rfl,add_assoc]
      · rw [pderiv_X_of_ne h,map_zero,LinearMap.zero_apply,ite_eq_right h,map_zero,add_assoc]

theorem ppPoly_X (i : I) : (ppPoly t α).mul (X i) = ppX t α i :=
  actPoly_X (ppX t α) (ppX_comm t α) i

theorem ppPoly_mul_X_ne {t i : I} (hi : i ≠ t) (f : Poly (Option A) I) (a : Option A) :
    (ppPoly t α).mul (X i) f a = X i * f a := by
  rw [ppPoly_X,ppX_ne α hi]

theorem ppPoly_der_ne {t i : I} (hi : i ≠ t) (f : Poly (Option A) I) (a : Option A) :
    (ppPoly t α).der i f a = pderiv i (f a) :=
  ppD_ne hi _ _

theorem ppPoly_mul_ins (P : Pol 2 I) (f : Poly (Option A) I) (a : Option A) :
    (ppPoly (some t) α).mul (GD.ins P) (fun b => GD.ins (f b)) a =
      GD.ins ((ppPoly t α).mul P f a) := by
  induction P using MvPolynomial.induction_on generalizing f a with
  | C c =>
    simp only [GD.ins,rename_C,GD.Base.mul_C,Pi.smul_apply,map_smul]
  | add P Q hP hQ =>
    simp only [map_add,LinearMap.add_apply,Pi.add_apply,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,show GD.ins (X i) = (X (some i) : Pol 2 (Option I)) from rename_X ..,
      ← GD.Base.mul_mul,← GD.Base.mul_mul,ppPoly_X,ppPoly_X]
    have h : ppX (some t) α (some i) (fun b => GD.ins (f b)) =
        fun b => GD.ins (ppX t α i f b) := by
      funext b
      by_cases hi : i = t
      · subst i
        cases b <;> simp only [ppX_none,ppX_some,map_add,map_mul,map_sum,cut_ins,strip_ins,
          map_smul,show GD.ins (X t) = (X (some t) : Pol 2 (Option I)) from rename_X ..]
      · rw [ppX_ne α (mt Option.some.inj hi),ppX_ne α hi,map_mul,GD.ins,rename_X]
    rw [h,hP]

theorem ppPoly_der_ins (i : I) (f : Poly (Option A) I) (a : Option A) :
    (ppPoly (some t) α).der (some i) (fun b => GD.ins (f b)) a =
      GD.ins ((ppPoly t α).der i f a) := by
  by_cases hi : i = t
  · subst i
    change ppD (some t) A (some t) _ a = GD.ins (ppD t A t f a)
    cases a with
    | none => rw [ppD_none,ppD_none,GD.ins_der]
    | some a =>
      rw [ppD_some,ppD_some,map_neg,map_mul GD.ins,← GD.ins_der,map_mul GD.ins,GD.ins,rename_X]
  · rw [ppPoly_der_ne α (mt Option.some.inj hi),ppPoly_der_ne α hi,GD.ins_der]


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinTame -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Uniform Gauss bounds on principal-part multiplication and derivations. -/
variable [Fintype A] {t : I} {α : A → ℂ_[2]}

theorem tame_neg {f : Pol 2 I} {c : ℝ} {n : ℕ} (hf : Tame f c n) :
    Tame (-f) c n := by simpa using hf.smul (-1)

theorem tame_Xmul (i : I) {f : Pol 2 I} {c : ℝ} {n : ℕ} (hf : Tame f c n) :
    Tame (X i * f) c (n+1) := by
  simpa only [one_mul,Nat.add_comm 1] using (Tame.variable' i).mul hf

theorem tame_ppX (hα : ∀ a, ‖α a‖ ≤ 1) (i : I) {f : Poly (Option A) I}
    {c : ℝ} {n : ℕ} (hf : ∀ j, Tame (f j) c n) (a : Option A) :
    Tame (ppX t α i f a) c (n+1) := by
  by_cases hi : i = t
  · subst i
    cases a with
    | none =>
      rw [ppX_none]
      refine (tame_Xmul t (hf none)).add (Tame.tsum _ _ (hf none).pos fun a _ => ?_)
      exact (tame_cut t (hf (some a))).mono le_rfl (Nat.le_succ _)
    | some a =>
      rw [ppX_some]
      refine ((tame_strip t (hf _)).mono le_rfl (by omega)).add ?_
      exact ((hf _).smul _).mono (mul_le_of_le_one_left (hf none).pos (hα a)) (Nat.le_succ _)
  · rw [ppX_ne α hi]
    exact tame_Xmul i (hf a)

theorem tame_pp_mono (hα : ∀ a, ‖α a‖ ≤ 1) (x : I →₀ ℕ) (z : ℂ_[2])
    {f : Poly (Option A) I} {c : ℝ} {n : ℕ} (hf : ∀ j, Tame (f j) c n) (a : Option A) :
    Tame ((ppPoly t α).mul (monomial x z) f a) (‖z‖*c) (Finsupp.degree x+n) := by
  induction x using Finsupp.induction generalizing a with
  | zero =>
    change Tame ((ppPoly t α).mul (MvPolynomial.C z) f a) _ _
    rw [GD.Base.mul_C,Pi.smul_apply,map_zero,zero_add]
    exact (hf _).smul _
  | @single_add i m x _ _ ih =>
    clear * - hα hf ih m
    induction m generalizing a with
    | zero => simpa using ih a
    | succ k hk =>
      have he : monomial (Finsupp.single i (k+1) + x) z =
          X i * monomial (Finsupp.single i k + x) z := by
        rw [X,monomial_mul_monomial,one_mul,Finsupp.single_add,← add_assoc,add_comm (Finsupp.single i k)]
      rw [he,← GD.Base.mul_mul,ppPoly_X]
      have ht := tame_ppX (t:=t) hα i hk a
      simp only [map_add,Finsupp.degree_single] at ht ⊢
      exact ht.mono le_rfl (by omega)

theorem ppPoly_mul_tame (hα : ∀ a, ‖α a‖ ≤ 1)
    {P : Pol 2 I} {b c : ℝ} {n m : ℕ} {f : Poly (Option A) I} (hP : Tame P c n)
    (hf : ∀ tag, Tame (f tag) b m) (a : Option A) :
    Tame ((ppPoly t α).mul P f a) (c*b) (n+m) := by
  conv => arg 1; rw [P.as_sum,map_sum,LinearMap.sum_apply,Finset.sum_apply]
  refine Tame.tsum _ _ (mul_nonneg hP.pos (hf none).pos) fun x hx => ?_
  exact (tame_pp_mono hα x _ hf a).mono
    (mul_le_mul_of_nonneg_right (hP.size _) (hf none).pos) (Nat.add_le_add_right (hP.order hx) _)

omit [Fintype A] in
theorem tame_ppD (t i : I) {f : Poly (Option A) I}
    {c : ℝ} {n : ℕ} (hf : ∀ j, Tame (f j) c n) (a : Option A) :
    Tame (ppD t A i f a) c (n+2) := by
  by_cases hi : i = t
  · subst i
    cases a with
    | none =>
      rw [ppD_none]
      exact (tame_der t (hf none)).mono le_rfl (by omega)
    | some j =>
      rw [ppD_some]
      exact tame_neg (tame_Xmul t (tame_der t (tame_Xmul t (hf (some j)))))
  · rw [ppD_ne hi]
    exact (tame_der i (hf a)).mono le_rfl (by omega)

theorem tame_exists (P : Pol 2 I) : ∃ b : ℕ, Tame P b b := by
  let c := ∑ x ∈ P.support, ‖P.coeff x‖
  obtain ⟨b,hb⟩ := exists_nat_ge c
  refine ⟨b+P.totalDegree,by positivity,?_,by omega⟩
  intro x
  by_cases hx : x ∈ P.support
  · exact (single_le_sum (f:=fun x => ‖P.coeff x‖) (fun i _ => norm_nonneg _) hx).trans
      (hb.trans (by exact_mod_cast Nat.le_add_right _ _))
  · rw [notMem_support_iff.mp hx,norm_zero]
    positivity

theorem ppPoly_mul_map (t : I) (hα : ∀ a, ‖α a‖ ≤ 1) (P : Pol 2 I) :
    TameMap ((ppPoly t α).mul P) := by
  obtain ⟨b,hb⟩ := tame_exists P
  refine ⟨1,b,0,fun f n c _ hf a => ?_⟩
  rw [pow_zero,mul_one,one_mul,Nat.add_comm]
  exact ppPoly_mul_tame hα hb hf a

theorem ppPoly_der_map (t : I) (α : A → ℂ_[2]) (i : I) :
    TameMap ((ppPoly t α).der i) := by
  refine ⟨1,2,0,fun f n c hc hf a => ?_⟩
  rw [pow_zero,mul_one,one_mul]
  exact (tame_ppD t i hf a).mono (by norm_num; linarith) le_rfl


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinBase -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Extension of differential polynomial modules to overconvergent coefficients. -/

variable [Fintype A] [Fintype I]

def extendMul (B : GD.Base I (Poly A I))
    (hB : ∀ P, TameMap (B.mul P)) : Pol 2 I →ₐ[ℂ_[2]] Module.End ℂ_[2] (Space A I) where
  toFun P := (hB P).extend
  map_one' := by
    refine (hB 1).extend_unique Regular.id ?_
    intro f
    rw [B.mul_one]
    rfl
  map_mul' P Q := by
    refine (hB (P*Q)).extend_unique ((hB P).regular.comp (hB Q).regular) ?_
    intro f
    rw [mul_apply_eq_comp,TameMap.extend_embed,TameMap.extend_embed,B.mul_mul]
  map_zero' := by
    refine (hB 0).extend_unique Regular.zero ?_
    intro f
    rw [map_zero,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  map_add' P Q := by
    refine (hB (P+Q)).extend_unique ((hB P).regular.add (hB Q).regular) ?_
    intro f
    rw [LinearMap.add_apply,TameMap.extend_embed,TameMap.extend_embed,map_add,
      LinearMap.add_apply,map_add]
  commutes' c := by
    refine (hB _).extend_unique (Regular.id.smul c) ?_
    intro f
    change c • embed A I f = embed A I (B.mul (MvPolynomial.C c) f)
    rw [B.mul_C,map_smul]

def extendBase (B : GD.Base I (Poly A I))
    (hB : ∀ P, TameMap (B.mul P)) (hD : ∀ i, TameMap (B.der i)) : GD.Base I (Space A I) where
  mul := extendMul B hB
  der i := (hD i).extend
  leibniz i P := by
    have he : (hD i).extend.comp (hB P).extend =
        (hB (pderiv i P)).extend + (hB P).extend.comp (hD i).extend := by
      refine ((hD i).regular.comp (hB P).regular).ext
        ((hB _).regular.add ((hB P).regular.comp (hD i).regular)) ?_
      intro a u
      simp only [LinearMap.comp_apply,LinearMap.add_apply,TameMap.extend_embed,B.leibniz,map_add]
    exact fun f => DFunLike.congr_fun he f
  comm i j := by
    have he : (hD i).extend.comp (hD j).extend = (hD j).extend.comp (hD i).extend := by
      refine ((hD i).regular.comp (hD j).regular).ext
        ((hD j).regular.comp (hD i).regular) ?_
      intro a u
      simp only [LinearMap.comp_apply,TameMap.extend_embed,B.comm i j]
    exact fun f => DFunLike.congr_fun he f

variable (t : I) (α : A → ℂ_[2]) (hα : ∀ a, ‖α a‖ ≤ 1)

def pp : GD.Base I (Space (Option A) I) :=
  extendBase (ppPoly t α) (ppPoly_mul_map t hα) (ppPoly_der_map t α)

theorem pp_mul (P : Pol 2 I) : (pp t α hα).mul P = (ppPoly_mul_map t hα P).extend := rfl

theorem pp_der (i : I) : (pp t α hα).der i = (ppPoly_der_map t α i).extend := rfl

theorem pp_mul_regular (P : Pol 2 I) : Regular ((pp t α hα).mul P) :=
  (ppPoly_mul_map t hα P).regular

theorem pp_der_regular (i : I) : Regular ((pp t α hα).der i) :=
  (ppPoly_der_map t α i).regular

@[simp] theorem pp_mul_embed (P : Pol 2 I) (f : Poly (Option A) I) :
    (pp t α hα).mul P (embed _ _ f) = embed _ _ ((ppPoly t α).mul P f) :=
  (ppPoly_mul_map t hα P).extend_embed _

@[simp] theorem pp_der_embed (i : I) (f : Poly (Option A) I) :
    (pp t α hα).der i (embed _ _ f) = embed _ _ ((ppPoly t α).der i f) :=
  (ppPoly_der_map t α i).extend_embed _


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinGenerated -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Finite generators in relative top degree, before imposing horizontality. -/
open scoped GD

variable [Fintype A] [Fintype I] [LinearOrder I]

def Generated (α : A → ℂ_[2]) (hα : ∀ a, ‖α a‖ ≤ 1) (a : ℂ_[2])
    (P Q : Pol 2 (Option I)) (N : ℕ) : Prop :=
  let B := pp (some (none : Option I)) α hα
  let m := GD.locMk B Q
  let D := (GD.rational B a P Q) ∘ some
  ∃ L : Fin N → Space (Option A) Unit →ₗ[ℂ_[2]] Space (Option A) (Option (Option I)),
    (∀ i, Regular (L i)) ∧
    (∀ i x, L i ((pp () α hα).mul (X ()) x) = B.mul (X (some none)) (L i x)) ∧
    ∀ x : GD.Loc B Q, ∃ (c : Fin N → Space (Option A) Unit) (y : Form I (GD.Loc B Q)),
      x = (∑ i, m (L i (c i))) + exterior D y univ


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinShift -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Division and denominator clearing in principal parts. -/

theorem strip_zero_degree (t : I) {f : Pol 2 I} (h : f.totalDegree ≤ 0) :
    strip t f = 0 := by
  rw [strip_eq_zero,(totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)),pderiv_C]

theorem strip_eigen (t : I) (b : ℂ_[2]) {f : Pol 2 I} (h : f = b • strip t f) : f = 0 := by
  obtain ⟨n,hf⟩ := tame_exists f
  suffices ∀ m : ℕ, Tame f n m → f = 0 from this n hf
  clear hf
  intro m hfm
  induction m generalizing f with
  | zero => rw [h,strip_zero_degree t hfm.deg,smul_zero]
  | succ k ih =>
    have hs : strip t f = b • strip t (strip t f) := by
      simpa only [map_smul] using congrArg (strip t) h
    exact h.trans (by rw [ih hs (tame_strip t hfm),smul_zero])

theorem solve_strip (t : I) {b : ℂ_[2]} (hb : ‖b‖ = 1) {f : Pol 2 I} {c : ℝ} {n : ℕ}
    (hf : Tame f c n) :
    ∃ g : Pol 2 I, strip t g + b • g = f ∧ Tame g c n := by
  have hbi : b ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
  induction n generalizing f with
  | zero =>
    refine ⟨b⁻¹ • f,?_,by simpa [hb] using hf.smul b⁻¹⟩
    rw [map_smul,strip_zero_degree t hf.deg,smul_zero,zero_add,smul_inv_smul₀ hbi]
  | succ k ih =>
    obtain ⟨g,hg,hgt⟩ := ih (tame_strip t hf)
    refine ⟨b⁻¹ • (f - g),?_,?_⟩
    · rw [map_smul,smul_inv_smul₀ hbi,map_sub,← hg,add_sub_cancel_left,
        inv_smul_smul₀ hbi]
      abel
    · have hsub := hf.add (tame_neg (hgt.mono le_rfl (Nat.le_succ _)))
      simpa [hb,sub_eq_add_neg] using hsub.smul b⁻¹

theorem solve_X (t : I) {b : ℂ_[2]} (hb : ‖b‖ ≤ 1) {f : Pol 2 I} {c : ℝ} {n : ℕ}
    (hf : Tame f c n) :
    ∃ g r : Pol 2 I, X t * g - b • g + r = f ∧ strip t r = 0 ∧ Tame g c n ∧ Tame r c n := by
  induction n generalizing f with
  | zero =>
    refine ⟨0,f,?_,strip_zero_degree t hf.deg,Tame.zero hf.pos,hf⟩
    simp
  | succ k ih =>
    obtain ⟨g,r,h,hr,hg,htr⟩ := ih (tame_strip t hf)
    refine ⟨X t * g + r,cut t f + b • r,?_,?_,?_,?_⟩
    · conv => rhs; rw [← cut_add t f,← h]
      rw [smul_add,mul_add,mul_add,mul_sub,mul_smul_comm]
      abel
    · rw [map_add,map_smul,strip_cut,hr,smul_zero,add_zero]
    · exact (tame_Xmul t hg).add (htr.mono le_rfl (Nat.le_succ _))
    · exact (tame_cut t hf).add ((htr.smul b).mono
        (mul_le_of_le_one_left hf.pos hb) (Nat.le_succ _))

variable [Fintype A] (t : I) {α : A → ℂ_[2]}

theorem shift_some (a b : A) (f : Poly (Option A) I) :
    (ppPoly t α).mul (X t - MvPolynomial.C (α a)) f (some b) =
      strip t (f (some b)) + (α b - α a) • f (some b) := by
  rw [map_sub,LinearMap.sub_apply,GD.Base.mul_C,Pi.sub_apply,ppPoly_X,ppX_some,
    Pi.smul_apply,sub_smul,add_sub_assoc]

theorem shift_none (a : A) (f : Poly (Option A) I) :
    (ppPoly t α).mul (X t - MvPolynomial.C (α a)) f none =
      X t * f none - α a • f none + ∑ j, cut t (f (some j)) := by
  rw [map_sub,LinearMap.sub_apply,GD.Base.mul_C,Pi.sub_apply,ppPoly_X,ppX_none,Pi.smul_apply]
  abel

theorem pp_inj (hsep : ∀ a b, a ≠ b → ‖α a - α b‖ = 1) (a : A) :
    Function.Injective ((ppPoly t α).mul (X t - MvPolynomial.C (α a))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hp (b : A) : strip t (f (some b)) + (α b - α a) • f (some b) = 0 :=
    (shift_some t a b f).symm.trans (congrFun hf _)
  have ho (b : A) (hb : b ≠ a) : f (some b) = 0 := by
    have hn : α b - α a ≠ 0 := norm_ne_zero_iff.mp (by rw [hsep b a hb]; exact one_ne_zero)
    apply strip_eigen t (-(α b - α a)⁻¹)
    rw [neg_smul,eq_neg_iff_add_eq_zero]
    have hg := congrArg ((α b - α a)⁻¹ • ·) (hp b)
    rw [smul_add,inv_smul_smul₀ hn,smul_zero,add_comm] at hg
    exact hg
  have hh := (shift_none t a f).symm.trans (congrFun hf none)
  rw [sum_eq_single a (fun b _ hb => by rw [ho b hb,map_zero]) (by simp),
    show (0 : Poly (Option A) I) none = 0 from rfl] at hh
  have hg : f none = 0 := by
    apply strip_eigen t (α a)
    have he := congrArg (strip t) hh
    rw [map_add,map_sub,strip_X_mul,map_smul,strip_cut,add_zero,map_zero,sub_eq_zero] at he
    exact he
  rw [hg,mul_zero,smul_zero,sub_zero,zero_add] at hh
  funext j
  cases j with
  | none => exact hg
  | some b =>
    by_cases hb : b = a
    · subst b
      have ha := hp a
      rw [sub_self,zero_smul,add_zero] at ha
      rw [cut_apply,ha,mul_zero,sub_zero] at hh
      exact hh
    · exact ho b hb

theorem pp_preimage (hα : ∀ a, ‖α a‖ ≤ 1)
    (hsep : ∀ a b, a ≠ b → ‖α a - α b‖ = 1) (a : A) {f : Poly (Option A) I}
    {c : ℝ} {n : ℕ} (hf : ∀ j, Tame (f j) c n) :
    ∃ g, (ppPoly t α).mul (X t - MvPolynomial.C (α a)) g = f ∧ ∀ j, Tame (g j) c (n+1) := by
  have h (b : A) : ∃ g, (b ≠ a → strip t g + (α b - α a) • g = f (some b)) ∧ Tame g c n := by
    by_cases hb : b = a
    · exact ⟨0,fun hn => (hn hb).elim,Tame.zero (hf none).pos⟩
    obtain ⟨g,hg,ht⟩ := solve_strip t (hsep b a hb) (hf (some b))
    exact ⟨g,fun _ => hg,ht⟩
  choose u hu hut using h
  let P := ∑ j ∈ univ.erase a, cut t (u j)
  have hP : Tame P c n := Tame.tsum _ _ (hf none).pos fun j _ => tame_cut t (hut j)
  have hsub : Tame (f none - P) c n := by
    rw [sub_eq_add_neg]
    exact (hf none).add (tame_neg hP)
  obtain ⟨g,r,hgr,hr,hg,htr⟩ := solve_X t (hα a) hsub
  let v : Poly (Option A) I := fun j => match j with
    | none => g
    | some b => if b = a then X t * f (some a) + r else u b
  have hv : v (some a) = X t * f (some a) + r := by simp [v]
  refine ⟨v,?_,?_⟩
  · funext j
    cases j with
    | none =>
      rw [shift_none,← add_sum_erase _ _ (mem_univ a),hv,map_add,cut_X_mul,zero_add]
      have he : ∑ j ∈ univ.erase a, cut t (v (some j)) = P := by
        exact sum_congr rfl fun j hj => by simp [v,(mem_erase.mp hj).1]
      have hr' : cut t r = r := by rw [cut_apply,hr,mul_zero,sub_zero]
      rw [he,hr',show v none = g from rfl,← add_assoc,hgr,sub_add_cancel]
    | some b =>
      rw [shift_some]
      by_cases hb : b = a
      · subst b
        rw [hv,sub_self,zero_smul,add_zero,map_add,strip_X_mul,hr,add_zero]
      · rw [show v (some b) = u b by simp [v,hb]]
        exact hu b hb
  · intro j
    cases j with
    | none => exact hg.mono le_rfl (Nat.le_succ _)
    | some b =>
      by_cases hb : b = a
      · subst b
        rw [hv]
        exact (tame_Xmul t (hf _)).add (htr.mono le_rfl (Nat.le_succ _))
      · rw [show v (some b) = u b by simp [v,hb]]
        exact (hut b).mono le_rfl (Nat.le_succ _)

theorem ppPoly_respects (α : A → ℂ_[2]) (P : Pol 2 I) (f : Poly (Option A) I)
    (a : A) (hf : f (some a) = 0) : (ppPoly t α).mul P f (some a) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [GD.Base.mul_C,Pi.smul_apply,hf,smul_zero]
  | add P Q hP hQ => rw [map_add,LinearMap.add_apply,Pi.add_apply,hP,hQ,add_zero]
  | mul_X P i hP =>
    rw [mul_comm,← GD.Base.mul_mul,ppPoly_X]
    by_cases h : i = t
    · subst i; rw [ppX_some,hP,map_zero,smul_zero,add_zero]
    · rw [ppX_ne α h,hP,mul_zero]

theorem pp_shift_clear (α : A → ℂ_[2]) (a : A) {f : Poly (Option A) I} {c : ℝ} {n : ℕ}
    (hf : Tame (f (some a)) c n) :
    (ppPoly t α).mul ((X t - MvPolynomial.C (α a))^(n+1)) f (some a) = 0 := by
  induction n generalizing f with
  | zero =>
    rw [pow_one,shift_some,sub_self,zero_smul,add_zero,strip_zero_degree t hf.deg]
  | succ n ih =>
    rw [pow_succ,← GD.Base.mul_mul]
    apply ih
    rw [shift_some,sub_self,zero_smul,add_zero]
    exact tame_strip t hf

theorem pp_clear (α : A → ℂ_[2]) {f : Poly (Option A) I} {c : ℝ} {n : ℕ}
    (hf : ∀ j, Tame (f j) c n) (a : A) :
    (ppPoly t α).mul ((∏ b, (X t - MvPolynomial.C (α b)))^(n+1)) f (some a) = 0 := by
  rw [← mul_prod_erase _ _ (mem_univ a),mul_pow,mul_comm,← GD.Base.mul_mul]
  exact ppPoly_respects t α _ _ a (pp_shift_clear t α a (hf _))


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinBound -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Working at a common radius, and operators built by prescribing bounded columns. -/

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] {r s : Radius}

theorem norm_ultra_sum {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E]
    {c : ℝ} (hc : 0 ≤ c) (s : Finset K) (f : K → E) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj)))

theorem bounded_cols (v : A → Index I → Stage B J s) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ a u, ‖v a u‖ ≤ c * r.r ^ (2*total u)) :
    ∃ U : Stage A I r →L[ℂ_[2]] Stage B J s, (∀ a u, U (enter r (atom a u)) = v a u) ∧
      ∀ x, ‖U x‖ ≤ c * ‖x‖ := by
  have hb (a : A) (b : B) (u : Index I) : ‖v a u b‖ ≤ c * (rad 2 r u).val :=
    (norm_le_pi_norm _ b).trans (hv _ _)
  let L (a : A) (b : B) := WeightedC0.mkCLM (fun u => v a u b) c hc (hb a b)
  let U : Stage A I r →L[ℂ_[2]] Stage B J s :=
    ContinuousLinearMap.pi fun b => ∑ a : A, (L a b).comp (ContinuousLinearMap.proj a)
  refine ⟨U,?_,?_⟩
  · intro a u
    funext b
    rw [enter_atom]
    simp only [U,ContinuousLinearMap.pi_apply,sum_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]; exact extend_basis _ _ _ _
    · exact fun z _ hz => by rw [Pi.single_eq_of_ne hz,map_zero]
    · simp
  · intro x
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr fun b => ?_
    simp only [U,ContinuousLinearMap.pi_apply,sum_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
    refine norm_ultra_sum (mul_nonneg hc (norm_nonneg _)) _ _ fun a _ => ?_
    exact ((L a b).le_opNorm (x a)).trans (mul_le_mul
      (WeightedC0.norm_mkCLM_le _ _ _ _) (norm_le_pi_norm _ a) (norm_nonneg _) hc)

def Holds (r : Radius) (x : Space A I) (c : ℝ) : Prop :=
  ∃ y : Stage A I r, insert r y = x ∧ ‖y‖ ≤ c

theorem Holds.mono {x : Space A I} {c d : ℝ} (h : Holds r x c) (hc : c ≤ d) :
    Holds r x d := by
  obtain ⟨y,h,hy⟩ := h
  exact ⟨y,h,hy.trans hc⟩

theorem Holds.squeeze {x : Space A I} {c : ℝ} (h : Holds r x c) (hs : s.r ≤ r.r) :
    Holds s x c := by
  obtain ⟨y,rfl,hy⟩ := h
  refine ⟨squeezeStage A I hs y,rfl,?_⟩
  have hc := (norm_nonneg _).trans hy
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun a => (WeightedC0.norm_le_iff hc).mpr fun u => ?_
  change ‖y a u‖ * s.r ^ (2*total u) ≤ _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hs _) (norm_nonneg _)).trans ?_
  exact (WeightedC0.term_le_norm (y a) u).trans ((norm_le_pi_norm _ a).trans hy)

theorem Holds.add {x y : Space A I} {c : ℝ} (h : Holds r x c) (h' : Holds r y c) :
    Holds r (x+y) c := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := h'
  refine ⟨u+v,map_add _ _ _,?_⟩
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hu)).mpr fun a => ?_
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le ((norm_le_pi_norm _ a).trans hu) ((norm_le_pi_norm _ a).trans hv))

theorem Holds.smul {x : Space A I} {c : ℝ} (h : Holds r x c) (z : ℂ_[2]) :
    Holds r (z • x) (‖z‖*c) := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨z • u,map_smul _ _ _,by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)⟩

theorem Holds.embed_poly {f : Poly A I} {n : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a, Tame (f a) c n) :
    Holds r (embed _ _ f) (c * r.r ^ (2*n)) :=
  ⟨enter r f,rfl,(pi_norm_le_iff_of_nonneg (mul_nonneg hc (pow_nonneg r.pos.le _))).mpr
    fun a => enter_tame r _ _ (hf a)⟩

theorem lift_apply {F : Space A I →ₗ[ℂ_[2]] Space B J} (hF : Regular F)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a u, Holds s (F (embed A I (atom a u))) (c * r.r^(2*total u))) :
    ∀ (x : Space A I) {d : ℝ}, Holds r x d → Holds s (F x) (c*d) := by
  unfold Holds at h
  choose v hv hn using h
  obtain ⟨U,hU,hb⟩ := bounded_cols v hc hn
  obtain ⟨t,V,hV⟩ := hF r
  intro x d hx
  obtain ⟨y,rfl,hy⟩ := hx
  refine ⟨U y,?_,(hb _).trans (mul_le_mul_of_nonneg_left hy hc)⟩
  have he (a : A) (u : Index I) :
      insert s (U (enter r (atom a u))) = insert t (V (enter r (atom a u))) := by
    rw [hU,hv,hV,insert_enter]
  rw [← hV]
  rcases le_total s.r t.r with hs|ht
  · have hh : U = (squeezeStage B J hs).comp V := stage_ext fun a u =>
      insert_injective s (he a u)
    rw [hh]; rfl
  · have hh : (squeezeStage B J ht).comp U = V := stage_ext fun a u =>
      insert_injective t (he a u)
    rw [← hh]; rfl


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinInverse -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Bounded inverse to multiplication by a pole factor on each common stage. -/
variable [Fintype A] [Fintype I]

omit [Fintype I] in
theorem tame_family (f : Poly A I) : ∃ n : ℕ, ∀ j, Tame (f j) n n := by
  choose n hn using fun j => tame_exists (f j)
  refine ⟨univ.sup n,fun j => ?_⟩
  have h : n j ≤ univ.sup n := Finset.le_sup (f:=n) (mem_univ _)
  exact (hn j).mono (by exact_mod_cast h) h

structure Poles (A : Type) where
  val : A → ℂ_[2]
  unit : ∀ a, ‖val a‖ ≤ 1
  sep : ∀ a b, a ≠ b → ‖val a - val b‖ = 1

namespace Poles
variable (p : Poles A) (t : I)

abbrev R (t : I) (p : Poles A) := pp t p.val p.unit

def factor (a : A) : Pol 2 I := X t - MvPolynomial.C (p.val a)

def invPoly (a : A) : Poly (Option A) I ≃ₗ[ℂ_[2]] Poly (Option A) I :=
  (LinearEquiv.ofBijective ((ppPoly t p.val).mul (p.factor t a))
    ⟨pp_inj t p.sep a,fun f => by
      obtain ⟨n,h⟩ := tame_family f
      obtain ⟨g,hg,_⟩ := pp_preimage t p.unit p.sep a h
      exact ⟨g,hg⟩⟩).symm

theorem invPoly_mul (a : A) (f : Poly (Option A) I) :
    p.invPoly t a ((ppPoly t p.val).mul (p.factor t a) f) = f :=
  (p.invPoly t a).apply_symm_apply f

theorem mul_invPoly (a : A) (f : Poly (Option A) I) :
    (ppPoly t p.val).mul (p.factor t a) (p.invPoly t a f) = f :=
  (p.invPoly t a).symm_apply_apply f

theorem invPoly_tame (a : A) {f : Poly (Option A) I} {c : ℝ} {n : ℕ}
    (hf : ∀ j, Tame (f j) c n) (j : Option A) : Tame (p.invPoly t a f j) c (n+1) := by
  obtain ⟨g,hg,ht⟩ := pp_preimage t p.unit p.sep a hf
  change (ppPoly t p.val).mul (p.factor t a) g = f at hg
  rw [← hg,p.invPoly_mul]
  exact ht _

theorem invPoly_map (a : A) : TameMap (p.invPoly t a).toLinearMap := by
  refine ⟨1,1,0,fun f n c _ hf a' => ?_⟩
  simpa only [Nat.cast_one,pow_zero,one_mul,LinearEquiv.coe_coe] using p.invPoly_tame t a hf a'

def inv (a : A) : Module.End ℂ_[2] (Space (Option A) I) := (p.invPoly_map t a).extend

theorem inv_reg (a : A) : Regular (p.inv t a) := (p.invPoly_map t a).regular

theorem inv_mul (a : A) (x : Space (Option A) I) :
    p.inv t a (((R t p).mul (p.factor t a)) x) = x := by
  have he : (p.inv t a).comp ((R t p).mul (p.factor t a)) = LinearMap.id := by
    refine ((p.inv_reg t a).comp (pp_mul_regular _ _ _ _)).ext Regular.id ?_
    intro b u
    rw [LinearMap.comp_apply,pp_mul_embed,inv,TameMap.extend_embed,
      LinearEquiv.coe_coe,p.invPoly_mul,LinearMap.id_apply]
  exact DFunLike.congr_fun he x

theorem mul_inv (a : A) (x : Space (Option A) I) :
    (R t p).mul (p.factor t a) (p.inv t a x) = x := by
  have he : ((R t p).mul (p.factor t a)).comp (p.inv t a) = LinearMap.id := by
    refine ((pp_mul_regular _ _ _ _).comp (p.inv_reg t a)).ext Regular.id ?_
    intro b u
    rw [LinearMap.comp_apply,inv,TameMap.extend_embed,LinearEquiv.coe_coe,
      pp_mul_embed,p.mul_invPoly,LinearMap.id_apply]
  exact DFunLike.congr_fun he x

def gen (a : Option A) : Module.End ℂ_[2] (Space (Option A) I) :=
  match a with
  | none => (R t p).mul (X t)
  | some b => p.inv t b

theorem gen_reg (a : Option A) : Regular (p.gen t a) := by
  cases a with
  | none => exact pp_mul_regular _ _ _ _
  | some b => exact p.inv_reg _ _

theorem gen_bound {r : Radius} (a : Option A) {x : Space (Option A) I} {c : ℝ}
    (h : Holds r x c) : Holds r (p.gen t a x) (r.r^2*c) := by
  refine lift_apply (p.gen_reg t a) (sq_nonneg _) ?_ _ h
  intro b u
  have he : r.r ^ 2 * r.r ^ (2*total u) = 1 * r.r ^ (2*(total u+1)) := by
    rw [one_mul,mul_add,mul_one,pow_add,mul_comm]
  rw [he]
  cases a with
  | none =>
    rw [gen,R,pp_mul_embed,ppPoly_X]
    exact Holds.embed_poly zero_le_one (tame_ppX p.unit t (atom_tame b u))
  | some a =>
    rw [gen,inv,TameMap.extend_embed,LinearEquiv.coe_coe]
    exact Holds.embed_poly zero_le_one (p.invPoly_tame t a (atom_tame b u))

theorem pow_bound {r : Radius} (a : Option A) {x : Space (Option A) I} {c : ℝ}
    (h : Holds r x c) (n : ℕ) : Holds r ((p.gen t a ^ n) x) (r.r^(2*n)*c) := by
  induction n with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_add,mul_one,pow_add,mul_comm _ (r.r^2),mul_assoc]
    exact p.gen_bound t a ih

end Poles


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinScalar -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Overconvergent scalar multiplication via the common-radius functional calculus. -/

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] {r s : Radius}

theorem regular_of_holds {F : Space A I →ₗ[ℂ_[2]] Space B J}
    (h : ∀ r : Radius, ∃ (s : Radius) (c : ℝ), ∀ y : Stage A I r, Holds s (F (insert r y)) (c*‖y‖)) :
    Regular F := by
  intro r
  obtain ⟨s,c,hc⟩ := h r
  unfold Holds at hc
  choose U hU hb using hc
  let L : Stage A I r →ₗ[ℂ_[2]] Stage B J s :=
    { toFun := U
      map_add' := fun x y => insert_injective s (by rw [hU,map_add,map_add,map_add,hU,hU])
      map_smul' := fun a x => insert_injective s (by
        rw [hU,map_smul,map_smul,RingHom.id_apply,map_smul,hU]) }
  exact ⟨s,L.mkContinuous c hb,hU⟩

theorem regular_of_cols (v : A → Index I → Space B J)
    (h : ∀ r : Radius, ∃ (s : Radius) (c : ℝ), 0 ≤ c ∧
      ∀ a u, Holds s (v a u) (c * r.r ^ (2*total u))) :
    ∃ F : Space A I →ₗ[ℂ_[2]] Space B J, Regular F ∧
      ∀ a u, F (embed A I (atom a u)) = v a u := by
  apply regular_columns
  intro r
  obtain ⟨s,c,hc,hv⟩ := h r
  unfold Holds at hv
  choose f hf hb using hv
  obtain ⟨U,hU,_⟩ := bounded_cols f hc hb
  exact ⟨s,U,fun a u => by rw [hU,hf]⟩

namespace Poles

abbrev Coeff (A : Type) := Space (Option A) Unit

def ord (a : Option A) (n : ℕ) : ℕ := match a with
  | none => n
  | some _ => n+1

variable (p : Poles A) (t : I)

def col (a : Option A) (u : Index Unit) : Module.End ℂ_[2] (Space (Option A) I) :=
  p.gen t a ^ ord a (total u)

theorem col_bound {x : Space (Option A) I} {c : ℝ} (h : Holds s x c) (hc : 0 ≤ c)
    (hs : s.r ≤ r.r) (a : Option A) (u : Index Unit) :
    Holds s (p.col t a u x) (s.r^2*c * r.r^(2*total u)) := by
  refine (p.pow_bound t a h _).mono ?_
  rw [mul_right_comm]
  have h1 : 2 * ord a (total u) ≤ 2 + 2 * total u := by cases a <;> simp [ord]; omega
  have h2 : s.r ^ (2 * ord a (total u)) ≤ s.r^2 * r.r ^ (2*total u) := by
    refine (pow_le_pow_right₀ s.hi.le h1).trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hs _) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right h2 hc

theorem act_exists (x : Space (Option A) I) :
    ∃ F : Coeff A →ₗ[ℂ_[2]] Space (Option A) I, Regular F ∧
      ∀ a u, F (embed _ _ (atom a u)) = p.col t a u x := by
  apply regular_of_cols
  intro r
  obtain ⟨s,y,rfl⟩ := stage_exists x
  have hy : Holds s (insert s y) ‖y‖ := ⟨_,rfl,le_rfl⟩
  rcases le_total s.r r.r with hs|hr
  · exact ⟨s,_,mul_nonneg (sq_nonneg _) (norm_nonneg _),p.col_bound t hy (norm_nonneg _) hs⟩
  · exact ⟨r,_,mul_nonneg (sq_nonneg _) (norm_nonneg _),p.col_bound t (hy.squeeze hr)
      (norm_nonneg _) le_rfl⟩

def act (x : Space (Option A) I) := (p.act_exists t x).choose

theorem act_reg (x : Space (Option A) I) : Regular (p.act t x) :=
  (p.act_exists t x).choose_spec.1

theorem act_atom (x : Space (Option A) I) (a : Option A) (u : Index Unit) :
    p.act t x (embed _ _ (atom a u)) = p.col t a u x :=
  (p.act_exists t x).choose_spec.2 a u

def scalar : Coeff A →ₗ[ℂ_[2]] Module.End ℂ_[2] (Space (Option A) I) :=
  let F : Space (Option A) I →ₗ[ℂ_[2]] Coeff A →ₗ[ℂ_[2]] Space (Option A) I :=
    { toFun := p.act t
      map_add' := fun x y => (p.act_reg t _).ext ((p.act_reg t x).add (p.act_reg t y)) (by
        intro a u
        rw [p.act_atom,map_add,LinearMap.add_apply,p.act_atom,p.act_atom])
      map_smul' := fun c x => (p.act_reg t _).ext ((p.act_reg t x).smul c) (by
        intro a u
        rw [p.act_atom,map_smul,LinearMap.smul_apply,p.act_atom,RingHom.id_apply]) }
  F.flip

theorem scalar_apply (b : Coeff A) (x : Space (Option A) I) :
    p.scalar t b x = p.act t x b := rfl

theorem scalar_atom (a : Option A) (u : Index Unit) :
    p.scalar t (embed _ _ (atom a u)) = p.col t a u := LinearMap.ext fun x => p.act_atom t x a u

theorem scalar_bound {x : Space (Option A) I} {b : Coeff A} {c d : ℝ}
    (hx : Holds r x c) (hb : Holds r b d) :
    Holds r (p.scalar t b x) (r.r^2*c*d) := by
  have hc : 0 ≤ c := by obtain ⟨_,_,h⟩ := hx; exact (norm_nonneg _).trans h
  exact lift_apply (p.act_reg t x) (mul_nonneg (sq_nonneg _) hc)
    (fun a u => by rw [p.act_atom]; exact p.col_bound t hx hc le_rfl a u) b hb

theorem scalar_reg (b : Coeff A) : Regular (p.scalar t b) := by
  apply regular_of_holds
  intro r
  obtain ⟨s,y,rfl⟩ := stage_exists b
  have hy : Holds s (insert s y) ‖y‖ := ⟨_,rfl,le_rfl⟩
  rcases le_total s.r r.r with hs|hr
  · refine ⟨s,s.r^2*‖y‖,fun x => ?_⟩
    rw [mul_right_comm]
    exact p.scalar_bound t (Holds.squeeze ⟨x,rfl,le_rfl⟩ hs) hy
  · refine ⟨r,r.r^2*‖y‖,fun x => ?_⟩
    rw [mul_right_comm]
    exact p.scalar_bound t ⟨x,rfl,le_rfl⟩ (hy.squeeze hr)

end Poles


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end
