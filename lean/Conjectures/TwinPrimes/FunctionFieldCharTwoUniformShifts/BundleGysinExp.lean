import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLiftBaseMonic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDExact

/- GysinExp -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! A finite change of gauge on each principal part. -/

variable {V : Type} [AddCommGroup V] [Module ℂ_[2] V]

structure LocalNil (V : Type) [AddCommGroup V] [Module ℂ_[2] V] where
  op : Module.End ℂ_[2] V
  nil : ∀ f, ∃ n : ℕ, (op^n) f = 0

namespace LocalNil

variable (B : LocalNil V) (a : ℂ_[2])

def coef (a : ℂ_[2]) (j : ℕ) : ℂ_[2] := a^j / (j.factorial : ℂ_[2])

theorem coef_succ (j : ℕ) : coef a (j+1) * ((j+1:ℕ):ℂ_[2]) = a * coef a j := by
  have h₁ : (j.factorial : ℂ_[2]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h₂ : ((j+1:ℕ):ℂ_[2]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [coef,coef,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

theorem power_zero {f : V} {j n : ℕ} (hj : (B.op^j) f = 0) (hn : j ≤ n) :
    (B.op^n) f = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,mul_apply_eq_comp,hj,map_zero]

def finite (m : ℕ) : Module.End ℂ_[2] V :=
  ∑ j ∈ range m, coef a j • B.op^j

theorem finite_apply (m : ℕ) (f : V) :
    B.finite a m f = ∑ j ∈ range m, coef a j • (B.op^j) f := by
  simp only [finite,LinearMap.sum_apply,LinearMap.smul_apply]

theorem finite_stable {f : V} {m n : ℕ} (hm : (B.op^m) f = 0) (hn : (B.op^n) f = 0) :
    B.finite a m f = B.finite a n f := by
  have hh (i j : ℕ) (he : (B.op^i) f = 0) (hi : i ≤ j) :
      B.finite a i f = B.finite a j f := by
    rw [finite_apply,finite_apply]
    refine sum_subset (range_mono hi) ?_
    intro k _ hk
    rw [B.power_zero he (le_of_not_gt (mt mem_range.mpr hk)),smul_zero]
  rcases le_total m n with h|h
  · exact hh _ _ hm h
  · exact (hh _ _ hn h).symm

def applyExp (f : V) : V := B.finite a (B.nil f).choose f

theorem applyExp_eq {f : V} {n : ℕ} (hn : (B.op^n) f = 0) :
    B.applyExp a f = B.finite a n f :=
  B.finite_stable a (B.nil f).choose_spec hn

def exp : Module.End ℂ_[2] V where
  toFun := B.applyExp a
  map_add' f g := by
    obtain ⟨n,hn⟩ := B.nil f
    obtain ⟨m,hm⟩ := B.nil g
    have hf := B.power_zero hn (Nat.le_add_right n m)
    have hg := B.power_zero hm (Nat.le_add_left m n)
    have hh : (B.op^(n+m)) (f+g) = 0 := by rw [map_add,hf,hg,add_zero]
    rw [B.applyExp_eq a hh,B.applyExp_eq a hf,B.applyExp_eq a hg,map_add]
  map_smul' c f := by
    obtain ⟨n,hn⟩ := B.nil f
    have hh : (B.op^n) (c • f) = 0 := by rw [map_smul,hn,smul_zero]
    rw [B.applyExp_eq a hh,B.applyExp_eq a hn,map_smul,RingHom.id_apply]

theorem exp_eq {f : V} {n : ℕ} (hn : (B.op^n) f = 0) :
    B.exp a f = ∑ j ∈ range n, coef a j • (B.op^j) f :=
  (B.applyExp_eq a hn).trans (B.finite_apply a _ _)

theorem exp_zero {f : V} (h : B.op f = 0) : B.exp a f = f := by
  have hh : (B.op^1) f = 0 := by rw [pow_one,h]
  rw [B.exp_eq a hh]
  simp [coef]

variable {C D : Module.End ℂ_[2] V}

theorem power_comm (hC : ∀ f, C (B.op f) = B.op (C f)) (n : ℕ) (f : V) :
    C ((B.op^n) f) = (B.op^n) (C f) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,hC,ih]

theorem exp_comm (hC : ∀ f, C (B.op f) = B.op (C f)) (f : V) :
    C (B.exp a f) = B.exp a (C f) := by
  obtain ⟨n,hn⟩ := B.nil f
  have h : (B.op^n) (C f) = 0 := by rw [← B.power_comm hC,hn,map_zero]
  rw [B.exp_eq a hn,B.exp_eq a h,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,B.power_comm hC]

theorem power_der (hC : ∀ f, C (B.op f) = B.op (C f))
    (hD : ∀ f, D (B.op f) = B.op (D f) + C f) (j : ℕ) (f : V) :
    D ((B.op^(j+1)) f) =
      (B.op^(j+1)) (D f) + ((j+1:ℕ):ℂ_[2]) • (B.op^j) (C f) := by
  induction j with
  | zero => simp [hD]
  | succ k ih =>
    rw [pow_succ' _ (k+1),mul_apply_eq_comp,mul_apply_eq_comp,hD,ih,
      map_add,map_smul,B.power_comm hC,← mul_apply_eq_comp _ _ (C f),← pow_succ',
      Nat.cast_succ (k+1),add_smul,one_smul]
    abel

theorem exp_der (hC : ∀ f, C (B.op f) = B.op (C f))
    (hD : ∀ f, D (B.op f) = B.op (D f) + C f) (f : V) :
    D (B.exp a f) = B.exp a (D f) + a • B.exp a (C f) := by
  obtain ⟨n,hn⟩ := B.nil f
  obtain ⟨m,hm⟩ := B.nil (D f)
  have h₁ := B.power_zero hn (show n ≤ n+m+1 by omega)
  have h₂ := B.power_zero hm (show m ≤ n+m+1 by omega)
  have h₃ : (B.op^(n+m)) (C f) = 0 := by
    rw [← B.power_comm hC,B.power_zero hn (by omega),map_zero]
  rw [B.exp_eq a h₁,B.exp_eq a h₂,B.exp_eq a h₃,map_sum,sum_range_succ',sum_range_succ',
    smul_sum,add_right_comm,← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [map_smul,B.power_der hC hD,smul_add,smul_smul,coef_succ,smul_smul]
  · simp

theorem exp_cancel (hC : ∀ f, C (B.op f) = B.op (C f))
    (hD : ∀ f, D (B.op f) = B.op (D f) + C f)
    (hgen : ∀ L : Module.End ℂ_[2] V, (∀ x, D (L x) = L (D x)) →
      (∀ x, B.op x = 0 → L x = x) → ∀ x, L x = x) (f : V) :
    B.exp a (B.exp (-a) f) = f := by
  refine hgen ((B.exp a).comp (B.exp (-a))) ?_ ?_ f
  · intro x
    rw [LinearMap.comp_apply,B.exp_der a hC hD,B.exp_der (-a) hC hD,
      map_add,map_smul,B.exp_comm (-a) hC,neg_smul]
    simp
  · intro x hx
    rw [LinearMap.comp_apply,B.exp_zero (-a) hx,B.exp_zero a hx]

end LocalNil


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinPrincipal -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Projection to the polar quotient and its diagonal polynomial actions. -/

namespace Principal

def subVar (z : ℂ_[2]) : Option I → Pol 2 I
  | none => MvPolynomial.C z
  | some i => X i

def fibre (z : ℂ_[2]) : Pol 2 (Option I) →ₐ[ℂ_[2]] Pol 2 I := bind₁ (subVar z)

theorem fibre_X (z : ℂ_[2]) (i : Option I) : fibre z (X i) = subVar z i := bind₁_X_right _ _

theorem fibre_C (z c : ℂ_[2]) : fibre (I:=I) z (MvPolynomial.C c) = MvPolynomial.C c :=
  AlgHom.commutes _ c

theorem fibre_tame [Fintype I] {z : ℂ_[2]} (hz : ‖z‖ ≤ 1) {F : Pol 2 (Option I)}
    {c : ℝ} {n : ℕ} (hF : Tame F c n) : Tame (fibre z F) c n := by
  refine Tame.subst (L:=subVar z) ?_ hF
  intro i
  cases i with
  | none => exact Tame.const hz
  | some i => exact Tame.variable' i

theorem fibre_der (z : ℂ_[2]) (F : Pol 2 (Option I)) (i : I) :
    fibre z (pderiv (some i) F) = pderiv i (fibre z F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [pderiv_C,fibre_C,pderiv_C,map_zero]
  | add P Q hP hQ => rw [map_add,map_add,map_add,map_add,hP,hQ]
  | mul_X P j hP =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,pderiv_mul,hP,fibre_X]
    cases j with
    | none =>
      rw [pderiv_X_of_ne (by simp),map_zero,subVar,pderiv_C]
    | some j =>
      by_cases h : j = i
      · subst j
        rw [pderiv_X_self,map_one,subVar,pderiv_X_self]
      · rw [pderiv_X_of_ne (mt Option.some.inj h),map_zero,subVar,pderiv_X_of_ne h]

theorem fibre_dvd (z : ℂ_[2]) (F : Pol 2 (Option I)) :
    X none - MvPolynomial.C z ∣ F - GD.ins (fibre z F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [fibre_C,GD.ins,rename_C,sub_self]; exact dvd_zero _
  | add P Q hP hQ =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P j hP =>
    rw [map_mul,map_mul,fibre_X]
    have hd : X none - MvPolynomial.C z ∣ X j - GD.ins (subVar z j) := by
      cases j with
      | none => rw [subVar,GD.ins,rename_C]
      | some j => rw [subVar,GD.ins,rename_X,sub_self]; exact dvd_zero _
    convert dvd_add (dvd_mul_of_dvd_left hP (X j)) (dvd_mul_of_dvd_right hd (GD.ins (fibre z P)))
      using 1
    ring

def proj : Poly (Option A) I →ₗ[ℂ_[2]] Poly A I :=
  LinearMap.pi fun a => LinearMap.proj (some a)

def lift : Poly A I →ₗ[ℂ_[2]] Poly (Option A) I :=
  LinearMap.pi fun j => match j with
    | none => 0
    | some a => LinearMap.proj a

theorem proj_apply (f : Poly (Option A) I) (a : A) : proj f a = f (some a) := rfl
theorem lift_none (f : Poly A I) : lift f none = 0 := rfl
theorem lift_some (f : Poly A I) (a : A) : lift f (some a) = f a := rfl

theorem lift_tame {f : Poly A I} {c : ℝ} {n : ℕ} (hc : 0 ≤ c) (hf : GD.Box f c n) :
    GD.Box (lift f) c n := by
  intro j
  cases j with
  | none => exact Tame.zero hc
  | some a => exact hf a

theorem lift_map : TameMap (lift (A:=A) (I:=I)) := by
  refine ⟨1,1,0,fun f n c hc hf a => ?_⟩
  rw [Nat.cast_one,pow_zero,one_mul,one_mul,one_mul]
  exact (lift_tame hc hf a).mono le_rfl (Nat.le_succ _)

theorem proj_map : TameMap (proj (A:=A) (I:=I)) := by
  refine ⟨1,1,0,fun f n c hc hf a => ?_⟩
  rw [Nat.cast_one,pow_zero,one_mul,one_mul,one_mul]
  exact (hf (some a)).mono le_rfl (Nat.le_succ _)

variable [Fintype A] (α : A → ℂ_[2])

def mul (P : A → Pol 2 (Option I)) : Module.End ℂ_[2] (Poly A (Option I)) :=
  LinearMap.pi fun a =>
    (LinearMap.proj (some a)).comp (((ppPoly none α).mul (P a)).comp lift)

theorem mul_tag (P : A → Pol 2 (Option I)) (f : Poly A (Option I)) (a : A)
    {g : Poly (Option A) (Option I)} (hg : g (some a) = f a) :
    mul α P f a = (ppPoly none α).mul (P a) g (some a) := by
  have he := ppPoly_respects none α (P a) (lift f - g) a
    (by rw [Pi.sub_apply,lift_some,hg,sub_self])
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at he
  exact he

theorem mul_apply (P : A → Pol 2 (Option I)) (f : Poly A (Option I)) (a : A) :
    mul α P f a = (ppPoly none α).mul (P a) (lift f) (some a) := rfl

theorem mul_mul (P Q : A → Pol 2 (Option I)) (f : Poly A (Option I)) :
    mul α P (mul α Q f) = mul α (fun a => P a * Q a) f := by
  funext a
  rw [mul_tag α P _ a (g:=(ppPoly none α).mul (Q a) (lift f)) rfl,GD.Base.mul_mul]
  rfl

theorem commute_mul (P Q : A → Pol 2 (Option I)) (f : Poly A (Option I)) :
    mul α P (mul α Q f) = mul α Q (mul α P f) := by
  simp only [mul_mul,mul_comm]

theorem mul_pow (P : A → Pol 2 (Option I)) (k : ℕ) (f : Poly A (Option I)) :
    (mul α P ^ k) f = mul α (fun a => P a ^ k) f := by
  induction k with
  | zero =>
    funext a
    rw [pow_zero,one_apply_eq_self,mul_apply,pow_zero,GD.Base.mul_one,lift_some]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,mul_mul]
    simp only [pow_succ']

theorem mul_tame (hα : ∀ a, ‖α a‖ ≤ 1) {P : A → Pol 2 (Option I)}
    {c : ℝ} {k n : ℕ} (hP : ∀ a, Tame (P a) 1 k)
    {f : Poly A (Option I)} (hf : GD.Box f c n) : GD.Box (mul α P f) c (k+n) := by
  intro a
  have ht := ppPoly_mul_tame (t:=none) hα (hP a) (lift_tame (hf a).pos hf) (some a)
  rw [one_mul] at ht
  exact ht

def der (i : Option I) : Module.End ℂ_[2] (Poly A (Option I)) := proj.comp ((ppD none A i).comp lift)

theorem der_tag (i : Option I) (f : Poly A (Option I)) (a : A)
    {g : Poly (Option A) (Option I)} (hg : g (some a) = f a) :
    der i f a = ppD none A i g (some a) := by
  change ppD none A i (lift f) (some a) = _
  cases i with
  | none => rw [ppD_some,ppD_some,lift_some,hg]
  | some i => rw [ppD_ne (by simp),ppD_ne (by simp),lift_some,hg]

theorem der_leibniz (P : A → Pol 2 (Option I)) (i : Option I) (f : Poly A (Option I)) :
    der i (mul α P f) = mul α (fun a => pderiv i (P a)) f + mul α P (der i f) := by
  funext a
  rw [der_tag _ _ a (g:=(ppPoly none α).mul (P a) (lift f)) rfl,Pi.add_apply,
    mul_apply α (fun a => pderiv i (P a)),mul_tag α P _ a (g:=ppD none A i (lift f)) rfl]
  exact congrFun ((ppPoly none α).leibniz i (P a) (lift f)) (some a)

end Principal


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinGauge -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! On a principal part every positive power of the defining ideal lowers its pole order. -/

namespace Principal

variable [Fintype A] (α : A → ℂ_[2]) (F : Pol 2 (Option I))

def delta (a : A) := F - GD.ins (fibre (α a) F)

omit [Fintype A] in
theorem delta_tame [Fintype I] (hα : ∀ a, ‖α a‖ ≤ 1) {n : ℕ} (hF : Tame F 1 n) (a : A) :
    Tame (delta α F a) 1 n := by
  rw [delta,sub_eq_add_neg]
  exact hF.add (tame_neg (GD.tame_ins (fibre_tame (hα a) hF)))

theorem delta_kills {n : ℕ} {f : Poly A (Option I)} {c : ℝ} (hf : GD.Box f c n) :
    (mul α (delta α F) ^ (n+1)) f = 0 := by
  rw [mul_pow]
  funext a
  rw [mul_apply]
  obtain ⟨q,hq⟩ := fibre_dvd (α a) F
  rw [delta,hq,Commute.mul_pow (Commute.all _ _),mul_comm,← GD.Base.mul_mul]
  exact ppPoly_respects none α _ _ a (pp_shift_clear none α a (hf a))

def drop : LocalNil (Poly A (Option I)) where
  op := mul α (delta α F)
  nil f := by
    obtain ⟨n,hf⟩ := tame_family f
    exact ⟨n+1,delta_kills α F hf⟩

theorem drop_section (f : Poly A I) : (drop α F).op (GD.mono 0 f) = 0 := by
  funext a
  change mul α (delta α F) (GD.mono 0 f) a = 0
  rw [mul_apply]
  obtain ⟨q,hq⟩ := fibre_dvd (α a) F
  rw [delta,hq,mul_comm,← GD.Base.mul_mul]
  apply ppPoly_respects
  rw [shift_some,lift_some,GD.mono_zero_apply,sub_self,zero_smul,add_zero,strip_eq_zero,GD.ins_nonder]

theorem mul_ins (Q : Pol 2 I) (f : Poly (Option A) (Option I)) (a : A) :
    (ppPoly none α).mul (GD.ins Q) f (some a) = GD.ins Q * f (some a) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [GD.ins,rename_C,GD.Base.mul_C,Pi.smul_apply,smul_eq_C_mul]
  | add P Q hP hQ => rw [map_add,map_add,LinearMap.add_apply,Pi.add_apply,hP,hQ,add_mul]
  | mul_X P i hP =>
    rw [mul_comm,map_mul,← GD.Base.mul_mul,
      show GD.ins (X i) = (X (some i) : Pol 2 (Option I)) from rename_X ..,
      ppPoly_mul_X_ne α (by simp),hP,mul_assoc]

theorem mul_section (f : Poly A I) :
    mul α (fun _ => F) (GD.mono 0 f) =
    GD.mono 0 (fun a => fibre (α a) F * f a) := by
  funext a
  have he := congrFun (drop_section α F f) a
  change mul α (delta α F) (GD.mono 0 f) a = 0 at he
  rw [mul_apply,delta,map_sub,LinearMap.sub_apply,Pi.sub_apply,sub_eq_zero,
    mul_ins,lift_some,GD.mono_zero_apply] at he
  rw [mul_apply,he,GD.mono_zero_apply,map_mul]

def poleC : Module.End ℂ_[2] (Poly A (Option I)) :=
  mul α (fun _ => pderiv none F)

theorem drop_comm (f : Poly A (Option I)) :
    poleC α F ((drop α F).op f) = (drop α F).op (poleC α F f) :=
  commute_mul _ _ _ _

theorem drop_der (f : Poly A (Option I)) :
    der none ((drop α F).op f) = (drop α F).op (der none f) + poleC α F f := by
  change der none (mul α (delta α F) f) = _
  rw [der_leibniz,add_comm]
  simp only [delta,map_sub,GD.ins_nonder,sub_zero]
  rfl

omit [Fintype A] in
theorem mono_deriv (n : ℕ) (f : Poly A I) (a : A) :
    pderiv none (GD.mono (n+1) f a) = ((n+1:ℕ):ℂ_[2]) • GD.mono n f a := by
  rw [GD.mono_apply,GD.mono_apply,pderiv_mul,pderiv_pow,GD.ins_nonder,mul_zero,add_zero,
    Nat.add_sub_cancel,GD.Y,pderiv_X_self,mul_one,mul_assoc,smul_eq_C_mul,map_natCast]

omit [Fintype A] in
theorem mono_succ (n : ℕ) (f : Poly A I) (a : A) :
    X none * GD.mono n f a = GD.mono (n+1) f a := by
  rw [GD.mono_apply,GD.mono_apply,GD.Y,pow_succ',mul_assoc]

theorem der_mono (n : ℕ) (f : Poly A I) :
    der none (GD.mono n f) = -((n+1:ℕ):ℂ_[2]) • GD.mono (n+1) f := by
  funext a
  change ppD none A none (lift (GD.mono n f)) (some a) = _
  rw [ppD_some,lift_some,mono_succ,mono_deriv,mul_smul_comm,mono_succ,
    Pi.smul_apply,neg_smul]

theorem generated (L : Module.End ℂ_[2] (Poly A (Option I)))
    (hL : ∀ x, der none (L x) = L (der none x))
    (hz : ∀ x, (drop α F).op x = 0 → L x = x) (x : Poly A (Option I)) :
    L x = x := by
  refine GD.mono_ind (F:=fun y => L y = y) ?_ (map_zero _) ?_ x
  · intro x y hx hy
    rw [map_add,hx,hy]
  · intro n f
    induction n with
    | zero => exact hz _ (drop_section _ _ _)
    | succ k ih =>
      have hh := hL (GD.mono k f)
      rw [ih,der_mono,map_smul] at hh
      exact smul_right_injective _ (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero k)) hh.symm

theorem gauge_cancel (a : ℂ_[2]) (x : Poly A (Option I)) :
    (drop α F).exp a ((drop α F).exp (-a) x) = x :=
  (drop α F).exp_cancel a (drop_comm α F) (drop_der α F) (generated α F) _

theorem gauge_der (a : ℂ_[2]) (x : Poly A (Option I)) :
    der none ((drop α F).exp a x) =
      (drop α F).exp a (der none x + a • poleC α F x) := by
  rw [(drop α F).exp_der a (drop_comm α F) (drop_der α F),map_add,map_smul]

end Principal


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinPrimitive -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Control of the gauge and primitive of the polar derivative. -/

namespace Principal

theorem coef_bound {a : ℂ_[2]} (ha : ‖a‖ = (2:ℝ)⁻¹) (j : ℕ) :
    ‖LocalNil.coef a j‖ ≤ 1 := by
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n:=j) (by decide : Nat.Prime 2)
  have hs : multiplicity 2 j.factorial ≤ j := by omega
  rw [LocalNil.coef,norm_div,norm_pow,ha,GD.Shift.norm_factorial,inv_pow,
    div_le_one (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs)

theorem inv_bound {a : ℂ_[2]} (ha : ‖a‖ = (2:ℝ)⁻¹) (j : ℕ) :
    ‖(-((j+1:ℕ):ℂ_[2]))⁻¹‖ ≤ 4*((j:ℝ)+1) := by
  have h₁ : (j.factorial : ℂ_[2]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h₂ : ((j+1:ℕ):ℂ_[2]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h₃ : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have eqn : ((j+1:ℕ):ℂ_[2])⁻¹ =
      LocalNil.coef a (j+1) * (a⁻¹^j * (j.factorial : ℂ_[2])) * a⁻¹ := by
    rw [LocalNil.coef,Nat.factorial_succ,Nat.cast_mul,pow_succ,inv_pow]
    field_simp
  rw [inv_neg,norm_neg,eqn,norm_mul,norm_mul,norm_inv,ha,inv_inv]
  refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
    (coef_bound ha _)).trans (GD.Shift.norm_scaled ha _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  linarith

variable [Fintype A] (α : A → ℂ_[2]) (F : Pol 2 (Option I))

theorem gauge_tame [Fintype I] (hα : ∀ a, ‖α a‖ ≤ 1) {d : ℕ} (hF : Tame F 1 d)
    {a : ℂ_[2]} (ha : ‖a‖ = (2:ℝ)⁻¹) : TameMap ((drop α F).exp a) := by
  refine ⟨d+1,1,0,fun f n c hc hf => ?_⟩
  rw [Nat.cast_one,pow_zero,one_mul,one_mul,(drop α F).exp_eq a
    (show ((drop α F).op ^ (n+1)) f = 0 from delta_kills α F hf)]
  refine GD.Box.sum _ _ hc ?_
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  change GD.Box (LocalNil.coef a j • (mul α (delta α F) ^ j) f) c _
  rw [mul_pow]
  have h := mul_tame α hα (P:=fun i => (delta α F i)^j)
    (fun i => (delta_tame α F hα hF i).pow j) hf
  refine (h.smul _).weak (mul_le_of_le_one_left hc (coef_bound ha j)) ?_
  rw [add_mul,one_mul]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ hjn) n).trans (Nat.le_succ _)

def primitiveStep (j : ℕ) : Poly A I →ₗ[ℂ_[2]] Poly A (Option I) :=
  match j with
  | 0 => 0
  | n+1 => (-((n+1:ℕ):ℂ_[2]))⁻¹ • GD.mono n

def primitive : Module.End ℂ_[2] (Poly A (Option I)) := GD.onMono primitiveStep

theorem primitive_zero (f : Poly A I) : primitive (GD.mono 0 f) = 0 := by
  rw [primitive,GD.onMono_apply,primitiveStep,LinearMap.zero_apply]

theorem primitive_succ (j : ℕ) (f : Poly A I) :
    primitive (GD.mono (j+1) f) = (-((j+1:ℕ):ℂ_[2]))⁻¹ • GD.mono j f := by
  rw [primitive,GD.onMono_apply,primitiveStep,LinearMap.smul_apply]

theorem primitive_tame {a : ℂ_[2]} (ha : ‖a‖ = (2:ℝ)⁻¹) :
    TameMap (primitive (I:=I) (A:=A)) := by
  refine GD.tame_onMono 1 4 1 ?_
  intro j f c n hc hf
  cases j with
  | zero =>
    rw [primitive_zero]
    exact GD.Box.zero (by positivity)
  | succ j =>
    rw [primitive_succ]
    refine ((hf.lift j).smul _).weak (mul_le_mul_of_nonneg_right ?_ hc) (by omega)
    refine (inv_bound ha j).trans ?_
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem primitive_der (f : Poly A (Option I)) : primitive (der none f) = f := by
  refine GD.mono_ind (F:=fun f => primitive (der none f) = f) ?_ ?_ ?_ f
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · rw [map_zero,map_zero]
  · intro j x
    rw [der_mono,map_smul,primitive_succ,smul_inv_smul₀
      (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero j))]

theorem der_primitive (f : Poly A (Option I)) :
    der none (primitive f) + GD.mono 0 (GD.slice 0 f) = f := by
  refine GD.mono_ind (F:=fun f => der none (primitive f) + GD.mono 0 (GD.slice 0 f) = f)
    ?_ ?_ ?_ f
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy]
  · simp
  · intro j x
    cases j with
    | zero => rw [primitive_zero,map_zero,zero_add,GD.slice_mono,ite_eq_left rfl]
    | succ j =>
      rw [primitive_succ,map_smul,der_mono,inv_smul_smul₀
        (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero j)),GD.slice_mono,
        ite_eq_right (Ne.symm (Nat.succ_ne_zero _)),map_zero,add_zero]

theorem slice_tame : TameMap (GD.slice (I:=I) (A:=A) 0) := by
  refine ⟨1,1,0,fun f n c _ hf => ?_⟩
  rw [Nat.cast_one,pow_zero,one_mul,one_mul,one_mul]
  exact (GD.Box.slice' hf 0).weak le_rfl (by omega)

end Principal


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinCyclic -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Cyclicity of the scalar representation and its universal intertwining property. -/

namespace Poles

variable [Fintype A] [Fintype I] [Fintype J]

def elem (a : Option A) (n : ℕ) : Coeff A :=
  embed _ _ (Pi.single a (X () ^ n))

def unitVec (A : Type) : Coeff A := elem none 0

omit [Fintype A] in
theorem unitVec_eq : unitVec A = embed (Option A) Unit (BaseD.embed0 A 1) := by
  rw [unitVec,elem,pow_zero]
  rfl

theorem atom_elem (a : Option A) (u : Index Unit) :
    embed (Option A) Unit (atom a u) = elem a (u ()) := by
  simp [atom,multi,elem]
  congr 1
  funext b
  simp [Pi.single_apply]

theorem reg_eq_on_elem {F G : Coeff A →ₗ[ℂ_[2]] Space B I}
    (hF : Regular F) (hG : Regular G) (h : ∀ a n, F (elem a n) = G (elem a n)) : F = G := by
  exact hF.ext hG fun a u => by rw [atom_elem,h]

variable (p : Poles A) (t : I)

abbrev coord : Module.End ℂ_[2] (Space (Option A) I) := (R t p).mul (X t)

theorem coord_reg : Regular (p.coord t) := pp_mul_regular _ _ _ _

theorem factor_act (a : A) (x : Space (Option A) I) :
    (R t p).mul (p.factor t a) x = p.coord t x - p.val a • x := by
  rw [factor,map_sub,LinearMap.sub_apply,GD.Base.mul_C]

theorem coord_inv (a : A) (x : Space (Option A) I) :
    p.coord t (p.inv t a x) = x + p.val a • p.inv t a x := by
  exact sub_eq_iff_eq_add.mp ((p.factor_act t a _).symm.trans (p.mul_inv t a x))

theorem coord_none (n : ℕ) : p.coord () (elem none n) = elem none (n+1) := by
  change (pp () p.val p.unit).mul (X ()) (embed _ _ (BaseD.embed0 A (X ()^n))) =
    embed _ _ (BaseD.embed0 A (X ()^(n+1)))
  rw [pp_mul_embed,BaseD.regular_mul,pow_succ']

theorem coord_zero (a : A) :
    p.coord () (elem (some a) 0) = unitVec A + p.val a • elem (some a) 0 := by
  rw [← sub_eq_iff_eq_add,← p.factor_act,elem,unitVec_eq,pow_zero,R,pp_mul_embed]
  congr 1
  funext j
  cases j with
  | none =>
    have hs : strip () (1 : Pol 2 Unit) = 0 := strip_zero_degree _ (by simp)
    rw [factor,shift_none]
    simp [cut_apply,BaseD.embed0,Pi.single_apply]
    exact sum_eq_zero fun b _ => by split <;> simp [hs]
  | some b =>
    rw [factor,shift_some]
    by_cases hb : b = a
    · subst b
      simp [BaseD.embed0,strip_zero_degree () (f:=1) (by simp)]
    · simp [BaseD.embed0,hb]

theorem coord_succ (a : A) (n : ℕ) :
    p.coord () (elem (some a) (n+1)) = elem (some a) n + p.val a • elem (some a) (n+1) := by
  rw [← sub_eq_iff_eq_add,← p.factor_act,elem,elem,R,pp_mul_embed]
  congr 1
  funext j
  cases j with
  | none =>
    rw [factor,shift_none]
    simp [Pi.single_apply,pow_succ']
    exact sum_eq_zero fun b _ => by split <;> simp
  | some b =>
    rw [factor,shift_some]
    by_cases hb : b = a
    · subst b; simp [pow_succ']
    · simp [hb]

theorem scalar_elem (a : Option A) (n : ℕ) :
    p.scalar t (elem a n) = p.gen t a ^ ord a n := by
  have h := p.scalar_atom t a (fun _ => n)
  simpa only [atom_elem,col,total,Finset.univ_unique,Finset.sum_singleton] using h

theorem scalar_unit (x : Space (Option A) I) : p.scalar t (unitVec A) x = x := by
  rw [unitVec,p.scalar_elem,ord,pow_zero,one_apply_eq_self]

theorem act_coord (x : Space (Option A) I) (b : Coeff A) :
    p.act t x (p.coord () b) = p.coord t (p.act t x b) := by
  have h : (p.act t x).comp (p.coord ()) = (p.coord t).comp (p.act t x) := by
    refine reg_eq_on_elem ((p.act_reg t x).comp (p.coord_reg ()))
      ((p.coord_reg t).comp (p.act_reg t x)) ?_
    intro a n
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← p.scalar_apply,← p.scalar_apply]
    cases a with
    | none =>
      rw [p.coord_none,p.scalar_elem,p.scalar_elem,ord,ord,pow_succ',mul_apply_eq_comp]
      rfl
    | some a =>
      cases n with
      | zero =>
        rw [p.coord_zero,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
          p.scalar_unit,p.scalar_elem,ord,pow_one,gen,p.coord_inv]
      | succ n =>
        rw [p.coord_succ,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
          p.scalar_elem,p.scalar_elem,ord,ord,pow_succ' _ (n+1),mul_apply_eq_comp,
          gen,p.coord_inv]
  exact DFunLike.congr_fun h b

theorem natural (s : J) (F : Space (Option A) I →ₗ[ℂ_[2]] Space (Option A) J)
    (hF : Regular F) (hX : ∀ x, F (p.coord t x) = p.coord s (F x))
    (b : Coeff A) (x : Space (Option A) I) :
    F (p.scalar t b x) = p.scalar s b (F x) := by
  have hgen (a : Option A) (x : Space (Option A) I) :
      F (p.gen t a x) = p.gen s a (F x) := by
    cases a with
    | none => exact hX x
    | some a =>
      change F (p.inv t a x) = p.inv s a (F x)
      conv => lhs; rw [← p.inv_mul s a (F _),p.factor_act,← hX]
      rw [← map_smul,← map_sub,← p.factor_act,p.mul_inv]
  have h : F.comp (p.act t x) = p.act s (F x) := by
    refine (hF.comp (p.act_reg t x)).ext (p.act_reg s (F x)) ?_
    intro a u
    rw [LinearMap.comp_apply,p.act_atom,p.act_atom,col,col]
    induction ord a (total u) with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ' (p.gen s a),mul_apply_eq_comp,mul_apply_eq_comp,hgen,ih]
  exact DFunLike.congr_fun h b

theorem coeff_unit (b : Coeff A) : p.scalar () b (unitVec A) = b := by
  have h : p.act () (unitVec A) = LinearMap.id := by
    refine reg_eq_on_elem (p.act_reg () _) Regular.id ?_
    intro a n
    rw [LinearMap.id_apply]
    cases a with
    | none =>
      induction n with
      | zero => exact p.scalar_unit () _
      | succ k ih => rw [← p.coord_none k,p.act_coord,ih]
    | some a =>
      have h0 : p.act () (unitVec A) (unitVec A) = unitVec A := p.scalar_unit () _
      have he (b : Coeff A) : p.act () (unitVec A) (p.inv () a b) =
          p.inv () a (p.act () (unitVec A) b) := by
        conv => lhs; rw [← p.inv_mul () a (p.act _ _ _),p.factor_act,← p.act_coord,
          ← map_smul,← map_sub,← p.factor_act,p.mul_inv]
      induction n with
      | zero =>
        have hh : elem (some a) 0 = p.inv () a (unitVec A) := by
          conv => lhs; rw [← p.inv_mul () a (elem _ _),p.factor_act,p.coord_zero,add_sub_cancel_right]
        rw [hh,he,h0]
      | succ k ih =>
        have hh : elem (some a) (k+1) = p.inv () a (elem (some a) k) := by
          conv => lhs; rw [← p.inv_mul () a (elem _ _),p.factor_act,p.coord_succ,add_sub_cancel_right]
        rw [hh,he,ih]
  exact DFunLike.congr_fun h b

theorem scalar_mul (b c : Coeff A) (x : Space (Option A) I) :
    p.scalar t (p.scalar () b c) x = p.scalar t b (p.scalar t c x) :=
  p.natural () t (p.act t x) (p.act_reg _ _) (p.act_coord _ _) b c

end Poles


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinRing -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! The induced commutative ring, its derivation and the Leibniz rule for intertwining maps. -/
variable [Fintype A] [Fintype I] [Fintype J]

omit [Fintype A] in
theorem Regular.sub {F G : Space A I →ₗ[ℂ_[2]] Space B J} (hF : Regular F) (hG : Regular G) :
    Regular (F - G) := by
  rw [show F - G = F + (-1 : ℂ_[2]) • G by
    apply LinearMap.ext; intro x
    rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,neg_one_smul,sub_eq_add_neg]]
  exact hF.add (hG.smul (-1))

namespace Poles
variable (p : Poles A) (t : I)

theorem scalar_comm (b c : Coeff A) : p.scalar () b c = p.scalar () c b := by
  have h : ∀ y, p.scalar () c (p.coord () y) = p.coord () (p.scalar () c y) := by
    intro y
    exact (p.natural () () (p.coord ()) (p.coord_reg _) (fun _ => rfl) c y).symm
  have hh := p.natural () () (p.scalar () c) (p.scalar_reg _ c) h b (unitVec A)
  rw [p.coeff_unit,p.coeff_unit] at hh
  exact hh.symm

abbrev ring : CommRing (Coeff A) where
  __ := (inferInstance : AddCommGroup (Coeff A))
  mul := fun x y => p.scalar () x y
  one := unitVec A
  zero_mul y := show p.scalar () 0 y = 0 by rw [map_zero,LinearMap.zero_apply]
  mul_zero x := map_zero (p.scalar () x)
  left_distrib x y z := map_add (p.scalar () x) y z
  right_distrib x y z := show p.scalar () (x + y) z = p.scalar () x z + p.scalar () y z by rw [map_add,LinearMap.add_apply]
  one_mul := p.scalar_unit ()
  mul_one := p.coeff_unit
  mul_assoc := p.scalar_mul ()
  mul_comm := p.scalar_comm

omit [Fintype A] in
theorem unit_ne_zero : unitVec A ≠ 0 := by
  intro h
  rw [unitVec_eq] at h
  have he := BaseD.embed_inj (h.trans (map_zero _).symm)
  have hn := congrFun he none
  simp [BaseD.embed0] at hn

abbrev diff : Module.End ℂ_[2] (Coeff A) := (R () p).der ()

theorem diff_unit : p.diff (unitVec A) = 0 := by
  rw [unitVec_eq,diff,R,pp_der_embed,BaseD.regular_der,map_zero]

theorem diff_coord (b : Coeff A) :
    p.diff (p.coord () b) = b + p.coord () (p.diff b) := by
  rw [diff,coord,GD.Base.leibniz,pderiv_X_self,GD.Base.mul_one]

theorem scalar_leibniz (T : Module.End ℂ_[2] (Space (Option A) I))
    (hT : Regular T) (hX : ∀ x, T (p.coord t x) = x + p.coord t (T x))
    (b : Coeff A) (x : Space (Option A) I) :
    T (p.scalar t b x) = p.scalar t (p.diff b) x + p.scalar t b (T x) := by
  let L := T.comp (p.act t x) - (p.act t x).comp p.diff
  have hL : Regular L := (hT.comp (p.act_reg t x)).sub
    ((p.act_reg t x).comp (pp_der_regular _ _ _ _))
  have he (c : Coeff A) : L (p.coord () c) = p.coord t (L c) := by
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,p.act_coord,hX,p.diff_coord,
      map_add,map_sub]
    abel
  have hu : L (unitVec A) = T x := by
    simp only [L,LinearMap.sub_apply,LinearMap.comp_apply,← p.scalar_apply,p.scalar_unit,
      p.diff_unit,map_zero,LinearMap.zero_apply,sub_zero]
  have hg := p.natural () t L hL he b (unitVec A)
  rw [p.coeff_unit,hu] at hg
  change T (p.scalar t b x) - p.scalar t (p.diff b) x = _ at hg
  exact sub_eq_iff_eq_add'.mp hg

theorem diff_mul (b c : Coeff A) :
    p.diff (p.scalar () b c) = p.scalar () (p.diff b) c + p.scalar () b (p.diff c) :=
  p.scalar_leibniz () p.diff (pp_der_regular _ _ _ _) p.diff_coord b c

theorem poly_as_scalar (P : Pol 2 Unit) (b : Coeff A) :
    (R () p).mul P b = p.scalar () ((R () p).mul P (unitVec A)) b := by
  have hh := p.natural () () ((R () p).mul P) (pp_mul_regular _ _ _ _)
    (fun x => GD.Base.mul_comm _ P (X ()) x) b (unitVec A)
  rw [p.coeff_unit,p.scalar_comm] at hh
  exact hh

end Poles


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinQuotient -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Coordinates for the polar quotient of the overconvergent twisted complex. -/
namespace Principal

variable [Fintype A] [Fintype I]

def includeD : Dagger I →ₗ[ℂ_[2]] Space (Option A) I :=
  LinearMap.single ℂ_[2] (fun _ : Option A => Dagger I) none

def forget : Space (Option A) I →ₗ[ℂ_[2]] Space A I :=
  LinearMap.pi fun a => LinearMap.proj (some a)

omit [Fintype A] in
theorem forget_embed (f : Poly (Option A) I) :
    forget (embed _ _ f) = embed _ _ (proj f) := rfl

omit [Fintype A] in
theorem forget_regular : Regular (forget (A:=A) (I:=I)) := by
  intro r
  exact ⟨r,ContinuousLinearMap.pi (fun a => ContinuousLinearMap.proj (some a)),
    fun _ => rfl⟩

omit [Fintype A] in
theorem includeD_inj : Function.Injective (includeD (A:=A) (I:=I)) := by
  intro x y h
  simpa [includeD] using congrFun h none

omit [Fintype A] in
theorem forget_surj : Function.Surjective (forget (A:=A) (I:=I)) := by
  intro f
  exact ⟨fun j => Option.elim j 0 f,rfl⟩

omit [Fintype A] in
theorem forget_kernel (x : Space (Option A) I) :
    forget x = 0 ↔ ∃ y, includeD y = x := by
  constructor
  · intro h
    refine ⟨x none,?_⟩
    funext j
    cases j with
    | none => simp [includeD]
    | some a =>
      have hh : x (some a) = 0 := congrFun h a
      simp [includeD,hh]
  · rintro ⟨y,rfl⟩
    funext a
    change includeD y (some a) = 0
    simp [includeD]

def includeTagged : Space Unit I →ₗ[ℂ_[2]] Space (Option A) I :=
  includeD.comp (LinearMap.proj ())

omit [Fintype A] in
theorem includeTagged_regular : Regular (includeTagged (A:=A) (I:=I)) := by
  intro r
  refine ⟨r,(ContinuousLinearMap.single ℂ_[2] (fun _ : Option A => TSeries 2 I r) none).comp
    (ContinuousLinearMap.proj ()),?_⟩
  intro x
  funext j
  change toDag ((Pi.single none (x ()) : Stage (Option A) I r) j) =
    (Pi.single none (toDag (x ())) : Space (Option A) I) j
  cases j <;> simp

omit [Fintype A] in
theorem includeTagged_embed (f : Poly Unit I) :
    includeTagged (A:=A) (embed _ _ f) = embed _ _ (BaseD.embed0 A (f ())) := by
  funext j
  change (Pi.single none (GD.polyInput I (f ())) : Space (Option A) I) j = GD.polyInput I (BaseD.embed0 A (f ()) j)
  cases j <;> simp [BaseD.embed0]

theorem regular_twist (a : ℂ_[2]) (F : Pol 2 I) (i : I) :
    GD.AtRadius ((GD.regularBase I).twist a F i) :=
  (GD.regularBase_der_radius i).add ((GD.regularBase_mul_radius _).smul a)

omit [Fintype I] in
theorem include_der (t : I) (α : A → ℂ_[2]) (i : I) (f : Pol 2 I) :
    (ppPoly t α).der i (BaseD.embed0 A f) = BaseD.embed0 A (pderiv i f) := by
  funext j
  by_cases hi : i = t
  · subst i
    change ppD t A t _ _ = _
    cases j <;> simp [BaseD.embed0]
  · rw [ppPoly_der_ne α hi]
    cases j <;> simp [BaseD.embed0]

theorem include_twist (t : I) (α : A → ℂ_[2]) (hα : ∀ a, ‖α a‖ ≤ 1)
    (a : ℂ_[2]) (F : Pol 2 I) (i : I) (x : Dagger I) :
    includeD ((GD.regularBase I).twist a F i x) = (pp t α hα).twist a F i (includeD x) := by
  let M := (GD.regularBase I).twist a F i
  suffices he : includeTagged.comp (GD.unary M) = ((pp t α hα).twist a F i).comp includeTagged from
    DFunLike.congr_fun he (fun _ => x)
  refine (includeTagged_regular.comp (regular_twist a F i).regular).ext
    ((GD.twist_regular t α hα a F i).comp includeTagged_regular) ?_
  intro b u
  let f := atom b u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,includeTagged_embed,GD.twist_embed]
  funext j
  change includeD (M (GD.polyInput I (f ()))) j =
    GD.polyInput I (((ppPoly t α).twist a F i) (BaseD.embed0 A (f ())) j)
  rw [GD.Base.twist_apply (ppPoly t α),Pi.add_apply,Pi.smul_apply,include_der,BaseD.regular_mul]
  cases j with
  | none =>
    simp only [includeD,Pi.add_apply,Pi.smul_apply,LinearMap.single_apply,Pi.single_eq_same,BaseD.embed0,
      M,GD.Base.twist_apply,GD.regular_der,GD.regular_mul,map_add,map_smul]
  | some b => simp [includeD,BaseD.embed0]

variable (α : A → ℂ_[2]) (hα : ∀ a, ‖α a‖ ≤ 1) (a : ℂ_[2]) (F : Pol 2 (Option I))

def polyD (i : Option I) : Module.End ℂ_[2] (Poly A (Option I)) :=
  der i + a • mul α (fun _ => pderiv i F)

omit [Fintype I] in
theorem polyD_apply (i : Option I) (f : Poly A (Option I)) :
    polyD α a F i f = der i f + a • mul α (fun _ => pderiv i F) f := rfl

theorem polyD_proj (i : Option I) (f : Poly (Option A) (Option I)) :
    proj ((ppPoly none α).twist a F i f) = polyD α a F i (proj f) := by
  funext b
  rw [proj_apply,GD.Base.twist_apply,Pi.add_apply,Pi.smul_apply,
    polyD_apply,Pi.add_apply,Pi.smul_apply,der_tag _ _ _ (g:=f) rfl,mul_tag _ _ _ _ (g:=f) rfl]
  rfl

def conn (i : Option I) : Module.End ℂ_[2] (Space A (Option I)) :=
  forget.comp (((pp none α hα).twist a F i).comp lift_map.extend)

theorem conn_reg (i : Option I) : Regular (conn α hα a F i) :=
  forget_regular.comp ((GD.twist_regular _ _ _ _ _ _).comp lift_map.regular)

theorem conn_embed (i : Option I) (f : Poly A (Option I)) :
    conn α hα a F i (embed _ _ f) = embed _ _ (polyD α a F i f) := by
  rw [conn,LinearMap.comp_apply,LinearMap.comp_apply,TameMap.extend_embed,
    GD.twist_embed,forget_embed,polyD_proj]
  rfl

theorem conn_proj (i : Option I) (x : Space (Option A) (Option I)) :
    forget ((pp none α hα).twist a F i x) = conn α hα a F i (forget x) := by
  refine GD.regular_eq (forget_regular.comp (GD.twist_regular _ _ _ _ _ _))
    ((conn_reg _ _ _ _ _).comp forget_regular) ?_ x
  intro f
  rw [LinearMap.comp_apply,LinearMap.comp_apply,GD.twist_embed,
    forget_embed,forget_embed,conn_embed,polyD_proj]

def fibres (i : I) : Module.End ℂ_[2] (Space A I) :=
  LinearMap.pi fun b => ((GD.regularBase I).twist a (fibre (α b) F) i).comp (LinearMap.proj b)

omit [Fintype A] in
theorem fibres_regular (i : I) : Regular (fibres α a F i) := by
  intro r
  choose U hU using fun b => regular_twist a (fibre (α b) F) i r
  exact ⟨r,ContinuousLinearMap.pi (fun b => (U b).comp (ContinuousLinearMap.proj b)),
    fun x => funext fun b => hU b (x b)⟩

omit [Fintype A] in
theorem fibres_embed (i : I) (f : Poly A I) :
    fibres α a F i (embed _ _ f) = embed _ _ (fun b =>
      pderiv i (f b) + a • (pderiv i (fibre (α b) F) * f b)) := by
  funext b
  change (GD.regularBase I).twist a (fibre (α b) F) i (GD.polyInput I (f b)) =
    GD.polyInput I _
  rw [GD.Base.twist_apply,GD.regular_der,GD.regular_mul,map_add,map_smul]

omit [Fintype A] [Fintype I] in
theorem section_der (i : I) (f : Poly A I) :
    der (some i) (GD.mono 0 f) = GD.mono 0 (fun b => pderiv i (f b)) := by
  funext b
  change ppD none A (some i) (lift (GD.mono 0 f)) (some b) = _
  rw [ppD_ne (by simp),lift_some,GD.mono_zero_apply,GD.ins_der,GD.mono_zero_apply]

def simple : Space A I →ₗ[ℂ_[2]] Space A (Option I) := (GD.tame_mono 0).extend

theorem simple_reg : Regular (simple (A:=A) (I:=I)) := (GD.tame_mono 0).regular

theorem simple_conn (i : I) (x : Space A I) :
    simple (fibres α a F i x) = conn α hα a F (some i) (simple x) := by
  refine GD.regular_eq (simple_reg.comp (fibres_regular _ _ _ _))
    ((conn_reg _ _ _ _ _).comp simple_reg) ?_ x
  intro f
  simp only [LinearMap.comp_apply,fibres_embed,simple,TameMap.extend_embed,conn_embed,
    polyD_apply,section_der,mul_section,fibre_der]
  rw [← map_smul,← map_add]
  rfl

end Principal


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end
