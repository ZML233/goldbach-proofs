import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleBaseDDefs

/- LiftBaseMonic -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open Finset Dwork MvPolynomial Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {N : ℕ} {A I : Type} [Fintype I]

theorem BaseD.embed_inj : Function.Injective (embed A I) := by
  intro f g h
  funext a
  apply MvPolynomial.ext
  intro m
  have he := congrArg (fun x : Space A I => (x a).val (Finsupp.equivFunOnFinite m)) h
  simp only [embed_apply,expn,Finsupp.equivFunOnFinite.symm_apply_apply] at he
  exact he

namespace RelD.MonicBase

variable (B : MonicBase N) (t : I)

def act : Pol 2 I →ₐ[ℂ_[2]] Module.End ℂ_[2] (V N I) where
  toFun := B.mul t
  map_one' := by
    apply LinearMap.ext
    intro x
    apply B.join_inj t
    rw [B.join_mul,map_one,one_mul]
    rfl
  map_mul' P Q := by
    apply LinearMap.ext
    intro x
    apply B.join_inj t
    rw [mul_apply_eq_comp,B.join_mul,B.join_mul,B.join_mul,map_mul,mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply B.join_inj t
    rw [B.join_mul,map_zero,zero_mul,LinearMap.zero_apply,map_zero]
  map_add' P Q := by
    apply LinearMap.ext
    intro x
    apply B.join_inj t
    rw [LinearMap.add_apply,map_add,B.join_mul,B.join_mul,B.join_mul,map_add,add_mul]
  commutes' c := by
    apply LinearMap.ext
    intro x
    apply B.join_inj t
    change B.join t (B.mul t (C c) x) = B.join t (c • x)
    rw [B.join_mul,map_smul,Ratio.putC,Algebra.smul_def]

def baseP : GD.Base I (V N I) where
  mul := B.act t
  der := B.der t
  leibniz i P x := by
    apply B.join_inj t
    change B.join t (B.der t i (B.mul t P x)) =
      B.join t (B.mul t (pderiv i P) x + B.mul t P (B.der t i x))
    rw [map_add,B.join_der,B.join_mul,Derivation.leibniz,Ratio.apply_put,B.join_mul,
      B.join_mul,B.join_der,smul_eq_mul,smul_eq_mul,mul_comm (B.join t x),add_comm]
  comm i j x := by
    apply B.join_inj t
    rw [B.join_der,B.join_der,B.join_der,B.join_der,Ratio.comm]

def baseD : GD.Base I (Space (Tag N) I) :=
  extendBase (B.baseP t) (B.mul_tame t) (B.der_tame t)

theorem baseD_mul (P : Pol 2 I) : (B.baseD t).mul P = (B.mul_tame t P).extend := rfl

theorem baseD_der (i : I) : (B.baseD t).der i = (B.der_tame t i).extend := rfl

@[simp] theorem baseD_mul_embed (P : Pol 2 I) (f : V N I) :
    (B.baseD t).mul P (embed _ _ f) = embed _ _ (B.mul t P f) :=
  (B.mul_tame t P).extend_embed f

@[simp] theorem baseD_der_embed (i : I) (f : V N I) :
    (B.baseD t).der i (embed _ _ f) = embed _ _ (B.der t i f) :=
  (B.der_tame t i).extend_embed f

end RelD.MonicBase

end ChowlaAndTwinPrimeOverFqT.Pole

end
end

/- LiftMonicModel -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open Finset Dwork MvPolynomial Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {N : ℕ} {A I : Type} [Fintype I]

namespace RelD.MonicBase

variable (B : MonicBase N) (t : I)

private lemma size (a : Tag N) (u : Index I) :
    total (idx t a u) + den t a u ≤ total u + (N+1) := by
  cases a with
  | none => simp only [idx,den]; omega
  | some i =>
    rw [idx,den]
    have h := total_update t u i.val
    omega

private theorem join_unit : B.join t (atom none 0) = 1 := by
  rw [B.join_none]
  simp [multi]

private lemma bound_mul (P : Pol 2 I) (m n : ℕ) (c : ℝ) (hp : Tame P c n)
    (a : Tag N) (u : Index I) :
    ∃ f : V N I, (∀ tag, Tame (f tag) c (total u + n + (N+1)*m + (N+1))) ∧
      B.mul t (B.atVar t ^ m) f = B.mul t P (atom a u) := by
  let d := den t a u
  let R := P * multi X (idx t a u)
  have hr : Tame R c (n + total (idx t a u)) := by
    simpa only [R,total,mul_one] using hp.mul (Tame.multi_good Tame.variable' (idx t a u))
  refine ⟨B.read t (put R / put (B.atVar t)^(m+d)),fun tag => ?_,?_⟩
  · apply (B.read_tame t (m+d) hr tag).mono le_rfl
    have hh := size t a u
    have hm : m ≤ (N+1)*m := Nat.le_mul_of_pos_left m (by omega)
    unfold d
    omega
  apply B.join_inj t
  rw [B.join_mul,B.join_mul,B.join_read,B.join_atom,entry,map_pow,pow_add]
  have hn := B.put_ne t
  dsimp only [R,d]
  rw [map_mul]
  field_simp

def localModel : BaseD.Local (B.baseD t) (B.atVar t) where
  cost := N+1
  one := atom none 0
  const i := by
    rw [baseD_der_embed,der_eq,B.join_unit,Derivation.map_one_eq_zero,map_zero,map_zero]
  mul_reg P := (B.mul_tame t P).regular
  der_reg i := (B.der_tame t i).regular
  inj f hf := by
    rw [baseD_mul_embed] at hf
    have hz := BaseD.embed_inj (hf.trans (map_zero (embed _ _)).symm)
    have h := congrArg (B.join t) hz
    rw [B.join_mul,map_zero] at h
    have he : B.join t f = B.join t 0 := ((mul_eq_zero.mp h).resolve_left (B.put_ne t)).trans
      (map_zero _).symm
    rw [B.join_inj t he,map_zero]
  code a u := by
    have hs := size t a u
    have h := Nat.le_mul_of_pos_left (total u) (show 0 < N+1 by omega)
    refine ⟨multi X (idx t a u),den t a u,
      (Tame.multi_good Tame.variable' (idx t a u)).mono le_rfl (by change total _ ≤ _; omega),
      by omega,?_⟩
    rw [baseD_mul_embed,baseD_mul_embed]
    apply congrArg (embed _ _)
    apply B.join_inj t
    rw [B.join_mul,B.join_mul,B.join_unit,B.join_atom,entry,map_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (B.put_ne t)),mul_one]
  bounded P m n c hp a u := by
    obtain ⟨f,hf,he⟩ := B.bound_mul t P m n c hp a u
    exact ⟨f,hf,by rw [B.baseD_mul_embed,B.baseD_mul_embed,he]⟩

  faithful := by
    intro P Q he
    simp only [baseD_mul_embed] at he
    have h := congrArg (B.join t) (BaseD.embed_inj he)
    rw [B.join_mul,B.join_mul,B.join_unit,mul_one,mul_one] at h
    exact put_inj h

end RelD.MonicBase

end ChowlaAndTwinPrimeOverFqT.Pole

end
end

/- LiftPP -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open Finset Dwork MvPolynomial Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {N : ℕ} {A I : Type} [Fintype I]

namespace BaseD
variable [Fintype A]
variable (t : I) {α : A → ℂ_[2]} (hα : ∀ a, ‖α a‖ ≤ 1)
    (hsep : ∀ a b, a ≠ b → ‖α a - α b‖ = 1)

def line (t : I) (a : ℂ_[2]) : Pol 2 I := X t - C a

def cuts (t : I) (α : A → ℂ_[2]) : Pol 2 I := ∏ a, line t (α a)

omit [Fintype I] in
theorem tame_line {a : ℂ_[2]} (h : ‖a‖ ≤ 1) : Tame (line t a) 1 1 :=
  (Tame.variable' t).sub (Tame.const h)

include hα in
omit [Fintype I] in
theorem tame_cuts : Tame (cuts t α) 1 (Fintype.card A) := by
  have he := Tame.prod (p:=2) univ (fun a => line t (α a)) (fun _ => 1)
    (fun a _ => tame_line t (hα a))
  simpa only [cuts,sum_const,card_univ,smul_eq_mul,mul_one] using he

def embed0 (A : Type) (P : Pol 2 I) : Poly (Option A) I := Pi.single none P

omit [Fintype I] in
lemma regular_mul (α : A → ℂ_[2]) (P Q : Pol 2 I) :
    (ppPoly t α).mul P (embed0 A Q) = embed0 A (P*Q) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [GD.Base.mul_C,← smul_eq_C_mul]
    funext j
    cases j <;> simp [embed0]
  | add P R hP hR =>
    rw [map_add,LinearMap.add_apply,hP,hR,add_mul]
    funext j
    cases j <;> simp [embed0]
  | mul_X P i hP =>
    rw [mul_comm P,← GD.Base.mul_mul,hP,ppPoly_X,mul_assoc]
    funext j
    by_cases hi : i = t
    · subst i
      cases j <;> simp [embed0]
    rw [ppX_ne α hi]
    cases j <;> simp [embed0]

omit [Fintype I] in
lemma regular_der (α : A → ℂ_[2]) (i : I) :
    (ppPoly t α).der i (embed0 A 1) = 0 := by
  change ppD t A i (embed0 A 1) = 0
  funext j
  by_cases hi : i = t
  · subst i
    cases j <;> simp [embed0]
  rw [ppD_ne hi]
  cases j <;> simp [embed0]

include hsep in
omit [Fintype I] in
theorem cuts_inj : Function.Injective ((ppPoly t α).mul (cuts t α)) := by
  suffices h : ∀ U : Finset A,
      Function.Injective ((ppPoly t α).mul (∏ a ∈ U, line t (α a))) from h univ
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro x y h
    rwa [prod_empty,GD.Base.mul_one,GD.Base.mul_one] at h
  | @insert a U ha ih =>
    intro x y h
    rw [prod_insert ha,← GD.Base.mul_mul,← GD.Base.mul_mul] at h
    exact ih (pp_inj t hsep a h)

include hα hsep in
omit [Fintype I] in
private lemma invert_prod (U : Finset A) {f : Poly (Option A) I} {c : ℝ} {n : ℕ}
    (hf : ∀ j, Tame (f j) c n) :
    ∃ g, (ppPoly t α).mul (∏ a ∈ U, line t (α a)) g = f ∧ ∀ j, Tame (g j) c (n+U.card) := by
  induction U using Finset.induction_on generalizing f n with
  | empty => exact ⟨f,by rw [prod_empty,GD.Base.mul_one],by simpa using hf⟩
  | @insert a U ha ih =>
    obtain ⟨x,hx,hx'⟩ := pp_preimage t hα hsep a hf
    obtain ⟨g,hg,hg'⟩ := ih hx'
    exact ⟨g,by rw [prod_insert ha,← GD.Base.mul_mul,hg]; exact hx,
      by rw [card_insert_of_notMem ha,show n+(U.card+1) = n+1+U.card by omega]; exact hg'⟩

include hα hsep in
omit [Fintype I] in
private lemma invert_pow (m : ℕ) {f : Poly (Option A) I} {c : ℝ} {n : ℕ}
    (hf : ∀ j, Tame (f j) c n) :
    ∃ g, (ppPoly t α).mul (cuts t α ^ m) g = f ∧
      ∀ j, Tame (g j) c (n+Fintype.card A*m) := by
  induction m generalizing f n with
  | zero => exact ⟨f,by rw [pow_zero,GD.Base.mul_one],by simpa using hf⟩
  | succ m ih =>
    obtain ⟨x,hx,hx'⟩ := invert_prod t hα hsep univ hf
    rw [card_univ] at hx'
    obtain ⟨g,hg,hg'⟩ := ih hx'
    refine ⟨g,by rw [pow_succ',← GD.Base.mul_mul,hg]; exact hx,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm]
    exact hg'


def ppModel : Local (pp t α hα) (cuts t α) where
  cost := Fintype.card A + 1
  one := embed0 A 1
  const i := by rw [pp_der_embed, regular_der, map_zero]
  mul_reg := pp_mul_regular t α hα
  der_reg := pp_der_regular t α hα
  inj f hf := by
    rw [pp_mul_embed] at hf
    have he := embed_inj (hf.trans (map_zero (embed _ _)).symm)
    rw [cuts_inj t hsep (he.trans (map_zero _).symm),map_zero]
  code a u := by
    let U := cuts t α ^ (total u + 1)
    let f := (ppPoly t α).mul U (atom a u)
    have he : f = embed0 A (f none) := by
      funext j
      cases j with
      | none => simp [embed0]
      | some j =>
        rw [embed0,Pi.single_eq_of_ne (by simp)]
        exact pp_clear t α (atom_tame a u) j
    have ht := ppPoly_mul_tame (t:=t) hα ((tame_cuts t hα).pow (total u + 1)) (atom_tame a u) none
    refine ⟨f none,total u+1,ht.mono (by norm_num) ?_,?_,?_⟩
    · rw [Nat.mul_add,Nat.add_mul];omega
    · rw [Nat.add_mul];omega
    · rw [pp_mul_embed,pp_mul_embed,regular_mul,mul_one]
      exact congrArg (embed _ _) he
  bounded P m n c hp a u := by
    have ht (b : Option A) := ppPoly_mul_tame (t:=t) hα hp (atom_tame a u) b
    obtain ⟨g,hg,hg'⟩ := invert_pow t hα hsep m ht
    refine ⟨g,fun b => (hg' b).mono (by rw [mul_one]) ?_,?_⟩
    · rw [Nat.add_mul]; omega
    rw [pp_mul_embed,pp_mul_embed,hg]
  faithful := by
    intro P Q he
    simp only [pp_mul_embed,regular_mul,mul_one] at he
    have hz := congrFun (embed_inj he) none
    simpa only [embed0,Pi.single_eq_same] using hz

end BaseD

end ChowlaAndTwinPrimeOverFqT.Pole

end
end

/- LiftNear -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open Finset Dwork MvPolynomial Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {N : ℕ} {A I : Type} [Fintype I]

namespace BaseD
variable {B : Type} [Fintype A] [Fintype B] (t : I) {α : A → ℂ_[2]} {δ : B → ℂ_[2]}

omit [Fintype I] in
private theorem product {E D F : Pol 2 I} {e d : ℕ}
    (he : Tame E 1 e) (hd : Tame D 1 d) (h : Near E D) (k : Near E F) :
    Near E (D * F) := by
  obtain ⟨u,x,P,G,r,hr,hp,hg,hu⟩ := h
  obtain ⟨v,y,Q,H,s,hs,hq,hh,hv⟩ := k
  refine ⟨u+v,d+x+y+e*v,P*Q,D*P*H + E^v*G,max r s,max_lt hr hs,?_,?_,?_⟩
  · exact (hp.leftmul hq).mono le_rfl (by omega)
  · exact (((hd.leftmul hp).leftmul hh).mono (le_max_right _ _) (by omega)).add
      (((he.pow v).leftmul hg).mono (le_max_left _ _) (by omega))
  · rw [pow_add,hu,hv]
    ring

omit [Fintype I] in
private theorem single (hα : ∀ a, ‖α a‖ ≤ 1) {z : ℂ_[2]} (a : A)
    (h : ‖α a - z‖ < 1) : Near (cuts t α) (line t z) := by
  let S := ∏ i ∈ univ.erase a, line t (α i)
  have ht : Tame S 1 (Fintype.card A) := by
    have he := Tame.prod (p:=2) (univ.erase a) (fun i => line t (α i)) (fun _ => 1)
      (fun i _ => tame_line t (hα i))
    apply he.mono le_rfl
    rw [sum_const,smul_eq_mul,mul_one]
    exact card_le_univ _
  refine ⟨1,Fintype.card A,S,S*C (z-α a),‖z-α a‖,by rwa [norm_sub_rev],ht,?_,?_⟩
  · simpa only [Nat.add_zero] using ht.leftmul
      (Tame.const (I:=I) (n:=0) (le_refl ‖z-α a‖) (z:=z-α a))
  · have he : cuts t α = line t (α a)*S := (mul_prod_erase _ _ (mem_univ a)).symm
    rw [pow_one,he,line,line,map_sub]
    ring

omit [Fintype I] in
theorem near_cuts (hα : ∀ a, ‖α a‖ ≤ 1) (hδ : ∀ b, ‖δ b‖ ≤ 1)
    (h : ∀ b, ∃ a, ‖α a - δ b‖ < 1) : Near (cuts t α) (cuts t δ) := by
  suffices hh : ∀ U : Finset B, Near (cuts t α) (∏ b ∈ U, line t (δ b)) from hh univ
  intro U
  induction U using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact ⟨0,0,1,0,0,zero_lt_one,Tame.one,Tame.zero le_rfl,by simp⟩
  | @insert b U hb ih =>
    obtain ⟨a,ha⟩ := h b
    rw [prod_insert hb]
    exact product (tame_cuts t hα) (tame_line t (hδ b)) (single t hα a ha) ih

omit [Fintype I] in
theorem cuts_eq {M : RelD.MonicBase N} {δ : Fin N → ℂ_[2]}
    (h : M.E = ∏ j, (Polynomial.X - Polynomial.C (δ j))) : M.atVar t = cuts t δ := by
  simp only [RelD.MonicBase.atVar,h,map_prod,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
    cuts,line,algebraMap_eq]

end BaseD

end ChowlaAndTwinPrimeOverFqT.Pole

end
end

/- LiftBridge -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open Finset Dwork MvPolynomial Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {N : ℕ} {A I : Type} [Fintype I]

namespace BaseD

variable [Fintype A] {α : A → ℂ_[2]} {δ : Fin N → ℂ_[2]}

/-- With the same residue classes of poles, the two analytic coefficient
spaces carry equivalent differential and multiplication operators. -/
theorem comparison (t : I) (M : RelD.MonicBase N)
    (hα : ∀ a, ‖α a‖ ≤ 1) (hsep : ∀ a b, a ≠ b → ‖α a - α b‖ = 1)
    (hδ : ∀ i, ‖δ i‖ ≤ 1) (he : M.E = ∏ j, (Polynomial.X - Polynomial.C (δ j)))
    (h1 : ∀ i, ∃ a, ‖δ i - α a‖ < 1) (h2 : ∀ a, ∃ i, ‖δ i - α a‖ < 1) :
    Nonempty (Bridge (pp t α hα) (M.baseD t)) := by
  have hf : Near (cuts t α) (M.atVar t) := by
    rw [cuts_eq t he]
    apply near_cuts t hα hδ
    intro i
    obtain ⟨a,ha⟩ := h1 i
    exact ⟨a,by rwa [norm_sub_rev]⟩
  have hr : Near (M.atVar t) (cuts t α) := by
    rw [cuts_eq t he]
    exact near_cuts t hδ hα h2
  obtain ⟨e,_⟩ := bridge (ppModel t hα hsep) (M.localModel t) hf hr
  exact ⟨e⟩

variable {B : Type} {U : GD.Base I (Space A I)} {V : GD.Base I (Space B I)}
    {U₀ : GD.Base Unit (Space A Unit)} {V₀ : GD.Base Unit (Space B Unit)}

def Bridge.shift (L : Bridge U V) (R : Bridge U₀ V₀)
    (f : Space B Unit →ₗ[ℂ_[2]] Space B I) : Space A Unit →ₗ[ℂ_[2]] Space A I :=
  L.equiv.symm.toLinearMap.comp (f.comp R.equiv.toLinearMap)

omit [Fintype A] in
lemma Bridge.shift_regular (L : Bridge U V) (R : Bridge U₀ V₀)
    {f : Space B Unit →ₗ[ℂ_[2]] Space B I} (hf : Regular f) :
    Regular (L.shift R f) := L.reverse_regular.comp (hf.comp R.regular)

omit [Fintype A] in
lemma Bridge.shift_mul (L : Bridge U V) (R : Bridge U₀ V₀)
    {f : Space B Unit →ₗ[ℂ_[2]] Space B I} (t : I)
    (hf : ∀ x, f (V₀.mul (X ()) x) = V.mul (X t) (f x)) (x : Space A Unit) :
    L.shift R f (U₀.mul (X ()) x) = U.mul (X t) (L.shift R f x) := by
  apply L.equiv.injective
  change L.equiv (L.equiv.symm (f (R.equiv (U₀.mul (X ()) x)))) =
    L.equiv (U.mul (X t) (L.equiv.symm (f (R.equiv x))))
  rw [L.mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,R.mul,hf]

end BaseD

end ChowlaAndTwinPrimeOverFqT.Pole

end
end
