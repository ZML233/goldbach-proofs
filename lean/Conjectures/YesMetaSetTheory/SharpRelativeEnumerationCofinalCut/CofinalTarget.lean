import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel

/-! # 集合谓词的 Jensen 并类沿背景嵌入的搬运

在背景初等嵌入下，把量词限制到真正的相对 Jensen 并类。目标
以成员满嵌入回到原背景时，序数共尾性给出并类中的全部原像。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private noncomputable def sharp_ja_relative_m :
    {n d : Nat} → Formula 1 n → Term d → (Fin n → Term d) → Formula 1 d
  | _, _, .falsum, _, _ => .falsum
  | _, _, .truth, _, _ => .truth
  | _, _, .mem s t, _, w => (.mem s t : Formula 1 _).bind w
  | _, _, .atom r hr ts, _, w => (.atom r hr ts : Formula 1 _).bind w
  | _, _, .neg p, a, w => .neg (sharp_ja_relative_m p a w)
  | _, _, .conj p q, a, w => .conj (sharp_ja_relative_m p a w) (sharp_ja_relative_m q a w)
  | _, _, .disj p q, a, w => .disj (sharp_ja_relative_m p a w) (sharp_ja_relative_m q a w)
  | _, _, .imp p q, a, w => .imp (sharp_ja_relative_m p a w) (sharp_ja_relative_m q a w)
  | _, _, .iff p q, a, w => .iff (sharp_ja_relative_m p a w) (sharp_ja_relative_m q a w)
  | _, _, .existsE p, a, w => .existsE
      (.conj (ja_member_m a.weaken .newest)
        (sharp_ja_relative_m p a.weaken (Fin.cases .newest (fun i => (w i).weaken))))
  | _, _, .forallE p, a, w => .forallE
      (.imp (ja_member_m a.weaken .newest)
        (sharp_ja_relative_m p a.weaken (Fin.cases .newest (fun i => (w i).weaken))))

private theorem sharp_ja_relative_closed_l {n d} (p : Formula 1 n) (closed : p.FreeClosed)
    (a : Term d) (w : Fin n → Term d)
    (ca : a.freeSupport = []) (cw : ∀ i, (w i).freeSupport = []) :
    (sharp_ja_relative_m p a w).FreeClosed := by
  induction p generalizing d with
  | falsum | truth => trivial
  | mem s t =>
    exact (Definitional.Formula.freeClosed_bind_iff_of_closed w cw (.mem s t)).mpr closed
  | atom r hr ts =>
    exact (Definitional.Formula.freeClosed_bind_iff_of_closed w cw (.atom r hr ts)).mpr closed
  | neg p ih => exact ih closed a w ca cw
  | conj p q ih jh | disj p q ih jh | imp p q ih jh | iff p q ih jh =>
    exact ⟨ih closed.1 a w ca cw, jh closed.2 a w ca cw⟩
  | existsE p ih | forallE p ih =>
    have cparam := (Definitional.Term.freeSupport_weaken a).trans ca
    exact ⟨ja_member_m_freeClosed _ _ cparam rfl,
      ih closed a.weaken _ cparam
        (Fin.cases rfl (fun i => (Definitional.Term.freeSupport_weaken (w i)).trans (cw i)))⟩

private theorem sharp_ja_atomic_l (Z : M.Models ZF) (A : M.Domain)
    {n d} (p : Formula 1 n) (cp : p.FreeClosed) (dp : p.IsDelta0)
    (w : Fin n → Term d) (ρ : Env M d) (η : Env (ja_model_l Z A) n)
    (hw : ∀ i, (w i).eval ρ = (η.bound i).val) :
    Formula.satisfies ρ (p.bind w) ↔ Formula.satisfies η p := by
  let e : (ja_model_l Z A).Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ same => Subtype.ext same
  rw [Formula.satisfies_bind]
  exact (lr_env_congr_l p cp _ (image_env_l e η) hw).trans
    (delta0_image_l e inj (ja_full_l Z A) dp η).symm

private theorem sharp_ja_relative_sat_l (Z : M.Models ZF) (A : M.Domain)
    {n d} (p : Formula 1 n) (closed : p.FreeClosed)
    (a : Term d) (w : Fin n → Term d) (ρ : Env M d) (η : Env (ja_model_l Z A) n)
    (ha : a.eval ρ = A) (hw : ∀ i, (w i).eval ρ = (η.bound i).val) :
    Formula.satisfies ρ (sharp_ja_relative_m p a w) ↔ Formula.satisfies η p := by
  induction p generalizing d with
  | falsum | truth => rfl
  | mem s t => exact sharp_ja_atomic_l Z A (.mem s t) closed (.mem ..) w ρ η hw
  | atom r hr ts => exact sharp_ja_atomic_l Z A (.atom r hr ts) closed (.atom ..) w ρ η hw
  | neg p ih => exact not_congr (ih closed a w ρ η ha hw)
  | conj p q ih jh =>
    exact and_congr (ih closed.1 a w ρ η ha hw) (jh closed.2 a w ρ η ha hw)
  | disj p q ih jh =>
    exact or_congr (ih closed.1 a w ρ η ha hw) (jh closed.2 a w ρ η ha hw)
  | imp p q ih jh =>
    exact imp_congr (ih closed.1 a w ρ η ha hw) (jh closed.2 a w ρ η ha hw)
  | iff p q ih jh =>
    exact iff_congr (ih closed.1 a w ρ η ha hw) (jh closed.2 a w ρ η ha hw)
  | existsE p ih | forallE p ih =>
    have guard (x : M.Domain) :
        Formula.satisfies (ρ.push x) (ja_member_m a.weaken .newest) ↔ Ja_member_d A x := by
      simpa only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest, ha] using
        ja_member_sat_l (ZF.modelsKP Z) (ρ.push x) a.weaken .newest
    have step (x : (ja_model_l Z A).Domain) :=
      ih closed a.weaken (Fin.cases .newest (fun i => (w i).weaken))
        (ρ.push x.val) (η.push x) ((Definitional.Term.eval_weaken ρ x.val a).trans ha)
        (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken ρ x.val (w i)).trans (hw i)))
    first
    | simp only [sharp_ja_relative_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, guard]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (step ⟨x, hx⟩).mp h⟩,
        fun ⟨x, h⟩ => ⟨x.val, x.property, (step x).mpr h⟩⟩
    | simp only [sharp_ja_relative_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, guard]
      exact ⟨fun all x => (step x).mp (all x.val x.property),
        fun all x hx => (step ⟨x, hx⟩).mpr (all ⟨x, hx⟩)⟩

private theorem sharp_ja_member_image_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (A x : M.Domain) :
    Ja_member_d A x ↔ Ja_member_d (f A) (f x) := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => A), fun _ => A⟩
  let p : Formula 1 2 := ja_member_m (.bound 1) .newest
  have cp : p.FreeClosed := ja_member_m_freeClosed _ _ rfl rfl
  have source : Formula.satisfies ρ p ↔ Ja_member_d A x :=
    ja_member_sat_l (ZF.modelsKP Z) ρ (.bound 1) .newest
  have target : Formula.satisfies (image_env_l f ρ) p ↔ Ja_member_d (f A) (f x) :=
    ja_member_sat_l (ZF.modelsKP W) (image_env_l f ρ) (.bound 1) .newest
  exact source.symm.trans ((elem p cp ρ).trans target)

/-- 背景初等嵌入限制为两个相对 Jensen 并类之间的初等嵌入。 -/
theorem sharp_ja_elementary_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (A : M.Domain) :
    ∃ j : (ja_model_l Z A).Domain → (ja_model_l W (f A)).Domain,
      Pe_d j ∧ ∀ x, (j x).val = f x.val := by
  let L := ja_model_l Z A
  let j (x : L.Domain) : (ja_model_l W (f A)).Domain :=
    ⟨f x.val, (sharp_ja_member_image_l Z W f elem A x.val).mp x.property⟩
  refine ⟨j, ?_, fun _ => rfl⟩
  intro n p cp ρ
  let a : Term (n + 1) := .newest
  let w (i : Fin n) : Term (n + 1) := .bound i.succ
  let τ : Env M (n + 1) := (image_env_l (M := L) (N := M) Subtype.val ρ).push A
  have source := sharp_ja_relative_sat_l Z A p cp a w τ ρ rfl (fun _ => rfl)
  have target := sharp_ja_relative_sat_l W (f A) p cp a w (image_env_l f τ)
    (image_env_l j ρ) rfl (fun _ => rfl)
  exact source.symm.trans ((elem (sharp_ja_relative_m p a w)
    (sharp_ja_relative_closed_l p cp a w rfl (fun _ => rfl)) τ).trans target)

/-- 成员满且序数共尾的嵌入在相对并类上满射，目标仍用原谓词的像。 -/
theorem sharp_ja_cofinal_inclusion_l (Z : M.Models ZF) (W : N.Models ZF)
    (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ b, M.mem a (i b))
    {A : N.Domain} {B : M.Domain} (name : i A = B) :
    ∃ k : (ja_model_l W A).Domain → (ja_model_l Z B).Domain,
      Pe_d k ∧ Function.Surjective k ∧ ∀ x, (k x).val = i x.val := by
  subst B
  let L := ja_model_l W A
  let J := ja_model_l Z (i A)
  have ordinal {a : N.Domain} : N.IsOrdinal a ↔ M.IsOrdinal (i a) :=
    KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) i inj full
  have image {x : N.Domain} (hx : Ja_member_d A x) : Ja_member_d (i A) (i x) := by
    obtain ⟨a, X, oa, level, hX⟩ := hx
    exact ⟨i a, i X, ordinal.mp oa, Ja_value_d.image_l i inj full level,
      (KP.kp_mem_image_l i inj full).mpr hX⟩
  let k (x : L.Domain) : J.Domain := ⟨i x.val, image x.property⟩
  have onto : Function.Surjective k := by
    intro x
    obtain ⟨a, X, oa, level, hx⟩ := x.property
    obtain ⟨b, ab⟩ := cofinal a oa
    obtain ⟨t, _, eq⟩ := (full b a).mp ab
    subst a
    have ot := ordinal.mpr oa
    obtain ⟨Y, lev⟩ := ja_value_exists_l (ZF.models_kpi_l W) A t
    have eqX : i Y = X :=
      ja_value_unique_l (ZF.models_kpi_l Z) (Ja_value_d.image_l i inj full lev) level
    obtain ⟨y, hy, iy⟩ := (full Y x.val).mp (eqX.symm ▸ hx)
    exact ⟨⟨y, t, Y, ot, lev, hy⟩, Subtype.ext iy⟩
  have mem (x y : L.Domain) : L.mem x y ↔ J.mem (k x) (k y) :=
    (KP.kp_mem_image_l i inj full).symm
  have ek : Pe_d k := by
    intro n p _ ρ
    exact formula_image_l k onto mem p ρ
  exact ⟨k, ek, onto, fun _ => rfl⟩

end YesMetaZFC.SetTheory.InnerModel
