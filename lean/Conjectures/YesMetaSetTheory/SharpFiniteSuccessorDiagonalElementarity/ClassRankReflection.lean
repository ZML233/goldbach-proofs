import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassWitnessClosure
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # 有限带谓词公式反射到实际秩切片 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v

private theoremₛ finite_formula_image_l {A : Structure.{u}} {B : Structure.{v}}
    (j : A.Domain → B.Domain) (inj : Function.Injective j)
    (full : ∀ a y, B.mem y (j a) ↔ ∃ x, A.mem x a ∧ j x = y)
    {d} (f : Formula 1 d) (cf : f.FreeClosed)
    (witness : ∀ q ∈ lr_queries_l f cf, ∀ ρ : Env A q.1,
      (∃ y, q.2.denote (image_env_l j ρ) y) →
      ∃ x : A.Domain, q.2.denote (image_env_l j ρ) (j x))
    (ρ : Env A d) : Formula.satisfies ρ f ↔ Formula.satisfies (image_env_l j ρ) f := by
  revert cf witness ρ
  induction f <;> intro cf witness ρ <;> simp only [Definitional.Formula.FreeClosed] at cf
  case falsum | truth => rfl
  case mem s t => exact delta0_image_l j inj full (.mem s t) ρ
  case atom r hr ts => exact delta0_image_l j inj full (.atom r hr ts) ρ
  case neg f ih =>
    simp only [Formula.satisfies_neg_iff, ih cf witness ρ]
  case conj f g ih jh | disj f g ih jh | imp f g ih jh | iff f g ih jh =>
    have left := ih cf.1 (fun q hq => witness q (List.mem_append_left _ hq)) ρ
    have right := jh cf.2 (fun q hq => witness q (List.mem_append_right _ hq)) ρ
    simp only [Formula.satisfies_conj_iff, Formula.satisfies_disj_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, left, right]
  case existsE f ih =>
    let body : UnarySchema _ := ⟨closedₛ[cf] f⟩
    have collect := witness ⟨_, body⟩ (List.mem_cons_self ..) ρ
    have down (x : A.Domain) := ih cf
      (fun q hq => witness q (List.mem_cons_of_mem _ hq)) (ρ.push x)
    simp only [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨j x, by simpa only [image_env_push_l] using (down x).mp hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := collect ⟨y, (UnarySchema.read_open f cf _ y).mpr hy⟩
      refine ⟨x, (down x).mpr ?_⟩
      rw [image_env_push_l]
      exact (UnarySchema.read_open f cf _ (j x)).mp hx
  case forallE f ih =>
    let body : UnarySchema _ := ⟨closedₛ[cf] f⟩
    have collect := witness ⟨_, body.neg⟩ (List.mem_cons_self ..) ρ
    have read (y : B.Domain) : body.neg.denote (image_env_l j ρ) y ↔
        ¬ Formula.satisfies ((image_env_l j ρ).push y) f :=
      (UnarySchema.denote_neg body (image_env_l j ρ) y).trans
        (not_congr (UnarySchema.read_open f cf (image_env_l j ρ) y))
    have down (x : A.Domain) := ih cf
      (fun q hq => witness q (List.mem_cons_of_mem _ hq)) (ρ.push x)
    simp only [Formula.satisfies_forall_iff]
    constructor
    · intro all y
      apply Classical.byContradiction
      intro hy
      obtain ⟨x, hx⟩ := collect ⟨y, (read y).mpr hy⟩
      exact (read (j x)).mp hx (by simpa only [image_env_push_l] using (down x).mp (all x))
    · intro all x
      apply (down x).mpr
      rw [image_env_push_l]
      exact all (j x)

variable {M : Structure.{u}} (Z : M.Models ZF)
variable {k : Nat} (P : UnarySchema k) (π : Env M k)

/-- 谓词迹的实际集合码与全类相容。子公式见证闭性使两侧真值双向对应。 -/
theoremₛ lp_predicate_slice_formula_l {U T c R : ((lp_model_l Z P π)).Domain}
    (spec : Spred_d ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) c U T R) (transitive : ((lp_model_l Z P π)).TransitiveSet U)
    (marked : ∀ x : ((lp_model_l Z P π)).Domain, ((lp_model_l Z P π)).mem x T ↔ ((lp_model_l Z P π)).mem x U ∧ P.denote π x.val)
    {d} (f : Formula 1 d) (cf : f.FreeClosed)
    (witness : ∀ q ∈ lr_queries_l f cf, ∀ η : Env ((lp_predicate_structure_l Z P π)) q.1,
      (∀ i, ((lp_model_l Z P π)).mem (η.bound i) U) → (∃ y, q.2.denote η y) →
      ∃ x : ((lp_predicate_structure_l Z P π)).Domain, ((lp_model_l Z P π)).mem x U ∧ q.2.denote η x)
    (η : Env (smdl_structure_l ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) (R := R) spec.1.2.1) d) :
    Formula.satisfies η f ↔
      Formula.satisfies (image_env_l (N := (lp_predicate_structure_l Z P π)) Subtype.val η) f := by
  let C := smdl_structure_l ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) (R := R) spec.1.2.1
  let j : C.Domain → ((lp_predicate_structure_l Z P π)).Domain := Subtype.val
  have step (a b : C.Domain) : C.mem a b ↔ ((lp_predicate_structure_l Z P π)).mem (j a) (j b) := by
    change ((lp_model_l Z P π)).PairMember ((kp_pair_l (ZF.modelsKP (lp_model_zf_l Z (φ := P) (ρ := π))))) a.val b.val R ↔
      M.mem a.val.val b.val.val ∨ a.val.val = b.val.val ∧ P.denote π a.val.val
    refine (spec.2.2 a.val b.val).trans ?_
    constructor
    · rintro ⟨_, _, hab⟩
      rcases hab with h | ⟨eq, hT⟩
      · exact Or.inl h
      · exact Or.inr ⟨congrArg (fun x : ((lp_model_l Z P π)).Domain => x.val) eq, ((marked a.val).mp hT).2⟩
    · intro hab
      refine ⟨a.property, b.property, ?_⟩
      rcases hab with h | ⟨eq, hP⟩
      · exact Or.inl h
      · have eq' : a.val = b.val := Subtype.ext eq
        exact Or.inr ⟨eq', (marked a.val).mpr ⟨a.property, hP⟩⟩
  have inj : Function.Injective j := fun _ _ eq => Subtype.ext eq
  have full (a : C.Domain) (b : ((lp_predicate_structure_l Z P π)).Domain) :
      ((lp_predicate_structure_l Z P π)).mem b (j a) ↔ ∃ x, C.mem x a ∧ j x = b := by
    constructor
    · intro hb
      have bU : ((lp_model_l Z P π)).mem b U := by
        change M.mem b.val a.val.val ∨ b.val = a.val.val ∧ P.denote π b.val at hb
        rcases hb with h | ⟨eq, _⟩
        · exact transitive a.val a.property b h
        · have eq' : b = a.val := Subtype.ext eq
          exact eq'.symm ▸ a.property
      let x : C.Domain := ⟨b, bU⟩
      exact ⟨x, (step x a).mpr hb, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact (step x a).mp h
  change Formula.satisfies η f ↔ Formula.satisfies (image_env_l j η) f
  refine finite_formula_image_l j inj full f cf ?_ η
  intro q hq ρ ex
  obtain ⟨x, xU, hx⟩ := witness q hq (image_env_l j ρ) (fun i => (ρ.bound i).property) ex
  exact ⟨⟨x, xU⟩, hx⟩

end YesMetaZFC.SetTheory.InnerModel
