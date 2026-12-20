import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefClass
import Conjectures.YesMetaSetTheory.PredicateDefJensenHierarchy.PredicateDefMemberSyntax
import YesMetaZFC.Model.SetTheory.LevyReflection.Parameters

/-! # 实际 Def 并类中公式的相对化

量词限制到实际 Def 并类。原子沿满成员嵌入求值，谓词参数及模型的 ω
在换入新变量时一起移位。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

noncomputable def jpdef_class_rel_m :
    {j d : Nat} → Formula 1 j → (Fin n → Term d) → Term d → (Fin j → Term d) → Formula 1 d
  | _, _, .falsum, _, _, _ => .falsum
  | _, _, .truth, _, _, _ => .truth
  | _, _, .mem s t, _, _, v => .mem (s.bind v) (t.bind v)
  | _, _, .atom r hr ts, _, _, v => .atom r hr (ts.bind v)
  | _, _, .neg f, p, W, v => .neg (jpdef_class_rel_m f p W v)
  | _, _, .conj f g, p, W, v => .conj (jpdef_class_rel_m f p W v) (jpdef_class_rel_m g p W v)
  | _, _, .disj f g, p, W, v => .disj (jpdef_class_rel_m f p W v) (jpdef_class_rel_m g p W v)
  | _, _, .imp f g, p, W, v => .imp (jpdef_class_rel_m f p W v) (jpdef_class_rel_m g p W v)
  | _, _, .iff f g, p, W, v => .iff (jpdef_class_rel_m f p W v) (jpdef_class_rel_m g p W v)
  | _, _, .existsE f, p, W, v =>
    .existsE (.conj (jpdef_member_m P (fun i => (p i).weaken) W.weaken .newest)
      (jpdef_class_rel_m f (fun i => (p i).weaken) W.weaken (Fin.cases .newest (fun i => (v i).weaken))))
  | _, _, .forallE f, p, W, v =>
    .forallE (.imp (jpdef_member_m P (fun i => (p i).weaken) W.weaken .newest)
      (jpdef_class_rel_m f (fun i => (p i).weaken) W.weaken (Fin.cases .newest (fun i => (v i).weaken))))

theoremₛ jpdef_class_rel_closed_l {j d} (f : Formula 1 j) (cf : f.FreeClosed)
    (p : Fin n → Term d) (W : Term d) (v : Fin j → Term d)
    (cp : ∀ i, (p i).freeSupport = []) (cW : W.freeSupport = []) (cv : ∀ i, (v i).freeSupport = []) :
    (jpdef_class_rel_m P f p W v).FreeClosed := by
  induction f generalizing d <;> simp only [Definitional.Formula.FreeClosed] at cf
  case falsum | truth => simp only [jpdef_class_rel_m, Definitional.Formula.FreeClosed]
  case mem s t =>
    exact ⟨(Definitional.Term.freeSupport_bind_of_closed v cv s).trans cf.1,
      (Definitional.Term.freeSupport_bind_of_closed v cv t).trans cf.2⟩
  case atom r hr ts =>
    exact (Definitional.TermVector.freeClosed_bind_iff_of_closed v cv ts).mpr cf
  case neg f ih => exact ih cf p W v cp cW cv
  case conj f g ih jh | disj f g ih jh | imp f g ih jh | iff f g ih jh =>
    exact ⟨ih cf.1 p W v cp cW cv, jh cf.2 p W v cp cW cv⟩
  case existsE f ih | forallE f ih =>
    have cp' (i : Fin n) : (p i).weaken.freeSupport = [] := by simpa using cp i
    have cW' : W.weaken.freeSupport = [] := by simpa using cW
    exact ⟨jpdef_member_m_freeClosed P _ _ _ cp' cW' rfl,
      ih cf _ _ _ cp' cW' (Fin.cases rfl (fun i => by simpa using cv i))⟩


theoremₛ jpdef_class_guard_l {d} (θ : Env M d) (p : Fin n → Term d) (W t : Term d)
    {ω : M.Domain} (hp : ∀ i, (p i).eval θ = ρ.bound i) (hW : W.eval θ = ω)
    (hf : θ.free = ρ.free) :
    Formula.satisfies θ (jpdef_member_m P p W t) ↔ Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω (t.eval θ) := by
  have same : (⟨fun i => (p i).eval θ, θ.free⟩ : Env M n) = ρ := by
    rw [Env.mk.injEq]
    exact ⟨funext hp, hf⟩
  rw [jpdef_member_sat_l Z, same, hW]

section Reduct
variable {ω : M.Domain} (hw : M.IsOmega ω)

private theoremₛ jpdef_class_bind_sat_l {j d} (f : Formula 1 j) (cf : f.FreeClosed)
    (df : f.IsDelta0) (η : Env ((jpdef_reduct_l Z P ρ hw)) j) (θ : Env M d) (v : Fin j → Term d)
    (hv : ∀ i, (v i).eval θ = (η.bound i).val) :
    Formula.satisfies θ (f.bind v) ↔ Formula.satisfies η f := by
  rw [Formula.satisfies_bind]
  exact (lr_env_congr_l f cf _ (image_env_l (N := M) Subtype.val η) hv).trans
    (jpdef_reduct_delta_l Z P ρ hw df η).symm

theoremₛ jpdef_class_rel_sat_l {j d} (f : Formula 1 j) (cf : f.FreeClosed)
    (η : Env ((jpdef_reduct_l Z P ρ hw)) j) (θ : Env M d) (p : Fin n → Term d) (W : Term d) (v : Fin j → Term d)
    (hp : ∀ i, (p i).eval θ = ρ.bound i) (hW : W.eval θ = ω) (hf : θ.free = ρ.free)
    (hv : ∀ i, (v i).eval θ = (η.bound i).val) :
    Formula.satisfies θ (jpdef_class_rel_m P f p W v) ↔ Formula.satisfies η f := by
  induction f generalizing d <;> simp only [Definitional.Formula.FreeClosed] at cf
  case falsum | truth => simp only [jpdef_class_rel_m, Formula.satisfies_falsum_iff, Formula.satisfies_truth_iff]
  case mem s t => exact jpdef_class_bind_sat_l Z P ρ hw (.mem s t) cf (.mem ..) η θ v hv
  case atom r hr ts => exact jpdef_class_bind_sat_l Z P ρ hw (.atom r hr ts) cf (.atom ..) η θ v hv
  case neg f ih =>
    simpa only [jpdef_class_rel_m, Formula.satisfies_neg_iff] using not_congr (ih cf η θ p W v hp hW hf hv)
  case conj f g ih jh | disj f g ih jh | imp f g ih jh | iff f g ih jh =>
    simp only [jpdef_class_rel_m, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, ih cf.1 η θ p W v hp hW hf hv, jh cf.2 η θ p W v hp hW hf hv]
  case existsE f ih | forallE f ih =>
    have hp' (x : M.Domain) (i : Fin n) : (p i).weaken.eval (θ.push x) = ρ.bound i :=
      (Definitional.Term.eval_weaken θ x (p i)).trans (hp i)
    have hW' (x : M.Domain) : W.weaken.eval (θ.push x) = ω :=
      (Definitional.Term.eval_weaken θ x W).trans hW
    have guard (x : M.Domain) := jpdef_class_guard_l Z P ρ (θ.push x) (fun i => (p i).weaken)
      W.weaken .newest (hp' x) (hW' x) hf
    have read (x : ((jpdef_reduct_l Z P ρ hw)).Domain) := ih cf (η.push x) (θ.push x.val) (fun i => (p i).weaken)
      W.weaken (Fin.cases .newest (fun i => (v i).weaken)) (hp' x.val) (hW' x.val) hf
      (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken θ x.val (v i)).trans (hv i)))
    first
    | simp only [jpdef_class_rel_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, guard]
      exact ⟨fun ⟨x, h, t⟩ => ⟨⟨x, h⟩, (read ⟨x, h⟩).mp t⟩,
        fun ⟨x, t⟩ => ⟨x.val, x.property, (read x).mpr t⟩⟩
    | simp only [jpdef_class_rel_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, guard]
      exact ⟨fun h x => (read x).mp (h x.val x.property),
        fun h x hx => (read ⟨x, hx⟩).mpr (h ⟨x, hx⟩)⟩

end Reduct
end YesMetaZFC.SetTheory.InnerModel
