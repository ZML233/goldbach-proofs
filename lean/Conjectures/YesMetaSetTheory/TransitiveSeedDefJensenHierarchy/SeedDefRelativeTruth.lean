import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefClass
import YesMetaZFC.Model.SetTheory.LevyReflection.Parameters

/-! # 在背景语言中读取传递种子 Def 并类的真值 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω S : M.Domain} (hw : M.IsOmega ω) (hS : M.TransitiveSet S)

private theorem jrdef_atomic_l {n d : Nat} (f : Formula 1 n) (cf : f.FreeClosed)
    (delta : f.IsDelta0) (v : Fin n → Term d) (cv : ∀ i, (v i).freeSupport = []) :
    ∃ q : Formula 1 d, q.FreeClosed ∧ ∀ (η : Env M d) (ρ : Env ((jrdef_model_l Z hw hS)) n),
      (∀ i, (v i).eval η = (ρ.bound i).val) → (Formula.satisfies η q ↔ Formula.satisfies ρ f) := by
  refine ⟨f.bind v, (Definitional.Formula.freeClosed_bind_iff_of_closed v cv _).mpr cf, ?_⟩
  intro η ρ coords
  rw [Formula.satisfies_bind]
  have image := delta0_image_l (M := (jrdef_model_l Z hw hS)) (N := M) Subtype.val
    (fun _ _ eq => Subtype.ext eq) (jrdef_model_full_l Z hw hS) delta ρ
  exact (lr_env_congr_l f cf _ (image_env_l (N := M) Subtype.val ρ) coords).trans image.symm

/-- 将 Def 并类中的任意原语言公式改写成背景公式，量词限制到实际 Def 层所生成的类。 -/
theoremₛ jrdef_relative_l {n d : Nat} (f : Formula 1 n) (cf : f.FreeClosed)
    (w s : Term d) (v : Fin n → Term d)
    (cw : w.freeSupport = []) (cs : s.freeSupport = []) (cv : ∀ i, (v i).freeSupport = []) :
    ∃ q : Formula 1 d, q.FreeClosed ∧ ∀ (η : Env M d) (ρ : Env ((jrdef_model_l Z hw hS)) n),
      w.eval η = ω → s.eval η = S → (∀ i, (v i).eval η = (ρ.bound i).val) →
        (Formula.satisfies η q ↔ Formula.satisfies ρ f) := by
  induction f generalizing d with
  | falsum => exact ⟨.falsum, trivial, fun _ _ _ _ _ => Iff.rfl⟩
  | truth => exact ⟨.truth, trivial, fun _ _ _ _ _ => Iff.rfl⟩
  | mem a b =>
    obtain ⟨q, cq, read⟩ := jrdef_atomic_l Z hw hS _ cf (.mem ..) v cv
    exact ⟨q, cq, fun η ρ _ _ => read η ρ⟩
  | atom a ha ts =>
    obtain ⟨q, cq, read⟩ := jrdef_atomic_l Z hw hS _ cf (.atom ..) v cv
    exact ⟨q, cq, fun η ρ _ _ => read η ρ⟩
  | neg f ih =>
    obtain ⟨q, cq, read⟩ := ih cf w s v cw cs cv
    exact ⟨.neg q, cq, fun η ρ hw' hs' hv => not_congr (read η ρ hw' hs' hv)⟩
  | conj f g ih jh | disj f g ih jh | imp f g ih jh | iff f g ih jh =>
    obtain ⟨p, cp, read⟩ := ih cf.1 w s v cw cs cv
    obtain ⟨q, cq, test⟩ := jh cf.2 w s v cw cs cv
    first
    | exact ⟨.conj p q, ⟨cp, cq⟩, fun η ρ hw' hs' hv => and_congr (read η ρ hw' hs' hv) (test η ρ hw' hs' hv)⟩
    | exact ⟨.disj p q, ⟨cp, cq⟩, fun η ρ hw' hs' hv => or_congr (read η ρ hw' hs' hv) (test η ρ hw' hs' hv)⟩
    | exact ⟨.imp p q, ⟨cp, cq⟩, fun η ρ hw' hs' hv => imp_congr (read η ρ hw' hs' hv) (test η ρ hw' hs' hv)⟩
    | exact ⟨.iff p q, ⟨cp, cq⟩, fun η ρ hw' hs' hv => iff_congr (read η ρ hw' hs' hv) (test η ρ hw' hs' hv)⟩
  | existsE f ih | forallE f ih =>
    let v' : Fin (_ + 1) → Term (d + 1) := Fin.cases .newest (fun i => (v i).weaken)
    have cw' := (Definitional.Term.freeSupport_weaken _).trans cw
    have cs' := (Definitional.Term.freeSupport_weaken _).trans cs
    have cv' : ∀ i, (v' i).freeSupport = [] :=
      Fin.cases rfl (fun i => (Definitional.Term.freeSupport_weaken _).trans (cv i))
    obtain ⟨q, cq, read⟩ := ih cf w.weaken s.weaken v' cw' cs' cv'
    let g := jrdef_member_m w.weaken s.weaken .newest
    have cg := jrdef_member_m_freeClosed w.weaken s.weaken .newest cw' cs' rfl
    have guard (η : Env M d) (hw' : w.eval η = ω) (hs' : s.eval η = S) (x : M.Domain) :
        Formula.satisfies (η.push x) g ↔ Jrdef_member_d ((kp_pair_l (ZF.modelsKP Z))) ω S x := by
      simp only [g, jrdef_member_sat_l Z, Definitional.Term.eval_weaken,
        Definitional.Term.eval_newest, hw', hs']
    have step (η : Env M d) (ρ : Env ((jrdef_model_l Z hw hS)) _) (hw' : w.eval η = ω) (hs' : s.eval η = S)
        (hv : ∀ i, (v i).eval η = (ρ.bound i).val) (x : ((jrdef_model_l Z hw hS)).Domain) :=
      read (η.push x.val) (ρ.push x)
        ((Definitional.Term.eval_weaken η x.val w).trans hw')
        ((Definitional.Term.eval_weaken η x.val s).trans hs')
        (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken η x.val (v i)).trans (hv i)))
    first
    | refine ⟨.existsE (.conj g q), ⟨cg, cq⟩, fun η ρ hw' hs' hv => ?_⟩
      simp only [Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, guard η hw' hs']
      exact ⟨fun ⟨x, h, test⟩ => ⟨⟨x, h⟩, (step η ρ hw' hs' hv ⟨x, h⟩).mp test⟩,
        fun ⟨x, test⟩ => ⟨x.val, x.property, (step η ρ hw' hs' hv x).mpr test⟩⟩
    | refine ⟨.forallE (.imp g q), ⟨cg, cq⟩, fun η ρ hw' hs' hv => ?_⟩
      simp only [Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, guard η hw' hs']
      exact ⟨fun all x => (step η ρ hw' hs' hv x).mp (all x.val x.property),
        fun all x hx => (step η ρ hw' hs' hv ⟨x, hx⟩).mpr (all ⟨x, hx⟩)⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
