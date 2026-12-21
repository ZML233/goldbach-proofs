import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateDefSuccessor

/-! # 带谓词 Def 后继的传递性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 传递载体包含在后继中，后继仍然传递，并以载体和谓词迹为元素。
    原隶属由编码中的正向边和反向边的否定读出。 -/
theoremₛ jpdef_transitive_l {ω U T D : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet U)
    (marked : M.MemberSubset T U) (step : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D) :
    M.MemberSubset U D ∧ M.TransitiveSet D ∧ M.mem U D ∧ M.mem T D := by
  have transOf (sub : M.MemberSubset U D) : M.TransitiveSet D :=
    fun y hy x hx => sub x (((step y).mp hy).1 x hx)
  by_cases ne : ∃ x, M.mem x U
  · let K := ZF.modelsKP Z
    obtain_dep ⟨c, R, spec⟩ := spred_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z ne marked
    obtain ⟨u, hu⟩ := ne
    let S := smdl_structure_l ((kp_pair_l (ZF.modelsKP Z))) (R := R) spec.1.2.1
    have asymm {x y : M.Domain} (xy : M.mem x y) (yx : M.mem y x) : False := by
      obtain ⟨p, hp⟩ := KP.exists_pair K x y
      have xp := (hp x).mpr (Or.inl rfl)
      have yp := (hp y).mpr (Or.inr rfl)
      obtain ⟨z, zp, minimal⟩ := KP.mem_minimal_exists_d K ⟨x, xp⟩
      rcases (hp z).mp zp with rfl | rfl
      · exact minimal y yp yx
      · exact minimal x xp xy
    have edge (x y : M.Domain) (hx : M.mem x U) (hy : M.mem y U) :
        M.PairMember ((kp_pair_l (ZF.modelsKP Z))) x y R ∧ ¬ M.PairMember ((kp_pair_l (ZF.modelsKP Z))) y x R ↔ M.mem x y := by
      have fwd := (spred_read_l ((kp_pair_l (ZF.modelsKP Z))) K spec x y).2
      have rev := (spred_read_l ((kp_pair_l (ZF.modelsKP Z))) K spec y x).2
      constructor
      · rintro ⟨xy, noRev⟩
        have diff : x ≠ y := by
          rintro rfl
          exact noRev xy
        exact (fwd.mp ⟨xy, diff⟩).2.2
      · intro xy
        have diff : x ≠ y := by
          rintro rfl
          exact KP.mem_irrefl_d K x xy
        exact ⟨(fwd.mpr ⟨hx, hy, xy⟩).1,
          fun yx => asymm xy (rev.mp ⟨yx, diff.symm⟩).2.2⟩
    have sub : M.MemberSubset U D := by
      intro y hy
      let f : Formula 1 2 :=
        .conj (.mem .newest (.bound 1)) (.neg (.mem (.bound 1) .newest))
      have closed : f.FreeClosed := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      let φ : UnarySchema 1 := ⟨closedₛ[closed] f⟩
      let η : Env S 1 := ⟨fun _ => ⟨y, hy⟩, fun _ => ⟨u, hu⟩⟩
      have read (x : S.Domain) : φ.denote η x ↔ M.mem x.val y := by
        refine (UnarySchema.read_open f closed η x).trans ?_
        simp only [f, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
          Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push]
        exact edge x.val y x.property hy
      exact jpdef_formula_mem_l Z hw tr step spec φ η (fun x =>
        ⟨fun hx => ⟨tr y hy x hx, (read ⟨x, tr y hy x hx⟩).mpr hx⟩,
          fun ⟨hx, test⟩ => (read ⟨x, hx⟩).mp test⟩)
    let η : Env S 0 := ⟨Fin.elim0, fun _ => ⟨u, hu⟩⟩
    have self : M.mem U D := by
      let f : Formula 1 1 := .truth
      have closed : f.FreeClosed := trivial
      let φ : UnarySchema 0 := ⟨closedₛ[closed] f⟩
      refine jpdef_formula_mem_l Z hw tr step spec φ η (fun x => ?_)
      refine ⟨fun hx => ⟨hx, (UnarySchema.read_open f closed η ⟨x, hx⟩).mpr ?_⟩,
        fun ⟨hx, _⟩ => hx⟩
      exact (Formula.satisfies_truth_iff (η.push ⟨x, hx⟩)).mpr trivial
    have trace : M.mem T D := by
      let f : Formula 1 1 := .mem .newest .newest
      have closed : f.FreeClosed := ⟨rfl, rfl⟩
      let φ : UnarySchema 0 := ⟨closedₛ[closed] f⟩
      have read (x : S.Domain) : φ.denote η x ↔ M.mem x.val T := by
        refine (UnarySchema.read_open f closed η x).trans ?_
        simp only [f, Formula.satisfies_mem_iff, Definitional.Term.eval_newest]
        exact (spred_read_l ((kp_pair_l (ZF.modelsKP Z))) K spec x.val x.val).1
      exact jpdef_formula_mem_l Z hw tr step spec φ η (fun x =>
        ⟨fun hx => ⟨marked x hx, (read ⟨x, marked x hx⟩).mpr hx⟩,
          fun ⟨hx, test⟩ => (read ⟨x, hx⟩).mp test⟩)
    exact ⟨sub, transOf sub, self, trace⟩
  · have empty (x : M.Domain) (hx : M.mem x U) : False := ne ⟨x, hx⟩
    have sub : M.MemberSubset U D := fun x hx => (empty x hx).elim
    exact ⟨sub, transOf sub, (step U).mpr ⟨fun _ hx => hx, Or.inl empty⟩,
      (step T).mpr ⟨marked, Or.inl fun x hx => empty x (marked x hx)⟩⟩

section Class
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

/-- 实际内部 Def 后继给出下一个传递载体，并保留前一载体和谓词迹。 -/
theoremₛ lp_predicate_def_transitive_l (U : ((lp_model_l Z P ρ)).Domain) (tr : ((lp_model_l Z P ρ)).TransitiveSet U) :
    ∃ (T ω D : ((lp_model_l Z P ρ)).Domain) (a X : M.Domain),
      (∀ x : ((lp_model_l Z P ρ)).Domain, ((lp_model_l Z P ρ)).mem x T ↔ ((lp_model_l Z P ρ)).mem x U ∧ P.denote ρ x.val) ∧
      ((lp_model_l Z P ρ)).IsOmega ω ∧ Jpdef_step_d (kp_pair_l (ZF.modelsKP ((lp_model_zf_l Z (φ := P) (ρ := ρ))))) ω U T D ∧
      ((lp_model_l Z P ρ)).MemberSubset U D ∧ ((lp_model_l Z P ρ)).TransitiveSet D ∧ ((lp_model_l Z P ρ)).mem U D ∧ ((lp_model_l Z P ρ)).mem T D ∧
      M.IsOrdinal a ∧ Jp_value_d P ρ a X ∧ M.mem D.val X := by
  obtain_dep ⟨T, ω, D, a, X, cut, hw, step, oa, lev, inside⟩ :=
    lp_predicate_def_successor_l Z P ρ U
  obtain ⟨sub, htr, hu, ht⟩ := jpdef_transitive_l ((lp_model_zf_l Z (φ := P) (ρ := ρ))) hw tr
    (fun x hx => ((cut x).mp hx).1) step
  exact ⟨T, ω, D, a, X, cut, hw, step, sub, htr, hu, ht, oa, lev, inside⟩

end Class
end YesMetaZFC.SetTheory.InnerModel
