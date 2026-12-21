import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowQuery
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaTruth

/-! # Sentences in the original pure formula real -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A closed sentence has the same interpretation at every assignment to its
    recorded slots. For the implication from a positive bit, the identity on
    the recorded length gives a legal increasing tuple of ordinal names. -/
private theoremₛ sharp_source_sentence_truth_l
    {ω c X R H real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H real) (hw : M.IsOmega ω)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (names : M.MemberSubset H X)
    (cover : M.MemberSubset ω H) (φ : Formula 0 0) (closed : φ.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1) 0) :
    Sharp_formula_truth_d Z ω real φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ := by
  have query {a l F r n s : M.Domain} {v : Fin 0 → M.Domain}
      (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (compile : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F r v φ)
      (nw : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n) (hs : Fn0_d n H s) :
      Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω X R a s ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ := by
    have sX := fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l names)
    obtain ⟨u⟩ := (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1).nonempty
    exact compile.finite_query_l Z hw model ha nw bound sX u ρ (fun i => i.elim0)
  constructor
  · rintro ⟨bit, a, l, F, r, n, q, v, mem, ha, _, compile, nw, bound, num, pair, _⟩
    obtain_dep ⟨s, idFn, idEntry⟩ := fn0_identity_l (ZF.modelsKP Z) n
    have ord := hw.members_areOrdinals (ZF.modelsKP Z) n nw
    have nH : M.MemberSubset n H := fun i hi => cover i (hw.transitive (ZF.modelsKP Z) n nw i hi)
    have hs := idFn.mono_target_l nH
    have fs := fn0_function_l (ZF.modelsKP Z) hs
    have inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n := by
      refine ⟨⟨⟨ord, fs.1, fs.2.1⟩, ?_⟩, ?_⟩
      · intro i hi x ix
        exact ((idEntry i x).mp ix).2 ▸ ord.mem hi
      · intro i _ j _ ij x y ix jy
        rw [← ((idEntry i x).mp ix).2, ← ((idEntry j y).mp jy).2]
        exact ij
    obtain_dep ⟨a', n', l', F', r', q', _, num', pair', _, _, all⟩ := ((code bit).mp mem).2
    obtain ⟨eqQ, eqN⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z pair pair'
    subst q'
    subst n'
    have eqA := sc_num_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw num num'
    subst a'
    exact (query ha compile nw bound hs).mp (all s hs inc)
  · intro truth
    obtain_dep ⟨a, l, F, r, v, ha, nums, compile⟩ := source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hw φ closed
    obtain_dep ⟨w, hw'⟩ := num_exists_l (ZF.modelsKP Z) 0
    have ww := num_mem_l Z.1 hw hw'
    obtain_dep ⟨n, nw, bound, wn, _⟩ := sbound_above_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha.2.1 ww ww
    obtain_dep ⟨q, hq⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha
    have ow := hw.isOrdinal (ZF.modelsKP Z)
    have qw := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw hq
    obtain_dep ⟨bit, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem qw) (ow.mem nw)
    have fit (w' : M.Domain) (hw'' : Num_d 0 w') : M.MemberSubset w' n :=
      fun i hi => (ow.mem nw).transitive w wn i ((num_unique_l Z.1 hw'' hw') ▸ hi)
    have mem : M.mem bit real :=
      (code bit).mpr ⟨oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw qw nw pair,
        a, n, l, F, r, q, nw, hq, pair, ha, bound,
        fun s hs _ => (query (s := s) ha compile nw bound hs).mpr truth⟩
    exact ⟨bit, a, l, F, r, n, q, v, mem, ha, nums, compile, nw, bound, hq, pair, fit⟩

/-- Read a closed sentence of the original term model through its coded
    presentation. The bit retains its own compiled program and length. -/
theoremₛ Sharp_pure_real_d.sentence_truth_l
    {N : Structure.{u}} {ω c X R H real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H real) (hw : M.IsOmega ω)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (names : M.MemberSubset H X) (cover : M.MemberSubset ω H)
    (repr : N.Domain → {x // M.mem x X}) (onto : Function.Surjective repr)
    (mem : ∀ x y, N.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R)
    (φ : Formula 0 0) (closed : φ.FreeClosed) (ρ : Env N 0) :
    Sharp_formula_truth_d Z ω real φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ := by
  let P := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.2.1
  let τ : Env P 0 := image_env_l (N := P) repr ρ
  have preserv : (Definitional.Semantics.satisfies Semantics.interpretation) ρ φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) τ φ :=
    (pure_raise_sat_l φ ρ).symm.trans
      ((formula_image_l (N := P) repr onto mem (pure_raise_m φ) ρ).trans (pure_raise_sat_l φ τ))
  exact (sharp_source_sentence_truth_l Z code hw model names cover φ closed τ).trans preserv.symm

end YesMetaZFC.SetTheory.InnerModel
