import YesMetaZFC.Model.SetTheory.EM.BlueprintAtoms
import Conjectures.YesMetaSetTheory.SharpRelativeEmBlueprintTermShift.RelativeEMBlueprint

theorem Conjectures.YesMetaSetTheory.SharpRelativeEmBlueprintTermShift :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {ω κ c X R B a H J D C Q S P T A F θ U : M.Domain},
  M.IsOmega ω →
    M.IsOrdinal κ →
      M.IsOrdinal θ →
        YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R →
          YesMetaZFC.SetTheory.Internal.Mc_family_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) ω κ c X B a C Q S P T J A F →
            YesMetaZFC.SetTheory.Internal.Bp_set_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω c X B a H J D →
              YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω c X B a H →
                M.MemberSubset κ X →
                  ∀ (hBX : M.MemberSubset B X),
                    M.MemberSubset H κ →
                      ∀ {nx : Nonempty { x // M.mem x X }} (ha : M.mem a X),
                        YesMetaZFC.SetTheory.Extensional (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx) →
                          ∀ (g : { i // M.mem i θ } → (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Domain),
                            (∀ (i : { i // M.mem i θ }), M.mem (g i).val H) →
                              (∀ (i j : { i // M.mem i θ }), M.mem i.val j.val → M.mem (g i).val (g j).val) →
                                ∀ (h : { i // M.mem i θ } → { i // M.mem i θ }),
                                  (∀ (i j : { i // M.mem i θ }), M.mem i.val j.val → M.mem (h i).val (h j).val) →
                                    let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z);
                                    let N := YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx;
                                    let named : N.Domain := ⟨a, ha⟩;
                                    let base (b : { b // M.mem b B }) : N.Domain := ⟨b.val, hBX b.val b.property⟩;
                                    let Term := YesMetaZFC.SetTheory.Internal.Bp_term_m I ω B θ U;
                                    (∀ (x : N.Domain), ∃ (t : Term), YesMetaZFC.SetTheory.Internal.St_term_native_d I (Sum.elim base g) named t x) →
                                      ∃ (f : N.Domain → N.Domain),
                                        YesMetaZFC.SetTheory.Pe_d f ∧
                                          (∀ (t : Term) {x y : N.Domain},
                                              YesMetaZFC.SetTheory.Internal.St_term_native_d I (Sum.elim base g) named t x → YesMetaZFC.SetTheory.Internal.St_term_native_d I (Sum.elim base (g ∘ h)) named t y → f x = y) ∧
                                            (∀ (b : { b // M.mem b B }), f (base b) = base b) ∧ ∀ (i : { i // M.mem i θ }), f (g i) = g (h i) := by
  exact @YesMetaZFC.SetTheory.InnerModel.sharp_relative_em_blueprint_shift_l
