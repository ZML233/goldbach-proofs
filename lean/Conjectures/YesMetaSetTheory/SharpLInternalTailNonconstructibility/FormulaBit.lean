import Conjectures.YesMetaSetTheory.SharpLInternalTailNonconstructibility.PureFormulaReal
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Internal.SeparationHull
import YesMetaZFC.SetTheory.Definitional.Project.PureLift

/-! # 外部闭公式在尾实数中的实际码位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

/-- 记录原程序、规范参数编号和有限赋值长度。码位与尾实数使用同一配对。 -/
def Sharp_formula_bit_d (I : 𝒞.Interpretation M) (ω : M.Domain) {d : Nat}
    (φ : Formula 0 d) (bit : M.Domain) : Prop :=
  ∃ a l F r n q, ∃ v : Fin d → M.Domain,
    Sformula_d I ω a l F r ∧ (∀ i, Num_d i.val (v i)) ∧ Scompile_d I ω l F r v φ ∧
      M.mem n ω ∧ Sbound_d I F n ∧ Sc_num_d I ω a q ∧ Oc_pair_d I q n bit

variable (Z : M.Models ZF)
variable {X : M.Domain} {hn : Nonempty {x // M.mem x X}}

/-- 编译原闭公式，延长同一递增枚举的前缀以覆盖程序全部坐标。
    规范参数在完整赋值上仍读取原枚举行，因此原实数的码位等价于源公式真值。 -/
theoremₛ Sharp_pure_real_d.compile_prefix_l {ω c R B u H D θ E : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (sub : M.MemberSubset H X) (uX : M.mem u X)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H) (cover : M.MemberSubset ω θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    {d : Nat} (φ : Formula 0 d) (closed : φ.FreeClosed) (ρ : Env ((rt_model_l X hn)) d)
    (read : ∀ (i : Fin d) j, Num_d i.val j → Rd_entry_d j (ρ.bound i).val E) :
    ∃ bit, M.mem bit ω ∧ Sharp_formula_bit_d (kp_pair_l (ZF.modelsKP Z)) ω φ bit ∧
      (M.mem bit D ↔ Definitional.Semantics.satisfies Semantics.interpretation ρ φ) := by
  obtain_dep ⟨a, l, F, r, v, program, num, compile⟩ := source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hw φ closed
  obtain_dep ⟨m, hm⟩ := num_exists_l (ZF.modelsKP Z) d
  have mw := num_mem_l Z.1 hw hm
  obtain_dep ⟨n, nw, bound, mn, _⟩ := sbound_above_l (kp_pair_l (ZF.modelsKP Z)) Z hw program.2.1 mw mw
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have nθ : M.MemberSubset n θ := fun i hi => cover i (ow.transitive n nw i hi)
  obtain_dep ⟨L, s, _, inside, cut, bij, increasing⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem nw) nθ en inc
  have sH := (fn0_of_function_l (ZF.modelsKP Z) bij.1.1).mono_target_l inside
  have sX := fn0_function_l (ZF.modelsKP Z) (sH.mono_target_l sub)
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sX uX
  have nwSub := ow.transitive n nw
  have self : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨sX.1.1, fun i x =>
    ⟨fun h => ⟨sX.input_mem_of_pairMember h, h⟩, And.right⟩⟩
  have agree := senv_fill_agree_l (kp_pair_l (ZF.modelsKP Z)) nwSub self fill
  obtainₛ A, hA := ⟪n ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ C, hC := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨q, hq⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw program
  have qw := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw hq
  obtain_dep ⟨bit, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem qw) (ow.mem nw)
  let τ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) d := ⟨ρ.bound, ρ.free⟩
  have params (i : Fin d) : Rd_entry_d (v i) (τ.bound i).val f := by
    have vi := (ow.mem nw).transitive m mn (v i) (num_lt_l Z.1 (num i) hm i.isLt)
    exact (fill.2 (v i) (τ.bound i).val).mpr ⟨nwSub (v i) vi,
      Or.inl ⟨vi, (cut.2 (v i) (τ.bound i).val).mpr ⟨vi, read i (v i) (num i)⟩⟩⟩
  have query := code.read_tuple_l Z hw source.1 sub uX ind program nw bound hq pair sH increasing
  have finite := sft_query_l Z (R := R) program nw bound hA ((hA s).mpr sX)
  have longer := ssat_spaces_l (kp_pair_l (ZF.modelsKP Z)) Z (R := R) program.2.1 bound hA hC (fun _ h => h) nwSub
    program.2.2 ((hA s).mpr sX) ((hC f).mpr ff) agree
  have actual := compile X R source.1.2.1 C hC f ((hC f).mpr ff) τ params
  exact ⟨bit, oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw qw nw pair,
    ⟨a, l, F, r, n, q, v, program, num, compile, nw, bound, hq, pair⟩,
    query.trans (finite.trans (longer.trans (actual.trans
      ((pure_raise_sat_l φ τ).symm.trans ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source hn (pure_raise_m φ) ρ).symm.trans
        (pure_raise_sat_l φ ρ))))))⟩

end YesMetaZFC.SetTheory.InnerModel
