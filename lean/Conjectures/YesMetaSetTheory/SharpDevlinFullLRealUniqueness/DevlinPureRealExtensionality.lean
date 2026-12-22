import YesMetaZFC.Model.SetTheory.EM.StandardDecode
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaTruth

/-! # Extensional comparison of pure formula reals -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The particular program and assignment length in a bit give the same closed
    formula for every pure realization. The first unused generator is the
    default value of the filled assignment. -/
private theoremₛ sharp_pure_real_bit_decode_l {ω bit a l F r n q : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n bit) :
    ∃ (d : Nat) (φ : Formula 0 d), φ.FreeClosed ∧
      ∀ {X c R B u H D θ E : M.Domain}, Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D →
        Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → M.TransitiveSet X → M.MemberSubset H X → M.mem u X →
        Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H → M.MemberSubset ω θ →
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H → M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ →
        (M.mem bit D ↔ Sharp_formula_truth_d Z ω D φ) := by
  classical
  have standard := (std_omega_acc_iff_l (ZF.modelsKP Z) hw).mp (wf.apply ω)
  obtain ⟨d, nd⟩ := standard n hn
  obtain ⟨_, nr⟩ := standard r (hw.transitive (ZF.modelsKP Z) l form.2.1.1 r form.2.2)
  let slot (i : M.Domain) : Term (d + 1) := if hi : M.mem i n then
    .bound (Classical.choose ((wt_num_members_l Z.1 nd i).mp hi)).castSucc
    else .bound (Fin.last d)
  have slotClosed i : (slot i).freeSupport = [] := by
    by_cases h : M.mem i n <;> simp [slot, h]
  obtain_dep ⟨φ, closed, decode⟩ := ssat_standard_l (kp_pair_l (ZF.modelsKP Z)) Z form.2.1 form.2.2 nr slot slotClosed
  refine ⟨d + 1, φ, closed, ?_⟩
  intro X c R B u H D θ E code source tr sub hu ind cover en inc
  have nω : M.MemberSubset n ω := hw.transitive (ZF.modelsKP Z) n hn
  obtain_dep ⟨_, s, _, inside, cut, bij, increasing⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.members_areOrdinals (ZF.modelsKP Z) n hn) (fun i hi => cover i (nω i hi)) en inc
  have hs := (fn0_of_function_l (ZF.modelsKP Z) bij.1.1).mono_target_l inside
  have sf := fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub)
  obtain_dep ⟨xs, xsGraph, xsX⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nd sf
  obtain_dep ⟨lastValue, lastH, lastRow⟩ := en.2.2 n (cover n hn)
  let nx : Nonempty {x // M.mem x X} := ⟨⟨u, hu⟩⟩
  let N := rt_model_l X nx
  let last : N.Domain := ⟨lastValue, sub _ lastH⟩
  let initialValues (i : Fin d) : N.Domain := ⟨xs i, xsX i⟩
  let ρ : Env N (d + 1) := St_env_m (fun _ => last) initialValues last
  let τ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) (d + 1) := ⟨ρ.bound, ρ.free⟩
  have initialSlot (i : Fin d) : ρ.bound i.castSucc = initialValues i :=
    Fin.lastCases_castSucc (motive := fun _ => N.Domain) ..
  have lastSlot : ρ.bound (Fin.last d) = last := Fin.lastCases_last (motive := fun _ => N.Domain) ..
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sf last.property
  have filled (i : M.Domain) (hi : M.mem i ω) : Rd_entry_d i ((slot i).eval τ).val f := by
    by_cases hin : M.mem i n
    · let j := Classical.choose ((wt_num_members_l Z.1 nd i).mp hin)
      have nj := Classical.choose_spec ((wt_num_members_l Z.1 nd i).mp hin)
      have value : ((slot i).eval τ).val = xs j := by
        simp only [slot, dite_eq_left hin]
        exact congrArg Subtype.val (initialSlot j)
      rw [value]
      exact (fill.2 i _).mpr ⟨hi, Or.inl ⟨hin, (xsGraph.entries i _).mpr ⟨j, nj, rfl⟩⟩⟩
    · have value : ((slot i).eval τ).val = lastValue := by
        simp only [slot, dite_eq_right hin]
        exact congrArg Subtype.val lastSlot
      rw [value]
      exact (fill.2 i _).mpr ⟨hi, Or.inr ⟨hin, rfl⟩⟩
  have rows (i : Fin (d + 1)) : ∀ j, Num_d i.val j → Rd_entry_d j (ρ.bound i).val E := by
    refine Fin.lastCases (motive := fun k => ∀ j, Num_d k.val j → Rd_entry_d j (ρ.bound k).val E)
      ?_ (fun k => ?_) i
    · intro j nj
      have eq : j = n := num_unique_l Z.1 nj nd
      rw [eq, lastSlot]
      exact lastRow
    · intro j nj
      rw [initialSlot k]
      exact ((cut.2 j (xs k)).mp ((xsGraph.entries j (xs k)).mpr ⟨k, nj, rfl⟩)).2
  have self : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨sf.1.1, fun i x =>
    ⟨fun ix => ⟨sf.input_mem_of_pairMember ix, ix⟩, And.right⟩⟩
  obtainₛ S, hS := ⟪n ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨A, V, _, hA, hV, _, _, _, _⟩ := smdl_table_l (kp_pair_l (ZF.modelsKP Z)) Z source.1 form
  have query := code.read_tuple_l Z hw source.1 sub hu ind form hn bound num pair hs increasing
  have finite := sft_query_l Z (R := R) form hn bound hS ((hS s).mpr sf)
  have longer := ssat_spaces_l (kp_pair_l (ZF.modelsKP Z)) Z (R := R) form.2.1 bound hS hA (fun _ h => h) nω form.2.2
    ((hS s).mpr sf) ((hA f).mpr ff) (senv_fill_agree_l (kp_pair_l (ZF.modelsKP Z)) nω self fill)
  have eval := decode source.1 (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) source.1 source.2 tr Z.1) hA hV τ f
    ((hA f).mpr ff) filled
  have atSource := (pure_raise_sat_l φ τ).symm.trans
    ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source nx (pure_raise_m φ) ρ).symm.trans (pure_raise_sat_l φ ρ))
  have decoded := code.formula_truth_l Z hw source sub hu ind cover en inc φ closed ρ rows
  exact query.trans (finite.trans (longer.trans (eval.trans (atSource.trans decoded.symm))))

/-- Agreement on every pure closed formula determines the original real sets.
    Test each actual member using the decoder of its own program and length. -/
theoremₛ sharp_pure_real_eq_of_formula_truth_l
    {ω X₀ X₁ c₀ c₁ R₀ R₁ B₀ B₁ u₀ u₁ H₀ H₁ D₀ D₁ θ₀ θ₁ E₀ E₁ : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (code₀ : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X₀ R₀ H₀ D₀)
    (code₁ : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X₁ R₁ H₁ D₁)
    (source₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ R₀) (source₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ X₁ R₁)
    (tr₀ : M.TransitiveSet X₀) (tr₁ : M.TransitiveSet X₁)
    (sub₀ : M.MemberSubset H₀ X₀) (sub₁ : M.MemberSubset H₁ X₁)
    (point₀ : M.mem u₀ X₀) (point₁ : M.mem u₁ X₁)
    (ind₀ : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X₀ B₀ u₀ H₀)
    (ind₁ : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ X₁ B₁ u₁ H₁)
    (cover₀ : M.MemberSubset ω θ₀) (cover₁ : M.MemberSubset ω θ₁)
    (en₀ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E₀ θ₀ H₀) (en₁ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E₁ θ₁ H₁)
    (inc₀ : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E₀ θ₀) (inc₁ : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E₁ θ₁)
    (truth : ∀ {d : Nat} (φ : Formula 0 d), φ.FreeClosed →
      (Sharp_formula_truth_d Z ω D₀ φ ↔ Sharp_formula_truth_d Z ω D₁ φ)) : D₀ = D₁ := by
  have bitEq {bit a l F r n q : M.Domain} (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
      (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n) (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q)
      (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n bit) : M.mem bit D₀ ↔ M.mem bit D₁ := by
    obtain_dep ⟨_, φ, closed, read⟩ := sharp_pure_real_bit_decode_l Z hw wf form hn bound num pair
    have left := read code₀ source₀ tr₀ sub₀ point₀ ind₀ cover₀ en₀ inc₀
    have right := read code₁ source₁ tr₁ sub₁ point₁ ind₁ cover₁ en₁ inc₁
    exact left.trans ((truth φ closed).trans right.symm)
  apply Z.1.eq_of_same_members
  intro bit
  constructor
  · intro h
    obtain_dep ⟨_, a, n, l, F, r, q, hn, num, pair, form, bound, _⟩ := (code₀ bit).mp h
    exact (bitEq form hn bound num pair).mp h
  · intro h
    obtain_dep ⟨_, a, n, l, F, r, q, hn, num, pair, form, bound, _⟩ := (code₁ bit).mp h
    exact (bitEq form hn bound num pair).mpr h

end YesMetaZFC.SetTheory.InnerModel
