import Conjectures.YesMetaSetTheory.SharpLInternalTailNonconstructibility.FormulaBit

/-! # Finite truth from the pure formula real -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {X : M.Domain} {hn : Nonempty {x // M.mem x X}}

/-- Every legal bit for a host formula has the same truth on any increasing
tuple from the source indiscernibles, provided the bit's length covers the tuple
and the whole compiled program. -/
theoremₛ Sharp_pure_real_d.formula_bit_on_tuple_l
    {ω c R B u H D : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (sub : M.MemberSubset H X) (uX : M.mem u X)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    {d : Nat} {φ : Formula 0 d} {bit a l F r n q s : M.Domain}
    {v : Fin d → M.Domain} (ρ : Env ((rt_model_l X hn)) d)
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    (compile : Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F r v φ)
    (nw : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (hq : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (pair : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n bit)
    (hs : Fn0_d n H s) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n)
    (read : ∀ i, Rd_entry_d (v i) (ρ.bound i).val s) :
    M.mem bit D ↔ Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  have sX := fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub)
  have nω := hw.transitive (ZF.modelsKP Z) n nw
  obtain_dep ⟨f, fill, ff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sX uX
  have restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨sX.1.1, fun i y =>
    ⟨fun edge => ⟨sX.input_mem_of_pairMember edge, edge⟩, And.right⟩⟩
  have agree := senv_fill_agree_l (kp_pair_l (ZF.modelsKP Z)) nω restrict fill
  obtainₛ A, hA := ⟪n ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  let τ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) d := ⟨ρ.bound, ρ.free⟩
  have entries i : Rd_entry_d (v i) (τ.bound i).val f := by
    have ni := sX.input_mem_of_pairMember (read i)
    exact (fill.2 (v i) (τ.bound i).val).mpr ⟨nω _ ni, Or.inl ⟨ni, read i⟩⟩
  have finite := sft_query_l Z (R := R) ha nw bound hA ((hA s).mpr sX)
  have full := ssat_spaces_l (kp_pair_l (ZF.modelsKP Z)) Z (R := R) ha.2.1 bound hA hE
    (fun _ h => h) nω ha.2.2 ((hA s).mpr sX) ((hE f).mpr ff) agree
  have actual := compile X R source.1.2.1 E hE f ((hE f).mpr ff) τ entries
  exact (code.read_tuple_l Z hw source.1 sub uX ind ha nw bound hq pair hs inc).trans
    (finite.trans (full.trans (actual.trans ((pure_raise_sat_l φ τ).symm.trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source hn (pure_raise_m φ) ρ).symm.trans
        (pure_raise_sat_l φ ρ))))))

/-- A bit can be read on the initial segment of any actual enumeration covering the
internal natural numbers. The finite ordinal code for the formula's arity
must be contained in its recorded assignment length. -/
theoremₛ Sharp_pure_real_d.read_formula_bit_l
    {ω c R B u H D θ E : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (sub : M.MemberSubset H X) (uX : M.mem u X)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    {d : Nat} {φ : Formula 0 d} {bit : M.Domain} (ρ : Env ((rt_model_l X hn)) d)
    (read : ∀ (i : Fin d) j, Num_d i.val j → Rd_entry_d j (ρ.bound i).val E)
    (legal : Sharp_formula_bit_d (kp_pair_l (ZF.modelsKP Z)) ω φ bit)
    (fits : ∃ q n w, Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n bit ∧ Num_d d w ∧ M.MemberSubset w n) :
    M.mem bit D ↔ Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  obtain_dep ⟨a, l, F, r, n, q, v, ha, nums, compile, nw, bound, hq, pair⟩ := legal
  obtain_dep ⟨q', n', w, pair', hw', fits⟩ := fits
  have eq := (oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z pair' pair).2
  subst n'
  let ow := hw.isOrdinal (ZF.modelsKP Z)
  have nθ : M.MemberSubset n θ := fun j hj => cover j (ow.transitive n nw j hj)
  obtain_dep ⟨L, s, _, inside, cut, bij, increasing⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem nw) nθ en inc
  have hs := (fn0_of_function_l (ZF.modelsKP Z) bij.1.1).mono_target_l inside
  have slots i : Rd_entry_d (v i) (ρ.bound i).val s :=
    (cut.2 (v i) (ρ.bound i).val).mpr
      ⟨fits _ (num_lt_l Z.1 (nums i) hw' i.isLt), read i _ (nums i)⟩
  exact code.formula_bit_on_tuple_l Z hw source sub uX ind ρ
    ha compile nw bound hq pair hs increasing slots

/-- The decoded theory tests a formula by a program covering its bound slots
and an assignment long enough to read all its formal parameters. -/
noncomputable def Sharp_formula_truth_d (ω D : M.Domain) {d : Nat} (φ : Formula 0 d) : Prop :=
  ∃ bit a l F r n q, ∃ v : Fin d → M.Domain,
    M.mem bit D ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r ∧ (∀ i, Num_d i.val (v i)) ∧
    Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω l F r v φ ∧ M.mem n ω ∧ Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n ∧
    Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n bit ∧
    (∀ w, Num_d d w → M.MemberSubset w n)

/-- The predicate decoded from the real agrees with truth on the initial
tuple of any enumeration of the source indiscernibles. -/
theoremₛ Sharp_pure_real_d.formula_truth_l
    {ω c R B u H D θ E : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (sub : M.MemberSubset H X) (uX : M.mem u X)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    {d : Nat} (φ : Formula 0 d) (closed : φ.FreeClosed) (ρ : Env ((rt_model_l X hn)) d)
    (read : ∀ (i : Fin d) j, Num_d i.val j → Rd_entry_d j (ρ.bound i).val E) :
    Sharp_formula_truth_d Z ω D φ ↔ Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  constructor
  · rintro ⟨bit, a, l, F, r, n, q, v, mem, ha, nums, compile, nw, bound, hq, pair, fits⟩
    have legal : Sharp_formula_bit_d (kp_pair_l (ZF.modelsKP Z)) ω φ bit :=
      ⟨a, l, F, r, n, q, v, ha, nums, compile, nw, bound, hq, pair⟩
    obtain_dep ⟨w, hw'⟩ := num_exists_l (ZF.modelsKP Z) d
    exact (code.read_formula_bit_l Z hw source sub uX ind cover en inc ρ read legal
      ⟨q, n, w, pair, hw', fits w hw'⟩).mp mem
  · intro sat
    obtain_dep ⟨a, l, F, r, v, ha, nums, compile⟩ := source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hw φ closed
    obtain_dep ⟨w, hw'⟩ := num_exists_l (ZF.modelsKP Z) d
    have ww := num_mem_l Z.1 hw hw'
    obtain_dep ⟨n, nw, bound, wn, _⟩ := sbound_above_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha.2.1 ww ww
    obtain_dep ⟨q, hq⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha
    have ow := hw.isOrdinal (ZF.modelsKP Z)
    obtain_dep ⟨bit, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
      (ow.mem (sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw hq)) (ow.mem nw)
    have fit (w' : M.Domain) (hw'' : Num_d d w') : M.MemberSubset w' n :=
      fun i hi => (ow.mem nw).transitive w wn i ((num_unique_l Z.1 hw'' hw') ▸ hi)
    have legal : Sharp_formula_bit_d (kp_pair_l (ZF.modelsKP Z)) ω φ bit :=
      ⟨a, l, F, r, n, q, v, ha, nums, compile, nw, bound, hq, pair⟩
    have mem := (code.read_formula_bit_l Z hw source sub uX ind cover en inc ρ read legal
      ⟨q, n, w, pair, hw', fit w hw'⟩).mpr sat
    exact ⟨bit, a, l, F, r, n, q, v, mem, ha, nums, compile, nw, bound, hq, pair, fit⟩

end YesMetaZFC.SetTheory.InnerModel
