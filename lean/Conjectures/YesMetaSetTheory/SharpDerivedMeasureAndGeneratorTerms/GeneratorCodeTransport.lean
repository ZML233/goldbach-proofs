import YesMetaZFC.Model.SetTheory.EM.BlueprintTransport
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSourceStretch
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaMeasurable

/-! # 同一实际生成元图的内部纯公式码 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v w
variable {M : Structure.{u}}

section Transport
variable (Z : M.Models ZF)

private theoremₛ sharp_em_finite_transport_l {Γ : Type v} {A : Bool → Γ → Γ → Prop}
    {Place : Type w} {c X R U : M.Domain} (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (F : Bl_finite_eval_m A (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) Place)
    (qM : Bl_model_m A) {nx : Nonempty {x // M.mem x X}}
    {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)
    (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))
    {L : List Γ} {p : Place} (placed : F.valid L p)
    {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (rt_model_l X nx) n) (τ : Env (rt_model_l U nu) n)
    (related : ∀ i, ∃ t ∈ L, (F.value p t).val = (ρ.bound i).val ∧
      (j (qM.term t)).val = (τ.bound i).val) :
    Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
  obtain ⟨ts, ht⟩ := wt_collect_l related
  have ok : F.valid (List.ofFn ts) p := F.restrict (by
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact (ht i).1) placed
  let σ : Env qM.model n := ⟨qM.term ∘ ts, fun _ => qM.term F.base⟩
  let η : Env (rt_model_l X nx) n := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let η₀ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) n := ⟨η.bound, η.free⟩
  have left : η.bound = ρ.bound := funext fun i => Subtype.ext (ht i).2.1
  have right : (image_env_l j σ).bound = τ.bound := funext fun i => Subtype.ext (ht i).2.2
  exact (Formula.closed_env_l φ closed (ρ := η) (η := ρ) left).symm.trans
    ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source nx φ η).trans ((source_core_sat_l φ η₀).symm.trans
      ((qM.truth_l F (source_core_l φ) (source_core_closed_l φ closed) ts ok).symm.trans
        ((source_core_sat_l φ σ).trans ((formula_image_l j onto mem φ σ).trans
          (Formula.closed_env_l φ closed (ρ := image_env_l j σ) (η := τ) right))))))

private theoremₛ sharp_em_fill_finite_query_l {ω c X R a n F r k t p u : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (hk : M.mem k ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F k) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t k X)
    (hu : M.mem u X) (fill : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω u k t p) :
    Sft_query_d (kp_pair_l (ZF.modelsKP Z)) ω X R a t ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a p := by
  have sub : M.MemberSubset k ω := hw.transitive (ZF.modelsKP Z) k hk
  have cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) t t k := ⟨fn.1.1, fun i x =>
    ⟨fun ix => ⟨fn.input_mem_of_pairMember ix, ix⟩, And.right⟩⟩
  obtainₛ A, hA := ⟪k ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  have finite := sft_query_l Z (R := R) ha hk bound hA ((hA t).mpr fn)
  have full := ssat_spaces_l (kp_pair_l (ZF.modelsKP Z)) Z (R := R) ha.2.1 bound hA hE (fun _ h => h) sub ha.2.2
    ((hA t).mpr fn) ((hE p).mpr (fill.function_l (kp_pair_l (ZF.modelsKP Z)) fn hu)) (senv_fill_agree_l (kp_pair_l (ZF.modelsKP Z)) sub cut fill)
  exact finite.trans (full.trans (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 source.1 ha hE).symm)

private theoremₛ sharp_em_fill_empty_truth_l {ω c X B u n m p s f a : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x B) (hm : M.mem m ω)
    (params : Fn0_d m B p) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
    (fill : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω u n s f) (hn : M.mem n ω) :
    Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u n a p s ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f := by
  let pf := fn0_function_l (ZF.modelsKP Z) params
  have zero (x : M.Domain) (hx : M.mem x m) : False := by
    obtain ⟨y, hy, _⟩ := pf.2.2 x hx
    exact empty y hy
  have tail : Fs_tail_d (kp_pair_l (ZF.modelsKP Z)) n m s p := ⟨pf.1.1, fun i x =>
    ⟨fun ix => (zero i (pf.input_mem_of_pairMember ix)).elim, fun h => (zero i h.1).elim⟩⟩
  have cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨fn.1.1, fun i x =>
    ⟨fun ix => ⟨fn.input_mem_of_pairMember ix, ix⟩, And.right⟩⟩
  exact mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm pf hn ((ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) zero).mpr rfl)
    fn cut tail fill

end Transport

section Measured
variable (ZC : M.Models ZFC) {ω κ α : M.Domain}
variable (source : Sharp_measurable_source_m ZC ω κ)
variable {U : M.Domain} (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T source.Δ))
  {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)

/-- 给定实际生成元图，对任意内部递增元组读取相同的内部公式码和原实数。 -/
theoremₛ Sharp_measurable_source_m.generator_internal_code_l {E H : M.Domain}
    (wf : WellFounded M.mem) (oa : M.IsOrdinal α) (infinite : M.MemberSubset ω α)
    (trU : M.TransitiveSet U) (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E α)
    (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H E) (HU : M.MemberSubset H U)
    (rows : ∀ i x, Rd_entry_d i x E ↔ ∃ hi : M.mem i α, (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) ⟨i, hi⟩) = x) :
    ∃ c R, Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R ∧ M.mem source.B U ∧
      Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U source.B source.B H ∧ Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U R H source.real := by
  obtain_dep ⟨C, S, D, K, weak⟩ := source.weak
  obtain_dep ⟨Cf, Q, S₀, P, Tf, Af, Ff, family⟩ := source.family
  have hw := source.omega
  have ord := source.cardinal.1
  have cap := source.measure.ultra.1.1 source.H source.large
  have HX : M.MemberSubset source.H source.X := fun x hx => source.ordinals x (cap x hx)
  have BX : M.MemberSubset source.B source.X := fun x hx => (source.empty x hx).elim
  have trX := jh_value_transitive_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)) source.layer.2
  have cover := ord.transitive ω source.above
  have witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (R := source.R) source.src.1.2.1) :=
    jh_smem_bl_witness_l (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) source.layer.1 source.layer.2 source.src
  let nx : Nonempty {x // M.mem x source.X} := ⟨⟨source.B, weak.point⟩⟩
  let N := rt_model_l source.X nx
  let V := rt_model_l U nu
  obtain_dep ⟨zero, nz⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) 0
  let seed : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) := (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) ⟨zero, infinite zero (num_mem_l (ZFC.models_zf_l ZC).1 hw nz)⟩
  let F₀ := bl_finite_source_l (ZFC.models_zf_l ZC) source.src trX weak BX HX hw oa ord source.ordinals cap
    source.indiscernible family source.blueprint cover source.enumeration.1.1 source.increasing witness seed
  have inhabited : ∃ x, M.mem x U := nu.elim fun x => ⟨x.val, x.property⟩
  obtain_dep ⟨c, R, smdl, smem⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) inhabited
  have target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R := ⟨smdl, smem⟩
  obtain_dep ⟨b, bU, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l ZC)) inhabited
  have bEq : b = source.B := (ZFC.models_zf_l ZC).1.eq_of_same_members b source.B fun x => iff_of_false
    (fun xb => minimal x (trU b bU x xb) xb) (source.empty x)
  have emptyU : M.mem source.B U := bEq ▸ bU
  let bottom : V.Domain := ⟨source.B, emptyU⟩
  obtain ⟨z, hz⟩ := onto bottom
  obtain ⟨t₀, rfl⟩ := qM.onto z
  have t₀B : (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) t₀ = source.B := congrArg Subtype.val hz
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  have lift {n s : M.Domain} (hn : M.mem n ω) (hs : Fn0_d n H s)
      (si : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) s n) :
      ∃ t f g, Fn0_d n source.H t ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) t n ∧
        Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B n t f ∧ Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B n s g ∧
        ∀ {a l F r}, Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a l F r → (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.c a f ↔ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c a g) := by
    obtain ⟨d, nd⟩ := standard n hn
    let sf := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hs
    obtain_dep ⟨ys, ysGraph, ysH⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) nd sf
    obtain ⟨names, nameRead⟩ := wt_collect_l (fun i : Fin d => by
      obtain ⟨k, ky⟩ := (range (ys i)).mp (ysH i)
      obtain ⟨hk, h⟩ := (rows k (ys i)).mp ky
      exact show ∃ a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α, Rd_entry_d a.val (ys i) E ∧ (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) a) = ys i from
        ⟨⟨k, hk⟩, ky, h⟩)
    obtain_dep ⟨m, nm⟩ := wt_collect_l (fun i : Fin d => num_exists_l (ZF.modelsKP (ZFC.models_zf_l ZC)) i.val)
    have mn i := num_lt_l (ZFC.models_zf_l ZC).1 (nm i) nd i.isLt
    have slot i := (ysGraph.entries (m i) (ys i)).mpr ⟨i, nm i, rfl⟩
    have grows (i k : Fin d) (ik : i < k) : M.mem (names i).val (names k).val := by
      have yy := si.2 (m i) (mn i) (m k) (mn k) (num_lt_l (ZFC.models_zf_l ZC).1 (nm i) (nm k) ik)
        (ys i) (ys k) (slot i) (slot k)
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (oa.mem (names i).property) (oa.mem (names k).property) with eq | lt | gt
      · have same := fn.1.2 (names k).val (ys i) (ys k) (eq ▸ (nameRead i).1) (nameRead k).1
        exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) (ys k) (same ▸ yy)).elim
      · exact lt
      · have back := inc.2 (names k).val (names k).property (names i).val (names i).property
          gt _ _ (nameRead k).1 (nameRead i).1
        exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) (ys i) ((si.1.2 (m i) (mn i) (ys i) (slot i)).transitive _ back _ yy)).elim
    let ts : Fin (d+1) → (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) := Fin.lastCases t₀ (fun i => (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) (names i))
    let L := List.ofFn ts
    have baseL : t₀ ∈ L := List.mem_ofFn.mpr ⟨Fin.last d, by simp only [ts, Fin.lastCases_last]⟩
    have genL (i : Fin d) : (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) (names i) ∈ L :=
      List.mem_ofFn.mpr ⟨i.castSucc, by simp only [ts, Fin.lastCases_castSucc]⟩
    obtain ⟨p, hp⟩ := F₀.place L
    have valid : Bl_finite_place_d (ZFC.models_zf_l ZC) Subtype.val source.H L p := hp
    have support i : names i ∈ bl_support_l (ZFC.models_zf_l ZC) L :=
      (bl_support_iff_l (ZFC.models_zf_l ZC)).mpr ⟨(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) (names i), genL i, by simp [Wt_term_m.ord_support]⟩
    let xs (i : Fin d) : M.Domain := (p (names i)).val
    have xsH (i : Fin d) : M.mem (xs i) source.H := valid.1 _ (support i)
    have xsGrow (i k : Fin d) (ik : i < k) : M.mem (xs i) (xs k) :=
      valid.2 _ _ (support i) (support k) (grows i k ik)
    obtain_dep ⟨n', t, hn', xsGraph, _, ti⟩ := wt_increasing_sequence_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) hw ord xs
      (fun i => cap _ (xsH i)) xsGrow
    have eq := num_unique_l (ZFC.models_zf_l ZC).1 hn' nd
    subst n'
    have tf := xsGraph.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZF.modelsKP (ZFC.models_zf_l ZC)) nd xsH
    have tx := tf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) HX
    have su := sf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) HU
    let relatedValue (x y : M.Domain) := ∃ t ∈ L, (F₀.value p t).val = x ∧ (fun t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T) => (j (qM.term t)).val) t = y
    have elem {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed) (ρ : Env N n) (τ : Env V n)
        (rel : ∀ i, relatedValue (ρ.bound i).val (τ.bound i).val) :
        Formula.satisfies ρ φ ↔ Formula.satisfies τ φ :=
      sharp_em_finite_transport_l (ZFC.models_zf_l ZC) source.src F₀ qM j onto mem hp φ cl ρ τ rel
    have first : (F₀.value p t₀).val = source.B := by
      let ρ : Env N 1 := ⟨fun _ => F₀.value p t₀, fun _ => ⟨source.B, weak.point⟩⟩
      let τ : Env V 1 := ⟨fun _ => bottom, fun _ => bottom⟩
      let φ : Formula 1 1 := Formula.isEmpty .newest
      have targetEmpty : Formula.satisfies τ φ :=
        (Formula.satisfies_isEmpty_iff τ .newest).mpr (fun x => source.empty x.val)
      have sourceEmpty := (Formula.satisfies_isEmpty_iff ρ .newest).mp
        ((elem φ (Formula.isEmpty_freeClosed _ rfl) ρ τ (fun _ => ⟨t₀, baseL, rfl, t₀B⟩)).mpr targetEmpty)
      apply (ZFC.models_zf_l ZC).1.eq_of_same_members
      intro x
      exact iff_of_false (fun hx => sourceEmpty ⟨x, trX _ (F₀.value p t₀).property x hx⟩ hx) (source.empty x)
    have param i x y (ix : Rd_entry_d i x t) (iy : Rd_entry_d i y s) : relatedValue x y := by
      obtain ⟨a, ni, ex⟩ := (xsGraph.entries i x).mp ix
      have sy := (ysGraph.entries i (ys a)).mpr ⟨a, ni, rfl⟩
      have ey := sf.1.2 i (ys a) y sy iy
      refine ⟨(fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) (names a), genL a, ?_, (nameRead a).2.trans ey⟩
      change (bl_value_l (ZFC.models_zf_l ZC) source.src weak BX hw p ((fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B α source.T))) (names a))).val = x
      rw [bl_value_gen_l (ZFC.models_zf_l ZC) source.src weak BX hw]
      exact ex
    obtain_dep ⟨f, fill, _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (ω := ω) tx weak.point
    obtain_dep ⟨g, fill', _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (ω := ω) su emptyU
    refine ⟨t, f, g, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) tf, ti, fill, fill', ?_⟩
    intro a l F r ha
    obtain ⟨k, nr⟩ := standard r (hw.transitive (ZF.modelsKP (ZFC.models_zf_l ZC)) l ha.2.1.1 r ha.2.2)
    exact ssat_fill_elementary_l (ZFC.models_zf_l ZC) source.src target trX trU (V := relatedValue) elem ha nr nd tx su
      fill fill' weak.point emptyU ⟨t₀, baseL, first, t₀B⟩ param
  have ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U source.B source.B H := by
    intro a l F r n m p s t ha hn hm params hs ht si ti
    obtain_dep ⟨s', f, f', hs', si', fillS, fillS', readS⟩ := lift hn hs si
    obtain_dep ⟨t', g, g', ht', ti', fillT, fillT', readT⟩ := lift hn ht ti
    have left := sharp_em_fill_empty_truth_l (c := c) (ZFC.models_zf_l ZC) hw source.empty hm params
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (hs.mono_target_l HU)) fillS' hn (a := a)
    have right := sharp_em_fill_empty_truth_l (c := c) (ZFC.models_zf_l ZC) hw source.empty hm params
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (ht.mono_target_l HU)) fillT' hn (a := a)
    have sl := sharp_em_fill_empty_truth_l (c := source.c) (ZFC.models_zf_l ZC) hw source.empty hm params
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (hs'.mono_target_l HX)) fillS hn (a := a)
    have sr := sharp_em_fill_empty_truth_l (c := source.c) (ZFC.models_zf_l ZC) hw source.empty hm params
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (ht'.mono_target_l HX)) fillT hn (a := a)
    exact left.trans ((readS ha).symm.trans (sl.symm.trans
      ((source.indiscernible a l F r n m p s' t' ha hn hm params hs' ht' si' ti').trans
        (sr.trans ((readT ha).trans right.symm)))))
  have query {n s t f g a l F r : M.Domain} (ha : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω a l F r)
      (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F n) (hs : Fn0_d n H s) (ht : Fn0_d n source.H t)
      (fill : Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B n t f) (fill' : Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.B n s g)
      (equiv : Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.c a f ↔ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c a g) :
      Sft_query_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω source.X source.R a t ↔ Sft_query_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U R a s :=
    (sharp_em_fill_finite_query_l (ZFC.models_zf_l ZC) hw source.src ha hn bound (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (ht.mono_target_l HX))
      weak.point fill).trans (equiv.trans
        (sharp_em_fill_finite_query_l (ZFC.models_zf_l ZC) hw target ha hn bound (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) (hs.mono_target_l HU))
          emptyU fill').symm)
  refine ⟨c, R, target, emptyU, ind, fun v => ⟨?_, ?_⟩⟩
  · intro hv
    obtain_dep ⟨vw, a, n, l, F, r, q, hn, num, pair, ha, bound, _⟩ := (source.code v).mp hv
    refine ⟨vw, a, n, l, F, r, q, hn, num, pair, ha, bound, ?_⟩
    intro s hs si
    obtain_dep ⟨t, f, g, ht, ti, fill, fill', equiv⟩ := lift hn hs si
    exact (query ha hn bound hs ht fill fill' (equiv ha)).mp
      ((source.code.read_tuple_l (ZFC.models_zf_l ZC) hw source.src.1 HX weak.point source.indiscernible
        ha hn bound num pair ht ti).mp hv)
  · rintro ⟨_, a, n, l, F, r, q, hn, num, pair, ha, bound, all⟩
    obtain_dep ⟨L, s, _, sub, _, bij, si⟩ := bp_initial_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC)
      (hw.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l ZC)) n hn) (fun i hi => infinite i (hw.transitive (ZF.modelsKP (ZFC.models_zf_l ZC)) n hn i hi)) fn inc
    have hs := (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) bij.1.1).mono_target_l sub
    obtain_dep ⟨t, f, g, ht, ti, fill, fill', equiv⟩ := lift hn hs si
    exact (source.code.read_tuple_l (ZFC.models_zf_l ZC) hw source.src.1 HX weak.point source.indiscernible
      ha hn bound num pair ht ti).mpr ((query ha hn bound hs ht fill fill' (equiv ha)).mpr (all s hs si))

end Measured
end YesMetaZFC.SetTheory.InnerModel
