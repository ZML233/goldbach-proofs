import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.BlueprintInternalCollapse
import Conjectures.YesMetaSetTheory.SharpEmLimitSupportFromNormalMeasure.BlueprintLongComparison

/-! # 任意序型的实际 EM 商及传递集合 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 两向读取覆盖整个实际项域。原成员关系沿内部秩图下降，因而实际等价类商
    有 Mostowski 图。编译出的每个项行都在该图中取得原蓝图项的坍塌值。 -/
theoremₛ Bl_model_m.long_internal_collapse_rows_l
    {ω θ κ α B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ)) (ext : Extensional qM.model) :
    ∃ o p B₀ A W F eqs classes rel U q f g,
      (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
      Ep_alphabet_d α B₀ A o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A W ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F T W ∧ Qt_map_d F eqs q classes ∧
      Wc_iso_d classes rel U f ∧ Fn0_d F U g ∧
      (∀ a x, Rd_entry_d a x g ↔ ∃ d, Rd_entry_d a d q ∧ Rd_entry_d d x f) ∧
      ∃ nu : Nonempty {x // M.mem x U},
      ∃ j : qM.model.Domain → (rt_model_l U nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) ∧
        ∀ a l w s, M.mem a F → KPair_d M a l w → Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p l w s →
          Rd_entry_d a (j (qM.term s)).val g := by
  obtainₛ B₀, hB₀ := ⟪B ∪ {B}⟫
  have bb : M.MemberSubset B B₀ := fun x hx => (hB₀ x).mpr (Or.inl hx)
  have bx : M.MemberSubset B₀ X := fun x hx =>
    ((hB₀ x).mp hx).elim (BX x) (fun h => h.symm ▸ weak.point)
  obtain_dep ⟨_, o, p, tags, _, _⟩ := ep_alphabet_l (ZFC.models_zf_l ZC) (B := B) hw
  obtain_dep ⟨A, W, F, V, β, rank, abc, words, terms, edges, _, rk, down⟩ :=
    bl_rank_l ZC hw card above oa en inc bx HX weak tags.distinct
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply ω)
  let Row (a : {a // M.mem a F}) (s : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) :=
    ∃ l w, KPair_d M a.val l w ∧ Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p l w s
  have decode (a : {a // M.mem a F}) : ∃ s, Row a s := by
    obtain_dep ⟨l, hl, w, hw', pair⟩ := (terms a.val).mp a.property
    obtain_dep ⟨s, hs⟩ := bl_row_decode_l (ZFC.models_zf_l ZC) hw src tr weak BX HX abc
      (fun x hx => (hB₀ x).mp hx) standard words hl hw'
    exact ⟨s, l, w, pair, hs⟩
  have encode (s : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) : ∃ a, Row a s := by
    obtain_dep ⟨a, l, w, ha, pair, code⟩ :=
      bl_code_l (ZFC.models_zf_l ZC) hw oa weak abc ((hB₀ B).mpr (Or.inr rfl)) bb words terms s
    exact ⟨⟨a, ha⟩, l, w, pair, code.row_read_l (ZFC.models_zf_l ZC) hw tags.distinct src tr weak BX HX⟩
  obtainₛ eqs, _rel, eqRead := ⟪a, b ∈ F | Bl_equal_d(ω, c, X, B, o, p, H, a, b)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  have atoms {a b : {a // M.mem a F}} {s t} (as : Row a s) (bt : Row b t) :
      (Rd_entry_d a.val b.val eqs ↔ Bp_eq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ s t) ∧
      (Rd_entry_d a.val b.val V ↔ Bp_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ s t) := by
    obtain_dep ⟨l, w, al, ls⟩ := as
    obtain_dep ⟨k, v, bk, kt⟩ := bt
    obtain_dep ⟨l', hl, w', hw', al'⟩ := (terms a.val).mp a.property
    obtain_dep ⟨k', hk, v', hv', bk'⟩ := (terms b.val).mp b.property
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M al' al
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M bk' bk
    obtain ⟨eq, mem⟩ := bl_rows_atoms_l ZC hw card above ord oa en inc src tr weak BX HX cap
      family bp ind abc bx words al bk hl hk hw' hv' ls kt
    exact ⟨(eqRead a.val b.val).trans
      (⟨fun h => eq.mp h.2.2, fun h => ⟨a.property, b.property, eq.mpr h⟩⟩),
      (edges a.val b.val).trans
      (⟨fun h => mem.mp h.2.2, fun h => ⟨a.property, b.property, mem.mpr h⟩⟩)⟩
  obtain_dep ⟨P, wp, mem⟩ := wf_membership_l (ZFC.models_zf_l ZC) β
  have wfRel : Wf_rel_d F V := wf_of_map_l (ZFC.models_zf_l ZC) wp rk (fun a b x y ab ax by₀ =>
    (mem x y).mpr ⟨(rk.bound_l ax).2, (rk.bound_l by₀).2, down a b x y ab ax by₀⟩)
  obtain_dep ⟨q, classes, rel, U, f, g, quotient, iso, values, graph, nu, j, bij, reads, term⟩ :=
    qM.internal_collapse_l (ZFC.models_zf_l ZC) ext Row decode encode
      (fun a b h => ⟨((eqRead a b).mp h).1, ((eqRead a b).mp h).2.1⟩)
      (fun as bt => (atoms as bt).1) (fun as bt => (atoms as bt).2) wfRel
  exact ⟨o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g,
    hB₀, abc, words, terms, quotient, iso, values, graph, nu, j, bij, reads,
    fun a l w s ha pair row => term ⟨a, ha⟩ s ⟨l, w, pair, row⟩⟩

/-- 编译行在同一个实际坍塌中以其原蓝图项取值。 -/
theoremₛ Bl_model_m.long_internal_collapse_l
    {ω θ κ α B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ)) (ext : Extensional qM.model) :
    ∃ o p B₀ A W F eqs classes rel U q f g,
      (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧
      Ep_alphabet_d α B₀ A o p ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω A W ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F T W ∧ Qt_map_d F eqs q classes ∧
      Wc_iso_d classes rel U f ∧ Fn0_d F U g ∧
      (∀ a x, Rd_entry_d a x g ↔ ∃ d, Rd_entry_d a d q ∧ Rd_entry_d d x f) ∧
      ∃ nu : Nonempty {x // M.mem x U},
      ∃ j : qM.model.Domain → (rt_model_l U nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) ∧
        ∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d (ZFC.models_zf_l ZC) o p l w s →
          Rd_entry_d a (j (qM.term s)).val g := by
  obtain_dep ⟨o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g,
    base, abc, words, terms, quotient, iso, values, graph, nu, j, bij, mem, row⟩ :=
    qM.long_internal_collapse_rows_l ZC hw wf card above ord oa en inc src tr weak BX HX cap
      family bp ind ext
  exact ⟨o, p, B₀, A, W, F, eqs, classes, rel, U, q, f, g,
    base, abc, words, terms, quotient, iso, values, graph, nu, j, bij, mem,
    fun a l w s ha pair code => row a l w s ha pair (code.row_read_l (ZFC.models_zf_l ZC) hw abc.distinct src tr weak BX HX)⟩

end YesMetaZFC.SetTheory.Internal
