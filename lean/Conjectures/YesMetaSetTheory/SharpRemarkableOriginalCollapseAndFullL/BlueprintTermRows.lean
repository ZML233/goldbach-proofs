import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintLongComparison

/-! # Two-sided term rows for the original blueprint -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

/-- The actual flat term domain, its two atomic relations, and the comparisons
    to the original nested terms. The code rule also reads the uniform rows
    for individual ordinal generators. -/
structure Bl_coded_term_rows_d (Z : M.Models ZF)
    (ω B α T Δ o p B₀ A W F Eq MemRows : M.Domain)
    (row : (fun X : M.Domain => {x // M.mem x X}) F → Bp_term_m ((fun Z : M.Models ZF => kp_pair_l (ZF.modelsKP Z)) Z) ω B α T → Prop) : Prop where
  base : M.mem B B₀
  alphabet : Ep_alphabet_d α B₀ A o p
  words : Fseq_space_d ((fun Z : M.Models ZF => kp_pair_l (ZF.modelsKP Z)) Z) ω A W
  terms : M.IsCartesianProduct ((fun Z : M.Models ZF => kp_pair_l (ZF.modelsKP Z)) Z) F T W
  decode : ∀ a, ∃ s, row a s
  encode : ∀ s, ∃ a, row a s
  eq_bound : ∀ a b, Rd_entry_d a b Eq → M.mem a F ∧ M.mem b F
  read_eq : ∀ {a b s t}, row a s → row b t →
    (Rd_entry_d a.val b.val Eq ↔ Bp_eq_d ((fun Z : M.Models ZF => kp_pair_l (ZF.modelsKP Z)) Z) ω B α T Δ s t)
  read_mem : ∀ {a b s t}, row a s → row b t →
    (Rd_entry_d a.val b.val MemRows ↔ Bp_mem_d ((fun Z : M.Models ZF => kp_pair_l (ZF.modelsKP Z)) Z) ω B α T Δ s t)
  read_code : ∀ a l w s (ha : M.mem a F), KPair_d M a l w → Bl_code_d Z o p l w s →
    row ⟨a, ha⟩ s

variable (ZC : M.Models ZFC)

/-- Construct the flat term domain and its equality and membership relations
    from the original transitive source. Coverage of finite supports supplies
    both atomic comparisons before any well-foundedness argument for the rows. -/
theoremₛ bl_long_term_rows_l
    {ω θ κ α B H e c X R C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H) :
    ∃ o p B₀ A W F Eq MemRows, ∃ row, Bl_coded_term_rows_d (ZFC.models_zf_l ZC) ω B α T Δ o p B₀ A W F Eq MemRows row := by
  obtainₛ B₀, hB₀ := ⟪B ∪ {B}⟫
  have baseB : M.mem B B₀ := (hB₀ B).mpr (Or.inr rfl)
  have bb : M.MemberSubset B B₀ := fun x hx => (hB₀ x).mpr (Or.inl hx)
  have bx : M.MemberSubset B₀ X := fun x hx =>
    ((hB₀ x).mp hx).elim (BX x) (fun h => h.symm ▸ weak.point)
  obtain_dep ⟨_, o, p, tags, _, _⟩ := ep_alphabet_l (ZFC.models_zf_l ZC) (B := B) hw
  obtain_dep ⟨A, abc⟩ := bl_alphabet_l (ZFC.models_zf_l ZC) α B₀ o p tags.distinct
  obtain_dep ⟨W, words⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw A
  obtainₛ F, terms := ⟪T × W⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  let Row (a : (fun X : M.Domain => {x // M.mem x X}) F) (s : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) :=
    ∃ l w, KPair_d M a.val l w ∧ Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p l w s
  have decode (a : (fun X : M.Domain => {x // M.mem x X}) F) : ∃ s, Row a s := by
    obtain_dep ⟨l, hl, w, hw', pair⟩ := (terms a.val).mp a.property
    obtain_dep ⟨s, hs⟩ := bl_row_decode_l (ZFC.models_zf_l ZC) hw src tr weak BX HX abc
      (fun x hx => (hB₀ x).mp hx) std words hl hw'
    exact ⟨s, l, w, pair, hs⟩
  have readCode a l w s (ha : M.mem a F) (pair : KPair_d M a l w)
      (code : Bl_code_d (ZFC.models_zf_l ZC) o p l w s) : Row ⟨a, ha⟩ s :=
    ⟨l, w, pair, code.row_read_l (ZFC.models_zf_l ZC) hw tags.distinct src tr weak BX HX⟩
  have encode (s : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T) : ∃ a, Row a s := by
    obtain_dep ⟨a, l, w, ha, pair, code⟩ := bl_code_l (ZFC.models_zf_l ZC) hw oa weak abc baseB bb words terms s
    exact ⟨⟨a, ha⟩, readCode a l w s ha pair code⟩
  obtainₛ Eq, _eqRelation, eqRead := ⟪a, b ∈ F | Bl_equal_d(ω, c, X, B, o, p, H, a, b)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  obtainₛ MemRows, _memRelation, memRead := ⟪a, b ∈ F | Bl_edge_d(ω, c, X, B, o, p, H, a, b)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  have atoms {a b : (fun X : M.Domain => {x // M.mem x X}) F} {s t} (as : Row a s) (bt : Row b t) :
      (Rd_entry_d a.val b.val Eq ↔ Bp_eq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ s t) ∧
      (Rd_entry_d a.val b.val MemRows ↔ Bp_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ s t) := by
    obtain_dep ⟨l, w, al, ls⟩ := as
    obtain_dep ⟨k, v, bk, kt⟩ := bt
    obtain_dep ⟨l', hl, w', hw', al'⟩ := (terms a.val).mp a.property
    obtain_dep ⟨k', hk, v', hv', bk'⟩ := (terms b.val).mp b.property
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M al' al
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M bk' bk
    obtain ⟨eq, mem⟩ := bl_rows_atoms_l ZC hw card above ord oa en inc src tr weak BX HX cap
      family bp ind abc bx words al bk hl hk hw' hv' ls kt
    exact ⟨(eqRead a.val b.val).trans
      ⟨fun h => eq.mp h.2.2, fun h => ⟨a.property, b.property, eq.mpr h⟩⟩,
      (memRead a.val b.val).trans
      ⟨fun h => mem.mp h.2.2, fun h => ⟨a.property, b.property, mem.mpr h⟩⟩⟩
  exact ⟨o, p, B₀, A, W, F, Eq, MemRows, Row, baseB, abc, words, terms, decode, encode,
    fun a b h => ⟨((eqRead a b).mp h).1, ((eqRead a b).mp h).2.1⟩,
    fun as bt => (atoms as bt).1, fun as bt => (atoms as bt).2,
    readCode⟩

end YesMetaZFC.SetTheory.Internal
