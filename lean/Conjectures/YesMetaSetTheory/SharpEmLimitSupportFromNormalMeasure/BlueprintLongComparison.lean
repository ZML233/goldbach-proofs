import Conjectures.YesMetaSetTheory.SharpEmLimitSupportFromNormalMeasure.BlueprintLongDecode
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 实际全长项行在原蓝图中的等号与成员原子 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

variable (Z₀ : M.Models ZF) in
/-- 比较两行在同一个覆盖赋值下的实际弱 Skolem 值。 -/
set_predicate Bl_equal_d / bl_equal_m (ω c X B o p H a b) in M
    using Z₀.1, Z₀, (kp_pair_l (ZF.modelsKP Z₀)) :=
  ⟪∃ l w k v f x, kpair0_sat_l(a, l, w) ∧ kpair0_sat_l(b, k, v) ∧
    bl_place_sat_l(H, f) ∧ bl_covers_sat_l(p, w, f) ∧ bl_covers_sat_l(p, v, f) ∧
    ep_eval_sat_l(ω, c, X, B, o, p, l, w, f, x) ∧ ep_eval_sat_l(ω, c, X, B, o, p, k, v, f, x)⟫

private theoremₛ bl_word_support_l {α B₀ A o p n w : M.Domain}
    (abc : Ep_alphabet_d α B₀ A o p) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) w n A) :
    ∀ x, Bl_uses_d p w x → M.mem x α := by
  rintro x ⟨i, a, ia, ax⟩
  rcases (abc.read a).mp (word.output_mem_of_pairMember ia) with ⟨b, _, ab⟩ | ⟨j, hj, aj⟩
  · exact (abc.distinct (kpair_injective_l M ab ax).1).elim
  · exact (kpair_injective_l M aj ax).2 ▸ hj

private theoremₛ bl_word_support_countable_l {ω A p w n S} (hw : M.IsOmega ω)
    (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) w n A) (hn : M.mem n ω)
    (support : ∀ a, M.mem a S ↔ Bl_uses_d p w a) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) S ω := by
  obtainₛ D, atD := ⟪i ∈ n | ∃ x, ∃ a, Rd_entry_d(i, a, w) ∧ KPair_d(a, p, x)⟫
  obtainₛ f, ff, read := ⟪i ∈ D ↦ x ∈ S | ∃ a, Rd_entry_d(i, a, w) ∧ KPair_d(a, p, x)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  case unique =>
    intro i _ x y hx hy
    obtain_dep ⟨a,ia,ap⟩ := hx
    obtain_dep ⟨b,ib,bp⟩ := hy
    obtain rfl := word.1.2 i a b ia ib
    exact (kpair_injective_l M ap bp).2
  case bound =>
    intro i x _ ix
    obtain_dep ⟨a,ia,ax⟩ := ix
    exact (support x).mpr ⟨i,a,ia,ax⟩
  have onto x (hx : M.mem x S) : ∃ i, M.mem i D ∧ Rd_entry_d i x f := by
    obtain_dep ⟨i,a,ia,ap⟩ := (support x).mp hx
    have s : ∃ a, Rd_entry_d i a w ∧ KPair_d M a p x := ⟨a,ia,ap⟩
    have iD := (atD i).mpr ⟨word.input_mem_of_pairMember ia,x,s⟩
    exact ⟨i,iD,(read i x).mpr ⟨iD,s⟩⟩
  obtain_dep ⟨g,gg⟩ := ZFC.surjection_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ZC ff onto
  obtainₛ q, qq := ⟪D ↪ ω⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) via (fun i hi =>
    hw.transitive (ZF.modelsKP (ZFC.models_zf_l ZC)) n hn i ((atD i).mp hi).1)
  balance [ZF.exists_compositionInjection (ZFC.models_zf_l ZC)]

theoremₛ bl_common_assignment_l {ω θ α B₀ A o p H e w v n m : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal α) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e θ) (abc : Ep_alphabet_d α B₀ A o p)
    (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) w n A) (nw : M.mem n ω)
    (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) v m A) (nv : M.mem m ω) :
    ∃ f, Bl_place_d (ZFC.models_zf_l ZC) H f ∧ Bl_covers_d p w f ∧ Bl_covers_d p v f := by
  obtainₛ A₁, a₁ := ⟪x ∈ α | Bl_uses_d(p, w, x)⟫
  obtainₛ A₂, a₂ := ⟪x ∈ α | Bl_uses_d(p, v, x)⟫
  obtainₛ S, s := ⟪A₁ ∪ A₂⟫
  have at₁ x : M.mem x A₁ ↔ Bl_uses_d p w x :=
    (a₁ x).trans ⟨And.right, fun h => ⟨bl_word_support_l ZC abc word x h, h⟩⟩
  have at₂ x : M.mem x A₂ ↔ Bl_uses_d p v x :=
    (a₂ x).trans ⟨And.right, fun h => ⟨bl_word_support_l ZC abc word' x h, h⟩⟩
  have sub : M.MemberSubset S α := fun x hx => ((s x).mp hx).elim
    (fun hx => ((a₁ x).mp hx).1) (fun hx => ((a₂ x).mp hx).1)
  have count := ZF.countable_union_two_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) hw
    (bl_word_support_countable_l ZC hw word nw at₁) (bl_word_support_countable_l ZC hw word' nv at₂) s
  obtain_dep ⟨f, ff, place⟩ := bl_place_exists_l ZC card.1 above card ord sub count en inc
  refine ⟨f, place, ?_, ?_⟩
  · intro a ha
    exact (ff.2.2 a ((s a).mpr (Or.inl ((at₁ a).mpr ha)))).imp fun _ h => h.2
  · intro a ha
    exact (ff.2.2 a ((s a).mpr (Or.inr ((at₂ a).mpr ha)))).imp fun _ h => h.2

variable {ω θ κ α B H c X R C S T D K J Δ Cf Q S₀ P Tf A Ff o p B₀ V W : M.Domain}

/-- 一组覆盖赋值下的求值读取原蓝图。两边读法在选取赋值之前已经固定。 -/
private theoremₛ bl_assigned_rows_l
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    {l w k v f x y : M.Domain} {s t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T)}
    (left : Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p l w s)
    (right : Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p k v t)
    (place : Bl_place_d (ZFC.models_zf_l ZC) H f) (sw : Bl_covers_d p w f) (tv : Bl_covers_d p v f)
    (sx : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B o p l w f x) (ty : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B o p k v f y)
    (member : Bool) :
    Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ member s t ↔ if member then M.mem x y else x = y := by
  classical
  obtain_dep ⟨⟨U, ff⟩, inc⟩ := place
  let d (a : {a // M.mem a α}) : M.Domain :=
    if h : ∃ x, Rd_entry_d a.val x f then Classical.choose h else B
  let seed : ({a // M.mem a B} ⊕ {a // M.mem a α}) → M.Domain := Sum.elim Subtype.val d
  have graph (a : {a // M.mem a α}) (h : ∃ x, Rd_entry_d a.val x f) :
      Rd_entry_d a.val (d a) f := by
    simpa only [d, dite_eq_left h] using Classical.choose_spec h
  have read (a : {a // M.mem a α}) x (ax : Rd_entry_d a.val x f) : seed (.inr a) = x :=
    ff.1.2 a.val (d a) x (graph a ⟨x, ax⟩) ax
  have support a (ha : a ∈ s.ord_support ∨ a ∈ t.ord_support) :=
    ha.elim (left.covers sw a) (right.covers tv a)
  have cmp := bl_assigned_l (ZFC.models_zf_l ZC) hw ord oa src tr weak BX HX cap family bp ind member s t seed
    (fun _ => rfl) (fun a ha => ff.output_mem_of_pairMember (graph a (support a ha)))
    (fun a b ha hb ab => inc _ _ _ _ ab (graph a (support a ha)) (graph b (support b hb)))
    (left.value ff sw seed (fun _ => rfl) read sx) (right.value ff tv seed (fun _ => rfl) read ty)
  have eval_bound {l w x} (hx : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B o p l w f x) : M.mem x X := by
    obtain_dep ⟨v, q, _, _, lv, value⟩ := hx
    obtain_dep ⟨a, i, t, s, lt, lp, chosen⟩ := value
    exact chosen.elim (fun h => h.1) (fun h => h.2 ▸ weak.point)
  cases member
  · exact cmp
  · exact cmp.trans ⟨fun h => ((src.2 x y).mp h).2.2,
      fun h => (src.2 x y).mpr ⟨eval_bound sx, eval_bound ty, h⟩⟩

/-- 等号用同一覆盖赋值读出。成员对所有覆盖赋值读取同一蓝图原子，
    因此关系仍是已证明存在下降秩的全长关系。 -/
theoremₛ bl_rows_atoms_l
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    {e : M.Domain} (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e θ) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R)
    (tr : M.TransitiveSet X) (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    (abc : Ep_alphabet_d α B₀ V o p) (base : M.MemberSubset B₀ X)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω V W)
    {a b l w k v : M.Domain} {s t : (Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T)}
    (al : KPair_d M a l w) (bk : KPair_d M b k v)
    (lT : M.mem l T) (kT : M.mem k T) (wW : M.mem w W) (vW : M.mem v W)
    (left : Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p l w s)
    (right : Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p k v t) :
    (Bl_equal_d (ZFC.models_zf_l ZC) ω c X B o p H a b ↔ Bp_eq_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ s t) ∧
    (Bl_edge_d (ZFC.models_zf_l ZC) ω c X B o p H a b ↔ Bp_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ s t) := by
  obtain_dep ⟨n, nw, word⟩ := (words w).mp wW
  obtain_dep ⟨m, nv, word'⟩ := (words v).mp vW
  obtain_dep ⟨f, place, fw, fv⟩ := bl_common_assignment_l ZC hw card above oa en inc abc word nw word' nv
  obtain_dep ⟨⟨U, ff⟩, f_inc⟩ := place
  have f_place : Bl_place_d (ZFC.models_zf_l ZC) H f := ⟨⟨U, ff⟩, f_inc⟩
  obtain_dep ⟨x, _, sx⟩ := bl_eval_exists_l (ZFC.models_zf_l ZC) abc base weak lT word nw ff HX fw
  obtain_dep ⟨y, _, ty⟩ := bl_eval_exists_l (ZFC.models_zf_l ZC) abc base weak kT word' nv ff HX fv
  have read {g z z' : M.Domain}
      (pg : Bl_place_d (ZFC.models_zf_l ZC) H g) (gw : Bl_covers_d p w g) (gv : Bl_covers_d p v g)
      (sz : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B o p l w g z) (tz : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B o p k v g z')
      (member : Bool) :=
    bl_assigned_rows_l ZC hw ord oa src tr weak BX HX cap family bp ind left right pg gw gv sz tz member
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨l', w', k', v', g, z, al', bk', pg, gw, gv, sz, tz⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M al' al
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M bk' bk
    exact (read pg gw gv sz tz false).mpr rfl
  · intro same
    have xy := (read f_place fw fv sx ty false).mp same
    exact ⟨l, w, k, v, f, x, al, bk, f_place, fw, fv, sx, xy.symm ▸ ty⟩
  · rintro ⟨l', w', k', v', al', bk', edge⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M al' al
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M bk' bk
    exact (read f_place fw fv sx ty true).mpr (edge f f_place fw fv x y sx ty)
  · intro edge
    exact ⟨l, w, k, v, al, bk, fun _ pg gw gv _ _ sz tz => (read pg gw gv sz tz true).mp edge⟩

end YesMetaZFC.SetTheory.Internal
