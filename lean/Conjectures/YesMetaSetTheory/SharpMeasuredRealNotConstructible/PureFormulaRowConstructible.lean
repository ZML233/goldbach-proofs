import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.PureFormulaRowAbsoluteness
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintLongComparison

/-! # 同一纯公式实数在 L 的原项查询 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ sharp_row_original_atom_l
    {ω κ α B H c X R C S T D K J₀ Δ Cf Q S₀ P Tf A Ff o p l w k v f x y : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J₀ A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J₀ Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    {s t : Bp_term_m (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T}
    (left : Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p l w s)
    (right : Bl_row_read_d (ZFC.models_zf_l ZC) ω c X B α T K H o p k v t)
    (place : Bl_place_d (ZFC.models_zf_l ZC) H f) (sw : Bl_covers_d p w f) (tv : Bl_covers_d p v f)
    (sx : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B o p l w f x) (ty : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B o p k v f y)
    (member : Bool) :
    Bp_atom_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω B α T Δ member s t ↔ if member then M.mem x y else x = y := by
  classical
  obtain_dep ⟨⟨U, ff⟩, inc⟩ := place
  let choice (a : {a // M.mem a α}) : M.Domain :=
    if h : ∃ x, Rd_entry_d a.val x f then Classical.choose h else B
  let seed : ({a // M.mem a B} ⊕ {a // M.mem a α}) → M.Domain := Sum.elim Subtype.val choice
  have graph (a : {a // M.mem a α}) (h : ∃ x, Rd_entry_d a.val x f) :
      Rd_entry_d a.val (choice a) f := by
    simpa only [choice, dite_eq_left h] using Classical.choose_spec h
  have read (a : {a // M.mem a α}) x (ax : Rd_entry_d a.val x f) : seed (.inr a) = x :=
    ff.1.2 a.val (choice a) x (graph a ⟨x, ax⟩) ax
  have support a (ha : a ∈ s.ord_support ∨ a ∈ t.ord_support) :=
    ha.elim (left.covers sw a) (right.covers tv a)
  have cmp := bl_assigned_l (ZFC.models_zf_l ZC) hw ord oa src tr weak BX HX cap family bp ind member s t seed
    (fun _ => rfl) (fun a ha => ff.output_mem_of_pairMember (graph a (support a ha)))
    (fun a b ha hb ab => inc _ _ _ _ ab (graph a (support a ha)) (graph b (support b hb)))
    (left.value ff sw seed (fun _ => rfl) read sx) (right.value ff tv seed (fun _ => rfl) read ty)
  have eval_bound {l w x : M.Domain} (ev : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B o p l w f x) : M.mem x X := by
    obtain_dep ⟨v, q, _, _, lv, value⟩ := ev
    obtain_dep ⟨a, i, t, s, lt, lp, chosen⟩ := value
    exact chosen.elim (fun h => h.1) (fun h => h.2 ▸ weak.point)
  cases member
  · exact cmp
  · exact cmp.trans ⟨fun h => ((src.2 x y).mp h).2.2,
      fun h => (src.2 x y).mpr ⟨eval_bound sx, eval_bound ty, h⟩⟩

/-- The alphabet, word space and term product are reconstructed using the same
ordinals and labels. The original equality and membership relations have all
the pairwise readings required by `Bl_model_m.internal_collapse_constructible_l`. -/
theoremₛ Sharp_pure_real_d.constructible_rows_l
    {a ω θ κ α B B₀ H E c X R C S T D K J₀ Δ Cf Q S₀ P Tf A Ff o p V W F EqOut MemOut real : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω X R H real) (hreal : L_d real)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ) (above : M.mem ω θ)
    (ha : M.IsOrdinal a) (layer : Jh_value_d a X) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B C S T D K)
    (empty : ∀ x, ¬ M.mem x B) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ c X B B Cf Q S₀ P Tf J₀ A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H J₀ Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c X B B H)
    (base : ∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B)
    (oω : M.mem o ω) (pω : M.mem p ω) (abc : Ep_alphabet_d α B₀ V o p)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω V W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) F T W)
    (eqRead : ∀ a b, Rd_entry_d a b EqOut ↔ M.mem a F ∧ M.mem b F ∧ Bl_equal_d (ZFC.models_zf_l ZC) ω c X B o p H a b)
    (memRead : ∀ a b, Rd_entry_d a b MemOut ↔ M.mem a F ∧ M.mem b F ∧ Bl_edge_d (ZFC.models_zf_l ZC) ω c X B o p H a b) :
    ∃ w α₀ b b₀ o₀ p₀ V₀ W₀ T₀ F₀ d G EqRows MemRows : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain,
      w.val = ω ∧ α₀.val = α ∧ b.val = B ∧ b₀.val = B₀ ∧ o₀.val = o ∧ p₀.val = p ∧
      V₀.val = V ∧ W₀.val = W ∧ T₀.val = T ∧ F₀.val = F ∧ d.val = real ∧
      ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsOmega w ∧ Ep_alphabet_d α₀ b₀ V₀ o₀ p₀ ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w V₀ W₀ ∧
      ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).IsCartesianProduct (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) F₀ T₀ W₀ ∧
      Sharp_query_table_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w d G ∧ Sharp_row_relations_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) w α₀ b o₀ p₀ G F₀ EqRows MemRows ∧
      (∀ x y : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem x F₀ → ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem y F₀ →
        (Rd_entry_d x y EqRows ↔ Rd_entry_d x.val y.val EqOut)) ∧
      (∀ x y : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem x F₀ → ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem y F₀ →
        (Rd_entry_d x y MemRows ↔ Rd_entry_d x.val y.val MemOut)) := by
  let kpi := ZF.models_kpi_l (ZFC.models_zf_l ZC)
  let ZL := l_model_zf_l (ZFC.models_zf_l ZC)
  let KL := ZF.modelsKP ZL
  let e : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ he => Subtype.ext he
  have full (x : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain) (y : M.Domain) : M.mem y (e x) ↔ ∃ a, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem a x ∧ e a = y :=
    ⟨fun hy => ⟨⟨y, l_transitive_l kpi x.property hy⟩, hy, rfl⟩,
      fun ⟨_, hy, he⟩ => he ▸ hy⟩
  obtain_dep ⟨w, hwL, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l ZL)
  have sameω := (image_omega_kp_l e inj full ZL (ZF.modelsKP (ZFC.models_zf_l ZC)) hwL).eq_l (ZFC.models_zf_l ZC).1 hw
  change w.val = ω at sameω
  subst ω
  let x : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨X, l_layer_l kpi ⟨ha, layer⟩⟩
  let b : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨B, l_transitive_l kpi x.property weak.point⟩
  let α₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨α, l_ordinal_l kpi oa⟩
  let o₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨o, l_transitive_l kpi w.property oω⟩
  let p₀ : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨p, l_transitive_l kpi w.property pω⟩
  let d : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain := ⟨real, hreal⟩
  have point : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem b x := weak.point
  obtain_dep ⟨cs, RS, mdl₀, rRead⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) ZL ⟨b, point⟩
  have src₀ : Smem_d (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) cs x RS := ⟨mdl₀, rRead⟩
  obtain ⟨sameC, sameR⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 (image_smem_l e inj full KL (ZF.modelsKP (ZFC.models_zf_l ZC)) src₀) src
  change cs.val = c at sameC
  change RS.val = R at sameR
  subst c R
  obtainₛ b₀, bRead := ⟪b ∪ {b}⟫
  have baseValue (z : M.Domain) : M.mem z b₀.val ↔ M.mem z B ∨ z = B := by
    refine (full b₀ z).trans ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact ((bRead u).mp hu).elim Or.inl (fun h => Or.inr (congrArg e h))
    · rintro (hz | rfl)
      · obtain ⟨y, hy, rfl⟩ := (full b z).mp hz
        exact ⟨y, (bRead y).mpr (Or.inl hy), rfl⟩
      · exact ⟨b, (bRead b).mpr (Or.inr rfl), rfl⟩
  have baseEq := (ZFC.models_zf_l ZC).1.eq_of_same_members b₀.val B₀ (fun z => (baseValue z).trans (base z).symm)
  subst B₀
  have base₀ : ∀ z, ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem z b₀ → z = b := fun z hz =>
    ((bRead z).mp hz).elim (fun h => (empty z.val h).elim) id
  obtain_dep ⟨V₀, abc₀⟩ := bl_alphabet_l ZL α₀ b₀ o₀ p₀
    (fun h => abc.distinct (congrArg e h))
  have abc' := bl_row_alphabet_image_l ZL (ZFC.models_zf_l ZC) e inj full abc₀
  have sameV := (ZFC.models_zf_l ZC).1.eq_of_same_members V₀.val V (fun z => (abc'.read z).trans (abc.read z).symm)
  subst V
  obtain_dep ⟨W₀, words₀⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) ZL hwL V₀
  have words' := image_fseq_l ZL (ZFC.models_zf_l ZC) e inj full hwL hw words₀
  have sameW := (ZFC.models_zf_l ZC).1.eq_of_same_members W₀.val W (fun z => (words' z).trans (words z).symm)
  subst W
  obtain_dep ⟨C₀, codes₀⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC)))) ZL hwL
  have codes' := YesMetaZFC.SetTheory.Internal.image_scode_l e inj full ZL (ZFC.models_zf_l ZC) hwL hw codes₀
  have sameCodes := (ZFC.models_zf_l ZC).1.eq_of_same_members C₀.val C (fun z => (codes' z).trans (weak.codes z).symm)
  subst C
  obtainₛ T₀, labs := ⟪C₀ ×ₖ w⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))))
  have labs' := image_product_l (hEM := ZL.1) (hPM := KP.exists_pair KL)
    (hEN := (ZFC.models_zf_l ZC).1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ZC))) e inj full labs
  have sameT := (ZFC.models_zf_l ZC).1.eq_of_same_members T₀.val T (fun z => (labs' z).trans (weak.labels z).symm)
  subst T
  obtainₛ F₀, terms₀ := ⟪T₀ ×ₖ W₀⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l (ZFC.models_zf_l ZC))))
  have terms' := image_product_l (hEM := ZL.1) (hPM := KP.exists_pair KL)
    (hEN := (ZFC.models_zf_l ZC).1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ZC))) e inj full terms₀
  have sameF := (ZFC.models_zf_l ZC).1.eq_of_same_members F₀.val F (fun z => (terms' z).trans (terms z).symm)
  subst F
  have standard := (std_omega_acc_iff_l (ZF.modelsKP (ZFC.models_zf_l ZC)) hw).mp (wf.apply w.val)
  have stdL : Omega_std_d w := by
    intro n hn
    obtain_dep ⟨k, nk⟩ := standard n.val hn
    obtain_dep ⟨m, nm⟩ := num_exists_l KL k
    have same := num_unique_l (ZFC.models_zf_l ZC).1 (image_num_l e inj full ZL.1 (ZFC.models_zf_l ZC).1 nm) nk
    have hmn : m = n := Subtype.ext same
    exact ⟨k, hmn ▸ nm⟩
  have tr := jh_value_transitive_l kpi layer
  have BX : M.MemberSubset B X := fun z hz => (empty z hz).elim
  have B₀X : M.MemberSubset b₀.val X := fun z hz => ((base z).mp hz).elim (BX z) (fun h => h.symm ▸ weak.point)
  have compare {t u l w' k v : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).Domain} {f y z : M.Domain}
      (ht : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem t F₀) (hu : ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))).mem u F₀) (left : KPair_d ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) t l w') (right : KPair_d ((l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC)))) u k v)
      (place : Bl_place_d (ZFC.models_zf_l ZC) H f) (cw : Bl_covers_d p w'.val f) (cv : Bl_covers_d p v.val f)
      (wy : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) w.val cs.val X B o p l.val w'.val f y)
      (vz : Ep_eval_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) w.val cs.val X B o p k.val v.val f z) (member : Bool) :
      (if member then Rd_entry_d t.val u.val MemOut else Rd_entry_d t.val u.val EqOut) ↔
      (if member then M.mem y z else y = z) := by
    have left' := image_kpair_l e full left
    have right' := image_kpair_l e full right
    obtain_dep ⟨l₁, hl, w₁, hw', pair⟩ := (terms t.val).mp ht
    obtain_dep ⟨k₁, hk, v₁, hv, pair'⟩ := (terms u.val).mp hu
    obtain ⟨el, ew⟩ := kpair_injective_l M pair left'
    obtain ⟨ek, ev⟩ := kpair_injective_l M pair' right'
    subst l₁
    subst w₁
    subst k₁
    subst v₁
    obtain_dep ⟨s, hs⟩ := bl_row_decode_l (ZFC.models_zf_l ZC) hw src tr weak BX HX abc
      (fun q hq => (base q).mp hq) standard words hl hw'
    obtain_dep ⟨t₀, ht₀⟩ := bl_row_decode_l (ZFC.models_zf_l ZC) hw src tr weak BX HX abc
      (fun q hq => (base q).mp hq) standard words hk hv
    obtain ⟨eq, mem⟩ := bl_rows_atoms_l ZC hw card above ord oa en inc src tr weak BX HX cap
      family bp ind abc B₀X words left' right' hl hk hw' hv hs ht₀
    have cmp := sharp_row_original_atom_l ZC hw ord oa src tr weak BX HX cap family bp ind hs ht₀ place cw cv wy vz member
    cases member
    · exact (eqRead t.val u.val).trans ((and_iff_right ht).trans ((and_iff_right hu).trans (eq.trans cmp)))
    · exact (memRead t.val u.val).trans ((and_iff_right ht).trans ((and_iff_right hu).trans (mem.trans cmp)))
  have cover : M.MemberSubset w.val θ := fun n hn => card.1.transitive w.val above n hn
  obtain_dep ⟨G, EqRows, MemRows, table, rows, eqQuery, memQuery⟩ :=
    sharp_row_relations_image_l ZL (ZFC.models_zf_l ZC) e inj full (D := d) (EqOut := EqOut) (MemOut := MemOut)
      hwL hw stdL ((l_ordinal_iff_l kpi α₀).mpr oa)
      src₀ tr point empty HX ind code cover en inc abc₀ base₀ codes₀ labs words₀ terms₀ compare
  exact ⟨w, α₀, b, b₀, o₀, p₀, V₀, W₀, T₀, F₀, d, G, EqRows, MemRows,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hwL, abc₀, words₀, terms₀, table, rows, eqQuery, memQuery⟩

end YesMetaZFC.SetTheory.InnerModel
