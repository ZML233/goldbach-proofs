import YesMetaZFC.Model.SetTheory.Internal.TruthImage
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model

/-! # The actual finite-program queries of a pure formula real -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u v

variable {M : Structure.{u}} {N : Structure.{v}}

variable (I : kpair_convention_l.Interpretation M) in
/-- The original program and assignment length select a bit of the given real. -/
set_predicate Sharp_query_d / sharp_query_m (ω D a n) in M using I :=
  ⟪n ∈ ω ∧ ∃ l F r q b, Sformula_d(ω, a, l, F, r) ∧ Sbound_d(F, n) ∧
    Sc_num_d(ω, a, q) ∧ Oc_pair_d(q, n, b) ∧ b ∈ D⟫

structure Sharp_query_table_d (I : kpair_convention_l.Interpretation M)
    (ω D G : M.Domain) : Prop where
  relation : M.IsSetRelation I G
  rows : ∀ a n, Rd_entry_d a n G ↔ Sharp_query_d I ω D a n

section Construction

variable (Z : M.Models ZF)

include Z in
/-- Separation on the actual product of all internal programs with the internal naturals. -/
theoremₛ sharp_query_table_exists_l {ω D : M.Domain} (hw : M.IsOmega ω) :
    ∃ G, Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G := by
  obtain_dep ⟨C, codes⟩ := scode_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw
  obtainₛ P, product := ⟪C ×ₖ ω⟫
  obtainₛ G, spec := ⟪p ∈ P | ∃ a n, KPair_d(p, a, n) ∧ Sharp_query_d(ω, D, a, n)⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨G, ⟨?_, fun a n => ⟨?_, ?_⟩⟩⟩
  · intro p hp
    obtain_dep ⟨_, a, n, pair, _⟩ := (spec p).mp hp
    exact ⟨a, n, pair⟩
  · rintro ⟨p, pair, hp⟩
    obtain_dep ⟨_, a', n', old, query⟩ := (spec p).mp hp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M old pair
    exact query
  · rintro ⟨hn, l, F, r, q, b, ha, bound, num, bit, mem⟩
    obtain_dep ⟨p, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total a n
    exact ⟨p, pair, (spec p).mpr
      ⟨(product p).mpr ⟨a, (codes a).mpr ⟨l, F, r, ha⟩, n, hn, pair⟩,
        a, n, pair, hn, l, F, r, q, b, ha, bound, num, bit, mem⟩⟩

include Z in
/-- Read a row using its exact original formula number, length and pairing bit. -/
theoremₛ Sharp_query_table_d.read_l {ω D G a l F r n q b : M.Domain}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G)
    (ha : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r) (hn : M.mem n ω) (bound : Sbound_d (kp_pair_l (ZF.modelsKP Z)) F n)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a q) (bit : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) q n b) :
    Rd_entry_d a n G ↔ M.mem b D := by
  refine (table.rows a n).trans ⟨?_, fun hb => ⟨hn, l, F, r, q, b, ha, bound, num, bit, hb⟩⟩
  rintro ⟨_, _, _, _, q', b', _, _, num', bit', hb⟩
  have eq := sc_num_unique_l (kp_pair_l (ZF.modelsKP Z)) Z num' num
  subst q'
  exact oc_pair_unique_l (kp_pair_l (ZF.modelsKP Z)) Z bit' bit ▸ hb

include Z in
theoremₛ Sharp_query_table_d.unique_l {ω D G H : M.Domain}
    (left : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (right : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D H) : G = H := by
  have transfer {G H p : M.Domain} (a : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G)
      (b : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D H) (hp : M.mem p G) : M.mem p H := by
    obtain_dep ⟨x, y, pair⟩ := a.relation p hp
    obtain_dep ⟨q, pair', hq⟩ := (b.rows x y).mpr ((a.rows x y).mp ⟨p, pair, hp⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ hq
  exact Z.1.eq_of_same_members G H (fun p => ⟨transfer left right, transfer right left⟩)

end Construction

section Image

variable (ZN : N.Models ZF) (Z : M.Models ZF)
variable (e : N.Domain → M.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)

include ZN Z ei ef

private theoremₛ sharp_query_sformula_up_l {ω a l F r : N.Domain}
    (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω)) (ha : Sformula_d (kp_pair_l (ZF.modelsKP ZN)) ω a l F r) :
    Sformula_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e a) (e l) (e F) (e r) :=
  ⟨image_kpair_l e ef ha.1, (Internal.image_sfm_l e ei ef ZN Z hw hw').mp ha.2.1,
    (image_member_l e ei ef).mpr ha.2.2⟩

/-- The canonical numbering of an internal formula uses the same finite computation
    along a member-full embedding. -/
theoremₛ sharp_query_sc_num_up_l {ω a z : N.Domain}
    (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω)) (num : Sc_num_d (kp_pair_l (ZF.modelsKP ZN)) ω a z) :
    Sc_num_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e a) (e z) := by
  obtain_dep ⟨l, F, r, G, c, ha, rows, seq, last⟩ := num
  have entry := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP ZN)) Z.1
  have node {d w : N.Domain} (h : Sc_node_d (kp_pair_l (ZF.modelsKP ZN)) d w) : Sc_node_d (kp_pair_l (ZF.modelsKP Z)) (e d) (e w) := by
    obtain_dep ⟨k, p, i, j, t, kd, ij, it, kw⟩ := h
    exact ⟨e k, e p, e i, e j, e t, image_kpair_l e ef kd, image_kpair_l e ef ij,
      oc_pair_image_l ZN Z e ei ef it, oc_pair_image_l ZN Z e ei ef kw⟩
  have rows' : Sc_rows_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e l) (e F) (e G) := by
    refine ⟨image_function_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z))
      e ei ef rows.1, fun i w => ⟨?_, ?_⟩⟩
    · intro iw
      have preimage : ∃ j v : N.Domain, Entry_d N j v G ∧ e j = i ∧ e v = w :=
        (image_entries_l e ef rows.1.1.1 i w).mp iw
      obtain_dep ⟨j, v, jv, rfl, rfl⟩ := preimage
      obtain_dep ⟨hj, d, jd, dv⟩ := (rows.2 j v).mp jv
      exact ⟨(image_member_l e ei ef).mpr hj, e d, (entry j d F).mp jd, node dv⟩
    · rintro ⟨hi, d, id, dw⟩
      have relF : ∀ p, N.mem p F → ∃ a b, KPair_d N p a b := (ha.2.1.2.1).2.1.1
      have preimage : ∃ j b : N.Domain, Entry_d N j b F ∧ e j = i ∧ e b = d :=
        (image_entries_l e ef relF i d).mp id
      obtain_dep ⟨j, b, jb, rfl, rfl⟩ := preimage
      obtain_dep ⟨v, _, jv⟩ := rows.1.2.2 j ((image_member_l e ei ef).mp hi)
      obtain_dep ⟨_, b', jb', bv⟩ := (rows.2 j v).mp jv
      have eq := ha.2.1.2.1.2.1.2 j b b' jb jb'
      subst b'
      exact sc_node_unique_l (kp_pair_l (ZF.modelsKP Z)) Z (node bv) dw ▸ (entry j v G).mp jv
  exact ⟨e l, e F, e r, e G, e c, sharp_query_sformula_up_l ZN Z e ei ef hw hw' ha,
    rows', oc_seq_image_l ZN Z e ei ef hw seq, oc_pair_image_l ZN Z e ei ef last⟩

/-- The two models interpret the same actual relation, including completeness on
ambient formula programs. Only the formula structure and finite recursion are transported. -/
theoremₛ Sharp_query_table_d.image_l {ω D G : N.Domain}
    (hw : N.IsOmega ω) (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP ZN)) ω D G) :
    Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e D) (e G) := by
  have hw' := image_omega_kp_l e ei ef ZN (ZF.modelsKP Z) hw
  have entry := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP ZN)) Z.1
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := (ef G q).mp hq
    obtain_dep ⟨a, n, pair⟩ := table.relation p hp
    exact ⟨e a, e n, image_kpair_l e ef pair⟩
  intro a n
  constructor
  · intro edge
    have preimage : ∃ a₀ n₀ : N.Domain, Entry_d N a₀ n₀ G ∧ e a₀ = a ∧ e n₀ = n :=
      (image_entries_l e ef table.relation a n).mp edge
    obtain_dep ⟨a₀, n₀, edge₀, rfl, rfl⟩ := preimage
    obtain_dep ⟨hn, l, F, r, q, b, ha, bound, num, bit, hb⟩ := (table.rows a₀ n₀).mp edge₀
    exact ⟨(image_member_l e ei ef).mpr hn, e l, e F, e r, e q, e b,
      sharp_query_sformula_up_l ZN Z e ei ef hw hw' ha,
      image_sbound_l e ei ef ZN Z hw' ha.2.1 hn bound,
      sharp_query_sc_num_up_l ZN Z e ei ef hw hw' num,
      oc_pair_image_l ZN Z e ei ef bit, (image_member_l e ei ef).mpr hb⟩
  · rintro ⟨hn, l, F, r, q, b, ha, bound, num, bit, hb⟩
    obtain ⟨n₀, hn₀, rfl⟩ := (ef ω n).mp hn
    obtain_dep ⟨l₀, F₀, prog, rfl, rfl⟩ := image_sfm_pull_l e ei ef ZN Z hw hw' ha.2.1
    obtain ⟨r₀, hr₀, rfl⟩ := (ef l₀ r).mp ha.2.2
    obtain_dep ⟨a₀, pair₀⟩ := ((kp_pair_l (ZF.modelsKP ZN))).total F₀ r₀
    have ha₀ : Sformula_d (kp_pair_l (ZF.modelsKP ZN)) ω a₀ l₀ F₀ r₀ := ⟨pair₀, prog, hr₀⟩
    have eqA := kpair_unique_l M Z.1 (image_kpair_l e ef pair₀) ha.1
    subst a
    have bound₀ : Sbound_d (kp_pair_l (ZF.modelsKP ZN)) F₀ n₀ := by
      rintro j i k ⟨d, o, p, jd, dop, pik⟩
      have hk := bound (e j) (e i) (e k)
        ⟨e d, e o, e p, (entry j d F₀).mp jd, image_kpair_l e ef dop, image_kpair_l e ef pik⟩
      exact ⟨(image_member_l e ei ef).mp hk.1, (image_member_l e ei ef).mp hk.2⟩
    obtain_dep ⟨q₀, num₀⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP ZN)) ZN hw ha₀
    have eqQ := sc_num_unique_l (kp_pair_l (ZF.modelsKP Z)) Z (sharp_query_sc_num_up_l ZN Z e ei ef hw hw' num₀) num
    subst q
    obtain_dep ⟨b₀, bit₀⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP ZN)) ZN
      (hw.members_areOrdinals (ZF.modelsKP ZN) q₀ (sc_num_natural_l (kp_pair_l (ZF.modelsKP ZN)) ZN hw num₀))
      (hw.members_areOrdinals (ZF.modelsKP ZN) n₀ hn₀)
    have eqB := oc_pair_unique_l (kp_pair_l (ZF.modelsKP Z)) Z (oc_pair_image_l ZN Z e ei ef bit₀) bit
    have hb₀ : N.mem b₀ D := (image_member_l e ei ef).mp (eqB.symm ▸ hb)
    exact (entry a₀ n₀ G).mp ((table.rows a₀ n₀).mpr
      ⟨hn₀, l₀, F₀, r₀, q₀, b₀, ha₀, bound₀, num₀, bit₀, hb₀⟩)

end Image

variable (Z : M.Models ZF)

/-- The actual relation built inside (l_model_l (ZF.models_kpi_l Z)) reads every ambient query of the same real. -/
theoremₛ sharp_query_table_constructible_l {ω D : M.Domain}
    (hw : M.IsOmega ω) (hD : L_d D) :
    ∃ w d G : ((l_model_l (ZF.models_kpi_l Z))).Domain, w.val = ω ∧ d.val = D ∧
      ((l_model_l (ZF.models_kpi_l Z))).IsOmega w ∧ Sharp_query_table_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) w d G ∧ Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G.val := by
  let ZL := l_model_zf_l Z
  let e : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full (a : ((l_model_l (ZF.models_kpi_l Z))).Domain) (y : M.Domain) :
      M.mem y (e a) ↔ ∃ x, ((l_model_l (ZF.models_kpi_l Z))).mem x a ∧ e x = y :=
    ⟨fun hy => ⟨⟨y, l_transitive_l (ZF.models_kpi_l Z) a.property hy⟩, hy, rfl⟩,
      fun ⟨_, hx, eq⟩ => eq ▸ hx⟩
  let d : ((l_model_l (ZF.models_kpi_l Z))).Domain := ⟨D, hD⟩
  obtain_dep ⟨w, hwL, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l ZL)
  have same := (image_omega_kp_l e inj full ZL (ZF.modelsKP Z) hwL).eq_l Z.1 hw
  obtain_dep ⟨G, table⟩ := sharp_query_table_exists_l ZL hwL (D := d)
  have outer := table.image_l ZL Z e inj full hwL
  exact ⟨w, d, G, same, rfl, hwL, table, same ▸ outer⟩

/-- The ambient construction and the construction in (l_model_l (ZF.models_kpi_l Z)) give the same set. -/
theoremₛ Sharp_query_table_d.constructible_l {ω D G : M.Domain}
    (table : Sharp_query_table_d (kp_pair_l (ZF.modelsKP Z)) ω D G) (hw : M.IsOmega ω) (hD : L_d D) : L_d G := by
  obtain_dep ⟨_, _, G₀, _, _, _, _, outer⟩ := sharp_query_table_constructible_l Z hw hD
  exact (table.unique_l Z outer).symm ▸ G₀.property

end YesMetaZFC.SetTheory.InnerModel
