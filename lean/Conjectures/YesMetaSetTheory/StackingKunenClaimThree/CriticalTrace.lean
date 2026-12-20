import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Collapse.NumericReference

/-! # Stacking Lemma 5.1，Claim 2 中的临界坐标与坍塌回读 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable (Z : M.Models ZF) {ω X R Y S c d π : M.Domain}
variable (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
variable (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
variable (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
variable (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
variable (ny : Nonempty {x // M.mem x Y})

include hw trY src dst map in
private theoremₛ stacking_fixed_trace_mem_l
    (ky : (rt_model_l Y ny).Models KP) {A D : M.Domain}
    (aX : M.mem A X) (dY : M.mem D Y) (sub : M.MemberSubset A D)
    (fixed : ∀ x, M.mem x D → Rd_entry_d x x π) :
    M.mem A Y := by
  obtain_dep ⟨B, bY, ab⟩ := map.1.1.2.2 A aX
  let K : (rt_model_l Y ny).Domain := ⟨D, dY⟩
  let L : (rt_model_l Y ny).Domain := ⟨B, bY⟩
  obtain ⟨C, read⟩ := KP.intersection_exists_d ky K L
  have eq : C.val = A := Z.1.eq_of_same_members C.val A fun x => by
    constructor
    · intro hx
      let p : (rt_model_l Y ny).Domain := ⟨x, trY C.val C.property x hx⟩
      obtain ⟨xD, xB⟩ := (read p).mp hx
      exact (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst (fixed x xD) ab).mpr xB
    · intro hx
      have xD := sub x hx
      let p : (rt_model_l Y ny).Domain := ⟨x, trY D dY x xD⟩
      exact (read p).mpr ⟨xD,
        (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst (fixed x xD) ab).mp hx⟩
  exact eq ▸ C.property

include hw trY src dst map in
/-- 用目标模型内部的交集实现 P(κ) ∩ X ⊆ Y。 -/
theoremₛ stacking_critical_subset_mem_l
    (ky : (rt_model_l Y ny).Models KP) {κ κImage A : M.Domain}
    (shift : Rd_entry_d κ κImage π) (above : M.mem κ κImage)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x π)
    (aX : M.mem A X) (sub : M.MemberSubset A κ) :
    M.mem A Y := by
  have κY := trY κImage (map.1.1.output_mem_of_pairMember shift) κ above
  exact stacking_fixed_trace_mem_l Z hw trY src dst map ny ky aX κY sub fixed

private theoremₛ stacking_pair_read_l (hE : Extensional M) {B : M.Domain}
    (tr : M.TransitiveSet B) (nb : Nonempty {x // M.mem x B})
    (p x y : (rt_model_l B nb).Domain)
    (code : KPair_d (rt_model_l B nb) p x y) :
    KPair_d M p.val x.val y.val := by
  let N := rt_model_l B nb
  let ρ : Env N 3 := ⟨fun i => [p, x, y].get i, fun _ => x⟩
  exact (kpair0_sat_l hE (image_env_l Subtype.val ρ) .newest (.bound 1) (.bound 2)).mp
    ((rt_model_delta_l tr nb (kpair0_delta_l (.newest : Term 3) (.bound 1) (.bound 2)) ρ).mp
      ((kpair0_sat_l (rt_model_ext_l hE tr nb) ρ .newest (.bound 1) (.bound 2)).mpr code))

private theoremₛ stacking_member_pair_l (hE : Extensional M) {B a b : M.Domain}
    (tr : M.TransitiveSet B) (nb : Nonempty {x // M.mem x B})
    (kb : (rt_model_l B nb).Models KP) (aB : M.mem a B) (bB : M.mem b B) :
    ∃ p, M.mem p B ∧ KPair_d M p a b := by
  obtain ⟨p, code⟩ := (kp_pair_l kb).total ⟨a, aB⟩ ⟨b, bB⟩
  exact ⟨p.val, p.property, stacking_pair_read_l hE tr nb p ⟨a, aB⟩ ⟨b, bB⟩ code⟩

include hw trX trY src dst map in
/-- 源模型在临界点上编码的关系属于目标模型。 -/
theoremₛ stacking_critical_relation_mem_l
    (nx : Nonempty {x // M.mem x X})
    (kx : (rt_model_l X nx).Models KP) (ky : (rt_model_l Y ny).Models KP)
    {κ D A : M.Domain} (κX : M.mem κ X)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x π)
    (pY : M.mem D Y)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D κ κ)
    (aX : M.mem A X)
    (rel : ∀ p, M.mem p A → ∃ i, M.mem i κ ∧ ∃ j, M.mem j κ ∧ KPair_d M p i j) :
    M.mem A Y := by
  have sub : M.MemberSubset A D := fun p hp => (product p).mpr (rel p hp)
  apply stacking_fixed_trace_mem_l Z hw trY src dst map ny ky aX pY sub
  intro p hp
  obtain_dep ⟨i, hi, j, hj, code⟩ := (product p).mp hp
  obtain_dep ⟨q, qX, qcode⟩ := stacking_member_pair_l Z.1 trX nx kx (trX κ κX i hi) (trX κ κX j hj)
  have pX : M.mem p X := kpair_unique_l M Z.1 qcode code ▸ qX
  exact map.fixed_pair_l Z hw trX trY src dst pX code (fixed i hi) (fixed j hj)

private theoremₛ stacking_iso_read_l (hE : Extensional M) {B : M.Domain}
    (tr : M.TransitiveSet B) (nb : Nonempty {x // M.mem x B})
    {A D H f : (rt_model_l B nb).Domain} (iso : Wc_iso_d A D H f) :
    Wc_iso_d A.val D.val H.val f.val := by
  let ρ : Env (rt_model_l B nb) 4 := ⟨fun i => [A, D, H, f].get i, fun _ => A⟩
  exact (wc_iso_sat_l hE (image_env_l Subtype.val ρ) ..).mp
    ((rt_model_delta_l tr nb (wc_iso_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp
      ((wc_iso_sat_l (rt_model_ext_l hE tr nb) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr iso))

include Z trY in
/-- 将同一关系在目标模型中坍塌。唯一性给出原集合和原枚举图的成员资格。 -/
theoremₛ stacking_collapse_mem_l
    (ky : (rt_model_l Y ny).Models KP) (sep : Sep_schema_d (rt_model_l Y ny))
    {A D H f : M.Domain} (aY : M.mem A Y) (dY : M.mem D Y)
    (iso : Wc_iso_d A D H f) : M.mem H Y ∧ M.mem f Y := by
  let N := rt_model_l Y ny
  let a : N.Domain := ⟨A, aY⟩
  let r : N.Domain := ⟨D, dY⟩
  have entry := rt_entry_l trY ny Z.1
  have wf : Wf_rel_d a r := by
    intro B sub nonempty
    have subV : M.MemberSubset B.val A := fun x hx => sub ⟨x, trY B.val B.property x hx⟩ hx
    have neV : ∃ x, M.mem x B.val := nonempty.elim fun x hx => ⟨x.val, hx⟩
    obtain_dep ⟨x, hx, least⟩ := iso.well_founded_l (ZF.modelsKP Z) B.val subV neV
    let t : N.Domain := ⟨x, trY B.val B.property x hx⟩
    exact ⟨t, hx, fun y hy hyt => least y.val hy ((entry y t r).mp hyt)⟩
  have ext : Wc_ext_d a r := by
    intro x hx y hy same
    apply Subtype.ext
    apply iso.extensional_l Z.1 x.val hx y.val hy
    intro z hz
    let t : N.Domain := ⟨z, trY A aY z hz⟩
    exact ((entry t x r).symm.trans (same t hz)).trans (entry t y r)
  obtain_dep ⟨B, g, collapse⟩ := wc_iso_exists_l ky sep wf ext
  have outer := stacking_iso_read_l Z.1 trY ny collapse
  exact ⟨outer.unique_l Z iso ▸ B.property, outer.graph_unique_l Z iso ▸ g.property⟩

private theoremₛ stacking_square_l (hE : Extensional M) {B κ : M.Domain}
    (tr : M.TransitiveSet B) (nb : Nonempty {x // M.mem x B})
    (kb : (rt_model_l B nb).Models KP) (κB : M.mem κ B) :
    ∃ D, M.mem D B ∧ ∀ p, M.mem p D ↔
      ∃ i, M.mem i κ ∧ ∃ j, M.mem j κ ∧ KPair_d M p i j := by
  let K : (rt_model_l B nb).Domain := ⟨κ, κB⟩
  obtainₛ D, product := ⟪K ×ₖ K⟫ via kb
  refine ⟨D.val, D.property, fun p => ⟨?_, ?_⟩⟩
  · intro hp
    let q : (rt_model_l B nb).Domain := ⟨p, tr D.val D.property p hp⟩
    obtain_dep ⟨i, hi, j, hj, code⟩ := (product q).mp hp
    exact ⟨i.val, hi, j.val, hj, stacking_pair_read_l hE tr nb q i j code⟩
  · rintro ⟨i, hi, j, hj, code⟩
    let a : (rt_model_l B nb).Domain := ⟨i, tr κ κB i hi⟩
    let b : (rt_model_l B nb).Domain := ⟨j, tr κ κB j hj⟩
    obtain ⟨q, pair⟩ := (kp_pair_l kb).total a b
    have eq := kpair_unique_l M hE (stacking_pair_read_l hE tr nb q a b pair) code
    exact eq ▸ (product q).mpr ⟨a, hi, b, hj, pair⟩

include hw trX trY src dst map in
/-- Stacking Lemma 5.1, Claim 2。由源内小传递载体生成成员矩阵，
    在目标内恢复其枚举，再由两个枚举构造实际的嵌入限制。 -/
theoremₛ stacking_kunen_restriction_l
    (nx : Nonempty {x // M.mem x X})
    (kx : (rt_model_l X nx).Models KP) (ky : (rt_model_l Y ny).Models KP)
    (sep : Sep_schema_d (rt_model_l Y ny))
    {κ κImage P Q : M.Domain} (κX : M.mem κ X) (pX : M.mem P X)
    (shift : Rd_entry_d κ κImage π) (above : M.mem κ κImage) (pImage : Rd_entry_d P Q π)
    (fixed : ∀ i, M.mem i κ → Rd_entry_d i i π)
    (transP : M.TransitiveSet P)
    (small : ∃ f : (rt_model_l X nx).Domain,
      (rt_model_l X nx).IsSetInjectionFromTo (kp_pair_l kx) f ⟨P, pX⟩ ⟨κ, κX⟩) :
    M.mem P Y ∧ ∃ h, M.mem h Y ∧ Fn0_d P Q h ∧
      ∀ x y, Rd_entry_d x y h ↔ M.mem x P ∧ Rd_entry_d x y π := by
  let L := rt_model_l X nx
  let N := rt_model_l Y ny
  let I := kp_pair_l (ZF.modelsKP Z)
  have κY := trY κImage (map.1.1.output_mem_of_pairMember shift) κ above
  have transP₀ : L.TransitiveSet ⟨P, pX⟩ :=
    fun a ha b hb => transP a.val ha b.val hb
  obtain_dep ⟨D, R₀, f, sub, rel, collapse⟩ := wc_numeric_exists_l kx transP₀ small
  have outer := stacking_iso_read_l Z.1 trX nx collapse
  have subD : M.MemberSubset D.val κ := fun i hi => sub ⟨i, trX D.val D.property i hi⟩ hi
  have dY := stacking_critical_subset_mem_l Z hw trY src dst map ny ky shift above fixed D.property subD
  obtain_dep ⟨S₀, sY, square⟩ := stacking_square_l Z.1 trY ny ky κY
  have bounded p (hp : M.mem p R₀.val) :
      ∃ i, M.mem i κ ∧ ∃ j, M.mem j κ ∧ KPair_d M p i j := by
    let q : L.Domain := ⟨p, trX R₀.val R₀.property p hp⟩
    obtain_dep ⟨i, j, pair⟩ := rel.1 q hp
    have ij := rel.2 i j ⟨q, pair, hp⟩
    exact ⟨i.val, sub i ij.1, j.val, sub j ij.2, stacking_pair_read_l Z.1 trX nx q i j pair⟩
  have rY := stacking_critical_relation_mem_l Z hw trX trY src dst map ny nx kx ky
    κX fixed sY (show M.IsCartesianProduct I S₀ κ κ from square) R₀.property bounded
  obtain ⟨pY, fY⟩ := stacking_collapse_mem_l Z trY ny ky sep dY rY outer
  obtain_dep ⟨g, gY, fg⟩ := map.1.1.2.2 f.val f.property
  obtain_dep ⟨D', _, dd⟩ := map.1.1.2.2 D.val D.property
  have gFn : Fn0_d D' Q g := (map.function_l Z hw trX trY src dst dd pImage fg).mp outer.function
  have coord x y (hx : M.mem x P) :
      (∃ i, M.mem i D.val ∧ Rd_entry_d i x f.val ∧ Rd_entry_d i y g) ↔ Rd_entry_d x y π := by
    constructor
    · rintro ⟨i, hi, ix, iy⟩
      obtain_dep ⟨w, _, xw⟩ := map.1.1.2.2 x (trX P pX x hx)
      have iw := (map.entry_l Z hw trX trY src dst (fixed i (subD i hi)) xw fg).mp ix
      exact (fn0_function_l (ZF.modelsKP Z) gFn).1.2 i w y iw iy ▸ xw
    · intro xy
      obtain_dep ⟨i, hi, ix⟩ := outer.onto x hx
      exact ⟨i, hi, ix, (map.entry_l Z hw trX trY src dst (fixed i (subD i hi)) xy fg).mp ix⟩
  let A : N.Domain := ⟨P, pY⟩
  let B : N.Domain := ⟨Q, map.1.1.output_mem_of_pairMember pImage⟩
  let E : N.Domain := ⟨D.val, dY⟩
  let F : N.Domain := ⟨f.val, fY⟩
  let G : N.Domain := ⟨g, gY⟩
  let ρ : Env N 3 := ⟨fun i => [E, F, G].get i, fun _ => A⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
        (rd_entry0_m .newest (.bound 1) (.bound 5)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let σ := S1_binary.of_delta0 φ
  have entry := rt_entry_l trY ny Z.1
  have reads (x y : N.Domain) (hx : M.mem x.val P) :
      σ.schema.denote ρ x y ↔ Rd_entry_d x.val y.val π := by
    have sat : σ.schema.denote ρ x y ↔
        ∃ i : N.Domain, N.mem i E ∧ Rd_entry_d i x F ∧ Rd_entry_d i y G := by
      rw [S1_binary.of_delta0_sat_l]
      simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
        rd_entry0_sat_l ky.1]
      rfl
    apply sat.trans
    apply Iff.trans _ (coord x.val y.val hx)
    exact ⟨fun ⟨i, hi, ix, iy⟩ => ⟨i.val, hi, (entry i x F).mp ix, (entry i y G).mp iy⟩,
      fun ⟨i, hi, ix, iy⟩ =>
        let j : N.Domain := ⟨i, trY D.val dY i hi⟩
        ⟨j, hi, (entry j x F).mpr ix, (entry j y G).mpr iy⟩⟩
  obtain_dep ⟨h, hFn, graph⟩ := s1_function_l ky σ ρ A B
    (fun x hx => by
      obtain_dep ⟨y, yY, xy⟩ := map.1.1.2.2 x.val (trX P pX x.val hx)
      exact ⟨⟨y, yY⟩, (reads x ⟨y, yY⟩ hx).mpr xy⟩)
    (fun x hx y z hxy hxz => Subtype.ext
      (map.1.1.1.2 x.val y.val z.val ((reads x y hx).mp hxy) ((reads x z hx).mp hxz)))
    (fun x hx y hxy => (map.member_l I Z hw src dst ((reads x y hx).mp hxy) pImage).mp hx)
  have hFnV := (rt_fn_l trY ny Z.1 A B h).mp hFn
  refine ⟨pY, h.val, h.property, hFnV, fun x y => ⟨?_, ?_⟩⟩
  · intro xy
    have bounds := rd_entry_transitive_l trY h.property xy
    let a : N.Domain := ⟨x, bounds.1⟩
    let b : N.Domain := ⟨y, bounds.2⟩
    obtain ⟨hx, sat⟩ := (graph a b).mp ((entry a b h).mpr xy)
    exact ⟨hx, (reads a b hx).mp sat⟩
  · rintro ⟨hx, xy⟩
    let a : N.Domain := ⟨x, trY P pY x hx⟩
    let b : N.Domain := ⟨y, map.1.1.output_mem_of_pairMember xy⟩
    exact (entry a b h).mp ((graph a b).mpr ⟨hx, (reads a b hx).mpr xy⟩)

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
