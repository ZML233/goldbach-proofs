import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 同一分支的两个传递极限锥 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一树枝的传递极限呈示及其实际入腿图唯一。 -/
theoremₛ It_cone_d.transitive_unique_l
    {ω α T Q G B d N W P d' Y V P'}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G)
    (branch : It_branch_d α T B) (nonempty : ∃ i, M.mem i B)
    (left : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (right : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d' Y V P') (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y V) (ty : M.TransitiveSet Y) :
    d = d' ∧ N = Y ∧ W = V ∧ P = P' := by
  obtain_dep ⟨L, A, p, H, R, q, c, C, S, _, system, elementary, limit, model⟩ :=
    it_branch_data_l Z hw diagram branch nonempty
  obtain_dep ⟨u, hu, readU⟩ := it_embedding_factor_l Z hw diagram branch.subset system elementary limit model
    left.toIt_embedding_d
  obtain_dep ⟨v, hv, readV⟩ := it_embedding_factor_l Z hw diagram branch.subset system elementary limit model
    right.toIt_embedding_d
  have tagged i x (hi : M.mem i B) {e X R'} (row : Rd_entry_d i e Q) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e X R')
      (hx : M.mem x X) : ∃ a z, KPair_d M a i x ∧ Rd_entry_d a z q := by
    obtain_dep ⟨a, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i x
    have ha := (system.tags.nodes a).mpr ⟨i, x, hi, pair, e, X, R', row, mx.1, hx⟩
    obtain_dep ⟨z, _, az⟩ := limit.projection.2.1 a ha
    exact ⟨a, z, pair, az⟩
  have ontoN : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) u C N := by
    intro y hy
    obtain_dep ⟨i, f, x, hf, xy⟩ := left.cover y hy
    have hi := (left.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨e, X, R', row, mx⟩ := diagram.model_l Z (branch.subset i hi)
    have map := left.elementary i f e X R' hf row mx
    obtain_dep ⟨a, z, pair, az⟩ := tagged i x hi row mx (map.1.1.input_mem_of_pairMember xy)
    exact ⟨z, (limit.projection.bound_l az).2, readU a i x f z y pair hf az xy⟩
  have ontoY y (hy : M.mem y Y) : ∃ z, M.mem z C ∧ Rd_entry_d z y v := by
    obtain_dep ⟨i, f, x, hf, xy⟩ := right.cover y hy
    have hi := (right.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨e, X, R', row, mx⟩ := diagram.model_l Z (branch.subset i hi)
    have map := right.elementary i f e X R' hf row mx
    obtain_dep ⟨a, z, pair, az⟩ := tagged i x hi row mx (map.1.1.input_mem_of_pairMember xy)
    exact ⟨z, (limit.projection.bound_l az).2, readV a i x f z y pair hf az xy⟩
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) u C N := ⟨hu.1, ontoN⟩
  obtainₛ inv, inverse, invRead := ⟪invₛ(u)⟫ via bij
  have invMap := smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z hw mn.1 model inverse (fun x y a b xa yb =>
    (hu.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hw model mn.1 ((invRead x a).mp xa) ((invRead y b).mp yb)).symm)
  obtain_dep ⟨t, map, readT⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z invMap hv
  have compare z x y (zx : Rd_entry_d z x u) (zy : Rd_entry_d z y v) : Rd_entry_d x y t :=
    (readT x y).mpr ⟨hu.1.1.output_mem_of_pairMember zx, z, (invRead x z).mpr zx, zy⟩
  have cover y (hy : M.mem y Y) : ∃ x, Rd_entry_d x y t := by
    obtain_dep ⟨z, hz, zy⟩ := ontoY y hy
    obtain_dep ⟨x, _, zx⟩ := hu.1.1.2.2 z hz
    exact ⟨x, compare z x y zx zy⟩
  obtain_dep ⟨sub, fixed⟩ := mem_embedding_fixed_l Z tn map.1
    (fun _ _ _ _ xu yv => map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mn my xu yv) ty cover
  have same := Z.1.eq_of_same_members N Y (fun x => ⟨fun hx => by
    obtain_dep ⟨y, hy, xy⟩ := map.1.1.2.2 x hx
    exact (map.1.2 x y y xy (fixed y hy)).symm ▸ hy, sub x⟩)
  subst Y
  obtain ⟨rfl, rfl⟩ := smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 mn my
  have legEq i f g (hf : Rd_entry_d i f P) (hg : Rd_entry_d i g P') : f = g := by
    have hi := (left.domain i).mpr ⟨f, hf⟩
    obtain_dep ⟨e, X, R', row, mx⟩ := diagram.model_l Z (branch.subset i hi)
    have l := left.elementary i f e X R' hf row mx
    have r := right.elementary i g e X R' hg row mx
    apply (fn0_of_function_l (ZF.modelsKP Z) l.1.1).ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) r.1.1)
    intro x hx
    obtain_dep ⟨y, hy, xy⟩ := l.1.1.2.2 x hx
    obtain_dep ⟨w, _, xw⟩ := r.1.1.2.2 x hx
    obtain_dep ⟨a, z, pair, az⟩ := tagged i x hi row mx hx
    have yw := compare z y w (readU a i x f z y pair hf az xy) (readV a i x g z w pair hg az xw)
    have eq := map.1.1.1.2 y y w (fixed y hy) yw
    exact ⟨y, xy, eq.symm ▸ xw⟩
  have sameLegs i f : Rd_entry_d i f P ↔ Rd_entry_d i f P' := by
    constructor
    · intro hf
      obtain_dep ⟨g, hg⟩ := (right.domain i).mp ((left.domain i).mpr ⟨f, hf⟩)
      exact (legEq i f g hf hg).symm ▸ hg
    · intro hf
      obtain_dep ⟨g, hg⟩ := (left.domain i).mp ((right.domain i).mpr ⟨f, hf⟩)
      exact legEq i g f hg hf ▸ hg
  exact ⟨rfl, rfl, rfl, Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := (kp_pair_l (ZF.modelsKP Z))) Z.1
    left.function.1 right.function.1 sameLegs⟩

end YesMetaZFC.SetTheory.LargeCardinal
