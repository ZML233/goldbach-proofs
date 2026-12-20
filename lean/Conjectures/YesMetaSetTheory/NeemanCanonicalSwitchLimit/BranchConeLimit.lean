import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor

/-! # 从覆盖锥读出树枝的实际直极限

用原阶段的带标号元素构造系统。每个代表的极限值由同一张锥图
逐项给出。相容性和各腿的单射性识别过渡关系，初等性识别阶段内关系。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 任何覆盖目标的实际初等锥在其带标号阶段系统上实现直接极限。 -/
theoremₛ It_cone_d.direct_limit_l {ω α T Q G B L d N W P}
    (hω : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P)
    (inside : M.MemberSubset B α) (directed : Di_order_d B L)
    (orderRead : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) :
    ∃ A p H R q, It_system_d B L Q G A p H R ∧ Di_limit_d A p H R q N W ∧
      ∀ a i x y, KPair_d M a i x →
        (Rd_entry_d a y q ↔ M.mem a A ∧ ∃ f, Rd_entry_d i f P ∧ Rd_entry_d x y f) := by
  obtain_dep ⟨A, p, H, R, system⟩ := it_system_l Z hω diagram directed inside orderRead
  obtain_dep ⟨D, family⟩ := diagram.family_l Z
  obtain_dep ⟨q, fn, spec, compatible⟩ :=
    (cone.toIt_embedding_d.realizer_l Z hω).map_l Z diagram inside system
  have read a i x y (pair : KPair_d M a i x) :
      Rd_entry_d a y q ↔ M.mem a A ∧ ∃ f, Rd_entry_d i f P ∧ Rd_entry_d x y f := by
    refine (spec a y).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
    · rintro ⟨j, z, f, pair', hf, hzy⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨f, hf, hzy⟩
    · rintro ⟨f, hf, hxy⟩
      exact ⟨i, x, f, pair, hf, hxy⟩
  have value {a i x y f} (pair : KPair_d M a i x)
      (ay : Rd_entry_d a y q) (hf : Rd_entry_d i f P) : Rd_entry_d x y f := by
    obtain_dep ⟨_, g, hg, hxy⟩ := (read a i x y pair).mp ay
    exact cone.function.2 i g f hg hf ▸ hxy
  have range y : M.mem y N ↔ ∃ a, Rd_entry_d a y q := by
    constructor
    · intro hy
      obtain_dep ⟨i, f, x, hf, hxy⟩ := cone.cover y hy
      have hi := (cone.domain i).mpr ⟨f, hf⟩
      obtain_dep ⟨c, X, S, hc, mx⟩ := diagram.model_l Z (inside i hi)
      have leg := cone.elementary i f c X S hf hc mx
      obtain_dep ⟨a, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i x
      have ha := (system.tags.nodes a).mpr ⟨i, x, hi, pair,
        (ep_at_read_l family hc mx.1).mpr (leg.1.1.input_mem_of_pairMember hxy)⟩
      exact ⟨a, (read a i x y pair).mpr ⟨ha, f, hf, hxy⟩⟩
    · rintro ⟨a, ay⟩
      exact (fn.bound_l ay).2
  have transition a b i j x y (ai : Rd_entry_d a i p) (bj : Rd_entry_d b j p)
      (ax : Rd_entry_d a x q) (by' : Rd_entry_d b y q) :
      Rd_entry_d a b H ↔ Rd_entry_d i j L ∧ x = y := by
    constructor
    · intro ab
      exact ⟨system.system.forward a b i j ai bj ab, compatible a b x y ab ax by'⟩
    · rintro ⟨ij, hxy⟩
      obtain_dep ⟨u, pa, _⟩ := system.tags.label_l ai
      obtain_dep ⟨v, pb, _⟩ := system.tags.label_l bj
      obtain_dep ⟨hi, hj, edge⟩ := (orderRead i j).mp ij
      obtain_dep ⟨g, hg⟩ := diagram.map_l Z edge
      obtain_dep ⟨c, X, S, hc, mx⟩ := diagram.model_l Z (inside i hi)
      obtain_dep ⟨e, Y, U, he, my⟩ := diagram.model_l Z (inside j hj)
      obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
      obtain_dep ⟨k, hk⟩ := (cone.domain j).mp hj
      have ux := value pa ax hf
      have vy := value pb by' hk
      have legI := cone.elementary i f c X S hf hc mx
      have legJ := cone.elementary j k e Y U hk he my
      have move := diagram.elementary i j g c X S e Y U hg hc he mx my
      obtain_dep ⟨z, hz, uz⟩ := move.1.1.2.2 u (legI.1.1.input_mem_of_pairMember ux)
      obtain_dep ⟨t, _, zt⟩ := legJ.1.1.2.2 z hz
      have tx := legI.1.1.1.2 u t x (cone.commute i j g f k hg hf hk u z t uz zt) ux
      have zv := legJ.1.2 z v y ((tx.trans hxy) ▸ zt) vy
      exact (system.arrows a b i j u v pa pb).mpr
        ⟨(fn.bound_l ax).1, (fn.bound_l by').1, g, hg, zv ▸ uz⟩
  have relation a b i j x y (ai : Rd_entry_d a i p) (bj : Rd_entry_d b j p)
      (ax : Rd_entry_d a x q) (by' : Rd_entry_d b y q) :
      Rd_entry_d a b R ↔ i = j ∧ Rd_entry_d x y W := by
    have same (ij : i = j) : Rd_entry_d a b R ↔ Rd_entry_d x y W := by
      subst j
      obtain_dep ⟨u, pa, _⟩ := system.tags.label_l ai
      obtain_dep ⟨v, pb, _⟩ := system.tags.label_l bj
      have hi := (system.system.index.bound_l ai).2
      obtain_dep ⟨c, X, S, hc, mx⟩ := diagram.model_l Z (inside i hi)
      obtain_dep ⟨f, hf⟩ := (cone.domain i).mp hi
      have leg := cone.elementary i f c X S hf hc mx
      refine (system.tags.relation_l pa pb).trans ?_
      exact ((and_iff_right (fn.bound_l ax).1).trans (and_iff_right (fn.bound_l by').1)).trans
        ((ep_rel_read_l family hc mx.1).trans
          (leg.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx cone.model (value pa ax hf) (value pb by' hf)))
    constructor
    · intro ab
      obtain_dep ⟨k, ak, bk⟩ := system.system.locality a b ab
      have ik := (fn0_function_l (ZF.modelsKP Z) system.system.index).1.2 a i k ai ak
      have jk := (fn0_function_l (ZF.modelsKP Z) system.system.index).1.2 b j k bj bk
      exact ⟨ik.trans jk.symm, (same (ik.trans jk.symm)).mp ab⟩
    · rintro ⟨ij, xy⟩
      exact (same ij).mpr xy
  exact ⟨A, p, H, R, q, system,
    di_cone_limit_l system.system fn range transition relation cone.model.2.2.2 cone.model.2.2.1, read⟩

end YesMetaZFC.SetTheory.LargeCardinal

