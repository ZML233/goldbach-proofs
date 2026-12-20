import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Padding

/-! # 良基枝上逐阶段固定序数

若从某一阶段起，每条直接后继边都固定给定序数界以下的序数，
则较长的迭代映射也固定这些序数。极限步读实际直极限的覆盖性。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate It_tail_moves_ordinal_d / it_tail_moves_ordinal_m (G a j x) in M using Z.1 :=
  ⟪∃ f y, it_map_sat_l(G, a, j, f) ∧ rd_entry0_sat_l(x, y, f) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

/-- 枝上最小的移动序数与移动它的最早阶段不能存在。 -/
theoremₛ It_tree_core_d.fix_branch_ordinals_l {ω c₀ α T Q G E B a c X R μ}
    (tree : It_tree_core_d Z ω c₀ α T Q G E) (branch : It_branch_d α T B)
    (ha : M.mem a B) (row : Rd_entry_d a c Q)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (trans : M.TransitiveSet X)
    (stages : ∀ i d, M.mem i B → Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (ord : M.IsOrdinal μ) (low : M.MemberSubset μ X)
    (successorFixed : ∀ i j n f x, M.mem i B → M.mem j B → (a = i ∨ M.mem a i) →
      M.SuccessorOf j n → It_pred_d T i j → It_map_d G i j f → M.mem x μ → Rd_entry_d x x f) :
    ∀ j f x, M.mem j B → It_map_d G a j f → M.mem x μ → Rd_entry_d x x f := by
  classical
  let diagram := tree.diagram
  let order := diagram.order
  let K := ZF.modelsKP Z
  obtainₛ D, members := ⟪x ∈ μ | ∃ j ∈ B, It_tail_moves_ordinal_d(G, a, j, x)⟫
  have empty : ¬ ∃ x, M.mem x D := by
    intro nonempty
    obtain_dep ⟨x, hxD, leastX⟩ := ord.least_eq_l Z.1 (fun x hx => ((members x).mp hx).1) nonempty
    obtain_dep ⟨hx, j₀, hj₀, moves₀⟩ := (members x).mp hxD
    obtainₛ C, moved := ⟪j ∈ B | It_tail_moves_ordinal_d(G, a, j, x)⟫
    obtain_dep ⟨j, hjC, leastJ⟩ := order.ordinal.least_eq_l Z.1
      (fun j hj => branch.subset j ((moved j).mp hj).1) ⟨j₀, (moved j₀).mpr ⟨hj₀, moves₀⟩⟩
    obtain_dep ⟨hj, f, y, af, xy, different⟩ := (moved j).mp hjC
    have before {i e z} (hi : M.mem i B) (hij : M.mem i j) (edge : It_map_d G a i e)
        (value : Rd_entry_d x z e) : z = x := by
      apply Classical.byContradiction
      intro ne
      have bad := (moved i).mpr ⟨hi, e, z, edge, value, fun h => ne h.symm⟩
      rcases leastJ i bad with eq | ji
      · exact KP.mem_irrefl_d K j (eq.symm ▸ hij)
      · exact KP.mem_irrefl_d K j ((order.ordinal.mem (branch.subset j hj)).transitive i hij j ji)
    have smaller {v i e z} (hvx : M.mem v x) (hi : M.mem i B) (edge : It_map_d G a i e)
        (value : Rd_entry_d v z e) : z = v := by
      apply Classical.byContradiction
      intro ne
      have bad := (members v).mpr ⟨ord.transitive x hx v hvx,
        i, hi, e, z, edge, value, fun h => ne h.symm⟩
      rcases leastX v bad with eq | xv
      · exact KP.mem_irrefl_d K x (eq.symm ▸ hvx)
      · exact KP.mem_irrefl_d K x ((ord.mem hx).transitive v hvx x xv)
    rcases order.forward a j (diagram.map_bound_l Z af) with eq | aj
    · subst j
      exact different (diagram.identity a f af x y xy)
    have hjα := branch.subset j hj
    rcases (order.ordinal.mem hjα).classify Z.1 with none | ⟨n, _, succ⟩ | limit
    · exact none a aj
    · obtain_dep ⟨i, pred⟩ := order.predecessor n j hjα succ
      have hiα := order.ordinal.transitive j hjα i pred.1
      have ij := (pred.2 i).mpr (Or.inr (order.refl i hiα))
      have hi := branch.down i j ij hj
      have ai := ((pred.2 a).mp (diagram.map_bound_l Z af)).elim
        (fun eq => (KP.mem_irrefl_d K a (eq.symm ▸ aj)).elim) id
      obtain_dep ⟨d, Y, S, hd, mi⟩ := diagram.model_l Z hiα
      obtain_dep ⟨e, he⟩ := diagram.map_l Z ai
      have map := diagram.elementary a i e c X R d Y S he row hd model.1 mi
      obtain_dep ⟨z, _, xz⟩ := map.1.1.2.2 x (low x hx)
      have xx : Rd_entry_d x x e := (before hi pred.1 he xz) ▸ xz
      obtain_dep ⟨g, hg⟩ := diagram.map_l Z ij
      have gg := successorFixed i j n g x hi hj (order.forward a i ai) succ pred hg hx
      obtain_dep ⟨d', Y', S', hd', mj⟩ := diagram.model_l Z hjα
      have fMap := diagram.elementary a j f c X R d' Y' S' af row hd' model.1 mj
      exact different (fMap.1.1.1.2 x x y (diagram.comp a i j e g f he hg af x x x xx gg) xy)
    · obtain_dep ⟨d, hd⟩ := (diagram.model_domain j).mp hjα
      obtain_dep ⟨Y, S, my, ty⟩ := stages j d hj hd
      have fMap := diagram.elementary a j f c X R d Y S af row hd model.1 my.1
      have ox := ord.mem hx
      have oy := fMap.ordinal_l Z tree.omega trans ty model my xy ox
      have le := fMap.ordinal_le_l Z tree.omega trans ty model my xy ox
      have lt : M.mem x y := by
        rcases KP.ordinal_trichotomy_l K ox oy with eq | lt | gt
        · exact (different eq).elim
        · exact lt
        · exact (KP.mem_irrefl_d K y (le y gt)).elim
      obtain_dep ⟨i, hij, ij, g, hg, v, vx⟩ := tree.limits j hjα limit d Y S hd my.1.1 x
        (ty y (fMap.1.1.output_mem_of_pairMember xy) x lt)
      have owner : ∃ k h w, M.mem k B ∧ M.mem k j ∧ Rd_entry_d a k T ∧
          It_map_d G k j h ∧ Rd_entry_d w x h := by
        rcases order.chain a i j (diagram.map_bound_l Z af) ij with ai | ia
        · exact ⟨i, g, v, branch.down i j ij hj, hij, ai, hg, vx⟩
        · obtain_dep ⟨i₀, U, V, ri, mi⟩ := diagram.model_l Z (order.bound i a ia).1
          obtain_dep ⟨e, he⟩ := diagram.map_l Z ia
          have ei := diagram.elementary i a e i₀ U V c X R he ri row mi model.1
          have gi := diagram.elementary i j g i₀ U V d Y S hg ri hd mi my.1
          obtain_dep ⟨w, _, vw⟩ := ei.1.1.2.2 v (gi.1.1.input_mem_of_pairMember vx)
          obtain_dep ⟨z, _, wz⟩ := fMap.1.1.2.2 w (ei.1.1.output_mem_of_pairMember vw)
          have eq := gi.1.1.1.2 v z x (diagram.comp i a j e f g he af hg v w z vw wz) vx
          exact ⟨a, f, w, ha, aj, order.refl a (branch.subset a ha), af, eq ▸ wz⟩
      obtain_dep ⟨k, h, w, hk, kj, ak, kh, wx⟩ := owner
      obtain_dep ⟨aₖ, rk⟩ := (diagram.model_domain k).mp (branch.subset k hk)
      obtain_dep ⟨Xₖ, Rₖ, mk, _⟩ := stages k aₖ hk rk
      obtain_dep ⟨e, he⟩ := diagram.map_l Z ak
      have ek := diagram.elementary a k e c X R aₖ Xₖ Rₖ he row rk model.1 mk.1
      have hMap := diagram.elementary k j h aₖ Xₖ Rₖ d Y S kh rk hd mk.1 my.1
      obtain_dep ⟨z, _, xz⟩ := ek.1.1.2.2 x (low x hx)
      have xx : Rd_entry_d x x e := (before hk kj he xz) ▸ xz
      obtain_dep ⟨y', _, xy'⟩ := hMap.1.1.2.2 x (ek.1.1.output_mem_of_pairMember xx)
      have ee := fMap.1.1.1.2 x y' y (diagram.comp a k j e h f he kh af x x y' xx xy') xy
      have wx' := (hMap.member_l (kp_pair_l K) Z tree.omega mk my wx (ee ▸ xy')).mpr lt
      obtain_dep ⟨w₀, _, ww₀⟩ := ek.1.1.2.2 w (low w (ord.transitive x hx w wx'))
      have ww : Rd_entry_d w w e := (smaller wx' hk he ww₀) ▸ ww₀
      have w' := diagram.comp a k j e h f he kh af w w x ww wx
      exact KP.mem_irrefl_d K x ((smaller wx' hj af w').symm ▸ wx')
  intro j f x hj af hx
  obtain_dep ⟨d, Y, S, hd, my⟩ := diagram.model_l Z (branch.subset j hj)
  have map := diagram.elementary a j f c X R d Y S af row hd model.1 my
  obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (low x hx)
  have equal : x = y := by
    apply Classical.byContradiction
    intro different
    exact empty ⟨x, (members x).mpr ⟨hx, j, hj, f, y, af, xy, different⟩⟩
  exact equal.symm ▸ xy

/-- 同一固定性保持到良基共尾枝的实际传递极限。 -/
theoremₛ It_tree_core_d.fix_branch_cone_ordinals_l {ω c₀ α T Q G E B a c X R μ d N W P}
    (tree : It_tree_core_d Z ω c₀ α T Q G E) (branch : It_branch_d α T B)
    (ha : M.mem a B) (row : Rd_entry_d a c Q)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (trans : M.TransitiveSet X)
    (stages : ∀ i b, M.mem i B → Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (ord : M.IsOrdinal μ) (low : M.MemberSubset μ X)
    (successorFixed : ∀ i j n f x, M.mem i B → M.mem j B → (a = i ∨ M.mem a i) →
      M.SuccessorOf j n → It_pred_d T i j → It_map_d G i j f → M.mem x μ → Rd_entry_d x x f)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P) :
    ∀ r, Rd_entry_d a r P → ∀ x, M.mem x μ → Rd_entry_d x x r := by
  have diagram := tree.diagram
  have order := diagram.order
  have fixed := tree.fix_branch_ordinals_l Z branch ha row model trans stages ord low successorFixed
  apply cone.fixed_l Z tree.omega diagram branch row model.1 mn tn
  intro i hi
  have common : ∃ k, M.mem k B ∧ Rd_entry_d i k T ∧ Rd_entry_d a k T := by
    rcases branch.chain i a hi ha with ia | ai
    · exact ⟨a, ha, ia, order.refl a (branch.subset a ha)⟩
    · exact ⟨i, hi, order.refl i (branch.subset i hi), ai⟩
  obtain_dep ⟨k, hk, ik, ak⟩ := common
  obtain_dep ⟨f, hf⟩ := diagram.map_l Z ak
  obtain_dep ⟨b, rb⟩ := (diagram.model_domain k).mp (branch.subset k hk)
  obtain_dep ⟨Y, S, my, ty⟩ := stages k b hk rb
  have map := diagram.elementary a k f c X R b Y S hf row rb model.1 my.1
  refine ⟨k, f, b, Y, S, hk, ik, hf, rb, my.1, ord.transitive, ?_, ?_⟩
  · exact fun x hx => ⟨x, fixed k f x hk hf hx⟩
  · intro x y hx hxy z
    have xx := fixed k f x hk hf hx
    have eq := map.1.1.1.2 x y x hxy xx
    subst y
    constructor
    · intro zx
      have hzx := ((my.2 z x).mp zx).2.2
      exact ⟨z, hzx, fixed k f z hk hf (ord.transitive x hx z hzx)⟩
    · rintro ⟨v, hv, vz⟩
      have vv := fixed k f v hk hf (ord.transitive x hx v hv)
      have eq := map.1.1.1.2 v z v vz vv
      subst z
      exact (my.2 v x).mpr ⟨map.1.1.output_mem_of_pairMember vv, map.1.1.output_mem_of_pairMember xx, hv⟩

end YesMetaZFC.SetTheory.LargeCardinal
