import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.RhoMaximalBranch

/-! # Neeman Lemma 4.1.2 的严格临界点界

先由第一条后继边确定枝极限入腿的临界点。若所有足够晚的结点只取到
非严格界，则这些界的实际极限像形成一个无最小元的集合。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem it_rho_cone_critical_of_edge_l {ω c₀ α T Q G E B H d N W P i a X R f r j n g κ t}
    (tree : It_tree_d Z ω c₀ α T Q G E) (branch : It_branch_d α T B)
    (labels : It_rho_labels_d Z α H) (moves : It_rho_moves_d Z ω T Q G E B H)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P)
    (hi : M.mem i B) (row : Rd_entry_d i a Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R)
    (tx : M.TransitiveSet X) (leg : Rd_entry_d i f P) (floor : It_rho_floor_d H i r)
    (hj : M.mem j B) (succ : M.SuccessorOf j n) (pred : It_pred_d T i j) (hg : It_map_d G i j g)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X g κ t)
    (below : ∀ ρ, Rd_entry_d i ρ H → M.mem κ ρ)
    (nonoverlap : ∀ u ρ, M.mem u i → Rd_entry_d u ρ H → M.MemberSubset ρ κ)
    (complete : ∀ ρ, Rd_entry_d n ρ H → M.mem ρ t) :
    ∃ κ', Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κ' ∧ M.MemberSubset r κ := by
  let K := ZF.modelsKP Z
  have diagram := tree.diagram
  have order := diagram.order
  obtain_dep ⟨ρ, label⟩ := (labels.domain i).mp (branch.subset i hi)
  have κρ := below ρ label
  have hnα := order.ordinal.transitive j (branch.subset j hj) n succ.predecessor_mem
  obtain_dep ⟨σ, label'⟩ := (labels.domain n).mp hnα
  have ρt : M.mem ρ t := by
    rcases (succ i).mp pred.1 with hin | eq
    · exact crit.ordinal_image.transitive σ (complete σ label') ρ (labels.increasing i n ρ σ hin label label')
    · have e := Z.1.eq_of_same_members i n eq
      exact labels.function.2 n σ ρ label' (e ▸ label) ▸ complete σ label'
  obtain_dep ⟨b, rb⟩ := (diagram.model_domain j).mp (branch.subset j hj)
  obtain_dep ⟨Y, S, my, ty⟩ := moves.stages j b hj rb
  have edge := diagram.elementary i j g a X R b Y S hg row rb mx.1 my.1
  have ρY : M.mem ρ Y := ty t (edge.1.1.output_mem_of_pairMember crit.image) ρ ρt
  have laterFixed u v m h x (hu : M.mem u B) (hv : M.mem v B) (ju : j = u ∨ M.mem j u)
      (sm : M.SuccessorOf v m) (pv : It_pred_d T u v) (hvmap : It_map_d G u v h)
      (hx : M.mem x ρ) : Rd_entry_d x x h := by
    have iu : M.mem i u := ju.elim (fun e => e ▸ pred.1)
      (fun lt => (order.ordinal.mem (branch.subset u hu)).transitive j lt i pred.1)
    obtain_dep ⟨b', rb'⟩ := (diagram.model_domain u).mp (branch.subset u hu)
    obtain_dep ⟨Y', S', my', _⟩ := moves.stages u b' hu rb'
    obtain_dep ⟨_, k, _, _, _, _, _, _, _, _, _, _, c, _, lower, _⟩ :=
      moves.edge u v m b' Y' S' h hu hv sm pv rb' my' hvmap
    exact c.fixed x (lower i ρ iu label x hx)
  obtain_dep ⟨h, hh⟩ := (cone.domain j).mp hj
  have fix := tree.toIt_tree_core_d.fix_branch_cone_ordinals_l Z branch hj rb my ty moves.stages
    (labels.ordinals i ρ label) (ty ρ ρY) laterFixed mn tn cone h hh
  have hjc := cone.elementary j h b Y S hh rb my.1
  obtain_dep ⟨u, _, tu⟩ := hjc.1.1.2.2 t (edge.1.1.output_mem_of_pairMember crit.image)
  have image := cone.commute i j g f h hg leg hh κ t u crit.image tu
  have moved : κ ≠ u := by
    have κt := crit.ordinal_image.transitive ρ ρt κ κρ
    have κu := (hjc.member_l (kp_pair_l K) Z tree.omega my mn (fix κ κρ) tu).mp κt
    exact fun eq => KP.mem_irrefl_d K κ (eq.symm ▸ κu)
  have map := cone.elementary i f a X R leg row mx.1
  refine ⟨u, ⟨crit.ordinal, crit.source, map.ordinal_l Z tree.omega tx tn mx mn image crit.ordinal,
    image, moved, ?_⟩, ?_⟩
  · intro x xκ
    have xρ := (labels.ordinals i ρ label).transitive κ κρ x xκ
    exact cone.commute i j g f h hg leg hh x x x (crit.fixed x xκ) (fix x xρ)
  · intro x hx
    obtain_dep ⟨s, hs, ρ', label', h⟩ := (floor x).mp hx
    exact nonoverlap s ρ' hs label' x h

/-- 枝上第一条活动后继边给出同一极限入腿的实际临界点。 -/
theoremₛ It_tree_d.rho_cone_critical_l {ω c₀ α T Q G E B H d N W P i a X R f r}
    (tree : It_tree_d Z ω c₀ α T Q G E) (lim : M.IsLimitOrdinal α)
    (branch : It_branch_d α T B) (labels : It_rho_labels_d Z α H)
    (moves : It_rho_moves_d Z ω T Q G E B H)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P)
    (hi : M.mem i B) (row : Rd_entry_d i a Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R)
    (tx : M.TransitiveSet X) (leg : Rd_entry_d i f P) (floor : It_rho_floor_d H i r) :
    ∃ κ κ', Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κ' ∧ M.MemberSubset r κ := by
  have diagram := tree.diagram
  have order := diagram.order
  obtain_dep ⟨j, n, hj, succ, pred⟩ := branch.next_successor_l Z order lim hi
  obtain_dep ⟨g, hg⟩ := diagram.map_l Z (branch.forward_l order hi hj (Or.inr pred.1))
  obtain_dep ⟨_, κ, _, _, t, _, _, _, _, _, _, _, crit, below, nonoverlap, complete⟩ :=
    moves.edge i j n a X R g hi hj succ pred row mx hg
  obtain_dep ⟨κ', tail, bound⟩ := it_rho_cone_critical_of_edge_l Z tree branch labels moves
    mn tn cone hi row mx tx leg floor hj succ pred hg crit below nonoverlap complete
  exact ⟨κ, κ', tail, bound⟩

/-- 读同一个枝极限及原来的 ρ 列。每个背景阶段以后都存在一个实际入腿，
其临界点严格大于前序标签的上确界。 -/
theoremₛ It_tree_d.rho_cone_critical_cofinal_l {ω c₀ α T Q G E B H A d N W P}
    (tree : It_tree_d Z ω c₀ α T Q G E) (lim : M.IsLimitOrdinal α)
    (branch : It_branch_d α T B) (labels : It_rho_labels_d Z α H)
    (moves : It_rho_moves_d Z ω T Q G E B H)
    (floors : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A)
    (floorDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α A)
    (floorRead : ∀ i a, Rd_entry_d i a A ↔ M.mem i α ∧ It_rho_floor_d H i a)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P) :
    ∀ b, M.mem b α → ∃ i a X R f r κ κ', M.mem b i ∧ M.mem i B ∧ Rd_entry_d i a Q ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) a X R ∧ M.TransitiveSet X ∧ Rd_entry_d i f P ∧
      Rd_entry_d i r A ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κ' ∧ M.mem r κ := by
  classical
  intro b hb
  let K := ZF.modelsKP Z
  have diagram := tree.diagram
  have order := diagram.order
  have read i (hi : M.mem i B) : ∃ a X R f r κ κ', Rd_entry_d i a Q ∧
      Smem_d (kp_pair_l K) a X R ∧ M.TransitiveSet X ∧ Rd_entry_d i f P ∧
      Rd_entry_d i r A ∧ Wd_crit_d (kp_pair_l K) X f κ κ' ∧ M.MemberSubset r κ := by
    obtain_dep ⟨a, row⟩ := (diagram.model_domain i).mp (branch.subset i hi)
    obtain_dep ⟨X, R, mx, tx⟩ := moves.stages i a hi row
    obtain_dep ⟨f, leg⟩ := (cone.domain i).mp hi
    obtain_dep ⟨r, rf⟩ := (floorDomain i).mp (branch.subset i hi)
    obtain_dep ⟨κ, κ', crit, bound⟩ := tree.rho_cone_critical_l Z lim branch labels moves mn tn cone hi row mx tx leg
      ((floorRead i r).mp rf).2
    exact ⟨a, X, R, f, r, κ, κ', row, mx, tx, leg, rf, crit, bound⟩
  have bound_in_model {a X R f r κ κ' i} (_ : Smem_d (kp_pair_l K) a X R) (trans : M.TransitiveSet X)
      (hr : Rd_entry_d i r A) (crit : Wd_crit_d (kp_pair_l K) X f κ κ') (bound : M.MemberSubset r κ) :
      M.mem r X :=
    KP.ordinal_mem_transitive_of_subset_l K (labels.floor_ordinal_l Z ((floorRead i r).mp hr).2)
      crit.ordinal bound trans crit.source
  apply Classical.byContradiction
  intro noCut
  have eqFloor {i a X R f r κ κ'} (bi : M.mem b i) (hi : M.mem i B) (row : Rd_entry_d i a Q)
      (mx : Smem_d (kp_pair_l K) a X R) (tx : M.TransitiveSet X) (leg : Rd_entry_d i f P)
      (hr : Rd_entry_d i r A) (crit : Wd_crit_d (kp_pair_l K) X f κ κ') (bound : M.MemberSubset r κ) :
      r = κ := by
    rcases KP.ordinal_trichotomy_l K (labels.floor_ordinal_l Z ((floorRead i r).mp hr).2) crit.ordinal with eq | lt | gt
    · exact eq
    · exact (noCut ⟨i, a, X, R, f, r, κ, κ', bi, hi, row, mx, tx, leg, hr, crit, lt⟩).elim
    · exact (KP.mem_irrefl_d K κ (bound κ gt)).elim
  obtainₛ C, members := ⟪y ∈ N | ∃ i ∈ B, b ∈ i ∧ ∃ r f,
    rd_entry0_sat_l(i, r, A) ∧ rd_entry0_sat_l(i, f, P) ∧ rd_entry0_sat_l(r, y, f)⟫
  obtain_dep ⟨t, ht, bt⟩ := lim.2.2 b hb
  obtain_dep ⟨i, hi, le⟩ := branch.cofinal t ht
  have bi := le.elim (fun eq => eq ▸ bt)
    (fun ti => (order.ordinal.mem (branch.subset i hi)).transitive t ti b bt)
  obtain_dep ⟨a, X, R, f, r, κ, κ', row, mx, tx, leg, hr, crit, bound⟩ := read i hi
  have map := cone.elementary i f a X R leg row mx.1
  obtain_dep ⟨y, hy, ry⟩ := map.1.1.2.2 r (bound_in_model mx tx hr crit bound)
  have well := (it_wf_mem_l K mn).read_l (kp_pair_l K) mn.1
  obtain_dep ⟨z, hz, minimal⟩ := well C (fun x hx => ((members x).mp hx).1)
    ⟨y, (members y).mpr ⟨hy, i, hi, bi, r, f, hr, leg, ry⟩⟩
  obtain_dep ⟨_, j, hj, bj, s, u, hs, ju, sz⟩ := (members z).mp hz
  obtain_dep ⟨c, Y, S, h, s₀, _, _, rc, my, ty, jh, hs₀, _, _⟩ := read j hj
  have same := floors.2 j s s₀ hs hs₀
  subst s₀
  have eqh := cone.function.2 j u h ju jh
  subst u
  obtain_dep ⟨k, n, hk, succ, pred⟩ := branch.next_successor_l Z order lim hj
  have hkα := branch.subset k hk
  have bk := (order.ordinal.mem hkα).transitive j pred.1 b bj
  obtain_dep ⟨g, hg⟩ := diagram.map_l Z (branch.forward_l order hj hk (Or.inr pred.1))
  obtain_dep ⟨_, κ₀, _, _, w, _, _, _, _, _, _, _, nextCrit, below, nonoverlap, complete⟩ :=
    moves.edge j k n c Y S g hj hk succ pred rc my hg
  obtain_dep ⟨κ', tailCrit, tailBound⟩ := it_rho_cone_critical_of_edge_l Z tree branch labels moves
    mn tn cone hj rc my ty jh ((floorRead j s).mp hs).2 hk succ pred hg nextCrit below nonoverlap complete
  have eq := eqFloor bj hj rc my ty jh hs tailCrit tailBound
  have gn : Rd_entry_d s w g := eq.symm ▸ nextCrit.image
  obtain_dep ⟨e, V, R₁, l, t₀, τ, τ', re, mv, tv, kl, ht₀, tCrit, tBound⟩ := read k hk
  obtain_dep ⟨ρ, label⟩ := (labels.domain n).mp (order.ordinal.transitive k hkα n succ.predecessor_mem)
  have tρ := labels.floor_successor_l Z succ ((floorRead k t₀).mp ht₀).2 label
  have tw : M.mem t₀ w := tρ.symm ▸ complete ρ label
  have gMap := diagram.elementary j k g c Y S e V R₁ hg rc re my.1 mv.1
  have lMap := cone.elementary k l e V R₁ kl re mv.1
  obtain_dep ⟨u, _, wu⟩ := lMap.1.1.2.2 w (gMap.1.1.output_mem_of_pairMember gn)
  have sameZ := (cone.elementary j h c Y S jh rc my.1).1.1.1.2 s u z
    (cone.commute j k g h l hg jh kl s w u gn wu) sz
  obtain_dep ⟨v, hv, tv'⟩ := lMap.1.1.2.2 t₀ (bound_in_model mv tv ht₀ tCrit tBound)
  have vz := (lMap.member_l (kp_pair_l K) Z tree.omega mv mn tv' (sameZ ▸ wu)).mp tw
  exact minimal v ((members v).mpr ⟨hv, k, hk, bk, t₀, l, ht₀, kl, tv'⟩)
    ((mn.2 v z).mpr ⟨hv, ((members z).mp hz).1, vz⟩)

end YesMetaZFC.SetTheory.LargeCardinal
