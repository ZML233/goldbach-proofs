import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput

/-! # 原多根 phalanx 的实际前缀

CMIP 6.6、9.7 与 Jensen–Steel 4.5、4.8。根行的线性树序是原文的
记号约定。实际映射图在不同根之间没有条目，并可在下降处缺失。
截取先行部分时同时限制原模型、实际施加初段、度数、操作、交换点和下降集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- `a` 是末根。`A` 记录各活动后继的实际施加初段，`K` 是原度数表。
    `N`、`L` 记录原交换点；`D` 为原下降集。这里只记录原表的域与树序。 -/
structure Js_phalanx_tables_d (a α T Q G E A K N L D : M.Domain) : Prop where
  order : It_order_d α T
  last_root : M.mem a α
  root_order : ∀ i j, (M.mem j a ∨ j = a) → M.mem i j → Rd_entry_d i j T
  models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q
  model_domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Q
  maps : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G
  map_order : ∀ i j f, It_map_d G i j f → Rd_entry_d i j T
  map_root : ∀ i j f r, It_map_d G i j f → (M.mem r a ∨ r = a) →
    Rd_entry_d i r T → Rd_entry_d r j T → i = r
  moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E
  move_domain : ∀ i, (∃ p, Rd_entry_d i p E) ↔
    (i = a ∨ M.mem a i) ∧ ∃ j, M.mem j α ∧ M.SuccessorOf j i
  applied : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A
  applied_bound : ∀ j b, Rd_entry_d j b A → M.mem j α ∧ M.mem a j
  degrees : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) K
  degree_domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α K
  nus : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) N
  nu_domain : ∀ i, (∃ ν, Rd_entry_d i ν N) ↔ ∃ j, M.mem j α ∧ M.SuccessorOf j i
  lambdas : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L
  lambda_domain : ∀ i, (∃ lambdaValue, Rd_entry_d i lambdaValue L) ↔ ∃ j, M.mem j α ∧ M.SuccessorOf j i
  drop_bound : ∀ i, M.mem i D → M.mem i α ∧ M.mem a i
  map_drop : ∀ i j f r, It_map_d G i j f → M.mem r D → Rd_entry_d i r T → Rd_entry_d r j T → r = i

/-- 原表与其限制共享同一节点、载荷、施加初段及实际映射。 -/
structure Js_phalanx_restriction_d (β T Q G E A K N L D U Q' G' E' A' K' N' L' D' : M.Domain) : Prop where
  order : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β
  model : ∀ i c, Rd_entry_d i c Q' ↔ M.mem i β ∧ Rd_entry_d i c Q
  map : ∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f
  move : ∀ i p, Rd_entry_d i p E' ↔ (∃ j, M.mem j β ∧ M.SuccessorOf j i) ∧ Rd_entry_d i p E
  applied : ∀ j b, Rd_entry_d j b A' ↔ M.mem j β ∧ Rd_entry_d j b A
  degree : ∀ j k, Rd_entry_d j k K' ↔ M.mem j β ∧ Rd_entry_d j k K
  nu : ∀ i ν, Rd_entry_d i ν N' ↔ (∃ j, M.mem j β ∧ M.SuccessorOf j i) ∧ Rd_entry_d i ν N
  lambda : ∀ i lambdaValue, Rd_entry_d i lambdaValue L' ↔ (∃ j, M.mem j β ∧ M.SuccessorOf j i) ∧ Rd_entry_d i lambdaValue L
  drop : ∀ i, M.mem i D' ↔ M.mem i D ∧ M.mem i β

/-- 每个包含末根的先行部分仍带同一组原根，且不产生跨根或跨下降的映射。 -/
theoremₛ Js_phalanx_tables_d.prefix_l {a α T Q G E A K N L D β}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (hβ : M.mem β α) (ha : M.mem a β) :
    ∃ U Q' G' E' A' K' N' L' D', Js_phalanx_tables_d Z a β U Q' G' E' A' K' N' L' D' ∧
      Js_phalanx_restriction_d β T Q G E A K N L D U Q' G' E' A' K' N' L' D' := by
  have ob := tree.order.ordinal.mem hβ
  have inside := tree.order.ordinal.transitive β hβ
  obtain_dep ⟨U, order, sub, orderRead⟩ := Pmax.il_order_prefix_l Z tree.order ob inside
  obtain_dep ⟨Q', qf, qd, _, modelRead⟩ := Pmax.il_table_prefix_l Z tree.models tree.model_domain inside
  obtain_dep ⟨K', kf, kd, _, degreeRead⟩ := Pmax.il_table_prefix_l Z tree.degrees tree.degree_domain inside
  obtainₛ G', graph := ⟪G ↾ U⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ A', applied := ⟪A ↾ β⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ B, index := ⟪i ∈ β | ∃ j ∈ β, KP.succ0_sat_l(j, i)⟫
  obtainₛ E', moves := ⟪E ↾ B⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ N', nus := ⟪N ↾ B⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ L', lambdas := ⟪L ↾ B⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ D', drops := ⟪i ∈ D | i ∈ β⟫
  have stage i : M.mem i B ↔ ∃ j, M.mem j β ∧ M.SuccessorOf j i :=
    (index i).trans ⟨And.right, fun ⟨j, hj, sj⟩ => ⟨ob.transitive j hj i sj.predecessor_mem, j, hj, sj⟩⟩
  have mapRead i j f : It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f := by
    constructor
    · rintro ⟨r, tag, rf⟩
      obtain ⟨rU, old⟩ := (graph.2 r f).mp rf
      exact ⟨((orderRead i j).mp ⟨r, tag, rU⟩).2, r, tag, old⟩
    · rintro ⟨hj, orig⟩
      have edge := (orderRead i j).mpr ⟨tree.map_order i j f orig, hj⟩
      obtain_dep ⟨r, tag, rf⟩ := orig
      obtain_dep ⟨s, code, sU⟩ := edge
      exact ⟨r, tag, (graph.2 r f).mpr ⟨kpair_unique_l M Z.1 code tag ▸ sU, rf⟩⟩
  have moveRead i p := (moves.2 i p).trans (and_congr (stage i) Iff.rfl)
  have nuRead i ν := (nus.2 i ν).trans (and_congr (stage i) Iff.rfl)
  have lambdaRead i lambdaValue := (lambdas.2 i lambdaValue).trans (and_congr (stage i) Iff.rfl)
  have exchangeDomain {F F' : M.Domain}
      (old : ∀ i, (∃ x, Rd_entry_d i x F) ↔ ∃ j, M.mem j α ∧ M.SuccessorOf j i)
      (read : ∀ i x, Rd_entry_d i x F' ↔ (∃ j, M.mem j β ∧ M.SuccessorOf j i) ∧ Rd_entry_d i x F) :
      ∀ i, (∃ x, Rd_entry_d i x F') ↔ ∃ j, M.mem j β ∧ M.SuccessorOf j i := by
    intro i
    constructor
    · rintro ⟨x, ix⟩
      exact ((read i x).mp ix).1
    · rintro ⟨j, hj, js⟩
      obtain_dep ⟨x, ix⟩ := (old i).mpr ⟨j, inside j hj, js⟩
      exact ⟨x, (read i x).mpr ⟨⟨j, hj, js⟩, ix⟩⟩
  have moveDomain i : (∃ p, Rd_entry_d i p E') ↔
      (i = a ∨ M.mem a i) ∧ ∃ j, M.mem j β ∧ M.SuccessorOf j i := by
    constructor
    · rintro ⟨p, ip⟩
      obtain ⟨step, old⟩ := (moveRead i p).mp ip
      exact ⟨((tree.move_domain i).mp ⟨p, old⟩).1, step⟩
    · rintro ⟨root, j, hj, js⟩
      obtain_dep ⟨p, ip⟩ := (tree.move_domain i).mpr ⟨root, j, inside j hj, js⟩
      exact ⟨p, (moveRead i p).mpr ⟨⟨j, hj, js⟩, ip⟩⟩
  refine ⟨U, Q', G', E', A', K', N', L', D', ?_,
    ⟨orderRead, modelRead, mapRead, moveRead, applied.2, degreeRead, nuRead, lambdaRead, drops⟩⟩
  refine ⟨order, ha, ?_, qf, qd, graph.isSetFunction tree.maps, ?_, ?_,
    moves.isSetFunction tree.moves, moveDomain, applied.isSetFunction tree.applied, ?_, kf, kd,
    nus.isSetFunction tree.nus, exchangeDomain tree.nu_domain nuRead,
    lambdas.isSetFunction tree.lambdas, exchangeDomain tree.lambda_domain lambdaRead, ?_, ?_⟩
  · intro i j hj ij
    exact (orderRead i j).mpr ⟨tree.root_order i j hj ij,
      hj.elim (ob.transitive a ha j) (fun eq => eq.symm ▸ ha)⟩
  · intro i j f hf
    obtain ⟨hj, old⟩ := (mapRead i j f).mp hf
    exact (orderRead i j).mpr ⟨tree.map_order i j f old, hj⟩
  · intro i j f r hf hr ir rj
    exact tree.map_root i j f r ((mapRead i j f).mp hf).2 hr
      ((orderRead i r).mp ir).1 ((orderRead r j).mp rj).1
  · intro j b jb
    obtain ⟨hj, old⟩ := (applied.2 j b).mp jb
    exact ⟨hj, (tree.applied_bound j b old).2⟩
  · intro i hi
    obtain ⟨old, hβ⟩ := (drops i).mp hi
    exact ⟨hβ, (tree.drop_bound i old).2⟩
  · intro i j f r hf hr ir rj
    exact tree.map_drop i j f r ((mapRead i j f).mp hf).2 ((drops r).mp hr).1
      ((orderRead i r).mp ir).1 ((orderRead r j).mp rj).1

include Z in
private theoremₛ js_exchange_index_before_successor_l {s i k : M.Domain}
    (os : M.IsOrdinal s) (succ : M.SuccessorOf s i) (ki : M.mem k i) :
    ∃ j, M.mem j s ∧ M.SuccessorOf j k := by
  have oi := os.mem succ.predecessor_mem
  obtainₛ j, sj := ⟪succₛ(k)⟫
  have oj := KP.successor_isOrdinal (ZF.modelsKP Z) (oi.mem ki) sj
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj oi with eq | ji | ij
  · exact ⟨j, eq.symm ▸ succ.predecessor_mem, sj⟩
  · exact ⟨j, os.transitive i succ.predecessor_mem j ji, sj⟩
  · rcases (sj i).mp ij with ik | same
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (oi.transitive k ki i ik)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k (Z.1.eq_of_same_members i k same ▸ ki)).elim

/-- 后继溢出反证使用的先行部分包含施加前驱及拥有者的原模型。
    当前扩张子仍从整个原树读取。跨边时前驱的两个原交换点已在前缀中。 -/
theoremₛ Js_phalanx_tables_d.successor_prefix_l {a α T Q G E A K N L D i s}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (hs : M.mem s α) (as : M.mem a s) (succ : M.SuccessorOf s i) :
    ∃ U Q' G' E' A' K' N' L' D' k c b d p,
      Js_phalanx_tables_d Z a s U Q' G' E' A' K' N' L' D' ∧
      Js_phalanx_restriction_d s T Q G E A K N L D U Q' G' E' A' K' N' L' D' ∧
      It_pred_d T k s ∧ Rd_entry_d i c Q' ∧ Rd_entry_d k b Q' ∧
      Rd_entry_d s d Q ∧ Rd_entry_d i p E ∧ (∀ x, ¬ Rd_entry_d i x E') ∧
      (k = i ∨ M.mem k i) ∧
      (M.mem k i → ∀ ν lambdaValue, Rd_entry_d k ν N → Rd_entry_d k lambdaValue L →
        Rd_entry_d k ν N' ∧ Rd_entry_d k lambdaValue L') := by
  obtain_dep ⟨U, Q', G', E', A', K', N', L', D', prefixTree, cut⟩ := tree.prefix_l Z hs as
  obtain_dep ⟨k, pred⟩ := tree.order.predecessor i s hs succ
  obtain_dep ⟨c, ic⟩ := (prefixTree.model_domain i).mp succ.predecessor_mem
  obtain_dep ⟨b, kb⟩ := (prefixTree.model_domain k).mp pred.1
  obtain_dep ⟨d, sd⟩ := (tree.model_domain s).mp hs
  have owner : i = a ∨ M.mem a i := ((succ a).mp as).elim Or.inr
    (fun eq => Or.inl (Z.1.eq_of_same_members a i eq).symm)
  obtain_dep ⟨p, ip⟩ := (tree.move_domain i).mpr ⟨owner, s, hs, succ⟩
  refine ⟨U, Q', G', E', A', K', N', L', D', k, c, b, d, p, prefixTree, cut, pred, ic, kb, sd, ip,
    ?_, ?_, ?_⟩
  · intro x ix
    obtain_dep ⟨j, hj, sj⟩ := ((cut.move i x).mp ix).1
    have eq := Z.1.eq_of_same_members j s (fun t => (sj t).trans (succ t).symm)
    exact KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ hj)
  · exact ((succ k).mp pred.1).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members k i eq))
  · intro ki ν lambdaValue oldν oldLambda
    have step := js_exchange_index_before_successor_l Z (tree.order.ordinal.mem hs) succ ki
    exact ⟨(cut.nu k ν).mpr ⟨step, oldν⟩, (cut.lambda k lambdaValue).mpr ⟨step, oldLambda⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
