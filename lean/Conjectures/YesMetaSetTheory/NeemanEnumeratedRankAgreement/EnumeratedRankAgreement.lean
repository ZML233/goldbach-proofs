import Conjectures.YesMetaSetTheory.NeemanLimitCommonRank.LimitRankAgreement
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 由较早标签以下的内部枚举得到共尾共同秩层

枚举属于源模型。若编号及其每个成员都固定，输运后的枚举表明
源秩层上的限制图满射到像秩层。两个传递秩层因而相同。
-/

namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 固定编号的实际初等图固定该编号所枚举的内部秩层。 -/
theoremₛ Smap_d.enumerated_rank_fixed_l {ω c d X R Y S j ℓ V μ e}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (fixLevel : Rd_entry_d ℓ ℓ j) (fixμ : Rd_entry_d μ μ j)
    (fixIndex : ∀ i, M.mem i μ → Rd_entry_d i i j)
    (hV : M.mem V X) (rank : Vr_d X ℓ V) (he : M.mem e X)
    (fn : Fn0_d μ V e) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e μ V) :
    M.mem V Y ∧ Vr_d Y ℓ V ∧ Rd_entry_d V V j ∧
      ∀ x, M.mem x V → Rd_entry_d x x j := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨W, hW, VW⟩ := map.1.1.2.2 V hV
  obtain_dep ⟨f, _, ef⟩ := map.1.1.2.2 e he
  have rankW := (map.hierarchy_l Z hω tx ty mx my fixLevel VW).mp rank
  have fnf := (map.function_l Z hω tx ty mx my fixμ VW ef).mp fn
  let φ : Formula 1 3 := .forallMem (.bound 1)
    (.existsMem (.bound 3) (rd_entry0_m .newest (.bound 1) (.bound 2)))
  let ρ (A g : M.Domain) : Env M 3 :=
    ⟨Fin.cases g (Fin.cases A (fun _ => μ)), fun _ => μ⟩
  have sat A g : Formula.satisfies (ρ A g) φ ↔
      ∀ y, M.mem y A → ∃ i, M.mem i μ ∧ Rd_entry_d i y g := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1] <;> rfl
  have tr := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tx ty mx my map φ
    (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (ρ V e) (ρ W f)
    (Fin.cases ef (Fin.cases VW (fun _ => fixμ)))
  have ontoW := (sat W f).mp (tr.mp ((sat V e).mpr onto))
  have preimage y (hy : M.mem y W) : ∃ x, M.mem x V ∧ Rd_entry_d x y j := by
    obtain_dep ⟨i, hi, iy⟩ := ontoW y hy
    obtain_dep ⟨x, hx, ix⟩ := fn.2.1 i hi
    obtain_dep ⟨z, _, xz⟩ := map.1.1.2.2 x (tx V hV x hx)
    have iz := (map.entry_l Z hω tx ty mx my (fixIndex i hi) xz ef).mp ix
    have eq := (fn0_function_l K fnf).1.2 i z y iz iy
    exact ⟨x, hx, eq ▸ xz⟩
  obtain_dep ⟨g, cut⟩ := res0_exists_l K j V Y
  have rest := res0_restriction_l K (fn0_of_function_l K map.1.1) cut
  have read x y : Rd_entry_d x y g ↔ M.mem x V ∧ Rd_entry_d x y j :=
    rest.2 x y
  have member {x y} (xy : Rd_entry_d x y g) : M.mem y W := by
    obtain_dep ⟨hx, hxy⟩ := (read x y).mp xy
    exact (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my hxy VW).mp hx
  have fng : Fn0_d V W g := (fn0_of_function_l K
    (rest.isSetFunctionFromTo map.1.1 (tx V hV))).retarget_l
      (fun _ _ xy => member xy)
  have collapse : Mc_map_d V W g := by
    refine ⟨fng, ?_, ?_⟩
    · intro y hy
      obtain_dep ⟨x, hx, xy⟩ := preimage y hy
      exact ⟨x, (read x y).mpr ⟨hx, xy⟩⟩
    · intro a b x y ax by'
      exact map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mx my ((read a x).mp ax).2 ((read b y).mp by').2
  obtain_dep ⟨q, fnq, id⟩ := fn0_identity_l K V
  have identity : Mc_map_d V V q := by
    refine ⟨fnq, fun y hy => ⟨y, (id y y).mpr ⟨hy, rfl⟩⟩, ?_⟩
    intro a b x y ax by'
    rcases (id a x).mp ax with ⟨_, rfl⟩
    rcases (id b y).mp by' with ⟨_, rfl⟩
    exact Iff.rfl
  obtain_dep ⟨eqW, eqg⟩ := mc_map_unique_l (ZF.models_kpi_l Z) collapse identity
    (rankW.transitive_l ty hW) (rank.transitive_l tx hV)
  subst W g
  exact ⟨hW, rankW, VW, fun x hx => ((read x x).mp ((id x x).mpr ⟨hx, rfl⟩)).2⟩

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对较早标签严格以下的层，从枝上实际长腿构造共尾秩层见证，再沿极限锥保持。 -/
theoremₛ It_tree_d.rho_branch_enumerated_rank_l {ω c₀ α T Q G E B H a c X R d N W P b σ ℓ V}
    (tree : It_tree_d Z ω c₀ α T Q G E) (branch : It_branch_d α T B)
    (labels : It_rho_labels_d Z α H) (moves : It_rho_moves_d Z ω T Q G E B H)
    (ha : M.mem a B) (root : Rd_entry_d a c Q) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X)
    (label : Rd_entry_d b σ H) (ba : M.mem b a) (low : M.MemberSubset σ X)
    (hℓ : M.mem ℓ σ) (hV : M.mem V X) (rank : Vr_d X ℓ V) (sizes : Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) X σ)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P) :
    ∀ r, Rd_entry_d a r P → M.mem V N ∧ Vr_d N ℓ V ∧
      Rd_entry_d ℓ ℓ r ∧ Rd_entry_d V V r ∧ ∀ x, M.mem x V → Rd_entry_d x x r := by
  let diagram := tree.diagram
  let order := diagram.order
  have ord := labels.ordinals b σ label
  obtain_dep ⟨U, μ, e, hU, rankU, hμ, he, bij⟩ := sizes.lower ℓ hℓ
  have eq := rankU.unique_l Z tx hU hV rank
  subst U
  have step i j n f x (hi : M.mem i B) (hj : M.mem j B) (ai : a = i ∨ M.mem a i)
      (succ : M.SuccessorOf j n) (pred : It_pred_d T i j) (hf : It_map_d G i j f)
      (hx : M.mem x σ) : Rd_entry_d x x f := by
    obtain_dep ⟨c', row⟩ := (diagram.model_domain i).mp (branch.subset i hi)
    obtain_dep ⟨Y, S, my, _⟩ := moves.stages i c' hi row
    obtain_dep ⟨_, κ, _, _, _, _, _, _, _, _, _, _, crit, _, lower, _⟩ :=
      moves.edge i j n c' Y S f hi hj succ pred row my hf
    have bi := ai.elim (fun eq => eq ▸ ba)
      (fun lt => (order.ordinal.mem (branch.subset i hi)).transitive a lt b ba)
    exact crit.fixed x (lower b σ bi label x hx)
  have fixed := tree.toIt_tree_core_d.fix_branch_ordinals_l Z branch ha root mx tx
    moves.stages ord low step
  apply cone.fixed_common_rank_l Z tree.omega diagram branch root mx tx mn tn hV rank
  intro i hi
  have later : ∃ k, M.mem k B ∧ Rd_entry_d i k T ∧ Rd_entry_d a k T := by
    rcases branch.chain a i ha hi with ai | ia
    · exact ⟨i, hi, order.refl i (branch.subset i hi), ai⟩
    · exact ⟨a, ha, ia, order.refl a (branch.subset a ha)⟩
  obtain_dep ⟨k, hk, ik, ak⟩ := later
  obtain_dep ⟨f, hf⟩ := diagram.map_l Z ak
  obtain_dep ⟨code, row⟩ := (diagram.model_domain k).mp (branch.subset k hk)
  obtain_dep ⟨Y, S, my, ty⟩ := moves.stages k code hk row
  have map := diagram.elementary a k f c X R code Y S hf root row mx.1 my.1
  have fix x (hx : M.mem x σ) := fixed k f x hk hf hx
  have fixLevel := fix ℓ hℓ
  have kept := map.enumerated_rank_fixed_l Z tree.omega tx ty mx my fixLevel (fix μ hμ)
    (fun x hx => fix x (ord.transitive μ hμ x hx))
    hV rank he (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.2
  exact ⟨k, f, code, Y, S, hk, ik, hf, row, my, ty, kept.1, kept.2.1,
    (fun x hx => fix x (ord.transitive ℓ hℓ x hx)), fixLevel⟩

end YesMetaZFC.SetTheory.LargeCardinal
