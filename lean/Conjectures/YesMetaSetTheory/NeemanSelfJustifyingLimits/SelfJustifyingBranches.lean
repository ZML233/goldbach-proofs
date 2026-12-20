import Conjectures.YesMetaSetTheory.NeemanSelfJustifyingLimits.DropWitness
import Conjectures.YesMetaSetTheory.IterationPenaltyRetreat.Proof

/-! # Neeman Fact 4.1.4

候选枝偏离原枝以后，跨过任意更晚的原枝 drop 点都产生见证值下降。
在候选枝的实际传递直极限中，收集偏离节点的见证值像，推出该非空
集合没有隶属极小元。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem it_drop_well_branch_unique_l {ω c₀ α T Q G E Θ β U Q' G' B C}
    (tree : It_tree_d Z ω c₀ α T Q G E) (hβ : M.mem β α) (lim : M.IsLimitOrdinal β)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (witness : It_drop_witness_d Z ω α Q G E Θ)
    (drops : ∀ b, M.mem b β → ∃ ι, M.mem ι β ∧ M.mem b ι ∧ Rd_entry_d ι β T ∧
      It_drop_point_d T G Θ β ι)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω β U Q' G')
    (orderRead : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∧ M.mem j β)
    (modelRead : ∀ i a, Rd_entry_d i a Q' ↔ M.mem i β ∧ Rd_entry_d i a Q)
    (mapRead : ∀ i j f, It_map_d G' i j f ↔ M.mem j β ∧ It_map_d G i j f)
    (branch : It_branch_d β U B)
    (branchRead : ∀ i, M.mem i B ↔ M.mem i β ∧ Rd_entry_d i β T)
    (wf : It_wf_branch_d Z ω β U Q' G' C) : C = B := by
  classical
  let K := ZF.modelsKP Z
  have order := diagram.order
  have inTree i (hi : M.mem i β) : M.mem i α := tree.diagram.order.ordinal.transitive β hβ i hi
  have stage {i θ} (hi : M.mem i β) (hθ : Rd_entry_d i θ Θ) :
      ∃ c X R, Rd_entry_d i c Q' ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.mem θ X := by
    obtain_dep ⟨c, row⟩ := (diagram.model_domain i).mp hi
    have oldRow := ((modelRead i c).mp row).2
    obtain_dep ⟨X, R, model, _⟩ := literal i c oldRow
    obtain_dep ⟨_, point, _⟩ := witness.inaccessible i c X R θ oldRow model hθ
    exact ⟨c, X, R, row, model, point⟩
  apply Classical.byContradiction
  intro different
  obtain_dep ⟨candidate, L, A, p, J, V, q, c, C₀, R₀, _, system, elementary, limit, model, well⟩ := wf
  have off : ∃ i, M.mem i C ∧ ¬ M.mem i B := by
    apply Classical.byContradiction
    intro noOff
    have sub i (hi : M.mem i C) : M.mem i B :=
      Classical.byContradiction (fun h => noOff ⟨i, hi, h⟩)
    refine different (Z.1.eq_of_same_members C B (fun i => ⟨sub i, ?_⟩))
    intro hi
    obtain_dep ⟨j, hj, above⟩ := candidate.cofinal i (branch.subset i hi)
    exact candidate.down i j (branch.forward_l order hi (sub j hj) above) hj
  obtain_dep ⟨i₀, hi₀, off₀⟩ := off
  have i₀β := candidate.subset i₀ hi₀
  obtain_dep ⟨θ₀, θrow₀⟩ := (witness.domain i₀).mp (inTree i₀ i₀β)
  obtain_dep ⟨a₀, X₀, S₀, row₀, mem₀, point₀⟩ := stage i₀β θrow₀
  obtain_dep ⟨d, N, W, P, _, _, cone, _, mn, _, _, _, _, _, _, _⟩ :=
    it_limit_model_l Z diagram candidate.subset system elementary limit model well
      hi₀ row₀ mem₀.1 (tree.sources i₀ a₀ ((modelRead i₀ a₀).mp row₀).2)
  obtainₛ Y, members := ⟪y ∈ N | ∃ i ∈ C, ¬ (i ∈ B) ∧ ∃ θ f,
    rd_entry0_sat_l(i, θ, Θ) ∧ rd_entry0_sat_l(i, f, P) ∧ rd_entry0_sat_l(θ, y, f)⟫
  obtain_dep ⟨f₀, leg₀⟩ := (cone.domain i₀).mp hi₀
  have map₀ := cone.elementary i₀ f₀ a₀ X₀ S₀ leg₀ row₀ mem₀.1
  obtain_dep ⟨y₀, hy₀, value₀⟩ := map₀.1.1.2.2 θ₀ point₀
  have wfTarget := (it_wf_mem_l K mn).read_l (kp_pair_l K) mn.1
  obtain_dep ⟨z, hz, least⟩ := wfTarget Y (fun y hy => ((members y).mp hy).1)
    ⟨y₀, (members y₀).mpr ⟨hy₀, i₀, hi₀, off₀, θ₀, f₀, θrow₀, leg₀, value₀⟩⟩
  obtain_dep ⟨hzN, i, hi, hiOff, θ, f, θrow, leg, value⟩ := (members z).mp hz
  have hiβ := candidate.subset i hi
  obtain_dep ⟨ι, hιβ, iι, edgeι, drop⟩ := drops i hiβ
  obtain_dep ⟨t, htβ, ιt⟩ := lim.2.2 ι hιβ
  obtain_dep ⟨j, hj, above⟩ := candidate.cofinal t htβ
  have hjβ := candidate.subset j hj
  have ιj : M.mem ι j := above.elim (fun eq => eq ▸ ιt)
    (fun tj => (lim.1.mem hjβ).transitive t tj ι ιt)
  have ij := (lim.1.mem hjβ).transitive ι ιj i iι
  have edge := candidate.forward_l order hi hj (Or.inr ij)
  have hjOff : ¬ M.mem j B := fun h => hiOff (branch.down i j edge h)
  have misses : ¬ (Rd_entry_d i ι T ∧ Rd_entry_d ι j T) := fun h =>
    hiOff ((branchRead i).mpr ⟨hiβ, tree.diagram.order.trans i ι β h.1 edgeι⟩)
  obtain_dep ⟨a, X, S, row, mx, point⟩ := stage hiβ θrow
  obtain_dep ⟨θ', θrow'⟩ := (witness.domain j).mp (inTree j hjβ)
  obtain_dep ⟨b, X', S', row', mx', point'⟩ := stage hjβ θrow'
  obtain_dep ⟨g, hg⟩ := diagram.map_l Z edge
  have step := diagram.elementary i j g a X S b X' S' hg row row' mx.1 mx'.1
  obtain_dep ⟨s, hs, θs⟩ := step.1.1.2.2 θ point
  have smaller := drop i j θ θ' g s ((orderRead i j).mp edge).1 iι ιj hjβ misses θrow θrow'
    ((mapRead i j g).mp hg).2 θs
  obtain_dep ⟨h, hh⟩ := (cone.domain j).mp hj
  have legI := cone.elementary i f a X S leg row mx.1
  have legJ := cone.elementary j h b X' S' hh row' mx'.1
  obtain_dep ⟨u, _, su⟩ := legJ.1.1.2.2 s hs
  obtain_dep ⟨y, hy, θy⟩ := legJ.1.1.2.2 θ' point'
  have same := legI.1.1.1.2 θ u z (cone.commute i j g f h hg leg hh θ s u θs su) value
  have yz := (legJ.member_l (kp_pair_l (ZF.modelsKP Z)) Z tree.omega mx' mn θy (same ▸ su)).mp smaller
  exact least y ((members y).mpr ⟨hy, j, hj, hjOff, θ', h, θrow', hh, θy⟩)
    ((mn.2 y z).mpr ⟨hy, hzN, yz⟩)

/-- 各节点使用实际传递隶属呈示时，自证树在每个极限处唯一选取良基枝。 -/
theoremₛ It_tree_d.picks_unique_of_self_justifying_l {ω c₀ α T Q G E H}
    (tree : It_tree_d Z ω c₀ α T Q G E)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (self : It_self_justifying_d Z ω α T Q G E H) :
    It_picks_unique_wf_branches_d Z ω α T Q G := by
  obtain_dep ⟨Θ, witness, drops⟩ := self
  intro β U Q' G' hβ lim diagram orderRead modelRead mapRead
  obtain_dep ⟨V, Q₀, G₀, E₀, B, a, X, R, P, _, row, canonical, read, cone, legs, _⟩ :=
    tree.toIt_tree_core_d.limit_prefix_l Z hβ lim
  have branch : It_branch_d β U B := by
    refine ⟨canonical.subset, ?_, ?_, canonical.cofinal⟩
    · intro i j hi hj
      obtain_dep ⟨hiβ, iβ⟩ := (read i).mp hi
      obtain_dep ⟨hjβ, jβ⟩ := (read j).mp hj
      exact (tree.diagram.order.chain i j β iβ jβ).imp
        (fun edge => (orderRead i j).mpr ⟨edge, hjβ⟩)
        (fun edge => (orderRead j i).mpr ⟨edge, hiβ⟩)
    · intro i j edge hj
      exact (read i).mpr ⟨(diagram.order.bound i j edge).1,
        tree.diagram.order.trans i j β ((orderRead i j).mp edge).1 ((read j).mp hj).2⟩
  have embedding : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q' G' a X R P := by
    refine ⟨cone.model, cone.function, cone.domain, ?_, ?_⟩
    · intro i f c Y S hf hc my
      exact tree.diagram.elementary i β f c Y S a X R
        ((legs i f).mp hf).2 ((modelRead i c).mp hc).2 row my cone.model
    · intro i j f u v hf hu hv x y z hxy hyz
      exact tree.diagram.comp i j β f v u
        ((mapRead i j f).mp hf).2 ((legs j v).mp hv).2 ((legs i u).mp hu).2 x y z hxy hyz
  obtain_dep ⟨X', R', model, _⟩ := literal β a row
  have well := (it_wf_mem_l (ZF.modelsKP Z) model).read_l (kp_pair_l (ZF.modelsKP Z)) cone.model
  obtain_dep ⟨i, hi⟩ := lim.2.1
  obtain_dep ⟨j, hj, _⟩ := branch.cofinal i hi
  refine ⟨B, it_realized_branch_l Z tree.omega diagram branch ⟨j, hj⟩
    (embedding.realizer_l Z tree.omega) well, read, ?_⟩
  intro C wf
  apply it_drop_well_branch_unique_l Z tree hβ lim literal witness ?_ diagram
    orderRead modelRead mapRead branch read wf
  intro b hb
  obtain_dep ⟨ι, hι, bι, edge, drop, _⟩ := drops β hβ lim b hb
  exact ⟨ι, hι, bι, edge, drop⟩

end YesMetaZFC.SetTheory.LargeCardinal
