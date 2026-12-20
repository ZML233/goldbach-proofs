import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint

/-! # Steel 4.3 的双分支低迹唯一性

实际超幂把临界点以下的一致性搬到临界点之像以下，分支尾腿再把
扩张子长度以下的每个查询搬到极限。对交替的两枝在对象模型的 ω 上归纳。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NatWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

def SteelTraceAgreement_d (A B κ : M.Domain) : Prop :=
  ∀ x, M.mem x κ → (M.mem x A ↔ M.mem x B)

/-- 同一枝上实际超幂的前后两条锥腿。超幂将临界点映到覆盖扩张子支撑
的序数，后腿逐点固定支撑以下的序数。 -/
noncomputable def SteelTraceStep_d (ω T Q G P s κ L : M.Domain) : Prop :=
  ∃ i j c d X R Y S f p q F Γ,
    Rd_entry_d s i T ∧ It_map_d G i j f ∧
    Rd_entry_d i c Q ∧ Rd_entry_d j d Q ∧
    Rd_entry_d i p P ∧ Rd_entry_d j q P ∧
    Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ M.TransitiveSet X ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
    It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d f ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ Γ ∧
    M.MemberSubset κ L ∧ M.MemberSubset L Γ ∧
    ∀ x, M.mem x L → Rd_entry_d x x q

private theorem steel_trace_transfer_l {ω c d X R Y S f a b κ a' b' Γ : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f)
    (aa : Rd_entry_d a a' f) (bb : Rd_entry_d b b' f) (kk : Rd_entry_d κ Γ f) :
    SteelTraceAgreement_d a b κ ↔ SteelTraceAgreement_d a' b' Γ := by
  let φ : Formula 1 3 := Formula.forallMem (.bound 2)
    (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))
  let env (A B K : M.Domain) : Env M 3 :=
    ⟨Fin.cases A (Fin.cases B (fun _ => K)), fun _ => K⟩
  have read A B K : Formula.satisfies (env A B K) φ ↔ SteelTraceAgreement_d A B K := by
    simp only [φ, SteelTraceAgreement_d, Formula.satisfies_forallMem_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_mem_iff] <;> rfl
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx ty mx my map φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem _ _) (.mem _ _))) (env a b κ) (env a' b' Γ)
    (Fin.cases aa (Fin.cases bb (fun _ => kk)))
  exact (read a b κ).symm.trans (moved.trans (read a' b' Γ))

/-- 在同一枝中搬运两个来自同一早期阶段的值。实际复合图先恢复两者的
源代表，再由超幂和固定低序数的尾腿把极限中的低迹一致推进到扩张子长度。 -/
theorem steel_branch_trace_stretch_l {ω α T Q G B d N W P s r κ L A D a b : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G)
    (branch : It_branch_d α T B) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P)
    (dest : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (start : Rd_entry_d s r P)
    (ar : Rd_entry_d a A r) (br : Rd_entry_d b D r)
    (step : SteelTraceStep_d Z ω T Q G P s κ L) :
    SteelTraceAgreement_d A D κ → SteelTraceAgreement_d A D L := by
  intro same
  obtain ⟨i, j, c, e, X, R, Y, S, f, p, q, F, Γ, si, ij, ic, je, ip, jq,
    mx, tx, my, ultra, crit, κL, LΓ, tailFixed⟩ := step
  obtain ⟨g, sg⟩ := diagram.map_l Z si
  have startComp := cone.toIt_embedding_d.comp_l Z diagram branch.subset sg start ip
  obtain ⟨a₀, _, ap⟩ := (startComp.2 a A).mp ar
  obtain ⟨b₀, _, bp⟩ := (startComp.2 b D).mp br
  have stepComp := cone.toIt_embedding_d.comp_l Z diagram branch.subset ij ip jq
  obtain ⟨a₁, aa, aq⟩ := (stepComp.2 a₀ A).mp ap
  obtain ⟨b₁, bb, bq⟩ := (stepComp.2 b₀ D).mp bp
  have before := cone.elementary i p c X R ip ic mx.1
  have after := cone.elementary j q e Y S jq je my.1
  have low : SteelTraceAgreement_d a₀ b₀ κ := by
    intro x hx
    have fixed := cone.commute i j f p q ij ip jq x x x
      (crit.fixed x hx) (tailFixed x (κL x hx))
    exact (before.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx dest fixed ap).trans
      ((same x hx).trans (before.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx dest fixed bp).symm)
  have high := (steel_trace_transfer_l Z hw tx (ultra.transitive_l Z my.1) mx my
    (ultra.elementary_l Z mx.1 my.1) aa bb crit.image).mp low
  intro x hx
  have fixed := tailFixed x hx
  exact (after.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw my dest fixed aq).symm.trans
    ((high x (LΓ x hx)).trans (after.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw my dest fixed bq))

/-- Steel 4.3 的交替超幂归纳。同一原树的两枝都表示这两个集合。
右枝的起始低迹唯一决定共同值。临界点列是实际的内部 ω 长函数，
每个后继使用右枝和左枝各自的扩张子超幂。 -/
theorem steel_dual_branch_trace_unique_l
    {ω α T Q G B C d N W P e U S H s t r q c X R a b a' b' A D δ K z₀ κ₀ : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G)
    (left : It_branch_d α T B) (right : It_branch_d α T C)
    (leftCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d N W P) (rightCone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω C Q G e U S H)
    (leftModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (rightModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) e U S)
    (leftStart : Rd_entry_d s r P) (rightStart : Rd_entry_d t q H)
    (rightNode : Rd_entry_d t c Q) (rightSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (leftA : Rd_entry_d a A r) (leftD : Rd_entry_d b D r)
    (rightA : Rd_entry_d a' A q) (rightD : Rd_entry_d b' D q)
    (low : SteelTraceAgreement_d a' b' κ₀) (fixed : ∀ x, M.mem x κ₀ → Rd_entry_d x x q)
    (zero : ∀ x, ¬ M.mem x z₀) (first : Rd_entry_d z₀ κ₀ K)
    (rows : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K ω δ)
    (cofinal : ∀ x, M.mem x δ → ∃ n κ, M.mem n ω ∧ Rd_entry_d n κ K ∧ M.mem x κ)
    (alternates : ∀ n m κ κ', M.mem n ω → M.SuccessorOf m n →
      Rd_entry_d n κ K → Rd_entry_d m κ' K →
      ∃ L μ L', SteelTraceStep_d Z ω T Q G H t κ L ∧
        SteelTraceStep_d Z ω T Q G P s μ L' ∧ M.MemberSubset μ L ∧ M.MemberSubset κ' L')
    (subA : M.MemberSubset A δ) (subD : M.MemberSubset D δ) : A = D := by
  have head := rightCone.elementary t q c X R rightStart rightNode rightSource.1
  have base : SteelTraceAgreement_d A D κ₀ := by
    intro x hx
    exact (head.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw rightSource rightModel (fixed x hx) rightA).symm.trans
      ((low x hx).trans (head.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw rightSource rightModel (fixed x hx) rightD))
  let env : Env M 3 := ⟨Fin.cases A (Fin.cases D (fun _ => K)), fun _ => K⟩
  -- Inside ∀ κ the coordinates are κ, n, A, D, K. Binding x shifts A and D up once.
  let entry : Formula 1 5 := rd_entry0_m (.bound 1) .newest (.bound 4)
  let trace : Formula 1 5 := Formula.forallMem .newest
    (.iff (.mem .newest (.bound 3)) (.mem .newest (.bound 4)))
  have entryClosed : entry.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
  have traceClosed : trace.FreeClosed := by
    simp -implicitDefEqProofs [trace, Definitional.Formula.FreeClosed]
  let φ : UnarySchema 3 := { code := closedₛ[And.intro entryClosed traceClosed]
    (.forallE (.imp entry trace)) }
  have read n : φ.denote env n ↔ ∀ κ, Rd_entry_d n κ K → SteelTraceAgreement_d A D κ := by
    simp only [φ, schema_eval, entry, trace, SteelTraceAgreement_d, Formula.satisfies_forall_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1] <;> rfl
  have all : ∀ n, M.mem n ω → φ.denote env n := by
    apply hw.induction (fun n => φ.denote env n) (ZF.separation_exists_d Z φ env ω)
    · intro z hz
      have eq := Z.1.eq_of_same_members z z₀ (fun x => iff_of_false (hz x) (zero x))
      subst z
      apply (read z₀).mpr
      intro κ row
      exact (rows.1.2 z₀ κ₀ κ first row) ▸ base
    · intro n hn ih m hm
      apply (read m).mpr
      intro κ' next
      obtain ⟨κ, _, row⟩ := rows.2.2 n hn
      obtain ⟨L, μ, L', rc, lc, μL, κL'⟩ := alternates n m κ κ' hn hm row next
      have c := steel_branch_trace_stretch_l Z hw diagram right rightCone rightModel
        rightStart rightA rightD rc ((read n).mp ih κ row)
      have b := steel_branch_trace_stretch_l Z hw diagram left leftCone leftModel leftStart
        leftA leftD lc (fun x hx => c x (μL x hx))
      exact fun x hx => b x (κL' x hx)
  have agree : SteelTraceAgreement_d A D δ := by
    intro x hx
    obtain ⟨n, κ, hn, row, hxκ⟩ := cofinal x hx
    exact (read n).mp (all n hn) κ row x hxκ
  exact Z.1.eq_of_same_members A D (fun x =>
    ⟨fun hx => (agree x (subA x hx)).mp hx, fun hx => (agree x (subD x hx)).mpr hx⟩)

end YesMetaZFC.SetTheory.InnerModel.NatWoodin
