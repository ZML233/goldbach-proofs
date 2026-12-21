import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderReindex
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasurePredicate

/-! # 扩张子坍塌的原层谓词

代表函数的真值纤维在原嵌入的定义域内时，每个支撑坐标都判定该谓词。
在同一坐标比较两个函数的逐点取值，证明真值可随商类下降到实际坍塌。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

section
variable (ext : Extensional M)

set_predicate Dj_ext_pred_value_d / dj_ext_pred_value_m (P f i) in M using ext :=
  ⟪∃ v ∈ P, Rd_entry_d(i, v, f)⟫

set_predicate Dj_ext_pred_hit_d / dj_ext_pred_hit_m (j P f ξ) in M using ext :=
  ⟪∃ U V, Rd_entry_d(U, V, j) ∧ ξ ∈ V ∧ ∀ i ∈ U, Dj_ext_pred_value_d(P, f, i)⟫

end

/-- 代表池的谓词迹必须属于原嵌入的定义域。 -/
def Dj_ext_pred_traces_d (κ X G P : M.Domain) : Prop :=
  ∀ f, M.mem f G → ∃ U, M.mem U X ∧
    ∀ i, M.mem i U ↔ M.mem i κ ∧ Dj_ext_pred_value_d P f i

theoremₛ ja_ext_pred_traces_l (Z : M.Models ZF) {κ X G P a : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d P a X)
    (κX : M.mem κ X) (pool : M.MemberSubset G X) :
    Dj_ext_pred_traces_d κ X G P := by
  intro f fg
  exact ja_predicate_trace_l Z oa lev κX (pool f fg)

namespace Dj_real_d
variable (Z : M.Models ZF) {κ X θ δ Y j A G T F P : M.Domain}
variable (s : Dj_real_d (ZF.modelsKP Z) κ X θ δ Y j A G T F)
include s

private theoremₛ predicate_forward_l (traces : Dj_ext_pred_traces_d κ X G P)
    {x y : Dj_term_m G δ} {u : M.Domain} (xu : x.value F u) (yu : y.value F u)
    (hit : Dj_ext_pred_hit_d j P x.fn x.pt) : Dj_ext_pred_hit_d j P y.fn y.pt := by
  obtain_dep ⟨B, BX, read⟩ := traces y.fn y.member
  have frame := s.toDj_ext_d.toDj_frame_d
  rcases frame.dichotomy_l Z (s.sub _ y.index) BX read with h | miss
  · exact h
  obtain_dep ⟨ξ, p, q, xd, xp, yq⟩ := s.joint x.index y.index
  obtain_dep ⟨f, _, cf⟩ := s.reduce_l Z (x := x) s.project xp
  obtain_dep ⟨g, _, cg⟩ := s.reduce_l Z (x := y) s.project yq
  have eq := (s.eq_l Z (x := x) (y := y) xu yu).mp rfl
  have truth := s.truth_l Z (x := x) (y := y) xd xp yq
    (s.equal _ _ x.member y.member) cf cg
  have yes := frame.pull_l Z (P := Dj_ext_pred_value_d P x.fn) (s.sub _ xd) xp hit
  have no := frame.pull_l Z (s.sub _ xd) yq miss
  obtain_dep ⟨i, test, ⟨a, ia, v, vP, av⟩, ⟨b, ib, nb⟩⟩ :=
    frame.realize_l Z truth (frame.inter_l Z yes no)
  have xv := s.functions _ x.member
  have yv := s.functions _ y.member
  have iv := (cf.value_l xp.1 xv ia).mpr av
  obtain_dep ⟨w, _, bw⟩ := yv.2.1 b (yq.1.bound_l ib).2
  have iw := (cg.value_l yq.1 yv ib).mpr bw
  have same : v = w := (test v w iv iw).mpr eq
  exact (nb ⟨v, vP, same.symm ▸ bw⟩).elim

/-- 两个同坍塌值的代表在原层给出相同的一元谓词判定。 -/
theoremₛ predicate_eq_l (traces : Dj_ext_pred_traces_d κ X G P)
    {x y : Dj_term_m G δ} {u : M.Domain} (xu : x.value F u) (yu : y.value F u) :
    Dj_ext_pred_hit_d j P x.fn x.pt ↔ Dj_ext_pred_hit_d j P y.fn y.pt :=
  ⟨s.predicate_forward_l Z traces xu yu, s.predicate_forward_l Z traces yu xu⟩

end Dj_real_d

/-- 用实际坍塌图将种子判定汇成目标上的集合谓词。 -/
def Dj_ext_predicate_d (δ G T F j P B : M.Domain) : Prop :=
  ∀ x, M.mem x B ↔ M.mem x T ∧ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ δ ∧
    Dj_realize_d F f ξ x ∧ Dj_ext_pred_hit_d j P f ξ

theoremₛ dj_ext_predicate_exists_l (Z : M.Models ZF) (δ G T F j P : M.Domain) :
    ∃ B, Dj_ext_predicate_d δ G T F j P B := by
  obtainₛ B, read := ⟪x ∈ T | ∃ f ∈ G, ∃ ξ ∈ δ,
    Dj_realize_d(F, f, ξ, x) ∧ Dj_ext_pred_hit_d(j, P, f, ξ)⟫
  exact ⟨B, read⟩

namespace Dj_real_d
variable (Z : M.Models ZF) {κ X θ δ Y j A G T F P B : M.Domain}
variable (s : Dj_real_d (ZF.modelsKP Z) κ X θ δ Y j A G T F)
include s

theoremₛ predicate_read_l (traces : Dj_ext_pred_traces_d κ X G P)
    (marked : Dj_ext_predicate_d δ G T F j P B)
    {a : Dj_term_m G δ} {x : M.Domain} (ax : a.value F x) :
    M.mem x B ↔ Dj_ext_pred_hit_d j P a.fn a.pt := by
  refine ⟨?_, fun hit => (marked x).mpr ⟨s.bound_l Z (x := a) ax, a.fn, a.member, a.pt, a.index, ax, hit⟩⟩
  intro hx
  obtain_dep ⟨_, f, fg, ξ, xd, fx, hit⟩ := (marked x).mp hx
  let b : Dj_term_m G δ := ⟨f, ξ, fg, xd⟩
  exact (s.predicate_eq_l Z traces (x := b) (y := a) fx ax).mp hit

/-- 在每个坐标的一个命中集上，函数点值和实际坍塌值有相同的谓词真值。 -/
theoremₛ predicate_point_l (traces : Dj_ext_pred_traces_d κ X G P)
    (marked : Dj_ext_predicate_d δ G T F j P B)
    {a : Dj_term_m G δ} {x : M.Domain} (ax : a.value F x) :
    Dj_at_seed_d j a.pt (fun i => ∀ v, Rd_entry_d i v a.fn → (M.mem v P ↔ M.mem x B)) := by
  let k := ZF.modelsKP Z
  have frame := s.toDj_ext_d.toDj_frame_d
  have read := s.predicate_read_l Z traces marked (a := a) ax
  obtain_dep ⟨U, UX, fiber⟩ := traces a.fn a.member
  rcases frame.dichotomy_l Z (s.sub _ a.index) UX fiber with hit | miss
  · refine hit.mono_l (fun i marked' v iv => iff_of_true ?_ (read.mpr hit))
    obtain_dep ⟨w, wP, iw⟩ := marked'
    have same := (fn0_function_l k (s.functions _ a.member)).1.2 i w v iw iv
    exact same ▸ wP
  · have absent : ¬ M.mem x B := by
      intro xB
      obtain_dep ⟨_, yes, no⟩ := frame.realize_l Z (read.mp xB) miss
      exact no yes
    exact miss.mono_l fun _ no v iv => iff_of_false (fun vP => no ⟨v, vP, iv⟩) absent

end Dj_real_d
end YesMetaZFC.SetTheory.InnerModel
