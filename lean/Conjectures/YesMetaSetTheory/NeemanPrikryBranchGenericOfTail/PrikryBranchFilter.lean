import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryForcing
import YesMetaZFC.Model.Forcing.External.Generic

/-! # Neeman 4.6.6 的分支滤子

分支由外部的前缀谓词给出，条件和加强图都属于模型。滤子保留茎及分支
在条件树中的全部前缀。每个分支前缀的实际锥条件都属于该滤子。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- 外部分支的前缀族。线性与向前缀封闭用模型内有限函数图的包含关系表述。 -/
structure PrikryPath_d (F T : M.Domain) (path : M.Domain → Prop) : Prop where
  inhabited : ∃ s, path s
  nodes : ∀ s, path s → M.mem s T
  linear : ∀ s t, path s → path t → M.MemberSubset s t ∨ M.MemberSubset t s
  initial : ∀ s t, path s → M.mem t F → M.MemberSubset t s → path t

def PrikryBranchFilter_d (P : M.Domain) (path : M.Domain → Prop) (p : M.Domain) : Prop :=
  M.mem p P ∧ ∃ c C, KPair_d M p c C ∧ path c ∧ ∀ t, path t → M.mem t C

variable (Z : M.Models ZF)

/-- 原树上空茎的后继集是部分测度的整个底集。由此对任意节点分离实际锥条件。 -/
theorem prikry_pair_cone_l {ω X F T B G c : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (hc : M.mem c T) :
    ∃ C, PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C ∧
      ∀ t, M.mem t C ↔ M.mem t T ∧ (M.MemberSubset c t ∨ M.MemberSubset t c) := by
  obtain ⟨e, empty, ew⟩ := hw.1.1
  have sub (t : M.Domain) : M.MemberSubset e t := fun x hx => (empty x hx).elim
  have eF : M.mem e F := (space e).mpr ⟨e, ew, ds_empty_fun_l (kp_pair_l (ZF.modelsKP Z)) empty⟩
  have eT : M.mem e T := pair.tree.2 c hc e eF (sub c)
  have whole : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G e T := by
    refine ⟨⟨pair.tree, fun _ h => h, eT, fun s _ => Or.inl (sub s)⟩, ?_⟩
    intro s hs _
    obtain ⟨D, A, U, succ, _, measureAt, measure⟩ := pair.row s hs
    exact ⟨U, D, measureAt, succ, measure.base.top⟩
  exact PrikryCondition_d.cone_l (kp_pair_l (ZF.modelsKP Z)) Z hw space whole hc (sub c)

/-- 从滤子中的条件读回任何固定编码的茎和条件树。 -/
theorem PrikryBranchFilter_d.read_l {P p c C : M.Domain} {path : M.Domain → Prop}
    (hp : PrikryBranchFilter_d P path p) (code : KPair_d M p c C) :
    path c ∧ ∀ s, path s → M.mem s C := by
  obtain ⟨_, d, D, cd, hd, trace⟩ := hp
  obtain ⟨eqStem, eqTree⟩ := kpair_injective_l M cd code
  subst d D
  exact ⟨hd, trace⟩

/-- 滤子中出现的茎恰是分支前缀。反向用原树在该前缀上的实际锥条件。 -/
theorem prikry_branch_stems_l {ω X F T B G P c : M.Domain} {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (branch : PrikryPath_d F T path)
    (members : ∀ p, M.mem p P ↔ ∃ d C, KPair_d M p d C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G d C) :
    (∃ p C, PrikryBranchFilter_d P path p ∧ KPair_d M p c C) ↔ path c := by
  constructor
  · rintro ⟨p, C, hp, code⟩
    exact (hp.read_l code).1
  · intro hc
    obtain ⟨C, condition, cut⟩ := prikry_pair_cone_l Z hw space pair (branch.nodes c hc)
    obtain ⟨p, code⟩ := ((kp_pair_l (ZF.modelsKP Z))).total c C
    have hp := (members p).mpr ⟨c, C, code, condition⟩
    exact ⟨p, C, ⟨hp, c, C, code, hc,
      fun t ht => (cut t).mpr ⟨branch.nodes t ht, branch.linear c t hc ht⟩⟩, code⟩

noncomputable def prikry_condition_preorder_l {P R : M.Domain} (O : Cond_order_d M P R P) :
    PO_pre {p : M.Domain // M.mem p P} where
  le p q := Entry_d M p.1 q.1 R
  le_refl p := O.refl p.1 p.2
  le_trans := fun {p q r} hpq hqr => O.trans p.1 q.1 r.1 p.2 q.2 r.2 hpq hqr

/-- 滤子的向上闭性来自较弱的茎仍是前缀，定向性来自两个实际条件树的交。 -/
noncomputable def prikry_branch_filter_l {ω X F T B G P R : M.Domain} {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (branch : PrikryPath_d F T path) (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ c C, KPair_d M p c C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q) :
    PO_filter (prikry_condition_preorder_l O) where
  mem p := PrikryBranchFilter_d P path p.1
  inhabited := by
    obtain ⟨c, hc⟩ := branch.inhabited
    obtain ⟨p, _, hp, _⟩ := (prikry_branch_stems_l Z hw space pair branch members).mpr hc
    exact ⟨⟨p, hp.1⟩, hp⟩
  upward := by
    intro p q hp pq
    obtain ⟨_, c, C, cp, hc, trace⟩ := hp
    obtain ⟨a, A, d, D, ap, dq, dc, CD⟩ := ((order p.1 q.1).mp pq).2.2
    obtain ⟨eqStem, eqTree⟩ := kpair_injective_l M ap cp
    subst a A
    obtain ⟨b, E, bq, condition⟩ := (members q.1).mp q.2
    obtain ⟨eqStem, eqTree⟩ := kpair_injective_l M bq dq
    subst b E
    have dF := condition.1.1.1 d condition.1.2.2.1
    exact ⟨q.2, d, D, dq, branch.initial c d hc dF dc, fun t ht => CD t (trace t ht)⟩
  directed := by
    intro p q hp hq
    obtain ⟨c, C, cp, hC⟩ := (members p.1).mp p.2
    obtain ⟨d, D, dq, hD⟩ := (members q.1).mp q.2
    obtain ⟨hc, traceC⟩ := PrikryBranchFilter_d.read_l hp cp
    obtain ⟨hd, traceD⟩ := PrikryBranchFilter_d.read_l hq dq
    obtain ⟨r, s, E, hr, code, _, hs, trace, rp, rq⟩ :=
      prikry_branch_refine_l Z hw space pair members order cp dq hC hD
        path branch.linear hc hd traceC traceD
    exact ⟨⟨r, hr⟩, ⟨hr, s, E, code, hs, trace⟩, rp, rq⟩

end YesMetaZFC.SetTheory.LargeCardinal
