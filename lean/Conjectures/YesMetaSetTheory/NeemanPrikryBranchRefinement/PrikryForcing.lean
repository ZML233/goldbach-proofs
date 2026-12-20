import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryCondition
import YesMetaZFC.Model.Forcing.Truth.Definability

/-! # Neeman 4.6.4 的实际条件序

以 Kuratowski 对编码茎和子树。加强关系按茎延长和树缩小定义。
同茎公共加强与沿分支换茎给出分支所诱导滤子的定向性。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

set_predicate PrikryLe_d / prikry_le_m (p q) in M :=
  ⟪∃ c C d D, kpair_sat_l(p, c, C) ∧ kpair_sat_l(q, d, D) ∧ d ⊆ c ∧ C ⊆ D⟫

variable (Z : M.Models ZF)

include Z in
/-- 条件集和加强图来自模型内部的幂集、乘积与分离。 -/
theoremₛ prikry_forcing_l {ω F T G : M.Domain} :
    ∃ P R, Cond_order_d M P R P ∧
      (∀ p, M.mem p P ↔ ∃ c C, KPair_d M p c C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C) ∧
      (∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q) := by
  obtainₛ W, power := ⟪𝒫(T)⟫
  obtainₛ V, product := ⟪T × W⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ P, cut := ⟪p ∈ V | ∃ c C, kpair_sat_l(p, c, C) ∧
    prikry_condition_sat_l(ω, F, T, G, c, C)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have members p : M.mem p P ↔ ∃ c C, KPair_d M p c C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C := by
    refine (cut p).trans ⟨And.right, ?_⟩
    rintro ⟨c, C, code, h⟩
    exact ⟨(product p).mpr ⟨c, h.1.2.1 c h.1.2.2.1, C, (power C).mpr h.1.2.1, code⟩,
      c, C, code, h⟩
  obtainₛ R, _graph, order := ⟪p, q ∈ P | PrikryLe_d(p, q)⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨P, R, ⟨?_, ?_, ?_⟩, members, order⟩
  · intro p hp
    obtain ⟨c, C, code, _⟩ := (members p).mp hp
    exact (order p p).mpr ⟨hp, hp, c, C, c, C, code, code, fun _ h => h, fun _ h => h⟩
  · intro p q r hp _ hr pq qr
    obtain ⟨c, C, d, D, cp, dq, dc, CD⟩ := ((order p q).mp pq).2.2
    obtain ⟨d', D', e, E, dq', er, ed, DE⟩ := ((order q r).mp qr).2.2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M dq' dq
    exact (order p r).mpr ⟨hp, hr, c, C, e, E, cp, er,
      fun x hx => dc x (ed x hx), fun x hx => DE x (CD x hx)⟩
  · intro p _ hp
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) P ((order p P).mp hp).2.1).elim

include Z in
/-- 两个同茎条件的实际有序对交共同加强两者。 -/
theoremₛ prikry_same_stem_refine_l {ω F T B G P R p q c C D : M.Domain}
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (members : ∀ r, M.mem r P ↔ ∃ a E, KPair_d M r a E ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G a E)
    (order : ∀ r s, Entry_d M r s R ↔ M.mem r P ∧ M.mem s P ∧ PrikryLe_d r s)
    (cp : KPair_d M p c C) (cq : KPair_d M q c D)
    (hC : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C) (hD : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c D) :
    ∃ r E, M.mem r P ∧ KPair_d M r c E ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c E ∧
      Entry_d M r p R ∧ Entry_d M r q R ∧ (∀ t, M.mem t E ↔ M.mem t C ∧ M.mem t D) := by
  obtain ⟨E, hE, cut⟩ := prikry_condition_inter_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pair hC hD
  obtain ⟨r, code⟩ := ((kp_pair_l (ZF.modelsKP Z))).total c E
  have hr := (members r).mpr ⟨c, E, code, hE⟩
  exact ⟨r, E, hr, code, hE,
    (order r p).mpr ⟨hr, (members p).mpr ⟨c, C, cp, hC⟩, c, E, c, C, code, cp,
      fun _ hx => hx, fun x hx => ((cut x).mp hx).1⟩,
    (order r q).mpr ⟨hr, (members q).mpr ⟨c, D, cq, hD⟩, c, E, c, D, code, cq,
      fun _ hx => hx, fun x hx => ((cut x).mp hx).2⟩, cut⟩

include Z in
/-- 如果右茎延长左茎且属于左树，则把左条件换到右茎后取交。 -/
theoremₛ prikry_nested_stem_refine_l {ω X F T B G P R p q c C d D : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (members : ∀ r, M.mem r P ↔ ∃ a E, KPair_d M r a E ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G a E)
    (order : ∀ r s, Entry_d M r s R ↔ M.mem r P ∧ M.mem s P ∧ PrikryLe_d r s)
    (cp : KPair_d M p c C) (dq : KPair_d M q d D)
    (hC : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C) (hD : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G d D)
    (hd : M.mem d C) (cd : M.MemberSubset c d) :
    ∃ r E, M.mem r P ∧ KPair_d M r d E ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G d E ∧
      Entry_d M r p R ∧ Entry_d M r q R ∧
      (∀ t, M.mem t E ↔ M.mem t C ∧ M.mem t D ∧ (M.MemberSubset d t ∨ M.MemberSubset t d)) := by
  obtain ⟨H, hH, cone⟩ := PrikryCondition_d.cone_l (kp_pair_l (ZF.modelsKP Z)) Z hw space hC hd cd
  obtain ⟨u, cu⟩ := ((kp_pair_l (ZF.modelsKP Z))).total d H
  obtain ⟨r, E, hr, cr, hE, _, rq, cut⟩ := prikry_same_stem_refine_l Z pair members order cu dq hH hD
  have read t : M.mem t E ↔ M.mem t C ∧ M.mem t D ∧ (M.MemberSubset d t ∨ M.MemberSubset t d) :=
    (cut t).trans ⟨fun ⟨ht, htD⟩ => ⟨((cone t).mp ht).1, htD, ((cone t).mp ht).2⟩,
      fun ⟨htC, htD, comp⟩ => ⟨(cone t).mpr ⟨htC, comp⟩, htD⟩⟩
  exact ⟨r, E, hr, cr, hE, (order r p).mpr
    ⟨hr, (members p).mpr ⟨c, C, cp, hC⟩, d, E, c, C, cr, cp, cd, fun t ht => ((read t).mp ht).1⟩, rq, read⟩

include Z in
/-- 两个保留同一分支全部前缀的条件有沿这条分支的共同加强。
    分支可作为外部的前缀谓词给出。 -/
theoremₛ prikry_branch_refine_l {ω X F T B G P R p q c C d D : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (members : ∀ r, M.mem r P ↔ ∃ a E, KPair_d M r a E ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G a E)
    (order : ∀ r s, Entry_d M r s R ↔ M.mem r P ∧ M.mem s P ∧ PrikryLe_d r s)
    (cp : KPair_d M p c C) (dq : KPair_d M q d D)
    (hC : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C) (hD : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G d D)
    (path : M.Domain → Prop)
    (linear : ∀ s t, path s → path t → M.MemberSubset s t ∨ M.MemberSubset t s)
    (hc : path c) (hd : path d)
    (traceC : ∀ t, path t → M.mem t C) (traceD : ∀ t, path t → M.mem t D) :
    ∃ r s E, M.mem r P ∧ KPair_d M r s E ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G s E ∧
      path s ∧ (∀ t, path t → M.mem t E) ∧ Entry_d M r p R ∧ Entry_d M r q R := by
  rcases linear c d hc hd with cd | dc
  · obtain ⟨r, E, hr, cr, hE, rp, rq, read⟩ :=
      prikry_nested_stem_refine_l Z hw space pair members order cp dq hC hD (traceC d hd) cd
    exact ⟨r, d, E, hr, cr, hE, hd, fun t ht => (read t).mpr ⟨traceC t ht, traceD t ht, linear d t hd ht⟩, rp, rq⟩
  · obtain ⟨r, E, hr, cr, hE, rq, rp, read⟩ :=
      prikry_nested_stem_refine_l Z hw space pair members order dq cp hD hC (traceD c hc) dc
    exact ⟨r, c, E, hr, cr, hE, hc, fun t ht => (read t).mpr ⟨traceD t ht, traceC t ht, linear c t hc ht⟩, rp, rq⟩

end YesMetaZFC.SetTheory.LargeCardinal
