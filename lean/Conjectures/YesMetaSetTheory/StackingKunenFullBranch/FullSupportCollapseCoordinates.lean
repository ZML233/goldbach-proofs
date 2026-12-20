import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.FullSupportCollapse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderCritical

/-! # 全长坍塌在被测子集之下的取值

恒等函数的像在每枚坐标处取该坐标本身，因此求值范围覆盖 λ。
内部基础公理保证坍塌逐点固定这段传递范围，也固定范围中的 λ 子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z

private theoremₛ stacking_collapse_value_eq_l {D B V R T F p x y : M.Domain}
    (fn : Fn0_d D B V) (collapse : Wc_map_d D R T F)
    (read : ∀ p q x y, Rd_entry_d p x V → Rd_entry_d q y V → (Rd_entry_d p q R ↔ M.mem x y))
    (px : Rd_entry_d p x V) (py : Rd_entry_d p y F)
    (cover : ∀ u, M.mem u x → ∃ q, Rd_entry_d q u V)
    (fixed : ∀ u, M.mem u x → ∀ q v, Rd_entry_d q u V → Rd_entry_d q v F → v = u) : y = x := by
  have equation := (collapse.graph_l.2 p y py).2.2
  apply Z.1.eq_of_same_members y x
  intro u
  constructor
  · intro uy
    obtain_dep ⟨q, qD, qp, qu⟩ := (equation u).mp uy
    obtain_dep ⟨v, _, qv⟩ := fn.2.1 q qD
    have vx := (read q p v x qv px).mp qp
    exact (fixed v vx q u qv qu).symm ▸ vx
  · intro ux
    obtain_dep ⟨q, qu⟩ := cover u ux
    have qD := (fn.bound_l qu).1
    obtain_dep ⟨v, _, qv⟩ := collapse.function.2.1 q qD
    exact (equation u).mpr ⟨q, qD, (read q p u x qu px).mpr ux, fixed u ux q v qu qv ▸ qv⟩

/-- 求值图的范围覆盖实际序数 λ 后，任何落在 λ 内的求值及任何被
    λ 包含的集合求值都与同一代表处的传递坍塌值相等。 -/
theoremₛ stacking_full_support_collapse_subsets_l {lam D B V R T F : M.Domain}
    (olam : M.IsOrdinal lam) (fn : Fn0_d D B V) (collapse : Wc_map_d D R T F)
    (read : ∀ p q x y, Rd_entry_d p x V → Rd_entry_d q y V → (Rd_entry_d p q R ↔ M.mem x y))
    (cover : ∀ ξ, M.mem ξ lam → ∃ p, Rd_entry_d p ξ V) :
    ∀ p x y, Rd_entry_d p x V → Rd_entry_d p y F → M.MemberSubset x lam → y = x := by
  obtainₛ Bad, bad := ⟪x ∈ lam | ∃ p, ∃ y, rd_entry0_sat_l(p,x,V) ∧ rd_entry0_sat_l(p,y,F) ∧
    y ≠ x⟫
  have below x (xlam : M.mem x lam) p y (px : Rd_entry_d p x V) (py : Rd_entry_d p y F) : y = x := by
    apply Classical.byContradiction
    intro neq
    obtain_dep ⟨u, uBad, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨x, (bad x).mpr ⟨xlam,p,y,px,py,neq⟩⟩
    obtain_dep ⟨ulam,q,v,qu,qv,ne⟩ := (bad u).mp uBad
    have inside := olam.transitive u ulam
    apply ne (stacking_collapse_value_eq_l Z fn collapse read qu qv (fun t ht => cover t (inside t ht)) ?_)
    intro t tu r w rt rw
    exact Classical.byContradiction (fun no => least t ((bad t).mpr ⟨inside t tu,r,w,rt,rw,no⟩) tu)
  intro p x y px py sub
  exact stacking_collapse_value_eq_l Z fn collapse read px py (fun u hu => cover u (sub u hu))
    (fun u hu => below u (sub u hu))

/-- 同一个原栈恒等函数的像覆盖 λ。这里读出的是求值图的边。 -/
theoremₛ stacking_full_evaluation_covers_length_l {κ lam A B j G V : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (pool : Dj_stock_d κ A G (fun f => M.mem f A)) (inside : M.MemberSubset κ A)
    (eval : ∀ p x, Rd_entry_d p x V ↔ ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ lam ∧ KPair_d M p f ξ ∧
      ∃ g, Rd_entry_d f g j ∧ Rd_entry_d ξ x g) :
    ∀ ξ, M.mem ξ lam → ∃ p, Rd_entry_d p ξ V := by
  obtain_dep ⟨d,dG,identity⟩ := pool.identity_l Z inside
  obtain ⟨fd,dA⟩ := (pool.read d).mp dG
  obtain_dep ⟨e,_,de⟩ := map.inject.1.2.2 d dA
  let φ : Formula 1 2 := Formula.forallMem .newest (rd_entry0_m .newest .newest (.bound 2))
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have read a b : Formula.satisfies (ρ a b) φ ↔ ∀ i, M.mem i a → Rd_entry_d i i b := by
    simp only [φ, Formula.satisfies_forallMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have transfer := map.delta (φ := φ) (.forallMem _ (rd_entry0_delta_l ..))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) (ρ κ d) (ρ lam e)
    (Fin.cases (.inl map.move) (fun _ => .inl de))
  have ids i (ik : M.mem i κ) : Rd_entry_d i i d := by
    obtain_dep ⟨v,_,iv⟩ := fd.2.1 i ik
    exact (identity i v iv).symm ▸ iv
  have image := (read lam e).mp (transfer.mp ((read κ d).mpr ids))
  intro ξ ξlam
  obtain ⟨p,tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total d ξ
  exact ⟨p, (eval p ξ).mpr ⟨d,dG,ξ,ξlam,tag,e,de,image ξ ξlam⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
