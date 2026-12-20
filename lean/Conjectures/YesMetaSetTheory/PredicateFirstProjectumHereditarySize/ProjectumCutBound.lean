import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumCutSelection

/-! # 截点层内的小集具有统一界

若所选初段覆盖截点层，用小集成员的编号和该成员所选初段内的编号来编码
截点以下的序数。每个序数可在原层选择一个编码，且两个序数不会共用编码。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
private set_predicate Ra_cut_square_d / ra_cut_square_m (X L P H θ G a q) in M using e :=
  ⟪∃ x ∈ X, ∃ p ∈ P, ∃ W ∈ L, ∃ F ∈ L, ∃ i ∈ θ, ∃ j ∈ θ,
    rd_entry0_sat_l(x,p,H) ∧ kpair0_sat_l(p,W,F) ∧
    rd_entry0_sat_l(x,i,G) ∧ rd_entry0_sat_l(a,j,F) ∧ kpair0_sat_l(q,i,j)⟫

private theoremₛ ra_cut_square_delta_l {n} (X L P H θ G a q : Term n) :
    (ra_cut_square_m X L P H θ G a q).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))))

/-- 原层中可编号到 θ 的截点层子集包含于截点层的某个成员。 -/
theoremₛ Ra_cardinal_cut_d.bound_l (Z : M.Models ZF) {ω A α C b L θ μ X G}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α) (lim : M.IsLimitOrdinal b)
    (ba : M.mem b α) (lev : Ja_value_d A b L) (height : Ra_height_d μ L)
    (cut : Ra_cardinal_cut_d (ZF.modelsKP Z) C θ μ)
    (xC : M.mem X C) (gC : M.mem G C)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) G X θ)
    (sub : M.MemberSubset X L) : ∃ W, M.mem W L ∧ M.MemberSubset X W := by
  classical
  apply Classical.byContradiction
  intro no
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have lC := ja_value_mem_l K ba lev hC
  have θC := (ja_value_trans_l K hC) L lC θ ((height θ).mp cut.baseMem).1
  obtain_dep ⟨P,H,pC,hC',fn,rows,cover⟩ :=
    cut.cofinal_rows_l Z hw oa hC acc lim ba lev height xC sub (fun W wL s => no ⟨W,wL,s⟩)
  obtain_dep ⟨Q,J,qC,jC,prod,square⟩ := ja_square_into_l Z hw oa hC cut.baseLimit θC
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ ra_cut_square_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) .newest (.bound 1)
    delta0 := deltaₛ ra_cut_square_delta_l .. }
  let η : Env M 6 := ⟨fun i => [X,L,P,H,θ,G].get i,fun _ => X⟩
  have sat q a : φ.toBinarySchema.denote η q a ↔ Ra_cut_square_d X L P H θ G a q := by
    simp only [φ,schema_read,ra_cut_square_sat_l Z.1]
    rfl
  have total a (aμ : M.mem a μ) : ∃ q, M.mem q Q ∧ φ.toBinarySchema.denote η q a := by
    obtain_dep ⟨x,p,W,F,xX,pP,wL,fL,xp,tag,aW⟩ := cover a ((height a).mp aμ).1
    obtain_dep ⟨U,E,_,_,pair,inj⟩ := rows x p xp
    obtain ⟨sameSet,sameGraph⟩ := kpair_injective_l M pair tag
    subst U E
    obtain_dep ⟨i,iθ,xi⟩ := number.1.2.2 x xX
    obtain_dep ⟨j,jθ,aj⟩ := inj.1.2.2 a aW
    obtain_dep ⟨q,ij⟩ := I.total i j
    exact ⟨q,(prod q).mpr ⟨i,iθ,j,jθ,ij⟩,(sat q a).mpr
      ⟨x,xX,p,pP,W,wL,F,fL,i,iθ,j,jθ,xp,tag,xi,aj,ij⟩⟩
  obtain_dep ⟨E,eC,efn,read⟩ := ja_uniform_l Z oa hC cut.inside qC φ η
    (Fin.cases xC (Fin.cases lC (Fin.cases pC (Fin.cases hC' (Fin.cases θC
      (Fin.cases gC (fun i => i.elim0))))))) total
  have inject : M.IsSetInjectionFromTo I E μ Q := by
    refine ⟨fn0_function_l k efn,?_⟩
    intro a d q aq dq
    obtain_dep ⟨x,_,p,_,W,_,F,_,i,_,j,_,xp,tag,xi,aj,ij⟩ := (sat q a).mp (read a q aq)
    obtain_dep ⟨y,_,r,_,V,_,T,_,s,_,t,_,yr,tag',ys,dt,st⟩ := (sat q d).mp (read d q dq)
    obtain ⟨sameIndex,sameValue⟩ := kpair_injective_l M ij st
    subst s t
    have sameSource := number.2 x y i xi ys
    subst y
    have sameRow := (fn0_function_l k fn).1.2 x p r xp yr
    subst r
    obtain ⟨sameSet,sameGraph⟩ := kpair_injective_l M tag tag'
    subst V T
    obtain_dep ⟨U,K',_,_,pr,inj⟩ := rows x p xp
    obtain ⟨sameDomain,sameInjection⟩ := kpair_injective_l M pr tag
    subst U K'
    exact inj.2 a d j aj dt
  obtain_dep ⟨F,fC,inj⟩ :=
    ja_comp_inj_l Z oa hC cut.inside qC θC eC jC inject square
  exact cut.large F fC inj

end YesMetaZFC.SetTheory.InnerModel
