import Conjectures.YesMetaSetTheory.PredicateFirstProjectumHereditarySize.ProjectumCutSubset
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # 为小集的成员统一选择截点层的规范初段 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
private set_predicate Ra_cut_initial_d / ra_cut_initial_m (L R W) in M using e :=
  ⟪∀ v ∈ W, ∀ z ∈ L, rd_entry0_sat_l(z,v,R) → z ∈ W⟫

private theoremₛ ra_cut_initial_delta_l {n} (L R W : Term n) :
    (ra_cut_initial_m L R W).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))

private theoremₛ ja_cut_order_cover_l (Z : M.Models ZF) {A α C b L}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal b)
    (lev : Ja_value_d A b L) (lC : M.mem L C) :
    ∃ R, M.mem R C ∧
      M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) R L ∧
      ∀ y, M.mem y L → ∃ W, M.mem W L ∧ M.mem y W ∧ Ra_cut_initial_d L R W := by
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨i,R,oi,p,hp,tag⟩ := ja_order_rep_l Z ob lev
  have rep : Ra_order_value_d A i L R := ⟨p,hp,tag⟩
  obtain_dep ⟨D,dC,dTr,pD,_⟩ :=
    ra_order_history_in_l K (ja_value_closed_l K oa hC) tr lC oi hp tag
  have rC := tr D dC R (po_pair_bound_l dTr pD tag).2
  refine ⟨R,rC,(ra_order_coherence_l K oi rep).2.1,?_⟩
  intro y yL
  obtain_dep ⟨j,W,wL,S,oj,lower,yW⟩ := ja_order_cover_l Z ob lev yL
  have init := ra_order_inside_l K oj oi lower rep wL
  exact ⟨W,wL,yW,fun v vW z _ zv => ((init.2 z v vW).mp zv).1⟩

variable (e : Extensional M) in
private set_predicate Ra_cut_numbered_d / ra_cut_numbered_m (L R θ p x) in M using e :=
  ⟪∃ W ∈ L, ∃ f ∈ L, kpair0_sat_l(p,W,f) ∧ x ∈ W ∧
    Ra_cut_initial_d(L,R,W) ∧ Co_inj0_d(W,θ,f)⟫

private theoremₛ ra_cut_numbered_delta_l {n} (L R θ p x : Term n) :
    (ra_cut_numbered_m L R θ p x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (.mem ..)
    (.conj (ra_cut_initial_delta_l ..) (co_inj0_delta_l ..)))))

/-- 从无统一层界的小集中选择较早初段，选出的初段覆盖整个截点层。 -/
theoremₛ Ra_cardinal_cut_d.cofinal_rows_l (Z : M.Models ZF) {ω A α C b L θ μ X}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α) (lim : M.IsLimitOrdinal b)
    (ba : M.mem b α) (lev : Ja_value_d A b L) (height : Ra_height_d μ L)
    (cut : Ra_cardinal_cut_d (ZF.modelsKP Z) C θ μ)
    (xC : M.mem X C) (sub : M.MemberSubset X L)
    (unbounded : ∀ W, M.mem W L → ¬ M.MemberSubset X W) :
    ∃ P H, M.mem P C ∧ M.mem H C ∧ Fn0_d X P H ∧
      (∀ x p, Rd_entry_d x p H → ∃ W F,
        M.mem W L ∧ M.mem F L ∧ KPair_d M p W F ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F W θ) ∧
      ∀ a, M.mem a L → ∃ x p W F, M.mem x X ∧ M.mem p P ∧
        M.mem W L ∧ M.mem F L ∧ Rd_entry_d x p H ∧ KPair_d M p W F ∧ M.mem a W := by
  classical
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have lC := ja_value_mem_l K ba lev hC
  have θC := ja_value_trans_l K hC L lC θ ((height θ).mp cut.baseMem).1
  obtain_dep ⟨R,rC,wo,cover⟩ := ja_cut_order_cover_l Z oa hC lim.1 lev lC
  obtain_dep ⟨P,pC,prod⟩ := ja_prod_l k (ja_value_closed_l K oa hC).1 lC lC
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ra_cut_numbered_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ ra_cut_numbered_delta_l .. }
  let η : Env M 3 := ⟨fun j => [L,R,θ].get j,fun _ => L⟩
  have sat p x : φ.toBinarySchema.denote η p x ↔ Ra_cut_numbered_d L R θ p x := by
    simp only [φ,schema_read,ra_cut_numbered_sat_l Z.1]
    rfl
  have total x (xX : M.mem x X) : ∃ p, M.mem p P ∧ φ.toBinarySchema.denote η p x := by
    obtain_dep ⟨W,wL,xW,init⟩ := cover x (sub x xX)
    obtain_dep ⟨F,fL,number⟩ := cut.set_number_l Z hw oa hC acc lim ba lev height wL
    obtain_dep ⟨p,pair⟩ := I.total W F
    exact ⟨p,(prod p).mpr ⟨W,wL,F,fL,pair⟩,
      (sat p x).mpr ⟨W,wL,F,fL,pair,xW,init,(co_inj0_iff_l k).mpr number⟩⟩
  obtain_dep ⟨H,hC',fn,read⟩ := ja_uniform_l Z oa hC xC pC φ η
    (Fin.cases lC (Fin.cases rC (Fin.cases θC (fun i => i.elim0)))) total
  refine ⟨P,H,pC,hC',fn,?_,?_⟩
  · intro x p xp
    obtain_dep ⟨W,wL,F,fL,pair,_,_,number⟩ := (sat p x).mp (read x p xp)
    exact ⟨W,F,wL,fL,pair,(co_inj0_iff_l k).mp number⟩
  · intro a aL
    obtain_dep ⟨U,uL,aU,initU⟩ := cover a aL
    have exist : ∃ x, M.mem x X ∧ ¬ M.mem x U := by
      exact Classical.byContradiction fun none =>
        unbounded U uL (fun x xX => Classical.byContradiction (fun h => none ⟨x,xX,h⟩))
    obtain_dep ⟨x,xX,notU⟩ := exist
    have xL := sub x xX
    have ax : Rd_entry_d a x R := by
      rcases wo.linear.2.2 a aL x xL with eq | ax | xa
      · exact (notU (Z.1.eq_of_same_members a x eq ▸ aU)).elim
      · exact ax
      · exact (notU (initU a aU x xL xa)).elim
    obtain_dep ⟨p,pP,xp⟩ := fn.2.1 x xX
    obtain_dep ⟨W,wL,F,fL,pair,xW,initW,_⟩ := (sat p x).mp (read x p xp)
    exact ⟨x,p,W,F,xX,pP,wL,fL,xp,pair,initW x xW a aL ax⟩

end YesMetaZFC.SetTheory.InnerModel
