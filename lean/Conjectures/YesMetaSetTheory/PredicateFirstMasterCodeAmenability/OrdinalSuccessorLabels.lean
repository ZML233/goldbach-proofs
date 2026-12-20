import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice

/-! # 序数继承一步的层内标签 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_os_label_d / ra_os_label_m (θ X J e o a y) in M using k.1 :=
  ⟪∃ p ∈ X, ((a ∈ θ ∧ kpair0_sat_l(p,o,a)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(a,θ) ∧ kpair0_sat_l(p,e,e))) ∧ rd_entry0_sat_l(p,y,J)⟫

private theoremₛ ra_os_label_delta_l {d} (θ X J e o a y : Term d) :
    (ra_os_label_m θ X J e o a y).IsDelta0 :=
  .existsMem _ (.conj (.disj (.conj (.mem ..) (kpair0_delta_l ..))
    (.conj (.atom ..) (kpair0_delta_l ..))) (rd_entry0_delta_l ..))

/-- 用两个内部自然数标记，把 θ+1 单射到非零极限 θ，图属于包含两者的原层。 -/
theoremₛ ja_ordinal_successor_injection_l (Z : M.Models ZF) {ω A α C θ τ X J}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (lim : M.IsLimitOrdinal θ) (s : M.SuccessorOf τ θ)
    (θC : M.mem θ C) (τC : M.mem τ C) (xC : M.mem X C) (jC : M.mem J C)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) X θ θ)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J X θ) :
    ∃ f, M.mem f C ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f τ θ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  have low := ra_limit_omega_l Z hw lim
  obtain_dep ⟨e,empty,ew⟩ := hw.1.1
  obtain_dep ⟨o,eo,ow⟩ := hw.1.2 e ew
  have ne : e ≠ o := fun eq => empty e (eq.symm ▸ eo.predecessor_mem)
  have eθ := low e ew
  have oθ := low o ow
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ ra_os_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest (.bound 1)
    delta0 := deltaₛ ra_os_label_delta_l .. }
  let η : Env M 5 := ⟨fun j => [θ,X,J,e,o].get j,fun _ => e⟩
  have read y a : φ.toBinarySchema.denote η y a ↔ Ra_os_label_d θ X J e o a y := by
    simp only [φ,schema_eval,ra_os_label_sat_l k]
    rfl
  have total a (aτ : M.mem a τ) : ∃ y, M.mem y θ ∧ φ.toBinarySchema.denote η y a := by
    rcases (s a).mp aτ with aθ | same
    · obtain_dep ⟨p,tag⟩ := I.total o a
      have pX := (prod p).mpr ⟨o,oθ,a,aθ,tag⟩
      obtain_dep ⟨y,yθ,py⟩ := inj.1.2.2 p pX
      exact ⟨y,yθ,(read y a).mpr ⟨p,pX,.inl ⟨aθ,tag⟩,py⟩⟩
    · obtain_dep ⟨p,tag⟩ := I.total e e
      have pX := (prod p).mpr ⟨e,eθ,e,eθ,tag⟩
      obtain_dep ⟨y,yθ,py⟩ := inj.1.2.2 p pX
      exact ⟨y,yθ,(read y a).mpr ⟨p,pX,.inr ⟨Z.1.eq_of_same_members a θ same,tag⟩,py⟩⟩
  obtain_dep ⟨f,fC,fn,graph⟩ := ja_uniform_l Z oa hC τC θC φ η
    (Fin.cases θC (Fin.cases xC (Fin.cases jC (Fin.cases (tr θ θC e eθ)
      (Fin.cases (tr θ θC o oθ) (fun j => j.elim0)))))) total
  refine ⟨f,fC,fn0_function_l k fn,fun a b y ay by' => ?_⟩
  obtain_dep ⟨p,_,la,py⟩ := (read y a).mp (graph a y ay)
  obtain_dep ⟨q,_,lb,qy⟩ := (read y b).mp (graph b y by')
  have eq := inj.2 p q y py qy
  subst q
  rcases la with ⟨_,pa⟩ | ⟨aθ,pa⟩ <;> rcases lb with ⟨_,pb⟩ | ⟨bθ,pb⟩
  · exact (kpair_injective_l M pa pb).2
  · exact (ne (kpair_injective_l M pb pa).1).elim
  · exact (ne (kpair_injective_l M pa pb).1).elim
  · exact aθ.trans bθ.symm

end YesMetaZFC.SetTheory.InnerModel
