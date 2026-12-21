import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.HullFixedLayer
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullUncollapse
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.RemarkableEmbeddings
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace

/-! # Devlin V.2.16：后继 Jensen 宏层的坐标下降 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

private theoremₛ sharp_stage_ordinal_part_fixed_l (Z : M.Models ZF)
    (tr : M.TransitiveSet C) (D η : ((rt_model_l C hn)).Domain)
    (cut : ∀ x, M.mem x η.val ↔ M.mem x D.val ∧ M.IsOrdinal x)
    {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} (elem : Pe_d e) (fixed : e D = D) : e η = η := by
  let k := ZF.modelsKP Z
  let φ : Formula 1 2 := .forallE (.iff (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound 2)) (KP.ord0_m .newest)))
  have closed : φ.FreeClosed :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, KP.ord0_m_freeClosed _ rfl⟩
  let ρ (v : ((rt_model_l C hn)).Domain) : Env ((rt_model_l C hn)) 2 := ⟨Fin.cases v (fun _ => D), fun _ => D⟩
  have read (v : ((rt_model_l C hn)).Domain) : Formula.satisfies (ρ v) φ ↔
      ∀ x : ((rt_model_l C hn)).Domain, M.mem x.val v.val ↔ M.mem x.val D.val ∧ M.IsOrdinal x.val := by
    change Formula.satisfies (ρ v) (.forallE (.iff (.mem .newest (.bound 1))
      (.conj (.mem .newest (.bound 2)) (KP.ord0_m .newest)))) ↔ _
    rw [Formula.satisfies_forall_iff]
    refine forall_congr' fun x => ?_
    rw [Formula.satisfies_iff_iff, Formula.satisfies_conj_iff]
    exact iff_congr (Formula.satisfies_mem_iff ((ρ v).push x) .newest (.bound 1))
      (and_congr (Formula.satisfies_mem_iff ((ρ v).push x) .newest (.bound 2))
        (sharp_layer_ordinal_l k tr hn ((ρ v).push x) .newest))
  have bind : (image_env_l e (ρ η)).bound = (ρ (e η)).bound :=
    funext (Fin.cases rfl fun _ => fixed)
  have target := (read (e η)).mp ((Formula.closed_env_l φ closed bind).mp
    ((elem φ closed (ρ η)).mp ((read η).mpr fun x => cut x.val)))
  apply Subtype.ext
  apply Z.1.eq_of_same_members
  intro x
  exact ⟨fun hx => (cut x).mpr ((target ⟨x, tr _ (e η).property x hx⟩).mp hx),
    fun hx => (target ⟨x, tr D.val D.property x ((cut x).mp hx).1⟩).mpr ((cut x).mp hx)⟩

private theoremₛ sharp_stage_successor_fixed_l (Z : M.Models ZF)
    (tr : M.TransitiveSet C) (x y : ((rt_model_l C hn)).Domain) (step : M.SuccessorOf x.val y.val)
    {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} (elem : Pe_d e) (fixed : e y = y) : e x = x := by
  let ρ : Env ((rt_model_l C hn)) 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let φ : Formula 1 2 := KP.succ0_m .newest (.bound 1)
  have closed : φ.FreeClosed := KP.succ0_m_freeClosed _ _ rfl rfl
  have ex := rt_model_ext_l Z.1 tr hn
  have localStep := (rt_successor_l tr hn Z.1 x y).mpr step
  have transported : ((rt_model_l C hn)).SuccessorOf (e x) (e y) :=
    (KP.succ0_sat_l ex (image_env_l e ρ) .newest (.bound 1)).mp
      ((elem φ closed ρ).mp ((KP.succ0_sat_l ex ρ .newest (.bound 1)).mpr localStep))
  rw [fixed] at transported
  exact ex.eq_of_same_members (e x) x fun w => (transported w).trans (localStep w).symm

/-- 在后继宏层中，相邻 Jensen 层的序数差恰是一段有限后继。原逐点移动
    会固定前驱层、其序数截口及移动点的直接前驱，因此所有坐标都已位于前驱层。 -/
theoremₛ sharp_tail_subset_predecessor_jensen_l (Z : M.Models ZF)
    {ω α β D θ H E : M.Domain} (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (step : M.SuccessorOf α β)
    (layer : Jh_value_d α C) (old : Jh_value_d β D) (lim : M.IsLimitOrdinal θ)
    (HC : M.MemberSubset H C)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (moves : SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H)) :
    M.MemberSubset H D := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let oa := KP.successor_isOrdinal k ob step
  let ow := hw.isOrdinal k
  obtain_dep ⟨b, bEmpty, _⟩ := hw.1.1
  obtain_dep ⟨D', old'⟩ := ja_value_exists_l K b β
  obtain_dep ⟨C', layer'⟩ := ja_value_exists_l K b α
  have sameD : D' = D := jh_value_unique_l K (ja_empty_l K bEmpty old') old
  have sameC : C' = C := jh_value_unique_l K (ja_empty_l K bEmpty layer') layer
  subst D'
  subst C'
  obtain_dep ⟨η, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z I ω ob
  obtain_dep ⟨σ, add, _⟩ := ZF.ordinalAddition_existsUnique Z I η ow
  have mult : M.IsOrdinalMultiplication I σ ω α :=
    (ZF.ordinalMultiplication_successor_iff Z I ow ob step).mpr ⟨η, mul, add⟩
  have cutD := ja_height_l Z hw ob mul old'
  have cutC := ja_height_l Z hw oa mult layer'
  have oη := ZF.ordinalMultiplication_isOrdinal Z I ow ob mul
  have ησ : M.mem η σ := (ZF.ordinalAddition_mem_iff Z I ow add).mpr
    (.inr ⟨b, hw.empty_mem_l Z.1 bEmpty, (ZF.ordinalAddition_zero_iff Z I bEmpty).mpr rfl⟩)
  have trC := jh_value_transitive_l K layer
  let d : ((rt_model_l C hn)).Domain := ⟨D, jh_value_mem_l K step.predecessor_mem old layer⟩
  let wall : ((rt_model_l C hn)).Domain := ⟨η, ((cutC η).mp ησ).1⟩
  intro x hx
  apply Classical.byContradiction
  intro xD
  obtain_dep ⟨i, hi, ix⟩ := en.2 x hx
  obtain_dep ⟨j, hj, ij⟩ := lim.2.2 i hi
  obtain_dep ⟨y, hy, jy⟩ := en.1.1.2.2 j hj
  have xy := inc.2 i hi j hj ij x y ix jy
  have ox := inc.1.2 i hi x ix
  let a : ((rt_model_l C hn)).Domain := ⟨x, HC x hx⟩
  let v : ((rt_model_l C hn)).Domain := ⟨y, HC y hy⟩
  obtain_dep ⟨e, elem, action, lower, _⟩ := moves a v hx hy xy
  have fixed : e d = d := sharp_predecessor_jensen_fixed_l K ob step layer old elem
  have fixedA : e a = a := by
    have xσ := (cutC x).mpr ⟨HC x hx, ox⟩
    rcases (ZF.ordinalAddition_mem_iff Z I ow add).mp xσ with xη | ⟨n, nw, sum⟩
    · exact (xD ((cutD x).mp xη).1).elim
    · by_cases empty : ∀ p, ¬ M.mem p n
      · have same : a = wall := Subtype.ext ((ZF.ordinalAddition_zero_iff Z I empty).mp sum)
        rw [same]
        exact sharp_stage_ordinal_part_fixed_l Z trC d wall cutD elem fixed
      · obtain_dep ⟨m, mw, nm⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw
          (Classical.not_forall_not.mp empty)
        obtain_dep ⟨p, _, xp⟩ := (ZF.ordinalAddition_successor_iff Z I (ow.mem mw) nm).mp sum
        let prev : ((rt_model_l C hn)).Domain := ⟨p, trC x a.property p xp.predecessor_mem⟩
        exact sharp_stage_successor_fixed_l Z trC a prev xp (e := e) elem (lower prev xp.predecessor_mem)
  have same : y = x := congrArg Subtype.val (action.symm.trans fixedA)
  rw [same] at xy
  exact KP.mem_irrefl_d k x xy

end YesMetaZFC.SetTheory.InnerModel
