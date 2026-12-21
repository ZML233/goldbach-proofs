import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullCoordinatesCollapse
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.RemarkableTerms

/-! # Tail term values in the actual collapse of the Devlin hull -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

/-- The graph of the original finite term is preserved and reflected by an
    elementary map of the pure language. -/
private theoremₛ sharp_projected_term_image_l {M N P : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ω T : M.Domain} {k : Nat} {e : N.Domain → P.Domain}
    (elem : Pe_d e) (ext : Extensional N) (extTarget : Extensional P)
    (v : Fin k → N.Domain) (u x : N.Domain)
    (t : Wt_term_m (Fin k) (St_label_m I ω T)) :
    St_term_native_d I v u t x ↔
      St_term_native_d I (fun i => e (v i)) (e u) t (e x) := by
  let ρ : Env N (k + 1 + 1) := ⟨Fin.lastCases x (Fin.lastCases u v), fun _ => u⟩
  let args (i : Fin k) : Term (k + 1 + 1) := .bound i.castSucc.castSucc
  let dflt : Term (k + 1 + 1) := .bound (Fin.last k).castSucc
  let output : Term (k + 1 + 1) := .bound (Fin.last (k + 1))
  let φ := st_term_m I t args dflt output
  have closed : φ.FreeClosed := st_term_closed_l I t args dflt output (fun _ => rfl) rfl rfl
  have arg (i : Fin k) : (args i).eval ρ = v i := by
    simp only [args, ρ, Definitional.Term.eval, Fin.lastCases_castSucc]
  have defaultValue : dflt.eval ρ = u := by
    simp only [dflt, ρ, Definitional.Term.eval, Fin.lastCases_castSucc, Fin.lastCases_last]
  have resultValue : output.eval ρ = x := by
    simp only [output, ρ, Definitional.Term.eval, Fin.lastCases_last]
  have source := st_term_native_sat_l I ext t ρ args dflt output
  have target := st_term_native_sat_l I extTarget t (image_env_l e ρ) args dflt output
  simp only [arg, defaultValue, resultValue] at source
  simp only [eval_image_env_l, arg, defaultValue, resultValue] at target
  exact source.symm.trans ((pure_raise_sat_l φ ρ).symm.trans
    ((elem (pure_raise_m φ) (pure_raise_closed_l φ closed) ρ).trans
      ((pure_raise_sat_l φ (image_env_l e ρ)).trans target)))

variable {M : Structure.{u}} (Z : M.Models ZF)
variable {C B : M.Domain}
variable {hn : Nonempty {x // M.mem x C}} {hb : Nonempty {x // M.mem x B}}

/-- Inverting the given collapse and entering the original hull preserves truth.
    The image-tail predicate reads the same two enumeration graphs. -/
theoremₛ SharpOrdinalHull_d.projected_tails_l
    {a : ((rt_model_l C hn)).Domain} {H X V F θ E G : M.Domain}
    (shell : SharpOrdinalHull_d hn a H X) (iso : Mc_iso_d X B F)
    (source : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (target : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ V)
    (rows : ∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F)
    (hb : Nonempty {x // M.mem x B}) :
    ∃ j : (rt_model_l B hb).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧
      (∀ x, Rd_entry_d (j x).val x.val F) ∧
      (∀ x y : (rt_model_l B hb).Domain, M.mem x.val y.val ↔ M.mem (j x).val (j y).val) ∧
      (∀ x : (rt_model_l B hb).Domain, M.mem x.val V ↔ M.mem (j x).val H) := by
  let Q := rt_model_l X shell.nonempty
  let P := rt_model_l B hb
  let incl (y : Q.Domain) : ((rt_model_l C hn)).Domain := ⟨y.val, shell.subset y.val y.property⟩
  have total (x : P.Domain) : ∃ y : Q.Domain, Rd_entry_d y.val x.val F := by
    obtain_dep ⟨y, yx⟩ := iso.onto x.val x.property
    exact ⟨⟨y, (iso.function.bound_l yx).1⟩, yx⟩
  obtain_dep ⟨f, graph⟩ := Classical.axiomOfChoice total
  let j (x : P.Domain) := incl (f x)
  have el : Pe_d j := by
    intro n φ closed ρ
    exact (iso.toMc_map_d.formula_l shell.nonempty hb φ closed (image_env_l f ρ) ρ
      (fun i => graph (ρ.bound i))).symm.trans (shell.elementary_l φ closed (image_env_l f ρ))
  have read (x : P.Domain) : Rd_entry_d (j x).val x.val F := graph x
  refine ⟨j, el, read, fun x y => (iso.member _ _ _ _ (read x) (read y)).symm, ?_⟩
  intro y
  constructor
  · intro hy
    obtain_dep ⟨i, _, iy⟩ := target.2 y.val hy
    obtain_dep ⟨x, ix, xy⟩ := (rows i y.val).mp iy
    exact iso.injective _ _ _ xy (read y) ▸ source.1.1.output_mem_of_pairMember ix
  · intro hy
    obtain_dep ⟨i, _, iy⟩ := source.2 (j y).val hy
    exact target.1.1.output_mem_of_pairMember ((rows i y.val).mpr ⟨(j y).val, iy, read y⟩)

/-- The actual tail equality is reflected by the elementary inverse of the collapse.
    Both evaluations use the same term and the same default in the collapsed model. -/
theoremₛ sharp_projected_tail_remarkable_l {ω T H V : M.Domain}
    (trC : M.TransitiveSet C) (trB : M.TransitiveSet B)
    (j : ((rt_model_l B hb)).Domain → ((rt_model_l C hn)).Domain) (el : Pe_d j)
    (mem : ∀ x y : ((rt_model_l B hb)).Domain, M.mem x.val y.val ↔ M.mem (j x).val (j y).val)
    (tail : ∀ x, M.mem x.val V → M.mem (j x).val H)
    (ord : ∀ x, M.mem x H → M.IsOrdinal x)
    (moves : SharpTailMoves_d (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H)) :
    SharpRemarkable_d (kp_pair_l (ZF.modelsKP Z)) ω T (fun x : ((rt_model_l B hb)).Domain => M.mem x.val V) := by
  let extC := rt_model_ext_l Z.1 trC hn
  let extB := rt_model_ext_l Z.1 trB hb
  have tr (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val H) : ((rt_model_l C hn)).TransitiveSet x :=
    fun y hy z hz => (ord x.val hx).transitive y.val hy z.val hz
  have original : SharpRemarkable_d (kp_pair_l (ZF.modelsKP Z)) ω T (fun x : ((rt_model_l C hn)).Domain => M.mem x.val H) :=
    moves.remarkable_l extC tr
  intro r n c early late t hEarly hLate earlyOrder lateOrder sep headLow u x uLow xLow value
  have left : (fun i : Fin (r + (n + 1)) => j (Fin.addCases c early i)) =
      Fin.addCases (j ∘ c) (j ∘ early) := by
    funext i
    refine Fin.addCases (motive := fun h =>
      j (Fin.addCases c early h) = Fin.addCases (j ∘ c) (j ∘ early) h) ?_ ?_ i
    · intro h
      simp only [Function.comp_apply, Fin.addCases_left]
    · intro h
      simp only [Function.comp_apply, Fin.addCases_right]
  have right : (fun i : Fin (r + (n + 1)) => j (Fin.addCases c late i)) =
      Fin.addCases (j ∘ c) (j ∘ late) := by
    funext i
    refine Fin.addCases (motive := fun h =>
      j (Fin.addCases c late h) = Fin.addCases (j ∘ c) (j ∘ late) h) ?_ ?_ i
    · intro h
      simp only [Function.comp_apply, Fin.addCases_left]
    · intro h
      simp only [Function.comp_apply, Fin.addCases_right]
  let eval (inputs : Fin (r + (n + 1)) → ((rt_model_l C hn)).Domain) : Prop :=
    St_term_native_d (kp_pair_l (ZF.modelsKP Z)) inputs (j u) t (j x)
  have imageEarly : eval (fun i => j (Fin.addCases c early i)) :=
    (sharp_projected_term_image_l (e := j) el extB extC
      (fun i => Fin.addCases c early i) u x t).mp value
  have same := @original r n (j ∘ c) (j ∘ early) (j ∘ late) t
    (fun i => tail _ (hEarly i)) (fun i => tail _ (hLate i))
    (fun i k h => (mem _ _).mp (earlyOrder i k h))
    (fun i k h => (mem _ _).mp (lateOrder i k h))
    (fun i k => (mem _ _).mp (sep i k)) (fun i => (mem _ _).mp (headLow i))
    (j u) (j x) ((mem _ _).mp uLow) ((mem _ _).mp xLow) (Eq.mp (congrArg eval left) imageEarly)
  have imageLate : eval (fun i => j (Fin.addCases c late i)) :=
    Eq.mpr (congrArg eval right) same.1
  have value' : St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases c late) u t x :=
    (sharp_projected_term_image_l (e := j) el extB extC
      (fun i => Fin.addCases c late i) u x t).mpr imageLate
  exact ⟨value', fun _ w => sharp_term_unique_l (Fin.addCases c late) u t value' w⟩

end YesMetaZFC.SetTheory.InnerModel
