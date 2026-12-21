import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalChart
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.ReverseRealizationUniform
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullRange

/-! # 固定种子名称下的原平坦项与唯一值公式 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 反编译原内部项的根行，保留有限参数，并将默认点作为最后一个名字加入。 -/
private theoremₛ named_flat_formula_l {ω c X R u₀ V C T P D f : M.Domain}
    (flat : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V C T P D f)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (namedPoint : M.mem u₀ V)
    {nx : Nonempty {x // M.mem x X}} {t : M.Domain} (x : (rt_model_l X nx).Domain)
    (tx : Rd_entry_d t x.val f) :
    SharpDefinableFrom_d (fun y : (rt_model_l X nx).Domain => M.mem y.val V) x := by
  let N := rt_model_l X nx
  let N₀ := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
  let base : N.Domain := ⟨u₀, flat.point⟩
  have ext := smem_ext_l (kp_pair_l (ZF.modelsKP Z)) source.1 source.2 tr Z.1
  obtain_dep ⟨a, i, n, s, l, G, r, form, hi, hn, hs, value⟩ :=
    (flat.seed_eval_l Z).mpr ⟨t, tx⟩
  obtain_dep ⟨m, nm⟩ := standard n hn
  obtain_dep ⟨k, rk⟩ := standard r (hw.transitive (ZF.modelsKP Z) l form.2.1.1 r form.2.2)
  obtain_dep ⟨g, seq, inV⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nm (fn0_function_l (ZF.modelsKP Z) hs)
  let p (j : Fin m) : N.Domain := ⟨g j, flat.subset (g j) (inV j)⟩
  let q : Fin (m+1) → N.Domain := Fin.lastCases base p
  obtain_dep ⟨φ, closed, read⟩ := st_wsk_template_uniform_l Z hw form hi nm rk
  let args (j : Fin (m+1)) : Term (m+1+1) := .bound j.succ
  let point : Term (m+1+1) := .bound (Fin.last m).succ
  let body := st_value_m φ args point .newest
  have hb : body.FreeClosed := st_value_closed_l φ closed args (fun _ => rfl) point .newest rfl rfl
  let ψ : UnarySchema (m+1) := { code := closedₛ[pure_raise_closed_l body hb] pure_raise_m body }
  have last : q (Fin.last m) = base :=
    Fin.lastCases_last (motive := fun _ => N.Domain) (last := base) (cast := p)
  have named (j : Fin (m+1)) : M.mem (q j).val V := by
    refine Fin.lastCases (motive := fun i => M.mem (q i).val V) ?_ (fun i => ?_) j
    · rw [last]
      exact namedPoint
    · have atCast : q i.castSucc = p i :=
        Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := base) (cast := p) i
      rw [atCast]
      exact inV i
  refine ⟨m+1, q, ψ, named, fun y => ?_⟩
  let η : Env N (m+1) := ⟨q, fun _ => base⟩
  change ψ.denote η y ↔ y = x
  let σ : Env N (m+1+1) := η.push y
  let τ : Env N₀ (m+1+1) := ⟨σ.bound, σ.free⟩
  have readPoint : point.eval τ = (base : N₀.Domain) := last
  have compiled : ψ.denote η y ↔ Wsk_value_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ a i s y.val :=
    (UnarySchema.read_open _ _ η y).trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source nx _ σ).trans ((pure_raise_sat_l body τ).trans
        ((st_value_sat_l ext τ φ args point .newest).trans (by
          rw [readPoint]
          exact (read source tr flat.point p seq y).symm))))
  exact compiled.trans ⟨fun h => Subtype.ext (wsk_value_unique_l (kp_pair_l (ZF.modelsKP Z)) h value),
    fun e => e.symm ▸ value⟩

/-- 原取值图的像恰是指定名字的有限定义闭包，默认点仍是原图的默认点。 -/
theoremₛ Et_flat_d.named_range_l {ω c X R u₀ V C T P D f : M.Domain}
    (flat : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V C T P D f)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (namedPoint : M.mem u₀ V)
    {nx : Nonempty {x // M.mem x X}} (x : (rt_model_l X nx).Domain) :
    (∃ t, Rd_entry_d t x.val f) ↔
      SharpDefinableFrom_d (fun y : (rt_model_l X nx).Domain => M.mem y.val V) x := by
  refine ⟨?_, sharp_flat_of_definable_l Z hw source flat x⟩
  rintro ⟨t, tx⟩
  exact named_flat_formula_l Z flat hw standard source tr namedPoint x tx

end YesMetaZFC.SetTheory.Internal
