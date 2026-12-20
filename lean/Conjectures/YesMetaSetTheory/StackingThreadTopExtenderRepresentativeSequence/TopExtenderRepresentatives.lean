import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.SetTheory.CountableChoice
import YesMetaZFC.SetTheory.FunctionCoordinates

/-! # 顶扩张子下降列的代表图

给定实际超幂投影和内部的 ω 列，将每一项的支持与源函数成对选出；
随后从同一选取图分出两列，保存它们在原商中的共同取值。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal LargeCardinal

universe u
variable {M : Structure.{u}}

/-- 选取覆盖整条商列的内部代表，而每一坐标仍读取同一对支撑和源函数。 -/
theoremₛ stacking_top_representative_sequence_l (Z : M.Models ZF)
    {ω κ L X R U J O P A₀ p T V q C W s : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (family : Em_source_d ω κ L X U)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R U J O P A₀ p T V)
    (limit : Di_limit_d A₀ p T V q C W) (seq : Fn0_d ω C s) :
    ∃ A F, Fn0_d ω J A ∧ Fn0_d ω X F ∧
      ∀ i a f x, Rd_entry_d i a A → Rd_entry_d i f F → Rd_entry_d i x s → Ep_repr_d q a f x := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let ρ : Env M 2 := ⟨Fin.cases q (fun _ => s), fun _ => q⟩
  let φ : BinarySchema 2 := {
    code := closedₛ .existsE (.existsE (.existsE
      (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
        (.conj (rd_entry0_m (.bound 4) .newest (.bound 6))
          (ep_repr_m (.bound 5) (.bound 2) (.bound 1) .newest))))) }
  have sat i t : φ.denote ρ i t ↔
      ∃ a f x, KPair_d M t a f ∧ Rd_entry_d i x s ∧ Ep_repr_d q a f x := by
    simp only [φ, ρ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1, rd_entry0_sat_l Z.1, ep_repr_sat_l Z.1]
    rfl
  obtainₛ Q, prod := ⟪J × X⟫ using I
  obtain ⟨g, gf, chosen⟩ := dc_uniformize_formula_l Z φ ρ hw dc (X := Q) (fun i hi => by
    obtain ⟨x, hx, ix⟩ := seq.2.1 i hi
    obtain ⟨_, a, _, f, _, ha, _, _, hf, _, repr⟩ := ep_repr_surjective_l Z family system limit hx
    obtain ⟨t, pair⟩ := I.total a f
    exact ⟨t, (prod t).mpr ⟨a, ha, f, hf, pair⟩, (sat i t).mpr ⟨a, f, x, pair, ix, repr⟩⟩)
  obtain ⟨A, F, af, ff, coords⟩ := ZF.function_coords_l I Z (fn0_function_l K gf) (fun t ht => by
    obtain ⟨a, ha, f, hf, pair⟩ := (prod t).mp ht
    exact ⟨a, f, ha, hf, pair⟩)
  refine ⟨A, F, fn0_of_function_l K af, fn0_of_function_l K ff, ?_⟩
  intro i a f x ia iff' ix
  obtain ⟨t, _, it⟩ := gf.2.1 i (seq.bound_l ix).1
  obtain ⟨b, u, y, pair, iy, repr⟩ := (sat i t).mp (chosen i t it)
  obtain ⟨ib, iu⟩ := coords i t b u it pair
  have eqA := af.1.2 i b a ib ia
  have eqF := ff.1.2 i u f iu iff'
  have eqX := (fn0_function_l K seq).1.2 i y x iy ix
  exact eqA ▸ eqF ▸ eqX ▸ repr

end YesMetaZFC.SetTheory.Ideal
