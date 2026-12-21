import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.InitialComparison
import YesMetaZFC.Model.SetTheory.EM.InternalOrdinalPrefix

/-! # 同一正规测度的实际短项商与全项商 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 使用实际有限词的截口证明规范短项商的坍塌与长项商相容。 -/
theorem sharp_seed_measured_prefix_l
    {ω κ δ b U H e c Y B S u V P T Q D f L V₀ Q₀ D₀ f₀ C X k l : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (short : M.IsLimitOrdinal δ)
    (edge : Rd_entry_d δ b e) (measure : Nm_measure_d κ U) (large : M.mem H U)
    (ready : Ep_ready_d (kp_pair_l (ZF.modelsKP Z)) ω κ c Y B u H)
    (terms : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c Y u V P T Q D f)
    (seeds : ∀ x, M.mem x V ↔ M.mem x B ∨ M.mem x H)
    (en : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) e κ)
    (initialWords : Bp_initial_d (kp_pair_l (ZF.modelsKP Z)) e δ L)
    (union : ∀ x, M.mem x V₀ ↔ M.mem x B ∨ M.mem x L)
    (part : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c Y u V₀ P T Q₀ D₀ f₀)
    (read : ∀ t x, Rd_entry_d t x f₀ ↔ Rd_entry_d t x f ∧
      ∃ r s, KPair_d M t r s ∧ ∀ i y, Rd_entry_d i y s → M.mem y V₀)
    (shortChart : SharpSeedLayerMap_d Z S C Y κ k) (fullChart : SharpSeedLayerMap_d Z S X Y κ l)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C Y) (lf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) l X Y)
    (shortRange : ∀ x, (∃ a, Rd_entry_d a x k) ↔ ∃ t, Rd_entry_d t x f₀)
    (fullRange : ∀ x, (∃ a, Rd_entry_d a x l) ↔ ∃ t, Rd_entry_d t x f) :
    ∀ a x, Rd_entry_d a x k → Rd_entry_d a x l := by
  have cut := Et_flat_d.limit_ordinal_cut_l Z terms hw lim short edge measure large
    ready seeds en inc initialWords union part read
  have nested x (hx : ∃ a, Rd_entry_d a x k) : ∃ a, Rd_entry_d a x l := by
    obtain ⟨t, tx⟩ := (shortRange x).mp hx
    exact (fullRange x).mpr ⟨t, ((read t x).mp tx).1⟩
  have initial x y (ox : M.IsOrdinal x) (yx : M.mem y x)
      (hx : ∃ a, Rd_entry_d a x k) (hy : ∃ a, Rd_entry_d a y l) : ∃ a, Rd_entry_d a y k := by
    obtain ⟨a, ax⟩ := hx
    have xκ := (shortChart.cut x).mpr ⟨kf.1.output_mem_of_pairMember ax, ox⟩
    have xb := ((cut x).mp ⟨xκ, (shortRange x).mp ⟨a, ax⟩⟩).1
    have ob := inc.1.2 δ (en.1.1.input_mem_of_pairMember edge) b edge
    have yb := ob.transitive x xb y yx
    exact (shortRange y).mpr ((cut y).mpr ⟨yb, (fullRange y).mp hy⟩).2
  exact sharp_seed_initial_comparison_l Z shortChart fullChart kf lf nested initial

end YesMetaZFC.SetTheory.InnerModel.Relative
