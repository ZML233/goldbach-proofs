import YesMetaZFC.Model.SetTheory.EM.InternalTailCertificate
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.CommonMeasuredPrefix

theorem Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω B S u₀ : M.Domain} {ι : Type _}
    (X κ c R U H e V A T P D f Y k δ C g : ι → M.Domain),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z);
  let edge := fun (a b F : M.Domain) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b F;
  let chart := fun (C X β k D f R : M.Domain) =>
    ∃ (nc : Nonempty {x : M.Domain // M.mem x C}) (nx : Nonempty {x : M.Domain // M.mem x X}),
      let source := YesMetaZFC.SetTheory.InnerModel.rt_model_l C nc;
      let target := YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx;
      M.TransitiveSet C ∧ M.TransitiveSet X ∧
      source.Models YesMetaZFC.SetTheory.ZF ∧ target.Models YesMetaZFC.SetTheory.ZF ∧
      M.IsSetFunctionFromTo I k C X ∧
      (∀ {n : Nat} (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 n),
        YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed φ →
        ∀ (ρ : YesMetaZFC.SetTheory.Env source n) (τ : YesMetaZFC.SetTheory.Env target n),
          (∀ i, edge (ρ.bound i).val (τ.bound i).val k) →
          (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ ↔
            YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies τ φ)) ∧
      edge S S k ∧ (∀ x, M.mem x S → edge x x k) ∧
      M.IsOrdinal β ∧ (∀ x, M.mem x β ↔ M.mem x X ∧ M.IsOrdinal x) ∧
      YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d S β X ∧
      M.IsSetInjectionFromTo I k C X ∧
      ∃ E q Q v P h : M.Domain,
        YesMetaZFC.SetTheory.Internal.Et_quotient_d D f X R E q Q v P ∧
        YesMetaZFC.SetTheory.Wc_iso_d Q P C h ∧
        ∀ a x, edge a x k ↔ ∃ p, edge p a h ∧ edge p x v;
  M.IsOmega ω → M.TransitiveSet S →
  (∀ i, M.IsLimitOrdinal (κ i) ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I (c i) (X i) (R i) ∧
    YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (κ i) (U i) ∧ M.mem (H i) (U i) ∧
    YesMetaZFC.SetTheory.Internal.Ep_ready_d I ω (κ i) (c i) (X i) B u₀ (H i) ∧
    YesMetaZFC.SetTheory.Internal.Et_flat_d I ω (c i) (X i) u₀ (V i) (A i) (T i) (P i) (D i) (f i) ∧
    (∀ x, M.mem x (V i) ↔ M.mem x B ∨ M.mem x (H i)) ∧
    M.IsSetBijectionFromTo I (e i) (κ i) (H i) ∧ M.IsIncreasingOrdinalSequence I (e i) (κ i) ∧
    chart (Y i) (X i) (κ i) (k i) (D i) (f i) (R i)) →
  (∀ i, M.IsLimitOrdinal (δ i) ∧ M.mem (δ i) (κ i) ∧
    ∃ L V₀ A₀ T₀ P₀ D₀ f₀ : M.Domain,
      YesMetaZFC.SetTheory.Internal.Bp_initial_d I (e i) (δ i) L ∧
      (∀ x, M.mem x V₀ ↔ M.mem x B ∨ M.mem x L) ∧
      YesMetaZFC.SetTheory.Internal.Et_flat_d I ω (c i) (X i) u₀ V₀ A₀ T₀ P₀ D₀ f₀ ∧
      chart (C i) (X i) (κ i) (g i) D₀ f₀ (R i)) →
  (∀ i j, M.MemberSubset (δ i) (δ j) →
    (∃ F : M.Domain, YesMetaZFC.SetTheory.Internal.Smap_d I ω (c i) (c j) (X i) (X j) F ∧
      ∀ a b, edge a b F → a = b) ∧
    (∀ a x, M.mem a (δ i) → edge a x (e i) → edge a x (e j))) →
  (∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i)) →
  (∃ (i : ι) (a b : M.Domain), M.IsOrdinal a ∧ edge a b (g i) ∧ b ≠ a) →
  let L := YesMetaZFC.SetTheory.InnerModel.Relative.la_model_l S (YesMetaZFC.SetTheory.ZF.models_kpi_l Z);
  ∃ (j : L.Domain → L.Domain), YesMetaZFC.SetTheory.Pe_d j ∧
    (∀ x y : L.Domain, j x = y ↔ ∃ i, edge x.val y.val (g i)) ∧
    (∀ x : L.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
    ∃ (a : L.Domain), M.IsOrdinal a.val ∧ j a ≠ a := by
  intro M Z ω B S u₀ ι X κ c R U H e V A T P D f Y k δ C g I edge chart
  intro hw ts full short extension domainCofinal moved
  have reassemble (A X β k D f R : M.Domain) (raw : chart A X β k D f R) :
      YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedTermCollapse_d Z S A X β k D f R := by
    obtain ⟨nc, nx, trA, trX, zA, zX, graph, elementary, seed, seedMembers, height, cut,
      level, injection, collapse⟩ := raw
    exact ⟨⟨trA, trX, nc, nx, zA, zX, graph, elementary, seed, seedMembers, height, cut, level⟩,
      injection, collapse⟩
  let window (i : ι) :
      YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredWindow_m Z ω B S u₀ := by
    obtain ⟨limit, source, measure, large, ready, terms, union, enumerates, increasing, collapse⟩ := full i
    exact {
      target := X i
      height := κ i
      code := c i
      relation := R i
      measureSet := U i
      indiscernibles := H i
      enumeration := e i
      seeds := V i
      formulas := A i
      labels := T i
      parameters := P i
      terms := D i
      values := f i
      collapse := Y i
      inverse := k i
      limit := limit
      source := source
      measure := measure
      large := large
      ready := ready
      fullTerms := terms
      seedUnion := union
      enumerates := enumerates
      increasing := increasing
      fullChart := reassemble (Y i) (X i) (κ i) (k i) (D i) (f i) (R i) collapse }
  have stages (i : ι) :
      YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredPrefix_d Z (window i) (δ i) (C i) (g i) := by
    obtain ⟨limit, below, L, V₀, A₀, T₀, P₀, D₀, f₀, initial, union, terms, collapse⟩ := short i
    exact ⟨limit, below, L, V₀, A₀, T₀, P₀, D₀, f₀, initial, union, terms,
      reassemble (C i) (X i) (κ i) (g i) D₀ f₀ (R i) collapse⟩
  have extensions (i j : ι) (sub : M.MemberSubset (δ i) (δ j)) :
      YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredExtension_d Z (window i) (window j) (δ i) :=
    ⟨(extension i j sub).1, (extension i j sub).2⟩
  exact YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lx_class_shift_of_common_measured_prefix_l
    Z window δ C g hw ts stages extensions domainCofinal moved
