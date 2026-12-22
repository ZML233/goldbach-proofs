import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.MeasuredRealStages
import Conjectures.YesMetaSetTheory.SharpLrealMeasuredCharacteristicCode.SeedBlueprintCode
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth.NamedSeedLongTermRead
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth.NamedSeedClassTruth
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth.NamedSeedCriticalOrbit
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth.NamedSeedMeasuredClass

theorem Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω B S u₀ : M.Domain} (hw : M.IsOmega ω)
  (standard : YesMetaZFC.SetTheory.Internal.Omega_std_d (M := M) ω)
  (ts : M.TransitiveSet S) (point : M.mem u₀ B),
  let K := YesMetaZFC.SetTheory.ZF.models_kpi_l Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let H := YesMetaZFC.SetTheory.InnerModel.Relative.la_model_l S K
  let MeasuredWindow := YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredWindow_m Z ω B S u₀
  let QueryFormula := YesMetaZFC.SetTheory.Definitional.Project.Formula 1
  let EvalEnv := YesMetaZFC.SetTheory.Env H
  let truth {n : Nat} (ρ : EvalEnv n) (φ : QueryFormula n) :=
    YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ
  let actualEdge (x y f : M.Domain) := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M) x y f
  let stageAt (W : MeasuredWindow) (δ C k E L : M.Domain) :=
    YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredStage_d Z W δ C k E L
  let blueprint (W : MeasuredWindow) (D : M.Domain) :=
    YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedMeasuredBlueprint_d Z W D
  let codeSet (D p V : M.Domain) := YesMetaZFC.SetTheory.InnerModel.Sharp_seed_code_d I ω D p V
  let elementary (j : H.Domain → H.Domain) := YesMetaZFC.SetTheory.Pe_d (M := H) (N := H) j
  let reflectsAt (W : MeasuredWindow) :=
    YesMetaZFC.SetTheory.Pe_d
      (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l W.target W.fullChart.layer.target_nonempty)
      (N := H) (W.toClass_m Z)
  let readsBit (W W' : MeasuredWindow) (E E' k k' V b : M.Domain)
      (j : H.Domain → H.Domain) {n m : Nat} (r : Fin m → M.Domain)
      (φ : QueryFormula (n + m + 1)) :=
    ∀ (indices a : Fin n → M.Domain),
      (∀ i, actualEdge (indices i) (a i) E) →
      (∀ i l, i < l → M.mem (indices i) (indices l)) →
      let values := YesMetaZFC.SetTheory.Internal.Pr_values_l a r u₀
      (∃ ρ : EvalEnv (n + m + 1), ∀ i, actualEdge (ρ.bound i).val (values i) k) ∧
      ∀ ρ : EvalEnv (n + m + 1),
        (∀ i, actualEdge (ρ.bound i).val (values i) k) →
        (∀ i, actualEdge (indices i) (a i) E') ∧
        (∀ i, ∃ t, actualEdge t (values i) W.values ∧ actualEdge t (values i) W'.values ∧
          actualEdge (ρ.bound i).val (values i) k') ∧
        (M.mem b V ↔ truth ρ φ) ∧
        (M.mem b V ↔ truth (YesMetaZFC.SetTheory.image_env_l (M := H) (N := H) j ρ) φ)
  let seedName (x : M.Domain) (hx : x = S ∨ M.mem x S) : H.Domain :=
    ⟨x, hx.elim
      (fun eq => cast (congrArg (YesMetaZFC.SetTheory.InnerModel.Relative.La_d S) eq.symm)
        (YesMetaZFC.SetTheory.InnerModel.Relative.la_seed_l S K))
      (fun hxS => YesMetaZFC.SetTheory.InnerModel.Relative.la_transitive_l S K ts
        (YesMetaZFC.SetTheory.InnerModel.Relative.la_seed_l S K) hxS)⟩
  let readsOrbit (E k V b : M.Domain) (s : Nat → H.Domain)
      {n m : Nat} (r : Fin m → M.Domain) (φ : QueryFormula (n + m + 1)) :=
    ∀ (named : ∀ i, r i = S ∨ M.mem (r i) S) (fixedPoint : u₀ = S ∨ M.mem u₀ S)
      (times : Fin n → Nat) (indices : Fin n → M.Domain),
      (∀ i l, i < l → M.mem (indices i) (indices l)) →
      (∀ i, actualEdge (indices i) (s (times i + 1)).val E) →
      (∀ i, actualEdge (s (times i)).val (s (times i + 1)).val k) →
      ∀ t : Nat,
        let base := seedName u₀ fixedPoint
        let ρ : EvalEnv (n + m + 1) :=
          ⟨Fin.lastCases base
            (Fin.addCases (fun i => s (times i + t)) (fun i => seedName (r i) (named i))),
            fun _ => base⟩
        M.mem b V ↔ truth ρ φ
  (∀ {κ U μ c X R : M.Domain}
    (ωX : M.mem ω X) (lim : M.IsLimitOrdinal κ)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (base : M.MemberSubset B X) (names : ∀ x, x = S ∨ M.mem x S → M.mem x B)
    {nx : Nonempty {x : M.Domain // M.mem x X}}
    (native : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Models YesMetaZFC.SetTheory.ZF)
    (level : YesMetaZFC.SetTheory.InnerModel.Relative.Ja_value_d (M := M) S κ X)
    (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (measure : YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d (M := M) κ U)
    (below : M.mem μ κ) (infinite : M.IsInfiniteCardinal I ω μ) (small : M.CardinalLessOrEqual I B μ),
    ∃ (W : MeasuredWindow) (D : M.Domain),
      W.height = κ ∧ W.measureSet = U ∧ W.target = X ∧ W.code = c ∧ W.relation = R ∧
      blueprint W D ∧
      ∀ {m : Nat} (r : Fin m → M.Domain), (∀ i, M.mem (r i) B) →
        ∃ p V, YesMetaZFC.SetTheory.Internal.Wt_seq_d I r p ∧ codeSet D p V ∧
          ∀ δ γ, M.IsLimitOrdinal δ → M.mem δ κ → M.IsLimitOrdinal γ → M.mem γ κ →
            M.MemberSubset δ γ →
            ∃ C k E L C' k' E' L', stageAt W δ C k E L ∧ stageAt W γ C' k' E' L' ∧
              (reflectsAt W →
                ∀ (j : H.Domain → H.Domain), elementary j →
                  (∀ x y : H.Domain, actualEdge x.val y.val k → j x = y) →
                  ∀ {n : Nat} (φ : QueryFormula (n + m + 1)), φ.FreeClosed →
                    ∃ b, M.mem b ω ∧ readsBit W W E E' k k' V b j r φ)) ∧
  (∀ {ι : Type _} (window : ι → MeasuredWindow) (δ C k E L : ι → M.Domain)
    (wf : WellFounded M.mem)
    (stage : ∀ i, stageAt (window i) (δ i) (C i) (k i) (E i) (L i))
    (heightMono : ∀ i q, M.MemberSubset (δ i) (δ q) → M.MemberSubset (window i).height (window q).height)
    (reflects : ∀ i, reflectsAt (window i))
    (names : M.Domain → M.Domain)
    (read : ∀ i a x, actualEdge a x (window i).enumeration → x = names a)
    (unbounded : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (δ i))
    (gap : ∃ i s b y, actualEdge s b (E i) ∧ M.mem y b ∧ ¬ ∃ a, actualEdge a y (k i)),
    ∃ (j : H.Domain → H.Domain) (s : Nat → H.Domain), elementary j ∧
      (∀ x y : H.Domain, j x = y ↔ ∃ i, actualEdge x.val y.val (k i)) ∧
      (∀ x : H.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      (∀ x : H.Domain, M.mem x.val (s 0).val → j x = x) ∧
      (∀ n, M.IsOrdinal (s n).val) ∧ (∀ n, s (n + 1) = j (s n)) ∧
      (∀ m n, m < n → M.mem (s m).val (s n).val) ∧
      ∀ i q, M.MemberSubset (δ i) (δ q) →
        ∀ D, blueprint (window i) D →
        ∀ {m : Nat} (r : Fin m → M.Domain), (∀ l, M.mem (r l) B) →
        ∃ p V, YesMetaZFC.SetTheory.Internal.Wt_seq_d I r p ∧ codeSet D p V ∧
          ∀ {n : Nat} (φ : QueryFormula (n + m + 1)), φ.FreeClosed →
            ∃ b, M.mem b ω ∧ readsBit (window i) (window q) (E i) (E q) (k i) (k q) V b j r φ ∧
              readsOrbit (E i) (k i) V b s r φ) := by
  intro M Z ω B S u₀ hw standard ts point
  dsimp only
  constructor
  · intro κ U μ c X R ωX lim source base names nx native level cut measure below infinite small
    exact YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lx_named_measured_layer_class_read_l
      Z hw standard ωX lim source base point ts names native level cut measure below infinite small
  · intro ι window δ C k E L wf stage heightMono reflects names read unbounded gap
    exact YesMetaZFC.SetTheory.InnerModel.Relative.sharp_lx_named_measured_critical_read_l
      Z window δ C k E L hw standard ts point wf stage heightMono reflects names read unbounded gap
