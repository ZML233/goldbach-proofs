import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedNormalOrbitCode.NamedSeedClassBitImage
import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth.NamedSeedClassTruth
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalUltrapowerDiagonal

/-! # 从原正规对角的临界轨道恢复命名种子码 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem sharp_seed_named_uniform_class_l (Z : M.Models ZF)
    {ω B S u₀ D p V : M.Domain} {window : SharpSeedMeasuredWindow_m Z ω B S u₀}
    (blue : SharpSeedMeasuredBlueprint_d Z window D)
    (hw : M.IsOmega ω)
    (reflect : Pe_d (window.toClass_m Z))
    {n m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B)
    (params : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) r p)
    (code : Sharp_seed_code_d (kp_pair_l (ZF.modelsKP Z)) ω D p V)
    (φ : Formula 1 (n + m + 1)) (closed : φ.FreeClosed) :
    let G := la_model_l S (ZF.models_kpi_l Z)
    let X := rt_model_l window.target window.fullChart.layer.target_nonempty
    let hBX : M.MemberSubset B window.target :=
      fun x hx => window.fullTerms.subset x ((window.seedUnion x).mpr (Or.inl hx))
    let names (i : Fin m) : G.Domain := window.toClass_m Z (⟨r i, hBX _ (rb i)⟩ : X.Domain)
    let base : G.Domain := window.toClass_m Z (⟨u₀, window.fullTerms.point⟩ : X.Domain)
    ∃ b, M.mem b ω ∧
      SharpSeedClassUniform_d Z window.indiscernibles V b (m := m) (n := n) φ names base := by
  dsimp only
  let I := kp_pair_l (ZF.modelsKP Z)
  let X := rt_model_l window.target window.fullChart.layer.target_nonempty
  let layer := window.toClass_m Z
  have hHκ : M.MemberSubset window.indiscernibles window.height :=
    window.measure.ultra.1.1 window.indiscernibles window.large
  have hHX : M.MemberSubset window.indiscernibles window.target := fun x hx =>
    ((window.fullChart.layer.cut x).mp (hHκ x hx)).1
  have hBX : M.MemberSubset B window.target := fun x hx =>
    window.fullTerms.subset x ((window.seedUnion x).mpr (Or.inl hx))
  obtain ⟨_, _, _, _, _, _, _, _, family, bp⟩ := blue.tasks
  obtain ⟨b, bω, uniform⟩ := code.read_formula_l Z hw window.limit.1 window.source hHκ hHX
    hBX window.fullTerms.point family bp blue.indiscernible r rb params φ closed
    window.fullChart.layer.target_nonempty
  refine ⟨b, bω, ?_⟩
  intro a inside increasing
  let t (i : Fin n) : X.Domain := ⟨(a i).val, hHX _ (inside i)⟩
  let names (i : Fin m) : X.Domain := ⟨r i, hBX _ (rb i)⟩
  let base : X.Domain := ⟨u₀, window.fullTerms.point⟩
  let σ : Env X (n + m + 1) := sharp_seed_class_env_l t names base
  let η := Internal.pr_env_l I (R := window.relation) window.source.1.2.1
    (fun i => (a i).val) r u₀ (fun i => (t i).property) (fun i => (names i).property) base.property
  let τ : Env X (n + m + 1) := ⟨η.bound, η.free⟩
  have align : τ.bound = σ.bound := by
    funext i
    apply Subtype.ext
    have slot := congrArg (fun z : Env M (n + m + 1) => z.bound i)
      (sharp_seed_class_env_image_l (fun x : X.Domain => x.val) t names base)
    exact slot.symm
  have atLayer : M.mem b V ↔ Formula.satisfies σ φ :=
    (uniform (fun i => (a i).val) inside increasing).trans (Formula.closed_env_l φ closed align)
  have inClass := reflect φ closed σ
  rw [show σ = sharp_seed_class_env_l t names base from rfl, sharp_seed_class_env_image_l,
    show layer ∘ t = a from funext (fun i => Subtype.ext rfl)] at inClass
  exact atLayer.trans inClass

/-- 给定相对并类上同一正规超幂的坍塌对角，原反射窗的码在该映射的
    任意有限递增临界元组上读回。固定的原码不必由枚举中的轨道行提供。 -/
theorem SharpSeedMeasuredBlueprint_d.normal_class_orbit_code_l
    (hZFC : M.Models ZFC)
    {ω B S u₀ D Vκ : M.Domain}
    {window : SharpSeedMeasuredWindow_m (ZFC.models_zf_l hZFC) ω B S u₀}
    (blue : SharpSeedMeasuredBlueprint_d (ZFC.models_zf_l hZFC) window D)
    (hw : M.IsOmega ω) (above : M.mem ω window.height)
    (ts : M.TransitiveSet S)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) window.height Vκ)
    (sRank : M.mem S Vκ) (namesRank : M.MemberSubset B Vκ) (point : M.mem u₀ B)
    (reflect : Pe_d (window.toClass_m (ZFC.models_zf_l hZFC)))
    (j : (la_model_l S (ZF.models_kpi_l (ZFC.models_zf_l hZFC))).Domain →
      (la_model_l S (ZF.models_kpi_l (ZFC.models_zf_l hZFC))).Domain)
    (diagonal : ∀ x, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) window.measure.ultra x.val (j x).val) :
    let Z := ZFC.models_zf_l hZFC
    let I := kp_pair_l (ZF.modelsKP Z)
    let L := la_model_l S (ZF.models_kpi_l Z)
    let X := rt_model_l window.target window.fullChart.layer.target_nonempty
    let inX : M.MemberSubset B window.target :=
      fun x hx => window.fullTerms.subset x ((window.seedUnion x).mpr (Or.inl hx))
    ∃ s : Nat → L.Domain, Pe_d (M := L) (N := L) j ∧ (s 0).val = window.height ∧
      (∀ k, s (k + 1) = j (s k)) ∧ (∀ k, M.IsOrdinal (s k).val) ∧
      (∀ k l, k < l → M.mem (s k).val (s l).val) ∧
      (∀ x : L.Domain, x.val = S ∨ M.mem x.val S ∨ M.mem x.val window.height → j x = x) ∧
      ∀ {m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B),
        let names (i : Fin m) : L.Domain := window.toClass_m Z (⟨r i, inX _ (rb i)⟩ : X.Domain)
        let base : L.Domain := window.toClass_m Z (⟨u₀, window.fullTerms.point⟩ : X.Domain)
        ∃ p V, Wt_seq_d I r p ∧ Sharp_seed_code_d I ω D p V ∧
          ∀ {n : Nat} (φ : Formula 1 (n + m + 1)), φ.FreeClosed →
            ∃ b, M.mem b ω ∧
              SharpSeedClassUniform_d Z window.indiscernibles V b (m := m) (n := n) φ names base ∧
              ∀ t : Fin n → Nat, (∀ i k, i < k → t i < t k) →
                (M.mem b V ↔ Formula.satisfies (sharp_seed_class_env_l (s ∘ t) names base) φ) := by
  dsimp only
  let Z := ZFC.models_zf_l hZFC
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let L := la_model_l S (ZF.models_kpi_l Z)
  let Q := nu_structure_l I window.measure.ultra.1 Z
  let W := ZFC.models_zf_l (nu_models_zfc_l hZFC window.measure.ultra)
  obtain ⟨i, f, ef, inj, full, cofinal, fixed, critical, values, seeded⟩ :=
    nu_normal_collapsed_diagonal_read_l hZFC window.measure.ultra hw above window.limit.1
      window.measure.nonprincipal window.measure.complete window.measure.normal rank
  let d (x : M.Domain) : M.Domain := i (f x)
  have map (x : L.Domain) : (j x).val = d x.val :=
    Nu_diagonal_value_d.unique_l (diagonal x) (values x.val)
  have nontrivial : ∃ a, M.IsOrdinal a ∧ d a ≠ a := by
    refine ⟨window.height, window.limit.1, fun same => ?_⟩
    have self : M.mem window.height window.height :=
      Eq.mp (congrArg (M.mem window.height) same) critical
    exact KP.mem_irrefl_d K window.height self
  obtain ⟨e, ee, eValues, _, _, _⟩ :=
    sharp_lx_background_self_l Z W f ef i inj full cofinal ts (fixed S sRank) nontrivial
  have same : e = j := funext (fun x => Subtype.ext ((eValues x).trans (map x).symm))
  have elem : Pe_d (M := L) (N := L) j := same ▸ ee
  have low (x : M.Domain) (hx : M.mem x window.height) : d x = x :=
    fixed x (ZF.v_ordinal_mem_l I Z rank hx)
  have fixedL (x : L.Domain) (hx : x.val = S ∨ M.mem x.val S ∨ M.mem x.val window.height) :
      j x = x := by
    apply Subtype.ext
    refine (map x).trans (hx.elim ?_ (fun h => h.elim ?_ (low x.val)))
    · intro eq
      exact eq.symm ▸ fixed S sRank
    · intro mem
      exact fixed x.val (v_transitive_l I rank S sRank x.val mem)
  have member (x y : M.Domain) (h : M.mem x y) : M.mem (d x) (d y) := by
    let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
    let φ : Formula 1 2 := .mem .newest (.bound 1)
    have closed : φ.FreeClosed := ⟨rfl, rfl⟩
    have moved := ef φ closed ρ
    have after := (Formula.satisfies_mem_iff (image_env_l f ρ) .newest (.bound 1)).mp
      (moved.mp ((Formula.satisfies_mem_iff ρ .newest (.bound 1)).mpr h))
    exact (KP.kp_mem_image_l i inj full).mpr after
  have subset {A B' : M.Domain} (h : M.MemberSubset A B') : M.MemberSubset (d A) (d B') := by
    let ρ : Env M 2 := ⟨Fin.cases A (fun _ => B'), fun _ => A⟩
    let φ := Formula.subset (.newest : Term 2) (.bound 1)
    have moved := ef φ (by simp [φ, Formula.subset, Definitional.Formula.FreeClosed]) ρ
    have after : Q.MemberSubset (f A) (f B') :=
      (Formula.satisfies_subset_iff (image_env_l f ρ) .newest (.bound 1)).mp
        (moved.mp ((Formula.satisfies_subset_iff ρ .newest (.bound 1)).mpr h))
    intro x hx
    obtain ⟨q, hq, same⟩ := (full (f A) x).mp hx
    exact (full (f B') x).mpr ⟨q, after q hq, same⟩
  have ord (x : M.Domain) (ox : M.IsOrdinal x) : M.IsOrdinal (d x) := by
    let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
    have moved := ef (Formula.isOrdinal (.newest : Term 1)) (Formula.isOrdinal_freeClosed _ rfl) ρ
    have after : Q.IsOrdinal (f x) :=
      (Formula.satisfies_isOrdinal_iff (image_env_l f ρ) .newest).mp
        (moved.mp ((Formula.satisfies_isOrdinal_iff ρ .newest).mpr ox))
    exact (KP.kp_ord_image_l (ZF.modelsKP W) K i inj full).mp after
  let c : L.Domain := ⟨window.height, la_ordinal_l S (ZF.models_kpi_l Z) ts window.limit.1⟩
  let s : Nat → L.Domain := Nat.rec c (fun _ x => j x)
  have next (t : Nat) : (s (t + 1)).val = d (s t).val := map (s t)
  have ordinal (t : Nat) : M.IsOrdinal (s t).val := by
    induction t with
    | zero => exact window.limit.1
    | succ t ih =>
      rw [next t]
      exact ord _ ih
  have advance (t : Nat) : M.mem (s t).val (s (t + 1)).val := by
    induction t with
    | zero =>
      rw [next 0]
      exact critical
    | succ t ih =>
      simpa only [← next t, ← next (t + 1)] using (member (s t).val (s (t + 1)).val ih)
  have increasing (a t : Nat) (lt : a < t) : M.mem (s a).val (s t).val := by
    induction t with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | less
      · exact eq.symm ▸ advance t
      · exact (ordinal (t + 1)).transitive _ (advance t) _ (ih less)
  let image : Nat → M.Domain := Nat.rec window.indiscernibles (fun _ x => d x)
  have nested (t : Nat) : M.MemberSubset (image t) (image (t + 1)) := by
    induction t with
    | zero =>
      intro x hx
      have lowx := low x (window.measure.ultra.1.1 window.indiscernibles window.large x hx)
      exact lowx ▸ member x window.indiscernibles hx
    | succ t ih => exact subset ih
  have hit (t : Nat) : M.mem (s t).val (image (t + 1)) := by
    induction t with
    | zero => exact seeded window.indiscernibles window.large
    | succ t ih =>
      rw [next t]
      exact member _ _ ih
  have sits (a t : Nat) (lt : a < t) : M.mem (s a).val (image t) := by
    induction t with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | less
      · exact eq.symm ▸ hit t
      · exact nested t _ (ih less)
  refine ⟨s, elem, rfl, fun _ => rfl, ordinal, increasing, fixedL, ?_⟩
  intro m r rb
  let X := rt_model_l window.target window.fullChart.layer.target_nonempty
  have inX : M.MemberSubset B window.target := fun x hx =>
    window.fullTerms.subset x ((window.seedUnion x).mpr (Or.inl hx))
  let names (l : Fin m) : L.Domain := window.toClass_m Z (⟨r l, inX _ (rb l)⟩ : X.Domain)
  let base : L.Domain := window.toClass_m Z (⟨u₀, window.fullTerms.point⟩ : X.Domain)
  obtain ⟨p, params⟩ := wt_seq_exists_l I K r
  obtain ⟨V, code⟩ := sharp_seed_code_exists_l Z ω D p
  have lowω : M.mem ω Vκ := ZF.v_ordinal_mem_l I Z rank above
  have fixedCode : d V = V :=
    fixed V (v_subset_mem_l I rank lowω (fun x hx => ((code x).mp hx).1))
  refine ⟨p, V, params, code, ?_⟩
  intro n φ closed
  obtain ⟨b, bω, original⟩ := sharp_seed_named_uniform_class_l Z blue hw reflect r rb params code φ closed
  have fixedBit : d b = b := fixed b (v_transitive_l I rank ω lowω b bω)
  have uniform (t : Nat) :
      SharpSeedClassUniform_d Z (image t) V b (m := m) (n := n) φ names base := by
    induction t with
    | zero => exact original
    | succ t ih =>
      exact sharp_seed_class_uniform_image_l Z W f ef i inj full cofinal ts (fixed S sRank)
        fixedCode fixedBit φ closed names base
        (fun l => fixed (r l) (namesRank _ (rb l))) (fixed u₀ (namesRank _ point)) ih
  refine ⟨b, bω, original, ?_⟩
  intro t order
  have finite {k : Nat} (v : Fin k → Nat) : ∃ limit : Nat, ∀ x, v x < limit := by
    induction k with
    | zero => exact ⟨0, fun x => Fin.elim0 x⟩
    | succ k ih =>
      obtain ⟨bnd, hbnd⟩ := ih (fun x : Fin k => v x.succ)
      exact ⟨max (v 0 + 1) bnd, Fin.cases (motive := fun x => v x < max (v 0 + 1) bnd)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _))
        (fun x => Nat.lt_of_lt_of_le (hbnd x) (Nat.le_max_right _ _))⟩
  obtain ⟨limit, below⟩ := finite t
  exact uniform limit (s ∘ t) (fun i => sits _ _ (below i))
    (fun i k lt => increasing _ _ (order i k lt))

end YesMetaZFC.SetTheory.InnerModel.Relative
