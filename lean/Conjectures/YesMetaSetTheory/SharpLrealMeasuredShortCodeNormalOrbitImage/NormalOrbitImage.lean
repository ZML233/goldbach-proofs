import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalMeasureReal
import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.CommonMeasuredPrefix

/-! # 原正规对角的有限迭代像

原测度一集合的像包含原临界点。像之间的包含关系随同一对角搬运，
因此有限临界轨道的每个初段都包含于实际迭代像。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 背景坍塌对角的宿主有限迭代。 -/
def sharp_lr_diagonal_iter_l (d : M.Domain → M.Domain) (t : Nat) (x : M.Domain) : M.Domain :=
  Nat.rec x (fun _ y => d y) t

variable (hZFC : M.Models ZFC)

/-- 来自原短项窗所用测度的有限像层、像不可分辨集及原临界轨道。 -/
structure SharpLRNormalOrbitImage_d {ω B S : M.Domain}
    (W : SharpSeedMeasuredWindow_m (ZFC.models_zf_l hZFC) ω B S B) (d : M.Domain → M.Domain) : Prop where
  delta : ∀ {n : Nat} (φ : Formula 1 n), φ.FreeClosed → φ.IsDelta0 → ∀ ρ : Env M n,
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (M := M) (N := M) d ρ) φ
  fixedBelow : ∀ a, M.mem a W.height → d a = a
  fixedNaturalSubset : ∀ A, M.MemberSubset A ω → d A = A
  fixedName : d B = B
  fixedReal : ∀ a, M.mem a B → d a = a
  transitive : ∀ t, M.TransitiveSet (sharp_lr_diagonal_iter_l d t W.target)
  containsName : ∀ t, M.mem B (sharp_lr_diagonal_iter_l d t W.target)
  subset : ∀ t, M.MemberSubset (sharp_lr_diagonal_iter_l d t W.indiscernibles)
    (sharp_lr_diagonal_iter_l d t W.target)
  orbit : ∀ m t, m < t → M.mem (sharp_lr_diagonal_iter_l d m W.height)
    (sharp_lr_diagonal_iter_l d t W.indiscernibles)
  increasing : ∀ m n, m < n → M.mem (sharp_lr_diagonal_iter_l d m W.height)
    (sharp_lr_diagonal_iter_l d n W.height)

/-- 从同一正规对角的常值坍塌证书取得实际像层。各有限初段的临界轨道
    进入原测度一集合的相应迭代像。 -/
theorem SharpSeedMeasuredWindow_m.normal_orbit_image_l {ω B S : M.Domain}
    (W : SharpSeedMeasuredWindow_m (ZFC.models_zf_l hZFC) ω B S B) (seed : Lr_seed_d (ZFC.models_zf_l hZFC) ω B S)
    (above : M.mem ω W.height) (d : M.Domain → M.Domain)
    (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) W.measure.ultra a (d a)) :
    SharpLRNormalOrbitImage_d hZFC W d := by
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) W.limit.1
  obtain ⟨i, f, elem, inj, full, _, fixed, critical, diagonal, seeded⟩ :=
    nu_normal_collapsed_diagonal_read_l hZFC W.measure.ultra seed.1.1 above W.limit.1
      W.measure.nonprincipal W.measure.complete W.measure.normal rank
  have same (a : M.Domain) : d a = i (f a) :=
    Nu_diagonal_value_d.unique_l (values a) (diagonal a)
  have delta {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed) (dp : φ.IsDelta0) (ρ : Env M n) :
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (M := M) (N := M) d ρ) φ := by
    have eq : d = (fun a => i (f a)) := funext same
    rw [eq]
    exact (elem φ cl ρ).trans (delta0_image_l i inj full dp (image_env_l f ρ))
  have fix {a : M.Domain} (ha : M.mem a V) : d a = a := (same a).trans (fixed a ha)
  have below (a : M.Domain) (ha : M.mem a W.height) : d a = a :=
    fix (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank ha)
  obtain ⟨bV, _, _⟩ := sharp_lr_seed_rank_l (ZFC.models_zf_l hZFC) seed rank W.limit above
  have name : d B = B := fix bV
  have memImage (a b : M.Domain) : M.mem a b → M.mem (d a) (d b) := by
    let ρ : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    exact fun h => (Formula.satisfies_mem_iff (image_env_l (M := M) (N := M) d ρ) .newest (.bound 1)).mp
      ((delta (.mem .newest (.bound 1)) (by simp [Definitional.Formula.FreeClosed]) (.mem ..) ρ).mp
        ((Formula.satisfies_mem_iff ρ .newest (.bound 1)).mpr h))
  have subImage {A X : M.Domain} (sub : M.MemberSubset A X) : M.MemberSubset (d A) (d X) := by
    let ρ : Env M 2 := ⟨Fin.cases A (fun _ => X), fun _ => A⟩
    let φ := Formula.subset (.newest : Term 2) (.bound 1)
    exact (Formula.satisfies_subset_iff (image_env_l (M := M) (N := M) d ρ) .newest (.bound 1)).mp
      ((delta φ (by simp [φ, Formula.subset, Definitional.Formula.FreeClosed]) (.atom ..) ρ).mp
        ((Formula.satisfies_subset_iff ρ .newest (.bound 1)).mpr sub))
  have transImage {X : M.Domain} (tr : M.TransitiveSet X) : M.TransitiveSet (d X) := by
    let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
    let φ := Formula.forallMem (.newest : Term 1) (Formula.subset .newest (.bound 1))
    have read (η : Env M 1) : Formula.satisfies η φ ↔ M.TransitiveSet (η.bound 0) := by
      simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_subset_iff] <;> rfl
    exact (read (image_env_l (M := M) (N := M) d ρ)).mp
      ((delta φ (by simp [φ, Formula.forallMem, Formula.subset, Definitional.Formula.FreeClosed])
        (.forallMem _ (.atom ..)) ρ).mp ((read ρ).mpr tr))
  have ordImage {a : M.Domain} (ord : M.IsOrdinal a) : M.IsOrdinal (d a) := by
    let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    exact (KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) (image_env_l (M := M) (N := M) d ρ) .newest).mp
      ((delta (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _) ρ).mp
        ((KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) ρ .newest).mpr ord))
  let X := sharp_lr_diagonal_iter_l d
  let s (t : Nat) := X t W.height
  have hHκ := W.measure.ultra.1.1 W.indiscernibles W.large
  let layer := W.fullChart.layer
  have inside (t : Nat) : M.MemberSubset (X t W.indiscernibles) (X t W.target) := by
    induction t with
    | zero => exact fun a ha => ((layer.cut a).mp (hHκ a ha)).1
    | succ t ih => exact subImage ih
  have trans (t : Nat) : M.TransitiveSet (X t W.target) := by
    induction t with
    | zero => exact layer.target_transitive
    | succ t ih => exact transImage ih
  have nameMem (t : Nat) : M.mem B (X t W.target) := by
    induction t with
    | zero => exact layer.graph.output_mem_of_pairMember (layer.seed_members B seed.2.2.1)
    | succ t ih =>
      have moved := memImage B (X t W.target) ih
      rw [name] at moved
      exact moved
  have nested (t : Nat) : M.MemberSubset (X t W.indiscernibles) (X (t + 1) W.indiscernibles) := by
    induction t with
    | zero =>
      intro a ha
      exact below a (hHκ a ha) ▸ memImage a W.indiscernibles ha
    | succ t ih => exact subImage ih
  have hit (m : Nat) : M.mem (s m) (X (m + 1) W.indiscernibles) := by
    induction m with
    | zero =>
      change M.mem W.height (d W.indiscernibles)
      rw [same W.indiscernibles]
      exact seeded W.indiscernibles W.large
    | succ m ih => exact memImage (s m) (X (m + 1) W.indiscernibles) ih
  have orbitIn (m t : Nat) (lt : m < t) : M.mem (s m) (X t W.indiscernibles) := by
    induction t with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | h
      · rw [← eq]
        exact hit m
      · exact nested t _ (ih h)
  have ord (t : Nat) : M.IsOrdinal (s t) := by
    induction t with
    | zero => exact W.limit.1
    | succ t ih => exact ordImage ih
  have step (t : Nat) : M.mem (s t) (s (t + 1)) := by
    induction t with
    | zero =>
      change M.mem W.height (d W.height)
      rw [same W.height]
      exact critical
    | succ t ih => exact memImage (s t) (s (t + 1)) ih
  have inc (m t : Nat) (lt : m < t) : M.mem (s m) (s t) := by
    induction t with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | h
      · rw [← eq]
        exact step m
      · exact (ord (t + 1)).transitive (s t) (step t) (s m) (ih h)
  exact ⟨delta, below, fun A h => fix (v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) rank
    (ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank above) h), name,
    fun _ ha => fix (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) rank _ bV _ ha), trans, nameMem, inside, orbitIn, inc⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
