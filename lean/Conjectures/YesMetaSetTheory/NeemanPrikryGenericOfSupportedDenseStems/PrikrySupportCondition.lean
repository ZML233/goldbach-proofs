import YesMetaZFC.Model.Forcing.Embedding.Rank
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryCondition

/-! # 稠密条件及其后继集的支撑反射

稠密集一旦给出某个茎，初等性便能在同一个支撑内找到具有该茎的实际条件。
条件树和节点进入后续支撑后，树的精确后继集也进入该支撑。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private noncomputable def prikry_dense_stem_m : Formula 1 3 :=
  .existsE (.conj (.mem .newest (.bound 2))
    (.conj (.mem .newest (.bound 3))
      (.existsE (kpair_m (.bound 1) (.bound 2) .newest))))

private theorem prikry_dense_stem_closed_l : prikry_dense_stem_m.FreeClosed := by
  have pair : (kpair_m (.bound 1 : Term 5) (.bound 2) .newest).FreeClosed :=
    kpair_m_freeClosed _ _ _ rfl rfl rfl
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, pair⟩

private theorem prikry_dense_stem_sat_l (ext : Extensional M) (ρ : Env M 3) :
    Formula.satisfies ρ prikry_dense_stem_m ↔
      ∃ p C, M.mem p (ρ.bound 1) ∧ M.mem p (ρ.bound 2) ∧ KPair_d M p (ρ.bound 0) C := by
  simp only [prikry_dense_stem_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, kpair_sat_l M ext]
  change (∃ p, M.mem p (ρ.bound 1) ∧ M.mem p (ρ.bound 2) ∧
    ∃ C, KPair_d M p (ρ.bound 0) C) ↔ _
  constructor
  · rintro ⟨p, hp, hd, C, code⟩
    exact ⟨p, C, hp, hd, code⟩
  · rintro ⟨p, C, hp, hd, code⟩
    exact ⟨p, hp, hd, C, code⟩

/-- 同一茎的稠密见证可以选在支撑内。返回的条件和条件树都是原初等嵌入的像。 -/
theorem prikry_dense_stem_support_l (eM : Extensional M) (eN : Extensional N)
    (j : M.Domain → N.Domain) (elem : Pe_d j) {P D c : M.Domain}
    (hit : ∃ p C, N.mem p (j P) ∧ N.mem p (j D) ∧ KPair_d N p (j c) C) :
    ∃ p C, N.mem (j p) (j P) ∧ N.mem (j p) (j D) ∧ KPair_d N (j p) (j c) (j C) := by
  let ρ : Env M 3 := ⟨fun i => [c, P, D].get i, fun _ => c⟩
  obtain ⟨p, C, pP, pD, code⟩ := (prikry_dense_stem_sat_l eM ρ).mp
    ((elem prikry_dense_stem_m prikry_dense_stem_closed_l ρ).mpr
      ((prikry_dense_stem_sat_l eN (image_env_l j ρ)).mpr hit))
  let η := (ρ.push p).push C
  let φ := kpair_m (.bound 1 : Term 5) (.bound 2) .newest
  have hφ : φ.FreeClosed := kpair_m_freeClosed _ _ _ rfl rfl rfl
  have source : Formula.satisfies η φ := (kpair_sat_l M eM η _ _ _).mpr code
  have target : KPair_d N (j p) (j c) (j C) :=
    (kpair_sat_l N eN (image_env_l j η) _ _ _).mp ((elem φ hφ η).mp source)
  exact ⟨p, C, (em_member_l j elem p P).mp pP, (em_member_l j elem p D).mp pD, target⟩

private noncomputable def prikry_succ_reflection_m : Formula 1 4 :=
  .forallE (.iff (.mem .newest (.bound 1))
    (Formula.existsMem (.bound 3)
      (fseq_end_m (𝒞 := kpair_convention_l) (.bound 5) .newest (.bound 3) (.bound 1))))

private theorem prikry_succ_reflection_closed_l : prikry_succ_reflection_m.FreeClosed := by
  have step : (fseq_end_m (𝒞 := kpair_convention_l)
      (.bound 5 : Term 6) .newest (.bound 3) (.bound 1)).FreeClosed :=
    fseq_end_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  exact ⟨⟨rfl, rfl⟩, (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, step⟩⟩

private theorem prikry_succ_reflection_sat_l (Z : M.Models ZF) (ρ : Env M 4) :
    Formula.satisfies ρ prikry_succ_reflection_m ↔
      PrikrySucc_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) := by
  change Formula.satisfies ρ prikry_succ_reflection_m ↔
    ∀ x, M.mem x (ρ.bound 0) ↔ ∃ t, M.mem t (ρ.bound 2) ∧
      Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound 3) t (ρ.bound 1) x
  simp only [prikry_succ_reflection_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff,
    fseq_end_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1] <;> rfl

/-- 支撑含有条件树、前缀和内部 ω 时，也含有实际后继集。反射存在性之后，
    外延性识别两个后继集，从而保留原测度所查询的同一个集合。 -/
theorem prikry_successor_support_l (Z : M.Models ZF) (W : N.Models ZF)
    (j : M.Domain → N.Domain) (elem : Pe_d j) {ω C s : M.Domain} {A : N.Domain}
    (actual : PrikrySucc_d (kp_pair_l (ZF.modelsKP W)) (j ω) (j C) (j s) A) :
    ∃ a, j a = A := by
  let ρ : Env M 3 := ⟨fun i => [s, C, ω].get i, fun _ => s⟩
  have target : Formula.satisfies (image_env_l j ρ) (.existsE prikry_succ_reflection_m) := by
    apply (Formula.satisfies_exists_iff _ _).mpr
    exact ⟨A, (prikry_succ_reflection_sat_l W ((image_env_l j ρ).push A)).mpr actual⟩
  obtain ⟨a, read⟩ := (Formula.satisfies_exists_iff ρ prikry_succ_reflection_m).mp
    ((elem (.existsE prikry_succ_reflection_m) prikry_succ_reflection_closed_l ρ).mpr target)
  have moved := (elem prikry_succ_reflection_m prikry_succ_reflection_closed_l (ρ.push a)).mp read
  rw [image_env_push_l] at moved
  have origin : PrikrySucc_d (kp_pair_l (ZF.modelsKP W)) (j ω) (j C) (j s) (j a) :=
    (prikry_succ_reflection_sat_l W ((image_env_l j ρ).push (j a))).mp moved
  exact ⟨a, W.1.eq_of_same_members (j a) A (fun x => (origin x).trans (actual x).symm)⟩

end YesMetaZFC.SetTheory.LargeCardinal
