import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameData
import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikryGameSecondWin

/-! # 图 17 游戏数据的支撑反射

先用原构造给出真实的游戏，再将九个游戏集合的共同存在性沿原初等嵌入反射。
取回的参数与此前的胜策定理使用同一组游戏规则。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v

variable {M : Structure.{u}} {N : Structure.{v}}

private def prikry_game_env_l {Q : Structure.{u}} (ρ : Env Q 7)
    (A F H J L G B W O : Q.Domain) : Env Q 16 :=
  ρ.push A |>.push F |>.push H |>.push J |>.push L |>.push G |>.push B |>.push W |>.push O

private noncomputable def prikry_game_exists_m : Formula 1 7 :=
  .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .existsE <| .existsE <| .existsE <| .existsE prikry_game_data_m

private theorem prikry_game_exists_read_l {Q : Structure.{u}} (ρ : Env Q 7) :
    Formula.satisfies ρ prikry_game_exists_m ↔
      ∃ A F H J L G B W O, Formula.satisfies (prikry_game_env_l ρ A F H J L G B W O)
        prikry_game_data_m := by
  simp only [prikry_game_exists_m, prikry_game_env_l, Formula.satisfies_exists_iff]

/-- 若初等嵌入的像含有原参数，就可以在同一支撑中取到满足原规则的全部游戏集合。 -/
theorem prikry_game_supported_data_l (Z : M.Models ZF)
    (j : N.Domain → M.Domain) (elementary : Pe_d j)
    {ω X S c U P D : N.Domain}
    (hw : M.IsOmega (j ω))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) (j ω) (j X) (j S))
    (hc : M.mem (j c) (j S)) :
    ∃ A F H J L G B W O : N.Domain,
      PrikryGame_d Z (j ω) (j X) (j S) (j c) (j U) (j P) (j D)
        (j A) (j F) (j H) (j J) (j L) (j G) (j B) (j W) (j O) := by
  let ρ : Env N 7 := ⟨fun i => [D, P, U, c, S, X, ω].get i, fun _ => ω⟩
  obtain ⟨A, F, H, J, L, G, B, W, O, game⟩ :=
    prikry_game_l Z (U := j U) (P := j P) (D := j D) hw space hc
  have existsInTarget : Formula.satisfies (image_env_l j ρ) prikry_game_exists_m := by
    apply (prikry_game_exists_read_l (image_env_l j ρ)).mpr
    refine ⟨A, F, H, J, L, G, B, W, O, ?_⟩
    exact (prikry_game_data_sat_l Z (prikry_game_env_l (image_env_l j ρ) A F H J L G B W O)).mpr game
  have existsInSource := (elementary prikry_game_exists_m prikry_game_data_closed_l ρ).mpr existsInTarget
  obtain ⟨a, f, h, t, l, g, b, w, o, source⟩ := (prikry_game_exists_read_l ρ).mp existsInSource
  have target : Formula.satisfies
      (prikry_game_env_l (image_env_l j ρ) (j a) (j f) (j h) (j t) (j l) (j g) (j b) (j w) (j o))
      prikry_game_data_m := by
    simpa only [prikry_game_env_l, image_env_push_l] using
      (elementary prikry_game_data_m prikry_game_data_closed_l
        (prikry_game_env_l ρ a f h t l g b w o)).mp source
  exact ⟨a, f, h, t, l, g, b, w, o, (prikry_game_data_sat_l Z _).mp target⟩

/-- 用回返的同一组游戏参数构造带支撑的 II 胜策和它的有秩控制树。 -/
theorem prikry_game_supported_II_control_l (C : M.Models ZFC)
    (j : N.Domain → M.Domain) (elementary : Pe_d j)
    {ω X S c U P D : N.Domain} {T Algebras Q : M.Domain}
    (hw : M.IsOmega (j ω))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (j ω) (j X) (j S))
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (j ω) (j S) T Algebras (j U))
    (hc : M.mem (j c) T)
    (members : ∀ p, M.mem p (j P) ↔ ∃ d E, KPair_d M p d E ∧
      PrikryCondition_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (j ω) (j S) T (j U) d E)
    (order : ∀ p q, Entry_d M p q Q ↔ M.mem p (j P) ∧ M.mem q (j P) ∧ PrikryLe_d p q)
    (dense : ∀ p, M.mem p (j P) → ∃ r, Below_d M (j P) Q (j P) r p ∧ M.mem r (j D)) :
    ∃ A F H J L G B W O : N.Domain,
      PrikryGame_d (ZFC.models_zf_l C) (j ω) (j X) (j S) (j c) (j U) (j P) (j D)
        (j A) (j F) (j H) (j J) (j L) (j G) (j B) (j W) (j O) ∧
      ∃ (e R α ranks : M.Domain) (σ : N.Domain), (∀ x, ¬ M.mem x e) ∧
        Cg_control_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
          false (j ω) e (j A) (j F) (j L) (j G) (j J) (j σ) R ∧
        Cg_rank_d (j ω) (j A) R α ranks := by
  obtain ⟨A, F, H, J, L, G, B, W, O, game⟩ :=
    prikry_game_supported_data_l (ZFC.models_zf_l C) j elementary
      (U := U) (P := P) (D := D) hw space (pair.tree.1 (j c) hc)
  obtain ⟨e, σ, R, α, ranks, empty, ⟨s, eq⟩, control, rank⟩ :=
    PrikryGame_d.supported_II_control_l C hw space pair hc game members order dense j elementary
      ⟨ω, rfl⟩ ⟨A, rfl⟩ ⟨F, rfl⟩ ⟨J, rfl⟩ ⟨B, rfl⟩ ⟨W, rfl⟩
  subst σ
  exact ⟨A, F, H, J, L, G, B, W, O, game, e, R, α, ranks, s, empty, control, rank⟩

end YesMetaZFC.SetTheory.LargeCardinal
