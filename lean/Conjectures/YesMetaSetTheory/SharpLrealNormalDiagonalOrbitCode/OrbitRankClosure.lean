import Conjectures.YesMetaSetTheory.SharpLrealCofinalTargetSelfEmbedding.RealCofinalTarget
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute
import YesMetaZFC.SetTheory.WellFounded.Basic

/-! # 全 L(ℝ) 同一初等图的轨道及闭合秩窗 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ lr_orbit_mem_image_l {e : ((lr_model_l Z)).Domain → ((lr_model_l Z)).Domain}
    (elem : Pe_d (M := (lr_model_l Z)) (N := (lr_model_l Z)) e) (x y : ((lr_model_l Z)).Domain) :
    M.mem x.val y.val ↔ M.mem (e x).val (e y).val := by
  let ρ : Env (lr_model_l Z) 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem φ ⟨rfl, rfl⟩ ρ).trans
      (Formula.satisfies_mem_iff (image_env_l e ρ) .newest (.bound 1)))

private theoremₛ lr_orbit_ordinal_image_l {e : ((lr_model_l Z)).Domain → ((lr_model_l Z)).Domain}
    (elem : Pe_d (M := (lr_model_l Z)) (N := (lr_model_l Z)) e) {a : ((lr_model_l Z)).Domain}
    (oa : M.IsOrdinal a.val) : M.IsOrdinal (e a).val := by
  let ZR := lr_model_zf_l Z
  let KR := ZF.modelsKP ZR
  let ord (x : ((lr_model_l Z)).Domain) : ((lr_model_l Z)).IsOrdinal x ↔ M.IsOrdinal x.val :=
    KP.kp_ord_image_l KR (ZF.modelsKP Z) (fun x : ((lr_model_l Z)).Domain => x.val)
      (fun _ _ eq => Subtype.ext eq) (fun a y => by
        constructor
        · intro h
          exact ⟨⟨y, lr_transitive_l Z a.property h⟩, h, rfl⟩
        · rintro ⟨x, h, rfl⟩
          exact h)
  let ρ : Env (lr_model_l Z) 1 := ⟨fun _ => a, fun _ => a⟩
  exact (ord (e a)).mp ((KP.ord0_sat_l KR (image_env_l e ρ) .newest).mp
    ((elem (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) ρ).mp
      ((KP.ord0_sat_l KR ρ .newest).mpr ((ord a).mpr oa))))

theoremₛ sharp_lr_moved_ordinal_orbit_l (wf : WellFounded M.mem)
    {e : ((lr_model_l Z)).Domain → ((lr_model_l Z)).Domain} (elem : Pe_d (M := (lr_model_l Z)) (N := (lr_model_l Z)) e)
    (a : ((lr_model_l Z)).Domain) (oa : M.IsOrdinal a.val) (moved : e a ≠ a) :
    let s : Nat → ((lr_model_l Z)).Domain := Nat.rec a (fun _ x => e x)
    (∀ n, M.IsOrdinal (s n).val) ∧ ∀ n, M.mem (s n).val (s (n + 1)).val := by
  let s : Nat → ((lr_model_l Z)).Domain := Nat.rec a (fun _ x => e x)
  change (∀ n, M.IsOrdinal (s n).val) ∧ ∀ n, M.mem (s n).val (s (n + 1)).val
  have wfR : WellFounded (lr_model_l Z).mem := InvImage.wf (fun x : (lr_model_l Z).Domain => x.val) wf
  have noDown (x : (lr_model_l Z).Domain) : ¬ (lr_model_l Z).mem (e x) x := by
    induction x using wfR.induction with
    | h x ih =>
      intro down
      exact ih (e x) down ((lr_orbit_mem_image_l Z elem (e x) x).mp down)
  have grow : M.mem a.val (e a).val := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa (lr_orbit_ordinal_image_l Z elem oa) with eq | lt | gt
    · exact (moved (Subtype.ext eq.symm)).elim
    · exact lt
    · exact (noDown a gt).elim
  constructor
  · intro n
    induction n with
    | zero => exact oa
    | succ n ih => exact lr_orbit_ordinal_image_l Z elem ih
  · intro n
    induction n with
    | zero => exact grow
    | succ n ih => exact (lr_orbit_mem_image_l Z elem (s n) (s (n + 1))).mp ih

private theoremₛ lr_orbit_rank_image_l {e : ((lr_model_l Z)).Domain → ((lr_model_l Z)).Domain}
    (elem : Pe_d (M := (lr_model_l Z)) (N := (lr_model_l Z)) e) {a : ((lr_model_l Z)).Domain}
    {A B : M.Domain} (rA : V_d (kp_pair_l (ZF.modelsKP Z)) a.val A) (rB : V_d (kp_pair_l (ZF.modelsKP Z)) (e a).val B)
    (x : ((lr_model_l Z)).Domain) : M.mem x.val A ↔ M.mem (e x).val B := by
  let ZR := lr_model_zf_l Z
  let KR := ZF.modelsKP ZR
  let J := kp_pair_l KR
  let val (x : ((lr_model_l Z)).Domain) : M.Domain := x.val
  let full : ∀ a y, M.mem y (val a) ↔ ∃ x, (lr_model_l Z).mem x a ∧ val x = y := fun a y => by
    constructor
    · intro h
      exact ⟨⟨y, lr_transitive_l Z a.property h⟩, h, rfl⟩
    · rintro ⟨x, h, rfl⟩
      exact h
  have inj : Function.Injective val := fun _ _ eq => Subtype.ext eq
  have oa : (lr_model_l Z).IsOrdinal a := (KP.kp_ord_image_l KR (ZF.modelsKP Z) val inj full (a := a)).mpr
    (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rA)
  obtain ⟨U, rU⟩ := ZF.v_exists_l J ZR oa
  let ρ : Env (lr_model_l Z) 2 := ⟨Fin.cases a (fun _ => U), fun _ => U⟩
  let φ : Formula 1 2 := v_m kpair_convention_l .newest (.bound 1)
  have closed : φ.FreeClosed := v_m_freeClosed _ _ _ rfl rfl
  have rj : V_d J (e a) (e U) :=
    (v_sat_l J ZR.1 (image_env_l e ρ) .newest (.bound 1)).mp
      ((elem φ closed ρ).mp ((v_sat_l J ZR.1 ρ .newest (.bound 1)).mpr rU))
  exact (rk_image_mem_l ZR Z val inj full rU rA x).symm.trans
    ((lr_orbit_mem_image_l Z elem x U).trans
      (rk_image_mem_l ZR Z val inj full rj rB (e x)))

/-- 一条实际递增序列的严格上界给出对同一 `L(ℝ)` 初等图闭合的背景秩窗。 -/
theoremₛ sharp_lr_closed_rank_of_orbit_l (wf : WellFounded M.mem)
    {e : ((lr_model_l Z)).Domain → ((lr_model_l Z)).Domain} (elem : Pe_d (M := (lr_model_l Z)) (N := (lr_model_l Z)) e)
    (s : Nat → ((lr_model_l Z)).Domain) (ord : ∀ n, M.IsOrdinal (s n).val)
    (next : ∀ n, s (n + 1) = e (s n))
    (inc : ∀ n, M.mem (s n).val (s (n + 1)).val) {b : M.Domain}
    (ob : M.IsOrdinal b) (upper : ∀ n, M.mem (s n).val b) :
    ∃ δ V, V_d (kp_pair_l (ZF.modelsKP Z)) δ V ∧ M.IsLimitOrdinal δ ∧
      (∀ n, M.mem (s n).val δ) ∧
      (∀ c, M.mem c δ → ∃ n, M.mem c (s n).val) ∧
      ∀ x : ((lr_model_l Z)).Domain, M.mem x.val V → M.mem (e x).val V := by
  obtain ⟨δ, ⟨oδ, below⟩, minimal⟩ :=
    SetTheory.WellFounded.min_exists_of_wf_l wf
      (fun d => M.IsOrdinal d ∧ ∀ n, M.mem (s n).val d) ⟨b, ob, upper⟩
  have cofinal (c : M.Domain) (hc : M.mem c δ) : ∃ n, M.mem c (s n).val := by
    apply Classical.byContradiction
    intro absent
    have oc := oδ.mem hc
    refine minimal c ⟨oc, fun n => ?_⟩ hc
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord n) oc with eq | lt | gt
    · exact (absent ⟨n + 1, eq ▸ inc n⟩).elim
    · exact lt
    · exact (absent ⟨n, gt⟩).elim
  have limit : M.IsLimitOrdinal δ := by
    refine ⟨oδ, ⟨(s 0).val, below 0⟩, fun c hc => ?_⟩
    obtain ⟨n, cn⟩ := cofinal c hc
    exact ⟨(s n).val, below n, cn⟩
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z oδ
  refine ⟨δ, V, rank, limit, below, cofinal, fun x xV => ?_⟩
  obtain ⟨c, A, ca, rA, xA⟩ := (ZF.v_limit_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank limit.2.2 x.val).mp xV
  obtain ⟨n, cn⟩ := cofinal c ca
  obtain ⟨P, rP⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ord n)
  obtain ⟨Q, rQ⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ord (n + 1))
  have rE : V_d (kp_pair_l (ZF.modelsKP Z)) (e (s n)).val Q := next n ▸ rQ
  have xP : M.mem x.val P := ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z rA rP ((ord n).transitive.memberSubset cn) _ xA
  have eQ : M.mem (e x).val Q := (lr_orbit_rank_image_l Z elem (a := s n) rP rE x).mp xP
  exact ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z rQ rank (oδ.transitive.memberSubset (below (n + 1))) _ eQ

end YesMetaZFC.SetTheory.InnerModel.Relative
