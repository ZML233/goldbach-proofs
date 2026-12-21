import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.Existence
import YesMetaZFC.SetTheory.InnerModel.HOD.Models
import YesMetaZFC.SetTheory.InnerModel.RankAbsolute
import YesMetaZFC.SetTheory.WellFounded.Basic

/-! # HOD 序数轨道的闭合秩段

一个递增轨道的最小严格上界给出背景极限秩段。背景与 HOD 的秩成员资格相同，
因此原自嵌入将该截段的 HOD 对象送回截段。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem hod_orbit_models_l : ((hod_model_l Z)).Models ZF := by
  obtain ⟨z, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have oz : M.IsOrdinal z := Structure.IsOrdinal.of_no_members empty
  let B := hb_model_l Z z
  let ZB := hb_model_zf_l Z z
  let e (x : B.Domain) : ((hod_model_l Z)).Domain := ⟨x.val, (hb_ordinal_parameter_l Z oz).mp x.property⟩
  have onto : Function.Surjective e := by
    intro x
    exact ⟨⟨x.val, (hb_ordinal_parameter_l Z oz).mpr x.property⟩, Subtype.ext rfl⟩
  obtain ⟨a⟩ := B.nonempty
  refine ⟨hod_model_ext_l Z, fun s hs => ?_⟩
  apply (Structure.satisfiesSentence_iff ((hod_model_l Z)) s).mpr
  intro f
  let ρ : Env B 0 := ⟨Fin.elim0, fun _ => a⟩
  have sat : Formula.satisfies ρ s.formula :=
    (Structure.satisfiesSentence_iff B s).mp (ZB.2 s hs) ρ.free
  exact (Formula.closed_env_l s.formula s.freeClosed (funext fun i => i.elim0)).mp
    ((formula_image_l e onto (fun _ _ => Iff.rfl) s.formula ρ).mp sat)

private theorem hod_orbit_inclusion_l (a : ((hod_model_l Z)).Domain) (y : M.Domain) :
    M.mem y a.val ↔ ∃ x : ((hod_model_l Z)).Domain, ((hod_model_l Z)).mem x a ∧ x.val = y :=
  ⟨fun h => ⟨⟨y, hod_transitive_l a.property h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩

private theorem hod_orbit_mem_image_l {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (elem : Pe_d j)
    (x y : ((hod_model_l Z)).Domain) : ((hod_model_l Z)).mem x y ↔ ((hod_model_l Z)).mem (j x) (j y) := by
  let ρ : Env ((hod_model_l Z)) 2 := ⟨Fin.cases x (fun _ => y), fun _ => y⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem φ ⟨rfl, rfl⟩ ρ).trans
      (Formula.satisfies_mem_iff (image_env_l j ρ) .newest (.bound 1)))

private theorem hod_orbit_ordinal_image_l {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (elem : Pe_d j)
    {a : ((hod_model_l Z)).Domain} (oa : M.IsOrdinal a.val) : M.IsOrdinal (j a).val := by
  let KH := ZF.modelsKP (hod_orbit_models_l Z)
  have ord (x : ((hod_model_l Z)).Domain) : ((hod_model_l Z)).IsOrdinal x ↔ M.IsOrdinal x.val :=
    KP.kp_ord_image_l KH (ZF.modelsKP Z) (fun x : ((hod_model_l Z)).Domain => x.val)
      (fun _ _ eq => Subtype.ext eq) (hod_orbit_inclusion_l Z) (a := x)
  let ρ : Env ((hod_model_l Z)) 1 := ⟨fun _ => a, fun _ => a⟩
  exact (ord (j a)).mp ((KP.ord0_sat_l KH (image_env_l j ρ) .newest).mp
    ((elem (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) ρ).mp
      ((KP.ord0_sat_l KH ρ .newest).mpr ((ord a).mpr oa))))

/-- 任意移动序数的有限轨道由同一 HOD 初等映射逐项严格上移。 -/
theorem hod_moved_ordinal_orbit_l (wf : WellFounded M.mem)
    {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (elem : Pe_d j) (a : ((hod_model_l Z)).Domain)
    (oa : M.IsOrdinal a.val) (moved : j a ≠ a) :
    let s : Nat → ((hod_model_l Z)).Domain := Nat.rec a (fun _ x => j x)
    (∀ n, M.IsOrdinal (s n).val) ∧ ∀ n, M.mem (s n).val (s (n + 1)).val := by
  let s : Nat → ((hod_model_l Z)).Domain := Nat.rec a (fun _ x => j x)
  change (∀ n, M.IsOrdinal (s n).val) ∧ ∀ n, M.mem (s n).val (s (n + 1)).val
  have wfH : WellFounded ((hod_model_l Z)).mem := InvImage.wf (fun x : ((hod_model_l Z)).Domain => x.val) wf
  have noDown (x : ((hod_model_l Z)).Domain) : ¬ ((hod_model_l Z)).mem (j x) x := by
    induction x using wfH.induction with
    | h x ih =>
      intro down
      exact ih (j x) down ((hod_orbit_mem_image_l Z elem (j x) x).mp down)
  have grow : ((hod_model_l Z)).mem a (j a) := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa (hod_orbit_ordinal_image_l Z elem (a := a) oa) with eq | lt | gt
    · exact (moved (Subtype.ext eq.symm)).elim
    · exact lt
    · exact (noDown a gt).elim
  constructor
  · intro n
    induction n with
    | zero => exact oa
    | succ n ih => exact hod_orbit_ordinal_image_l Z elem (a := s n) ih
  · intro n
    induction n with
    | zero => exact grow
    | succ n ih => exact (hod_orbit_mem_image_l Z elem (s n) (s (n + 1))).mp ih

private theorem hod_orbit_rank_image_l {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (elem : Pe_d j)
    {a : ((hod_model_l Z)).Domain} {A B : M.Domain} (rA : V_d (kp_pair_l (ZF.modelsKP Z)) a.val A) (rB : V_d (kp_pair_l (ZF.modelsKP Z)) (j a).val B)
    (x : ((hod_model_l Z)).Domain) : M.mem x.val A ↔ M.mem (j x).val B := by
  let ZH := hod_orbit_models_l Z
  let KH := ZF.modelsKP ZH
  let J := kp_pair_l KH
  let e (x : ((hod_model_l Z)).Domain) : M.Domain := x.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full : ∀ a y, M.mem y (e a) ↔ ∃ x, ((hod_model_l Z)).mem x a ∧ e x = y := hod_orbit_inclusion_l Z
  have oa : ((hod_model_l Z)).IsOrdinal a := (KP.kp_ord_image_l KH (ZF.modelsKP Z) e inj full (a := a)).mpr (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rA)
  obtain ⟨U, rU⟩ := ZF.v_exists_l J ZH oa
  let ρ : Env ((hod_model_l Z)) 2 := ⟨Fin.cases a (fun _ => U), fun _ => U⟩
  let φ : Formula 1 2 := v_m kpair_convention_l .newest (.bound 1)
  have closed : φ.FreeClosed := v_m_freeClosed _ _ _ rfl rfl
  have rj : V_d J (j a) (j U) :=
    (v_sat_l J ZH.1 (image_env_l j ρ) .newest (.bound 1)).mp
      ((elem φ closed ρ).mp ((v_sat_l J ZH.1 ρ .newest (.bound 1)).mpr rU))
  exact (rk_image_mem_l ZH Z e inj full rU rA x).symm.trans
    ((hod_orbit_mem_image_l Z elem x U).trans (rk_image_mem_l ZH Z e inj full rj rB (j x)))

/-- 只用同一条递增序数轨道的严格上界，构造包含轨道且对原映射闭合的背景秩段。 -/
theorem hod_closed_rank_of_orbit_l (wf : WellFounded M.mem)
    {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (elem : Pe_d j) (s : Nat → ((hod_model_l Z)).Domain)
    (ord : ∀ n, M.IsOrdinal (s n).val) (next : ∀ n, s (n + 1) = j (s n))
    (inc : ∀ n, M.mem (s n).val (s (n + 1)).val) {b : M.Domain}
    (ob : M.IsOrdinal b) (upper : ∀ n, M.mem (s n).val b) :
    ∃ α V, V_d (kp_pair_l (ZF.modelsKP Z)) α V ∧ M.IsLimitOrdinal α ∧
      (∀ n, M.mem (s n).val α) ∧ (∀ c, M.mem c α → ∃ n, M.mem c (s n).val) ∧
      ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.mem (j x).val V := by
  obtain ⟨α, ⟨oα, below⟩, minimal⟩ := SetTheory.WellFounded.min_exists_of_wf_l wf
    (fun d => M.IsOrdinal d ∧ ∀ n, M.mem (s n).val d) ⟨b, ob, upper⟩
  have cofinal (c : M.Domain) (ca : M.mem c α) : ∃ n, M.mem c (s n).val := by
    apply Classical.byContradiction
    intro absent
    have oc := oα.mem ca
    refine minimal c ⟨oc, fun n => ?_⟩ ca
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord n) oc with eq | lt | gt
    · exact (absent ⟨n + 1, eq ▸ inc n⟩).elim
    · exact lt
    · exact (absent ⟨n, gt⟩).elim
  have limit : M.IsLimitOrdinal α := by
    refine ⟨oα, ⟨(s 0).val, below 0⟩, fun c ca => ?_⟩
    obtain ⟨n, cn⟩ := cofinal c ca
    exact ⟨(s n).val, below n, cn⟩
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z oα
  refine ⟨α, V, rank, limit, below, cofinal, fun x xV => ?_⟩
  obtain ⟨c, A, ca, rA, xA⟩ := (ZF.v_limit_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank limit.2.2 x.val).mp xV
  obtain ⟨n, cn⟩ := cofinal c ca
  obtain ⟨P, rP⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ord n)
  obtain ⟨Q, rQ⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ord (n + 1))
  have rJ : V_d (kp_pair_l (ZF.modelsKP Z)) (j (s n)).val Q := next n ▸ rQ
  have xP : M.mem x.val P := ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z rA rP ((ord n).transitive.memberSubset cn) _ xA
  have jQ : M.mem (j x).val Q := (hod_orbit_rank_image_l Z elem (a := s n) rP rJ x).mp xP
  exact ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z rQ rank (oα.transitive.memberSubset (below (n + 1))) _ jQ

end YesMetaZFC.SetTheory.InnerModel
