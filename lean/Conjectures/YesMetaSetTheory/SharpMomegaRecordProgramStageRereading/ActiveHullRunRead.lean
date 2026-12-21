import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunFormula

/-! # 原主动层的运行公式读回

先沿传递载体将有界矩阵读回背景模型，再依次读出各存在槽。外层三个槽从新到旧
依次为返回值、原单槽自然数程序及默认值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ pr_momega_run_body_sat_l (k : M.Models KP) {c X A S : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X A S) (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := S) hs.1.2.1) d)
    (B u U F x n P R j V : Term d) :
    Formula.satisfies ρ (pr_momega_run_body_m B u U F x n P R j V) ↔
      Ra_cut_d A (U.eval ρ).val (B.eval ρ).val ∧
        Momega_run_matrix_d k (B.eval ρ).val (u.eval ρ).val (U.eval ρ).val (F.eval ρ).val (x.eval ρ).val
          (n.eval ρ).val (P.eval ρ).val (R.eval ρ).val (j.eval ρ).val (V.eval ρ).val := by
  let J := kp_pair_l k
  let η : Env M d := pr_env_l J (hs := hs) ρ
  let p : Formula 1 d := momega_run_matrix_m B u U F x n P R j V
  have evaluate (t : Term d) : t.eval η = (t.eval ρ).val := pr_eval_l J (hs := hs) ρ t
  have matrixRead : Formula.satisfies η p ↔
      Momega_run_matrix_d k (B.eval η) (u.eval η) (U.eval η) (F.eval η) (x.eval η)
        (n.eval η) (P.eval η) (R.eval η) (j.eval η) (V.eval η) :=
    momega_run_matrix_sat_l k η B u U F x n P R j V
  conv at matrixRead =>
    rhs
    rw [evaluate B, evaluate u, evaluate U, evaluate F, evaluate x, evaluate n,
      evaluate P, evaluate R, evaluate j, evaluate V]
  have matrixDelta : p.IsDelta0 := momega_run_matrix_delta_l B u U F x n P R j V
  have matrixLift : Formula.satisfies ρ (pr_base_m p) ↔ Formula.satisfies η p :=
    pr_base_sat_l J k hs tr ρ p matrixDelta
  have cutRead : Formula.satisfies ρ (pr_cut_m U B) ↔ Ra_cut_d A (U.eval ρ).val (B.eval ρ).val :=
    pr_cut_term_sat_l J k hs tr ρ U B
  have bodyShape : Formula.satisfies ρ (pr_momega_run_body_m B u U F x n P R j V) =
      Formula.satisfies ρ (Definitional.Formula.conj (pr_cut_m U B) (pr_base_m p)) :=
    congrArg (Formula.satisfies ρ) (pr_momega_run_body_shape_l B u U F x n P R j V)
  exact (Iff.of_eq bodyShape).trans
    ((Formula.satisfies_conj_iff ρ (pr_cut_m U B) (pr_base_m p)).trans
      (and_congr cutRead (matrixLift.trans matrixRead)))

private theorem momega_run_prefix_sat_l {N : Structure.{u}} (ρ : Env N 3) (p : Formula 1 10) :
    Formula.satisfies ρ (rt_exists_m 7 p) ↔
      ∃ V j R P n U D : N.Domain,
        Formula.satisfies (ρ.push V |>.push j |>.push R |>.push P |>.push n |>.push U |>.push D) p := by
  simp only [rt_exists_m, Formula.satisfies_exists_iff]

theoremₛ pr_momega_run_matrix_read_l (k : M.Models KP) {c X A S : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X A S) (tr : M.TransitiveSet X)
    (u F x : {y // M.mem y X}) :
    Formula.satisfies ((⟨fun _ => u, fun _ => u⟩ : Env (smdl_structure_l (kp_pair_l k) (R := S) hs.1.2.1) 1).push F |>.push x)
        pr_momega_run_m ↔
      ∃ V j R P n U D : {y // M.mem y X}, Ra_cut_d A U.val D.val ∧
        Momega_run_matrix_d k D.val u.val U.val F.val x.val n.val P.val R.val j.val V.val := by
  let ρ := (⟨fun _ => u, fun _ => u⟩ : Env (smdl_structure_l (kp_pair_l k) (R := S) hs.1.2.1) 1).push F |>.push x
  have readAt (V j R P n U D : {y // M.mem y X}) :
      Formula.satisfies (ρ.push V |>.push j |>.push R |>.push P |>.push n |>.push U |>.push D)
          pr_momega_run_at_m ↔
        Ra_cut_d A U.val D.val ∧
          Momega_run_matrix_d k D.val u.val U.val F.val x.val n.val P.val R.val j.val V.val := by
    let η := ρ.push V |>.push j |>.push R |>.push P |>.push n |>.push U |>.push D
    have bodyRead :
        Formula.satisfies η
            (pr_momega_run_body_m .newest (.bound 9) (.bound 1) (.bound 8) (.bound 7) (.bound 2)
              (.bound 3) (.bound 4) (.bound 5) (.bound 6)) ↔
          Ra_cut_d A U.val D.val ∧
            Momega_run_matrix_d k D.val u.val U.val F.val x.val n.val P.val R.val j.val V.val :=
      pr_momega_run_body_sat_l k hs tr η .newest (.bound 9) (.bound 1) (.bound 8) (.bound 7)
        (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    exact (Iff.of_eq (congrArg (Formula.satisfies η) pr_momega_run_at_shape_l)).trans bodyRead
  have readPrefix := momega_run_prefix_sat_l ρ pr_momega_run_at_m
  have readSlots := exists_congr fun V => exists_congr fun j => exists_congr fun R =>
    exists_congr fun P => exists_congr fun n => exists_congr fun U => exists_congr fun D =>
      readAt V j R P n U D
  exact (Iff.of_eq (congrArg (Formula.satisfies ρ) pr_momega_run_shape_l)).trans
    (readPrefix.trans readSlots)

end YesMetaZFC.SetTheory.InnerModel
