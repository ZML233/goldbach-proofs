import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullOrderMatrixSyntax

/-! # 有序微层证书的语义

被动迹和有序历史分别从背景模型读取，再沿带谓词环境读回复合证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem pr_momega_order_trace_sat_l (k : M.Models KP) {c X A R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X A R) {d : Nat}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (zero T L Q D : Term d) :
    Formula.satisfies (pr_env_l (kp_pair_l k) (hs := hs) ρ) (ra_momega_trace_m zero T L Q D) ↔
      Ra_momega_trace_d (zero.eval ρ).val (T.eval ρ).val (L.eval ρ).val (Q.eval ρ).val (D.eval ρ).val := by
  let η : Env M d := pr_env_l (kp_pair_l k) (hs := hs) ρ
  have evaluate (t : Term d) : t.eval η = (t.eval ρ).val := pr_eval_l (kp_pair_l k) (hs := hs) ρ t
  have read : Formula.satisfies η (ra_momega_trace_m zero T L Q D) ↔
      Ra_momega_trace_d (zero.eval η) (T.eval η) (L.eval η) (Q.eval η) (D.eval η) :=
    ra_momega_trace_sat_l (M := M) k.1 η zero T L Q D
  conv at read =>
    rhs
    rw [evaluate zero, evaluate T, evaluate L, evaluate Q, evaluate D]
  exact read

private theorem pr_momega_order_history_sat_l (k : M.Models KP) {c X A R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X A R) {d : Nat}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (D b p T U S : Term d) :
    Formula.satisfies (pr_env_l (kp_pair_l k) (hs := hs) ρ) (ra_osc_m D b p T U S) ↔
      Ra_osc_d (D.eval ρ).val (b.eval ρ).val (p.eval ρ).val (T.eval ρ).val (U.eval ρ).val (S.eval ρ).val := by
  let η : Env M d := pr_env_l (kp_pair_l k) (hs := hs) ρ
  have evaluate (t : Term d) : t.eval η = (t.eval ρ).val := pr_eval_l (kp_pair_l k) (hs := hs) ρ t
  have read : Formula.satisfies η (ra_osc_m D b p T U S) ↔
      Ra_osc_d (D.eval η) (b.eval η) (p.eval η) (T.eval η) (U.eval η) (S.eval η) :=
    ra_osc_sat_l (M := M) k η D b p T U S
  conv at read =>
    rhs
    rw [evaluate D, evaluate b, evaluate p, evaluate T, evaluate U, evaluate S]
  exact read

theoremₛ pr_momega_order_mat_sat_l (k : M.Models KP) {c X A R}
    (hs : Spred_d (kp_pair_l k) c X A R) (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (zero b p T D L Q U S : Term d) :
    Formula.satisfies ρ (pr_momega_order_mat_m zero b p T D L Q U S) ↔
      Ra_momega_order_d A (zero.eval ρ).val (b.eval ρ).val (p.eval ρ).val (T.eval ρ).val
        (D.eval ρ).val (L.eval ρ).val (Q.eval ρ).val (U.eval ρ).val (S.eval ρ).val := by
  let J := kp_pair_l k
  let η : Env M d := pr_env_l J (hs := hs) ρ
  let trace : Formula 1 d := ra_momega_trace_m zero T L Q D
  let history : Formula 1 d := ra_osc_m D b p T U S
  let body : Formula 1 d := .conj trace history
  have traceDelta : trace.IsDelta0 := ra_momega_trace_delta_l zero T L Q D
  have historyDelta : history.IsDelta0 := ra_osc_delta_l D b p T U S
  have bodyDelta : body.IsDelta0 :=
    Formula.IsDelta0.conj (left := trace) (right := history) traceDelta historyDelta
  have liftSat : Formula.satisfies ρ (pr_base_m body) ↔ Formula.satisfies η body :=
    pr_base_sat_l J k hs tr ρ body bodyDelta
  have bodySat : Formula.satisfies η body ↔ Formula.satisfies η trace ∧ Formula.satisfies η history :=
    Formula.satisfies_conj_iff η trace history
  have traceSat : Formula.satisfies η trace ↔
      Ra_momega_trace_d (zero.eval ρ).val (T.eval ρ).val (L.eval ρ).val (Q.eval ρ).val (D.eval ρ).val :=
    pr_momega_order_trace_sat_l k hs ρ zero T L Q D
  have historySat : Formula.satisfies η history ↔
      Ra_osc_d (D.eval ρ).val (b.eval ρ).val (p.eval ρ).val (T.eval ρ).val (U.eval ρ).val (S.eval ρ).val :=
    pr_momega_order_history_sat_l k hs ρ D b p T U S
  have bodyRead : Formula.satisfies ρ (pr_base_m body) ↔
      Ra_momega_trace_d (zero.eval ρ).val (T.eval ρ).val (L.eval ρ).val (Q.eval ρ).val (D.eval ρ).val ∧
      Ra_osc_d (D.eval ρ).val (b.eval ρ).val (p.eval ρ).val (T.eval ρ).val (U.eval ρ).val (S.eval ρ).val :=
    liftSat.trans (bodySat.trans (and_congr traceSat historySat))
  have cutSat : Formula.satisfies ρ (pr_cut_m L Q) ↔ Ra_cut_d A (L.eval ρ).val (Q.eval ρ).val :=
    pr_cut_term_sat_l J k hs tr ρ L Q
  have shapeSat : Formula.satisfies ρ (pr_momega_order_mat_m zero b p T D L Q U S) =
      Formula.satisfies ρ (Definitional.Formula.conj (pr_cut_m L Q) (pr_base_m body)) :=
    congrArg (Formula.satisfies ρ) (pr_momega_order_mat_shape_l zero b p T D L Q U S)
  have matrixSat : Formula.satisfies ρ (pr_momega_order_mat_m zero b p T D L Q U S) ↔
      Formula.satisfies ρ (pr_cut_m L Q) ∧ Formula.satisfies ρ (pr_base_m body) :=
    (Iff.of_eq shapeSat).trans (Formula.satisfies_conj_iff ρ (pr_cut_m L Q) (pr_base_m body))
  exact matrixSat.trans (and_congr cutSat bodyRead)

end YesMetaZFC.SetTheory.InnerModel
