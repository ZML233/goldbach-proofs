import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.DiagonalOrbitBound
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.OrbitRankClosure
import YesMetaZFC.Model.SetTheory.LevyReflection

/-! # 正规对角上的有限见证反射秩窗 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

/-- 实际秩截段包含指定高度，且对原对角及给定的反射见证族闭合。 -/
structure SharpLRDiagonalReflectionRank_d (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (Φ : Lr_family) (β η V A : M.Domain) : Prop where
  rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) η V
  limit : M.IsLimitOrdinal η
  above : M.mem β η
  belongs : Lr_d (ZFC.models_zf_l hZFC) A
  cut : ∀ x, M.mem x A ↔ M.mem x V ∧ Lr_d (ZFC.models_zf_l hZFC) x
  closed : ∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, M.mem x.val A → M.mem (e x).val A
  witnesses : Lr_step_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) Φ ⟨A, belongs⟩ ⟨A, belongs⟩

private theorem sharp_lr_reflection_val_full_l (a : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (y : M.Domain) :
    M.mem y a.val ↔ ∃ b : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, (lr_model_l (ZFC.models_zf_l hZFC)).mem b a ∧ b.val = y :=
  ⟨fun h => ⟨⟨y, lr_transitive_l (ZFC.models_zf_l hZFC) a.property h⟩, h, rfl⟩,
    fun ⟨_, h, eq⟩ => eq ▸ h⟩

private theorem sharp_lr_reflection_ordinal_l (a : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) :
    (lr_model_l (ZFC.models_zf_l hZFC)).IsOrdinal a ↔ M.IsOrdinal a.val :=
  KP.kp_ord_image_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC))) (ZF.modelsKP (ZFC.models_zf_l hZFC)) (fun x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain => x.val)
    (fun _ _ eq => Subtype.ext eq) (sharp_lr_reflection_val_full_l hZFC) (a := a)

private theorem sharp_lr_reflection_compare_l {a U : (lr_model_l (ZFC.models_zf_l hZFC)).Domain} {V : M.Domain}
    (rU : V_d (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) a U) (rV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) a.val V) (x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) :
    (lr_model_l (ZFC.models_zf_l hZFC)).mem x U ↔ M.mem x.val V :=
  rk_image_mem_l (lr_model_zf_l (ZFC.models_zf_l hZFC)) (ZFC.models_zf_l hZFC) (fun y : (lr_model_l (ZFC.models_zf_l hZFC)).Domain => y.val) (fun _ _ eq => Subtype.ext eq)
    (sharp_lr_reflection_val_full_l hZFC) rU rV x

private theorem sharp_lr_reflection_image_l {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e) {Φ : Lr_family} {a U : (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) a U) (witnesses : Lr_step_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) Φ U U) :
    V_d (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (e a) (e U) ∧ Lr_step_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) Φ (e U) (e U) := by
  let ρ : Env (lr_model_l (ZFC.models_zf_l hZFC)) 2 := ⟨Fin.cases a (fun _ => U), fun _ => U⟩
  let τ : Env (lr_model_l (ZFC.models_zf_l hZFC)) 1 := ⟨fun _ => U, fun _ => U⟩
  let rankFormula : Formula 1 2 := v_m kpair_convention_l .newest (.bound 1)
  have rankClosed : rankFormula.FreeClosed := v_m_freeClosed _ _ _ rfl rfl
  refine ⟨(v_sat_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (lr_model_zf_l (ZFC.models_zf_l hZFC)).1 (image_env_l e ρ) .newest (.bound 1)).mp
    ((elem rankFormula rankClosed ρ).mp ((v_sat_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (lr_model_zf_l (ZFC.models_zf_l hZFC)).1 ρ .newest (.bound 1)).mpr rank)), ?_⟩
  exact (lr_step_sat_l Φ (image_env_l e τ) .newest .newest).mp
    ((elem (lr_step_m Φ .newest .newest) (lr_step_closed_l Φ _ _ rfl rfl) τ).mp
      ((lr_step_sat_l Φ τ .newest .newest).mpr witnesses))

/-- 先在全类内部构造有限见证闭合层。若该层的高度被移动，同一正规对角的
    内部递归给出其实际轨道上界，再在轨道上确界处保留见证闭合。 -/
theorem sharp_lr_diagonal_reflection_rank_l {ω κ U β : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (wf : WellFounded M.mem)
    (d : M.Domain → M.Domain) (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra a (d a))
    (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e)
    (same : ∀ x, (e x).val = d x.val) (ob : M.IsOrdinal β) (Φ : Lr_family) :
    ∃ η V A, SharpLRDiagonalReflectionRank_d hZFC e Φ β η V A := by
  let b : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨β, lr_ordinal_l (ZFC.models_zf_l hZFC) ob⟩
  obtain ⟨w, hwR, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l (lr_model_zf_l (ZFC.models_zf_l hZFC)))
  obtain ⟨a, X, rankX, limX, bX, witnessX⟩ :=
    ZF.lr_closed_layer_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (lr_model_zf_l (ZFC.models_zf_l hZFC)) hwR Φ b
  have oa := (sharp_lr_reflection_ordinal_l hZFC a).mp (v_ordinal_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) rankX)
  obtain ⟨V₀, r₀⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) oa
  have ba : M.mem β a.val := ZF.v_ordinal_height_l (ZFC.models_zf_l hZFC) r₀ ob
    ((sharp_lr_reflection_compare_l hZFC rankX r₀ b).mp bX)
  have pack (α Y : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) {V : M.Domain} (rY : V_d (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) α Y) (rV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) α.val V)
      (limit : M.IsLimitOrdinal α.val) (above : M.mem β α.val)
      (closed : ∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, (lr_model_l (ZFC.models_zf_l hZFC)).mem x Y → (lr_model_l (ZFC.models_zf_l hZFC)).mem (e x) Y)
      (wit : Lr_step_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) Φ Y Y) :
      SharpLRDiagonalReflectionRank_d hZFC e Φ β α.val V Y.val := by
    refine ⟨rV, limit, above, Y.property, ?_, closed, wit⟩
    intro x
    exact ⟨fun hx => by
      have xR := lr_transitive_l (ZFC.models_zf_l hZFC) Y.property hx
      exact ⟨(sharp_lr_reflection_compare_l hZFC rY rV ⟨x, xR⟩).mp hx, xR⟩,
      fun ⟨hx, xR⟩ => (sharp_lr_reflection_compare_l hZFC rY rV ⟨x, xR⟩).mpr hx⟩
  classical
  by_cases fixed : e a = a
  · have rankEX := (sharp_lr_reflection_image_l hZFC elem rankX witnessX).1
    have rankEX' : V_d (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) a (e X) := by
      rw [fixed] at rankEX
      exact rankEX
    have sameX : e X = X := ZF.v_unique_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (lr_model_zf_l (ZFC.models_zf_l hZFC)) rankEX' rankX
    have limit : M.IsLimitOrdinal a.val := by
      refine ⟨oa, ?_, ?_⟩
      · obtain ⟨c, hc⟩ := limX.2.1
        exact ⟨c.val, hc⟩
      · intro c ca
        obtain ⟨v, va, cv⟩ := limX.2.2 ⟨c, lr_transitive_l (ZFC.models_zf_l hZFC) a.property ca⟩ ca
        exact ⟨v.val, va, cv⟩
    have closed (x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (hx : (lr_model_l (ZFC.models_zf_l hZFC)).mem x X) : (lr_model_l (ZFC.models_zf_l hZFC)).mem (e x) X := by
      let ρ : Env (lr_model_l (ZFC.models_zf_l hZFC)) 2 := ⟨Fin.cases x (fun _ => X), fun _ => X⟩
      let φ : Formula 1 2 := .mem .newest (.bound 1)
      have h : (lr_model_l (ZFC.models_zf_l hZFC)).mem (e x) (e X) :=
        (Formula.satisfies_mem_iff (image_env_l e ρ) .newest (.bound 1)).mp
          ((elem φ ⟨rfl, rfl⟩ ρ).mp ((Formula.satisfies_mem_iff ρ .newest (.bound 1)).mpr hx))
      rw [sameX] at h
      exact h
    exact ⟨a.val, V₀, X.val, pack a X rankX r₀ limit ba closed witnessX⟩
  · let t : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain := Nat.rec a (fun _ x => e x)
    let P : Nat → (lr_model_l (ZFC.models_zf_l hZFC)).Domain := Nat.rec X (fun _ x => e x)
    have next (n : Nat) : t (n + 1) = e (t n) := rfl
    obtain ⟨ord, inc⟩ := sharp_lr_moved_ordinal_orbit_l (ZFC.models_zf_l hZFC) wf elem a oa fixed
    have stages (n : Nat) : V_d (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (t n) (P n) ∧ Lr_step_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) Φ (P n) (P n) := by
      induction n with
      | zero => exact ⟨rankX, witnessX⟩
      | succ n ih => exact sharp_lr_reflection_image_l hZFC elem ih.1 ih.2
    obtain ⟨b', ob', upper⟩ := nu_diagonal_orbit_bound_l hZFC measure.ultra hw wκ
      measure.complete d values (fun n => (t n).val) ord
      (fun n => (congrArg (fun x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain => x.val) (next n)).trans (same (t n)))
    obtain ⟨η, V, rank, limit, below, cofinal, closed⟩ :=
      sharp_lr_closed_rank_of_orbit_l (ZFC.models_zf_l hZFC) wf elem t ord next inc ob' upper
    let c : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨η, lr_ordinal_l (ZFC.models_zf_l hZFC) limit.1⟩
    have oc : (lr_model_l (ZFC.models_zf_l hZFC)).IsOrdinal c := (sharp_lr_reflection_ordinal_l hZFC c).mpr limit.1
    obtain ⟨Y, rY⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (lr_model_zf_l (ZFC.models_zf_l hZFC)) oc
    have compare := sharp_lr_reflection_compare_l hZFC rY rank
    have together {n m : Nat} (nm : n ≤ m) : (lr_model_l (ZFC.models_zf_l hZFC)).MemberSubset (P n) (P m) := by
      induction nm with
      | refl => exact fun _ h => h
      | @step m _ ih =>
        intro x hx
        exact ZF.v_mono_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (lr_model_zf_l (ZFC.models_zf_l hZFC)) (stages m).1 (stages (m + 1)).1
          ((v_ordinal_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (stages (m + 1)).1).transitive.memberSubset (inc m)) _ (ih _ hx)
    have sub (n : Nat) : (lr_model_l (ZFC.models_zf_l hZFC)).MemberSubset (P n) Y :=
      ZF.v_mono_l (kp_pair_l (ZF.modelsKP (lr_model_zf_l (ZFC.models_zf_l hZFC)))) (lr_model_zf_l (ZFC.models_zf_l hZFC)) (stages n).1 rY (oc.transitive.memberSubset (below n))
    have cover (x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (hx : (lr_model_l (ZFC.models_zf_l hZFC)).mem x Y) : ∃ n, (lr_model_l (ZFC.models_zf_l hZFC)).mem x (P n) := by
      obtain ⟨v, W, vη, rW, xW⟩ :=
        (ZF.v_limit_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank limit.2.2 x.val).mp ((compare x).mp hx)
      obtain ⟨n, vn⟩ := cofinal v vη
      obtain ⟨A, rA⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) (ord n)
      have xA := ZF.v_mono_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rW rA ((ord n).transitive.memberSubset vn) x.val xW
      exact ⟨n, (sharp_lr_reflection_compare_l hZFC (stages n).1 rA x).mpr xA⟩
    have params {n : Nat} (v : Fin n → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (inside : ∀ i, (lr_model_l (ZFC.models_zf_l hZFC)).mem (v i) Y) :
        ∃ m, ∀ i, (lr_model_l (ZFC.models_zf_l hZFC)).mem (v i) (P m) := by
      induction n with
      | zero => exact ⟨0, fun i => i.elim0⟩
      | succ n ih =>
        obtain ⟨j, hj⟩ := cover (v 0) (inside 0)
        obtain ⟨k, hk⟩ := ih (fun i => v i.succ) (fun i => inside i.succ)
        refine ⟨max j k, ?_⟩
        exact Fin.cases (motive := fun i => (lr_model_l (ZFC.models_zf_l hZFC)).mem (v i) (P (max j k)))
          (together (Nat.le_max_left j k) _ hj)
          (fun i => together (Nat.le_max_right j k) _ (hk i))
    have wit : Lr_step_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) Φ Y Y := by
      intro q hq ρ hρ ex
      obtain ⟨n, h⟩ := params ρ.bound hρ
      obtain ⟨x, hx, truth⟩ := (stages n).2 q hq ρ h ex
      exact ⟨x, sub n x hx, truth⟩
    exact ⟨η, V, Y.val, pack c Y rY rank limit
      (limit.1.transitive a.val (below 0) β ba)
      (fun x hx => (compare (e x)).mpr (closed x ((compare x).mp hx))) wit⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
