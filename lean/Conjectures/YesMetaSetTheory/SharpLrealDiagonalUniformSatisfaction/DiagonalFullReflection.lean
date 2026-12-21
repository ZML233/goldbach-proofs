import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalFiniteReflection.DiagonalReflectionCode
import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.FullRankReflection

/-! # 同一正规对角上的全公式反射秩窗

用原查询编码枚举存在见证的有限闭包。在背景序数中的严格上界以下取递增塔的
最小上界。极限层上的每一组有限参数进入同一阶段，见证也留在该阶段。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

private noncomputable def sharp_lr_full_witnesses_l (n : Nat) : Lr_family :=
  sharp_lr_query_witnesses_l ((List.range (n + 1)).filterMap HodCriticalQuery.decode)

private theorem sharp_lr_full_witness_hit_l {d : Nat} (ψ : UnarySchema d) :
    ∃ k, ∀ n, k ≤ n → (⟨d, ψ⟩ : Σ n, UnarySchema n) ∈ sharp_lr_full_witnesses_l n := by
  obtain ⟨indices, rfl⟩ : ∃ indices : List Nat, indices.length = d :=
    ⟨List.replicate d 0, by simp only [List.length_replicate]⟩
  let p : HodCriticalQuery := ⟨indices, .existsE ψ.code.erase, ψ.code.closed⟩
  refine ⟨p.encode, fun n hn => ?_⟩
  unfold sharp_lr_full_witnesses_l sharp_lr_query_witnesses_l
  refine List.mem_flatMap.mpr ⟨p, List.mem_filterMap.mpr
    ⟨p.encode, List.mem_range.mpr (Nat.lt_succ_of_le hn), HodCriticalQuery.decode_encode_l p⟩, ?_⟩
  change (⟨indices.length, ψ⟩ : Σ n, UnarySchema n) ∈
    (⟨indices.length, ⟨Definitional.ClosedFormula.of_open ψ.code.erase ψ.code.closed⟩⟩ ::
      lr_queries_l ψ.code.erase ψ.code.closed)
  rw [Definitional.ClosedFormula.of_open_erase]
  cases ψ
  exact List.mem_cons_self ..

private structure SharpLRReflectionStage_m (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (n : Nat) where
  index : M.Domain
  layer : M.Domain
  carrier : M.Domain
  rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) index layer
  belongs : Lr_d (ZFC.models_zf_l hZFC) carrier
  cut : ∀ x, M.mem x carrier ↔ M.mem x layer ∧ Lr_d (ZFC.models_zf_l hZFC) x
  closed : ∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, M.mem x.val carrier → M.mem (e x).val carrier
  witnesses : Lr_step_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (sharp_lr_full_witnesses_l n) ⟨carrier, belongs⟩ ⟨carrier, belongs⟩

/-- 对原对角闭合的真秩截段，包含指定高度并回拉全类中任意一元公式的见证。 -/
structure SharpLRDiagonalFullReflection_d (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain)
    (β η V Y : M.Domain) : Prop where
  rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) η V
  limit : M.IsLimitOrdinal η
  above : M.mem β η
  belongs : Lr_d (ZFC.models_zf_l hZFC) Y
  cut : ∀ x, M.mem x Y ↔ M.mem x V ∧ Lr_d (ZFC.models_zf_l hZFC) x
  closed : ∀ x : (lr_model_l (ZFC.models_zf_l hZFC)).Domain, M.mem x.val Y → M.mem (e x).val Y
  witnesses : ∀ {n} (ψ : UnarySchema n), Lr_bound_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) ψ ⟨Y, belongs⟩ ⟨Y, belongs⟩

/-- 每一段复用原正规对角的有限反射。宿主可数序数族有界时，塔的极限同时满足
    对角闭性和全部存在见证的回拉。 -/
theorem sharp_lr_diagonal_full_reflection_rank_l {ω κ U β : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (wf : WellFounded M.mem) (bounded : HodCountableOrdBound_d M)
    (d : M.Domain → M.Domain) (values : ∀ a, Nu_diagonal_value_d (ZFC.models_zf_l hZFC) measure.ultra a (d a))
    (e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain) (elem : Pe_d (M := (lr_model_l (ZFC.models_zf_l hZFC))) (N := (lr_model_l (ZFC.models_zf_l hZFC))) e)
    (same : ∀ x, (e x).val = d x.val) (oβ : M.IsOrdinal β) :
    ∃ η V Y, SharpLRDiagonalFullReflection_d hZFC e β η V Y := by
  have extend (n : Nat) (a : M.Domain) (oa : M.IsOrdinal a) :
      ∃ s : SharpLRReflectionStage_m hZFC e n, M.mem a s.index := by
    obtain ⟨η, V, Y, window⟩ := sharp_lr_diagonal_reflection_rank_l hZFC
      hw wκ measure wf d values e elem same oa (sharp_lr_full_witnesses_l n)
    exact ⟨⟨η, V, Y, window.rank, window.belongs, window.cut, window.closed, window.witnesses⟩,
      window.above⟩
  let stages : ∀ n, SharpLRReflectionStage_m hZFC e n :=
    Nat.rec (motive := fun n => SharpLRReflectionStage_m hZFC e n)
      (Classical.choose (extend 0 β oβ))
      (fun n s => Classical.choose (extend (n + 1) s.index (v_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) s.rank)))
  have first : M.mem β (stages 0).index := Classical.choose_spec (extend 0 β oβ)
  have adj (n : Nat) : M.mem (stages n).index (stages (n + 1)).index :=
    Classical.choose_spec (extend (n + 1) (stages n).index (v_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (stages n).rank))
  have ord (n : Nat) : M.IsOrdinal (stages n).index := v_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (stages n).rank
  obtain ⟨b, ob, upper⟩ := bounded (fun n => (stages n).index) ord
  obtain ⟨η, ⟨oη, below⟩, minimal⟩ :=
    SetTheory.WellFounded.min_exists_of_wf_l wf
      (fun a => M.IsOrdinal a ∧ ∀ n, M.mem (stages n).index a) ⟨b, ob, upper⟩
  have cofinal (a : M.Domain) (aη : M.mem a η) : ∃ n, M.mem a (stages n).index := by
    apply Classical.byContradiction
    intro absent
    have oa := oη.mem aη
    refine minimal a ⟨oa, fun n => ?_⟩ aη
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l hZFC)) (ord n) oa with eq | lt | gt
    · exact (absent ⟨n + 1, eq ▸ adj n⟩).elim
    · exact lt
    · exact (absent ⟨n, gt⟩).elim
  have above : M.mem β η := oη.transitive (stages 0).index (below 0) β first
  have limit : M.IsLimitOrdinal η := by
    refine ⟨oη, ⟨β, above⟩, fun a ha => ?_⟩
    obtain ⟨n, an⟩ := cofinal a ha
    exact ⟨(stages n).index, below n, an⟩
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) oη
  have ZR : (rc_model_l (ZFC.models_zf_l hZFC) (Lr_d (ZFC.models_zf_l hZFC)) (fun _ ho => lr_ordinal_l (ZFC.models_zf_l hZFC) ho)).Models ZF :=
    lr_model_zf_l (ZFC.models_zf_l hZFC)
  obtain ⟨Y, belongs, cut⟩ := rc_rank_cut_l (ZFC.models_zf_l hZFC)
    (fun _ ho => lr_ordinal_l (ZFC.models_zf_l hZFC) ho) (fun hx hy => lr_transitive_l (ZFC.models_zf_l hZFC) hx hy) ZR rank
  have castRank {a b A B : M.Domain} (rA : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) a A) (rB : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) b B)
      (ab : M.mem a b) : M.MemberSubset A B :=
    ZF.v_mono_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rA rB ((v_ordinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) rB).transitive.memberSubset ab)
  have inc {n m : Nat} (nm : n ≤ m) : M.MemberSubset (stages n).carrier (stages m).carrier := by
    induction nm with
    | refl => exact fun _ h => h
    | @step l _ ih =>
      intro x hx
      obtain ⟨xV, xR⟩ := ((stages l).cut x).mp (ih x hx)
      exact ((stages (l + 1)).cut x).mpr
        ⟨castRank (stages l).rank (stages (l + 1)).rank (adj l) x xV, xR⟩
  have sub (n : Nat) : M.MemberSubset (stages n).carrier Y := by
    intro x hx
    obtain ⟨xV, xR⟩ := ((stages n).cut x).mp hx
    exact (cut x).mpr ⟨castRank (stages n).rank rank (below n) x xV, xR⟩
  have cover (x : M.Domain) (hx : M.mem x Y) : ∃ n, M.mem x (stages n).carrier := by
    obtain ⟨xV, xR⟩ := (cut x).mp hx
    obtain ⟨a, A, aη, rA, xA⟩ := (ZF.v_limit_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) rank limit.2.2 x).mp xV
    obtain ⟨n, an⟩ := cofinal a aη
    exact ⟨n, ((stages n).cut x).mpr ⟨castRank rA (stages n).rank an x xA, xR⟩⟩
  have finite (n : Nat) : ∀ a : Fin n → M.Domain, (∀ i, M.mem (a i) Y) →
      ∃ m, ∀ i, M.mem (a i) (stages m).carrier := by
    induction n with
    | zero =>
      intro a _
      exact ⟨0, fun i => i.elim0⟩
    | succ n ih =>
      intro a inside
      obtain ⟨j, hj⟩ := cover (a 0) (inside 0)
      obtain ⟨k, hk⟩ := ih (fun i => a i.succ) (fun i => inside i.succ)
      refine ⟨max j k, ?_⟩
      exact Fin.cases (motive := fun i => M.mem (a i) (stages (max j k)).carrier)
        (inc (Nat.le_max_left j k) _ hj)
        (fun i => inc (Nat.le_max_right j k) _ (hk i))
  refine ⟨η, V, Y, rank, limit, above, belongs, cut, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := cover x.val hx
    exact sub n _ ((stages n).closed x hn)
  · intro n ψ ρ inside ex
    obtain ⟨j, hj⟩ := finite n (fun i => (ρ.bound i).val) inside
    obtain ⟨k, hk⟩ := sharp_lr_full_witness_hit_l ψ
    let m := max j k
    have member := hk m (Nat.le_max_right j k)
    have params (i : Fin n) : (lr_model_l (ZFC.models_zf_l hZFC)).mem (ρ.bound i) ⟨(stages m).carrier, (stages m).belongs⟩ :=
      inc (Nat.le_max_left j k) _ (hj i)
    obtain ⟨x, hx, truth⟩ := (stages m).witnesses ⟨n, ψ⟩ member ρ params ex
    exact ⟨x, sub m x.val hx, truth⟩

/-- 同一个秩截段的包含图满足原 Tarski–Vaught 判据。 -/
theorem SharpLRDiagonalFullReflection_d.elementary_l {e : (lr_model_l (ZFC.models_zf_l hZFC)).Domain → (lr_model_l (ZFC.models_zf_l hZFC)).Domain}
    {β η V Y : M.Domain} (window : SharpLRDiagonalFullReflection_d hZFC e β η V Y)
    (ne : Nonempty {x : M.Domain // M.mem x Y}) :
    Pe_d (M := rt_model_l Y ne) (N := (lr_model_l (ZFC.models_zf_l hZFC)))
      (fun x => ⟨x.val, ((window.cut x.val).mp x.property).2⟩) := by
  let L := rt_model_l Y ne
  let lift (x : L.Domain) : (lr_model_l (ZFC.models_zf_l hZFC)).Domain := ⟨x.val, ((window.cut x.val).mp x.property).2⟩
  let agrees (x : L.Domain) (y : (lr_model_l (ZFC.models_zf_l hZFC)).Domain) := x.val = y.val
  have total (x : L.Domain) : ∃ y, agrees x y := ⟨lift x, rfl⟩
  have mem {x y : L.Domain} {a b : (lr_model_l (ZFC.models_zf_l hZFC)).Domain} (xa : agrees x a) (yb : agrees y b) :
      L.mem x y ↔ (lr_model_l (ZFC.models_zf_l hZFC)).mem a b := by
    change M.mem x.val y.val ↔ M.mem a.val b.val
    change x.val = a.val at xa
    change y.val = b.val at yb
    rw [xa, yb]
  have witness {n} (ψ : UnarySchema n) (ξ : Env L n) (τ : Env (lr_model_l (ZFC.models_zf_l hZFC)) n)
      (same : ∀ i, agrees (ξ.bound i) (τ.bound i)) (ex : ∃ y, ψ.denote τ y) :
      ∃ x y, agrees x y ∧ ψ.denote τ y := by
    have inside (i : Fin n) : (lr_model_l (ZFC.models_zf_l hZFC)).mem (τ.bound i) ⟨Y, window.belongs⟩ := by
      have eq : (ξ.bound i).val = (τ.bound i).val := same i
      change M.mem (τ.bound i).val Y
      rw [← eq]
      exact (ξ.bound i).property
    obtain ⟨y, hy, truth⟩ := window.witnesses ψ τ inside ex
    exact ⟨⟨y.val, hy⟩, y, rfl, truth⟩
  intro n φ closed ρ
  exact pc_tarski_l agrees total mem witness φ closed ρ (image_env_l (N := (lr_model_l (ZFC.models_zf_l hZFC))) lift ρ) (fun _ => rfl)

end YesMetaZFC.SetTheory.InnerModel.Relative
