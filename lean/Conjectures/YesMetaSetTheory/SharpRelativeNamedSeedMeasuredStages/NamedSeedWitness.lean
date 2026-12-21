import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedMeasuredStages.NamedFlatTerms
import YesMetaZFC.SetTheory.InnerModel.Relative.SingletonOrdinal

/-! # 任意传递种子的有限名字与原项见证 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u

private theoremₛ named_seed_sequence_l {N : Structure.{u}} (z : N.Models ZF)
    {P : N.Domain → Prop} {m : Nat} {S s : N.Domain} (v : Fin m → N.Domain)
    (seed : P S) (names : ∀ i, P (v i)) (inSeed : ∀ i, N.mem (v i) S)
    (seq : Wt_seq_d (kp_pair_l (ZF.modelsKP z)) v s) : SharpDefinableFrom_d P s := by
  let k := ZF.modelsKP z
  let J := kp_pair_l k
  let ρ : Env N (m+1) := ⟨Fin.cases S v, fun _ => s⟩
  let body (d : Nat) (p : Fin (m+2) → Term d) (w : Fin (m+1) → Term d) : Formula 1 d :=
    .conj (num0_m m (w 0)) (.conj (Formula.isFunctionFromTo kpair_convention_l (p 0) (w 0) (p 1))
      (st_conj_m fun i => .conj (num0_m i.val (w i.succ))
        (rd_entry0_m (w i.succ) (p i.succ.succ) (p 0))))
  have closed : (st_bind_m (m+1) body).FreeClosed := by
    apply st_bind_closed_l
    intro d p w hp hw
    exact ⟨num0_closed_l m (w 0) (hw 0),
      Formula.isFunctionFromTo_freeClosed _ _ _ _ (hp 0) (hw 0) (hp 1),
      st_conj_closed_l _ (fun i =>
        ⟨num0_closed_l _ _ (hw i.succ), rd_entry0_m_freeClosed _ _ _ (hw i.succ) (hp i.succ.succ) (hp 0)⟩)⟩
  let φ : UnarySchema (m+1) := { code := closedₛ[closed] st_bind_m (m+1) body }
  refine ⟨m+1, ρ.bound, φ, Fin.cases seed names, fun y => ?_⟩
  have read : Formula.satisfies (ρ.push y) (st_bind_m (m+1) body) ↔
      ∃ w : Fin (m+1) → N.Domain, Num_d m (w 0) ∧ N.IsSetFunctionFromTo J y (w 0) S ∧
        ∀ i : Fin m, Num_d i.val (w i.succ) ∧ Rd_entry_d (w i.succ) (v i) y := by
    apply st_bind_sat_l
    intro d η p w hp _
    have out : (p 0).eval η = y := hp 0
    have seedSlot : (p 1).eval η = S := hp 1
    have args (i : Fin m) : (p i.succ.succ).eval η = v i := hp i.succ.succ
    change Formula.satisfies η (.conj _ (.conj _ _)) ↔ _
    rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
    refine and_congr (num0_sat_l z.1 m η (w 0)) (and_congr ?_ ?_)
    · exact (Formula.satisfies_isFunctionFromTo_iff J z.1 η (p 0) (w 0) (p 1)).trans
        (by rw [out, seedSlot])
    · refine (st_conj_sat_l η _).trans (forall_congr' fun i => ?_)
      change Formula.satisfies η (.conj _ _) ↔ _
      rw [Formula.satisfies_conj_iff]
      exact and_congr (num0_sat_l z.1 i.val η (w i.succ))
        ((rd_entry0_sat_l z.1 η (w i.succ) (p i.succ.succ) (p 0)).trans (by rw [args, out]))
  refine (UnarySchema.read_open _ closed ρ y).trans (read.trans ⟨?_, ?_⟩)
  · rintro ⟨w, len, fn, rows⟩
    have target : Wt_seq_d J v y := by
      refine ⟨fn.1.1, fun i x => ⟨?_, ?_⟩⟩
      · intro ix
        obtain ⟨j, hj⟩ := (wt_num_members_l z.1 len i).mp (fn.input_mem_of_pairMember ix)
        have equal := num_unique_l z.1 (rows j).1 hj
        exact ⟨j, hj, fn.1.2 i (v j) x (equal ▸ (rows j).2) ix⟩
      · rintro ⟨j, hj, rfl⟩
        exact num_unique_l z.1 (rows j).1 hj ▸ (rows j).2
    exact Wt_seq_d.unique_l J z.1 target seq
  · intro equal
    subst y
    obtain ⟨l, hl⟩ := num_exists_l k m
    obtain ⟨index, code⟩ := wt_collect_l (fun i : Fin m => num_exists_l k i.val)
    let w : Fin (m+1) → N.Domain := Fin.cases l index
    refine ⟨w, ?_, ?_, fun i => ?_⟩
    · simpa only [w, Fin.cases_zero] using hl
    · simpa only [w, Fin.cases_zero] using seq.function_l J k hl inSeed
    · simpa only [w, Fin.cases_succ] using
        (show Num_d i.val (index i) ∧ Rd_entry_d (index i) (v i) s from
          ⟨code i, (seq.entries (index i) (v i)).mpr ⟨i, code i, rfl⟩⟩)

/-- 固定一个已经出现的种子列。其序数定义码的最小值提供真实见证，
    而配对参数由原种子与这条序列的有限名字唯一确定。 -/
private theoremₛ named_seed_definable_witness_l {N : Structure.{u}} (z : N.Models ZF)
    {P : N.Domain → Prop} {ω S : N.Domain} (hw : N.IsOmega ω) (standard : Omega_std_d ω)
    (seed : P S) (members : ∀ x, N.mem x S → P x) (cover : ∀ x, Op_d S x)
    {n : Nat} (φ : UnarySchema n) (ρ : Env N n)
    (given : ∀ i, SharpDefinableFrom_d P (ρ.bound i)) (yes : ∃ x, φ.denote ρ x) :
    ∃ x, φ.denote ρ x ∧ SharpDefinableFrom_d P x := by
  let k := ZF.modelsKP z
  let J := kp_pair_l k
  obtain ⟨a, ha⟩ := yes
  obtain_dep ⟨len, s, p, hwLen, fn, pair, od⟩ := (op_statement_l z hw).mp (cover a)
  obtain ⟨m, hm⟩ := standard len hwLen
  obtain_dep ⟨v, seq, inSeed⟩ := wt_seq_decode_l J k hm fn
  have sDef := named_seed_sequence_l z v seed (fun i => members _ (inSeed i)) inSeed seq
  let pairSchema : UnarySchema 2 := { code := closedₛ kpair0_m .newest (.bound 1) (.bound 2) }
  let τ : Env N 2 := ⟨Fin.cases S (fun _ => s), ρ.free⟩
  have uniquelyPair y : pairSchema.denote τ y ↔ y = p :=
    (UnarySchema.read_open _ _ τ y).trans ((kpair0_sat_l z.1 (τ.push y) .newest (.bound 1) (.bound 2)).trans
      ⟨fun h => kpair_unique_l N z.1 h pair, fun e => e.symm ▸ pair⟩)
  have pDef : SharpDefinableFrom_d P p :=
    sharp_definable_comp_l pairSchema τ p (Fin.cases (sharp_seed_definable_l z.1 seed) (fun _ => sDef)) uniquelyPair
  obtain ⟨x, hx, pick⟩ := ja_ob_pick_l z (B := p) φ ρ ⟨a, od, ha⟩
  let args (i : Fin n) : Term (n+1+1) := .bound i.succ.succ
  let ψ : UnarySchema (n+1) := {
    code := closedₛ[ja_ob_pick_m_freeClosed φ args _ _ (fun _ => rfl) rfl rfl]
      ja_ob_pick_m φ args (.bound 1) .newest }
  have unique y : ψ.denote (ρ.push p) y ↔ y = x :=
    (UnarySchema.read_open _ _ (ρ.push p) y).trans
      ((ja_ob_pick_sat_l J φ z.1 ((ρ.push p).push y) args (.bound 1) .newest).trans (pick y))
  exact ⟨x, hx, sharp_definable_comp_l ψ (ρ.push p) x (Fin.cases pDef given) unique⟩

variable {M : Structure.{u}}

/-- 同一评价层的存在公式得到原平坦取值图中的见证。传递种子及其成员
    所用的名字仍是原图允许的生成元。 -/
theoremₛ sharp_seed_flat_witness_l (Z : M.Models ZF) {ω c X R u₀ V C T P D f S β : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ωX : M.mem ω X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (flat : Et_flat_d (kp_pair_l (ZF.modelsKP Z)) ω c X u₀ V C T P D f)
    (point : M.mem u₀ V) (names : ∀ x, x = S ∨ M.mem x S → M.mem x V)
    (ord : M.IsOrdinal β) (cut : ∀ a, M.mem a β ↔ M.mem a X ∧ M.IsOrdinal a)
    (level : Ja_value_d S β X) {n : Nat} (φ : UnarySchema n) (ρ : Env (rt_model_l X nx) n)
    (values : ∀ i, ∃ t, Rd_entry_d t (ρ.bound i).val f) (yes : ∃ x, φ.denote ρ x) :
    ∃ x, φ.denote ρ x ∧ ∃ t, Rd_entry_d t x.val f := by
  let N := rt_model_l X nx
  let S₀ : N.Domain := ⟨S, flat.subset S (names S (Or.inl rfl))⟩
  let w : N.Domain := ⟨ω, ωX⟩
  let P₀ (x : N.Domain) := M.mem x.val V
  have omega := rt_omega_l tr nx Z.1 w hw
  have standard₀ : Omega_std_d w := by
    intro i hi
    obtain ⟨m, hm⟩ := standard i.val hi
    obtain ⟨j, hj⟩ := num_exists_l (ZF.modelsKP native) m
    let η : Env N 1 := ⟨fun _ => j, fun _ => j⟩
    have hj₀ : Num_d m j.val :=
      (num0_sat_l Z.1 m (image_env_l (M := N) (N := M) Subtype.val η) .newest).mp
        ((rt_model_delta_l tr nx (num0_delta_l m (.newest : Term 1)) η).mp
          ((num0_sat_l native.1 m η .newest).mpr hj))
    have same : j = i := Subtype.ext (num_unique_l Z.1 hj₀ hm)
    exact ⟨m, same ▸ hj⟩
  have all := (ja_level_class_l Z tr nx native S₀ ord cut level).2
  have cover (x : N.Domain) : Op_d S₀ x := by
    obtain ⟨a, Y, ⟨oa, lev⟩, ax⟩ := (all x).mp x.property
    exact ja_op_l native oa (oa_parameter_l native true S₀)
      (fun _ hx => op_member_l native hx) lev x ax
  have read x := Et_flat_d.named_range_l Z flat hw standard source tr point (nx := nx) x
  obtain ⟨x, hx, xDef⟩ := named_seed_definable_witness_l native (P := P₀) (S := S₀) omega standard₀
    (names S (Or.inl rfl)) (fun y hy => names y.val (Or.inr hy)) cover φ ρ
    (fun i => (read (ρ.bound i)).mp (values i)) yes
  exact ⟨x, hx, (read x).mpr xDef⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
