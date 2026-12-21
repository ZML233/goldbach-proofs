import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.ClassReflection
import YesMetaZFC.Model.SetTheory.ProjectTarski
import YesMetaZFC.Logic.FirstOrder.NatPairing
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.NatPacketRoundtrip
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.AxiomEncode

/-! # 可数反射塔的极限 HOD 秩截段

对外部可数的序数序列给定背景序数上界。逐步反射增大的有限公式族，
用塔的最小严格上界构造集合截段，再逐存在公式回拉见证。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
open Logic.FirstOrder.FormalSystem.ProofT
open Logic.FirstOrder.FormalSystem.ProofT.ZFC
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对任意宿主可数背景序数序列，其成员有一个共同的背景序数严格上界。 -/
noncomputable def HodCountableOrdBound_d (M : Structure.{u}) : Prop :=
  ∀ a : Nat → M.Domain, (∀ n, M.IsOrdinal (a n)) →
    ∃ δ, M.IsOrdinal δ ∧ ∀ n, M.mem (a n) δ

private noncomputable def hod_reflection_decode_at_l (d code : Nat) : Option Lr_formula := by
  classical
  exact do
    let t ← NatPacket.decode code
    let φ ← ProjectDecode.formula d t
    if h : φ.FreeClosed then some ⟨d, φ, h⟩ else none

private noncomputable def hod_reflection_decode_l (n : Nat) : Option Lr_formula :=
  hod_reflection_decode_at_l (Logic.FirstOrder.NatPairing.first n) (Logic.FirstOrder.NatPairing.second n)

private noncomputable def hod_reflection_prefix_l (n : Nat) : List Lr_formula :=
  (List.range (n + 1)).filterMap hod_reflection_decode_l

private theorem hod_reflection_formula_hit_l (q : Lr_formula) :
    ∃ k, ∀ n, k ≤ n → q ∈ hod_reflection_prefix_l n := by
  let k := Logic.FirstOrder.NatPairing.pair q.1 (NatPacket.encode (ProjectEncode.formula q.2.val))
  have decoded : hod_reflection_decode_l k = some q := by
    rcases q with ⟨d, φ, closed⟩
    let raw := ProjectEncode.formula φ
    change hod_reflection_decode_l (Logic.FirstOrder.NatPairing.pair d (NatPacket.encode raw)) = _
    rw [hod_reflection_decode_l, Logic.FirstOrder.NatPairing.first_pair, Logic.FirstOrder.NatPairing.second_pair]
    unfold hod_reflection_decode_at_l
    rw [NatPacket.decode_encode]
    change ((ProjectDecode.formula d raw).bind fun p =>
      if h : p.FreeClosed then some (⟨d, p, h⟩ : Lr_formula) else none) = _
    rw [show ProjectDecode.formula d raw = some φ from ProjectEncode.formula_roundtrip φ closed]
    change (if h : φ.FreeClosed then some (⟨d, φ, h⟩ : Lr_formula) else none) = _
    simp [closed]
  exact ⟨k, fun n kn => List.mem_filterMap.mpr
    ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le kn), decoded⟩⟩

private structure HodReflectionStage_m (Φ : List Lr_formula) where
  index : M.Domain
  layer : M.Domain
  carrier : M.Domain
  rank : V_d (kp_pair_l (ZF.modelsKP Z)) index layer
  cut : ∀ x, M.mem x carrier ↔ M.mem x layer ∧ Hod_d x
  reflect : ∀ (ne : Nonempty {x : M.Domain // M.mem x carrier}) (q : Lr_formula), q ∈ Φ →
    ∀ ρ : Env (rt_model_l carrier ne) q.1,
      Formula.satisfies ρ q.2.val ↔
        Formula.satisfies (image_env_l (N := (hod_model_l Z)) (fun x : (rt_model_l carrier ne).Domain =>
          ⟨x.val, ((cut x.val).mp x.property).2⟩) ρ) q.2.val

/-- 外部良基性在已有上界以下给出最小严格上界。递增性使原序列在该上界内共尾。 -/
private theorem hod_reflection_sup_l (k : M.Models KP) (wf : WellFounded M.mem)
    {a : Nat → M.Domain} (ord : ∀ n, M.IsOrdinal (a n))
    (step : ∀ n, M.mem (a n) (a (n + 1))) {b : M.Domain}
    (ob : M.IsOrdinal b) (upper : ∀ n, M.mem (a n) b) :
    ∃ δ, M.IsOrdinal δ ∧ (∀ n, M.mem (a n) δ) ∧
      ∀ c, M.mem c δ → ∃ n, M.mem c (a n) := by
  classical
  have descend (d : M.Domain) : M.IsOrdinal d → (∀ n, M.mem (a n) d) →
      ∃ δ, M.IsOrdinal δ ∧ (∀ n, M.mem (a n) δ) ∧
        ∀ c, M.mem c δ → ∃ n, M.mem c (a n) := by
    induction d using wf.induction with
    | h d ih =>
      intro od bound
      by_cases lower : ∃ c, M.mem c d ∧ ∀ n, M.mem (a n) c
      · obtain ⟨c, cd, below⟩ := lower
        exact ih c cd (od.mem cd) below
      · refine ⟨d, od, bound, fun c cd => ?_⟩
        apply Classical.byContradiction
        intro absent
        apply lower
        refine ⟨c, cd, fun n => ?_⟩
        rcases KP.ordinal_trichotomy_l k (ord n) (od.mem cd) with eq | lt | gt
        · exact (absent ⟨n + 1, eq ▸ step n⟩).elim
        · exact lt
        · exact (absent ⟨n, gt⟩).elim
  exact descend b ob upper

/-- 外部可数序数序列有界时，任意给定序数以上都有对全 HOD 初等的实际秩截段。 -/
theorem hod_full_rank_reflection_l (wf : WellFounded M.mem)
    (bounded : HodCountableOrdBound_d M) {β : M.Domain} (oβ : M.IsOrdinal β) :
    ∃ δ V X, V_d (kp_pair_l (ZF.modelsKP Z)) δ V ∧ M.IsLimitOrdinal δ ∧ M.mem β δ ∧ Hod_d X ∧
      ∃ ne : Nonempty {x : M.Domain // M.mem x X},
        ∃ cut : ∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x,
          Pe_d (M := rt_model_l X ne) (N := (hod_model_l Z))
            (fun x => ⟨x.val, ((cut x.val).mp x.property).2⟩) := by
  have extend (n : Nat) (a : M.Domain) (oa : M.IsOrdinal a) :
      ∃ s : HodReflectionStage_m Z (hod_reflection_prefix_l n), M.mem a s.index := by
    obtain ⟨δ, V, X, rank, _, above, _, cut, reflect⟩ :=
      hod_finite_rank_reflection_l Z wf oa (hod_reflection_prefix_l n)
    exact ⟨⟨δ, V, X, rank, cut, reflect⟩, above⟩
  let stages : ∀ n, HodReflectionStage_m Z (hod_reflection_prefix_l n) :=
    Nat.rec (motive := fun n => HodReflectionStage_m Z (hod_reflection_prefix_l n))
      (Classical.choose (extend 0 β oβ))
      (fun n s => Classical.choose (extend (n + 1) s.index (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) s.rank)))
  have first : M.mem β (stages 0).index := Classical.choose_spec (extend 0 β oβ)
  have adj (n : Nat) : M.mem (stages n).index (stages (n + 1)).index :=
    Classical.choose_spec (extend (n + 1) (stages n).index (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) (stages n).rank))
  have ord (n : Nat) : M.IsOrdinal (stages n).index := v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) (stages n).rank
  obtain ⟨b, ob, upper⟩ := bounded (fun n => (stages n).index) ord
  obtain ⟨δ, oδ, below, cofinal⟩ := hod_reflection_sup_l (ZF.modelsKP Z) wf ord adj ob upper
  have above : M.mem β δ := oδ.transitive (stages 0).index (below 0) β first
  have limit : M.IsLimitOrdinal δ := by
    refine ⟨oδ, ⟨β, above⟩, fun a ha => ?_⟩
    obtain ⟨n, an⟩ := cofinal a ha
    exact ⟨(stages n).index, below n, an⟩
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z oδ
  obtain ⟨z, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have oz : M.IsOrdinal z := Structure.IsOrdinal.of_no_members empty
  obtain ⟨X, hX, read⟩ := ha_cut_l Z false z rank
  have cut (x : M.Domain) : M.mem x X ↔ M.mem x V ∧ Hod_d x :=
    (read x).trans (and_congr Iff.rfl (hb_ordinal_parameter_l Z oz))
  have castRank {a b A B : M.Domain} (rA : V_d (kp_pair_l (ZF.modelsKP Z)) a A) (rB : V_d (kp_pair_l (ZF.modelsKP Z)) b B)
      (ab : M.mem a b) : M.MemberSubset A B :=
    ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z rA rB ((v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rB).transitive.memberSubset ab)
  have inc {n m : Nat} (nm : n ≤ m) : M.MemberSubset (stages n).carrier (stages m).carrier := by
    induction nm with
    | refl => exact fun _ h => h
    | @step l _ ih =>
      intro x hx
      obtain ⟨xV, xH⟩ := ((stages l).cut x).mp (ih x hx)
      exact ((stages (l + 1)).cut x).mpr
        ⟨castRank (stages l).rank (stages (l + 1)).rank (adj l) x xV, xH⟩
  have sub (n : Nat) : M.MemberSubset (stages n).carrier X := by
    intro x hx
    obtain ⟨xV, xH⟩ := ((stages n).cut x).mp hx
    exact (cut x).mpr ⟨castRank (stages n).rank rank (below n) x xV, xH⟩
  have cover (x : M.Domain) (hx : M.mem x X) : ∃ n, M.mem x (stages n).carrier := by
    obtain ⟨xV, xH⟩ := (cut x).mp hx
    obtain ⟨a, A, aδ, rA, xA⟩ := (ZF.v_limit_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank limit.2.2 x).mp xV
    obtain ⟨n, an⟩ := cofinal a aδ
    exact ⟨n, ((stages n).cut x).mpr ⟨castRank rA (stages n).rank an x xA, xH⟩⟩
  have βH : Hod_d β := hod_ordinal_l Z oβ
  have β0 : M.mem β (stages 0).carrier :=
    ((stages 0).cut β).mpr ⟨ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP Z)) Z (stages 0).rank first, βH⟩
  let ne : Nonempty {x : M.Domain // M.mem x X} := ⟨⟨β, sub 0 β β0⟩⟩
  let L := rt_model_l X ne
  let e (x : L.Domain) : ((hod_model_l Z)).Domain := ⟨x.val, ((cut x.val).mp x.property).2⟩
  let agrees (x : L.Domain) (y : ((hod_model_l Z)).Domain) := x.val = y.val
  have total (x : L.Domain) : ∃ y, agrees x y := ⟨e x, rfl⟩
  have mem {x y : L.Domain} {a b : ((hod_model_l Z)).Domain} (xa : agrees x a) (yb : agrees y b) :
      L.mem x y ↔ ((hod_model_l Z)).mem a b := by
    change M.mem x.val y.val ↔ M.mem a.val b.val
    change x.val = a.val at xa
    change y.val = b.val at yb
    rw [xa, yb]
  have finite (n : Nat) : ∀ a : Fin n → L.Domain,
      ∃ m, ∀ i, M.mem (a i).val (stages m).carrier := by
    induction n with
    | zero =>
      intro a
      exact ⟨0, fun i => i.elim0⟩
    | succ n ih =>
      intro a
      obtain ⟨j, hj⟩ := cover (a 0).val (a 0).property
      obtain ⟨k, hk⟩ := ih (fun i => a i.succ)
      exact ⟨max j k, Fin.cases (inc (Nat.le_max_left j k) _ hj)
        (fun i => inc (Nat.le_max_right j k) _ (hk i))⟩
  have witness {n} (ψ : UnarySchema n) (ξ : Env L n) (η : Env ((hod_model_l Z)) n)
      (same : ∀ i, agrees (ξ.bound i) (η.bound i)) (ex : ∃ y, ψ.denote η y) :
      ∃ x y, agrees x y ∧ ψ.denote η y := by
    let φ := ψ.code.erase
    let χ : Formula 1 n := .existsE φ
    have hχ : χ.FreeClosed := ψ.code.closed
    let q : Lr_formula := ⟨n, χ, hχ⟩
    let p : Lr_formula := ⟨n + 1, φ, ψ.code.closed⟩
    obtain ⟨j, hj⟩ := finite n ξ.bound
    obtain ⟨k, hk⟩ := hod_reflection_formula_hit_l q
    obtain ⟨l, hl⟩ := hod_reflection_formula_hit_l p
    let m := max j (max k l)
    have qm : q ∈ hod_reflection_prefix_l m :=
      hk m (Nat.le_trans (Nat.le_max_left k l) (Nat.le_max_right j (max k l)))
    have pm : p ∈ hod_reflection_prefix_l m :=
      hl m (Nat.le_trans (Nat.le_max_right k l) (Nat.le_max_right j (max k l)))
    have βm := inc (Nat.zero_le m) β β0
    let nm : Nonempty {x : M.Domain // M.mem x (stages m).carrier} := ⟨⟨β, βm⟩⟩
    let S := rt_model_l (stages m).carrier nm
    let i (x : S.Domain) : ((hod_model_l Z)).Domain := ⟨x.val, (((stages m).cut x.val).mp x.property).2⟩
    let σ : Env S n := ⟨fun v => ⟨(ξ.bound v).val, inc (Nat.le_max_left j (max k l)) _ (hj v)⟩,
      fun _ => ⟨β, βm⟩⟩
    let τ : Env ((hod_model_l Z)) n := image_env_l (N := (hod_model_l Z)) i σ
    have sameParam (v : Fin n) : τ.bound v = η.bound v := Subtype.ext (same v)
    have truth : Formula.satisfies η χ := (Formula.satisfies_exists_iff η φ).mpr
      (ex.imp fun y => (UnarySchema.denote_iff ψ η y).mp)
    have localTruth : Formula.satisfies σ χ := ((stages m).reflect nm q qm σ).mpr
      ((lr_env_congr_l χ hχ τ η sameParam).mpr truth)
    obtain ⟨y, hy⟩ := (Formula.satisfies_exists_iff σ φ).mp localTruth
    have lifted := ((stages m).reflect nm p pm (σ.push y)).mp hy
    have coords (v : Fin (n + 1)) :
        (image_env_l (N := (hod_model_l Z)) i (σ.push y)).bound v = (η.push (i y)).bound v :=
      Fin.cases rfl sameParam v
    have satisfies := (lr_env_congr_l φ ψ.code.closed
      (image_env_l (N := (hod_model_l Z)) i (σ.push y)) (η.push (i y)) coords).mp lifted
    exact ⟨⟨y.val, sub m y.val y.property⟩, i y, rfl, (UnarySchema.denote_iff ψ η (i y)).mpr satisfies⟩
  refine ⟨δ, V, X, rank, limit, above, (hb_ordinal_parameter_l Z oz).mp hX, ne, cut, ?_⟩
  intro n φ closed ρ
  exact pc_tarski_l agrees total mem witness φ closed ρ (image_env_l (N := (hod_model_l Z)) e ρ) (fun _ => rfl)

end YesMetaZFC.SetTheory.InnerModel
