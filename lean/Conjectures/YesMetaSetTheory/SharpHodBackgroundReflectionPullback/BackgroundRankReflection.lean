import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.FullRankReflection
import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.CriticalCode
import YesMetaZFC.SetTheory.WellFounded.Basic

/-! # 背景 ZF 的全公式秩反射

固定一个对象，以实际有限反射构造递增秩塔。宿主序数有界性将塔限制在同一背景序数下。
塔的极限秩段包含指定对象，并对背景 ZF 的全部纯隶属公式反射。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def background_reflection_prefix_l (n : Nat) : List Lr_formula :=
  (List.range (n + 1)).filterMap fun k =>
    (HodCriticalQuery.decode k).map fun q => ⟨q.indices.length, q.formula, q.closed⟩

private theorem background_reflection_formula_hit_l (q : Lr_formula) :
    ∃ k, ∀ n, k ≤ n → q ∈ background_reflection_prefix_l n := by
  rcases q with ⟨d, φ, closed⟩
  obtain ⟨indices, rfl⟩ : ∃ indices : List Nat, indices.length = d :=
    ⟨List.replicate d 0, by simp only [List.length_replicate]⟩
  let p : HodCriticalQuery := ⟨indices, φ, closed⟩
  refine ⟨p.encode, fun n hn => List.mem_filterMap.mpr
    ⟨p.encode, List.mem_range.mpr (Nat.lt_succ_of_le hn), ?_⟩⟩
  change (HodCriticalQuery.decode p.encode).map
    (fun q => (⟨q.indices.length, q.formula, q.closed⟩ : Lr_formula)) =
      some (⟨indices.length, φ, closed⟩ : Lr_formula)
  rw [HodCriticalQuery.decode_encode_l, Option.map_some]

private theorem background_reflection_sup_l (k : M.Models KP) (wf : WellFounded M.mem)
    {a : Nat → M.Domain} (ord : ∀ n, M.IsOrdinal (a n))
    (step : ∀ n, M.mem (a n) (a (n + 1))) {b : M.Domain}
    (ob : M.IsOrdinal b) (upper : ∀ n, M.mem (a n) b) :
    ∃ δ, M.IsOrdinal δ ∧ (∀ n, M.mem (a n) δ) ∧
      ∀ c, M.mem c δ → ∃ n, M.mem c (a n) := by
  obtain ⟨δ, ⟨oδ, below⟩, minimal⟩ := SetTheory.WellFounded.min_exists_of_wf_l wf
    (fun d => M.IsOrdinal d ∧ ∀ n, M.mem (a n) d) ⟨b, ob, upper⟩
  refine ⟨δ, oδ, below, fun c cd => ?_⟩
  apply Classical.byContradiction
  intro absent
  have oc := oδ.mem cd
  refine minimal c ⟨oc, fun n => ?_⟩ cd
  rcases KP.ordinal_trichotomy_l k (ord n) oc with eq | lt | gt
  · exact (absent ⟨n + 1, eq ▸ step n⟩).elim
  · exact lt
  · exact (absent ⟨n, gt⟩).elim

private structure BackgroundReflectionStage_m (Φ : List Lr_formula) where
  index : M.Domain
  carrier : M.Domain
  rank : V_d (kp_pair_l (ZF.modelsKP Z)) index carrier
  reflect : ∀ q ∈ Φ, Lr_reflect_d q.2.val carrier

private theorem background_reflection_witness_l {W : M.Domain} (trans : M.TransitiveSet W)
    (ne : Nonempty {x : M.Domain // M.mem x W}) {n : Nat} (ψ : UnarySchema n)
    (ρ : Env M n) (inside : ∀ i, M.mem (ρ.bound i) W)
    (outer : Lr_reflect_d (.existsE ψ.code.erase) W) (inner : Lr_reflect_d ψ.code.erase W)
    (ex : ∃ y, ψ.denote ρ y) : ∃ y, M.mem y W ∧ ψ.denote ρ y := by
  let η : Env (rt_model_l W ne) n :=
    ⟨fun i => ⟨ρ.bound i, inside i⟩, fun _ => Classical.choice ne⟩
  let φ : Formula 1 (n + 1) := ψ.code.erase
  let χ : Formula 1 n := .existsE φ
  have hχ : χ.FreeClosed := ψ.code.closed
  have truth : Formula.satisfies ρ χ := (Formula.satisfies_exists_iff ρ φ).mpr
    (ex.imp fun y => (UnarySchema.denote_iff ψ ρ y).mp)
  have localχ : Formula.satisfies η χ := (sc_relative_sat_l trans ne χ hχ η
    (ρ.push W) .newest (fun i => .bound i.succ) rfl (fun _ => rfl)).mp
    ((outer ρ inside).mp truth)
  obtain ⟨y, hy⟩ := (Formula.satisfies_exists_iff η φ).mp localχ
  have inside' (i : Fin (n + 1)) : M.mem ((ρ.push y.val).bound i) W :=
    Fin.cases y.property inside i
  have relφ : Formula.satisfies ((ρ.push y.val).push W)
      (lr_rel_m φ .newest (fun i => .bound i.succ)) ↔ Formula.satisfies (η.push y) φ :=
    sc_relative_sat_l trans ne φ ψ.code.closed (η.push y) ((ρ.push y.val).push W)
      .newest (fun i => .bound i.succ) rfl (Fin.cases rfl (fun _ => rfl))
  have ambientφ : Formula.satisfies (ρ.push y.val) φ :=
    (inner (ρ.push y.val) inside').mpr (relφ.mpr hy)
  exact ⟨y.val, y.property, (UnarySchema.denote_iff ψ ρ y.val).mpr ambientφ⟩

private theorem background_rank_mono_l {a b A B : M.Domain}
    (rA : V_d (kp_pair_l (ZF.modelsKP Z)) a A) (rB : V_d (kp_pair_l (ZF.modelsKP Z)) b B) (ab : M.mem a b) :
    M.MemberSubset A B :=
  ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z rA rB ((v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rB).transitive.memberSubset ab)

private theorem background_tower_elementary_l
    (stage : ∀ n, BackgroundReflectionStage_m Z (background_reflection_prefix_l n))
    (inc : ∀ {n m : Nat}, n ≤ m → M.MemberSubset (stage n).carrier (stage m).carrier)
    {W g : M.Domain} (start : M.mem g (stage 0).carrier)
    (sub : ∀ n, M.MemberSubset (stage n).carrier W)
    (cover : ∀ x, M.mem x W → ∃ n, M.mem x (stage n).carrier) :
    ∃ ne : Nonempty {x : M.Domain // M.mem x W},
      Pe_d (M := rt_model_l W ne) (N := M) Subtype.val := by
  let ne : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨g, sub 0 g start⟩⟩
  let L := rt_model_l W ne
  let agrees (x : L.Domain) (y : M.Domain) : Prop := x.val = y
  have total (x : L.Domain) : ∃ y, agrees x y := ⟨x.val, rfl⟩
  have mem {x y : L.Domain} {a b : M.Domain} (xa : agrees x a) (yb : agrees y b) :
      L.mem x y ↔ M.mem a b := by
    change M.mem x.val y.val ↔ M.mem a b
    change x.val = a at xa
    change y.val = b at yb
    rw [xa, yb]
  have finite (n : Nat) : ∀ a : Fin n → L.Domain,
      ∃ m, ∀ i, M.mem (a i).val (stage m).carrier := by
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
  have witness {n} (ψ : UnarySchema n) (ξ : Env L n) (η : Env M n)
      (same : ∀ i, agrees (ξ.bound i) (η.bound i)) (ex : ∃ y, ψ.denote η y) :
      ∃ x y, agrees x y ∧ ψ.denote η y := by
    let q : Lr_formula := ⟨n, .existsE ψ.code.erase, ψ.code.closed⟩
    let p : Lr_formula := ⟨n + 1, ψ.code.erase, ψ.code.closed⟩
    obtain ⟨j, hj⟩ := finite n ξ.bound
    obtain ⟨k, hk⟩ := background_reflection_formula_hit_l q
    obtain ⟨l, hl⟩ := background_reflection_formula_hit_l p
    let m := max j (max k l)
    have qm : q ∈ background_reflection_prefix_l m :=
      hk m (Nat.le_trans (Nat.le_max_left k l) (Nat.le_max_right j (max k l)))
    have pm : p ∈ background_reflection_prefix_l m :=
      hl m (Nat.le_trans (Nat.le_max_right k l) (Nat.le_max_right j (max k l)))
    have inside (i : Fin n) : M.mem (η.bound i) (stage m).carrier := by
      have eq : (ξ.bound i).val = η.bound i := same i
      exact eq ▸ inc (Nat.le_max_left j (max k l)) _ (hj i)
    let nm : Nonempty {x : M.Domain // M.mem x (stage m).carrier} :=
      ⟨⟨g, inc (Nat.zero_le m) g start⟩⟩
    obtain ⟨y, hy, hψ⟩ := background_reflection_witness_l
      (v_transitive_l (kp_pair_l (ZF.modelsKP Z)) (stage m).rank) nm ψ η inside
      ((stage m).reflect q qm) ((stage m).reflect p pm) ex
    exact ⟨⟨y, sub m y hy⟩, y, rfl, hψ⟩
  refine ⟨ne, ?_⟩
  intro n φ closed ρ
  exact pc_tarski_l agrees total mem witness φ closed ρ
    (image_env_l (N := M) Subtype.val ρ) (fun _ => rfl)

/-- 宿主序数列有界时，任意指定对象属于某个对背景初等的实际极限秩段。 -/
theorem hod_background_rank_reflection_l (wf : WellFounded M.mem)
    (bounded : HodCountableOrdBound_d M) (g : M.Domain) :
    ∃ δ W, V_d (kp_pair_l (ZF.modelsKP Z)) δ W ∧ M.IsLimitOrdinal δ ∧ M.mem g W ∧
      ∃ ne : Nonempty {x : M.Domain // M.mem x W},
        Pe_d (M := rt_model_l W ne) (N := M) Subtype.val := by
  obtain ⟨β, U, seedRank, gU⟩ := ZF.v_cover_l (kp_pair_l (ZF.modelsKP Z)) Z g
  have oβ : M.IsOrdinal β := v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) seedRank
  have extend (n : Nat) (a : M.Domain) (oa : M.IsOrdinal a) :
      ∃ s : BackgroundReflectionStage_m Z (background_reflection_prefix_l n), M.mem a s.index := by
    obtain ⟨i, V, rank, _, inside, reflect⟩ := ZF.lr_finite_l (kp_pair_l (ZF.modelsKP Z)) Z (background_reflection_prefix_l n) a
    exact ⟨⟨i, V, rank, reflect⟩, ZF.v_ordinal_height_l Z rank oa inside⟩
  let stage : ∀ n, BackgroundReflectionStage_m Z (background_reflection_prefix_l n) :=
    Nat.rec (motive := fun n => BackgroundReflectionStage_m Z (background_reflection_prefix_l n))
      (Classical.choose (extend 0 β oβ))
      (fun n s => Classical.choose (extend (n + 1) s.index (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) s.rank)))
  have first : M.mem β (stage 0).index := Classical.choose_spec (extend 0 β oβ)
  have adj (n : Nat) : M.mem (stage n).index (stage (n + 1)).index :=
    Classical.choose_spec (extend (n + 1) (stage n).index (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) (stage n).rank))
  have ordinal (n : Nat) : M.IsOrdinal (stage n).index := v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) (stage n).rank
  obtain ⟨b, ob, upper⟩ := bounded (fun n => (stage n).index) ordinal
  obtain ⟨δ, oδ, below, cofinal⟩ := background_reflection_sup_l (ZF.modelsKP Z) wf ordinal adj ob upper
  have βδ : M.mem β δ := oδ.transitive (stage 0).index (below 0) β first
  have limit : M.IsLimitOrdinal δ := by
    refine ⟨oδ, ⟨β, βδ⟩, fun a ha => ?_⟩
    obtain ⟨n, an⟩ := cofinal a ha
    exact ⟨(stage n).index, below n, an⟩
  obtain ⟨W, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z oδ
  have inc {n m : Nat} (nm : n ≤ m) : M.MemberSubset (stage n).carrier (stage m).carrier := by
    induction nm with
    | refl => exact fun _ h => h
    | @step l _ ih =>
      exact fun x hx => background_rank_mono_l Z (stage l).rank (stage (l + 1)).rank (adj l) x (ih x hx)
  have sub (n : Nat) : M.MemberSubset (stage n).carrier W :=
    background_rank_mono_l Z (stage n).rank rank (below n)
  have cover (x : M.Domain) (hx : M.mem x W) : ∃ n, M.mem x (stage n).carrier := by
    obtain ⟨a, A, aδ, rA, xA⟩ := (ZF.v_limit_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank limit.2.2 x).mp hx
    obtain ⟨n, an⟩ := cofinal a aδ
    exact ⟨n, background_rank_mono_l Z rA (stage n).rank an x xA⟩
  have start : M.mem g (stage 0).carrier :=
    background_rank_mono_l Z seedRank (stage 0).rank first g gU
  exact ⟨δ, W, rank, limit, sub 0 g start, background_tower_elementary_l Z stage inc start sub cover⟩

end YesMetaZFC.SetTheory.InnerModel
