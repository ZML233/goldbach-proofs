import Conjectures.YesMetaSetTheory.NeemanPrikryGenericFromSmallForcingSupport.PrikrySupportChain
import Conjectures.YesMetaSetTheory.NeemanPrikryGenericFromSmallForcingSupport.PrikryGameDenseStem
import Conjectures.YesMetaSetTheory.NeemanPrikryGenericFromSmallForcingSupport.PrikrySupportedDense
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # 由原小力迫的递增支撑得到分支泛型性

将地面支撑、原小力迫和原分支送入实际名称商。空局史和单轮坐标由
支撑反射产生。每个内部稠密集用其原定义的图 17 击中原分支滤子。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v
variable {K : Structure.{u}} (C : K.Models ZFC)
variable {A R z : K.Domain} {H : K.Domain → Prop}
variable (small : Cond_order_d K A R z) (generic : Generic_d K A R z H)

/-- Neeman 4.6.6 的小力迫论证，从同一个低段内的力迫和覆盖地模型的
    支撑开始。原分支的两项泛型性条件分别保留地面前缀和原测度命中。 -/
theorem prikry_branch_generic_in_supported_extension_l
    {cut : K.Domain} (transitive : K.TransitiveSet cut)
    (lowA : K.mem A cut) (lowR : K.mem R cut) (lowZero : K.mem z cut)
    (wf : WellFounded K.mem)
    (L : Nat → Structure.{v}) (ZL : ∀ n, (L n).Models ZF)
    (j : (n : Nat) → (L n).Domain → K.Domain) (elementary : ∀ n, Pe_d (j n))
    (support : Nat → K.Domain → Prop)
    (supportRead : ∀ n a, (∃ b, j n b = a) ↔ support n a)
    (supportStart : Nat)
    (lowSupported : ∀ n, supportStart ≤ n → ∀ a, K.mem a cut → support n a)
    (monotone : ∀ m n, m ≤ n → ∀ a, support m a → support n a)
    (cover : ∀ a, ∃ n, support n a)
    {ω X S T B U P Q : ((extension_l K (ZFC.models_zf_l C) A R z H)).Domain} {path : ((extension_l K (ZFC.models_zf_l C) A R z H)).Domain → Prop}
    (hw : ((extension_l K (ZFC.models_zf_l C) A R z H)).IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (preserves_zf_l small (ZFC.models_zf_l C) generic))) ω X S)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP (preserves_zf_l small (ZFC.models_zf_l C) generic))) ω S T B U) (branch : PrikryPath_d S T path)
    (order : Cond_order_d ((extension_l K (ZFC.models_zf_l C) A R z H)) P Q P)
    (members : ∀ p, ((extension_l K (ZFC.models_zf_l C) A R z H)).mem p P ↔ ∃ c E, KPair_d ((extension_l K (ZFC.models_zf_l C) A R z H)) p c E ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP (preserves_zf_l small (ZFC.models_zf_l C) generic))) ω S T U c E)
    (below : ∀ p q, Entry_d ((extension_l K (ZFC.models_zf_l C) A R z H)) p q Q ↔ ((extension_l K (ZFC.models_zf_l C) A R z H)).mem p P ∧ ((extension_l K (ZFC.models_zf_l C) A R z H)).mem q P ∧ PrikryLe_d p q)
    (prefixAt value : Nat → ((extension_l K (ZFC.models_zf_l C) A R z H)).Domain)
    (pathRead : ∀ s, path s ↔ ∃ n, prefixAt n = s)
    (step : ∀ n, Fseq_end_d (kp_pair_l (ZF.modelsKP (preserves_zf_l small (ZFC.models_zf_l C) generic))) ω (prefixAt (n + 1)) (prefixAt n) (value n))
    (first : Nat)
    (oldPrefix : ∀ n, first ≤ n → ∃ a, support n a ∧ Gval_d K A R z H a (prefixAt n))
    (oldMeasure : ∀ s, ((extension_l K (ZFC.models_zf_l C) A R z H)).mem s T → ∃ a V, Gval_d K A R z H a V ∧ Rd_entry_d s V U)
    (complete : ∀ s Y V, ((extension_l K (ZFC.models_zf_l C) A R z H)).mem s T → Rd_entry_d s V U →
      PrikrySucc_d (kp_pair_l (ZF.modelsKP (preserves_zf_l small (ZFC.models_zf_l C) generic))) ω T s Y → PrikryMeasureComplete_d Y V)
    (hit : ∀ n a V W Y, first ≤ n → Gval_d K A R z H a V → Rd_entry_d (prefixAt n) V U →
      K.mem W a → support n W → Gval_d K A R z H W Y → ((extension_l K (ZFC.models_zf_l C) A R z H)).mem (value n) Y) :
    Generic_d ((extension_l K (ZFC.models_zf_l C) A R z H)) P Q P (PrikryBranchFilter_d P path) := by
  let stage (n : Nat) := max supportStart n
  let tailSupport (n : Nat) (a : K.Domain) := support (stage n) a
  have stageLe n : n ≤ stage n := by dsimp [stage]; omega
  have lowLe n : supportStart ≤ stage n := by dsimp [stage]; omega
  have stageMono {m n : Nat} (le : m ≤ n) : stage m ≤ stage n := by dsimp [stage]; omega
  have tailCover a : ∃ n, tailSupport n a := by
    obtain ⟨n, ha⟩ := cover a
    exact ⟨n, monotone n (stage n) (stageLe n) a ha⟩
  obtain ⟨E, f, ground, models, elem, groundValue, full, _, trace, increasing, exhaustive⟩ :=
    prikry_supported_extension_chain_l (ZFC.models_zf_l C) small generic transitive lowA lowR lowZero
      (fun n => L (stage n)) (fun n => ZL (stage n)) (fun n => j (stage n))
      (fun n => elementary (stage n)) tailSupport (fun n a => supportRead (stage n) a)
      (fun n => lowSupported (stage n) (lowLe n)) (fun m n le => monotone (stage m) (stage n) (stageMono le))
      tailCover
  have prefixIn n (after : first ≤ n) : ∃ a, f n a = prefixAt n := by
    obtain ⟨s, hs, valueAt⟩ := oldPrefix n after
    have eq := (groundValue s).unique_l small (ZFC.models_zf_l C) generic valueAt
    obtain ⟨a, ha⟩ := (trace n s).mpr (monotone n (stage n) (stageLe n) s hs)
    exact ⟨a, ha.trans eq⟩
  have nodes n : ((extension_l K (ZFC.models_zf_l C) A R z H)).mem (prefixAt n) T := branch.nodes (prefixAt n) ((pathRead _).mpr ⟨n, rfl⟩)
  have measures s (hs : ((extension_l K (ZFC.models_zf_l C) A R z H)).mem s T) : ∃ a, Rd_entry_d s (ground a) U := by
    obtain ⟨a, V, valueAt, read⟩ := oldMeasure s hs
    have eq := (groundValue a).unique_l small (ZFC.models_zf_l C) generic valueAt
    exact ⟨a, eq.symm ▸ read⟩
  have measureAt n V (row : ((extension_l K (ZFC.models_zf_l C) A R z H)).PairMember (kp_pair_l (ZF.modelsKP (preserves_zf_l small (ZFC.models_zf_l C) generic))) (prefixAt n) V U) : ∃ a, ground a = V := by
    obtain ⟨a, ha⟩ := measures (prefixAt n) (nodes n)
    exact ⟨a, pair.measures.2 (prefixAt n) (ground a) V ha row⟩
  obtain ⟨q, qH⟩ := generic.inhabited
  obtain ⟨checkGround, checks, read, injective⟩ := check_map_l small (ZFC.models_zf_l C) generic qH
  have wf' : WellFounded ((extension_l K (ZFC.models_zf_l C) A R z H)).mem :=
    extension_wellFounded_l small (ZFC.models_zf_l C) generic (generic.proper q qH).1 checkGround checks read injective wf
  obtain ⟨i, o, ho⟩ := exhaustive ω
  let start := first + i + supportStart
  have started : first ≤ start := by dsimp [start]; omega
  have lowStarted : supportStart ≤ start := by dsimp [start]; omega
  have omegaIn n (after : start ≤ n) : ∃ a, f n a = ω := by
    have covered : i ≤ start := by dsimp [start]; omega
    obtain ⟨a, ha⟩ := increasing i n (Nat.le_trans covered after) o
    exact ⟨a, ha.trans ho⟩
  have prefixes n (after : start ≤ n) := prefixIn n (Nat.le_trans started after)
  have tailHits n a W (after : start ≤ n) (row : Rd_entry_d (prefixAt n) (ground a) U)
      (large : K.mem W a) (supported : tailSupport n W) : ((extension_l K (ZFC.models_zf_l C) A R z H)).mem (value n) (ground W) := by
    have same : stage n = n := Nat.max_eq_right (Nat.le_trans lowStarted after)
    have hs : support n W := by simpa only [tailSupport, same] using supported
    exact hit n a (ground a) W (ground W) (Nat.le_trans started after) (groundValue a) row large hs (groundValue W)
  refine prikry_branch_generic_of_supported_stems_l (preserves_zf_l small (ZFC.models_zf_l C) generic) hw space pair branch order members below
    prefixAt value pathRead (fun n => pair.tree.1 (prefixAt n) (nodes n)) step start E models f elem
    (fun m n _ le => increasing m n le) omegaIn prefixes ground full tailSupport
    (fun n a _ => trace n a) measureAt tailHits ?_
  intro D dense
  exact prikry_game_dense_stem_l (preserves_zfc_l small C generic) hw space pair members below dense
    wf' prefixAt value nodes step start E models f elem increasing exhaustive prefixes
    ground full tailSupport trace measures complete tailHits

end YesMetaZFC.SetTheory.LargeCardinal
