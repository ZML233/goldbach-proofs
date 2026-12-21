import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchDense
import Conjectures.YesMetaSetTheory.NeemanPrikryGenericOfSupportedDenseStems.PrikrySupportCondition

/-! # 受支撑的稠密茎给出分支泛型性

沿分支首次到达的稠密茎在当前支撑内选出实际条件。条件树被后续支撑保留，
每个精确后继集通过初等性进入对应支撑。由原测度的分支命中性质，选出的
条件包含整条分支，故属于分支滤子。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v w
variable {M : Structure.{u}} {K : Structure.{w}} (Z : M.Models ZF)

/-- Neeman 4.6.6 的稠密命中。每个稠密集只需给出在某个支撑中的分支茎。
    先把该茎的一项稠密见证反射进支撑，再由地模型的测度一命中性质逐步读回分支。 -/
theorem prikry_branch_generic_of_supported_stems_l {ω X F T B G P R : M.Domain}
    {path : M.Domain → Prop} (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G) (branch : PrikryPath_d F T path)
    (order : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ c C, KPair_d M p c C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C)
    (below : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (prefixAt value : Nat → M.Domain)
    (pathRead : ∀ s, path s ↔ ∃ n, prefixAt n = s)
    (nodes : ∀ n, M.mem (prefixAt n) F)
    (step : ∀ n, Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω (prefixAt (n + 1)) (prefixAt n) (value n))
    (first : Nat) (L : Nat → Structure.{v}) (ZL : ∀ n, (L n).Models ZF)
    (j : (n : Nat) → (L n).Domain → M.Domain) (elementary : ∀ n, Pe_d (j n))
    (increasing : ∀ m n, first ≤ m → m ≤ n → ∀ a, ∃ b, j n b = j m a)
    (omegaIn : ∀ n, first ≤ n → ∃ a, j n a = ω)
    (prefixIn : ∀ n, first ≤ n → ∃ a, j n a = prefixAt n)
    (ground : K.Domain → M.Domain)
    (full : ∀ a y, M.mem y (ground a) ↔ ∃ t, K.mem t a ∧ ground t = y)
    (support : Nat → K.Domain → Prop)
    (trace : ∀ n a, first ≤ n → ((∃ b, j n b = ground a) ↔ support n a))
    (measureIn : ∀ n U, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (prefixAt n) U G → ∃ U₀, ground U₀ = U)
    (hit : ∀ n U A, first ≤ n → M.PairMember (kp_pair_l (ZF.modelsKP Z)) (prefixAt n) (ground U) G →
      K.mem A U → support n A → M.mem (value n) (ground A))
    (stemHit : ∀ D, (∀ q, M.mem q P → ∃ r, Below_d M P R P r q ∧ M.mem r D) →
      ∃ n, first ≤ n ∧ (∃ p₀, j n p₀ = P) ∧ (∃ d₀, j n d₀ = D) ∧
        ∃ p C, M.mem p P ∧ M.mem p D ∧ KPair_d M p (prefixAt n) C) :
    Generic_d M P R P (PrikryBranchFilter_d P path) := by
  refine prikry_branch_generic_of_dense_l Z hw space pair branch order members below ?_
  intro D dense
  obtain ⟨start, startAfter, ⟨p₀, hp₀⟩, ⟨d₀, hd₀⟩, witness⟩ := stemHit D dense
  obtain ⟨c, hc⟩ := prefixIn start startAfter
  have imageWitness :
      ∃ p C, M.mem p (j start p₀) ∧ M.mem p (j start d₀) ∧ KPair_d M p (j start c) C := by
    simpa only [hp₀, hd₀, hc] using witness
  obtain ⟨p, C, inP, inD, code⟩ :=
    prikry_dense_stem_support_l (ZL start).1 Z.1 (j start) (elementary start) imageWitness
  rw [hp₀] at inP
  rw [hd₀] at inD
  rw [hc] at code
  obtain ⟨d, H, otherCode, condition⟩ := (members (j start p)).mp inP
  obtain ⟨eqStem, eqTree⟩ := kpair_injective_l M otherCode code
  have condition' : PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G (prefixAt start) (j start C) := by
    simpa only [eqStem, eqTree] using condition
  refine ⟨j start p, prikry_branch_condition_of_tail_l Z prefixAt value start members pathRead
    nodes step code condition' ?_, inD⟩
  intro n startLe U A measured successors large
  have after := Nat.le_trans startAfter startLe
  obtain ⟨o, ho⟩ := omegaIn n after
  obtain ⟨C', hC⟩ := increasing start n startAfter startLe C
  obtain ⟨s, hs⟩ := prefixIn n after
  have successors' : PrikrySucc_d (kp_pair_l (ZF.modelsKP Z)) (j n o) (j n C') (j n s) A := by
    simpa only [ho, hC, hs] using successors
  obtain ⟨a, ha⟩ := prikry_successor_support_l (ZL n) Z (j n) (elementary n) successors'
  obtain ⟨U₀, eqU⟩ := measureIn n U measured
  have large' : M.mem A (ground U₀) := eqU.symm ▸ large
  obtain ⟨a₀, ha₀, eqa⟩ := (full U₀ A).mp large'
  have supported : support n a₀ := (trace n a₀ after).mp ⟨a, ha.trans eqa.symm⟩
  have hit' : M.mem (value n) (ground a₀) :=
    hit n U₀ a₀ after (eqU.symm ▸ measured) ha₀ supported
  exact eqa ▸ hit'

end YesMetaZFC.SetTheory.LargeCardinal
