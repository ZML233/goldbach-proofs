import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderBlockCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassUnion

/-! # 同一类并中的有限连续临界元组 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω c₀ : M.Domain} (h : Nd_top_prefix_family_d Z ω c₀)

/-- In two chains of n successive original steps, one map on the final
stages compares every critical point before the endpoint and fixes the
earlier initial cut. All compared pairs belong to the final cuts. -/
theoremₛ Nd_top_prefix_family_d.consecutive_critical_block_copy_l
    (i k : Nat → {a : M.Domain // M.IsOrdinal a})
    (ik : (i 0).val = (k 0).val ∨ M.mem (i 0).val (k 0).val) (n : Nat)
    (left : ∀ j, j < n → M.SuccessorOf (i (j+1)).val (i j).val)
    (right : ∀ j, j < n → M.SuccessorOf (k (j+1)).val (k j).val) :
    ∃ t, Nd_top_payload_copy_d Z (h.stage (i n)) (h.stage (k n)) t ∧
      (∀ x, M.mem x (h.cut Z (i 0)) →
        M.mem x (h.cut Z (i n)) ∧ M.mem x (h.cut Z (k n)) ∧ Rd_entry_d x x t) ∧
      ∀ j, j < n → M.mem (h.stage (i j)).critical (h.cut Z (i n)) ∧
        M.mem (h.stage (k j)).critical (h.cut Z (k n)) ∧
        Rd_entry_d (h.stage (i j)).critical (h.stage (k j)).critical t := by
  induction n with
  | zero =>
    obtain_dep ⟨t, copy, sub, fixed⟩ := h.edge_payload_copy_l Z (i 0) (k 0) ik
    exact ⟨t, copy, fun x hx => ⟨hx, sub x hx, fixed x hx⟩, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain_dep ⟨σ, copy, fixed, rows⟩ :=
      ih (fun j hj => left j (Nat.lt_succ_of_lt hj)) (fun j hj => right j (Nat.lt_succ_of_lt hj))
    obtain_dep ⟨t, copied, sub, sub', critical, critical', criticalRow, keeps⟩ :=
      h.successor_payload_copy_l Z (i n) (k n) (i (n+1)) (k (n+1))
        (left n (Nat.lt_succ_self n)) (right n (Nat.lt_succ_self n)) copy
    refine ⟨t, copied, ?_, ?_⟩
    · intro x hx
      obtain ⟨ha, hb, row⟩ := fixed x hx
      exact ⟨sub x ha, sub' x hb, keeps x x ha hb row⟩
    · intro j hj
      by_cases same : j = n
      · subst j
        exact ⟨critical, critical', criticalRow⟩
      · have earlier : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) same
        obtain ⟨ha, hb, row⟩ := rows j earlier
        exact ⟨sub _ ha, sub' _ hb, keeps _ _ ha hb row⟩

/-- Compare any closed pure membership formula in the one original class
union. Each slot reads either matching coordinates of the two consecutive
blocks or a common parameter in the earlier initial critical cut. -/
theoremₛ Nd_top_prefix_family_d.class_consecutive_critical_truth_l
    (i k : Nat → {a : M.Domain // M.IsOrdinal a})
    (ik : (i 0).val = (k 0).val ∨ M.mem (i 0).val (k 0).val) (n : Nat)
    (left : ∀ j, j < n → M.SuccessorOf (i (j+1)).val (i j).val)
    (right : ∀ j, j < n → M.SuccessorOf (k (j+1)).val (k j).val)
    {m : Nat} (φ : Formula 1 m) (closed : φ.FreeClosed)
    (ρ η : Env (h.class_model_l Z) m)
    (slots : ∀ r : Fin m,
      (ρ.bound r = η.bound r ∧ M.mem (ρ.bound r).val (h.cut Z (i 0))) ∨
      ∃ j, j < n ∧ (ρ.bound r).val = (h.stage (i j)).critical ∧
        (η.bound r).val = (h.stage (k j)).critical) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  obtain_dep ⟨t, copy, fixed, rows⟩ := h.consecutive_critical_block_copy_l Z i k ik n left right
  let a := i n
  let b := k n
  have slotRows (r : Fin m) :
      M.mem (ρ.bound r).val (h.cut Z a) ∧ M.mem (η.bound r).val (h.cut Z b) ∧
        Rd_entry_d (ρ.bound r).val (η.bound r).val t := by
    rcases slots r with ⟨same, hx⟩ | ⟨j, hj, source, target⟩
    · rw [← same]
      exact fixed (ρ.bound r).val hx
    · rw [source, target]
      exact rows j hj
  obtain ⟨x⟩ := h.cut_nonempty_l Z a
  obtain ⟨y⟩ := h.cut_nonempty_l Z b
  let ρ₀ : Env (h.cut_model_l Z a) m :=
    ⟨fun r => ⟨(ρ.bound r).val, (slotRows r).1⟩, fun _ => x⟩
  let η₀ : Env (h.cut_model_l Z b) m :=
    ⟨fun r => ⟨(η.bound r).val, (slotRows r).2.1⟩, fun _ => y⟩
  let ξ : Env M (m+1) :=
    ⟨Fin.cases (h.cut Z a) (fun r => (ρ.bound r).val), fun _ => h.cut Z a⟩
  let ζ : Env M (m+1) :=
    ⟨Fin.cases (h.cut Z b) (fun r => (η.bound r).val), fun _ => h.cut Z b⟩
  let args (r : Fin m) : Term (m+1) := .bound r.succ
  let sa := h.stage a
  let sb := h.stage b
  have cut₀ := h.cut_rank_l Z a
  have cut₁ := h.cut_rank_l Z b
  have ta := sa.source.transitive
  have tb := sb.source.transitive
  have hw := sa.source.omega
  obtain_dep ⟨V, rank, image⟩ :=
    cut₀.image_l Z hw ta tb sa.model sb.model copy.map copy.critical
  have same := rank.hierarchy.unique_l Z tb rank.member cut₁.member cut₁.hierarchy
  have cuts : Rd_entry_d (h.cut Z a) (h.cut Z b) t := same ▸ image
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw ta tb sa.model sb.model copy.map
    (lr_rel_m φ .newest args)
    (lr_rel_closed_l φ closed .newest args rfl (fun _ => rfl)) (lr_rel_delta_l ..) ξ ζ
    (Fin.cases cuts (fun r => (slotRows r).2.2))
  have localTruth :=
    (sc_relative_sat_l (h.cut_transitive_l Z a) (h.cut_nonempty_l Z a)
      φ closed ρ₀ ξ .newest args rfl (fun _ => rfl)).symm.trans
      (transfer.trans (sc_relative_sat_l (h.cut_transitive_l Z b) (h.cut_nonempty_l Z b)
        φ closed η₀ ζ .newest args rfl (fun _ => rfl)))
  have leftEnv : (image_env_l (h.include_cut_l Z a) ρ₀).bound = ρ.bound :=
    funext (fun _ => Subtype.ext rfl)
  have rightEnv : (image_env_l (h.include_cut_l Z b) η₀).bound = η.bound :=
    funext (fun _ => Subtype.ext rfl)
  have here := Formula.closed_env_l φ closed (ρ := image_env_l (h.include_cut_l Z a) ρ₀) (η := ρ) leftEnv
  have there := Formula.closed_env_l φ closed (ρ := image_env_l (h.include_cut_l Z b) η₀) (η := η) rightEnv
  exact here.symm.trans ((h.include_elementary_l Z a φ closed ρ₀).symm.trans
    (localTruth.trans ((h.include_elementary_l Z b φ closed η₀).trans there)))

end YesMetaZFC.SetTheory.LargeCardinal
