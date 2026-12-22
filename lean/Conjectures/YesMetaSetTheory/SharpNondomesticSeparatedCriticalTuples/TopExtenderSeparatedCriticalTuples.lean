import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderFiniteCriticalTuples

/-! # 同一类并中的有限临界元组 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ nd_top_index_successor_exists_l (i : {a : M.Domain // M.IsOrdinal a}) :
    ∃ k : {a : M.Domain // M.IsOrdinal a}, M.SuccessorOf k.val i.val := by
  obtain_dep ⟨k, ok, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) i.property
  exact ⟨⟨k, ok⟩, succ⟩

private noncomputable def nd_top_consecutive_indices_l (i : {a : M.Domain // M.IsOrdinal a}) :
    Nat → {a : M.Domain // M.IsOrdinal a} :=
  Nat.rec i (fun _ k => Classical.choose (nd_top_index_successor_exists_l Z k))

private theoremₛ nd_top_consecutive_indices_step_l (i : {a : M.Domain // M.IsOrdinal a}) (j : Nat) :
    M.SuccessorOf (nd_top_consecutive_indices_l Z i (j+1)).val
      (nd_top_consecutive_indices_l Z i j).val :=
  Classical.choose_spec (nd_top_index_successor_exists_l Z (nd_top_consecutive_indices_l Z i j))

include Z in
private theoremₛ nd_top_index_successor_le_l {i k l : {a : M.Domain // M.IsOrdinal a}}
    (succ : M.SuccessorOf k.val i.val) (lt : M.mem i.val l.val) :
    k.val = l.val ∨ M.mem k.val l.val := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) k.property l.property with eq | kl | lk
  · exact Or.inl eq
  · exact Or.inr kl
  · rcases (succ l.val).mp lk with li | same
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i.val (i.property.transitive l.val li i.val lt)).elim
    · have eq : l.val = i.val := Z.1.eq_of_same_members l.val i.val same
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) i.val (eq ▸ lt)).elim

variable {ω c₀ : M.Domain} (h : Nd_top_prefix_family_d Z ω c₀)

private theoremₛ nd_top_critical_in_later_cut_l
    (i k : {a : M.Domain // M.IsOrdinal a}) (lt : M.mem i.val k.val) :
    M.MemberSubset (h.cut Z i) (h.cut Z k) ∧ M.mem (h.stage i).critical (h.cut Z k) := by
  obtain_dep ⟨_, _, _, rise, sub, _, _, _, _⟩ := h.edge_cut_l Z i k (Or.inr lt)
  have rank := h.cut_rank_l Z k
  exact ⟨sub, rank.hierarchy.ordinal_subset_l Z (h.stage k).source.transitive rank.member _ (rise lt)⟩

private noncomputable def nd_top_class_critical_point_l (i : {a : M.Domain // M.IsOrdinal a}) :
    (h.class_model_l Z).Domain :=
  ⟨(h.stage i).critical, h.class_all_ordinals_l Z _ (h.stage_critical_limit_l Z i).1⟩

/-- Any two strictly increasing finite tuples of critical points of the same
original top iteration agree on closed pure membership formulas in its class
union. Parameters in the earlier initial cut are held fixed. At each induction
step the consecutive tails start just above the first coordinates so those
coordinates remain available as fixed parameters for the shorter comparisons. -/
theoremₛ Nd_top_prefix_family_d.class_separated_critical_truth_l
    (i k : Nat → {a : M.Domain // M.IsOrdinal a})
    (ik : (i 0).val = (k 0).val ∨ M.mem (i 0).val (k 0).val) (n : Nat)
    (left : ∀ j, j+1 < n → M.mem (i j).val (i (j+1)).val)
    (right : ∀ j, j+1 < n → M.mem (k j).val (k (j+1)).val)
    {m : Nat} (φ : Formula 1 m) (closed : φ.FreeClosed)
    (ρ η : Env (h.class_model_l Z) m)
    (slots : ∀ r : Fin m,
      (ρ.bound r = η.bound r ∧ M.mem (ρ.bound r).val (h.cut Z (i 0))) ∨
      ∃ j, j < n ∧ (ρ.bound r).val = (h.stage (i j)).critical ∧
        (η.bound r).val = (h.stage (k j)).critical) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  induction n generalizing i k ρ η with
  | zero =>
    apply Formula.closed_env_l φ closed
    funext r
    rcases slots r with fixed | ⟨j, hj, _, _⟩
    · exact fixed.1
    · exact (Nat.not_lt_zero j hj).elim
  | succ n ih =>
    let a := nd_top_consecutive_indices_l Z (i 0)
    let b := nd_top_consecutive_indices_l Z (k 0)
    have asucc (j : Nat) : M.SuccessorOf (a (j+1)).val (a j).val :=
      nd_top_consecutive_indices_step_l Z (i 0) j
    have bsucc (j : Nat) : M.SuccessorOf (b (j+1)).val (b j).val :=
      nd_top_consecutive_indices_step_l Z (k 0) j
    have start : (a 0).val = (b 0).val ∨ M.mem (a 0).val (b 0).val := ik
    by_cases empty : n = 0
    · subst n
      apply h.class_consecutive_critical_truth_l Z a b start 1
        (fun j _ => asucc j) (fun j _ => bsucc j) φ closed ρ η
      intro r
      rcases slots r with fixed | ⟨j, hj, atI, atK⟩
      · exact Or.inl fixed
      · have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
        subst j
        exact Or.inr ⟨0, hj, atI, atK⟩
    have existsTail : 1 < n + 1 := Nat.succ_lt_succ (Nat.pos_of_ne_zero empty)
    let iTail := fun j : Nat => i (j+1)
    let kTail := fun j : Nat => k (j+1)
    let aTail := fun j : Nat => a (j+1)
    let bTail := fun j : Nat => b (j+1)
    have leftStart : (aTail 0).val = (iTail 0).val ∨ M.mem (aTail 0).val (iTail 0).val :=
      nd_top_index_successor_le_l Z (asucc 0) (left 0 existsTail)
    have rightStart : (bTail 0).val = (kTail 0).val ∨ M.mem (bTail 0).val (kTail 0).val :=
      nd_top_index_successor_le_l Z (bsucc 0) (right 0 existsTail)
    obtain_dep ⟨_, _, _, _, sub, _, _, _, _⟩ := h.edge_cut_l Z (i 0) (k 0) ik
    obtain ⟨subA, belowA⟩ :=
      nd_top_critical_in_later_cut_l Z h (a 0) (aTail 0) (asucc 0).predecessor_mem
    obtain ⟨subB, belowB⟩ :=
      nd_top_critical_in_later_cut_l Z h (b 0) (bTail 0) (bsucc 0).predecessor_mem
    let align (s t : Nat → {x : M.Domain // M.IsOrdinal x}) (length : Nat)
        (x y : (h.class_model_l Z).Domain) : Prop :=
      (x = y ∧ M.mem x.val (h.cut Z (s 0))) ∨
      ∃ j, j < length ∧ x.val = (h.stage (s j)).critical ∧ y.val = (h.stage (t j)).critical
    have values (r : Fin m) :
        ∃ xy : (h.class_model_l Z).Domain × (h.class_model_l Z).Domain,
          align a b (n+1) xy.1 xy.2 ∧
            align aTail iTail n xy.1 (ρ.bound r) ∧ align bTail kTail n xy.2 (η.bound r) := by
      rcases slots r with ⟨same, fixed⟩ | ⟨j, hj, atI, atK⟩
      · have rhs : M.mem (η.bound r).val (h.cut Z (b 0)) :=
          same ▸ sub (ρ.bound r).val fixed
        exact ⟨(ρ.bound r, η.bound r), Or.inl ⟨same, fixed⟩,
          Or.inl ⟨rfl, subA (ρ.bound r).val fixed⟩, Or.inl ⟨rfl, subB (η.bound r).val rhs⟩⟩
      · cases j with
        | zero =>
          exact ⟨(ρ.bound r, η.bound r), Or.inr ⟨0, hj, atI, atK⟩,
            Or.inl ⟨rfl, atI.symm ▸ belowA⟩, Or.inl ⟨rfl, atK.symm ▸ belowB⟩⟩
        | succ j =>
          let x := nd_top_class_critical_point_l Z h (a (j+1))
          let y := nd_top_class_critical_point_l Z h (b (j+1))
          have lt := Nat.lt_of_succ_lt_succ hj
          exact ⟨(x, y), Or.inr ⟨j+1, hj, rfl, rfl⟩,
            Or.inr ⟨j, lt, rfl, atI⟩, Or.inr ⟨j, lt, rfl, atK⟩⟩
    let chosen (r : Fin m) := Classical.choose (values r)
    let first : Env (h.class_model_l Z) m := ⟨fun r => (chosen r).1, ρ.free⟩
    let second : Env (h.class_model_l Z) m := ⟨fun r => (chosen r).2, η.free⟩
    have rows (r : Fin m) :
        align a b (n+1) (first.bound r) (second.bound r) ∧
          align aTail iTail n (first.bound r) (ρ.bound r) ∧
          align bTail kTail n (second.bound r) (η.bound r) :=
      Classical.choose_spec (values r)
    have there := ih aTail iTail leftStart
      (fun j _ => (asucc (j+1)).predecessor_mem)
      (fun j hj => left (j+1) (Nat.succ_lt_succ hj)) first ρ (fun r => (rows r).2.1)
    have back := ih bTail kTail rightStart
      (fun j _ => (bsucc (j+1)).predecessor_mem)
      (fun j hj => right (j+1) (Nat.succ_lt_succ hj)) second η (fun r => (rows r).2.2)
    have middle := h.class_consecutive_critical_truth_l Z a b start (n+1)
      (fun j _ => asucc j) (fun j _ => bsucc j) φ closed first second (fun r => (rows r).1)
    exact there.symm.trans (middle.trans back)

end YesMetaZFC.SetTheory.LargeCardinal
