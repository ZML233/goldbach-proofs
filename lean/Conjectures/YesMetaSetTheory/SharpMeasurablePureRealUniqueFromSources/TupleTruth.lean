import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.CriticalPoint
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv

/-! # 锐锋恢复中的有限元组真值

Devlin §4.2 Claim 3 的逐坐标移动只需要纯隶属语言的初等性。
在全类语义中，临界序列也允许沿原自嵌入整体平移并保留临界点以下的参数。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v
variable {N : Structure.{u}}

/-- 较早的点可由一个初等自映射送到较晚的点，且两点之外的首尾段逐点固定。 -/
def ElementaryCoordinateMoves_d {ι : Type v} (lt : ι → ι → Prop) (s : ι → N.Domain) : Prop :=
  ∀ p q, lt p q → ∃ e : N.Domain → N.Domain, Pe_d e ∧ e (s p) = s q ∧
    ∀ i, lt i p ∨ lt q i → e (s i) = s i

/-- 逐项上移到同一个递增元组，再比较原来两个元组的全部自由闭合公式。 -/
theoremₛ sharp_tuple_truth_l {ι : Type v} {lt : ι → ι → Prop} {s : ι → N.Domain}
    (moves : ElementaryCoordinateMoves_d lt s) {n : Nat} (a b c : Fin n → ι)
    (ha : ∀ i k : Fin n, i.val < k.val → lt (a i) (a k))
    (hb : ∀ i k : Fin n, i.val < k.val → lt (b i) (b k))
    (hc : ∀ i k : Fin n, i.val < k.val → lt (c i) (c k))
    (ac : ∀ i, lt (a i) (c i)) (bc : ∀ i, lt (b i) (c i))
    (x : N.Domain) (φ : Formula 1 n) (hφ : φ.FreeClosed) :
    Formula.satisfies (⟨fun i => s (a i), fun _ => x⟩ : Env N n) φ ↔
      Formula.satisfies (⟨fun i => s (b i), fun _ => x⟩ : Env N n) φ := by
  have raiseTuple (t : Fin n → ι) (ht : ∀ i k : Fin n, i.val < k.val → lt (t i) (t k))
      (tc : ∀ i, lt (t i) (c i)) :
      Formula.satisfies (⟨fun i => s (t i), fun _ => x⟩ : Env N n) φ ↔
        Formula.satisfies (⟨fun i => s (c i), fun _ => x⟩ : Env N n) φ := by
    let source : Env N n := ⟨fun i => s (t i), fun _ => x⟩
    let target : Env N n := ⟨fun i => s (c i), fun _ => x⟩
    let ρ (k : Nat) : Env N n := ⟨fun i => if i.val < k then s (t i) else s (c i), fun _ => x⟩
    have step (k : Nat) (hk : k < n) :
        Formula.satisfies (ρ (k + 1)) φ ↔ Formula.satisfies (ρ k) φ := by
      let p : Fin n := ⟨k, hk⟩
      obtain ⟨e, he, moved, fixed⟩ := moves (t p) (c p) (tc p)
      have same : (image_env_l e (ρ (k + 1))).bound = (ρ k).bound := by
        funext i
        change e (if i.val < k + 1 then s (t i) else s (c i)) =
          (if i.val < k then s (t i) else s (c i))
        rcases Nat.lt_trichotomy i.val k with lower | equal | upper
        · rw [ite_eq_left (Nat.lt_trans lower (Nat.lt_succ_self k)), ite_eq_left lower]
          exact fixed (t i) (Or.inl (ht i p lower))
        · have eq : i = p := Fin.ext equal
          rw [eq, ite_eq_left (show p.val < k + 1 from Nat.lt_succ_self k),
            ite_eq_right (show ¬ p.val < k from Nat.lt_irrefl k)]
          exact moved
        · rw [ite_eq_right (Nat.not_lt_of_ge (Nat.succ_le_of_lt upper)),
            ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt upper))]
          exact fixed (c i) (Or.inr (hc p i upper))
      exact (he φ hφ (ρ (k + 1))).trans
        (Formula.closed_env_l (ρ := image_env_l e (ρ (k + 1))) (η := ρ k) φ hφ same)
    have descend (k : Nat) (hk : k ≤ n) :
        Formula.satisfies (ρ k) φ ↔ Formula.satisfies (ρ 0) φ := by
      induction k with
      | zero => exact Iff.rfl
      | succ k ih =>
          have less := Nat.lt_of_succ_le hk
          exact (step k less).trans (ih (Nat.le_of_lt less))
    have start : Formula.satisfies source φ ↔ Formula.satisfies (ρ n) φ := by
      apply Formula.closed_env_l φ hφ
      funext i
      change s (t i) = (if i.val < n then s (t i) else s (c i))
      rw [ite_eq_left i.isLt]
    have finish : Formula.satisfies (ρ 0) φ ↔ Formula.satisfies target φ := by
      apply Formula.closed_env_l φ hφ
      funext i
      change (if i.val < 0 then s (t i) else s (c i)) = s (c i)
      rw [ite_eq_right (Nat.not_lt_zero i.val)]
    exact start.trans ((descend n (Nat.le_refl n)).trans finish)
  exact (raiseTuple a ha ac).trans (raiseTuple b hb bc).symm

/-- 自然数索引的任意递增元组给出与等长初段相同的真值。 -/
theoremₛ sharp_nat_tuple_truth_l {s : Nat → N.Domain}
    (moves : ElementaryCoordinateMoves_d (fun p q : Nat => p < q) s)
    {n : Nat} (a : Fin n → Nat) (ha : ∀ i k : Fin n, i.val < k.val → a i < a k)
    (x : N.Domain) (φ : Formula 1 n) (hφ : φ.FreeClosed) :
    Formula.satisfies (⟨fun i => s (a i), fun _ => x⟩ : Env N n) φ ↔
      Formula.satisfies (⟨fun i => s i.val, fun _ => x⟩ : Env N n) φ := by
  cases n with
  | zero => exact Formula.closed_env_l φ hφ (funext fun i => i.elim0)
  | succ n =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let bound := max (a last) n + 1
      let c (i : Fin (n + 1)) := bound + i.val
      have top (i : Fin (n + 1)) : a i ≤ a last := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with eq | less
        · exact Nat.le_of_eq (congrArg a (Fin.ext eq : i = last))
        · exact Nat.le_of_lt (ha i last less)
      have grow (i k : Fin (n + 1)) (less : i.val < k.val) : c i < c k :=
        Nat.add_lt_add_left less bound
      have ac (i : Fin (n + 1)) : a i < c i := by
        have belowBound : a i < bound :=
          Nat.lt_succ_of_le (Nat.le_trans (top i) (Nat.le_max_left (a last) n))
        exact Nat.lt_of_lt_of_le belowBound (Nat.le_add_right bound i.val)
      have bc (i : Fin (n + 1)) : i.val < c i := by
        have belowBound : i.val < bound :=
          Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) (Nat.le_max_right (a last) n))
        exact Nat.lt_of_lt_of_le belowBound (Nat.le_add_right bound i.val)
      exact sharp_tuple_truth_l moves a (fun i => i.val) c ha (fun _ _ less => less) grow ac bc x φ hφ

/-- 单个可构造类自嵌入沿临界序列平移全部指定坐标，同时保留临界点下的指定参数。 -/
theoremₛ sharp4L_critical_sequence_truth_l {M : Structure.{u}} (Z : M.Models ZF)
    (wf : WellFounded M.mem)
    {j : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain}
    (elem : Pe_d j) (moved : ∃ x, j x ≠ x) :
    let L := l_model_l (ZF.models_kpi_l Z)
    ∃ s : Nat → L.Domain,
      (∀ n, M.IsOrdinal (s n).val) ∧ (∀ m n, m < n → M.mem (s m).val (s n).val) ∧
      (∀ n, s (n + 1) = j (s n)) ∧
      ∀ {n : Nat} (a : Fin n → Sum L.Domain Nat)
        (below : ∀ i x, a i = .inl x → M.mem x.val (s 0).val) (d : Nat)
        (φ : Formula 1 n) (_ : φ.FreeClosed),
        Formula.satisfies (⟨fun i => (a i).elim id s, fun _ => s 0⟩ : Env L n) φ ↔
          Formula.satisfies (⟨fun i => (a i).elim id (fun k => s (k + d)), fun _ => s 0⟩ : Env L n) φ := by
  let L := l_model_l (ZF.models_kpi_l Z)
  obtain ⟨s, fixed, ord, next, inc⟩ := sharp4L_critical_sequence_l Z wf elem moved
  refine ⟨s, ord, inc, next, ?_⟩
  intro n a below d φ hφ
  let ρ (d : Nat) : Env L n := ⟨fun i => (a i).elim id (fun k => s (k + d)), fun _ => s 0⟩
  change Formula.satisfies (ρ 0) φ ↔ Formula.satisfies (ρ d) φ
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
      have same : (image_env_l j (ρ d)).bound = (ρ (d + 1)).bound := by
        funext i
        change j ((a i).elim id (fun k => s (k + d))) = (a i).elim id (fun k => s (k + (d + 1)))
        generalize eq : a i = entry
        cases entry with
        | inl x => exact fixed x (below i x eq)
        | inr k => simpa only [Sum.elim_inr, Nat.add_assoc] using (next (k + d)).symm
      exact ih.trans ((elem φ hφ (ρ d)).trans
        (Formula.closed_env_l (ρ := image_env_l j (ρ d)) (η := ρ (d + 1)) φ hφ same))

end YesMetaZFC.SetTheory.InnerModel
