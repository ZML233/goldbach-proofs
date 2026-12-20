import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model
import YesMetaZFC.SetTheory.Rank

/-! # 可构造类自嵌入的临界点

用可构造类本身的秩识别移动序数。外部良基性提供最小移动序数，
再由初等性证明该序数严格上移，临界点以下的秩层逐点固定。
-/
private abbrev CriticalWellFounded {α : Sort _} (r : α → α → Prop) := WellFounded r

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {N : Structure.{u}} {j : N.Domain → N.Domain}

private theoremₛ sharp_mem_iff_l (elem : Pe_d j) (x y : N.Domain) :
    N.mem x y ↔ N.mem (j x) (j y) := by
  let ρ : Env N 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem φ (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) ρ).trans
      (Formula.satisfies_mem_iff (image_env_l j ρ) .newest (.bound 1)))

private theoremₛ sharp_ordinal_image_l (K : N.Models KP) (elem : Pe_d j)
    {a : N.Domain} (ord : N.IsOrdinal a) : N.IsOrdinal (j a) := by
  let ρ : Env N 1 := ⟨fun _ => a, fun _ => a⟩
  exact (KP.ord0_sat_l K (image_env_l j ρ) .newest).mp
    ((elem (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) ρ).mp
      ((KP.ord0_sat_l K ρ .newest).mpr ord))

private theoremₛ sharp_rank_image_l (Z : N.Models ZF) (elem : Pe_d j) {x a}
    (rank : Rk_d (kp_pair_l (ZF.modelsKP Z)) x a) :
    Rk_d (kp_pair_l (ZF.modelsKP Z)) (j x) (j a) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let ρ : Env N 2 := ⟨Fin.cases x (fun _ => a), fun _ => x⟩
  let φ : Formula 1 2 := rk_m (𝒞 := kpair_convention_l) .newest (.bound 1)
  have closed : φ.FreeClosed := rk_m_freeClosed _ _ rfl rfl
  exact (rk_sat_l I Z.1 (image_env_l j ρ) .newest (.bound 1)).mp
    ((elem φ closed ρ).mp ((rk_sat_l I Z.1 ρ .newest (.bound 1)).mpr rank))

private theoremₛ sharp_fixed_of_rank_l (Z : N.Models ZF) (wf : CriticalWellFounded N.mem)
    (elem : Pe_d j) (a : N.Domain) :
    (∀ b, N.mem b a ∨ b = a → j b = b) →
      ∀ x, Rk_d (kp_pair_l (ZF.modelsKP Z)) x a → j x = x := by
  let I := kp_pair_l (ZF.modelsKP Z)
  induction a using wf.induction with
  | h a ih =>
    intro fixed x rank
    have image := sharp_rank_image_l Z elem rank
    rw [fixed a (Or.inr rfl)] at image
    have fix_below {y : N.Domain} (below : N.mem y x ∨ N.mem y (j x)) : j y = y := by
      obtain ⟨b, rb⟩ := ZF.rk_exists_l I Z y
      have ba := below.elim (ZF.rk_member_l I Z rb rank) (ZF.rk_member_l I Z rb image)
      apply ih b ba _ y rb
      intro c hc
      apply fixed c
      exact Or.inl (hc.elim (fun cb => (rank.ordinal I).transitive b ba c cb)
        (fun eq => eq.symm ▸ ba))
    apply Z.1.eq_of_same_members (j x) x
    intro y
    constructor
    · intro hy
      apply (sharp_mem_iff_l elem y x).mpr
      rwa [fix_below (Or.inr hy)]
    · intro hy
      have h := (sharp_mem_iff_l elem y x).mp hy
      rwa [fix_below (Or.inl hy)] at h

private theoremₛ sharp_moved_ordinal_l (Z : N.Models ZF) (wf : CriticalWellFounded N.mem)
    (elem : Pe_d j) (moved : ∃ x, j x ≠ x) :
    ∃ a, N.IsOrdinal a ∧ j a ≠ a := by
  apply Classical.byContradiction
  intro none
  obtain ⟨x, hx⟩ := moved
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨a, rank⟩ := ZF.rk_exists_l I Z x
  refine hx (sharp_fixed_of_rank_l Z wf elem a (fun b h => ?_) x rank)
  have ord := h.elim (fun ba => (rank.ordinal I).mem ba) (fun eq => eq.symm ▸ rank.ordinal I)
  exact Classical.byContradiction fun ne => none ⟨b, ord, ne⟩

private theoremₛ sharp_minimal_moved_ordinal_l (wf : CriticalWellFounded N.mem)
    (a : N.Domain) : N.IsOrdinal a → j a ≠ a →
    ∃ κ, N.IsOrdinal κ ∧ j κ ≠ κ ∧ ∀ b, N.mem b κ → j b = b := by
  induction a using wf.induction with
  | h a ih =>
    intro ord moved
    by_cases lower : ∃ b, N.mem b a ∧ j b ≠ b
    · obtain ⟨b, ba, hb⟩ := lower
      exact ih b ba (ord.mem ba) hb
    · exact ⟨a, ord, moved, fun b ba => Classical.byContradiction fun ne => lower ⟨b, ba, ne⟩⟩

/-- 从实际的全类初等自嵌入恢复临界点，并给出临界点以下秩层的逐点固定性。 -/
theoremₛ sharp4L_critical_point_l {M : Structure.{u}} (Z : M.Models ZF)
    (wf : CriticalWellFounded M.mem)
    {j : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain}
    (elem : Pe_d j) (moved : ∃ x, j x ≠ x) :
    ∃ κ : (l_model_l (ZF.models_kpi_l Z)).Domain,
      M.IsOrdinal κ.val ∧ M.mem κ.val (j κ).val ∧
      (∀ a : (l_model_l (ZF.models_kpi_l Z)).Domain, M.mem a.val κ.val → j a = a) ∧
      ∀ x a, Rk_d (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) x a →
        M.mem a.val κ.val → j x = x := by
  let K := ZF.models_kpi_l Z
  let L := l_model_l K
  let ZL := l_model_zf_l Z
  have wfL : CriticalWellFounded L.mem := InvImage.wf (fun x : L.Domain => x.val) wf
  obtain ⟨a, oa, ha⟩ := sharp_moved_ordinal_l ZL wfL elem moved
  obtain ⟨κ, ok, move, fixed⟩ := sharp_minimal_moved_ordinal_l (j := j) wfL a oa ha
  have grow : L.mem κ (j κ) := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP ZL) ok
      (sharp_ordinal_image_l (ZF.modelsKP ZL) elem ok) with eq | lt | gt
    · exact (move eq.symm).elim
    · exact lt
    · have edge := (sharp_mem_iff_l elem (j κ) κ).mp gt
      rw [fixed (j κ) gt] at edge
      exact (KP.mem_irrefl_d (ZF.modelsKP ZL) (j κ) edge).elim
  refine ⟨κ, (l_ordinal_iff_l K κ).mp ok, grow, fixed, ?_⟩
  intro x a rank below
  refine sharp_fixed_of_rank_l ZL wfL elem a (fun b hb => fixed b ?_) x rank
  exact hb.elim (fun ba => ok.transitive a below b ba) (fun eq => eq.symm ▸ below)

/-- 沿同一个自嵌入有限迭代，得到可用于锐锋读回的严格递增临界序列。 -/
theoremₛ sharp4L_critical_sequence_l {M : Structure.{u}} (Z : M.Models ZF)
    (wf : CriticalWellFounded M.mem)
    {j : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain}
    (elem : Pe_d j) (moved : ∃ x, j x ≠ x) :
    ∃ s : Nat → (l_model_l (ZF.models_kpi_l Z)).Domain,
      (∀ a : (l_model_l (ZF.models_kpi_l Z)).Domain, M.mem a.val (s 0).val → j a = a) ∧
      (∀ n, M.IsOrdinal (s n).val) ∧ (∀ n, s (n + 1) = j (s n)) ∧
      ∀ m n, m < n → M.mem (s m).val (s n).val := by
  let K := ZF.models_kpi_l Z
  let L := l_model_l K
  let KL := ZF.modelsKP (l_model_zf_l Z)
  obtain ⟨κ, ok, grow, fixed, _⟩ := sharp4L_critical_point_l Z wf elem moved
  let s : Nat → L.Domain := Nat.rec κ (fun _ x => j x)
  have ordinal (n : Nat) : L.IsOrdinal (s n) := by
    induction n with
    | zero => exact (l_ordinal_iff_l K κ).mpr ok
    | succ n ih => exact sharp_ordinal_image_l KL elem ih
  have adjacent (n : Nat) : L.mem (s n) (s (n + 1)) := by
    induction n with
    | zero => exact grow
    | succ n ih => exact (sharp_mem_iff_l elem (s n) (s (n + 1))).mp ih
  have increasing (m n : Nat) (less : m < n) : L.mem (s m) (s n) := by
    induction n with
    | zero => exact (Nat.not_lt_zero m less).elim
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ less) with eq | lt
      · rw [eq]
        exact adjacent n
      · exact (ordinal (n + 1)).transitive (s n) (adjacent n) (s m) (ih lt)
  exact ⟨s, fixed, fun n => (l_ordinal_iff_l K (s n)).mp (ordinal n), fun _ => rfl, increasing⟩

end YesMetaZFC.SetTheory.InnerModel
