import Conjectures.YesMetaSetTheory.SharpRelativeNamedSeedClassTruth.NamedSeedClassTruth

/-! # 同一全类移位的临界轨道及原短码的公式读回 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω B S u₀ : M.Domain}

private theorem named_class_member_l
    {j : ((la_model_l S (ZF.models_kpi_l Z))).Domain → ((la_model_l S (ZF.models_kpi_l Z))).Domain} (elem : Pe_d j) (x y : ((la_model_l S (ZF.models_kpi_l Z))).Domain) :
    M.mem x.val y.val ↔ M.mem (j x).val (j y).val := by
  let ρ : Env ((la_model_l S (ZF.models_kpi_l Z))) 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem φ ⟨rfl, rfl⟩ ρ).trans (Formula.satisfies_mem_iff (image_env_l j ρ) .newest (.bound 1)))

private theorem named_class_ordinal_l (ts : M.TransitiveSet S) (a : ((la_model_l S (ZF.models_kpi_l Z))).Domain) :
    Formula.satisfies (⟨fun _ => a, fun _ => a⟩ : Env ((la_model_l S (ZF.models_kpi_l Z))) 1) (KP.ord0_m .newest) ↔
      M.IsOrdinal a.val := by
  let ρ : Env ((la_model_l S (ZF.models_kpi_l Z))) 1 := ⟨fun _ => a, fun _ => a⟩
  exact (la_model_delta_l S (ZF.models_kpi_l Z) ts (KP.ord0_delta_l .newest) ρ).trans
    (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l (M := (la_model_l S (ZF.models_kpi_l Z))) (N := M) Subtype.val ρ) .newest)

/-- 从原图读出的全类移位，在良基背景中有严格递增的实际临界轨道。 -/
theorem sharp_lx_named_critical_sequence_l (ts : M.TransitiveSet S) (wf : WellFounded M.mem)
    {j : ((la_model_l S (ZF.models_kpi_l Z))).Domain → ((la_model_l S (ZF.models_kpi_l Z))).Domain} (elem : Pe_d j)
    (moved : ∃ a : ((la_model_l S (ZF.models_kpi_l Z))).Domain, M.IsOrdinal a.val ∧ j a ≠ a) :
    ∃ s : Nat → ((la_model_l S (ZF.models_kpi_l Z))).Domain,
      (∀ a : ((la_model_l S (ZF.models_kpi_l Z))).Domain, M.mem a.val (s 0).val → j a = a) ∧
      (∀ n, M.IsOrdinal (s n).val) ∧ (∀ n, s (n + 1) = j (s n)) ∧
      ∀ m n, m < n → M.mem (s m).val (s n).val := by
  classical
  have wfH : WellFounded ((la_model_l S (ZF.models_kpi_l Z))).mem := InvImage.wf (fun x : ((la_model_l S (ZF.models_kpi_l Z))).Domain => x.val) wf
  have least (a : ((la_model_l S (ZF.models_kpi_l Z))).Domain) : M.IsOrdinal a.val → j a ≠ a →
      ∃ b : ((la_model_l S (ZF.models_kpi_l Z))).Domain, M.IsOrdinal b.val ∧ j b ≠ b ∧ ∀ x : ((la_model_l S (ZF.models_kpi_l Z))).Domain, M.mem x.val b.val → j x = x := by
    induction a using wfH.induction with
    | h a ih =>
      intro oa ha
      by_cases lower : ∃ b : ((la_model_l S (ZF.models_kpi_l Z))).Domain, M.mem b.val a.val ∧ j b ≠ b
      · obtain ⟨b, ba, move⟩ := lower
        exact ih b ba (oa.mem ba) move
      · exact ⟨a, oa, ha, fun b ba => Classical.byContradiction fun ne => lower ⟨b, ba, ne⟩⟩
  have image (a : ((la_model_l S (ZF.models_kpi_l Z))).Domain) (oa : M.IsOrdinal a.val) : M.IsOrdinal (j a).val := by
    let ρ : Env ((la_model_l S (ZF.models_kpi_l Z))) 1 := ⟨fun _ => a, fun _ => a⟩
    exact (named_class_ordinal_l Z ts (j a)).mp
      ((elem (KP.ord0_m .newest) (KP.ord0_m_freeClosed .newest rfl) ρ).mp
        ((named_class_ordinal_l Z ts a).mpr oa))
  obtain ⟨a, oa, ha⟩ := moved
  obtain ⟨κ, ok, hk, fixed⟩ := least a oa ha
  have grow : M.mem κ.val (j κ).val := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ok (image κ ok) with eq | lt | gt
    · exact (hk (Subtype.ext eq.symm)).elim
    · exact lt
    · have edge := (named_class_member_l Z elem (j κ) κ).mp gt
      rw [fixed (j κ) gt] at edge
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) (j κ).val edge).elim
  let s : Nat → ((la_model_l S (ZF.models_kpi_l Z))).Domain := Nat.rec κ (fun _ x => j x)
  have ordinal (n : Nat) : M.IsOrdinal (s n).val := by
    induction n with
    | zero => exact ok
    | succ n ih => exact image (s n) ih
  have adjacent (n : Nat) : M.mem (s n).val (s (n + 1)).val := by
    induction n with
    | zero => exact grow
    | succ n ih => exact (named_class_member_l Z elem (s n) (s (n + 1))).mp ih
  refine ⟨s, fixed, ordinal, fun _ => rfl, ?_⟩
  intro m n lt
  induction n with
  | zero => exact (Nat.not_lt_zero m lt).elim
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | less
    · rw [eq]
      exact adjacent n
    · exact (ordinal (n + 1)).transitive (s n).val (adjacent n) (s m).val (ih less)

private noncomputable def named_seed_class_name_m (ts : M.TransitiveSet S) (x : M.Domain)
    (hx : x = S ∨ M.mem x S) : ((la_model_l S (ZF.models_kpi_l Z))).Domain :=
  ⟨x, hx.elim (fun eq => Eq.mp (congrArg (La_d S) eq.symm) (la_seed_l S (ZF.models_kpi_l Z)))
    (fun mem => la_transitive_l S (ZF.models_kpi_l Z) ts (la_seed_l S (ZF.models_kpi_l Z)) mem)⟩

/-- 原短图的轨道边与原枚举行确定同一个码位在全类中读取的所有同步平移。 -/
def SharpSeedCriticalOrbitTruth_d (E k V b u₀ : M.Domain)
    (ts : M.TransitiveSet S) (s : Nat → ((la_model_l S (ZF.models_kpi_l Z))).Domain)
    {n m : Nat} (r : Fin m → M.Domain) (φ : Formula 1 (n + m + 1)) : Prop :=
  ∀ (named : ∀ i, r i = S ∨ M.mem (r i) S) (point : u₀ = S ∨ M.mem u₀ S)
    (times : Fin n → Nat) (indices : Fin n → M.Domain),
    (∀ i l, i < l → M.mem (indices i) (indices l)) →
    (∀ i, Rd_entry_d (indices i) (s (times i + 1)).val E) →
    (∀ i, Rd_entry_d (s (times i)).val (s (times i + 1)).val k) →
    ∀ t : Nat, M.mem b V ↔
      Formula.satisfies
        (⟨Fin.lastCases (named_seed_class_name_m Z ts u₀ point)
          (Fin.addCases (fun i => s (times i + t)) (fun i => named_seed_class_name_m Z ts (r i) (named i))),
          fun _ => named_seed_class_name_m Z ts u₀ point⟩ : Env ((la_model_l S (ZF.models_kpi_l Z))) (n + m + 1)) φ

/-- 当原枚举实际列出轨道像、而原短图实际含有对应轨道边时，同一蓝图位
    读回临界轨道的任意同步有限平移。固定参数与默认点使用原种子自身的固定图边。 -/
theorem SharpSeedClassBit_d.read_critical_orbit_l
    {W W' : SharpSeedMeasuredWindow_m Z ω B S u₀} {δ C k E L E' k' V b : M.Domain}
    {j : ((la_model_l S (ZF.models_kpi_l Z))).Domain → ((la_model_l S (ZF.models_kpi_l Z))).Domain} {n m : Nat}
    {r : Fin m → M.Domain} {φ : Formula 1 (n + m + 1)}
    (bit : SharpSeedClassBit_d Z W W' E E' k k' V b j r φ)
    (stage : SharpSeedMeasuredStage_d Z W δ C k E L)
    (ts : M.TransitiveSet S) (elem : Pe_d j) (closed : φ.FreeClosed)
    (fixed : ∀ x : ((la_model_l S (ZF.models_kpi_l Z))).Domain, x.val = S ∨ M.mem x.val S → j x = x)
    (s : Nat → ((la_model_l S (ZF.models_kpi_l Z))).Domain) (next : ∀ t, s (t + 1) = j (s t)) :
    SharpSeedCriticalOrbitTruth_d Z E k V b u₀ ts s r φ := by
  intro named point times indices increasing rows orbit
  let a (i : Fin n) := (s (times i + 1)).val
  let name (i : Fin m) := named_seed_class_name_m Z ts (r i) (named i)
  let base := named_seed_class_name_m Z ts u₀ point
  let ρ (t : Nat) : Env ((la_model_l S (ZF.models_kpi_l Z))) (n + m + 1) :=
    ⟨Fin.lastCases base (Fin.addCases (fun i => s (times i + t)) name), fun _ => base⟩
  let d := stage.stage.layer_l Z
  have seedEdge (x : M.Domain) (hx : x = S ∨ M.mem x S) : Rd_entry_d x x k := by
    rcases hx with rfl | inside
    · exact d.seed
    · exact d.seed_members x inside
  have edges (i : Fin (n + m + 1)) :
      Rd_entry_d ((ρ 0).bound i).val (Pr_values_l a r u₀ i) k := by
    refine Fin.lastCases (motive := fun i => Rd_entry_d ((ρ 0).bound i).val (Pr_values_l a r u₀ i) k)
      ?_ (fun l => ?_) i
    · have source : (ρ 0).bound (Fin.last (n + m)) = base :=
        Fin.lastCases_last (motive := fun _ => ((la_model_l S (ZF.models_kpi_l Z))).Domain)
      have value : Pr_values_l a r u₀ (Fin.last (n + m)) = u₀ :=
        Fin.lastCases_last (motive := fun _ => M.Domain)
      rw [congrArg (fun x : ((la_model_l S (ZF.models_kpi_l Z))).Domain => x.val) source, value]
      exact seedEdge u₀ point
    · refine Fin.addCases (m := n) (n := m) (motive := fun l =>
        Rd_entry_d ((ρ 0).bound l.castSucc).val (Pr_values_l a r u₀ l.castSucc) k) (fun l => ?_) (fun l => ?_) l
      · simpa only [ρ, Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_left, Nat.add_zero, a] using orbit l
      · have source : (ρ 0).bound (Fin.natAdd n l).castSucc = name l := calc
          _ = Fin.addCases (motive := fun _ => ((la_model_l S (ZF.models_kpi_l Z))).Domain)
              (fun i => s (times i + 0)) name (Fin.natAdd n l) :=
            Fin.lastCases_castSucc (motive := fun _ => ((la_model_l S (ZF.models_kpi_l Z))).Domain) (Fin.natAdd n l)
          _ = _ := Fin.addCases_right (motive := fun _ => ((la_model_l S (ZF.models_kpi_l Z))).Domain) l
        have value : Pr_values_l a r u₀ (Fin.natAdd n l).castSucc = r l := calc
          _ = Fin.addCases (motive := fun _ => M.Domain) a r (Fin.natAdd n l) :=
            Fin.lastCases_castSucc (motive := fun _ => M.Domain) (Fin.natAdd n l)
          _ = _ := Fin.addCases_right (motive := fun _ => M.Domain) l
        rw [congrArg (fun x : ((la_model_l S (ZF.models_kpi_l Z))).Domain => x.val) source, value]
        exact seedEdge (r l) (named l)
  have initial : M.mem b V ↔ Formula.satisfies (ρ 0) φ :=
    ((bit indices a rows increasing).2 (ρ 0) edges).2.2.1
  have step (t : Nat) : Formula.satisfies (ρ t) φ ↔ Formula.satisfies (ρ (t + 1)) φ := by
    refine (elem φ closed (ρ t)).trans (Formula.closed_env_l φ closed ?_)
    funext i
    refine Fin.lastCases (motive := fun l =>
      (image_env_l j (ρ t)).bound l = (ρ (t + 1)).bound l) ?_ (fun l => ?_) i
    · simpa only [image_env_l, ρ, Fin.lastCases_last] using fixed base point
    · refine Fin.addCases (m := n) (n := m) (motive := fun l =>
        (image_env_l j (ρ t)).bound l.castSucc = (ρ (t + 1)).bound l.castSucc) (fun l => ?_) (fun l => ?_) l
      · simpa only [image_env_l, ρ, Fin.lastCases_castSucc, Fin.addCases_left, Nat.add_assoc] using
          (next (times l + t)).symm
      · simpa only [image_env_l, ρ, Fin.lastCases_castSucc, Fin.addCases_right] using fixed (name l) (named l)
  intro t
  change M.mem b V ↔ Formula.satisfies (ρ t) φ
  induction t with
  | zero => exact initial
  | succ t ih => exact ih.trans (step t)

end YesMetaZFC.SetTheory.InnerModel.Relative
