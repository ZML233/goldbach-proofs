import Conjectures.YesMetaSetTheory.SharpRelativeLongMeasuredStageTruth.NormalSupportClassGround
import YesMetaZFC.Model.SetTheory.LevyReflection.Gaifman

/-! # The class diagonal from the actual finite-support rank collapses -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

variable {M : Structure.{u}} (C : M.Models ZFC)

/-- The collapsed class consists of the elements of actual rank-source collapses. -/
def Nm_class_member_d (ω κ ℓ U x : M.Domain) : Prop :=
  ∃ A : Nm_class_stage_m C ω κ ℓ U, M.mem x A.target

/-- A class diagonal value is read from an actual empty-support row. -/
def Nm_class_image_d (ω κ ℓ U x y : M.Domain) : Prop :=
  ∃ A : Nm_class_stage_m C ω κ ℓ U, Rd_entry_d x y A.graph

variable {ω κ ℓ U : M.Domain}

private theorem nm_class_image_unique_l (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (above : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ) (measure : Nm_measure_d κ U) {x y z : M.Domain}
    (xy : Nm_class_image_d C ω κ ℓ U x y) (xz : Nm_class_image_d C ω κ ℓ U x z) : y = z := by
  obtain_dep ⟨A, row⟩ := xy
  obtain_dep ⟨B, row'⟩ := xz
  obtain_dep ⟨T, inside⟩ := nm_class_stage_cover_l C hw card above lim measure [A.source, B.source]
  have subA := T.source_transitive_l A.source (inside A.source (List.mem_cons_self ..))
  have subB := T.source_transitive_l B.source (inside B.source (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain_dep ⟨w, _, xw⟩ := T.elementary.1.1.2.2 x
    (subA x (A.elementary.1.1.input_mem_of_pairMember row))
  exact (A.ground_agrees_l T hw card.1 above lim.1 measure subA row xw).trans
    (B.ground_agrees_l T hw card.1 above lim.1 measure subB row' xw).symm

/-- The same original support length supplies a cofinal elementary class diagonal. -/
theoremₛ nm_support_class_diagonal_l (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (above : M.mem ω κ) (lim : M.IsLimitOrdinal ℓ) (measure : Nm_measure_d κ U)
    {V : M.Domain} (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ V) :
    ∃ (N : Structure.{u}) (W : N.Models ZF) (i : N.Domain → M.Domain) (j : M.Domain → N.Domain),
      Pe_d (M := M) (N := N) j ∧ Function.Injective i ∧
      (∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y) ∧
      (∀ a, M.IsOrdinal a → ∃ b, M.mem a (i b)) ∧
      (∀ a, M.mem a V → i (j a) = a) ∧ M.MemberSubset ℓ (i (j κ)) ∧
      ∀ a, Nm_class_image_d C ω κ ℓ U a (i (j a)) := by
  let P := Nm_class_member_d C ω κ ℓ U
  obtain_dep ⟨base, _⟩ := nm_class_stage_cover_l C hw card above lim measure []
  have nonempty : Nonempty {x : M.Domain // P x} := ⟨⟨base.criticalImage, base, base.target_live_l⟩⟩
  let N : Structure.{u} := {
    Domain := {x : M.Domain // P x}
    nonempty := nonempty
    mem := fun x y => M.mem x.val y.val }
  let i : N.Domain → M.Domain := Subtype.val
  have inj : Function.Injective i := fun _ _ h => Subtype.ext h
  have transitive (a : N.Domain) {y : M.Domain} (hy : M.mem y a.val) : P y := by
    obtain_dep ⟨A, ha⟩ := a.property
    exact ⟨A, A.target_transitive _ ha _ hy⟩
  have full (a : N.Domain) (y : M.Domain) : M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y :=
    ⟨fun h => ⟨⟨y, transitive a h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩
  have ext : Extensional N := by
    refine ⟨fun a b h => inj ((ZFC.models_zf_l C).1.eq_of_same_members (i a) (i b) (fun y => ?_))⟩
    exact ⟨fun ya => (h ⟨y, transitive a ya⟩).mp ya, fun yb => (h ⟨y, transitive b yb⟩).mpr yb⟩
  let r (a : M.Domain) (b : N.Domain) := Nm_class_image_d C ω κ ℓ U a (i b)
  have total (a : M.Domain) : ∃ b, r a b := by
    obtain_dep ⟨A, ha⟩ := nm_class_stage_cover_l C hw card above lim measure [a]
    obtain_dep ⟨b, hb, row⟩ := A.elementary.1.1.2.2 a (ha a (List.mem_cons_self ..))
    exact ⟨⟨b, A, hb⟩, A, row⟩
  have unique {a : M.Domain} {b d : N.Domain} (ab : r a b) (ad : r a d) : b = d :=
    inj (nm_class_image_unique_l C hw card above lim measure ab ad)
  have cofinal (y : N.Domain) : ∃ a b, r a b ∧ N.mem y b := by
    obtain_dep ⟨A, hy⟩ := y.property
    obtain_dep ⟨B, inside⟩ := nm_class_stage_cover_l C hw card above lim measure [A.source]
    obtain_dep ⟨z, hz, row⟩ := B.elementary.1.1.2.2 A.source (inside A.source (List.mem_cons_self ..))
    exact ⟨A.source, ⟨z, B, hz⟩, ⟨B, row⟩, A.member_ground_source_l B hw card.1 above lim.1 measure hy row⟩
  have gf : Gf_map_d (M := M) (N := N) r := by
    refine ⟨total, cofinal, ?_⟩
    intro n φ bounded closed ρ σ par
    obtain_dep ⟨A, inside⟩ := nm_class_stage_cover_l C hw card above lim measure (List.ofFn ρ.bound)
    have rows (s : Fin n) : Rd_entry_d (ρ.bound s) (σ.bound s).val A.graph := by
      obtain_dep ⟨b, hb, row⟩ := A.elementary.1.1.2.2 (ρ.bound s)
        (inside _ (List.mem_ofFn.mpr ⟨s, rfl⟩))
      have same : (⟨b, A, hb⟩ : N.Domain) = σ.bound s := unique ⟨A, row⟩ (par s)
      have eq : b = (σ.bound s).val := congrArg i same
      exact eq ▸ row
    exact (smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw A.source_transitive_l A.target_transitive A.source_model A.target_model
      A.elementary φ closed bounded ρ (image_env_l i σ) rows).trans
      (delta0_image_l i inj full bounded σ).symm
  let W : N.Models ZF := gf.models_l (ZFC.models_zf_l C) hw ext (ZFC.models_zf_l C)
  let j (a : M.Domain) : N.Domain := Classical.choose (total a)
  have read (a : M.Domain) : r a (j a) := Classical.choose_spec (total a)
  have elem : Pe_d (M := M) (N := N) j := by
    intro n φ closed ρ
    exact gf.elementary_l (ZFC.models_zf_l C) hw φ closed ρ (image_env_l j ρ) (fun s => read (ρ.bound s))
  have ordinals (a : M.Domain) (oa : M.IsOrdinal a) : ∃ b, M.mem a (i b) := by
    obtain_dep ⟨b, ob, next⟩ := KP.ordinal_successor_l (ZF.modelsKP (ZFC.models_zf_l C)) oa
    obtain_dep ⟨A, source⟩ := nm_class_stage_cover_l C hw card above lim measure [b]
    have hb := A.elementary.ordinal_mem_l (ZFC.models_zf_l C) hw A.source_transitive_l A.target_transitive A.source_model
      A.target_model (source b (List.mem_cons_self ..)) ob
    exact ⟨⟨b, A, hb⟩, next.predecessor_mem⟩
  have fixed (a : M.Domain) (ha : M.mem a V) : i (j a) = a := by
    obtain_dep ⟨A, inside⟩ := nm_class_stage_cover_l C hw card above lim measure [a]
    have row := A.fixed_l hw card.1 above lim.1 measure rank (inside a (List.mem_cons_self ..)) ha
    exact nm_class_image_unique_l C hw card above lim measure (read a) ⟨A, row⟩
  have κimage : i (j κ) = base.criticalImage :=
    nm_class_image_unique_l C hw card above lim measure (read κ) ⟨base, base.critical_row⟩
  exact ⟨N, W, i, j, elem, inj, full, ordinals, fixed, κimage.symm ▸ base.covers_length, read⟩

end YesMetaZFC.SetTheory.LargeCardinal
