import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.InnerModel.HOD.Choice
import YesMetaZFC.SetTheory.InnerModel.HOD.Schemas

/-! # 背景初等嵌入给出的 HOD 自嵌入

序数参数的 HOD[A] 等于原 HOD。借助同一相对化公式，背景初等嵌入在两侧
实际的 HOD 上保持并反映真值。给定 HOD 的成员识别，可以把陪域搬回源模型。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theorem sharp_hod_ordinal_image_l (Z : M.Models ZF) (W : N.Models ZF)
    {f : M.Domain → N.Domain} (elem : Pe_d f) {a : M.Domain} (oa : M.IsOrdinal a) :
    N.IsOrdinal (f a) := by
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  exact (KP.ord0_sat_l (ZF.modelsKP W) (image_env_l f ρ) .newest).mp
    ((elem (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) ρ).mp
      ((KP.ord0_sat_l (ZF.modelsKP Z) ρ .newest).mpr oa))

private theorem sharp_hod_relative_sat_l (Z : M.Models ZF)
    {a : M.Domain} (oa : M.IsOrdinal a) {n : Nat}
    (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env M (n + 1)) (η : Env (hod_model_l Z) n)
    (parameter : ρ.bound 0 = a)
    (values : ∀ i : Fin n, ρ.bound i.succ = (η.bound i).val) :
    Formula.satisfies ρ (ha_rel_m false φ .newest (fun i => .bound i.succ)) ↔
      Formula.satisfies η φ := by
  let e (x : (hod_model_l Z).Domain) : (ha_model_l Z false a).Domain :=
    ⟨x.val, (hb_ordinal_parameter_l Z oa).mpr x.property⟩
  have onto : Function.Surjective e := by
    intro y
    exact ⟨⟨y.val, (hb_ordinal_parameter_l Z oa).mp y.property⟩, Subtype.ext rfl⟩
  have mem (x y : (hod_model_l Z).Domain) :
      (hod_model_l Z).mem x y ↔ (ha_model_l Z false a).mem (e x) (e y) := Iff.rfl
  have relative := ha_rel_sat_l Z false a φ closed (image_env_l e η) ρ .newest
    (fun i => .bound i.succ) parameter values
  exact relative.trans (formula_image_l e onto mem φ η).symm

/-- The ambient map restricts to the actual HOD structures on both sides. -/
theorem sharp4HOD_restriction_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f) :
    ∃ r : (hod_model_l Z).Domain → (hod_model_l W).Domain,
      Pe_d r ∧ ∀ x, (r x).val = f x.val := by
  obtain ⟨a, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have oa : M.IsOrdinal a := Structure.IsOrdinal.of_no_members empty
  have ofa := sharp_hod_ordinal_image_l Z W elem oa
  have member (x : M.Domain) : Hod_d (M := M) x ↔ Hod_d (M := N) (f x) := by
    let ρ : Env M 2 := ⟨Fin.cases x (fun _ => a), fun _ => a⟩
    let φ : Formula 1 2 := ha_m false (.bound 1) .newest
    have closed : φ.FreeClosed := ha_closed_l false _ _ rfl rfl
    have source : Formula.satisfies ρ φ ↔ Hb_d a x :=
      ha_sat_l Z.1 ρ false (.bound 1) .newest
    have target : Formula.satisfies (image_env_l f ρ) φ ↔ Hb_d (f a) (f x) :=
      ha_sat_l W.1 (image_env_l f ρ) false (.bound 1) .newest
    exact (hb_ordinal_parameter_l Z oa).symm.trans
      (source.symm.trans ((elem φ closed ρ).trans
        (target.trans (hb_ordinal_parameter_l W ofa))))
  let r (x : (hod_model_l Z).Domain) : (hod_model_l W).Domain :=
    ⟨f x.val, (member x.val).mp x.property⟩
  refine ⟨r, ?_, fun _ => rfl⟩
  intro n φ closed η
  let ρ : Env M (n + 1) := (image_env_l (N := M) Subtype.val η).push a
  have source := sharp_hod_relative_sat_l Z oa φ closed ρ η rfl (fun _ => rfl)
  have target := sharp_hod_relative_sat_l W ofa φ closed
    (image_env_l f ρ) (image_env_l r η) rfl (fun _ => rfl)
  have closedRel := ha_rel_closed_l false φ closed (.newest : Term (n + 1))
    (fun i => .bound i.succ) rfl (fun _ => rfl)
  exact source.symm.trans ((elem _ closedRel ρ).trans target)

private theorem sharp_hod_internal_ordinal_l (Z : M.Models ZF)
    (a : (hod_model_l Z).Domain) (oa : M.IsOrdinal a.val) :
    (hod_model_l Z).IsOrdinal a := by
  refine ⟨fun x hx y hy => oa.transitive x.val hx y.val hy, ⟨?_, ?_⟩⟩
  · exact ⟨fun x hx => oa.wellOrder.linear.irrefl x.val hx,
      fun x hx y hy z hz => oa.wellOrder.linear.trans x.val hx y.val hy z.val hz,
      fun x hx y hy => (oa.wellOrder.linear.compare x.val hx y.val hy).imp
        (fun eq z => eq z.val) id⟩
  · intro B sub ne
    obtain ⟨x, hx⟩ := ne
    obtain ⟨y, hy, least⟩ := oa.wellOrder.least B.val
      (fun t ht => sub ⟨t, hod_transitive_l B.property ht⟩ ht) ⟨x.val, hx⟩
    exact ⟨⟨y, hod_transitive_l B.property hy⟩, hy,
      fun z hz => (least z.val hz).imp (fun eq t => eq t.val) id⟩

/-- A membership identification of both HOD classes returns the restriction to the
    source HOD, with the given moved ordinal as a witness to nontriviality. -/
theorem sharp4HOD_self_embedding_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {κ : M.Domain} (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ) :
    ∃ j : (hod_model_l Z).Domain → (hod_model_l Z).Domain,
      Pe_d j ∧ Function.Injective j ∧ (∀ x, (j x).val = identify (f x.val)) ∧
      ∃ a : (hod_model_l Z).Domain, a.val = κ ∧ (hod_model_l Z).IsOrdinal a ∧ j a ≠ a := by
  let H := hod_model_l Z
  let K := hod_model_l W
  obtain ⟨r, rElem, rValue⟩ := sharp4HOD_restriction_l Z W f elem
  let k (x : K.Domain) : H.Domain :=
    ⟨identify x.val, (classImage (identify x.val)).mpr ⟨x.val, x.property, rfl⟩⟩
  have onto : Function.Surjective k := by
    intro x
    obtain ⟨y, hy, eq⟩ := (classImage x.val).mp x.property
    exact ⟨⟨y, hy⟩, Subtype.ext eq⟩
  have mem (x y : K.Domain) : K.mem x y ↔ H.mem (k x) (k y) :=
    membership x.val y.val x.property y.property
  let j (x : H.Domain) : H.Domain := k (r x)
  have jElem : Pe_d j := by
    intro n φ closed ρ
    exact (rElem φ closed ρ).trans (formula_image_l k onto mem φ (image_env_l r ρ))
  have image (x : H.Domain) : (j x).val = identify (f x.val) :=
    congrArg identify (rValue x)
  let a : H.Domain := ⟨κ, hod_ordinal_l Z ordinal⟩
  refine ⟨j, jElem, Pe_d.injective_l (hod_model_ext_l Z) (hod_model_ext_l Z) jElem,
    image, a, rfl, sharp_hod_internal_ordinal_l Z a ordinal, ?_⟩
  intro eq
  exact moved ((image a).symm.trans (congrArg (fun x : H.Domain => x.val) eq))

private theorem sharp_hod_mem_iff_l (Z : M.Models ZF)
    {j : (hod_model_l Z).Domain → (hod_model_l Z).Domain}
    (elem : Pe_d j) (x y : (hod_model_l Z).Domain) :
    (hod_model_l Z).mem x y ↔ (hod_model_l Z).mem (j x) (j y) := by
  let ρ : Env (hod_model_l Z) 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem φ (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) ρ).trans
      (Formula.satisfies_mem_iff (image_env_l j ρ) .newest (.bound 1)))

private theorem sharp_hod_ordinal_read_l (Z : M.Models ZF) (a : (hod_model_l Z).Domain) :
    Formula.satisfies (⟨fun _ => a, fun _ => a⟩ : Env (hod_model_l Z) 1) (KP.ord0_m .newest) ↔
      M.IsOrdinal a.val := by
  let ρ : Env (hod_model_l Z) 1 := ⟨fun _ => a, fun _ => a⟩
  let e : (hod_model_l Z).Domain → M.Domain := Subtype.val
  have injective : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full (x : (hod_model_l Z).Domain) (y : M.Domain) :
      M.mem y (e x) ↔ ∃ t, (hod_model_l Z).mem t x ∧ e t = y :=
    ⟨fun hy => ⟨⟨y, hod_transitive_l x.property hy⟩, hy, rfl⟩,
      fun ⟨t, ht, eq⟩ => eq ▸ ht⟩
  exact (delta0_image_l e injective full (KP.ord0_delta_l .newest) ρ).trans
    (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l e ρ) .newest)

private theorem sharp_hod_shift_ordinal_l (Z : M.Models ZF)
    {j : (hod_model_l Z).Domain → (hod_model_l Z).Domain}
    (elem : Pe_d j) {a : (hod_model_l Z).Domain} (oa : M.IsOrdinal a.val) :
    M.IsOrdinal (j a).val := by
  let ρ : Env (hod_model_l Z) 1 := ⟨fun _ => a, fun _ => a⟩
  exact (sharp_hod_ordinal_read_l Z (j a)).mp
    ((elem (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) ρ).mp
      ((sharp_hod_ordinal_read_l Z a).mpr oa))

/-- With an externally well-founded background, the least moved ordinal and its
    iterates give a strictly increasing sequence whose finite formula truths
    agree under the simultaneous successor shift of its indices. -/
theorem sharp4HOD_critical_sequence_l (Z : M.Models ZF) (wf : WellFounded M.mem)
    {j : (hod_model_l Z).Domain → (hod_model_l Z).Domain}
    (elem : Pe_d j)
    (moved : ∃ a : (hod_model_l Z).Domain, M.IsOrdinal a.val ∧ j a ≠ a) :
    ∃ s : Nat → (hod_model_l Z).Domain,
      (∀ b : (hod_model_l Z).Domain, M.mem b.val (s 0).val → j b = b) ∧
      (∀ n, M.IsOrdinal (s n).val) ∧ (∀ n, s (n + 1) = j (s n)) ∧
      (∀ m n, m < n → M.mem (s m).val (s n).val) ∧
      ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ indices : Fin n → Nat,
        Formula.satisfies (⟨fun i => s (indices i), fun _ => s 0⟩ : Env (hod_model_l Z) n) φ ↔
          Formula.satisfies (⟨fun i => s (indices i + 1), fun _ => s 0⟩ : Env (hod_model_l Z) n) φ := by
  let H := hod_model_l Z
  have wfH : WellFounded H.mem := InvImage.wf (fun x : H.Domain => x.val) wf
  have least (a : H.Domain) : M.IsOrdinal a.val → j a ≠ a →
      ∃ b : H.Domain, M.IsOrdinal b.val ∧ j b ≠ b ∧ ∀ x : H.Domain, H.mem x b → j x = x := by
    induction a using wfH.induction with
    | h a ih =>
      intro oa ha
      by_cases lower : ∃ b : H.Domain, H.mem b a ∧ j b ≠ b
      · obtain ⟨b, ba, hb⟩ := lower
        exact ih b ba (oa.mem ba) hb
      · exact ⟨a, oa, ha, fun b ba => Classical.byContradiction fun ne => lower ⟨b, ba, ne⟩⟩
  obtain ⟨a, oa, ha⟩ := moved
  obtain ⟨κ, ok, hk, fixed⟩ := least a oa ha
  have grow : H.mem κ (j κ) := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ok
      (sharp_hod_shift_ordinal_l Z elem ok) with eq | lt | gt
    · exact (hk (Subtype.ext eq.symm)).elim
    · exact lt
    · have edge := (sharp_hod_mem_iff_l Z elem (j κ) κ).mp gt
      rw [fixed (j κ) gt] at edge
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) (j κ).val edge).elim
  let s : Nat → H.Domain := Nat.rec κ (fun _ x => j x)
  have ordinal (n : Nat) : M.IsOrdinal (s n).val := by
    induction n with
    | zero => exact ok
    | succ n ih => exact sharp_hod_shift_ordinal_l Z elem ih
  have adjacent (n : Nat) : H.mem (s n) (s (n + 1)) := by
    induction n with
    | zero => exact grow
    | succ n ih => exact (sharp_hod_mem_iff_l Z elem (s n) (s (n + 1))).mp ih
  have increasing (m n : Nat) (lt : m < n) : M.mem (s m).val (s n).val := by
    induction n with
    | zero => exact (Nat.not_lt_zero m lt).elim
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | less
      · rw [eq]
        exact adjacent n
      · exact (ordinal (n + 1)).transitive (s n).val (adjacent n) (s m).val (ih less)
  refine ⟨s, fixed, ordinal, fun _ => rfl, increasing, ?_⟩
  intro n φ closed indices
  let ρ : Env H n := ⟨fun i => s (indices i), fun _ => s 0⟩
  let η : Env H n := ⟨fun i => s (indices i + 1), fun _ => s 0⟩
  exact (elem φ closed ρ).trans
    (lr_env_congr_l φ closed (image_env_l j ρ) η (fun _ => rfl))

end YesMetaZFC.SetTheory.InnerModel
