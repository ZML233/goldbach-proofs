import Conjectures.YesMetaSetTheory.SharpDevlinSilverRecognition.DevlinIndexedTruth
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableJensenClassHull

/-! # 刚性识别同一锐锋码的全类生成元 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ZC : M.Models ZFC} {ω κ₀ κ₁ : M.Domain}

private theoremₛ sharp_devlin_unique_value_formula_l {N : Structure.{u}} (ext : Extensional N)
    {n : Nat} (d : UnarySchema n) :
    ∃ φ : Formula 1 n, φ.FreeClosed ∧ ∀ ρ : Env N n,
      Formula.satisfies ρ φ ↔ ∃ x, ∀ t, d.denote ρ t ↔ t = x := by
  let args (i : Fin n) : Term (n + 2) := .bound i.succ.succ
  let φ : Formula 1 n := .existsE (.conj d.code.erase (.forallE (.imp
    (pred_m d args .newest) (Formula.extensionalEq .newest (.bound 1)))))
  have closed : φ.FreeClosed := ⟨d.code.closed,
    pred_m_freeClosed d args _ (fun _ => rfl) rfl, by simp -implicitDefEqProofs⟩
  refine ⟨φ, closed, fun ρ => ?_⟩
  change Formula.satisfies ρ (.existsE _) ↔ _
  rw [Formula.satisfies_exists_iff]
  apply exists_congr
  intro x
  rw [Formula.satisfies_conj_iff, Formula.satisfies_forall_iff]
  have read (y : N.Domain) :
      Formula.satisfies ((ρ.push x).push y)
        (.imp (pred_m d args .newest) (Formula.extensionalEq .newest (.bound 1))) ↔
      (d.denote ρ y → y = x) := by
    rw [Formula.satisfies_imp_iff]
    exact imp_congr ((pred_sat_l N d _ args .newest).trans
      (sharp_schema_env_l d (funext fun _ => rfl) y))
      (Formula.satisfies_extensionalEq_iff_eq ext _ .newest (.bound 1))
  exact (and_congr (UnarySchema.denote_iff d ρ x).symm (forall_congr' read)).trans
    ⟨fun ⟨hx, unique⟩ y => ⟨unique y, fun eq => eq.symm ▸ hx⟩,
      fun unique => ⟨(unique x).mpr rfl, fun y => (unique y).mp⟩⟩

/-- Match the unique value of a single closed formula at the same ordinal indices.
    The two inputs use their original complete class enumerations. -/
private noncomputable def devlin_value_match_d (g h : ({i : M.Domain // M.IsOrdinal i}) → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) (z x y : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) : Prop :=
  ∃ (n : Nat) (indices : Fin n → ({i : M.Domain // M.IsOrdinal i})) (d : UnarySchema n),
    (∀ t, d.denote ⟨g ∘ indices, fun _ => z⟩ t ↔ t = x) ∧
    (∀ t, d.denote ⟨h ∘ indices, fun _ => z⟩ t ↔ t = y)

private theoremₛ sharp_devlin_matched_membership_l
    {source₀ : Sharp_remarkable_source_m ZC ω κ₀} {source₁ : Sharp_remarkable_source_m ZC ω κ₁}
    (left : Sharp_remarkable_l_shift_m ZC source₀) (right : Sharp_remarkable_l_shift_m ZC source₁)
    (sameReal : source₀.real = source₁.real) {z x x' y y' : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain}
    (hx : devlin_value_match_d (ZC := ZC) left.generator right.generator z x x')
    (hy : devlin_value_match_d (ZC := ZC) left.generator right.generator z y y') :
    (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem x y ↔ (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem x' y' := by
  obtain ⟨n, a, d₀, leftX, rightX⟩ := hx
  obtain ⟨m, b, d₁, leftY, rightY⟩ := hy
  let indices : Fin (n + m) → ({i : M.Domain // M.IsOrdinal i}) := Fin.addCases a b
  let body (k : Nat) (p : Fin (n + m) → Term k) (w : Fin 2 → Term k) : Formula 1 k :=
    .conj (pred_m d₀ (fun i => p (i.castAdd m)) (w 0))
      (.conj (pred_m d₁ (fun i => p (i.natAdd n)) (w 1)) (.mem (w 0) (w 1)))
  let φ := st_bind_m 2 body
  have closed : φ.FreeClosed := st_bind_closed_l body (fun b p w hp hw => by
    have memClosed : (.mem (w 0) (w 1) : Formula 1 b).FreeClosed := by
      change (w 0).freeSupport = [] ∧ (w 1).freeSupport = []
      exact ⟨hw 0, hw 1⟩
    exact ⟨pred_m_freeClosed d₀ _ _ (fun i => hp (i.castAdd m)) (hw 0),
      pred_m_freeClosed d₁ _ _ (fun i => hp (i.natAdd n)) (hw 1), memClosed⟩)
  have read (g : ({i : M.Domain // M.IsOrdinal i}) → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) (v₀ v₁ : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain)
      (r₀ : ∀ t, d₀.denote ⟨g ∘ a, fun _ => z⟩ t ↔ t = v₀)
      (r₁ : ∀ t, d₁.denote ⟨g ∘ b, fun _ => z⟩ t ↔ t = v₁) :
      Formula.satisfies (⟨g ∘ indices, fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) (n + m)) φ ↔ (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem v₀ v₁ := by
    let ρ : Env (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) (n + m) := ⟨g ∘ indices, fun _ => z⟩
    have sat : Formula.satisfies ρ φ ↔
        ∃ w : Fin 2 → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain, w 0 = v₀ ∧ w 1 = v₁ ∧ (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem (w 0) (w 1) := by
      apply st_bind_sat_l ρ body (fun w => w 0 = v₀ ∧ w 1 = v₁ ∧ (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem (w 0) (w 1))
      intro k η p w hp _
      change Formula.satisfies η (.conj _ (.conj _ _)) ↔ _
      rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]
      have slots₀ : (fun i : Fin n => (p (i.castAdd m)).eval η) = g ∘ a := by
        funext i
        refine (hp _).trans ?_
        change g (indices (i.castAdd m)) = g (a i)
        simp only [indices, Fin.addCases_left]
      have slots₁ : (fun i : Fin m => (p (i.natAdd n)).eval η) = g ∘ b := by
        funext i
        refine (hp _).trans ?_
        change g (indices (i.natAdd n)) = g (b i)
        simp only [indices, Fin.addCases_right]
      exact and_congr ((pred_sat_l (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) d₀ η _ (w 0)).trans
        ((sharp_schema_env_l d₀ slots₀ _).trans (r₀ _)))
        (and_congr ((pred_sat_l (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) d₁ η _ (w 1)).trans
          ((sharp_schema_env_l d₁ slots₁ _).trans (r₁ _))) Iff.rfl)
    refine sat.trans ⟨?_, ?_⟩
    · rintro ⟨w, e₀, e₁, edge⟩
      exact e₀ ▸ e₁ ▸ edge
    · intro edge
      let assignment : Fin 2 → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain := Fin.cases v₀ (fun _ => v₁)
      have first : assignment 0 = v₀ := rfl
      have second : assignment 1 = v₁ := rfl
      refine ⟨assignment, first, second, ?_⟩
      simpa only [first, second] using edge
  exact (read left.generator x y leftX leftY).symm.trans
    ((sharp_devlin_indexed_truth_l left right sameReal indices φ closed z).trans
      (read right.generator x' y' rightX rightY))

/-- A common real determines the whole original class, including noncardinal
    coordinates. Both actual hulls supply matches. Membership preservation then
    makes the match relation pointwise the identity on the transitive (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))). -/
theoremₛ sharp_devlin_generator_eq_of_same_real_l
    {source₀ : Sharp_remarkable_source_m ZC ω κ₀} {source₁ : Sharp_remarkable_source_m ZC ω κ₁}
    (left : Sharp_remarkable_l_shift_m ZC source₀) (right : Sharp_remarkable_l_shift_m ZC source₁)
    (wf : WellFounded M.mem) (sameReal : source₀.real = source₁.real) :
    left.generator = right.generator := by
  let z := left.critical
  let matching := devlin_value_match_d (ZC := ZC) left.generator right.generator z
  have transfer {n : Nat} (indices : Fin n → ({i : M.Domain // M.IsOrdinal i})) (d : UnarySchema n) :
      (∃ x, ∀ t, d.denote ⟨left.generator ∘ indices, fun _ => z⟩ t ↔ t = x) ↔
      (∃ y, ∀ t, d.denote ⟨right.generator ∘ indices, fun _ => z⟩ t ↔ t = y) := by
    obtain ⟨φ, closed, read⟩ := sharp_devlin_unique_value_formula_l (l_model_ext_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) d
    exact (read _).symm.trans ((sharp_devlin_indexed_truth_l left right sameReal indices φ closed z).trans
      (read _))
  have hull {κ : M.Domain} {source : Sharp_remarkable_source_m ZC ω κ}
      (shift : Sharp_remarkable_l_shift_m ZC source) (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) :
      ∃ (n : Nat) (indices : Fin n → ({i : M.Domain // M.IsOrdinal i})) (d : UnarySchema n),
        ∀ t, d.denote ⟨shift.generator ∘ indices, fun _ => z⟩ t ↔ t = x := by
    obtain ⟨n, p, d, origin, unique⟩ := shift.generator_defines_l wf x
    obtain ⟨indices, rows⟩ := wt_collect_l origin
    exact ⟨n, indices, d, fun t => (sharp_schema_env_l d (funext rows) t).trans (unique t)⟩
  have totalLeft (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) : ∃ y, matching x y := by
    obtain ⟨n, indices, d, spec⟩ := hull left x
    obtain ⟨y, value⟩ := (transfer indices d).mp ⟨x, spec⟩
    exact ⟨y, n, indices, d, spec, value⟩
  have totalRight (y : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) : ∃ x, matching x y := by
    obtain ⟨n, indices, d, spec⟩ := hull right y
    obtain ⟨x, value⟩ := (transfer indices d).mpr ⟨y, spec⟩
    exact ⟨x, n, indices, d, value, spec⟩
  have wfL : WellFounded (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).mem := InvImage.wf (fun x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain => x.val) wf
  have equal (x : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) : ∀ y, matching x y → x = y := by
    induction x using wfL.induction with
    | h x ih =>
      intro y edge
      apply (l_model_ext_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).eq_of_same_members
      intro t
      constructor
      · intro tx
        obtain ⟨u, hit⟩ := totalLeft t
        have same := ih t tx u hit
        exact same.symm ▸ (sharp_devlin_matched_membership_l left right sameReal hit edge).mp tx
      · intro ty
        obtain ⟨u, hit⟩ := totalRight t
        have ux := (sharp_devlin_matched_membership_l left right sameReal hit edge).mpr ty
        exact ih u ux t hit ▸ ux
  funext i
  let d : UnarySchema 1 := { code := closedₛ Formula.extensionalEq .newest (.bound 1) }
  have seed (g : ({i : M.Domain // M.IsOrdinal i}) → (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) (t : (l_model_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))).Domain) :
      d.denote ⟨fun _ => g i, fun _ => z⟩ t ↔ t = g i :=
    (UnarySchema.denote_iff d _ _).trans (Formula.satisfies_extensionalEq_iff_eq (l_model_ext_l (ZF.models_kpi_l (ZFC.models_zf_l ZC))) _ _ _)
  exact equal (left.generator i) (right.generator i) ⟨1, fun _ => i, d, seed _, seed _⟩

end YesMetaZFC.SetTheory.InnerModel
