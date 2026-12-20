import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.KP.Iteration

/-! # 自然数载体上的规范下降列

将所有能留在无极小元子集中的点收集到同一集合。从最小编号起步，
每一步仍在这个集合内选择编号最小的关系前驱。
-/
namespace YesMetaZFC.SetTheory

open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}}

private set_predicate Wf_serial_subset_d / wf_serial_subset_m (X R Y) in M :=
  ⟪Y ⊆ X ∧ ∀ b ∈ Y, ∃ a ∈ Y, rd_entry0_sat_l(a,b,R)⟫

private set_predicate Wf_bad_point_d / wf_bad_point_m (X R x) in M :=
  ⟪∃ Y, Wf_serial_subset_d(X,R,Y) ∧ x ∈ Y⟫

private set_predicate Wf_bad_set_d / wf_bad_set_m (X R Y) in M :=
  ⟪∀ x, x ∈ Y ↔ Wf_bad_point_d(X,R,x)⟫

private set_predicate Wf_numeric_pred_d / wf_numeric_pred_m (Y R b a) in M :=
  ⟪a ∈ Y ∧ rd_entry0_sat_l(a,b,R) ∧ ∀ y ∈ a, y ∈ Y → ¬ rd_entry0_sat_l(y,b,R)⟫

variable (ext : Extensional M) in
/-- 可直接用于替代的下降列判据，固定起点和每个后继处的最小前驱。 -/
set_predicate Wf_least_numeric_descent_d / wf_least_numeric_descent_m (ω z X R f) in M using ext :=
  ⟪∃ Y a, Wf_bad_set_d(X,R,Y) ∧ a ∈ Y ∧ (∀ b ∈ a, b ∉ Y) ∧
    Fn0_d(ω,Y,f) ∧ rd_entry0_sat_l(z,a,f) ∧
    ∀ i ∈ ω, ∀ j ∈ ω, ∀ x ∈ Y, ∀ y ∈ Y, KP.succ0_sat_l(j,i) →
      rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) → Wf_numeric_pred_d(Y,R,x,y)⟫

variable (Z : M.Models ZF)

include Z in
private theorem wf_bad_set_exists_l (X R : M.Domain) : ∃ Y, Wf_bad_set_d X R Y := by
  obtainₛ Y, read := ⟪x ∈ X | Wf_bad_point_d(X,R,x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨Y, fun x => (read x).trans
    ⟨And.right, fun h => h.elim fun _ ⟨serial,hx⟩ => ⟨serial.1 x hx, h⟩⟩⟩

private theorem Wf_bad_set_d.serial_l {X R Y : M.Domain}
    (bad : Wf_bad_set_d X R Y) : Wf_serial_subset_d X R Y := by
  constructor
  · intro x hx
    obtain ⟨A, serial, hA⟩ := (bad x).mp hx
    exact serial.1 x hA
  · intro x hx
    obtain ⟨A, serial, hA⟩ := (bad x).mp hx
    obtain ⟨y, hy, edge⟩ := serial.2 x hA
    exact ⟨y, (bad y).mpr ⟨A, serial, hy⟩, edge⟩

private theorem Wf_bad_set_d.nonempty_l {X R Y : M.Domain}
    (bad : Wf_bad_set_d X R Y) (notWellFounded : ¬ Wf_rel_d X R) :
    ∃ a, M.mem a Y := by
  apply Classical.byContradiction
  intro empty
  apply notWellFounded
  intro A sub nonempty
  apply Classical.byContradiction
  intro noMinimal
  have serial : Wf_serial_subset_d X R A := by
    refine ⟨sub, fun b hb => ?_⟩
    apply Classical.byContradiction
    intro noPredecessor
    exact noMinimal ⟨b, hb, fun a ha edge => noPredecessor ⟨a, ha, edge⟩⟩
  obtain ⟨a, ha⟩ := nonempty
  exact empty ⟨a, (bad a).mpr ⟨A, serial, ha⟩⟩

include Z in
private theorem wf_numeric_least_l {ω Y : M.Domain} (hω : M.IsOmega ω)
    (sub : M.MemberSubset Y ω) (nonempty : ∃ a, M.mem a Y) :
    ∃ a, M.mem a Y ∧ ∀ b, M.mem b a → ¬ M.mem b Y := by
  have ord := hω.isOrdinal (ZF.modelsKP Z)
  obtain ⟨a, ha, least⟩ := ord.least_eq_l Z.1 sub nonempty
  refine ⟨a, ha, fun b ba hb => ?_⟩
  rcases least b hb with eq | ab
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (eq.symm ▸ ba)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) a ((ord.mem (sub a ha)).transitive b ba a ab)

include Z in
private theorem wf_numeric_minima_eq_l {ω a b : M.Domain} (ord : M.IsOrdinal ω)
    (ha : M.mem a ω) (hb : M.mem b ω) (notAB : ¬ M.mem a b) (notBA : ¬ M.mem b a) :
    a = b := by
  rcases ord.compare_eq_l Z.1 ha hb with eq | ab | ba
  · exact eq
  · exact (notAB ab).elim
  · exact (notBA ba).elim

include Z in
private theorem wf_numeric_pred_exists_l {ω X Y R b : M.Domain}
    (hω : M.IsOmega ω) (sub : M.MemberSubset Y ω) (serial : Wf_serial_subset_d X R Y)
    (hb : M.mem b Y) : ∃ a, Wf_numeric_pred_d Y R b a := by
  obtainₛ C, read := ⟪a ∈ Y | rd_entry0_sat_l(a,b,R)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨v, hv, edge⟩ := serial.2 b hb
  obtain ⟨a, ha, least⟩ := wf_numeric_least_l Z hω (fun a h => sub a ((read a).mp h).1)
    ⟨v, (read v).mpr ⟨hv, edge⟩⟩
  exact ⟨a, ((read a).mp ha).1, ((read a).mp ha).2,
    fun y ya hy e => least y ya ((read y).mpr ⟨hy, e⟩)⟩

include Z in
private theorem wf_numeric_pred_unique_l {ω Y R b a c : M.Domain}
    (ord : M.IsOrdinal ω) (sub : M.MemberSubset Y ω)
    (left : Wf_numeric_pred_d Y R b a) (right : Wf_numeric_pred_d Y R b c) :
    a = c :=
  wf_numeric_minima_eq_l Z ord (sub a left.1) (sub c right.1)
    (fun h => right.2.2 a h left.1 left.2.1) (fun h => left.2.2 c h right.1 right.2.1)

/-- 规范下降列的每一步都是原关系的边，整条图仍取值于原载体。 -/
theorem Wf_least_numeric_descent_d.descent_l {ω z X R f : M.Domain}
    (run : Wf_least_numeric_descent_d ω z X R f) :
    Fn0_d ω X f ∧ Wf_desc_d R f := by
  obtain ⟨Y, _, bad, _, _, ff, _, step⟩ := run
  refine ⟨ff.mono_target_l bad.serial_l.1, fun i j x y succ ix jy => ?_⟩
  obtain ⟨hi,hx⟩ := ff.bound_l ix
  obtain ⟨hj,hy⟩ := ff.bound_l jy
  exact (step i hi j hj x hx y hy succ ix jy).2.1

include Z in
/-- 两条规范下降图从同一点出发，且在内部自然数的每个后继处取同一前驱。 -/
theorem Wf_least_numeric_descent_d.unique_l {ω z X R f g : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (numbered : M.MemberSubset X ω)
    (left : Wf_least_numeric_descent_d ω z X R f)
    (right : Wf_least_numeric_descent_d ω z X R g) : f = g := by
  obtain ⟨Y, a, bad, ha, leastA, ff, za, stepF⟩ := left
  obtain ⟨Y', b, bad', hb, leastB, gg, zb, stepG⟩ := right
  have sameSet := Z.1.eq_of_same_members Y Y' (fun x => (bad x).trans (bad' x).symm)
  subst Y'
  have sub : M.MemberSubset Y ω := fun x hx => numbered x (bad.serial_l.1 x hx)
  have ord := hω.isOrdinal (ZF.modelsKP Z)
  have ab : a = b := wf_numeric_minima_eq_l Z ord (sub a ha) (sub b hb)
    (fun h => leastB a h ha) (fun h => leastA b h hb)
  subst b
  have fFn := fn0_function_l (ZF.modelsKP Z) ff
  have gFn := fn0_function_l (ZF.modelsKP Z) gg
  let ρ : Env M 3 := ⟨fun i => [Y, f, g].get i, fun _ => z⟩
  let φ : UnarySchema 3 := {
    code := closedₛ Formula.forallMem (.bound 1) <| Formula.forallMem (.bound 2) <|
      .imp (rd_entry0_m (.bound 2) (.bound 1) (.bound 4)) <|
        .imp (rd_entry0_m (.bound 2) .newest (.bound 5))
          (Formula.extensionalEq (.bound 1) .newest) }
  have agree i : φ.denote ρ i ↔ ∀ x, M.mem x Y → ∀ y, M.mem y Y →
      Rd_entry_d i x f → Rd_entry_d i y g → x = y := by
    simp only [φ, schema_eval, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have same i (hi : M.mem i ω) : ∀ x, M.mem x Y → ∀ y, M.mem y Y →
      Rd_entry_d i x f → Rd_entry_d i y g → x = y := by
    apply (agree i).mp
    refine_balance [hω.induction, ZF.separates_l Z]
    · intro o ho
      apply (agree o).mpr
      intro x _ y _ ox oy
      have eq := Z.1.eq_of_same_members o z (fun t => iff_of_false (ho t) (empty t))
      subst o
      exact (fFn.1.2 z x a ox za).trans (gFn.1.2 z y a oy zb).symm
    · intro i' hi' ih j succ
      apply (agree j).mpr
      intro x hx y hy jx jy
      obtain ⟨v, hv, iv⟩ := ff.2.1 i' hi'
      obtain ⟨w, hw, iw⟩ := gg.2.1 i' hi'
      have eq := (agree i').mp ih v hv w hw iv iw
      subst w
      have hj := (ff.bound_l jx).1
      exact wf_numeric_pred_unique_l Z ord sub
        (stepF i' hi' j hj v hv x hx succ iv jx) (stepG i' hi' j hj v hv y hy succ iw jy)
  apply fFn.1.1.eq_of_pairMember_iff Z.1 gFn.1.1
  intro i x
  constructor
  · intro ix
    obtain ⟨hi,hx⟩ := ff.bound_l ix
    obtain ⟨y,hy,iy⟩ := gg.2.1 i hi
    exact (same i hi x hx y hy ix iy).symm ▸ iy
  · intro ix
    obtain ⟨hi,hx⟩ := gg.bound_l ix
    obtain ⟨y,hy,iy⟩ := ff.2.1 i hi
    exact (same i hi y hy x hx iy ix) ▸ iy

include Z in
/-- 在 ZF 内，每个不良基的自然数关系都有唯一的规范下降图。 -/
theorem wf_least_numeric_descent_exists_unique_l {ω z X R : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (numbered : M.MemberSubset X ω) :
    (¬ Wf_rel_d X R) ↔ ∃ f, Wf_least_numeric_descent_d ω z X R f ∧
      ∀ g, Wf_least_numeric_descent_d ω z X R g → g = f := by
  constructor
  · intro notWellFounded
    obtain ⟨Y, bad⟩ := wf_bad_set_exists_l Z X R
    have serial := bad.serial_l
    have sub : M.MemberSubset Y ω := fun x hx => numbered x (serial.1 x hx)
    obtain ⟨a, ha, least⟩ := wf_numeric_least_l Z hω sub (bad.nonempty_l notWellFounded)
    obtainₛ P, fn, read := ⟪b ∈ Y ↦ x ∈ Y | Wf_numeric_pred_d(Y,R,b,x)⟫ using (kp_pair_l (ZF.modelsKP Z))
    case total => exact fun b hb => wf_numeric_pred_exists_l Z hω sub serial hb
    case unique => exact fun _ _ _ _ h g => wf_numeric_pred_unique_l Z (hω.isOrdinal (ZF.modelsKP Z)) sub h g
    case bound => exact fun _ _ _ h => h.1
    obtain ⟨f, ff, start, step⟩ := kp_iterate_l (ZF.modelsKP Z) (ZF.separates_l Z) hω empty ha
      (fn0_of_function_l (ZF.modelsKP Z) fn)
    have run : Wf_least_numeric_descent_d ω z X R f :=
      ⟨Y, a, bad, ha, least, ff, start, fun i _ j _ x _ y _ s ix jy =>
        ((read x y).mp (step i j x y s ix jy)).2⟩
    exact ⟨f, run, fun _ other => other.unique_l Z hω empty numbered run⟩
  · rintro ⟨f, run, _⟩ wf
    obtain ⟨ff, desc⟩ := run.descent_l
    exact wf_no_desc_l Z hω wf ff desc

end YesMetaZFC.SetTheory
