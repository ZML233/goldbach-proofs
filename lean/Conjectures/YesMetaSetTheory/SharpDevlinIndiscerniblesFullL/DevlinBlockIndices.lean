import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Ord.Arithmetic.Normal

/-! # Devlin V.2.16(c) 的有限坐标分块 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ sharp_devlin_normal_closed_l {θ : M.Domain} (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ)
    (ψ : BinarySchema 1) (ρ : Env M 1) (normal : M.IsNormalOrdinalFunction (ψ.denote ρ))
    (start : ∀ u x, (∀ z, ¬ M.mem z u) → ψ.denote ρ u x → M.mem x θ)
    (step : ∀ u v x y, M.IsOrdinal u → M.SuccessorOf v u → ψ.denote ρ u x →
      ψ.denote ρ v y → M.mem x θ → M.mem y θ)
    {a x : M.Domain} (aθ : M.mem a θ) (ax : ψ.denote ρ a x) : M.mem x θ := by
  let oθ := reg.isCardinal.1
  let params : Definitional.TermVector 1 4 := Definitional.TermVector.singleton (.bound 3)
  let rel : Formula 1 4 := Formula.related ψ params (.bound 1) .newest
  have paramsClosed : params.FreeClosed :=
    (Definitional.TermVector.singleton_freeClosed (.bound 3 : Term 4)).mpr rfl
  have relClosed : rel.FreeClosed :=
    Formula.related_freeClosed_of_closed ψ params _ _ paramsClosed rfl rfl
  let body : Formula 1 3 := .imp (.mem .newest (.bound 1))
    (.forallE (.imp rel (.mem .newest (.bound 2))))
  have bodyClosed : body.FreeClosed := ⟨⟨rfl, rfl⟩, relClosed, rfl, rfl⟩
  let χ : UnarySchema 2 := { code := closedₛ[bodyClosed] body }
  let ξ := ρ.push θ
  have denote u : χ.denote ξ u ↔ M.mem u θ → ∀ y, ψ.denote ρ u y → M.mem y θ := by
    refine (UnarySchema.read_open body bodyClosed ξ u).trans ?_
    change Formula.satisfies (ξ.push u) (.imp _ (.forallE (.imp rel _))) ↔ _
    refine (Formula.satisfies_imp_iff (ξ.push u) _ _).trans (imp_congr Iff.rfl ?_)
    refine (Formula.satisfies_forall_iff (ξ.push u) _).trans (forall_congr' fun y => ?_)
    let η := (ξ.push u).push y
    have align : params.evalEnv η = ρ := by
      rw [Env.mk.injEq]
      exact ⟨funext (fun i => Fin.cases rfl (fun j => j.elim0) i), rfl⟩
    have read : Formula.satisfies η rel ↔ ψ.denote ρ u y := by
      unfold rel
      rw [Formula.satisfies_related_iff, align]
      rfl
    exact (Formula.satisfies_imp_iff η rel _).trans (imp_congr read Iff.rfl)
  let pred (u : M.Domain) := M.mem u θ → ∀ y, ψ.denote ρ u y → M.mem y θ
  have below : pred a := by
    apply (oθ.mem aθ).induction pred
    · obtain ⟨D, hD⟩ := ZF.separation_exists_d Z χ.neg ξ a
      exact ⟨D, fun u => (hD u).trans (and_congr_right fun _ => (UnarySchema.denote_neg χ ξ u).trans (not_congr (denote u)))⟩
    · intro u ou ih uθ y uy
      rcases ou.classify Z.1 with empty | ⟨v, ov, succ⟩ | lim
      · exact start u y empty uy
      · obtain_dep ⟨w, vw, _⟩ := normal.1.1 v ov
        exact step v u w y ov succ vw uy
          (ih v succ.predecessor_mem (oθ.transitive u uθ v succ.predecessor_mem) w vw)
      · have prev (v w : M.Domain) (vu : M.mem v u) (vw : ψ.denote ρ v w) : M.mem w θ :=
          ih v vu (oθ.transitive u uθ v vu) w vw
        obtain_dep ⟨f, fn, row⟩ := ZF.exists_setFunctionFromTo_of_denote Z (kp_pair_l (ZF.modelsKP Z)) ψ ρ (source := u) (target := θ)
          (fun v vu => (normal.1.1 v (ou.mem vu)).imp fun _ h => h.1)
          (fun v vu w z vw vz => by
            obtain_dep ⟨_, _, unique⟩ := normal.1.1 v (ou.mem vu)
            exact (unique w vw).trans (unique z vz).symm) prev
        obtain_dep ⟨β, bθ, reduced⟩ := ZF.ord_range_bound_l (kp_pair_l (ZF.modelsKP Z)) Z reg uθ
          (ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)) fn
        obtain_dep ⟨R, range, union⟩ := normal.2.2 u y ⟨lim, uy⟩
        apply ordinal_down_l (ZF.modelsKP Z) (normal.1.2 u y ou uy) oθ (b := β) ?_ bθ
        intro w wy
        obtain_dep ⟨v, vR, wv⟩ := (union w).mp wy
        obtain_dep ⟨j, ju, jv⟩ := (range v).mp vR
        exact (oθ.mem bθ).transitive v (reduced.output_mem_of_pairMember ((row j v).mpr ⟨ju, jv⟩)) w wv
  exact below aθ x ax

private theoremₛ sharp_devlin_finite_add_closed_l {ω θ n a x : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (wθ : M.mem ω θ) (nw : M.mem n ω) (aθ : M.mem a θ)
    (sum : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) x n a) : M.mem x θ := by
  let ψ := BinarySchema.ordinalAddition kpair_convention_l
  let ρ : Env M 1 := ⟨fun _ => n, fun _ => n⟩
  have read u v : ψ.denote ρ u v ↔ M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) v n u :=
    BinarySchema.denote_ordinalAddition_iff (kp_pair_l (ZF.modelsKP Z)) Z.1 ρ u v
  have rel : ψ.denote ρ = fun u v => M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) v n u :=
    funext fun u => funext fun v => propext (read u v)
  have normal : M.IsNormalOrdinalFunction (ψ.denote ρ) := by
    rw [rel]
    exact ZF.ordinalAddition_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) ((hw.isOrdinal (ZF.modelsKP Z)).mem nw)
  refine sharp_devlin_normal_closed_l Z reg ψ ρ normal ?_ ?_ aθ ((read a x).mpr sum)
  · intro u y empty uy
    have yn := (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mp ((read u y).mp uy)
    exact yn.symm ▸ reg.isCardinal.1.transitive ω wθ n nw
  · intro u v y z ou next uy vz yθ
    obtain_dep ⟨q, uq, zs⟩ := (ZF.ordinalAddition_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ou next).mp ((read v z).mp vz)
    obtain_dep ⟨_, _, unique⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) n ou
    have eq : q = y := (unique q uq).trans (unique y ((read u y).mp uy)).symm
    subst q
    obtain_dep ⟨b, bθ, yb⟩ := reg.isLimitOrdinal.2.2 y yθ
    let oθ := reg.isCardinal.1
    exact ordinal_down_l (ZF.modelsKP Z) (KP.successor_isOrdinal (ZF.modelsKP Z) (oθ.mem yθ) zs) oθ
      (fun w wz => ((zs w).mp wz).elim ((oθ.mem bθ).transitive y yb w)
        (fun same => (Z.1.eq_of_same_members w y same).symm ▸ yb)) bθ

private theoremₛ sharp_devlin_finite_mul_closed_l {ω θ n a x : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (wθ : M.mem ω θ) (nw : M.mem n ω)
    (positive : ∃ z, M.mem z n) (aθ : M.mem a θ) (prod : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) x n a) : M.mem x θ := by
  let ψ := BinarySchema.ordinalMultiplication kpair_convention_l
  let ρ : Env M 1 := ⟨fun _ => n, fun _ => n⟩
  have read u v : ψ.denote ρ u v ↔ M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) v n u :=
    BinarySchema.denote_ordinalMultiplication_iff (kp_pair_l (ZF.modelsKP Z)) Z.1 ρ u v
  have rel : ψ.denote ρ = fun u v => M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) v n u :=
    funext fun u => funext fun v => propext (read u v)
  have on := (hw.isOrdinal (ZF.modelsKP Z)).mem nw
  have normal : M.IsNormalOrdinalFunction (ψ.denote ρ) := by
    rw [rel]
    exact ZF.ordinalMultiplication_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) on positive
  refine sharp_devlin_normal_closed_l Z reg ψ ρ normal ?_ ?_ aθ ((read a x).mpr prod)
  · intro u y empty uy
    have h := (ZF.ordinalMultiplication_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) on empty).mp ((read u y).mp uy)
    exact reg.isCardinal.1.transitive ω wθ y (hw.empty_mem_l Z.1 h)
  · intro u v y z ou next uy vz yθ
    obtain_dep ⟨q, uq, add⟩ := (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) on ou next).mp ((read v z).mp vz)
    obtain_dep ⟨_, _, unique⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) n ou
    have eq : q = y := (unique q uq).trans (unique y ((read u y).mp uy)).symm
    exact ZF.oa_finite_bound_l Z (kp_pair_l (ZF.modelsKP Z)) hw reg.isLimitOrdinal yθ nw (eq ▸ add)

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- The `j`th index in the `i`th block after an initial tuple of length `r`. -/
set_predicate Devlin_block_index_d / devlin_block_index_m (r width i j x) in M using J, ext :=
  ⟪∃ p q, Formula.satisfies_isOrdinalMultiplication_iff(p,width,i) ∧
    Formula.satisfies_isOrdinalAddition_iff(q,p,j) ∧ Formula.satisfies_isOrdinalAddition_iff(x,r,q)⟫

/-- Each actual position is in the original enumeration domain and is unique. -/
theoremₛ sharp_devlin_block_index_exists_l {ω θ r width i j : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (wθ : M.mem ω θ)
    (rw : M.mem r ω) (ww : M.mem width ω) (jw : M.mem j width) (iθ : M.mem i θ) :
    ∃ x, M.mem x θ ∧ Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) r width i j x ∧
      ∀ y, Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) r width i j y → y = x := by
  let ow := hw.isOrdinal (ZF.modelsKP Z)
  have oi := reg.isCardinal.1.mem iθ
  have wj := ow.transitive width ww j jw
  obtain_dep ⟨p, mul, up⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) width oi
  have pθ := sharp_devlin_finite_mul_closed_l Z hw reg wθ ww ⟨j, jw⟩ iθ mul
  obtain_dep ⟨q, add, uq⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) p (ow.mem wj)
  have qθ := ZF.oa_finite_bound_l Z (kp_pair_l (ZF.modelsKP Z)) hw reg.isLimitOrdinal pθ wj add
  obtain_dep ⟨x, sum, ux⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) r (reg.isCardinal.1.mem qθ)
  refine ⟨x, sharp_devlin_finite_add_closed_l Z hw reg wθ rw qθ sum, ⟨p, q, mul, add, sum⟩, ?_⟩
  rintro y ⟨p', q', m, a, s⟩
  have ep := up p' m
  subst p'
  have eq := uq q' a
  subst q'
  exact ux y s

/-- The fixed original initial tuple lies below each block. -/
theoremₛ sharp_devlin_block_above_prefix_l {ω θ r width i j a x : M.Domain}
    (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ) (rw : M.mem r ω) (ww : M.mem width ω)
    (iθ : M.mem i θ) (jw : M.mem j width) (ar : M.mem a r)
    (block : Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) r width i j x) : M.mem a x := by
  let ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨p, q, mul, add, sum⟩ := block
  have op := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem ww) (oθ.mem iθ) mul
  have oq := ZF.ordinalAddition_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) op ((ow.mem ww).mem jw) add
  exact ZF.ordinalAddition_left_member_mem_value Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem rw) oq ar sum

/-- Positions in a block are increasing, and earlier blocks precede later blocks. -/
theoremₛ sharp_devlin_block_index_order_l {ω θ r width i l j m x y : M.Domain}
    (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ) (rw : M.mem r ω) (ww : M.mem width ω)
    (iθ : M.mem i θ) (lθ : M.mem l θ) (jw : M.mem j width) (mw : M.mem m width)
    (before : M.mem i l ∨ (i = l ∧ M.mem j m))
    (left : Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) r width i j x) (right : Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) r width l m y) : M.mem x y := by
  let ow := hw.isOrdinal (ZF.modelsKP Z)
  let od := ow.mem ww
  let oi := oθ.mem iθ
  let ol := oθ.mem lθ
  obtain_dep ⟨p, q, mul, add, sum⟩ := left
  obtain_dep ⟨p', q', mul', add', sum'⟩ := right
  have op := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) od oi mul
  have op' := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) od ol mul'
  have oq := ZF.ordinalAddition_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) op (od.mem jw) add
  have oq' := ZF.ordinalAddition_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) op' (od.mem mw) add'
  apply ZF.ordinalAddition_isIncreasingOnOrdinals Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem rw) q q' oq oq' ?_ x y sum sum'
  rcases before with il | ⟨rfl, jm⟩
  · exact ZF.ordinalMultiplication_block_lt_of_index_mem Z (kp_pair_l (ZF.modelsKP Z)) od ⟨j, jw⟩ oi ol il
      mul mul' jw mw add add'
  · obtain_dep ⟨_, _, eq⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) width oi
    have pp' : p = p' := (eq p mul).trans (eq p' mul').symm
    exact ZF.ordinalAddition_isIncreasingOnOrdinals Z (kp_pair_l (ZF.modelsKP Z)) op j m (od.mem jw) (od.mem mw) jm q q' add
      (pp'.symm ▸ add')

/-- The first position of block `ω` is the original coordinate at index `ω`. -/
theoremₛ sharp_devlin_block_omega_first_l {ω r width zero x : M.Domain}
    (hw : M.IsOmega ω) (rw : M.mem r ω) (ww : M.mem width ω) (positive : ∃ t, M.mem t width)
    (empty : ∀ z, ¬ M.mem z zero) (block : Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) r width ω zero x) : x = ω := by
  let ow := hw.isOrdinal (ZF.modelsKP Z)
  let lim := hw.isLimitOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨p, q, mul, add, sum⟩ := block
  have pω : p = ω := by
    rcases ZF.ordinalMultiplication_right_eq_or_mem Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem ww) positive ow mul with eq | wp
    · exact eq.symm
    · obtain_dep ⟨R, range, union⟩ := (ZF.ordinalMultiplication_limit_iff Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem ww) lim).mp mul
      obtain_dep ⟨v, vR, wv⟩ := (union ω).mp wp
      obtain_dep ⟨j, jw, jv⟩ := (range v).mp vR
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) ω (ow.transitive v (ZF.ordinalMultiplication_mem_omega Z (kp_pair_l (ZF.modelsKP Z)) hw ww jw jv) ω wv)).elim
  have qω : q = ω := ((ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mp add).trans pω
  subst q
  rcases ZF.ordinalAddition_right_eq_or_mem Z (kp_pair_l (ZF.modelsKP Z)) (ow.mem rw) ow sum with eq | wx
  · exact eq.symm
  · obtain_dep ⟨R, range, union⟩ := (ZF.ordinalAddition_limit_iff Z (kp_pair_l (ZF.modelsKP Z)) lim).mp sum
    obtain_dep ⟨v, vR, wv⟩ := (union ω).mp wx
    obtain_dep ⟨j, jw, jv⟩ := (range v).mp vR
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) ω (ow.transitive v (ZF.ordinalAddition_mem_omega Z (kp_pair_l (ZF.modelsKP Z)) hw rw jw jv) ω wv)).elim

end YesMetaZFC.SetTheory.InnerModel
