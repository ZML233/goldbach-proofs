import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.RemarkableBits

/-! # Recovering the remarkable implications of the actual pure-formula real -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {X : M.Domain} {hn : Nonempty {x // M.mem x X}}

/-- The signed remarkable implications are read on the same increasing
    enumeration of a transitive source. The premise of a bit already gives a
    member of its first tail coordinate. This puts the same empty default
    extracted from that premise below the coordinate. -/
theoremₛ Sharp_pure_real_d.remarkable_code_of_tail_l
    {ω c R B H D θ E T : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (bX : M.mem B X)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H) (cover : M.MemberSubset ω θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (remarkable : SharpRemarkable_d (kp_pair_l (ZF.modelsKP Z)) ω T (fun x : ((rt_model_l X hn)).Domain => M.mem x.val H)) :
    Sharp_remarkable_formula_code_d Z ω T D := by
  intro r n t
  let k := n + 1
  let d := r + k + k
  let head (i : Fin r) : Fin d := (i.castAdd k).castAdd k
  let early (i : Fin k) : Fin d := (i.natAdd r).castAdd k
  let late (i : Fin k) : Fin d := i.natAdd (r + k)
  let first (i : Fin (r + k)) : Fin d := i.castAdd k
  let second : Fin (r + k) → Fin d := Fin.addCases head late
  let bottom : ((rt_model_l X hn)).Domain := ⟨B, bX⟩
  have available (i : Fin d) : ∃ x : ((rt_model_l X hn)).Domain, M.mem x.val H ∧
      ∀ j, Num_d i.val j → Rd_entry_d j x.val E := by
    obtain_dep ⟨j, hj⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨x, xH, edge⟩ := en.2.2 j (cover j (num_mem_l Z.1 hw hj))
    exact ⟨⟨x, sub x xH⟩, xH, fun q hq => (num_unique_l Z.1 hj hq) ▸ edge⟩
  obtain_dep ⟨p, rows⟩ := wt_collect_l available
  let ρ : Env ((rt_model_l X hn)) d := ⟨p, fun _ => bottom⟩
  have reads (i : Fin d) (j : M.Domain) (hj : Num_d i.val j) :
      Rd_entry_d j (ρ.bound i).val E := (rows i).2 j hj
  have ordinal (i : Fin d) : M.IsOrdinal (p i).val := by
    obtain_dep ⟨j, hj⟩ := num_exists_l (ZF.modelsKP Z) i.val
    exact inc.1.2 j (cover j (num_mem_l Z.1 hw hj)) _ (reads i j hj)
  have order (i j : Fin d) (ij : i.val < j.val) : ((rt_model_l X hn)).mem (p i) (p j) := by
    obtain_dep ⟨q, hq⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨s, hs⟩ := num_exists_l (ZF.modelsKP Z) j.val
    exact inc.2 q (cover q (num_mem_l Z.1 hw hq)) s (cover s (num_mem_l Z.1 hw hs))
      (num_lt_l Z.1 hq hs ij) _ _ (reads i q hq) (reads j s hs)
  have firstRead : ρ.bound ∘ first = Fin.addCases (p ∘ head) (p ∘ early) := by
    funext i
    refine Fin.addCases (motive := fun j =>
      (ρ.bound ∘ first) j = Fin.addCases (p ∘ head) (p ∘ early) j) ?_ ?_ i
    · intro j
      simp only [ρ, first, head, Function.comp_apply, Fin.addCases_left]
    · intro j
      simp only [ρ, first, early, Function.comp_apply, Fin.addCases_right]
  have secondRead : ρ.bound ∘ second = Fin.addCases (p ∘ head) (p ∘ late) := by
    funext i
    refine Fin.addCases (motive := fun j =>
      (ρ.bound ∘ second) j = Fin.addCases (p ∘ head) (p ∘ late) j) ?_ ?_ i
    · intro j
      simp only [ρ, second, head, Function.comp_apply, Fin.addCases_left]
    · intro j
      simp only [ρ, second, late, Function.comp_apply, Fin.addCases_right]
  have headLow (i : Fin r) : ((rt_model_l X hn)).mem (p (head i)) (p (early 0)) := by
    apply order
    change i.val < r + 0
    simpa only [Nat.add_zero] using i.isLt
  have earlyOrder (i j : Fin k) (ij : i.val < j.val) :
      ((rt_model_l X hn)).mem (p (early i)) (p (early j)) := order _ _ (Nat.add_lt_add_left ij r)
  have lateOrder (i j : Fin k) (ij : i.val < j.val) :
      ((rt_model_l X hn)).mem (p (late i)) (p (late j)) := order _ _ (Nat.add_lt_add_left ij (r + k))
  have separated (i j : Fin k) : ((rt_model_l X hn)).mem (p (early i)) (p (late j)) := by
    apply order
    change r + i.val < r + k + j.val
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt r) (Nat.le_add_right _ _)
  let ext := rt_model_ext_l Z.1 tr hn
  have truth (φ : Formula 0 d) (closed : φ.FreeClosed) :=
    code.formula_truth_l Z hw source sub bX ind cover en inc φ closed ρ reads
  change Sharp_formula_truth_d Z ω D (sharp_term_below_m (kp_pair_l (ZF.modelsKP Z)) t first (early 0)) →
    Sharp_formula_truth_d Z ω D (sharp_term_same_m (kp_pair_l (ZF.modelsKP Z)) t first second)
  have belowClosed : (sharp_term_below_m (kp_pair_l (ZF.modelsKP Z)) t first (early 0)).FreeClosed :=
    ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl),
      st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) t _ _ _ (fun _ => rfl) rfl rfl, rfl, rfl⟩
  have sameClosed : (sharp_term_same_m (kp_pair_l (ZF.modelsKP Z)) t first second).FreeClosed :=
    ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl),
      st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) t _ _ _ (fun _ => rfl) rfl rfl,
      st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) t _ _ _ (fun _ => rfl) rfl rfl⟩
  let emptyIn (e : ((rt_model_l X hn)).Domain) :=
    (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push e) (source_core_l (Formula.isEmpty .newest))
  let valueIn (s : Fin (r + k) → Fin d) (e x : ((rt_model_l X hn)).Domain) :=
    (Definitional.Semantics.satisfies Semantics.interpretation) ((ρ.push e).push x)
      (st_term_m (kp_pair_l (ZF.modelsKP Z)) t (fun i => .bound (s i).succ.succ) (.bound 1) .newest)
  have termRead (s : Fin (r + k) → Fin d) (e x : ((rt_model_l X hn)).Domain) :
      valueIn s e x ↔ St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound ∘ s) e t x :=
    st_term_native_sat_l (kp_pair_l (ZF.modelsKP Z)) ext t ((ρ.push e).push x) _ _ _
  intro bit
  have premise : ∃ e : ((rt_model_l X hn)).Domain, emptyIn e ∧ ∃ x : ((rt_model_l X hn)).Domain,
      valueIn first e x ∧ ((rt_model_l X hn)).mem x (p (early 0)) := (truth _ belowClosed).mp bit
  obtain_dep ⟨e, he, x, value, below⟩ := premise
  have eEmpty : ∀ y : ((rt_model_l X hn)).Domain, ¬ ((rt_model_l X hn)).mem y e :=
    (Formula.satisfies_isEmpty_iff (ρ.push e) .newest).mp ((source_core_sat_l _ _).mp he)
  have eEmptyInM : ∀ y, ¬ M.mem y e.val :=
    fun y hy => eEmpty ⟨y, tr e.val e.property y hy⟩ hy
  have defaultLow : ((rt_model_l X hn)).mem e (p (early 0)) :=
    (ordinal (early 0)).empty_mem_of_nonempty (ZF.modelsKP Z) ⟨x.val, below⟩ eEmptyInM
  have moved := @remarkable r n (p ∘ head) (p ∘ early) (p ∘ late) t
    (fun i => (rows (early i)).1) (fun i => (rows (late i)).1)
    earlyOrder lateOrder separated headLow e x defaultLow below
    (firstRead ▸ (termRead first e x).mp value)
  apply (truth _ sameClosed).mpr
  change ∃ e : ((rt_model_l X hn)).Domain, emptyIn e ∧ ∃ x : ((rt_model_l X hn)).Domain,
    valueIn first e x ∧ valueIn second e x
  exact ⟨e, he, x, value, (termRead second e x).mpr (secondRead.symm ▸ moved.1)⟩

end YesMetaZFC.SetTheory.InnerModel
