import Conjectures.YesMetaSetTheory.SharpLInternalTailNonconstructibility.PureFormulaTruth
import YesMetaZFC.Model.SetTheory.EM.TailRegression
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # Finite diagrams of ordinal indiscernibles from a pure formula real -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {X : M.Domain} {hn : Nonempty {x // M.mem x X}}

/-- The predicate decoded from the real gives the truth on any standard
increasing tuple of the original indiscernibles. -/
theoremₛ Sharp_pure_real_d.formula_truth_on_tuple_l
    {ω c R B u H D κ θ E : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (sub : M.MemberSubset H X) (uX : M.mem u X)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    (ord : M.IsOrdinal κ) (cap : M.MemberSubset H κ)
    (κX : M.MemberSubset κ X) (BX : M.MemberSubset B X)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    {d : Nat} (φ : Formula 0 d) (closed : φ.FreeClosed)
    (a : Fin d → ((rt_model_l X hn)).Domain) (aH : ∀ i, M.mem (a i).val H)
    (grow : ∀ i j, i < j → M.mem (a i).val (a j).val) (z : ((rt_model_l X hn)).Domain) :
    Sharp_formula_truth_d Z ω D φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation
        (⟨a, fun _ => z⟩ : Env ((rt_model_l X hn)) d) φ := by
  obtain_dep ⟨w, hw'⟩ := num_exists_l (ZF.modelsKP Z) d
  have ww := num_mem_l Z.1 hw hw'
  have wk : M.MemberSubset w θ := fun j hj => cover j ((hw.isOrdinal (ZF.modelsKP Z)).transitive w ww j hj)
  obtain_dep ⟨L, s, _, inside, cut, bij, si⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.members_areOrdinals (ZF.modelsKP Z) w ww) wk en inc
  obtain_dep ⟨v, vs, vL⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hw' bij.1.1
  let b (i : Fin d) : ((rt_model_l X hn)).Domain := ⟨v i, sub _ (inside _ (vL i))⟩
  have bH i : M.mem (b i).val H := inside _ (vL i)
  have localEdge (i : Fin d) (j : M.Domain) (hj : Num_d i.val j) : Rd_entry_d j (b i).val s :=
    (vs.entries j _).mpr ⟨i, hj, rfl⟩
  have origin := code.formula_truth_l Z hw source sub uX ind cover en inc φ closed
    (⟨b, fun _ => z⟩ : Env ((rt_model_l X hn)) d)
    (fun i j hj => ((cut.2 j (b i).val).mp (localEdge i j hj)).2)
  have bInc (i j : Fin d) (ij : i < j) : M.mem (b i).val (b j).val := by
    obtain_dep ⟨p, hp⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨q, hq⟩ := num_exists_l (ZF.modelsKP Z) j.val
    exact si.2 p (num_lt_l Z.1 hp hw' i.isLt) q (num_lt_l Z.1 hq hw' j.isLt)
      (num_lt_l Z.1 hp hq ij) _ _ (localEdge i p hp) (localEdge j q hq)
  let slot (i : Fin d) : Fin (d + 0 + 1) := (i.castAdd 0).castSucc
  let ψ := (pure_raise_m φ).rename slot
  have ψc : ψ.FreeClosed := (Definitional.Formula.freeClosed_rename slot _).mpr (pure_raise_closed_l φ closed)
  let emptyTuple : Fin 0 → M.Domain := Fin.elim0
  have read (v : Fin d → ((rt_model_l X hn)).Domain) :
      Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 (fun i => (v i).val) emptyTuple u
          (fun i => (v i).property) (fun i => i.elim0) uX) ψ ↔
        Definitional.Semantics.satisfies Semantics.interpretation (⟨v, fun _ => z⟩ : Env ((rt_model_l X hn)) d) φ := by
    let η := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1 (fun i => (v i).val) emptyTuple u
      (fun i => (v i).property) (fun i => i.elim0) uX
    let ρ : Env ((rt_model_l X hn)) d := ⟨v, fun _ => z⟩
    let τ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) d := ⟨v, fun _ => z⟩
    have slots : (Env.reindex η slot).bound = τ.bound := by
      funext i
      apply Subtype.ext
      change Pr_values_l (fun i => (v i).val) emptyTuple u (slot i) = (v i).val
      simp only [slot, Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_left]
    change Formula.satisfies η ψ ↔ _
    exact (Formula.satisfies_rename η slot (pure_raise_m φ)).trans
      ((Formula.closed_env_l (pure_raise_m φ) (pure_raise_closed_l φ closed) slots).trans
        ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source hn (pure_raise_m φ) ρ).symm.trans (pure_raise_sat_l φ ρ)))
  have same := Mc_indiscernible_d.standard_l (M := M) Z (R := R)
    hw ord source.1 κX BX uX cap ind ψ ψc
    (fun i => (b i).val) (fun i => (a i).val) emptyTuple bH aH (fun i => i.elim0) bInc grow
  exact origin.trans ((read b).symm.trans (same.trans (read a)))

/-- One closed formula instance on ordered ordinal names. Arity zero represents
a sentence, and the supports of distinct instances may overlap. -/
structure Sharp_formula_instance_m (α : M.Domain) where
  arity : Nat
  formula : Formula 0 arity
  closed : formula.FreeClosed
  names : Fin arity → {x // M.mem x α}
  increasing : ∀ i j, i < j → M.mem (names i).val (names j).val

/-- The signed finite diagram of the real at any ordinal length is satisfiable
in its original realization. A single assignment handles all named formula
instances and any extra names used only in the ordinal and order requirements. -/
theoremₛ Sharp_pure_real_d.finite_diagram_l
    {ω c R B u H D θ E α : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (uX : M.mem u X) (BX : M.MemberSubset B X)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) (ordH : ∀ a, M.mem a H → M.IsOrdinal a)
    (oa : M.IsOrdinal α)
    {m : Nat} (queries : Fin m → Sharp_formula_instance_m (M := M) α)
    (extra : List {x // M.mem x α}) :
    let names := extra ++ (List.ofFn fun q : Fin m => List.ofFn (queries q).names).flatten
    ∃ value : {x // M.mem x α} → ((rt_model_l X hn)).Domain,
      (∀ a, a ∈ names → M.mem (value a).val H ∧ ((rt_model_l X hn)).IsOrdinal (value a)) ∧
      (∀ a b, a ∈ names → b ∈ names → M.mem a.val b.val → ((rt_model_l X hn)).mem (value a) (value b)) ∧
      ∀ q, Sharp_formula_truth_d Z ω D (queries q).formula ↔
        Definitional.Semantics.satisfies Semantics.interpretation
          (⟨fun i => value ((queries q).names i), fun _ => ⟨u, uX⟩⟩ : Env ((rt_model_l X hn)) (queries q).arity)
          (queries q).formula := by
  classical
  let names := extra ++ (List.ofFn fun q : Fin m => List.ofFn (queries q).names).flatten
  obtain_dep ⟨b, order, same⟩ := wt_ordinal_sort_l Z.1 oa names
  obtain_dep ⟨n, num⟩ := wt_collect_l (fun i : Fin b.length => num_exists_l (ZF.modelsKP Z) i.val)
  have nθ i : M.mem (n i) θ := cover _ (num_mem_l Z.1 hw (num i))
  obtain_dep ⟨v, entry⟩ := wt_collect_l (fun i => en.2.2 (n i) (nθ i))
  let p (i : Fin b.length) : ((rt_model_l X hn)).Domain := ⟨v i, sub _ (entry i).1⟩
  have increase (i j : Fin b.length) (ij : i < j) : M.mem (p i).val (p j).val :=
    inc.2 _ (nθ i) _ (nθ j) (num_lt_l Z.1 (num i) (num j) ij) _ _ (entry i).2 (entry j).2
  have ordered (i j : Fin b.length) (ij : i < j) : M.mem (b.get i).val (b.get j).val :=
    (List.pairwise_iff_getElem.mp order) i.val j.val i.isLt j.isLt ij
  have unique {i j : Fin b.length} (eq : b.get i = b.get j) : i = j := by
    rcases Nat.lt_trichotomy i.val j.val with lt | eq' | gt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (congrArg Subtype.val eq ▸ ordered i j lt)).elim
    · exact Fin.ext eq'
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (congrArg Subtype.val eq ▸ ordered j i gt)).elim
  have values (a : {x // M.mem x α}) :
      ∃ x : ((rt_model_l X hn)).Domain, ∀ (i : Fin b.length), b.get i = a → x = p i := by
    by_cases ha : a ∈ b
    · obtain ⟨i, hi⟩ := List.get_of_mem ha
      exact ⟨p i, fun j hj => congrArg p (unique (hi.trans hj.symm))⟩
    · exact ⟨⟨u, uX⟩, fun i hi => (ha (hi ▸ List.get_mem b i)).elim⟩
  let value (a : {x // M.mem x α}) : ((rt_model_l X hn)).Domain := Classical.choose (values a)
  have get (i : Fin b.length) : value (b.get i) = p i :=
    Classical.choose_spec (values (b.get i)) i rfl
  obtain_dep ⟨κ, ord, readκ⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tr
  have κX : M.MemberSubset κ X := fun a ha => ((readκ a).mp ha).1
  have cap : M.MemberSubset H κ := fun a ha => (readκ a).mpr ⟨sub a ha, ordH a ha⟩
  have named (a : {x // M.mem x α}) (ha : a ∈ names) :
      M.mem (value a).val H ∧ ((rt_model_l X hn)).IsOrdinal (value a) := by
    obtain ⟨i, rfl⟩ := List.get_of_mem ((same a).mpr ha)
    rw [get]
    exact ⟨(entry i).1, rt_ordinal_l tr hn _ (ordH _ (entry i).1)⟩
  have holdsOrder (a b' : {x // M.mem x α}) (ha : a ∈ names) (hb : b' ∈ names)
      (ab : M.mem a.val b'.val) : ((rt_model_l X hn)).mem (value a) (value b') := by
    obtain ⟨i, rfl⟩ := List.get_of_mem ((same a).mpr ha)
    obtain ⟨j, rfl⟩ := List.get_of_mem ((same b').mpr hb)
    change M.mem (value (b.get i)).val (value (b.get j)).val
    rw [get, get]
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact increase i j lt
    · have equal : i = j := Fin.ext eq
      subst j
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ab).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((oa.mem (b.get i).property).transitive _ (ordered j i gt) _ ab)).elim
  have supported (q : Fin m) (i : Fin (queries q).arity) : (queries q).names i ∈ names :=
    List.mem_append_right _ (List.mem_flatten.mpr
      ⟨List.ofFn (queries q).names, List.mem_ofFn.mpr ⟨q, rfl⟩, List.mem_ofFn.mpr ⟨i, rfl⟩⟩)
  refine ⟨value, named, holdsOrder, fun q => ?_⟩
  exact code.formula_truth_on_tuple_l Z hw source sub uX ind ord cap κX BX cover en inc
    (queries q).formula (queries q).closed (fun i => value ((queries q).names i))
    (fun i => (named _ (supported q i)).1)
    (fun i j ij => holdsOrder _ _ (supported q i) (supported q j) ((queries q).increasing i j ij))
    ⟨u, uX⟩

end YesMetaZFC.SetTheory.InnerModel
