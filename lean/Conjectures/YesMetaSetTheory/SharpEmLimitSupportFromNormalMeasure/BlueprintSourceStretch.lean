import Conjectures.YesMetaSetTheory.SharpEmLimitSupportFromNormalMeasure.BlueprintTermFormula

/-! # Finite source assignments for all ordinal lengths -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω B α T : M.Domain}

noncomputable def bl_support_l (L : List (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) : List (({x // M.mem x α})) :=
  (L.map Wt_term_m.ord_support).flatten

theoremₛ bl_support_iff_l {L : List (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)} {a : ({x // M.mem x α})} :
    a ∈ bl_support_l Z L ↔ ∃ t ∈ L, a ∈ t.ord_support := by
  simp only [bl_support_l, List.mem_flatten, List.mem_map]
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, ha⟩ => ⟨t, ht, ha⟩,
    fun ⟨t, ht, ha⟩ => ⟨t.ord_support, ⟨t, ht, rfl⟩, ha⟩⟩

def Bl_finite_place_d {V : Type u} (read : V → M.Domain) (H : M.Domain)
    (L : List (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) (p : (({x // M.mem x α})) → V) : Prop :=
  (∀ a ∈ bl_support_l Z L, M.mem (read (p a)) H) ∧
  ∀ a b, a ∈ bl_support_l Z L → b ∈ bl_support_l Z L →
    M.mem a.val b.val → M.mem (read (p a)) (read (p b))

theoremₛ Bl_finite_place_d.restrict_l {V : Type u} {read : V → M.Domain}
    {H : M.Domain} {L L' : List (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)} {p : (({x // M.mem x α})) → V}
    (sub : ∀ t, t ∈ L → t ∈ L') (hp : Bl_finite_place_d Z read H L' p) :
    Bl_finite_place_d Z read H L p := by
  have support a (ha : a ∈ bl_support_l Z L) : a ∈ bl_support_l Z L' :=
    (bl_support_iff_l Z).mpr (((bl_support_iff_l Z).mp ha).elim
      fun t ht => ⟨t, sub t ht.1, ht.2⟩)
  exact ⟨fun a ha => hp.1 a (support a ha),
    fun a b ha hb ab => hp.2 a b (support a ha) (support b hb) ab⟩

section Source
variable {c X R C S D K H θ E κ J Δ Cf Q S₀ P Tf A Ff : M.Domain}
  (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)

include weak HX in
theoremₛ bl_place_from_length_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) (L : List (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) :
    ∃ p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain), Bl_finite_place_d Z Subtype.val H L p := by
  classical
  obtain_dep ⟨b, order, tracks⟩ := wt_ordinal_sort_l Z.1 oa (bl_support_l Z L)
  obtain_dep ⟨n, num⟩ := wt_collect_l (fun i : Fin b.length => num_exists_l (ZF.modelsKP Z) i.val)
  have nθ i := cover (n i) (num_mem_l Z.1 hw (num i))
  obtain_dep ⟨v, entry⟩ := wt_collect_l (fun i => en.2.2 (n i) (nθ i))
  let f (i : Fin b.length) : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain := ⟨v i, HX _ (entry i).1⟩
  have ordered (i j : Fin b.length) (ij : i < j) : M.mem (b.get i).val (b.get j).val :=
    (List.pairwise_iff_getElem.mp order) i.val j.val i.isLt j.isLt ij
  have unique {i j : Fin b.length} (eq : b.get i = b.get j) : i = j := by
    rcases Nat.lt_trichotomy i.val j.val with lt | e | gt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (congrArg Subtype.val eq ▸ ordered i j lt)).elim
    · exact Fin.ext e
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (congrArg Subtype.val eq ▸ ordered j i gt)).elim
  have vals (a : ({x // M.mem x α})) : ∃ x : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain, ∀ i : Fin b.length, b.get i = a → x = f i := by
    by_cases ha : a ∈ b
    · obtain ⟨i, hi⟩ := List.get_of_mem ha
      exact ⟨f i, fun j hj => congrArg f (unique (hi.trans hj.symm))⟩
    · exact ⟨⟨B, weak.point⟩, fun i hi => (ha (hi ▸ List.get_mem b i)).elim⟩
  let p a := Classical.choose (vals a)
  have onList (i : Fin b.length) : p (b.get i) = f i :=
    Classical.choose_spec (vals (b.get i)) i rfl
  refine ⟨p, ?_⟩
  unfold Bl_finite_place_d
  constructor
  · intro a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem ((tracks a).mpr ha)
    rw [onList]
    exact (entry i).1
  · intro a b' ha hb ab
    obtain ⟨i, rfl⟩ := List.get_of_mem ((tracks a).mpr ha)
    obtain ⟨j, rfl⟩ := List.get_of_mem ((tracks b').mpr hb)
    rw [onList i, onList j]
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact inc.2 _ (nθ i) _ (nθ j) (num_lt_l Z.1 (num i) (num j) lt) _ _ (entry i).2 (entry j).2
    · have equal : i = j := Fin.ext eq
      subst j
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ab).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((oa.mem (b.get i).property).transitive _ (ordered j i gt) _ ab)).elim

noncomputable def bl_seed_value_l (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) : (({x // M.mem x B})) ⊕ (({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain :=
  Sum.elim (fun a => ⟨a.val, BX _ a.property⟩) p

include weak in
private theoremₛ bl_value_exists_l (hw : M.IsOmega ω) (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) (t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) :
    ∃ x : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain, Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Subtype.val ∘ bl_seed_value_l Z src BX p)
      (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x.val := by
  obtain_dep ⟨x, xX, hx⟩ := wt_eval_total_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hw weak
    (Subtype.val ∘ bl_seed_value_l Z src BX p) (fun a => (bl_seed_value_l Z src BX p a).property)
    (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t)
  exact ⟨⟨x,xX⟩,hx⟩

noncomputable def bl_value_l (hw : M.IsOmega ω) (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) (t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain :=
  Classical.choose (bl_value_exists_l Z src weak BX hw p t)

theoremₛ bl_value_spec_l (hw : M.IsOmega ω) (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) (t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) :
    Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Subtype.val ∘ bl_seed_value_l Z src BX p)
      (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) (bl_value_l Z src weak BX hw p t).val :=
  Classical.choose_spec (bl_value_exists_l Z src weak BX hw p t)

theoremₛ bl_value_gen_l (hw : M.IsOmega ω) (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) (a : ({x // M.mem x α})) :
    bl_value_l Z src weak BX hw p (.gen (.inr a)) = p a :=
  Subtype.ext (bl_value_spec_l Z src weak BX hw p (.gen (.inr a)))

include tr in
/-- Put all term arguments on one ordered support and bind their values in
one pure formula. Indiscernibility then compares the full substituted formula. -/
theoremₛ bl_value_formula_agree_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ord : M.IsOrdinal κ)
    (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    {n : Nat} (φ : Formula 0 n) (closed : φ.FreeClosed) (ts : Fin n → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))
    {p q : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)} (hp : Bl_finite_place_d Z Subtype.val H (List.ofFn ts) p)
    (hq : Bl_finite_place_d Z Subtype.val H (List.ofFn ts) q) :
    (Definitional.Semantics.satisfies Semantics.interpretation) (⟨bl_value_l Z src weak BX hw p ∘ ts, fun _ => ⟨B,weak.point⟩⟩ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) n) φ ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (⟨bl_value_l Z src weak BX hw q ∘ ts, fun _ => ⟨B,weak.point⟩⟩ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) n) φ := by
  let L := List.ofFn ts
  let r := (L.map Wt_term_m.base_support).flatten
  obtain_dep ⟨b, ob, cover⟩ := wt_ordinal_sort_l Z.1 oa (bl_support_l Z L)
  have onB (i : Fin n) (a : ({x // M.mem x α})) (ha : a ∈ (ts i).ord_support) : a ∈ b :=
    (cover a).mpr ((bl_support_iff_l Z).mpr ⟨ts i, List.mem_ofFn.mpr ⟨i,rfl⟩, ha⟩)
  have onR (i : Fin n) (a : ({x // M.mem x B})) (ha : a ∈ (ts i).base_support) : a ∈ r := by
    exact List.mem_flatten.mpr ⟨(ts i).base_support,
      List.mem_map.mpr ⟨ts i, List.mem_ofFn.mpr ⟨i,rfl⟩, rfl⟩, ha⟩
  obtain_dep ⟨us, hu⟩ := wt_collect_l (fun i => wt_parameters_reindex_l b r (ts i) (onB i) (onR i))
  let ψ := bl_term_formula_m (kp_pair_l (ZF.modelsKP Z)) φ us
  have ψc := bl_term_formula_closed_l (kp_pair_l (ZF.modelsKP Z)) φ closed us
  let a (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) (i : Fin b.length) := (p (b.get i)).val
  let base (i : Fin r.length) := (r.get i).val
  let η (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1 (a p) base B
    (fun i => (p (b.get i)).property) (fun i => BX _ (r.get i).property) weak.point
  have placement (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) (hp : Bl_finite_place_d Z Subtype.val H L p) :
      (∀ i, M.mem (a p i) H) ∧ ∀ i j, i < j → M.mem (a p i) (a p j) := by
    have mem i := (cover (b.get i)).mp (List.get_mem b i)
    exact ⟨fun i => hp.1 _ (mem i), fun i j ij => hp.2 _ _ (mem i) (mem j)
      ((List.pairwise_iff_getElem.mp ob) i.val j.val i.isLt j.isLt ij)⟩
  have compare := Mc_indiscernible_d.standard_l (M := M) Z (R := R)
    (n := b.length) (m := r.length) hw ord src.1 κX BX weak.point cap
    ind ψ ψc (a p) (a q) base (placement p hp).1 (placement q hq).1
    (fun i => (r.get i).property) (placement p hp).2 (placement q hq).2
  have read (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) : (Definitional.Semantics.satisfies Semantics.interpretation) (η p) ψ ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (⟨bl_value_l Z src weak BX hw p ∘ ts, fun _ => ⟨B,weak.point⟩⟩ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) n) φ := by
    have point : (η p).bound (Fin.last (b.length + r.length)) = ⟨B,weak.point⟩ := by
      apply Subtype.ext
      change Pr_values_l (a p) base B (Fin.last (b.length + r.length)) = B
      simp only [Pr_values_l, Fin.lastCases_last]
    have coords : (fun i : Fin (b.length+r.length) => ((η p).bound i.castSucc).val) =
        (Subtype.val ∘ bl_seed_value_l Z src BX p) ∘ wt_parameter_gen_l b r := by
      funext i
      change Pr_values_l (a p) base B i.castSucc = _
      rw [Pr_values_l, Fin.lastCases_castSucc]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Function.comp_apply, wt_parameter_gen_l, Fin.addCases_left]
        rfl
      · simp only [Function.comp_apply, wt_parameter_gen_l, Fin.addCases_right]
        rfl
    refine bl_term_formula_sat_l (kp_pair_l (ZF.modelsKP Z)) Z hw src tr weak φ us (η p) point
      (bl_value_l Z src weak BX hw p ∘ ts) (fun i => ?_)
    rw [coords]
    apply (st_eval_rename_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 (wt_parameter_gen_l b r)
      (Subtype.val ∘ bl_seed_value_l Z src BX p) (us i) _).mp
    change Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Subtype.val ∘ bl_seed_value_l Z src BX p)
      (St_realize_m (kp_pair_l (ZF.modelsKP Z)) (wt_parameters_expand_l b r (us i))) (bl_value_l Z src weak BX hw p (ts i)).val
    rw [hu i]
    exact bl_value_spec_l Z src weak BX hw p (ts i)
  exact (read p).symm.trans (compare.trans (read q))

include weak in
private theoremₛ bl_witness_term_l (hw : M.IsOmega ω) (witness : Bl_witness_d ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)))
    {n : Nat} (φ : Formula 0 (n+1)) (closed : φ.FreeClosed) (ts : Fin n → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) (p : ((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain))
    (yes : ∃ x, (Definitional.Semantics.satisfies Semantics.interpretation) ((⟨bl_value_l Z src weak BX hw p ∘ ts, fun _ => ⟨B,weak.point⟩⟩ :
      Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) n).push x) φ) :
    ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), (∀ a, a ∈ t.ord_support → a ∈ bl_support_l Z (List.ofFn ts)) ∧
      (Definitional.Semantics.satisfies Semantics.interpretation) ((⟨bl_value_l Z src weak BX hw p ∘ ts, fun _ => ⟨B,weak.point⟩⟩ :
        Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) n).push (bl_value_l Z src weak BX hw p t)) φ := by
  let ρ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) n := ⟨bl_value_l Z src weak BX hw p ∘ ts, fun _ => ⟨B,weak.point⟩⟩
  obtain_dep ⟨ψ, hc, existsWitness⟩ := witness φ closed
  obtain_dep ⟨x, unique, satx⟩ := existsWitness ρ yes
  obtain_dep ⟨l, len, body⟩ := st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak ψ hc
  subst n
  let t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := .app l l.arity ts
  have hx : St_value_d (N := (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) l.formula ρ.free
      (St_pad_m ⟨B,weak.point⟩ ρ.bound) ⟨B,weak.point⟩ x := by
    have eq : l.formula = ψ := eq_of_heq body
    have sameInputs : St_pad_m (⟨B,weak.point⟩ : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain) ρ.bound = ρ.bound :=
      st_pad_self_l _ _
    have uniqueLabel : St_unique_d l.formula ρ.free ρ.bound x :=
      Eq.mpr (congrArg (fun form => St_unique_d form ρ.free ρ.bound x) eq) unique
    exact Or.inl (Eq.mpr (congrArg (fun w => St_unique_d l.formula ρ.free w x) sameInputs) uniqueLabel)
  have vals := (l.apply_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 ⟨B,weak.point⟩ weak ρ.bound ρ.free x).mp hx
  obtain_dep ⟨s, a, hs, ha, ax⟩ := vals
  have eval : Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Subtype.val ∘ bl_seed_value_l Z src BX p) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x.val :=
    ⟨fun i => (ρ.bound i).val, s, a, fun i => bl_value_spec_l Z src weak BX hw p (ts i), hs, ha, ax⟩
  have same : bl_value_l Z src weak BX hw p t = x := Subtype.ext
    (wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 _ _ (bl_value_spec_l Z src weak BX hw p t) eval)
  refine ⟨t, ?_, same.symm ▸ satx⟩
  intro a ha
  simp only [t, Wt_term_m.ord_support, List.mem_flatten, List.mem_ofFn] at ha
  obtain_dep ⟨_, ⟨i,rfl⟩, hi⟩ := ha
  exact (bl_support_iff_l Z).mpr ⟨ts i, List.mem_ofFn.mpr ⟨i,rfl⟩, hi⟩

include tr weak HX in
noncomputable def bl_finite_source_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (ord : M.IsOrdinal κ) (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (witness : Bl_witness_d ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))) (base : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) :
    Bl_finite_eval_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ) ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) (((({x // M.mem x α})) → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)) where
  base := base
  default := ⟨B,weak.point⟩
  valid := Bl_finite_place_d Z Subtype.val H
  value := bl_value_l Z src weak BX hw
  place := bl_place_from_length_l Z src weak HX hw oa cover en inc
  restrict := fun sub hp => Bl_finite_place_d.restrict_l Z sub hp
  eq_iff := by
    intro p s t hp
    have supported a (h : a ∈ s.ord_support ∨ a ∈ t.ord_support) : a ∈ bl_support_l Z [s,t] :=
      (bl_support_iff_l Z).mpr (h.elim (fun h => ⟨s,by simp,h⟩) (fun h => ⟨t,by simp,h⟩))
    exact (bl_assigned_l Z hw ord oa src tr weak BX HX cap family bp ind false s t
      (Subtype.val ∘ bl_seed_value_l Z src BX p) (fun _ => rfl)
      (fun a ha => hp.1 a (supported a ha))
      (fun a b ha hb ab => hp.2 a b (supported a ha) (supported b hb) ab)
      (bl_value_spec_l Z src weak BX hw p s) (bl_value_spec_l Z src weak BX hw p t)).trans
        ⟨Subtype.ext, congrArg Subtype.val⟩
  mem_iff := by
    intro p s t hp
    have supported a (h : a ∈ s.ord_support ∨ a ∈ t.ord_support) : a ∈ bl_support_l Z [s,t] :=
      (bl_support_iff_l Z).mpr (h.elim (fun h => ⟨s,by simp,h⟩) (fun h => ⟨t,by simp,h⟩))
    exact bl_assigned_l Z hw ord oa src tr weak BX HX cap family bp ind true s t
      (Subtype.val ∘ bl_seed_value_l Z src BX p) (fun _ => rfl)
      (fun a ha => hp.1 a (supported a ha))
      (fun a b ha hb ab => hp.2 a b (supported a ha) (supported b hb) ab)
      (bl_value_spec_l Z src weak BX hw p s) (bl_value_spec_l Z src weak BX hw p t)
  agree := by
    intro n φ closed ts p q hp hq
    exact bl_value_formula_agree_l Z src tr weak BX hw oa ord κX cap ind φ closed ts hp hq
  witness := by
    intro n φ closed ts p hp ex
    obtain_dep ⟨t, sub, hsat⟩ := bl_witness_term_l Z src weak BX hw witness φ closed ts p ex
    have covered a (ha : a ∈ bl_support_l Z (List.ofFn (Fin.cases t ts))) :
        a ∈ bl_support_l Z (List.ofFn ts) := by
      obtain_dep ⟨r, hr, ar⟩ := (bl_support_iff_l Z).mp ha
      simp only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact sub a ar
      · exact (bl_support_iff_l Z).mpr ⟨r, hr, ar⟩
    exact ⟨t, ⟨fun a ha => hp.1 a (covered a ha),
      fun a b ha hb ab => hp.2 a b (covered a ha) (covered b hb) ab⟩, hsat⟩

end Source
end YesMetaZFC.SetTheory.Internal
