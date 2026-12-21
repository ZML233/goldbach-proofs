import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.BlueprintLongSetCollapse

/-! # 实际 EM 项值图的生成元子图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Sharp_gen_row_d / sharp_gen_row_m
    (B o p A W F g l zero one two i x) in M using Z.1 :=
  ⟪∃ a ∈ F, ∃ w ∈ W, ∃ u v,
    kpair0_sat_l(a,l,w) ∧ kpair0_sat_l(u,p,i) ∧ kpair0_sat_l(v,o,B) ∧
    fn0_sat_l(two,A,w) ∧ rd_entry0_sat_l(zero,u,w) ∧ rd_entry0_sat_l(one,v,w) ∧
    rd_entry0_sat_l(a,x,g)⟫

/-- 对原项值图作分离。固定标签读取一槽恒等项，二字词给出生成元与默认点。 -/
theoremₛ sharp_em_generator_graph_l
    {ω α c X B C S T D K Δ B₀ A W F o p U g : M.Domain}
    (hw : M.IsOmega ω) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (base : M.mem B B₀) (alphabet : Ep_alphabet_d α B₀ A o p)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F T W)
    (values : Fn0_d F U g) (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)
    (read : ∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d Z o p l w s →
      Rd_entry_d a (j (qM.term s)).val g) :
    ∃ E H, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E α H ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H E ∧ M.MemberSubset H U ∧
      ∀ i x, Rd_entry_d i x E ↔
        ∃ hi : M.mem i α, (j (qM.term (.gen (.inr ⟨i, hi⟩)))).val = x := by
  let gen (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T := .gen (.inr i)
  let term : Wt_term_m (Fin 1) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T) := .gen 0
  obtain_dep ⟨label, arity, formula⟩ := st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak (bl_term_m Z term)
    (st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) term _ _ _ (fun _ => rfl) rfl rfl)
  rcases label with ⟨n, φ, hφ, l, hl⟩
  change n = 2 at arity
  subst n
  change HEq φ (bl_term_m Z term) at formula
  cases formula
  obtain_dep ⟨a₀, i₀, pairLabel, codeLabel⟩ := hl
  let ℓ := l.val
  obtain_dep ⟨zero, numZero⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain_dep ⟨one, numOne⟩ := num_exists_l (ZF.modelsKP Z) 1
  obtain_dep ⟨two, numTwo⟩ := num_exists_l (ZF.modelsKP Z) 2
  have code (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) {u v w : M.Domain} (hu : KPair_d M u p i.val)
      (hv : KPair_d M v o B) (seq : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (Fin.cases u (fun _ => v) : Fin 2 → M.Domain) w) :
      Bl_code_d Z o p l.val w (gen i) := by
    refine ⟨[i], [], term, Fin.cases u (fun _ => v), ?_, ?_, ?_, seq,
      a₀, i₀, pairLabel, codeLabel⟩
    · intro b
      rfl
    · rfl
    · apply Fin.cases (motive := fun k : Fin 2 =>
        bl_tag_d o p (Fin.cases u (fun _ => v) k) (bl_args_l (B := B) [i] [] k))
      · exact hu
      · intro k
        have eq : k = 0 := Fin.ext (by omega)
        subst k
        exact hv
  have decode {w u v : M.Domain} (fn : Fn0_d two A w)
      (left : Rd_entry_d zero u w) (right : Rd_entry_d one v w) :
      Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (Fin.cases u (fun _ => v) : Fin 2 → M.Domain) w := by
    let ww := fn0_function_l (ZF.modelsKP Z) fn
    obtain_dep ⟨d, seq, _⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) numTwo ww
    have d₀ : d 0 = u := ww.1.2 _ _ _ ((seq.entries zero _).mpr ⟨0, numZero, rfl⟩) left
    have d₁ : d (0 : Fin 1).succ = v := ww.1.2 _ _ _
      ((seq.entries one _).mpr ⟨(0 : Fin 1).succ, numOne, rfl⟩) right
    have eq : d = Fin.cases u (fun _ => v) := by
      funext k
      refine Fin.cases (motive := fun k => d k = Fin.cases u (fun _ => v) k) d₀ ?_ k
      intro k
      have eq : k = 0 := Fin.ext (by omega)
      subst k
      exact d₁
    exact eq ▸ seq
  have sound (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) {x : M.Domain}
      (h : Sharp_gen_row_d B o p A W F g ℓ zero one two i.val x) :
      (j (qM.term (gen i))).val = x := by
    obtain_dep ⟨a, ha, w, _, u, v, row, hu, hv, fn, left, right, ax⟩ := h
    exact (fn0_function_l (ZF.modelsKP Z) values).1.2 a _ x
      (read a l.val w (gen i) ha row (code i hu hv (decode fn left right))) ax
  have complete (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) :
      Sharp_gen_row_d B o p A W F g ℓ zero one two i.val (j (qM.term (gen i))).val := by
    obtain_dep ⟨u, hu⟩ := (kp_pair_l (ZF.modelsKP Z)).total p i.val
    obtain_dep ⟨v, hv⟩ := (kp_pair_l (ZF.modelsKP Z)).total o B
    let d : Fin 2 → M.Domain := Fin.cases u (fun _ => v)
    obtain_dep ⟨w, seq⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) d
    have letters : ∀ k, M.mem (d k) A :=
      Fin.cases (motive := fun k => M.mem (d k) A)
        ((alphabet.read u).mpr (Or.inr ⟨i.val, i.property, hu⟩))
        (fun _ => (alphabet.read v).mpr (Or.inl ⟨B, base, hv⟩))
    have fn := seq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) numTwo letters
    have wW := (words w).mpr ⟨two, num_mem_l Z.1 hw numTwo, fn⟩
    obtain_dep ⟨a, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total l.val w
    have aF := (terms a).mpr ⟨l.val, l.property, w, wW, pair⟩
    exact ⟨a, aF, w, wW, u, v, pair, hu, hv, fn0_of_function_l (ZF.modelsKP Z) fn,
      (seq.entries zero u).mpr ⟨0, numZero, rfl⟩,
      (seq.entries one v).mpr ⟨(0 : Fin 1).succ, numOne, rfl⟩,
      read a l.val w (gen i) aF pair (code i hu hv seq)⟩
  obtainₛ E, funE, edge := ⟪i ∈ α ↦ x ∈ U |
    sharp_gen_row_sat_l(B,o,p,A,W,F,g,ℓ,zero,one,two,i,x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    exact ⟨_, complete ⟨i, hi⟩⟩
  case unique =>
    intro i hi x y hx hy
    exact (sound ⟨i, hi⟩ hx).symm.trans (sound ⟨i, hi⟩ hy)
  case bound =>
    intro i x hi hx
    exact sound ⟨i, hi⟩ hx ▸ (j (qM.term (gen ⟨i, hi⟩))).property
  obtainₛ H, range := ⟪ranₛ(E)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E α H := ⟨funE.1, funE.2.1, fun i hi =>
    (funE.2.2 i hi).imp fun x hx => ⟨(range x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  refine ⟨E, H, fn, range, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, ix⟩ := (range x).mp hx
    exact funE.output_mem_of_pairMember ix
  · intro i x
    constructor
    · intro ix
      obtain ⟨hi, h⟩ := (edge i x).mp ix
      exact ⟨hi, sound ⟨i, hi⟩ h⟩
    · rintro ⟨hi, eq⟩
      exact (edge i x).mpr ⟨hi, eq ▸ complete ⟨i, hi⟩⟩

end YesMetaZFC.SetTheory.InnerModel
