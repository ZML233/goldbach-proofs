import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.InternalJensenPrefixSize
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 从构造内实际项值图分离生成元枚举 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ sharp_l_fn0_iff_l (A B F : ((l_model_l (ZF.models_kpi_l Z))).Domain) :
    Fn0_d A B F ↔ Fn0_d A.val B.val F.val := by
  let ρ : Env ((l_model_l (ZF.models_kpi_l Z))) 3 := ⟨fun i => [A, B, F].get i, fun _ => F⟩
  exact (fn0_sat_l (l_model_zf_l Z).1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) (sharp_l_val_inj_l Z) (sharp_l_val_full_l Z) (fn0_delta_l ..) ρ).trans
      (fn0_sat_l Z.1 (image_env_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) ρ) (.bound 0) (.bound 1) (.bound 2)))

section Graph
private set_predicate Sharp_l_gen_d / sharp_l_gen_m
    (B o p A W F g l zero one two i x) in M using Z.1 :=
  ⟪∃ a ∈ F, ∃ w ∈ W, ∃ u v,
    kpair0_sat_l(a,l,w) ∧ kpair0_sat_l(u,p,i) ∧ kpair0_sat_l(v,o,B) ∧
    fn0_sat_l(two,A,w) ∧ rd_entry0_sat_l(zero,u,w) ∧ rd_entry0_sat_l(one,v,w) ∧
    rd_entry0_sat_l(a,x,g)⟫

/-- 以哪个原项行表示生成元由内部的配对和长二赋值式决定。
    得到真正的 (l_model_l (ZF.models_kpi_l Z)) 内集合图及值域，并逐行识别原坍塌中的生成元。 -/
theoremₛ Bl_model_m.constructible_generator_graph_l
    {w α B o p A W F T U g : ((l_model_l (ZF.models_kpi_l Z))).Domain} {c X C S D K₀ Δ B₀ B' T' : M.Domain}
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) w.val B' α.val T' Δ))
    {nu : Nonempty {x // M.mem x U.val}}
    (j : qM.model.Domain → (rt_model_l U.val nu).Domain)
    (sameB : B.val = B') (sameT : T.val = T')
    (hw : ((l_model_l (ZF.models_kpi_l Z))).IsOmega w) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) w.val c X B' C S T' D K₀)
    (base : M.mem B' B₀) (alphabet : Ep_alphabet_d α.val B₀ A.val o.val p.val)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w.val A.val W.val) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F.val T' W.val)
    (values : Fn0_d F U g)
    (read : ∀ a l s r, M.mem a F.val → KPair_d M a l s → Bl_code_d Z o.val p.val l s r →
      Rd_entry_d a (j (qM.term r)).val g.val) :
    ∃ E H : ((l_model_l (ZF.models_kpi_l Z))).Domain, ((l_model_l (ZF.models_kpi_l Z))).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E α H ∧ ((l_model_l (ZF.models_kpi_l Z))).IsRangeOf (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) H E ∧
      ((l_model_l (ZF.models_kpi_l Z))).MemberSubset H U ∧
      ∀ i x : M.Domain, Rd_entry_d i x E.val ↔
        ∃ hi : M.mem i α.val, (j (qM.term (.gen (.inr ⟨i, hi⟩)))).val = x := by
  subst B' T'
  have hZF : ((l_model_l (ZF.models_kpi_l Z))).Models ZF := (l_model_zf_l Z)
  have inj := sharp_l_val_inj_l Z
  have full := sharp_l_val_full_l Z
  have entry := sharp_l_entry_iff_l Z
  have hw' := image_omega_kp_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (l_model_zf_l Z) (ZF.modelsKP Z) hw
  let gen (i : {x // M.mem x α.val}) : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) w.val B.val α.val T.val := .gen (.inr i)
  let term : Wt_term_m (Fin 1) (St_label_m (kp_pair_l (ZF.modelsKP Z)) w.val T.val) := .gen 0
  obtain_dep ⟨label, arity, formula⟩ := st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw' weak (bl_term_m Z term)
    (st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) term _ _ _ (fun _ => rfl) rfl rfl)
  rcases label with ⟨n, φ, _, l, hl⟩
  change n = 2 at arity
  subst n
  change HEq φ (bl_term_m Z term) at formula
  cases formula
  obtain_dep ⟨a₀, i₀, pairLabel, codeLabel⟩ := hl
  obtain ⟨ℓ, _, sameLabel⟩ := (full T l.val).mp l.property
  obtain_dep ⟨zero, nz⟩ := num_exists_l (ZF.modelsKP (l_model_zf_l Z)) 0
  obtain_dep ⟨one, no⟩ := num_exists_l (ZF.modelsKP (l_model_zf_l Z)) 1
  obtain_dep ⟨two, nt⟩ := num_exists_l (ZF.modelsKP (l_model_zf_l Z)) 2
  have nz' := image_num_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (l_model_zf_l Z).1 Z.1 nz
  have no' := image_num_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (l_model_zf_l Z).1 Z.1 no
  have nt' := image_num_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (l_model_zf_l Z).1 Z.1 nt
  have code (i : {x // M.mem x α.val}) {u v s : M.Domain} (hu : KPair_d M u p.val i.val)
      (hv : KPair_d M v o.val B.val) (seq : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (Fin.cases u (fun _ => v) : Fin 2 → M.Domain) s) :
      Bl_code_d Z o.val p.val ℓ.val s (gen i) := by
    let letters : Fin 2 → M.Domain := Fin.cases u (fun _ => v)
    refine ⟨[i], [], term, letters, ?_, rfl, ?_, seq,
      a₀, i₀, sameLabel.symm ▸ pairLabel, codeLabel⟩
    · intro b
      rfl
    · intro k
      refine Fin.cases (motive := fun k : Fin 2 =>
        bl_tag_d o.val p.val (letters k) (bl_args_l (B := B.val) [i] [] k)) ?_ ?_ k
      · exact hu
      · intro k
        have eq : k = 0 := Fin.ext (by omega)
        subst k
        exact hv
  have decode {s u v : M.Domain} (fn : Fn0_d two.val A.val s)
      (left : Rd_entry_d zero.val u s) (right : Rd_entry_d one.val v s) :
      Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (Fin.cases u (fun _ => v) : Fin 2 → M.Domain) s := by
    let fs := fn0_function_l (ZF.modelsKP Z) fn
    obtain_dep ⟨d, seq, _⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nt' fs
    have d₀ : d 0 = u := fs.1.2 _ _ _ ((seq.entries zero.val _).mpr ⟨0, nz', rfl⟩) left
    have d₁ : d (0 : Fin 1).succ = v := fs.1.2 _ _ _
      ((seq.entries one.val _).mpr ⟨(0 : Fin 1).succ, no', rfl⟩) right
    have eq : d = Fin.cases u (fun _ => v) := by
      funext k
      refine Fin.cases (motive := fun k => d k = Fin.cases u (fun _ => v) k) d₀ ?_ k
      intro k
      have ek : k = 0 := Fin.ext (by omega)
      subst k
      exact d₁
    exact eq ▸ seq
  have sound {i x : ((l_model_l (ZF.models_kpi_l Z))).Domain} (hi : ((l_model_l (ZF.models_kpi_l Z))).mem i α)
      (row : Sharp_l_gen_d B o p A W F g ℓ zero one two i x) :
      (j (qM.term (gen ⟨i.val, hi⟩))).val = x.val := by
    obtain_dep ⟨a, ha, s, _, u, v, pair, hu, hv, fs, left, right, ax⟩ := row
    have word := decode ((sharp_l_fn0_iff_l Z _ _ _).mp fs) ((entry _ _ _).mp left) ((entry _ _ _).mp right)
    have values' := fn0_function_l (ZF.modelsKP Z) ((sharp_l_fn0_iff_l Z F U g).mp values)
    exact values'.1.2 a.val _ _ (read a.val ℓ.val s.val _ ha (image_kpair_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full pair)
      (code ⟨i.val, hi⟩ (image_kpair_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full hu) (image_kpair_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full hv) word)) ((entry a x g).mp ax)
  have complete (i : ((l_model_l (ZF.models_kpi_l Z))).Domain) (hi : ((l_model_l (ZF.models_kpi_l Z))).mem i α) :
      ∃ x : ((l_model_l (ZF.models_kpi_l Z))).Domain, Sharp_l_gen_d B o p A W F g ℓ zero one two i x := by
    let y := j (qM.term (gen ⟨i.val, hi⟩))
    obtain ⟨x, _, eqX⟩ := (full U y.val).mp y.property
    obtain_dep ⟨u, hu⟩ := (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))).total p i
    obtain_dep ⟨v, hv⟩ := (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))).total o B
    let ds : Fin 2 → M.Domain := Fin.cases u.val (fun _ => v.val)
    obtain_dep ⟨s, seq⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) ds
    have letters : ∀ k, M.mem (ds k) A.val :=
      Fin.cases (motive := fun k => M.mem (ds k) A.val)
        ((alphabet.read u.val).mpr (Or.inr ⟨i.val, hi, image_kpair_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full hu⟩))
        (fun _ => (alphabet.read v.val).mpr (Or.inl ⟨B.val, base, image_kpair_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full hv⟩))
    have fs := seq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nt' letters
    obtain ⟨s₀, hs₀, rfl⟩ := (full W s).mp ((words s).mpr ⟨two.val, num_mem_l Z.1 hw' nt', fs⟩)
    obtain_dep ⟨a, pair⟩ := (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))).total ℓ s₀
    have pair' := image_kpair_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full pair
    have ha : M.mem a.val F.val := (terms a.val).mpr ⟨ℓ.val, sameLabel.symm ▸ l.property, s₀.val, hs₀, pair'⟩
    have ax : Rd_entry_d a.val x.val g.val := eqX.symm ▸
      read a.val ℓ.val s₀.val _ ha pair'
        (code ⟨i.val, hi⟩ (image_kpair_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full hu) (image_kpair_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full hv) seq)
    exact ⟨x, a, ha, s₀, hs₀, u, v, pair, hu, hv,
      (sharp_l_fn0_iff_l Z _ _ _).mpr (fn0_of_function_l (ZF.modelsKP Z) fs),
      (entry _ _ _).mpr ((seq.entries zero.val u.val).mpr ⟨0, nz', rfl⟩),
      (entry _ _ _).mpr ((seq.entries one.val v.val).mpr ⟨(0 : Fin 1).succ, no', rfl⟩),
      (entry a x g).mpr ax⟩
  let φ : BinarySchema 11 := {
    code := closedₛ sharp_l_gen_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest }
  let ρ : Env ((l_model_l (ZF.models_kpi_l Z))) 11 := ⟨fun k => [B, o, p, A, W, F, g, ℓ, zero, one, two].get k, fun _ => B⟩
  have reads (i x : ((l_model_l (ZF.models_kpi_l Z))).Domain) : φ.denote ρ i x ↔ Sharp_l_gen_d B o p A W F g ℓ zero one two i x :=
    readₛ sharp_l_gen_sat_l hZF ..
  obtain_dep ⟨E, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) φ ρ
    (source := α) (target := U)
    (fun i hi => (complete i hi).imp fun x row => (reads i x).mpr row)
    (fun i hi x y hx hy =>
      Subtype.ext ((sound hi ((reads i x).mp hx)).symm.trans (sound hi ((reads i y).mp hy))))
    (fun i x hi hx => by
      let value := j (qM.term (gen ⟨i.val, hi⟩))
      have same : value.val = x.val := sound hi ((reads i x).mp hx)
      change M.mem x.val U.val
      exact Eq.mp (congrArg (fun y : M.Domain => M.mem y U.val) same) value.property)
  have rows i x : ((l_model_l (ZF.models_kpi_l Z))).PairMember (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) i x E ↔ ((l_model_l (ZF.models_kpi_l Z))).mem i α ∧ Sharp_l_gen_d B o p A W F g ℓ zero one two i x :=
    (graph i x).trans (and_congr_right fun _ => reads i x)
  obtainₛ H, range := ⟪ranₛ(E)⟫ using (kp_pair_l (ZF.modelsKP (l_model_zf_l Z)))
  have enum : ((l_model_l (ZF.models_kpi_l Z))).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E α H :=
    ⟨fn.1, fn.2.1, fun i hi => (fn.2.2 i hi).imp fun x hx => ⟨(range x).mpr ⟨i, hx.2⟩, hx.2⟩⟩
  refine ⟨E, H, enum, range, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, ix⟩ := (range x).mp hx
    exact fn.output_mem_of_pairMember ix
  · intro i x
    constructor
    · intro ix
      have ambientEntry : Entry_d M i x E.val := ix
      obtain_dep ⟨i₀, x₀, row, rfl, rfl⟩ :=
        (image_entries_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) full (f := E) fn.1.1 i x).mp ambientEntry
      obtain ⟨hi, data⟩ := (rows i₀ x₀).mp row
      exact ⟨hi, sound hi data⟩
    · rintro ⟨hi, eq⟩
      obtain ⟨i₀, hi₀, rfl⟩ := (full α i).mp hi
      obtain ⟨y, row⟩ := complete i₀ hi₀
      have same : y.val = x := (sound hi₀ row).symm.trans eq
      exact same ▸ (entry i₀ y E).mp ((rows i₀ y).mpr ⟨hi₀, row⟩)

end Graph

theoremₛ sharp_l_range_image_l {E H : ((l_model_l (ZF.models_kpi_l Z))).Domain} (rel : ((l_model_l (ZF.models_kpi_l Z))).IsSetRelation (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E)
    (range : ((l_model_l (ZF.models_kpi_l Z))).IsRangeOf (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) H E) : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H.val E.val := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (sharp_l_val_full_l Z H x).mp hx
    obtain ⟨i, iy⟩ := (range y).mp hy
    exact ⟨i.val, (sharp_l_entry_iff_l Z i y E).mp iy⟩
  · rintro ⟨i, ix⟩
    have entry : Entry_d M i x E.val := ix
    obtain_dep ⟨i₀, x₀, edge, _, same⟩ :=
      (image_entries_l ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) (sharp_l_val_full_l Z) (f := E) rel i x).mp entry
    exact (sharp_l_val_full_l Z H x).mpr ⟨x₀, (range x₀).mpr ⟨i₀, edge⟩, same⟩

/-- The internal restriction and its range have exactly the rows of the
ambient restriction. Hence continuity of the actual graph holds in (l_model_l (ZF.models_kpi_l Z)). -/
theoremₛ sharp_l_enumeration_normal_l {α E H : ((l_model_l (ZF.models_kpi_l Z))).Domain}
    (fn : ((l_model_l (ZF.models_kpi_l Z))).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E α H) (range : ((l_model_l (ZF.models_kpi_l Z))).IsRangeOf (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) H E)
    (normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E.val α.val) :
    ((l_model_l (ZF.models_kpi_l Z))).IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E α H ∧ ((l_model_l (ZF.models_kpi_l Z))).IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E α := by
  have inj := sharp_l_val_inj_l Z
  have full := sharp_l_val_full_l Z
  have entry := sharp_l_entry_iff_l Z
  have ord := (KP.kp_ord_image_l (ZF.modelsKP (l_model_zf_l Z)) (ZF.modelsKP Z) ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full (a := α)).mpr normal.1.1.1.1
  have inc : ((l_model_l (ZF.models_kpi_l Z))).IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E α := by
    refine ⟨⟨⟨ord, fn.1, fn.2.1⟩, ?_⟩, ?_⟩
    · intro i hi x ix
      exact (KP.kp_ord_image_l (ZF.modelsKP (l_model_zf_l Z)) (ZF.modelsKP Z) ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full).mpr (normal.1.1.2 i.val hi x.val ((entry _ _ _).mp ix))
    · intro i hi j hj ij x y ix jy
      exact normal.1.2 i.val hi j.val hj ij x.val y.val ((entry _ _ _).mp ix) ((entry _ _ _).mp jy)
  have oneToOne : ((l_model_l (ZF.models_kpi_l Z))).IsSetInjective (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E := by
    intro i j x ix jx
    have hi := fn.input_mem_of_pairMember ix
    have hj := fn.input_mem_of_pairMember jx
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (l_model_zf_l Z)) (ord.mem hi) (ord.mem hj) with eq | lt | gt
    · exact eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP (l_model_zf_l Z)) x (inc.2 i hi j hj lt x x ix jx)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP (l_model_zf_l Z)) x (inc.2 j hj i hi gt x x jx ix)).elim
  refine ⟨⟨⟨fn, oneToOne⟩, ?_⟩, ⟨inc, inc.1, ?_⟩⟩
  · intro x hx
    obtain ⟨i, ix⟩ := (range x).mp hx
    exact ⟨i, fn.input_mem_of_pairMember ix, ix⟩
  · intro i hi x hx
    have limit := (KP.kp_limit_image_l (ZF.modelsKP (l_model_zf_l Z)) (ZF.modelsKP Z) ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full).mp hx.1
    obtain_dep ⟨r, R, cut, ran, union⟩ := normal.2.2 i.val hi x.val ⟨limit, (entry _ _ _).mp hx.2⟩
    obtain ⟨r₀, cut₀⟩ := ZF.exists_restriction (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) E i
    have restricted := cut₀.isSetFunctionFromTo fn (ord.transitive i hi)
    obtain ⟨R₀, ran₀⟩ := ZF.exists_range_of_setFunction (l_model_zf_l Z) (kp_pair_l (ZF.modelsKP (l_model_zf_l Z))) restricted.1 restricted.2.1
    have cut' := image_restriction_l (l_model_zf_l Z) Z ((Subtype.val : ((l_model_l (ZF.models_kpi_l Z))).Domain → M.Domain)) inj full fn.1.1 cut₀
    have ran' := sharp_l_range_image_l Z cut₀.1 ran₀
    have members (y : M.Domain) : M.mem y R₀.val ↔ M.mem y R :=
      (ran' y).trans ((exists_congr fun j => (cut'.2 j y).trans (cut.2 j y).symm).trans (ran y).symm)
    refine ⟨r₀, R₀, cut₀, ran₀, fun z => ⟨?_, ?_⟩⟩
    · intro hz
      obtain ⟨y, hy, zy⟩ := (union z.val).mp hz
      obtain ⟨y₀, hy₀, rfl⟩ := (full R₀ y).mp ((members y).mpr hy)
      exact ⟨y₀, hy₀, zy⟩
    · rintro ⟨y, hy, zy⟩
      exact (union z.val).mpr ⟨y.val, (members y.val).mp hy, zy⟩

end YesMetaZFC.SetTheory.InnerModel
