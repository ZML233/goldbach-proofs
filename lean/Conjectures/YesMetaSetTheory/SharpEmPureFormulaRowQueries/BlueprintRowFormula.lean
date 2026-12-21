import YesMetaZFC.Model.SetTheory.EM.BlueprintLong
import YesMetaZFC.Model.SetTheory.EM.FiniteSupport
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.ReverseRealizationUniform

/-! # 同一递增支撑上的原有限项行公式 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
set_predicate Bl_query_support_d / bl_query_support_m (α p w v d h) in M using J, ext :=
  ⟪fn0_sat_l(d, α, h) ∧ Formula.satisfies_isIncreasingOrdinalSequence_iff(h, d) ∧
    (∀ a, (∃ j, rd_entry0_sat_l(j, a, h)) ↔ (bl_uses_sat_l(p, w, a) ∨ bl_uses_sat_l(p, v, a)))⟫

/-- 给定支撑的每个名字，源赋值与对应的自然数位置读取同一对象。 -/
set_predicate Bl_query_place_d / bl_query_place_m (h s f) in M :=
  ⟪∀ j a, rd_entry0_sat_l(j, a, h) → (∀ x, rd_entry0_sat_l(j, x, s) ↔ rd_entry0_sat_l(a, x, f))⟫

variable (Z : M.Models ZF)

include Z in
private theoremₛ bl_query_letters_l {α B B₀ A o p : M.Domain} {m : Nat}
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (letters : Fin m → M.Domain) (inside : ∀ j, M.mem (letters j) A) :
    ∃ tags : Fin m → Option {a // M.mem a α}, ∀ j,
      match tags j with
      | none => KPair_d M (letters j) o B
      | some a => KPair_d M (letters j) p a.val := by
  refine wt_collect_l (P := fun (j : Fin m) (tag : Option {a // M.mem a α}) =>
    match tag with
    | none => KPair_d M (letters j) o B
    | some a => KPair_d M (letters j) p a.val) ?_
  intro j
  rcases (abc.read _).mp (inside j) with ⟨b, hb, pair⟩ | ⟨a, ha, pair⟩
  · exact ⟨none, base b hb ▸ pair⟩
  · exact ⟨some ⟨a, ha⟩, pair⟩

include Z in
private theoremₛ bl_word_names_l {ω α B B₀ A o p w : M.Domain}
    (standard : Omega_std_d ω) (abc : Ep_alphabet_d α B₀ A o p)
    (base : ∀ b, M.mem b B₀ → b = B) (finite : ∃ m, M.mem m ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A) :
    ∃ names : List {a // M.mem a α}, ∀ a,
      Bl_uses_d p w a ↔ ∃ b, b ∈ names ∧ b.val = a := by
  obtain_dep ⟨m, mω, fn⟩ := finite
  obtain_dep ⟨n, nm⟩ := standard m mω
  obtain_dep ⟨letters, seq, inA⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nm fn
  obtain_dep ⟨tags, tagged⟩ := bl_query_letters_l Z abc base letters inA
  refine ⟨(List.ofFn tags).filterMap id, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨j, letter, entry, name⟩
    obtain_dep ⟨k, _, rfl⟩ := (seq.entries j letter).mp entry
    cases ht : tags k with
    | none =>
      have tag : KPair_d M (letters k) o B := by simpa only [ht] using tagged k
      exact (abc.distinct (kpair_injective_l M tag name).1).elim
    | some b =>
      have tag : KPair_d M (letters k) p b.val := by simpa only [ht] using tagged k
      exact ⟨b, List.mem_filterMap.mpr ⟨tags k, List.mem_ofFn.mpr ⟨k, rfl⟩, ht⟩,
        (kpair_injective_l M tag name).2⟩
  · rintro ⟨b, hb, rfl⟩
    obtain_dep ⟨option, ho, htag⟩ := List.mem_filterMap.mp hb
    obtain_dep ⟨j, rfl⟩ := List.mem_ofFn.mp ho
    have chosen : tags j = some b := htag
    have tag : KPair_d M (letters j) p b.val := by simpa only [chosen] using tagged j
    obtain_dep ⟨i, ni⟩ := num_exists_l (ZF.modelsKP Z) j.val
    exact ⟨i, letters j, (seq.entries i _).mpr ⟨j, ni, rfl⟩, tag⟩

include Z in
/-- 两个实际参数词的全部序数名字，按原序数次序编号。 -/
theoremₛ bl_query_support_exists_l {ω α B B₀ A o p w v : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (ord : M.IsOrdinal α)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (left : ∃ m, M.mem m ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (right : ∃ m, M.mem m ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m A) :
    ∃ d h, M.mem d ω ∧ Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d h := by
  obtain_dep ⟨b, hb⟩ := bl_word_names_l Z standard abc base left
  obtain_dep ⟨c, hc⟩ := bl_word_names_l Z standard abc base right
  obtain_dep ⟨names, ordered, members⟩ := wt_ordinal_sort_l Z.1 ord (b ++ c)
  obtain_dep ⟨d, h, nd, seq, fn, inc⟩ := wt_support_sequence_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hw ord names ordered
  refine ⟨d, h, num_mem_l Z.1 hw nd, fn0_of_function_l (ZF.modelsKP Z) fn, inc, ?_⟩
  intro a
  constructor
  · rintro ⟨j, ja⟩
    obtain_dep ⟨i, _, ia⟩ := (seq.entries j a).mp ja
    let name := names.get i
    rcases List.mem_append.mp ((members name).mp (List.get_mem names i)) with ib | ic
    · exact Or.inl ((hb a).mpr ⟨name, ib, ia⟩)
    · exact Or.inr ((hc a).mpr ⟨name, ic, ia⟩)
  · intro used
    obtain ⟨name, hm, eq⟩ : ∃ name, name ∈ b ++ c ∧ name.val = a := by
      rcases used with hw' | hv'
      · obtain_dep ⟨name, hm, eq⟩ := (hb a).mp hw'
        exact ⟨name, List.mem_append.mpr (Or.inl hm), eq⟩
      · obtain_dep ⟨name, hm, eq⟩ := (hc a).mp hv'
        exact ⟨name, List.mem_append.mpr (Or.inr hm), eq⟩
    obtain ⟨i, hi⟩ := List.get_of_mem ((members name).mpr hm)
    obtain_dep ⟨j, nj⟩ := num_exists_l (ZF.modelsKP Z) i.val
    exact ⟨j, (seq.entries j a).mpr ⟨i, nj, (congrArg Subtype.val hi).trans eq⟩⟩

include Z in
/-- 反编译真实标签，按照共同支撑代入实际词的每个输入槽。公式对所有
    编码源结构及相应赋值同时读取原 `Ep_eval_d`。 -/
theoremₛ bl_row_formula_l {ω α B B₀ A o p l w a i m len F r d₀ h : M.Domain} {d : Nat}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (label : KPair_d M l a i) (iω : M.mem i ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (nd : Num_d d d₀) (chart : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h d₀ α)
    (cover : ∀ a, Bl_uses_d p w a → ∃ j, Rd_entry_d j a h) :
    ∃ ψ : Formula 0 (d+2), ψ.FreeClosed ∧
      ∀ {c X R n s f : M.Domain} (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
      (tr : M.TransitiveSet X) (hB : M.mem B X) (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
      (place : Bl_query_place_d h s f),
      let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
      let u : N.Domain := ⟨B, hB⟩
      ∀ (coords : Fin d → N.Domain),
        (∀ j k, Num_d j.val k → Rd_entry_d k (coords j).val s) → ∀ x : N.Domain,
        (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m (fun _ => u) (Fin.lastCases u coords) x) ψ ↔
          Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x.val := by
  obtain_dep ⟨m₀, nm⟩ := standard m mω
  obtain_dep ⟨r₀, nr⟩ := standard r (hw.transitive (ZF.modelsKP Z) len form.2.1.1 r form.2.2)
  obtain_dep ⟨letters, seq, inA⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nm word
  obtain_dep ⟨tags, tagged⟩ := bl_query_letters_l Z abc base letters inA
  let slot (j : Fin m₀) (k : Option (Fin d)) : Prop :=
    match k with
    | none => KPair_d M (letters j) o B
    | some i => ∃ a q, Num_d i.val q ∧ Rd_entry_d q a h ∧ KPair_d M (letters j) p a
  obtain_dep ⟨slots, reads⟩ := wt_collect_l (fun j : Fin m₀ => show ∃ k, slot j k from by
    cases ht : tags j with
    | none => exact ⟨none, by simpa only [ht] using tagged j⟩
    | some a =>
      have tag : KPair_d M (letters j) p a.val := by simpa only [ht] using tagged j
      obtain_dep ⟨q, nq⟩ := num_exists_l (ZF.modelsKP Z) j.val
      have used : Bl_uses_d p w a.val := ⟨q, letters j, (seq.entries q _).mpr ⟨j, nq, rfl⟩, tag⟩
      obtain_dep ⟨k, ka⟩ := cover a.val used
      obtain_dep ⟨i, ni⟩ := (wt_num_members_l Z.1 nd k).mp (chart.input_mem_of_pairMember ka)
      exact ⟨some i, a.val, k, ni, ka, tag⟩)
  obtain_dep ⟨φ, closed, value⟩ := st_wsk_template_uniform_l Z hw form iω nm nr
  let z : Term (d+2) := .bound (Fin.last d).castSucc
  let out : Term (d+2) := .bound (Fin.last (d+1))
  let input (j : Fin m₀) : Term (d+2) :=
    match slots j with
    | none => z
    | some i => .bound i.castSucc.castSucc
  have closedInput (i : Fin (m₀+1)) :
      (Fin.lastCases (motive := fun _ => Term (d+2)) z input i).freeSupport = [] := by
    refine Fin.lastCases (motive := fun j : Fin (m₀+1) =>
      (Fin.lastCases (motive := fun _ => Term (d+2)) z input j).freeSupport = [])
      ?_ (fun j => ?_) i
    · rw [Fin.lastCases_last]
      rfl
    · rw [Fin.lastCases_castSucc]
      cases hs : slots j <;> simp only [input, hs, z, Definitional.Term.freeSupport_bound]
  refine ⟨st_value_m φ (Fin.lastCases z input) z out,
    st_value_closed_l φ closed _ closedInput z out rfl rfl, ?_⟩
  intro c X R n s f source tr hB sf place
  dsimp only
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
  let u : N.Domain := ⟨B, hB⟩
  intro coords atSlot x
  let η : Env N (d+2) := St_env_m (fun _ => u) (Fin.lastCases u coords) x
  let args (j : Fin m₀) : N.Domain := (input j).eval η
  have default : z.eval η = u := by
    change Fin.lastCases x (Fin.lastCases u coords) (Fin.last d).castSucc = u
    rw [Fin.lastCases_castSucc, Fin.lastCases_last]
  have last : out.eval η = x := by
    change Fin.lastCases x (Fin.lastCases u coords) (Fin.last (d+1)) = x
    rw [Fin.lastCases_last]
  have argsRead : (fun j =>
      (Fin.lastCases (motive := fun _ => Term (d+2)) z input j).eval η) =
      Fin.lastCases u args := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.lastCases_last] using default
    · simp only [Fin.lastCases_castSucc, args]
  have inputRead (j : Fin m₀) (y : M.Domain) :
      Ep_read_d o p f (letters j) y ↔ (args j).val = y := by
    cases hs : slots j with
    | none =>
      have tag : KPair_d M (letters j) o B := by simpa only [slot, hs] using reads j
      have eq : args j = u := by simpa only [args, input, hs] using default
      rw [eq]
      constructor
      · rintro (same | ⟨k, other, _⟩)
        · exact (kpair_injective_l M tag same).2
        · exact (abc.distinct (kpair_injective_l M tag other).1).elim
      · intro h
        exact Or.inl (h ▸ tag)
    | some i =>
      have named : ∃ a q, Num_d i.val q ∧ Rd_entry_d q a h ∧ KPair_d M (letters j) p a :=
        by simpa only [slot, hs] using reads j
      obtain_dep ⟨a, q, nq, qa, tag⟩ := named
      have eq : args j = coords i := by
        change (input j).eval η = coords i
        simp only [input, hs, Term.eval_bound, η, St_env_m, Fin.lastCases_castSucc]
      have xy : Rd_entry_d a y f ↔ (coords i).val = y :=
        (place q a qa y).symm.trans ⟨fun h => sf.1.2 q (coords i).val y (atSlot i q nq) h,
          fun h => h ▸ atSlot i q nq⟩
      rw [eq]
      constructor
      · rintro (other | ⟨b, other, by₀⟩)
        · exact (abc.distinct (kpair_injective_l M other tag).1).elim
        · obtain ⟨_, rfl⟩ := kpair_injective_l M tag other
          exact xy.mp by₀
      · intro h
        exact Or.inr ⟨a, tag, xy.mpr h⟩
  obtain_dep ⟨t, ts⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) (fun j => (args j).val)
  have inst : Ep_inst_d o p w f t := by
    intro j y
    constructor
    · intro jy
      obtain_dep ⟨i, ni, iy⟩ := (ts.entries j y).mp jy
      exact ⟨letters i, (seq.entries j _).mpr ⟨i, ni, rfl⟩, (inputRead i y).mpr iy⟩
    · rintro ⟨a, ja, ay⟩
      obtain_dep ⟨i, ni, rfl⟩ := (seq.entries j a).mp ja
      exact (ts.entries j y).mpr ⟨i, ni, (inputRead i y).mp ay⟩
  obtain_dep ⟨q, qt⟩ := (kp_pair_l (ZF.modelsKP Z)).total l t
  have eval : Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x.val ↔ Wsk_value_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a i t x.val := by
    constructor
    · rintro ⟨t', q', rel, inst', pair, choice⟩
      have eq := rel.eq_of_pairMember_iff Z.1 ts.pairs (fun j y => (inst' j y).trans (inst j y).symm)
      subst t'
      exact (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) label pair).mp choice
    · intro h
      exact ⟨t, q, ts.pairs, inst, qt, (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) label qt).mpr h⟩
  change (Definitional.Semantics.satisfies Semantics.interpretation) η (st_value_m φ (Fin.lastCases z input) z out) ↔ _
  refine (st_value_sat_l (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) source.1 source.2 tr Z.1) η φ _ z out).trans ?_
  rw [argsRead, default, last]
  exact (value source tr hB args ts x).symm.trans eval.symm

end YesMetaZFC.SetTheory.Internal
