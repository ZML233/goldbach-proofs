import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinBlockEnumeration

/-! # 区块项值的实际集合图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M N : Structure.{u}} {𝒞 : OrderedPairConvention} {P : 𝒞.Interpretation M}
variable {ω T : M.Domain}

theoremₛ sharp_devlin_term_total_l {G : Type v} (a : G → N.Domain) (b : N.Domain)
    (t : Wt_term_m G (St_label_m P ω T)) : ∃ x, St_term_native_d P a b t x := by
  induction t with
  | gen i => exact ⟨a i, rfl⟩
  | app l n ts ih =>
    obtain_dep ⟨values, read⟩ := wt_collect_l ih
    by_cases h : ∃ x, St_unique_d l.formula (fun _ => b) (St_pad_m b values) x
    · obtain_dep ⟨x, hx⟩ := h
      exact ⟨x, values, read, Or.inl hx⟩
    · exact ⟨b, values, read, Or.inr ⟨h, rfl⟩⟩

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- Relate the actual block of index `i` to the value read by the truth table.
    Every entry of the block is taken from the same original graph `E`. -/
set_predicate Devlin_block_value_d / devlin_block_value_m (p w E S V C i x) in M using J, ext :=
  ⟪x ∈ C ∧ ∃ s ∈ S, Formula.satisfies_orderedPairMem_iff(s,x,V) ∧
    (∀ j ∈ w, ∃ q a, devlin_block_index_sat_l(p,w,i,j,q) ∧
      Formula.satisfies_orderedPairMem_iff(q,a,E) ∧ Formula.satisfies_orderedPairMem_iff(j,a,s))⟫

variable (Z : M.Models ZF)
variable {C : M.Domain} {hn : Nonempty ((fun a : M.Domain => {x : M.Domain // M.mem x a}) C)}

/-- The output graph is an actual set function. Its rows are term values on the
    original blocks, established by replacement from a relative truth table. -/
theoremₛ Devlin_blocks_m.term_value_graph_l {c R B θ H E : M.Domain} {r n : Nat}
    (blocks : Devlin_blocks_m (hn := hn) Z θ H E r n)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (tr : M.TransitiveSet C) (bc : M.mem B C)
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (wθ : M.mem ω θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) :
    ∃ G, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ C ∧
      ∃ y : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ → ((rt_model_l C hn)).Domain, (∀ i, Rd_entry_d i.val (y i).val G) ∧
        ∀ i, St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases blocks.head (blocks.tail i)) (⟨B, bc⟩ : ((rt_model_l C hn)).Domain) t (y i) := by
  let b : ((rt_model_l C hn)).Domain := ⟨B, bc⟩
  let w := blocks.blockLength
  let p := blocks.prefixLength
  obtainₛ S, fs := ⟪w ⟶ H⟫ using (kp_pair_l (ZF.modelsKP Z))
  let args (i : Fin (r + (n + 1))) : Term ((n + 1) + (r + 1) + 1) :=
    .bound (Fin.addCases (fun j : Fin r => (j.castSucc.natAdd (n + 1)).castSucc)
      (fun j : Fin (n + 1) => (j.castAdd (r + 1)).castSucc) i)
  let default : Term ((n + 1) + (r + 1) + 1) := .bound ((Fin.last r).natAdd (n + 1)).castSucc
  let out : Term ((n + 1) + (r + 1) + 1) := .bound (Fin.last (n + 1 + (r + 1)))
  let φ := st_term_m (kp_pair_l (ZF.modelsKP Z)) t args default out
  have φc : φ.FreeClosed := st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) t args default out (fun _ => rfl) rfl rfl
  let fixed : Fin (r + 1) → ((rt_model_l C hn)).Domain := Fin.lastCases b blocks.head
  obtain_dep ⟨V, readV⟩ := st_tuple_table_l Z (S := S) (Y := C) src tr (fun _ h => h)
    (pure_raise_m φ) (pure_raise_closed_l φ φc) (fun j => (fixed j).val) (fun j => (fixed j).property)
  have read (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) s (seq : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun j => (blocks.tail i j).val) s)
      (hs : M.mem s S) (x : ((rt_model_l C hn)).Domain) :
      Rd_entry_d s x.val V ↔ St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases blocks.head (blocks.tail i)) b t x := by
    let ρ := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1 (fun j => (blocks.tail i j).val)
      (fun j => (fixed j).val) x.val (fun j => (blocks.tail i j).property) (fun j => (fixed j).property)
      x.property
    let η : Env ((rt_model_l C hn)) ((n + 1) + (r + 1) + 1) := ⟨ρ.bound, ρ.free⟩
    have ea : (fun j => (args j).eval η) = Fin.addCases blocks.head (blocks.tail i) := by
      funext j
      refine Fin.addCases (motive := fun q => (args q).eval η =
        Fin.addCases blocks.head (blocks.tail i) q) ?_ ?_ j
      · intro q
        apply Subtype.ext
        simp only [args, η, ρ, fixed, pr_env_l, Pr_values_l, Definitional.Term.eval,
          Fin.addCases_left, Fin.lastCases_castSucc, Fin.addCases_right]
      · intro q
        apply Subtype.ext
        simp only [args, η, ρ, pr_env_l, Pr_values_l, Definitional.Term.eval, Fin.addCases_right,
          Fin.lastCases_castSucc, Fin.addCases_left]
    have eb : default.eval η = b := by
      apply Subtype.ext
      simp only [default, η, ρ, fixed, pr_env_l, Pr_values_l, Definitional.Term.eval,
        Fin.lastCases_castSucc, Fin.addCases_right, Fin.lastCases_last]
    have ex : out.eval η = x := by
      apply Subtype.ext
      simp only [out, η, ρ, pr_env_l, Pr_values_l, Definitional.Term.eval, Fin.lastCases_last]
    have native := st_term_native_sat_l (kp_pair_l (ZF.modelsKP Z)) (rt_model_ext_l Z.1 tr hn) t η args default out
    rw [ea, eb, ex] at native
    exact (readV _ s x.val (fun j => (blocks.tail i j).property) seq hs x.property).trans
      ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src hn (pure_raise_m φ) η).symm.trans
        ((pure_raise_sat_l φ η).trans native))
  have row (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) (x : ((rt_model_l C hn)).Domain) :
      Devlin_block_value_d (kp_pair_l (ZF.modelsKP Z)) p w E S V C i.val x.val ↔
        St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases blocks.head (blocks.tail i)) b t x := by
    constructor
    · rintro ⟨_, s, hs, edge, test⟩
      let fn := (fs s).mp hs
      obtain_dep ⟨a, seq, _⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) blocks.blockNum fn
      have same : a = fun j => (blocks.tail i j).val := by
        funext j
        obtain_dep ⟨b', nb'⟩ := num_exists_l (ZF.modelsKP Z) j.val
        have bw := num_lt_l Z.1 nb' blocks.blockNum j.isLt
        obtain_dep ⟨q, value, qi, qa, bs⟩ := test b' bw
        obtain_dep ⟨q', qi', row'⟩ := blocks.row i j b' nb'
        have be := (seq.entries b' (a j)).mpr ⟨j, nb', rfl⟩
        obtain_dep ⟨_, _, _, unique⟩ := sharp_devlin_block_index_exists_l Z hw reg wθ
          (num_mem_l Z.1 hw blocks.prefixNum) (num_mem_l Z.1 hw blocks.blockNum) bw i.property
        have qq' : q = q' := (unique q qi).trans (unique q' qi').symm
        have sameA := en.1.2 q value _ qa (qq'.symm ▸ row')
        exact (fn.1.2 b' _ _ be bs).trans sameA
      exact (read i s (same ▸ seq) hs x).mp edge
    · intro hx
      obtain_dep ⟨s, seq⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) (fun j => (blocks.tail i j).val)
      have hs := (fs s).mpr (seq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) blocks.blockNum (blocks.tail_mem i))
      refine ⟨x.property, s, hs, (read i s seq hs x).mpr hx, ?_⟩
      intro j jw
      obtain_dep ⟨l, nj⟩ := (wt_num_members_l Z.1 blocks.blockNum j).mp jw
      obtain_dep ⟨q, index, edge⟩ := blocks.row i l j nj
      exact ⟨q, (blocks.tail i l).val, index, edge, (seq.entries j _).mpr ⟨l, nj, rfl⟩⟩
  obtain ⟨y, values⟩ := Classical.axiomOfChoice (fun i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ =>
    sharp_devlin_term_total_l (Fin.addCases blocks.head (blocks.tail i)) b t)
  let ψ : BinarySchema 6 := {
    code := closedₛ devlin_block_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
  let ρ : Env M 6 := ⟨fun j => [p, w, E, S, V, C].get j, fun _ => B⟩
  have decode i x : ψ.denote ρ i x ↔ Devlin_block_value_d (kp_pair_l (ZF.modelsKP Z)) p w E S V C i x :=
    readₛ devlin_block_value_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ..
  obtain_dep ⟨G, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z (kp_pair_l (ZF.modelsKP Z)) ψ ρ (source := θ) (target := C)
    (fun i hi => ⟨(y ⟨i, hi⟩).val, (decode i _).mpr
      ((row ⟨i, hi⟩ (y ⟨i, hi⟩)).mpr (values ⟨i, hi⟩))⟩)
    (fun i hi x x' hx hx' => by
      have rx := (decode i x).mp hx
      have rx' := (decode i x').mp hx'
      exact congrArg Subtype.val (sharp_term_unique_l _ b t
        ((row ⟨i, hi⟩ ⟨x, rx.1⟩).mp rx)
        ((row ⟨i, hi⟩ ⟨x', rx'.1⟩).mp rx')))
    (fun i x _ hx => ((decode i x).mp hx).1)
  exact ⟨G, fn, y, fun i => (graph i.val (y i).val).mpr
    ⟨i.property, (decode i.val (y i).val).mpr ((row i (y i)).mpr (values i))⟩, values⟩

end YesMetaZFC.SetTheory.InnerModel
