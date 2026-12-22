import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Internal.Support

/-! # 参数定义的二元关系与全内部初等性

为任意内部程序取支撑外的参数坐标。在实际内部 ω 上逐行追加翻译，
用原 AST 编译器展开关系原子，等号、或非和存在指令沿用原构造。
同一翻译同时在两个指定模型中读回，并通过原初等图搬运。
-/
namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 参数、右输入、左输入依次占据坐标 0、1、2。 -/
def sexp_env_l {N : Structure.{u}} (x y p : N.Domain) : Env N 3 :=
  ⟨Fin.cases p (Fin.cases y (fun _ => x)), fun _ => p⟩

private structure Sexp_context_d (ω X R S E p : M.Domain) (φ : Formula 1 3) : Prop where
  inhabited : ∃ x, M.mem x X
  parameter : M.mem p X
  space : M.IsFunctionSpace I E ω X
  definition : ∀ x y : {x : M.Domain // M.mem x X},
    M.PairMember I x.val y.val S ↔ Formula.satisfies
      (sexp_env_l (N := smdl_structure_l I (R := R) inhabited) x y ⟨p, parameter⟩) φ

private set_predicate Sexp_row_d / sexp_row_m (X R S E b p F n r G m v) in M using I :=
  ⟪∀ f ∈ E, sfs_entry(b, p, f) →
    (sfs_sat(X, S, E, F, n, r, f) ↔ sfs_sat(X, R, E, G, m, v, f))⟫

private theoremₛ sexp_row_extend_l (Z : M.Models ZF) {ω X R S E b p F n r G m v H l t}
    (row : Sexp_row_d I X R S E b p F n r G m v) (prog : Sfm_d I ω m G)
    (build : Sbuild_d I ω m G l H t) (hv : M.mem v m) :
    Sexp_row_d I X R S E b p F n r H l v := by
  intro f hf hp
  exact (row f hf hp).trans (build.sat_l I Z prog hv X R E f)

private theoremₛ sexp_compile_l (Z : M.Models ZF)
    {ω n F b X R S E p Y U V D q : M.Domain} {φ : Formula 1 3}
    (hw : M.IsOmega ω) (prog : Sfm_d I ω n F)
    (hb : M.mem b ω) (bound : Sbound_d I F b) (closed : φ.FreeClosed)
    (left : Sexp_context_d I ω X R S E p φ) (right : Sexp_context_d I ω Y U V D q φ) :
    ∃ m G, Sfm_d I ω m G ∧ ∀ r, M.mem r n → ∃ v, M.mem v m ∧
      Sexp_row_d I X R S E b p F n r G m v ∧ Sexp_row_d I Y U V D b q F n r G m v := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨H₀, evalLeft⟩ := seval_exists_l I Z X S E F prog.2.1.1
  obtain_dep ⟨H₁, evalRight⟩ := seval_exists_l I Z Y V D F prog.2.1.1
  obtain_dep ⟨σ, next, hσ⟩ := hw.1.2 b hb
  have build : ∀ k, M.mem k ω → M.MemberSubset k n →
      ∃ m G, Sfm_d I ω m G ∧ ∀ r, M.mem r k → ∃ v, M.mem v m ∧
        Sexp_row_d I X R S E b p F n r G m v ∧ Sexp_row_d I Y U V D b q F n r G m v := by
    apply hw.induction
    · obtainₛ A, read := ⟪k ∈ ω | k ⊆ n → ∃ m G, Sfm_d(ω, m, G) ∧
          (∀ r ∈ k, ∃ v ∈ m,
            Sexp_row_d(X, R, S, E, b, p, F, n, r, G, m, v) ∧
            Sexp_row_d(Y, U, V, D, b, q, F, n, r, G, m, v))⟫ using I
      exact ⟨A, read⟩
    · intro e empty _
      have start : Sfm_d I ω e e :=
        ⟨num_mem_l Z.1 hw (show Num_d 0 e from empty), Structure.IsSequenceOfLength.empty I empty,
          fun _ _ ⟨a, _, ha⟩ => (empty a ha).elim⟩
      exact ⟨e, e, start, fun r hr => (empty r hr).elim⟩
    · intro k hk ih l succ ln
      obtain_dep ⟨m, G, old, rows⟩ := ih (fun r hr => ln r ((succ r).mpr (Or.inl hr)))
      have kn := ln k succ.predecessor_mem
      obtain_dep ⟨c, kc⟩ := (prog.2.1.2.2 k).mp kn
      have keep {s H v} (add : Sbuild_d I ω m G s H v)
          (lastLeft : Sexp_row_d I X R S E b p F n k H s v)
          (lastRight : Sexp_row_d I Y U V D b q F n k H s v) :
          ∀ r, M.mem r l → ∃ t, M.mem t s ∧
            Sexp_row_d I X R S E b p F n r H s t ∧ Sexp_row_d I Y U V D b q F n r H s t := by
        intro r hr
        rcases (succ r).mp hr with rk | eq
        · obtain_dep ⟨t, ht, x, y⟩ := rows r rk
          exact ⟨t, add.span t ht, sexp_row_extend_l I Z x old add ht, sexp_row_extend_l I Z y old add ht⟩
        · have same := Z.1.eq_of_same_members r k eq
          subst r
          exact ⟨v, add.root, lastLeft, lastRight⟩
      rcases prog.2.2 k c kc with ⟨i, j, op, hi, hj⟩ | ⟨i, j, op, hi, hj⟩ |
        ⟨i, j, op, hi, hj⟩ | ⟨i, j, op, hi, hj⟩
      · let coordinates : Fin 3 → M.Domain := Fin.cases b (Fin.cases j (fun _ => i))
        obtain ⟨ib, jb⟩ := bound.operands_l I kc op
        have small : ∀ a, M.mem (coordinates a) σ :=
          Fin.cases next.predecessor_mem (Fin.cases ((next j).mpr (Or.inl jb))
            (fun _ => (next i).mpr (Or.inl ib)))
        obtain_dep ⟨s, H, v, add, compiled⟩ :=
          source_compile_core_l I Z hw (source_core_l φ) (source_core_closed_l φ closed) coordinates hσ small old
        have verify {A B C W a Hₛ : M.Domain} (context : Sexp_context_d I ω A B C W a φ)
            (evaluation : Seval_d I A C W F n Hₛ) :
            Sexp_row_d I A B C W b a F n k H s v := by
          intro f hf af
          have fn := (context.space f).mp hf
          obtain_dep ⟨x, hx, ix⟩ := fn.2.2 i hi
          obtain_dep ⟨y, hy, jy⟩ := fn.2.2 j hj
          let ρ : Env (smdl_structure_l I (R := B) context.inhabited) 3 :=
            sexp_env_l ⟨x, hx⟩ ⟨y, hy⟩ ⟨a, context.parameter⟩
          have vals : ∀ z, M.PairMember I (coordinates z) (ρ.bound z).val f :=
            Fin.cases af (Fin.cases jy (fun _ => ix))
          have body := (compiled A B context.inhabited W context.space f hf ρ vals).trans
            (source_core_sat_l φ ρ)
          exact (ssat_rel_l I Z prog evaluation kc op context.space hf ix jy).trans
            ((context.definition ⟨x, hx⟩ ⟨y, hy⟩).trans body.symm)
        exact ⟨s, H, add.program, keep add (verify left evalLeft) (verify right evalRight)⟩
      · obtain_dep ⟨s, H, add, reads⟩ := sfm_eq_l I Z hw old hi hj
        have verify {A B C W a Hₛ : M.Domain} (context : Sexp_context_d I ω A B C W a φ)
            (evaluation : Seval_d I A C W F n Hₛ) :
            Sexp_row_d I A B C W b a F n k H s m := by
          intro f hf _
          have fn := (context.space f).mp hf
          obtain_dep ⟨x, _, ix⟩ := fn.2.2 i hi
          obtain_dep ⟨y, _, jy⟩ := fn.2.2 j hj
          exact (ssat_eq_l I Z prog evaluation kc op context.space hf ix jy).trans
            (reads A B W f x y context.space hf ix jy).symm
        exact ⟨s, H, add.program, keep add (verify left evalLeft) (verify right evalRight)⟩
      · obtain_dep ⟨u, hu, xl, yl⟩ := rows i hi
        obtain_dep ⟨v, hv, xr, yr⟩ := rows j hj
        obtain_dep ⟨s, H, t, add, reads⟩ := sfm_nor_l I Z hw old hu hv
        have verify {A B C W a Hₛ : M.Domain}
            (evaluation : Seval_d I A C W F n Hₛ)
            (first : Sexp_row_d I A B C W b a F n i G m u)
            (second : Sexp_row_d I A B C W b a F n j G m v) :
            Sexp_row_d I A B C W b a F n k H s t := by
          intro f hf af
          exact (ssat_nor_l I Z prog evaluation kc op hf).trans
            ((not_congr (or_congr (first f hf af) (second f hf af))).trans (reads A B W f hf).symm)
        exact ⟨s, H, add.program, keep add (verify evalLeft xl xr) (verify evalRight yl yr)⟩
      · obtain_dep ⟨v, hv, xl, yl⟩ := rows j hj
        obtain_dep ⟨s, H, t, add, reads⟩ := sfm_ex_l I Z hw old hi hv
        have different : b ≠ i := fun eq => KP.mem_irrefl_d K b (eq.symm ▸ (bound.operands_l I kc op).1)
        have verify {A B C W a Hₛ : M.Domain}
            (context : Sexp_context_d I ω A B C W a φ) (evaluation : Seval_d I A C W F n Hₛ)
            (previous : Sexp_row_d I A B C W b a F n j G m v) :
            Sexp_row_d I A B C W b a F n k H s t := by
          intro f hf af
          have witness x g (hx : M.mem x A) (change : Senv_update_d I f i x g) :
              Ssat_d I A C W F n j g ↔ Ssat_d I A B W G m v g :=
            previous g ((context.space g).mpr (change.function_l I ((context.space f).mp hf) hi hx))
              ((change.2 b a).mpr (Or.inr ⟨different, af⟩))
          exact (ssat_exists_l I Z prog evaluation kc op hf).trans
            ((exists_congr fun x => exists_congr fun g => and_congr_right fun hx =>
              and_congr_right fun update => witness x g hx update).trans (reads A B W f hf).symm)
        exact ⟨s, H, add.program, keep add (verify left evalLeft xl) (verify right evalRight yl)⟩
  exact build n prog.1 (fun _ h => h)

/-- 原图把定义参数送到其像时，保留扩张关系的全部内部程序，包括非标准码。 -/
theoremₛ Smap_d.definable_relation_l (Z : M.Models ZF) {ω c d c' d' X R S Y U V p q f}
    (hw : M.IsOmega ω) (mx : Smdl_d I c X R) (my : Smdl_d I d Y U)
    (sx : Smdl_d I c' X S) (sy : Smdl_d I d' Y V)
    (map : Smap_d I ω c d X Y f) (pq : M.PairMember I p q f)
    (φ : Formula 1 3) (closed : φ.FreeClosed)
    (left : ∀ x y : {x : M.Domain // M.mem x X}, M.PairMember I x.val y.val S ↔
      Formula.satisfies (sexp_env_l (N := smdl_structure_l I (R := R) mx.2.1)
        x y ⟨p, map.1.1.input_mem_of_pairMember pq⟩) φ)
    (right : ∀ x y : {x : M.Domain // M.mem x Y}, M.PairMember I x.val y.val V ↔
      Formula.satisfies (sexp_env_l (N := smdl_structure_l I (R := U) my.2.1)
        x y ⟨q, map.1.1.output_mem_of_pairMember pq⟩) φ) :
    Smap_d I ω c' d' X Y f := by
  obtainₛ E, spaceX := ⟪ω ⟶ X⟫ using I
  obtainₛ D, spaceY := ⟪ω ⟶ Y⟫ using I
  obtain_dep ⟨C, codes, elementary⟩ := map.2
  have pX := map.1.1.input_mem_of_pairMember pq
  have qY := map.1.1.output_mem_of_pairMember pq
  let contextX : Sexp_context_d I ω X R S E p φ := ⟨mx.2.1, pX, spaceX, left⟩
  let contextY : Sexp_context_d I ω Y U V D q φ := ⟨my.2.1, qY, spaceY, right⟩
  refine ⟨map.1, C, codes, fun a g h ac gg hh images => ?_⟩
  obtain_dep ⟨n, F, r, code, prog, hr⟩ := (codes a).mp ac
  have original : Sformula_d I ω a n F r := ⟨code, prog, hr⟩
  obtain_dep ⟨b, hb, bound⟩ := sbound_exists_l I Z hw prog
  obtain_dep ⟨m, G, compiled, read⟩ := sexp_compile_l I Z hw prog hb bound closed contextX contextY
  obtain_dep ⟨v, hv, readX, readY⟩ := read r hr
  obtain_dep ⟨g', ug, gg'⟩ := senv_update_exists_l I Z gg hb pX
  obtain_dep ⟨h', uh, hh'⟩ := senv_update_exists_l I Z hh hb qY
  have next : Smap_assign_d I ω f g' h' := by
    intro i hi x y ix xy
    rcases (ug.2 i x).mp ix with ⟨atParameter, value⟩ | ⟨different, old⟩
    · have xq : M.PairMember I x q f := value.symm ▸ pq
      exact (uh.2 i y).mpr (Or.inl ⟨atParameter, map.1.1.1.2 x y q xy xq⟩)
    · exact (uh.2 i y).mpr (Or.inr ⟨different, images i hi x y old xy⟩)
  obtain_dep ⟨a', code'⟩ := I.total G v
  have translated : Sformula_d I ω a' m G v := ⟨code', compiled, hv⟩
  have transfer := elementary a' g' h' ((codes a').mpr ⟨m, G, v, translated⟩) gg' hh' next
  have outside := KP.mem_irrefl_d (ZF.modelsKP Z) b
  have mg := (spaceX g).mpr gg
  have mg' := (spaceX g').mpr gg'
  have mh := (spaceY h).mpr hh
  have mh' := (spaceY h').mpr hh'
  calc
    Satisfies_d I ω c' a g ↔ Ssat_d I X S E F n r g := satisfies_decode_l I Z.1 sx original spaceX
    _ ↔ Ssat_d I X S E F n r g' := ssat_agree_l I Z prog bound spaceX hr mg mg' (ug.agree_l I outside)
    _ ↔ Ssat_d I X R E G m v g' := readX g' mg' ((ug.2 b p).mpr (Or.inl ⟨rfl, rfl⟩))
    _ ↔ Ssat_d I Y U D G m v h' := (satisfies_decode_l I Z.1 mx translated spaceX).symm.trans
      (transfer.trans (satisfies_decode_l I Z.1 my translated spaceY))
    _ ↔ Ssat_d I Y V D F n r h' := (readY h' mh' ((uh.2 b q).mpr (Or.inl ⟨rfl, rfl⟩))).symm
    _ ↔ Ssat_d I Y V D F n r h := (ssat_agree_l I Z prog bound spaceY hr mh mh' (uh.agree_l I outside)).symm
    _ ↔ Satisfies_d I ω d' a h := (satisfies_decode_l I Z.1 sy original spaceY).symm

end YesMetaZFC.SetTheory.Internal
