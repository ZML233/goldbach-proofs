import Conjectures.YesMetaSetTheory.SharpNondomesticConeLimitObstruction.TopExtenderStrongTransport
import YesMetaZFC.Model.SetTheory.Internal.SyntaxSource
import YesMetaZFC.Model.SetTheory.Internal.TruthImage

/-! # 原阶段的公式码与赋值在临界秩段中的读回 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section

variable {X α V : M.Domain} (tx : M.TransitiveSet X)
  (cut : Nd_rank_cut_d X α V) (lim : M.IsLimitOrdinal α)
  (nx : Nonempty {x : M.Domain // M.mem x X}) (nv : Nonempty {x : M.Domain // M.mem x V})
  (px : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)
  (pv : ∀ a b, M.mem a V → M.mem b V → ∃ p, M.mem p V ∧ Pair_d M p a b)

include lim in
/-- The original space of all assignments is in the actual relative cut.
Every assignment a source can use is still present there. -/
theoremₛ nd_cut_assignment_space_l (ω : M.Domain) (hω : M.mem ω V)
    (A : (rt_model_l V nv).Domain) (E : (rt_model_l X nx).Domain)
    (space : (rt_model_l X nx).IsFunctionSpace (rt_pair_l tx nx Z.1 px) E ⟨ω, tx V cut.member ω hω⟩
      ⟨A.val, tx V cut.member A.val A.property⟩) :
    ∃ hE : M.mem E.val V, (rt_model_l V nv).IsFunctionSpace (rt_pair_l (cut.hierarchy.transitive_l tx cut.member) nv Z.1 pv) ⟨E.val, hE⟩ ⟨ω, hω⟩ A := by
  let sourceOmega : (rt_model_l X nx).Domain := ⟨ω, tx V cut.member ω hω⟩
  let sourceCarrier : (rt_model_l X nx).Domain := ⟨A.val, tx V cut.member A.val A.property⟩
  have hE : M.mem E.val V := cut.hierarchy.relations_mem_l tx cut.member lim hω A.property E.property
    (fun f hf p hp => by
      let g : (rt_model_l X nx).Domain := ⟨f, tx E.val E.property f hf⟩
      have fn := (rt_function_from_l tx nx Z.1 (KP.exists_pair (ZF.modelsKP Z)) px g sourceOmega sourceCarrier).mp
        ((space g).mp hf)
      exact (fn0_of_function_l (ZF.modelsKP Z) fn).1 p hp)
  refine ⟨hE, fun f => ?_⟩
  let g : (rt_model_l X nx).Domain := ⟨f.val, tx V cut.member f.val f.property⟩
  have sourceGraph : (rt_model_l X nx).IsSetFunctionFromTo (rt_pair_l tx nx Z.1 px) g sourceOmega sourceCarrier ↔
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val ω A.val :=
    rt_function_from_l tx nx Z.1 (KP.exists_pair (ZF.modelsKP Z)) px g sourceOmega sourceCarrier
  have cutGraph : (rt_model_l V nv).IsSetFunctionFromTo (rt_pair_l (cut.hierarchy.transitive_l tx cut.member) nv Z.1 pv) f ⟨ω, hω⟩ A ↔
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val ω A.val :=
    rt_function_from_l (cut.hierarchy.transitive_l tx cut.member) nv Z.1 (KP.exists_pair (ZF.modelsKP Z)) pv f ⟨ω, hω⟩ A
  exact (space g).trans (sourceGraph.trans cutGraph.symm)

end

section

variable {ω κ B X R α V : M.Domain} (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R)
  (cut : Nd_rank_cut_d X α V) (lim : M.IsLimitOrdinal α)
  (nx : Nonempty {x : M.Domain // M.mem x X}) (nv : Nonempty {x : M.Domain // M.mem x V})
  (pv : ∀ a b, M.mem a V → M.mem b V → ∃ p, M.mem p V ∧ Pair_d M p a b)

include lim in
/-- The source's full formula set is read literally in the critical cut.
Both directions cover all the original internal formula codes. -/
theoremₛ nd_cut_formula_codes_l (hω : M.mem ω V) (C : (rt_model_l X nx).Domain)
    (codes : Scode_d (rt_pair_l src.transitive nx Z.1 (src.algebra_l (ZF.modelsKP Z)).pair) ⟨ω, src.omega_mem⟩ C) :
    ∃ hC : M.mem C.val V, Scode_d (rt_pair_l (cut.hierarchy.transitive_l src.transitive cut.member) nv Z.1 pv) ⟨ω, hω⟩ ⟨C.val, hC⟩ := by
  let tx := src.transitive
  obtain_dep ⟨P, hPX, product⟩ := (src.algebra_l (ZF.modelsKP Z)).product ω ω src.omega_mem src.omega_mem
  have hPV := cut.hierarchy.relation_mem_l tx cut.member lim hω hω hPX
    (fun p hp => (product p).mp hp)
  obtain_dep ⟨Q, hQX, letters⟩ := (src.algebra_l (ZF.modelsKP Z)).product ω P src.omega_mem hPX
  have hQV := cut.hierarchy.relation_mem_l tx cut.member lim hω hPV hQX
    (fun p hp => (letters p).mp hp)
  obtain_dep ⟨D, hDX, programs⟩ := (src.sequences_l (ZF.modelsKP Z)).1 Q hQX
  have hDV := cut.hierarchy.relations_mem_l tx cut.member lim hω hQV hDX (fun F hF p hp => by
    obtain_dep ⟨n, hn, fn⟩ := (programs F).mp hF
    obtain_dep ⟨i, hi, c, hc, pair⟩ := (fn0_of_function_l (ZF.modelsKP Z) fn).1 p hp
    exact ⟨i, src.omega.transitive (ZF.modelsKP Z) n hn i hi, c, hc, pair⟩)
  have read (a n F r : (rt_model_l X nx).Domain) := rt_sformula_l (ZF.modelsKP Z) tx nx ((src.algebra_l (ZF.modelsKP Z)).pair) ⟨ω, src.omega_mem⟩ a n F r
  have hCV := cut.hierarchy.relation_mem_l tx cut.member lim hDV hω C.property (fun a ha => by
    let a₀ : (rt_model_l X nx).Domain := ⟨a, tx C.val C.property a ha⟩
    obtain_dep ⟨n, F, r, code⟩ := (codes a₀).mp ha
    obtain_dep ⟨pair, program, hr⟩ := (read a₀ n F r).mp code
    have hf := sfm_letter_function_l (ZF.modelsKP Z) src.omega program product letters
    exact ⟨F.val, (programs F.val).mpr ⟨n.val, program.1, hf⟩, r.val,
      src.omega.transitive (ZF.modelsKP Z) n.val program.1 r.val hr, pair⟩)
  refine ⟨hCV, fun a => ⟨?_, ?_⟩⟩
  · intro ha
    let a₀ : (rt_model_l X nx).Domain := ⟨a.val, tx V cut.member a.val a.property⟩
    obtain_dep ⟨n, F, r, code⟩ := (codes a₀).mp ha
    have hcode := (read a₀ n F r).mp code
    have hFr := hcode.1.mem_l M (cut.hierarchy.transitive_l src.transitive cut.member) a.property
    exact ⟨⟨n.val, (cut.hierarchy.transitive_l src.transitive cut.member) ω hω n.val hcode.2.1.1⟩, ⟨F.val, hFr.1⟩, ⟨r.val, hFr.2⟩,
      (rt_sformula_l (ZF.modelsKP Z) (cut.hierarchy.transitive_l src.transitive cut.member) nv pv ⟨ω, hω⟩ _ _ _ _).mpr hcode⟩
  · rintro ⟨n, F, r, code⟩
    let a₀ : (rt_model_l X nx).Domain := ⟨a.val, tx V cut.member a.val a.property⟩
    let n₀ : (rt_model_l X nx).Domain := ⟨n.val, tx V cut.member n.val n.property⟩
    let F₀ : (rt_model_l X nx).Domain := ⟨F.val, tx V cut.member F.val F.property⟩
    let r₀ : (rt_model_l X nx).Domain := ⟨r.val, tx V cut.member r.val r.property⟩
    exact (codes a₀).mpr ⟨n₀, F₀, r₀, (read a₀ n₀ F₀ r₀).mpr
      ((rt_sformula_l (ZF.modelsKP Z) (cut.hierarchy.transitive_l src.transitive cut.member) nv pv ⟨ω, hω⟩ a n F r).mp code)⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
