import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import YesMetaZFC.Model.SetTheory.EM.TailRegression

/-! # The finite evaluation of standard terms in the original source -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Bind all term values before interpreting the formula on them. The ambient
slots are the ordered support, the base parameters, and the default point. -/
noncomputable def bl_term_formula_m {ω T : M.Domain} {n d : Nat}
    (φ : Formula 0 n) (ts : Fin n → Wt_term_m (Fin d) (St_label_m I ω T)) :
    Formula 0 (d+1) :=
  st_bind_m n fun _ p w => .conj
    (st_conj_m fun i => st_term_m I (ts i) (fun j => p j.castSucc) (p (Fin.last d)) (w i))
    (φ.bind w)

theoremₛ bl_term_formula_closed_l {ω T : M.Domain} {n d : Nat}
    (φ : Formula 0 n) (closed : φ.FreeClosed)
    (ts : Fin n → Wt_term_m (Fin d) (St_label_m I ω T)) :
    (bl_term_formula_m I φ ts).FreeClosed := by
  apply st_bind_closed_l
  intro b p w hp hw
  exact ⟨st_conj_closed_l _ (fun i => st_term_closed_l I (ts i) _ _ _
      (fun j => hp j.castSucc) (hp (Fin.last d)) (hw i)),
    (Definitional.Formula.freeClosed_bind_iff_of_closed w hw φ).mpr closed⟩

variable (Z : M.Models ZF)

include Z in
theoremₛ bl_term_formula_sat_l
    {ω c X R B C S T D K : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d I ω c X B C S T D K)
    {n d : Nat} (φ : Formula 0 n) (ts : Fin n → Wt_term_m (Fin d) (St_label_m I ω T))
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) (d+1))
    (hB : ρ.bound (Fin.last d) = ⟨B, weak.point⟩)
    (xs : Fin n → {x // M.mem x X})
    (eval : ∀ i, Wt_eval_d I K (fun j => (ρ.bound j.castSucc).val)
      (St_realize_m I (ts i)) (xs i).val) :
    (Definitional.Semantics.satisfies Semantics.interpretation) ρ (bl_term_formula_m I φ ts) ↔
      (Definitional.Semantics.satisfies Semantics.interpretation) (⟨xs, ρ.free⟩ : Env (smdl_structure_l I (R := R) src.1.2.1) n) φ := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let body (b : Nat) (p : Fin (d+1) → Term b) (w : Fin n → Term b) : Formula 0 b :=
    .conj (st_conj_m fun i => st_term_m I (ts i) (fun j => p j.castSucc) (p (Fin.last d)) (w i))
      (φ.bind w)
  let P (v : Fin n → N.Domain) : Prop := (∀ i, v i = xs i) ∧ (Definitional.Semantics.satisfies Semantics.interpretation) (⟨v, ρ.free⟩ : Env N n) φ
  have read (b : Nat) (η : Env N b) (p : Fin (d+1) → Term b) (w : Fin n → Term b)
      (hp : ∀ j, (p j).eval η = ρ.bound j) (he : η.free = ρ.free) :
      (Definitional.Semantics.satisfies Semantics.interpretation) η (body b p w) ↔ P (fun i => (w i).eval η) := by
    have each (i : Fin n) :
        (Definitional.Semantics.satisfies Semantics.interpretation) η (st_term_m I (ts i) (fun j => p j.castSucc) (p (Fin.last d)) (w i)) ↔
          (w i).eval η = xs i := by
      have h := st_term_sat_l I Z hw src.1 ⟨B, weak.point⟩ weak
        (smem_ext_l I src.1 src.2 tr Z.1)
        (ts i) η (fun j => p j.castSucc) (p (Fin.last d)) (w i) ((hp _).trans hB)
      have same : (fun j : Fin d => ((p j.castSucc).eval η).val) =
          (fun j => (ρ.bound j.castSucc).val) := funext fun j => congrArg Subtype.val (hp j.castSucc)
      rw [same] at h
      refine h.trans ⟨fun val => Subtype.ext
        (wt_eval_unique_l I Z.1 weak.graph.1 _ _ val (eval i)), fun e => ?_⟩
      exact e.symm ▸ eval i
    have inst : (Definitional.Semantics.satisfies Semantics.interpretation) η (φ.bind w) ↔ (Definitional.Semantics.satisfies Semantics.interpretation)
        (⟨fun i => (w i).eval η, ρ.free⟩ : Env N n) φ := by
      refine (Definitional.Semantics.satisfies_bind Semantics.interpretation η w φ).trans ?_
      have eq : Definitional.Env.substitute η w = (⟨fun i => (w i).eval η, ρ.free⟩ : Env N n) :=
        congrArg (fun f => (⟨fun i => (w i).eval η, f⟩ : Env N n)) he
      rw [eq]
    change (_ ∧ _) ↔ _
    exact and_congr ((st_conj_sat_l η _).trans (forall_congr' each)) inst
  have sem : (Definitional.Semantics.satisfies Semantics.interpretation) ρ (bl_term_formula_m I φ ts) ↔ ∃ v, P v :=
    st_bind_sat_l ρ body P read
  refine sem.trans ⟨?_, fun truth => ⟨xs, fun _ => rfl, truth⟩⟩
  rintro ⟨v, hv, truth⟩
  change (Definitional.Semantics.satisfies Semantics.interpretation) (⟨v, ρ.free⟩ : Env N n) φ at truth
  rw [funext hv] at truth
  exact truth

/-- The source has definable Skolem witnesses. Each witness formula uses the
ordinary input slots and the last slot as its unique output. -/
noncomputable def Bl_witness_d (N : Structure.{u}) : Prop :=
  ∀ {n} (φ : Formula 0 (n+1)), φ.FreeClosed →
    ∃ ψ : Formula 0 (n+1), ψ.FreeClosed ∧
      ∀ ρ : Env N n, (∃ x, (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push x) φ) →
        ∃ x, St_unique_d ψ ρ.free ρ.bound x ∧ (Definitional.Semantics.satisfies Semantics.interpretation) (ρ.push x) φ

end YesMetaZFC.SetTheory.Internal
