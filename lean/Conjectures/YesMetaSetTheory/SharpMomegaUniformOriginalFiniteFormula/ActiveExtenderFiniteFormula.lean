import Conjectures.YesMetaSetTheory.SharpMomegaUniformOriginalFiniteFormula.ActiveExtenderFiniteColumns
import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderAtomTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 原顶扩张子文字的有限有界量词

Mitchell–Steel 引理 2.1 的有限量词步。三个语法槽读取同一个内部枚举，
第 25 轮的原正负原子图给出一份正索引集。有限全称或存在式在该索引集上
核验，仍使用一个原顶扩张子片段和一个被动 Σ₁ 公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

inductive MomegaFiniteQuantifier where
  | all
  | some

def MomegaFiniteQuantifier.holds (q : MomegaFiniteQuantifier) (G : M.Domain)
    (p : M.Domain → Prop) : Prop :=
  match q with
  | .all => ∀ x, M.mem x G → p x
  | .some => ∃ x, M.mem x G ∧ p x

structure MomegaExtenderLiteral where
  piece : MomegaAtomSlot
  test : MomegaAtomSlot
  bound : MomegaAtomSlot
  negated : Bool

private def momega_literal_sign_l (negated : Bool) (p : Prop) : Prop :=
  match negated with
  | false => p
  | true => ¬ p

def MomegaExtenderLiteral.holds (p : MomegaExtenderLiteral) (k : M.Models KP)
    (ω κ L X F x a g ξ : M.Domain) : Prop :=
  momega_literal_sign_l p.negated (Momega_extender_atom_d k ω κ L X F
    (p.piece.value x a) (p.test.value x g) (p.bound.value x ξ))

private theoremₛ momega_literal_sign_iff_l (negated : Bool) {A B : Prop} (same : A ↔ B) :
    momega_literal_sign_l negated A ↔ momega_literal_sign_l negated B := by
  cases negated with
  | false => exact same
  | true => exact not_congr same

private theoremₛ MomegaFiniteQuantifier.enumeration_l (q : MomegaFiniteQuantifier)
    {n G f : M.Domain} (fn : Fn0_d n G f)
    (onto : ∀ x, M.mem x G → ∃ i, M.mem i n ∧ Rd_entry_d i x f)
    {P Q : M.Domain → Prop} (row : ∀ i x, Rd_entry_d i x f → (P x ↔ Q i)) :
    q.holds G P ↔ q.holds n Q := by
  cases q with
  | all =>
    constructor
    · intro every i hi
      obtain ⟨x, xG, ix⟩ := fn.2.1 i hi
      exact (row i x ix).mp (every x xG)
    · intro every x xG
      obtain ⟨i, hi, ix⟩ := onto x xG
      exact (row i x ix).mpr (every i hi)
  | some =>
    constructor
    · rintro ⟨x, xG, yes⟩
      obtain ⟨i, hi, ix⟩ := onto x xG
      exact ⟨i, hi, (row i x ix).mp yes⟩
    · rintro ⟨i, hi, yes⟩
      obtain ⟨x, xG, ix⟩ := fn.2.1 i hi
      exact ⟨x, xG, (row i x ix).mpr yes⟩

private def momega_scan_m {d} (q : MomegaFiniteQuantifier) (negated : Bool)
    (n Pos : Term d) : Formula 1 d :=
  let bit : Formula 1 (d + 1) := .mem .newest Pos.weaken
  let test := match negated with
    | false => bit
    | true => .neg bit
  match q with
  | .all => Formula.forallMem n test
  | .some => Formula.existsMem n test

private theoremₛ momega_scan_delta_l {d} (q : MomegaFiniteQuantifier) (negated : Bool)
    (n Pos : Term d) : (momega_scan_m q negated n Pos).IsDelta0 := by
  cases q <;> cases negated
  · exact .forallMem _ (.mem ..)
  · exact .forallMem _ (.neg (.mem ..))
  · exact .existsMem _ (.mem ..)
  · exact .existsMem _ (.neg (.mem ..))

private theoremₛ momega_scan_closed_l (q : MomegaFiniteQuantifier) (negated : Bool) :
    (momega_scan_m q negated (.bound 5) (.newest : Term 15)).FreeClosed := by
  cases q <;> cases negated <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

private theoremₛ momega_scan_sat_l {d} (q : MomegaFiniteQuantifier) (negated : Bool)
    (ρ : Env M d) (n Pos : Term d) : Formula.satisfies ρ (momega_scan_m q negated n Pos) ↔
      q.holds (n.eval ρ) (fun i => momega_literal_sign_l negated (M.mem i (Pos.eval ρ))) := by
  cases q <;> cases negated <;>
    simp only [momega_scan_m, momega_literal_sign_l,
      MomegaFiniteQuantifier.holds, Formula.satisfies_forallMem_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Definitional.Term.eval_weaken] <;> rfl

private noncomputable def momega_scan_guard_m (q : MomegaFiniteQuantifier)
    (p : MomegaExtenderLiteral) : Formula 1 15 :=
  .conj (momega_finite_bound_m (.bound 6) (.bound 11) (.bound 5) (.bound 4))
    (.conj (p.piece.columnFormula (.bound 5) (.bound 4) (.bound 12) (.bound 3))
    (.conj (p.test.columnFormula (.bound 5) (.bound 4) (.bound 13) (.bound 2))
    (.conj (p.bound.columnFormula (.bound 5) (.bound 4) (.bound 14) (.bound 1))
      (momega_scan_m q p.negated (.bound 5) .newest))))

private theoremₛ momega_scan_guard_delta_l (q : MomegaFiniteQuantifier) (p : MomegaExtenderLiteral) :
    (momega_scan_guard_m q p).IsDelta0 :=
  .conj (.conj (.mem ..) (.conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))))
    (.conj (p.piece.column_delta_l ..) (.conj (p.test.column_delta_l ..)
    (.conj (p.bound.column_delta_l ..) (momega_scan_delta_l ..))))

private theoremₛ momega_scan_guard_closed_l (q : MomegaFiniteQuantifier) (p : MomegaExtenderLiteral) :
    (momega_scan_guard_m q p).FreeClosed :=
  ⟨momega_finite_bound_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    p.piece.column_closed_l _ _ _ _ rfl rfl rfl rfl,
    p.test.column_closed_l _ _ _ _ rfl rfl rfl rfl,
    p.bound.column_closed_l _ _ _ _ rfl rfl rfl rfl, momega_scan_closed_l ..⟩

private theoremₛ momega_scan_guard_sat_l (k : M.Models KP) {c X E R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X E R) (tx : M.TransitiveSet X)
    (q : MomegaFiniteQuantifier) (p : MomegaExtenderLiteral)
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 15) :
    Formula.satisfies ρ (pr_base_m (momega_scan_guard_m q p)) ↔
      Momega_finite_bound_d (ρ.bound 6).val (ρ.bound 11).val (ρ.bound 5).val (ρ.bound 4).val ∧
      p.piece.column (ρ.bound 5).val (ρ.bound 4).val (ρ.bound 12).val (ρ.bound 3).val ∧
      p.test.column (ρ.bound 5).val (ρ.bound 4).val (ρ.bound 13).val (ρ.bound 2).val ∧
      p.bound.column (ρ.bound 5).val (ρ.bound 4).val (ρ.bound 14).val (ρ.bound 1).val ∧
      q.holds (ρ.bound 5).val (fun i => momega_literal_sign_l p.negated (M.mem i (ρ.bound 0).val)) := by
  rw [pr_base_sat_l (kp_pair_l k) k hs tx ρ _ (momega_scan_guard_delta_l q p)]
  simp only [momega_scan_guard_m, Formula.satisfies_conj_iff, momega_finite_bound_sat_l k.1,
    MomegaAtomSlot.column_sat_l _ k.1, momega_scan_sat_l, pr_eval_l (kp_pair_l k) (hs := hs)] <;> rfl

private def momega_scan_query_args_l (i : Fin 10) : Term 15 :=
  .bound (([6, 7, 8, 9, 10, 5, 0, 3, 2, 1] : List (Fin 15)).get i)

/-- Arity slots in the source environment are ω, κ, the common fragment's
    three arguments, the finite set, then the literal's three fixed arguments. -/
private theoremₛ momega_scan_query_syntax_l (q : MomegaFiniteQuantifier) (p : MomegaExtenderLiteral) :
    ∃ ψ : Formula 1 9, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {N : Structure.{u}} (ρ : Env N 9), Formula.satisfies ρ ψ ↔
        ∃ n e A G B Pos : N.Domain,
          Formula.satisfies ((((((ρ.push n).push e).push A).push G).push B).push Pos)
            (pr_base_m (momega_scan_guard_m q p)) ∧
          Formula.satisfies
            (⟨fun i => [ρ.bound 0, ρ.bound 1, ρ.bound 2, ρ.bound 3, ρ.bound 4,
              n, Pos, A, G, B].get i, fun _ => ρ.bound 0⟩ : Env N 10) pr_momega_signed_query_m := by
  obtain ⟨body, sigma, closed, read⟩ := pr_s1_guard_l
    (.pure (momega_scan_guard_delta_l q p)) (pr_base_closed_l _ (momega_scan_guard_closed_l q p))
    (pr_momega_signed_query_sigma1_l.bind_l momega_scan_query_args_l)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed momega_scan_query_args_l (fun _ => rfl) _).mpr
      pr_momega_signed_query_closed_l)
  refine ⟨.existsE (.existsE (.existsE (.existsE (.existsE (.existsE body))))),
    .existsE (.existsE (.existsE (.existsE (.existsE (.existsE sigma))))), closed, ?_⟩
  intro N ρ
  simp only [Formula.satisfies_exists_iff]
  refine exists_congr fun n => exists_congr fun e => exists_congr fun A =>
    exists_congr fun G => exists_congr fun B => exists_congr fun Pos => (read _).trans (and_congr_right fun _ => ?_)
  refine (Formula.satisfies_bind_closed_l ⟨pr_momega_signed_query_m, pr_momega_signed_query_closed_l⟩
    _ (.bound 6) momega_scan_query_args_l).trans ?_
  apply Formula.closed_env_l _ pr_momega_signed_query_closed_l
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))))))) i

private theoremₛ momega_scan_read_l (q : MomegaFiniteQuantifier) (p : MomegaExtenderLiteral)
    (k : M.Models KP) {ω κ L X F n G e a t ξ A H B Pos : M.Domain}
    (enum : Momega_finite_bound_d ω G n e) (sub : M.MemberSubset G X)
    (aX : M.mem a X) (tX : M.mem t X) (ξX : M.mem ξ X)
    (ca : p.piece.column n e a A) (ct : p.test.column n e t H) (cξ : p.bound.column n e ξ B)
    (trace : ∀ i x y z, Rd_entry_d i x A → Rd_entry_d i y H → Rd_entry_d i z B →
      (Momega_extender_atom_d k ω κ L X F x y z ↔ M.mem i Pos)) :
    q.holds G (fun x => p.holds k ω κ L X F x a t ξ) ↔
      q.holds n (fun i => momega_literal_sign_l p.negated (M.mem i Pos)) := by
  refine q.enumeration_l enum.2.1 enum.2.2 (fun i x edge => ?_)
  have ax := (p.piece.column_rows_l sub aX enum.2.1 ca).2 i x edge
  have tx := (p.test.column_rows_l sub tX enum.2.1 ct).2 i x edge
  have ξx := (p.bound.column_rows_l sub ξX enum.2.1 cξ).2 i x edge
  exact momega_literal_sign_iff_l p.negated (trace i _ _ _ ax tx ξx)

/-- Fixing the quantifier and the original extender literal fixes one passive
    Σ₁ verifier for every background model and active carrier satisfying the
    stated hypotheses. Each instance uses a fragment of its own top extender. -/
theoremₛ sharp4MOmega_uniform_original_finite_formula_l
    (q : MomegaFiniteQuantifier) (p : MomegaExtenderLiteral) :
    ∃ ψ : Formula 1 9, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {M : Structure.{u}} (Z : M.Models ZF),
        let Kp := ZF.modelsKP Z
        let I := kp_pair_l Kp
        ∀ {ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀ : M.Domain}
          (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
          (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
          (sourceCode : Ep_source_d I ω κ K X R)
          (acceptable : Ra_acceptable_d Kp E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
          (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo I f μ θ)
          (emb : Spred_emb_d I ω X P Y B j) (crit : Wd_crit_d I X j κ k)
          (derived : Es_family_d I j κ L S₀ F) (family : Em_source_d ω κ L X F)
          (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
          (oneX : M.mem one X) (limL : M.IsLimitOrdinal L) (heightL : Ra_height_d L X)
          (passive : Spred_d I c X E R₀) (G a t ξ : {x // M.mem x X}),
          (Finite_d I ω G.val ∧ q.holds G.val (fun x => p.holds Kp ω κ L X F x a.val t.val ξ.val)) ↔
          ∃ D b δ : {x // M.mem x X}, Momega_extender_atom_d Kp ω κ L X F D.val b.val δ.val ∧
            Formula.satisfies
              (⟨fun i => [⟨ω, sourceCode.omega_mem⟩, ⟨κ, crit.source⟩, D, b, δ, G, a, t, ξ].get i,
                fun _ => ⟨ω, sourceCode.omega_mem⟩⟩ :
                Env (smdl_structure_l I (R := R₀) passive.1.2.1) 9) ψ := by
  obtain ⟨ψ, sigma, closed, read⟩ := momega_scan_query_syntax_l q p
  refine ⟨ψ, sigma, closed, ?_⟩
  intro M Z
  dsimp only
  intro ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀
  intro lim ob ab source target sourceCode acceptable height μY large emb crit derived family
  intro active ne oneX limL heightL passive G a t ξ
  let Kp := ZF.modelsKP Z
  let I := kp_pair_l Kp
  let N := smdl_structure_l I (R := R₀) passive.1.2.1
  let ρ (D b δ : {x // M.mem x X}) : Env N 9 :=
    ⟨fun i => [⟨ω, sourceCode.omega_mem⟩, ⟨κ, crit.source⟩, D, b, δ, G, a, t, ξ].get i,
      fun _ => ⟨ω, sourceCode.omega_mem⟩⟩
  have tx := sourceCode.transitive
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) lim.1 source).1
  have finite := momega_finite_bound_cert_l Z sourceCode.omega tx cl G.property
    (tx ω sourceCode.omega_mem)
  have sub := tx G.val G.property
  constructor
  · rintro ⟨fin, original⟩
    obtain ⟨n, e, nX, eX, enum⟩ := finite.mp fin
    obtain ⟨A₀, _, colA⟩ := p.piece.column_exists_l Z sourceCode.omega cl enum.1 eX a.property
    obtain ⟨G₀, _, colG⟩ := p.test.column_exists_l Z sourceCode.omega cl enum.1 eX t.property
    obtain ⟨B₀, _, colB⟩ := p.bound.column_exists_l Z sourceCode.omega cl enum.1 eX ξ.property
    have fa := (p.piece.column_rows_l sub a.property enum.2.1 colA).1
    have fg := (p.test.column_rows_l sub t.property enum.2.1 colG).1
    have fb := (p.bound.column_rows_l sub ξ.property enum.2.1 colB).1
    obtain_dep ⟨Pos, posX, aX, gX, bX, D, b, δ, _, exactTrace, whole, checked⟩ :=
      sharp4MOmega_atom_trace_query_l Z lim ob ab source target sourceCode acceptable height μY large
        emb crit derived family active ne oneX limL heightL passive enum.1 fa fg fb
    have scan := (momega_scan_read_l q p Kp enum sub a.property t.property ξ.property
      colA colG colB exactTrace).mp original
    refine ⟨D, b, δ, whole, (read (ρ D b δ)).mpr ?_⟩
    refine ⟨⟨n, nX⟩, ⟨e, eX⟩, ⟨A₀, aX⟩, ⟨G₀, gX⟩, ⟨B₀, bX⟩, ⟨Pos, posX⟩, ?_, checked⟩
    exact (momega_scan_guard_sat_l Kp passive tx q p _).mpr ⟨enum, colA, colG, colB, scan⟩
  · rintro ⟨D, b, δ, whole, verified⟩
    obtain ⟨n, e, A₀, G₀, B₀, Pos, guard, checked⟩ := (read (ρ D b δ)).mp verified
    obtain ⟨enum, colA, colG, colB, scan⟩ := (momega_scan_guard_sat_l Kp passive tx q p _).mp guard
    have fa := (p.piece.column_rows_l sub a.property enum.2.1 colA).1
    have fg := (p.test.column_rows_l sub t.property enum.2.1 colG).1
    have fb := (p.bound.column_rows_l sub ξ.property enum.2.1 colB).1
    have exactTrace := (sharp4MOmega_signed_atoms_query_l Z lim ob ab source target sourceCode
      acceptable height μY large emb crit derived family active ne oneX limL heightL passive enum.1
      Pos.property fa fg fb).mpr ⟨A₀.property, G₀.property, B₀.property, D, b, δ, whole, checked⟩
    exact ⟨finite.mpr ⟨n.val, e.val, n.property, e.property, enum⟩,
      (momega_scan_read_l q p Kp enum sub a.property t.property ξ.property colA colG colB exactTrace).mpr scan⟩

variable (Z : M.Models ZF)

/-- The finite quantifier over an original ternary literal has a uniform
    passive Σ₁ verifier with one positive fragment of the same top extender. -/
theoremₛ sharp4MOmega_original_finite_formula_l
    {ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀ : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (limL : M.IsLimitOrdinal L) (heightL : Ra_height_d L X)
    (passive : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X E R₀) (q : MomegaFiniteQuantifier) (p : MomegaExtenderLiteral) :
    ∃ ψ : Formula 1 9, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ G a t ξ : {x // M.mem x X},
        (Finite_d (kp_pair_l (ZF.modelsKP Z)) ω G.val ∧ q.holds G.val (fun x => p.holds (ZF.modelsKP Z) ω κ L X F x a.val t.val ξ.val)) ↔
        ∃ D b δ : {x // M.mem x X}, Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D.val b.val δ.val ∧
          Formula.satisfies
            (⟨fun i => [⟨ω, sourceCode.omega_mem⟩, ⟨κ, crit.source⟩, D, b, δ, G, a, t, ξ].get i,
              fun _ => ⟨ω, sourceCode.omega_mem⟩⟩ :
              Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) passive.1.2.1) 9) ψ := by
  obtain ⟨ψ, sigma, closed, verified⟩ := sharp4MOmega_uniform_original_finite_formula_l q p
  exact ⟨ψ, sigma, closed, verified Z lim ob ab source target sourceCode acceptable
    height μY large emb crit derived family active ne oneX limL heightL passive⟩

end YesMetaZFC.SetTheory.InnerModel
