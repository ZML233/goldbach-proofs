import Conjectures.YesMetaSetTheory.SharpDerivedUltrapowerFactorTruth.DerivedConstructibleCompleteness
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 原嵌入在临界点处的求值与超幂商

代表图属于 L，原全 L 嵌入作用于每张代表图。每条原子比较由 L 内的实际
分离集判定，在原像图上于 κ 求值，得到映入原 L 的商映射。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从临界点到原 (l_model_l (ZF.models_kpi_l Z)) 载体的实际构造函数图。 -/
abbrev SharpLRepresentative_m (κ X : (l_model_l (ZF.models_kpi_l Z)).Domain) := {F : (l_model_l (ZF.models_kpi_l Z)).Domain // Fn0_d κ X F}

variable {Z} {j : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain} {κ X : (l_model_l (ZF.models_kpi_l Z)).Domain}

namespace SharpDerivedLMeasure_m

/-- 代表 F 的种子值为 j(F)(κ)。它使用 j(F) 的实际集合图。 -/
noncomputable def seedValue (d : SharpDerivedLMeasure_m Z j κ) (f : (SharpLRepresentative_m Z κ) X) : (l_model_l (ZF.models_kpi_l Z)).Domain :=
  Classical.choose ((d.function_image_l f.property).2.1 κ d.critical_move)

theoremₛ seed_value_entry_l (d : SharpDerivedLMeasure_m Z j κ) (f : (SharpLRepresentative_m Z κ) X) :
    Rd_entry_d κ (d.seedValue f) (j f.val) :=
  (Classical.choose_spec ((d.function_image_l f.property).2.1 κ d.critical_move)).2

/-- 原图的函数界把种子值放在 j(X) 中。 -/
theoremₛ seed_value_bound_l (d : SharpDerivedLMeasure_m Z j κ) (f : (SharpLRepresentative_m Z κ) X) :
    (l_model_l (ZF.models_kpi_l Z)).mem (d.seedValue f) (j X) :=
  ((d.function_image_l f.property).bound_l (d.seed_value_entry_l f)).2

/-- 测度比较读取在 (l_model_l (ZF.models_kpi_l Z)) 中分离出的精确真值集。 -/
noncomputable def Large_d (d : SharpDerivedLMeasure_m Z j κ) (f g : (SharpLRepresentative_m Z κ) X)
    (r : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain → Prop) : Prop :=
  ∃ A : (l_model_l (ZF.models_kpi_l Z)).Domain, M.mem A.val d.measure ∧ ∀ i : (l_model_l (ZF.models_kpi_l Z)).Domain, (l_model_l (ZF.models_kpi_l Z)).mem i A ↔
    (l_model_l (ZF.models_kpi_l Z)).mem i κ ∧ ∃ x y : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i x f.val ∧ Rd_entry_d i y g.val ∧ r x y

/-- 全 (l_model_l (ZF.models_kpi_l Z)) 中由语法给出的比较通过同一条分离方程在原点搬运。 -/
theoremₛ large_formula_iff_l (d : SharpDerivedLMeasure_m Z j κ) (f g : (SharpLRepresentative_m Z κ) X)
    (p : Formula 1 2) (closed : p.FreeClosed) :
    d.Large_d f g (fun x y => Formula.satisfies (⟨Fin.cases y (fun _ => x), fun _ => κ⟩ : Env (l_model_l (ZF.models_kpi_l Z)) 2) p) ↔
      Formula.satisfies (⟨Fin.cases (d.seedValue g) (fun _ => d.seedValue f), fun _ => κ⟩ : Env (l_model_l (ZF.models_kpi_l Z)) 2) p := by
  let V := l_model_zf_l Z
  let r (x y : (l_model_l (ZF.models_kpi_l Z)).Domain) := Formula.satisfies (⟨Fin.cases y (fun _ => x), fun _ => κ⟩ : Env (l_model_l (ZF.models_kpi_l Z)) 2) p
  let args : Fin 2 → Term 5 := Fin.cases .newest (fun _ => .bound 1)
  have argsClosed (i : Fin 2) : (args i).freeSupport = [] := Fin.cases rfl (fun _ => rfl) i
  have pClosed : (p.bind args).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed args argsClosed p).mpr closed
  let φ : Formula 1 3 := .existsE (.existsE (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 3))
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (p.bind args))))
  have φClosed : φ.FreeClosed :=
    ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, pClosed⟩
  let ψ : UnarySchema 2 := ⟨Definitional.ClosedFormula.of_open φ φClosed⟩
  have read (ρ : Env (l_model_l (ZF.models_kpi_l Z)) 2) (i : (l_model_l (ZF.models_kpi_l Z)).Domain) : ψ.denote ρ i ↔
      ∃ x y : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i x (ρ.bound 0) ∧ Rd_entry_d i y (ρ.bound 1) ∧ r x y := by
    refine (UnarySchema.read_open φ φClosed ρ i).trans ?_
    change Formula.satisfies (ρ.push i) (.existsE (.existsE _)) ↔ _
    rw [Formula.satisfies_exists_iff]
    refine exists_congr fun x => ?_
    rw [Formula.satisfies_exists_iff]
    refine exists_congr fun y => ?_
    rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
    let η : Env (l_model_l (ZF.models_kpi_l Z)) 5 := ((ρ.push i).push x).push y
    have coords : (Definitional.Env.substitute η args).bound =
        (⟨Fin.cases y (fun _ => x), fun _ => κ⟩ : Env (l_model_l (ZF.models_kpi_l Z)) 2).bound := by
      exact funext (Fin.cases rfl (fun _ => rfl))
    have truth : Formula.satisfies η (p.bind args) ↔ r x y :=
      (Formula.satisfies_bind η args p).trans (Formula.closed_env_l p closed coords)
    exact and_congr (rd_entry0_sat_l V.1 η (.bound 2) (.bound 1) (.bound 3))
      (and_congr (rd_entry0_sat_l V.1 η (.bound 2) .newest (.bound 4)) truth)
  let ρ : Env (l_model_l (ZF.models_kpi_l Z)) 2 := ⟨Fin.cases f.val (fun _ => g.val), fun _ => κ⟩
  obtain ⟨A, hA⟩ := ZF.separation_exists_d V ψ ρ κ
  have trace (i : (l_model_l (ZF.models_kpi_l Z)).Domain) : (l_model_l (ZF.models_kpi_l Z)).mem i A ↔
      (l_model_l (ZF.models_kpi_l Z)).mem i κ ∧ ∃ x y : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i x f.val ∧ Rd_entry_d i y g.val ∧ r x y :=
    (hA i).trans (and_congr_right fun _ => read ρ i)
  have image := sharp_separation_image_l d.elementary ψ ρ hA κ
  have measured : M.mem A.val d.measure ↔ r (d.seedValue f) (d.seedValue g) := by
    apply (d.mem_iff_l (A := A) (fun i hi => ((hA i).mp hi).1)).trans
    refine image.trans ((and_iff_right d.critical_move).trans ((read (image_env_l j ρ) κ).trans ?_))
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      have ex := (fn0_function_l (ZF.modelsKP V) (d.function_image_l f.property)).1.2
        κ x (d.seedValue f) hx (d.seed_value_entry_l f)
      have ey := (fn0_function_l (ZF.modelsKP V) (d.function_image_l g.property)).1.2
        κ y (d.seedValue g) hy (d.seed_value_entry_l g)
      rw [← ex, ← ey]
      exact h
    · intro h
      exact ⟨d.seedValue f, d.seedValue g, d.seed_value_entry_l f, d.seed_value_entry_l g, h⟩
  change d.Large_d f g r ↔ r (d.seedValue f) (d.seedValue g)
  constructor
  · rintro ⟨B, hB, spec⟩
    have eq := V.1.eq_of_same_members B A (fun i => (spec i).trans (trace i).symm)
    have largeA : M.mem A.val d.measure := by
      rw [← eq]
      exact hB
    exact measured.mp largeA
  · intro h
    exact ⟨A, measured.mpr h, trace⟩

theoremₛ large_eq_iff_l (d : SharpDerivedLMeasure_m Z j κ) (f g : (SharpLRepresentative_m Z κ) X) :
    d.Large_d f g (fun x y => x = y) ↔ d.seedValue f = d.seedValue g := by
  let p : Formula 1 2 := Formula.extensionalEq (.bound 1) .newest
  have closed : p.FreeClosed := by simp -implicitDefEqProofs [p]
  have read (x y : (l_model_l (ZF.models_kpi_l Z)).Domain) :
      Formula.satisfies (⟨Fin.cases y (fun _ => x), fun _ => κ⟩ : Env (l_model_l (ZF.models_kpi_l Z)) 2) p ↔ x = y :=
    Formula.satisfies_extensionalEq_iff_eq (l_model_ext_l (ZF.models_kpi_l Z)) _ (.bound 1) .newest
  simpa only [Large_d, read] using d.large_formula_iff_l f g p closed

theoremₛ large_mem_iff_l (d : SharpDerivedLMeasure_m Z j κ) (f g : (SharpLRepresentative_m Z κ) X) :
    d.Large_d f g (l_model_l (ZF.models_kpi_l Z)).mem ↔ (l_model_l (ZF.models_kpi_l Z)).mem (d.seedValue f) (d.seedValue g) := by
  let p : Formula 1 2 := .mem (.bound 1) .newest
  have closed : p.FreeClosed := ⟨rfl, rfl⟩
  have read (x y : (l_model_l (ZF.models_kpi_l Z)).Domain) :
      Formula.satisfies (⟨Fin.cases y (fun _ => x), fun _ => κ⟩ : Env (l_model_l (ZF.models_kpi_l Z)) 2) p ↔ (l_model_l (ZF.models_kpi_l Z)).mem x y :=
    Formula.satisfies_mem_iff _ (.bound 1) .newest
  simpa only [Large_d, read] using d.large_formula_iff_l f g p closed

/-- 超幂的等价关系采用相等集的原测度，等价律从种子值读回。 -/
noncomputable def ultrapowerSetoid (d : SharpDerivedLMeasure_m Z j κ) (X : (l_model_l (ZF.models_kpi_l Z)).Domain) : Setoid ((SharpLRepresentative_m Z κ) X) where
  r f g := d.Large_d f g (fun x y => x = y)
  iseqv := by
    refine ⟨fun f => (d.large_eq_iff_l f f).mpr rfl, ?_, ?_⟩
    · intro f g h
      exact (d.large_eq_iff_l g f).mpr ((d.large_eq_iff_l f g).mp h).symm
    · intro f g h fg gh
      exact (d.large_eq_iff_l f h).mpr (((d.large_eq_iff_l f g).mp fg).trans ((d.large_eq_iff_l g h).mp gh))

/-- 先按原测度定义成员比较，再下降到商。 -/
noncomputable def ultrapowerMem (d : SharpDerivedLMeasure_m Z j κ) {X : (l_model_l (ZF.models_kpi_l Z)).Domain} :
    Quotient (d.ultrapowerSetoid X) → Quotient (d.ultrapowerSetoid X) → Prop :=
  Quotient.lift₂ (fun f g => d.Large_d f g (l_model_l (ZF.models_kpi_l Z)).mem) (fun _ _ _ _ fg hh => propext (by
    simp only [d.large_mem_iff_l]
    rw [(d.large_eq_iff_l _ _).mp fg, (d.large_eq_iff_l _ _).mp hh]))

/-- 把测度商送入原 (l_model_l (ZF.models_kpi_l Z)) 中同一原嵌入的像载体。 -/
noncomputable def seedFactor (d : SharpDerivedLMeasure_m Z j κ) {X : (l_model_l (ZF.models_kpi_l Z)).Domain} :
    Quotient (d.ultrapowerSetoid X) → (l_model_l (ZF.models_kpi_l Z)).Domain :=
  Quotient.lift (fun f => d.seedValue f) (fun f g h => (d.large_eq_iff_l f g).mp h)

/-- 商的每个种子值都属于同一个实际目标 j(X)。 -/
theoremₛ seed_factor_bound_l (d : SharpDerivedLMeasure_m Z j κ)
    (a : Quotient (d.ultrapowerSetoid X)) : (l_model_l (ZF.models_kpi_l Z)).mem (d.seedFactor a) (j X) := by
  refine Quotient.inductionOn a ?_
  exact fun f => d.seed_value_bound_l f

theoremₛ seed_factor_injective_l (d : SharpDerivedLMeasure_m Z j κ) (X : (l_model_l (ZF.models_kpi_l Z)).Domain) :
    Function.Injective (d.seedFactor (X := X)) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro f g eq
  exact Quotient.sound ((d.large_eq_iff_l f g).mpr eq)

theoremₛ seed_factor_mem_l (d : SharpDerivedLMeasure_m Z j κ)
    (a b : Quotient (d.ultrapowerSetoid X)) :
    d.ultrapowerMem a b ↔ (l_model_l (ZF.models_kpi_l Z)).mem (d.seedFactor a) (d.seedFactor b) := by
  refine Quotient.inductionOn₂ a b ?_
  exact fun f g => d.large_mem_iff_l f g

/-- 外部良基性通过种子映射继承，不需把外部下降列移入 (l_model_l (ZF.models_kpi_l Z))。 -/
theoremₛ ultrapower_wf_l (d : SharpDerivedLMeasure_m Z j κ) (X : (l_model_l (ZF.models_kpi_l Z)).Domain)
    (wf : WellFounded M.mem) : WellFounded (d.ultrapowerMem (X := X)) :=
  Subrelation.wf (fun {a b} h => (d.seed_factor_mem_l a b).mp h)
    (InvImage.wf (fun a : Quotient (d.ultrapowerSetoid X) => (d.seedFactor a).val) wf)

private theoremₛ constant_representative_exists_l (x : (l_model_l (ZF.models_kpi_l Z)).Domain) (hx : (l_model_l (ZF.models_kpi_l Z)).mem x X) :
    ∃ f : (SharpLRepresentative_m Z κ) X, ∀ i y : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i y f.val ↔ (l_model_l (ZF.models_kpi_l Z)).mem i κ ∧ y = x := by
  obtain ⟨F, fn, read⟩ := fn0_constant_l (l_model_kp_l (ZF.models_kpi_l Z)) (A := κ) hx
  exact ⟨⟨F, fn⟩, read⟩

/-- 值为 x 的实际 (l_model_l (ZF.models_kpi_l Z)) 内常值图在原派生测度商中的类。 -/
noncomputable def constantClass (d : SharpDerivedLMeasure_m Z j κ) (x : (l_model_l (ZF.models_kpi_l Z)).Domain)
    (hx : (l_model_l (ZF.models_kpi_l Z)).mem x X) : Quotient (d.ultrapowerSetoid X) :=
  Quotient.mk _ (Classical.choose (constant_representative_exists_l (Z := Z) (κ := κ) (X := X) x hx))

/-- 原嵌入作用于常值代表的实际图。在临界点读到的图值就是原嵌入的值。 -/
theoremₛ seed_factor_constant_l (d : SharpDerivedLMeasure_m Z j κ) (x : (l_model_l (ZF.models_kpi_l Z)).Domain)
    (hx : (l_model_l (ZF.models_kpi_l Z)).mem x X) : d.seedFactor (d.constantClass (X := X) x hx) = j x := by
  let h := constant_representative_exists_l (Z := Z) (κ := κ) (X := X) x hx
  let f : (SharpLRepresentative_m Z κ) X := Classical.choose h
  have fRead := Classical.choose_spec h
  let ρ : Env (l_model_l (ZF.models_kpi_l Z)) 2 := ⟨Fin.cases f.val (fun _ => x), fun _ => x⟩
  let φ : Formula 1 2 := .forallE (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (Formula.extensionalEq .newest (.bound 3))))
  have closed : φ.FreeClosed :=
    ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩⟩
  have read (η : Env (l_model_l (ZF.models_kpi_l Z)) 2) : Formula.satisfies η φ ↔
      ∀ i y : (l_model_l (ZF.models_kpi_l Z)).Domain, Rd_entry_d i y (η.bound 0) → y = η.bound 1 := by
    change Formula.satisfies η (.forallE (.forallE _)) ↔ _
    rw [Formula.satisfies_forall_iff]
    refine forall_congr' fun i => ?_
    rw [Formula.satisfies_forall_iff]
    refine forall_congr' fun y => ?_
    rw [Formula.satisfies_imp_iff]
    exact imp_congr (rd_entry0_sat_l (l_model_ext_l (ZF.models_kpi_l Z)) _ (.bound 1) .newest (.bound 2))
      (Formula.satisfies_extensionalEq_iff_eq (l_model_ext_l (ZF.models_kpi_l Z)) _ .newest (.bound 3))
  have source : Formula.satisfies ρ φ := (read ρ).mpr fun i y row => ((fRead i y).mp row).2
  have moved := (read (image_env_l j ρ)).mp ((d.elementary φ closed ρ).mp source)
  change d.seedValue f = j x
  exact moved κ (d.seedValue f) (d.seed_value_entry_l f)

/-- 同一构造陪域中的有限参数先取常值商类，再经种子因子读取全 (l_model_l (ZF.models_kpi_l Z)) 真值。 -/
theoremₛ constant_factor_truth_l (d : SharpDerivedLMeasure_m Z j κ) {n : Nat}
    (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env (l_model_l (ZF.models_kpi_l Z)) n)
    (inside : ∀ i, (l_model_l (ZF.models_kpi_l Z)).mem (ρ.bound i) X) (z : (l_model_l (ZF.models_kpi_l Z)).Domain) :
    Formula.satisfies ρ φ ↔ Formula.satisfies
      (⟨fun i => d.seedFactor (d.constantClass (X := X) (ρ.bound i) (inside i)), fun _ => z⟩ : Env (l_model_l (ZF.models_kpi_l Z)) n) φ := by
  let η : Env (l_model_l (ZF.models_kpi_l Z)) n :=
    ⟨fun i => d.seedFactor (d.constantClass (X := X) (ρ.bound i) (inside i)), fun _ => z⟩
  have same : (image_env_l j ρ).bound = η.bound :=
    funext fun i => (d.seed_factor_constant_l (X := X) (ρ.bound i) (inside i)).symm
  exact (d.elementary φ closed ρ).trans (Formula.closed_env_l φ closed same)

end SharpDerivedLMeasure_m
end YesMetaZFC.SetTheory.InnerModel
