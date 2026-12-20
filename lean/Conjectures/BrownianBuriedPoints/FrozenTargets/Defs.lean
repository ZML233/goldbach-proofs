import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase

namespace Conjectures.BrownianBuriedPoints.FrozenTargets

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open scoped ENNReal NNReal

noncomputable section

/-- Unit interval `[0, 1]`. -/
abbrev I_unit : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Buried points `K S` of a planar set `S`: points of `S` not on the frontier of any
    complementary component of `Sᶜ`. -/
def KSet (S : Set ℂ) : Set ℂ :=
  S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}

/-- Ordinary buried component `D f u x` in `K (T f u)`. -/
def DComp (f : Ω) (u : ℝ) : ℂ → Set ℂ :=
  connectedComponentIn (KSet (T f u))

/-- Lebesgue measure on `ℝ`. -/
abbrev L_real : Measure ℝ := MeasureTheory.volume

/-- Occupation time of `S` by `X f` up to time `t`. -/
def occMass (f : Ω) (t : ℝ) (S : Set ℂ) : ℝ≥0∞ :=
  L_real {s | s ∈ Set.Icc (0 : ℝ) t ∧ X f s ∈ S}

/-- Existence of `n` pairwise disjoint injective arcs in `S` from `A` to `B`. -/
def arc (S A B : Set ℂ) (n : ℕ) : Prop :=
  ∃ γ : Fin n → ℝ → ℂ,
    (∀ i, ContinuousOn (γ i) I_unit ∧ Set.InjOn (γ i) I_unit ∧
      Set.MapsTo (γ i) I_unit S ∧ γ i 0 ∈ A ∧ γ i 1 ∈ B) ∧
    (∀ i j, i ≠ j → Disjoint (γ i '' I_unit) (γ j '' I_unit))

/-- Unbounded disjoint arc-order class `R S x`. -/
def RClass (S : Set ℂ) (x : ℂ) : Set ℂ :=
  {y | x ∈ S ∧ y ∈ S ∧
    (x = y ∨ ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc S (Metric.ball x r) (Metric.ball y r) n)}

/-- Unbounded disjoint arc-order class of `X f s` inside `T f u`. -/
def HClass (f : Ω) (u s : ℝ) : Set ℂ :=
  RClass (T f u) (X f s)

/-- Frozen-targets double approach event `ev v w d m r k`. -/
def evSet (v w d m r : ℝ) (k : ℕ) : Set Ω :=
  {f | ∃ s t : ℝ,
    s ∈ Set.Icc (0 : ℝ) v ∧ t ∈ Set.Icc (0 : ℝ) v ∧
    (∀ a ∈ ({s, t} : Set ℝ), X f a ∈ KSet (T f v) ∧
      m ≤ (occMass f v (DComp f v (X f a))).toReal ∧
      d ≤ Metric.diam (DComp f v (X f a)) ∧
      (HClass f 1 a ∩ Metric.closedBall (X f 1) r).Nonempty) ∧
    (∀ x ∈ HClass f v s, ∀ y ∈ HClass f v t, d ≤ dist x y) ∧
    HClass f 1 s ≠ HClass f 1 t ∧
    let cold (a : ℝ) := Disjoint (HClass f w a) (X f '' Set.Icc w 1)
    (k = 0 ∨ (k = 1 ∧ (cold s ∨ cold t)) ∨ (k = 2 ∧ cold s ∧ cold t))}

/-- Normalized probability `p v w d m k r = μ.real (evSet v w d m r k) / r ^ 2`. -/
def pFun (μ : Measure Ω) (v w d m : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  μ.real (evSet v w d m r k) / r ^ 2

/-- Finite set `F_sep` separating `A` and `B` inside `S` by disjoint open sets `U, V ⊆ ℂ`. -/
def FinSepSet (S A B : Set ℂ) (F_sep : Finset ℂ) : Prop :=
  ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    S \ (F_sep : Set ℂ) ⊆ U ∪ V ∧
    A ∩ (S \ (F_sep : Set ℂ)) ⊆ U ∧
    B ∩ (S \ (F_sep : Set ℂ)) ⊆ V

/-- Existence of a finite separator of cardinality `< n` between `A` and `B` inside `S`. -/
def FinSep (S A B : Set ℂ) (n : ℕ) : Prop :=
  ∃ F_sep : Finset ℂ, F_sep.card < n ∧ FinSepSet S A B F_sep

/-- Separator characterization of `RClass S x`, coinciding with `RClass S x` on Peano continua. -/
def RSep (S : Set ℂ) (x : ℂ) : Set ℂ :=
  {y : ℂ | x ∈ S ∧ y ∈ S ∧
    (x = y ∨ ∀ r : ℝ, 0 < r → ∀ n : ℕ, ¬ FinSep S (Metric.ball x r) (Metric.ball y r) n)}

/-- Separator characterization of `HClass f u s`. -/
def HSep (f : Ω) (u s : ℝ) : Set ℂ :=
  RSep (T f u) (X f s)

/-- A finite separator of cardinality `< n` obstructs `n` pairwise disjoint arcs. -/
lemma not_arc_of_finSep {S A B : Set ℂ} {n : ℕ} (hsep : FinSep S A B n) : ¬ arc S A B n := by
  rintro ⟨γ, hγ, hdisj⟩
  rcases hsep with ⟨F_sep, hcard, U, V, hU, hV, hUV, hcov, hA, hB⟩
  have hhit : ∀ i : Fin n, ∃ p ∈ F_sep, p ∈ γ i '' I_unit := by
    intro i
    by_contra hno
    push Not at hno
    have hsub : γ i '' I_unit ⊆ U ∪ V := by
      intro z hz
      apply hcov
      refine ⟨?_, ?_⟩
      · rcases hz with ⟨t, ht, rfl⟩
        exact (hγ i).2.2.1 ht
      · intro hzF
        exact hno z (Finset.mem_coe.mp hzF) hz
    have hconn : IsPreconnected (γ i '' I_unit) :=
      isPreconnected_Icc.image (γ i) (hγ i).1
    have h0U : γ i 0 ∈ U := by
      apply hA
      refine ⟨(hγ i).2.2.2.1, (hγ i).2.2.1 ⟨le_rfl, zero_le_one⟩, ?_⟩
      intro hF
      exact hno (γ i 0) (Finset.mem_coe.mp hF) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h1V : γ i 1 ∈ V := by
      apply hB
      refine ⟨(hγ i).2.2.2.2, (hγ i).2.2.1 ⟨zero_le_one, le_rfl⟩, ?_⟩
      intro hF
      exact hno (γ i 1) (Finset.mem_coe.mp hF) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hne : (γ i '' I_unit ∩ (U ∩ V)).Nonempty :=
      hconn U V hU hV hsub
        ⟨γ i 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h0U⟩
        ⟨γ i 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, h1V⟩
    rcases hne with ⟨z, _, hzU, hzV⟩
    exact Set.disjoint_left.mp hUV hzU hzV
  choose f hfF hfim using hhit
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hd := hdisj i j hne
    exact Set.disjoint_left.mp hd (hfim i) (hij ▸ hfim j)
  have hle : n ≤ F_sep.card := by
    have h1 : (Finset.univ.image f).card ≤ F_sep.card :=
      Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hfF i)
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- `RClass S x ⊆ RSep S x` holds for every planar set `S`. -/
lemma RClass_subset_RSep (S : Set ℂ) (x : ℂ) : RClass S x ⊆ RSep S x := by
  rintro y ⟨hx, hy, hxy⟩
  refine ⟨hx, hy, hxy.imp id fun h r hr n hsep => not_arc_of_finSep hsep (h r hr n)⟩

end

end Conjectures.BrownianBuriedPoints.FrozenTargets
