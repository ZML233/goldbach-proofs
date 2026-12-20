import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian

/-!
A rational polynomial cannot pair rational numbers bijectively. The descent
idea is inspired by Bresciani, arXiv:2101.01090, sections 3 and 4. The arithmetic
input is the imported ArithmeticLimitTheorem. The singular-fiber and section
arguments below use explicit two-variable polynomial charts.
-/
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

abbrev B (k : Type) [CommSemiring k] := MvPolynomial (Fin 2) k
abbrev C := AlgebraicClosure ℚ
def K := FractionRing (B ℚ)
instance : Field K := inferInstanceAs (Field (FractionRing (B ℚ)))
instance : CharZero K := inferInstanceAs (CharZero (FractionRing (B ℚ)))
instance : Algebra (B ℚ) K := inferInstanceAs (Algebra (B ℚ) (FractionRing (B ℚ)))
instance : IsFractionRing (B ℚ) K := inferInstanceAs (IsFractionRing (B ℚ) (FractionRing (B ℚ)))
abbrev L := AlgebraicClosure K
abbrev emb : B ℚ →+* K := algebraMap (B ℚ) K
abbrev liftK : K →+* L := algebraMap K L
abbrev XX : K := emb (MvPolynomial.X 0)
abbrev YY : K := emb (MvPolynomial.X 1)
abbrev E (u : Ultrafilter ℕ) := Ultrafield u (fun _ => ℚ)
def t (u : Ultrafilter ℕ) : E u := Ultrafield.mk (fun n : ℕ => (n : ℚ))

def RationalBij (f : B ℚ) : Prop :=
  Function.Bijective (fun p : Fin 2 → ℚ => MvPolynomial.eval p f)

def OverBij (M : Type) [Field M] [CharZero M] (f : B ℚ) : Prop :=
  Function.Bijective (fun p : Fin 2 → M => MvPolynomial.aeval p f)

def RelClosed {M : Type} [Field M] [CharZero M] (w : M) : Prop :=
  ∀ z : M, IsAlgebraic (IntermediateField.adjoin ℚ {w}) z →
    z ∈ IntermediateField.adjoin ℚ {w}

def Normal (f : B ℚ) (d : ℕ) : Prop :=
  3 ≤ d ∧ f.totalDegree = d ∧ MvPolynomial.coeff (Finsupp.single 1 d) f = 1

def Triv {M : Type} [Field M] [CharZero M] (V : ValuationSubring M) : Prop :=
  ∀ q : ℚ, V.valuation (q : M) ≤ 1

def LowBound (f S : B ℚ) : Prop :=
  ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (V : ValuationSubring M),
    Triv V → ∀ x y : M, 1 < V.valuation x → V.valuation y ≤ V.valuation x →
    V.valuation (MvPolynomial.aeval ![x,y] f) = 1 →
    V.valuation (MvPolynomial.aeval ![x,y] S) ≤ V.valuation x

structure Low (f : B ℚ) (d : ℕ) where
  W : Submodule ℚ (B ℚ)
  dim : d + 3 ≤ Module.finrank ℚ W
  sx : MvPolynomial.X 0 ∈ W
  deg : ∀ S ∈ W, S.totalDegree ≤ d + 1
  bound : ∀ S ∈ W, LowBound f S

def jac {M : Type} [Field M] [CharZero M] (D₀ D₁ : Derivation ℚ M M) (x y : M) : M :=
  D₀ x * D₁ y - D₁ x * D₀ y

def Standard {M : Type} [Field M] [CharZero M] (D₀ D₁ : Derivation ℚ M M) (x y : M) : Prop :=
  D₀ x = 1 ∧ D₀ y = 0 ∧ D₁ x = 0 ∧ D₁ y = 1

structure Chart (ι : C →ₐ[ℚ] L) where
  u : L
  v : L
  P : B C
  Q : B C
  hu : u ∈ IntermediateField.adjoin K (Set.range ι)
  hv : v ∈ IntermediateField.adjoin K (Set.range ι)

def Chart.ev {ι : C →ₐ[ℚ] L} (c : Chart ι) (p : B C) : L :=
  MvPolynomial.eval₂ ι.toRingHom ![c.u,c.v] p

def HasCharts (f g h : B ℚ) : Prop :=
  ∀ (ι : C →ₐ[ℚ] L) (D₀ D₁ : Derivation ℚ L L),
    Standard D₀ D₁ (liftK XX) (liftK YY) →
    ∃ T : Finset (Chart ι), ∀ V : ValuationSubring L, Triv V →
      ∃ c ∈ T, V.valuation c.u ≤ 1 ∧ V.valuation c.v ≤ 1 ∧
        max (V.valuation (c.ev c.P)) (V.valuation (c.ev c.Q)) = 1 ∧
        c.ev c.Q ≠ 0 ∧ c.ev c.P = liftK (emb f) * c.ev c.Q ∧
        jac D₀ D₁ c.u c.v ≠ 0 ∧
        V.valuation (liftK (emb g) * c.ev c.Q) ≤ V.valuation (jac D₀ D₁ c.u c.v) ∧
        V.valuation (liftK (emb h) * c.ev c.Q) ≤ V.valuation (jac D₀ D₁ c.u c.v)

structure High (f : B ℚ) (d : ℕ) where
  g : B ℚ
  h : B ℚ
  dg : g.totalDegree ≤ d - 3
  dh : h.totalDegree ≤ d - 3
  li : LinearIndependent ℚ ![g,h]
  charts : HasCharts f g h

structure SectionData (f : B ℚ) (d : ℕ) (W : Submodule ℚ (B ℚ)) where
  S : Fin d → B ℚ
  sx : ∀ i : Fin d, i.val = 0 → S i = MvPolynomial.X 0
  mem : ∀ i, S i ∈ W
  D : Derivation ℚ K K
  DX : D XX = 1
  DF : D (emb f) = 0
  c : Fin d → K
  jet : ∀ j : ℕ, j < d → (∑ i, c i * (D^[j]) (emb (S i))) = if j + 1 = d then 1 else 0
  indep : ∀ (M : Type) [Field M] [Algebra K M] [CharZero M] (a : Fin d → M),
    (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ {algebraMap K M (emb f)}) (a i)) →
    (∑ i, algebraMap K M (c i) * a i) = 0 → ∀ i, a i = 0

abbrev PP (M : Type) [CommSemiring M] := Polynomial (Polynomial M)

def planePoly : B K →ₐ[K] PP K := MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

def pf (f : B ℚ) : PP K :=
  planePoly (MvPolynomial.map (algebraMap ℚ K) f - MvPolynomial.C (emb f))

def ps {f : B ℚ} {d : ℕ} {W : Submodule ℚ (B ℚ)} (s : SectionData f d W) : PP K :=
  planePoly (∑ i, MvPolynomial.C (s.c i) * MvPolynomial.map (algebraMap ℚ K) (s.S i))

def ratio (f : B ℚ) (a b : ℚ) : K := (emb f - a) / (emb f - b)

def menuScore (D₀ D₁ : Derivation ℚ K K) (v : AbsoluteValue K ℝ) (τ : ℝ)
    (z : K × K) : ℝ :=
  Real.log (v (jac D₀ D₁ z.1 z.2 / (z.1 * z.2))) -
    if v z.1 = 1 ∧ v z.2 = 1 then 0 else τ

def Menu (D₀ D₁ : Derivation ℚ K K) (r G U : K) : Prop :=
  ∃ T : Finset (K × K), T.Nonempty ∧
    (∀ z ∈ T, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ jac D₀ D₁ z.1 z.2 ≠ 0) ∧
    ∀ (v : AbsoluteValue K ℝ), (∀ q : ℚ, q ≠ 0 → v q = 1) →
      IsNonarchimedean v → ∀ τ : ℝ, 0 ≤ τ →
      (v r ≠ 1 → τ ≤ |Real.log (v r)| / 4) →
      ∃ z ∈ T, Real.log (v U) + max (Real.log (v G)) 0 + max (Real.log (v r)) 0 -
         |Real.log (v r)| / 4 ≤ menuScore D₀ D₁ v τ z

end Paired
