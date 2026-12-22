import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedCounts6
import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedPuncture6

section
-- LongMarkedBudget6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def env (q k L : ℕ) : ℝ := ((L+1)^(q^k)*2^(L/k):ℕ)
def vMass (ψ:K→ℂ) (M P Q b w:K[X]) (r h c:ℕ) (S:Finset K[X]) (weight:K[X]→K[X]→ℂ) : ℝ :=
  ∑ V∈S,∑ C∈Mi.M K c, ‖weight V C*punctured ψ M P V C Q b w r h‖
theorem vMass_le (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (M P Q b w i:K[X]) (r h c k s B:ℕ) (S:Finset K[X])
    (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic) (hVs:∀V∈S,V.Monic) (hPi:M∣P*i-1)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hp:0<h) (hk:0<k) (hb:b.natDegree=0)
    (hcard:S.card≤(Fintype.card K)^s) (hfull:s+h+(c+1-h)≤B) (hzero:s+c≤B)
    (weight:K[X]→K[X]→ℂ) (hwt:∀V∈S,∀ C∈Mi.M K c, ‖weight V C‖≤1) :
    vMass ψ M P Q b w r h c S weight ≤
      (Fintype.card K:ℝ)^B * (env (Fintype.card K) k (r+max (c+1-h) (Q/P).natDegree)+1) := by
  let q:ℝ := Fintype.card K
  let D:=env (Fintype.card K) k (r+max (c+1-h) (Q/P).natDegree)
  have hq : 1≤q := by dsimp [q];exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α:=K)))
  have hD : 0≤D := by dsimp [D,env];positivity
  have hbound (V) (hV:V∈S) :
     ∑ C∈Mi.M K c, ‖weight V C*punctured ψ M P V C Q b w r h‖ ≤ q^h*(q^(c+1-h)*D)+q^c := by
    have HH := punctured_mass ψ ha hn hnt M P V Q b w i r h c k hM hr hP (hVs V hV) hPi
      hw0 hw hp hk hb (weight V) (hwt V hV)
    simpa only [env,D,q,Nat.cast_mul,Nat.cast_pow] using HH
  calc
    _ ≤ ∑ _V∈S, (q^h*(q^(c+1-h)*D)+q^c) := sum_le_sum hbound
    _ = (S.card:ℝ)*(q^h*(q^(c+1-h)*D)+q^c) := by simp;ring
    _ ≤ q^s*(q^h*(q^(c+1-h)*D)+q^c) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [q];exact_mod_cast hcard
    _ = q^(s+h+(c+1-h))*D+q^(s+c) := by simp only [pow_add];ring
    _ ≤ q^B*D+q^B := add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hfull) hD)
      (pow_le_pow_right₀ hq hzero)
    _ = _ := by dsimp [D,q];ring
end Seat6Long
end
end
