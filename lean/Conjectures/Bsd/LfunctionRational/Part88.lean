import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part51
import Conjectures.Bsd.LfunctionRational.Part67
import Conjectures.Bsd.LfunctionRational.Part80
import Conjectures.Bsd.LfunctionRational.Part81
import Conjectures.Bsd.LfunctionRational.Part83
import Conjectures.Bsd.LfunctionRational.Part85
import Conjectures.Bsd.LfunctionRational.Part87
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Catch -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef North Gal Squid
open Nat (Primes)
open scoped Matrix

namespace Catch

variable {p : Primes} {E : WeierstrassCurve ℚ} {V : GRep p}
  (t : Realization E V)

def basis (i : Fin 2) : Pt (spread E QB) := t.residue (Pi.single i 1)

lemma basis_ne (i) : basis t i ≠ 0 := by
  rw [basis,Ne, map_eq_zero_iff _ t.residue_injective]; simp

lemma basis_kill (i) : p.val • basis t i = 0 := t.residue_kill _

lemma distinct : (basis t 0).x ≠ (basis t 1).x := by
  rw [Ne,Pt.x_eq_iff (basis_ne t _) (basis_ne t _),basis,basis,← map_neg]
  rintro (h|h) <;> simpa using congrFun (t.residue_injective h) 0


def Hits (M : Mat (ZMod p)) (i j : Fin 2) := ∀ k ≠ j, M k i = 0

lemma stay {r : GRes p} (h : Axial r) : ∃ i, ∀ g, Hits (r.rho g) i i := by
  rcases h with h|h
  · refine ⟨1, fun g k n => ?_⟩
    fin_cases k
    exact h g
    contradiction
  · refine ⟨0, fun g k n => ?_⟩
    fin_cases k
    contradiction
    exact h g

lemma diagonal {M : Mat (ZMod p)} (h : Diag M) (i) : Hits M i i := by
  intro k n
  obtain ⟨_,_⟩ := h
  fin_cases i <;> fin_cases k <;> first | contradiction | assumption

lemma transfer {i j} {g : GQ} (h : Hits (V.bar.rho g) i j) :
    ∃ u : ZMod p, u ≠ 0 ∧
      Pt.act (g : QB →+* QB) (basis t i) = t.residue (u • Pi.single j 1) := by
  have e : Pt.act (g : QB →+* QB) (basis t i) =
      t.residue (V.bar.rho g j i • Pi.single j 1) := by
    rw [basis,t.residue_action,Matrix.mulVec_single_one]
    congr 1
    funext k
    rw [Pi.smul_apply]
    by_cases n : k = j
    · rw [n,Pi.single_eq_same,smul_eq_mul,mul_one]; rfl
    · rw [Pi.single_eq_of_ne n,smul_zero]; exact h k n
  refine ⟨_,fun z => basis_ne t i ?_,e⟩
  simpa [z] using e

lemma x_three {V : GRep p3} (t : Realization E V) {i j} {g : GQ}
    (h : Hits (V.bar.rho g) i j) :
    g (basis t i).x = (basis t j).x := by
  obtain ⟨u,n,e⟩ := transfer t h
  refine (Pt.x_act (g : QB →+* QB) (basis t i)).symm.trans ?_
  rw [e,basis]
  rcases sq_eq_one_iff.mp (z3sq u n) with rfl|rfl <;> simp

theorem three_cases [Ledge] [E.IsElliptic] [E.IsShortNF] (nc : ¬Clear p3 E) :
    Coral E ∨ ∃ x, psi E.a₄ E.a₆ x = 0 := by
  obtain ⟨V,⟨t⟩,fr,bad⟩ := rig (by decide) nc
  have fl (i) := flex (basis_ne t i) (basis_kill t i)
  by_cases ir : V.Irred
  · have fixed (g : GQ) :
        g ((basis t 0).x + (basis t 1).x) = ((basis t 0).x + (basis t 1).x) := by
      rw [map_add]
      rcases three fr bad ir g with d|⟨a,b⟩
      · rw [x_three t (diagonal d 0), x_three t (diagonal d 1)]
      · rw [x_three t (j := 1), x_three t (j := 0), add_comm]
        all_goals intro k n; fin_cases k <;> first | contradiction | assumption
    obtain ⟨s,e⟩ := rational fixed
    refine .inl ⟨s,Rat.cast_injective (α := QB) ?_⟩
    push_cast
    rw [e]
    simpa [spread] using coral (distinct t) (fl 0) (fl 1)
  · obtain ⟨i,h⟩ := stay (axial (by decide) fr ir)
    obtain ⟨x,e⟩ := rational fun g => x_three t (h g)
    refine .inr ⟨x,(Rat.castHom QB).injective ?_⟩
    rw [map_psi,map_zero,show (Rat.castHom QB) x = _ from e]
    exact fl i

lemma x_five {V : GRep p5} (t : Realization E V) {i} {g : GQ}
    (h : Hits (V.bar.rho g) i i) :
    let P := basis t i
    let x := P.x
    let z := (2 • P).x
    (g x = x ∧ g z = z) ∨ (g x = z ∧ g z = x) := by
  let P := basis t i
  let f := Pt.act (A := E) (g : QB →+* QB)
  have key : (f P = P ∨ f P = -P) ∨ (f P = 2 • P ∨ f P = -(2 • P)) := by
    obtain ⟨u,n,e⟩ := transfer t h
    have z : ∀ a : ZMod 5, a ≠ 0 → a=1 ∨ a= -1 ∨ a=2 ∨ a= -2 := by decide
    unfold P f
    rw [e]
    rcases z u n with h|h|h|h <;> simp [h,basis,two_smul]
  have ex (Q) : g Q.x = (f Q).x := (Pt.x_act (g : QB →+* QB) Q).symm
  have e := turn_twice (P := P) (basis_kill t i)
  dsimp only
  rw [ex,ex,map_nsmul]
  dsimp only [P] at key e
  rcases key with (k|k)|(k|k) <;> simp [k,e]

theorem five_golden [Ledge] [E.IsElliptic] [E.IsShortNF] (nc : ¬Clear p5 E) :
    Rich E.a₄ E.a₆ := by
  obtain ⟨V,⟨t⟩,fr,bad⟩ := rig (by decide) nc
  obtain ⟨i,h⟩ : ∃ i, ∀ g, amber g = 1 → Hits (V.bar.rho g) i i := by
    by_cases ir : V.Irred
    · exact ⟨0,fun _ e => diagonal (fivePos fr bad ir Grotto.amber_swap e) 0⟩
    · obtain ⟨i,h⟩ := stay (axial (by decide) fr ir)
      exact ⟨i,fun g _ => h g⟩
  have p := basis_ne t i
  have k : 5 • basis t i = 0 := basis_kill t i
  let x := (basis t i).x
  let z := (2 • basis t i).x
  have act (g) (w : amber g = 1) :
      (g x = x ∧ g z = z) ∨ (g x = z ∧ g z = x) :=
    x_five t (h g w)
  let f := Grotto.goldfield.subtype
  have u : Twice (f E.a₄) (f E.a₆) x z := by
    rw [map_ratCast,map_ratCast]
    exact twice_of_point p (turn_ne p k)
  have v : Twice (f E.a₄) (f E.a₆) z x := by
    rw [map_ratCast,map_ratCast]
    exact reverse_twice p k
  refine ⟨_,inferInstance,inferInstance,⟨Grotto.gold⟩,
    descendGyre f (whirl (turn_apart p k) u v) ?_ ?_⟩
  · refine ⟨⟨x+z, (Grotto.mem _).mpr fun g w => ?_⟩,rfl⟩
    rcases act g w with h|h <;> simp [h,add_comm]
  · refine ⟨⟨x*z, (Grotto.mem _).mpr fun g w => ?_⟩,rfl⟩
    rcases act g w with h|h <;> simp [h,mul_comm]

end Catch
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Chest -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

def Shell (E : WeierstrassCurve ℚ) : Prop :=
  E.a₄ = 0 ∧ ∃ r : ℚ, E.a₆ = r^3*(-135/4)

theorem treasure [LowTide] [Ledge]
    {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (no3 : ¬Clear p3 E) (no5 : ¬Clear p5 E) :
    Shell E ∨ Garnet E.j ∨ Jasper E.j := by
  have gold := Catch.five_golden no5
  by_cases j : E.j = 0
  · exact .inl ⟨short_ja.mp j,richZero gold j⟩
  rcases Catch.three_cases no3 with c|⟨_,f⟩
  · exact .inr (.inl (Garnet.classify j gold c))
  · exact .inr (.inr (Jasper.classify j gold f))
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Luminous -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

theorem luminous [Ledge] [Geometry] {E : WeierstrassCurve ℚ}
    [E.IsShortNF] [E.IsElliptic]
    (n : ¬ Clear p3 E) (m : ¬ Clear p5 E) :
    Beacon E := by
  have := lowTide
  intro F _ _ l
  rcases treasure n m with ⟨a,r,b⟩|h|h
  · exact shellLight a r b l
  · exact Garnet.light h l
  · exact Jasper.light h l
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Cable -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Halcyon
open Polynomial IsLocalRing

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable {g : ℚ[X][X]}


def sail (g : ℚ[X][X]) (t : R) : R[X] := g.map ((aeval t).toRingHom)

lemma sail_map (f : R →+* S) (t : R) :
    (sail g t).map f = sail g (f t) := by
  unfold sail
  rw [map_map]
  congr 1
  ext1
  · exact Subsingleton.elim ..
  · simp

lemma follow (g : ℚ[X][X]) (f : R →+* S) (t y : R) :
    f ((sail g t).eval y) = (sail g (f t)).eval (f y) := by
  rw [← sail_map, eval_map_apply]

lemma jet (g : ℚ[X][X]) (f : R →+* S) (t y : R) :
    f ((derivative (sail g t)).eval y) =
      (derivative (sail g (f t))).eval (f y) := by
  rw [← sail_map, derivative_map, eval_map_apply]

structure Forecast (g : ℚ[X][X]) : Prop where
  monic : g.Monic
  simple : ∀ {k : Type} [Field k] [Algebra ℚ k] (z : k),
    (sail g 0).eval z = 0 → (derivative (sail g 0)).eval z ≠ 0
  obstruct : ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (p : K[X]),
    (sail g X).eval p ≠ 0

lemma splice (n : ℕ) {t y : R}
    (root : (sail g t).eval y = 0)
    (unit : IsUnit ((derivative (sail g t)).eval y)) :
    ∃ p : R[X], p.eval t = y ∧
      (X - C t)^n ∣ (sail g X).eval p := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp unit
  induction n with
  | zero => exact ⟨C y, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,dv⟩ := ih
    let e := (sail g X).eval p
    have he : e.eval t = 0 := by
      simpa [hp, root] using follow g (evalRingHom t) X p

    let h := (derivative (sail g X)).eval p
    have hh : h.eval t * z = 1 := by
      have : h.eval t = (derivative (sail g t)).eval y := by
        simpa [hp] using jet g (evalRingHom t) X p
      rwa [this]
    refine ⟨p + (-(C z * e)), by simp [he,hp], ?_⟩
    obtain ⟨b,hb⟩ := (sail g X).exists_mul_sq_add_linear_part_eq_eval_add p (-(C z * e))
    rw [← hb]
    have :
        b * (-(C z * e))^2 + h * (-(C z * e)) + e =
        e * (b * C z^2 * e - h * C z + 1) := by ring
    rw [this, pow_succ]
    refine mul_dvd_mul dv (dvd_iff_isRoot.mpr ?_)
    simp [IsRoot, he, hh]

variable [IsLocalRing R]

omit [Algebra ℚ R] in
lemma near {f : R[X]} {y z : R}
    (h : f.eval y = 0) (u : residue R ((derivative f).eval y) ≠ 0)
    (hz : residue R z = residue R y) : f.eval z ∣ z - y := by
  obtain ⟨b,hb⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add y (z-y)
  rw [h, add_sub_cancel] at hb
  rw [show f.eval z = (b*(z-y) + (derivative f).eval y) * (z-y) by rw [←hb]; ring]
  have hunit : IsUnit (b*(z-y) + (derivative f).eval y) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa [hz] using u
  simpa using mul_dvd_mul (hunit.dvd : _ ∣ (1:R)) (dvd_refl (z-y))

lemma cable (h : Forecast g) {τ : R} (small : residue R τ = 0) (n : ℕ) :
    ∃ s : Finset R[X], ∀ t y : R, τ ∣ t → (sail g t).eval y = 0 →
      ∃ p ∈ s, τ^n ∣ p.eval t - y := by
  classical
  let f : (ResidueField R)[X] := sail g 0

  have vanish {t : R} (d : τ ∣ t) : residue R t = 0 := by
    simpa [small] using map_dvd (residue R) d
  have root {t y : R} (d : τ ∣ t) (e : (sail g t).eval y = 0) :
      f.IsRoot (residue R y) := by
    simpa [IsRoot,f,vanish d,e] using
      (follow g (residue R) t y).symm
  have u {t y : R} (d : τ ∣ t) (e : (sail g t).eval y = 0) :
      residue R ((derivative (sail g t)).eval y) ≠ 0 := by
    rw [jet, vanish d]
    exact h.simple _ (root d e)
  have claim (z : ResidueField R) :
      ∃ p : R[X], ∀ t y : R, τ ∣ t → (sail g t).eval y = 0 → residue R y = z →
        τ^n ∣ p.eval t - y := by
    by_cases l : ∃ t y : R, τ ∣ t ∧ (sail g t).eval y = 0 ∧ residue R y = z
    swap
    · exact ⟨0, fun t y d e he => (l ⟨t,y,d,e,he⟩).elim⟩
    obtain ⟨t₀,y₀,d₀,e₀,r₀⟩ := l
    obtain ⟨p,hp,dv⟩ := splice n e₀ ((residue_ne_zero_iff_isUnit _).mp (u d₀ e₀))
    refine ⟨p, fun t y d e r => ?_⟩

    have hz : residue R (p.eval t) = residue R y := by
      rw [r,←r₀,←hp,←eval_map_apply,←eval_map_apply,vanish d,vanish d₀]
    refine dvd_trans (pow_dvd_pow_of_dvd (dvd_sub d d₀) _) (dvd_trans ?_ (near e (u d e) hz))
    have l := map_dvd (evalRingHom t) dv
    rw [follow] at l
    simpa using l
  choose p hp using claim
  refine ⟨f.roots.toFinset.image p, fun t y d e => ⟨_,Finset.mem_image_of_mem _ ?_,hp _ t y d e rfl⟩⟩
  have ne : f ≠ 0 := (show f.Monic from h.monic.map _).ne_zero
  simpa [mem_roots ne] using root d e

open Filter

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] [IsLocalRing R] [Algebra ℚ R] in
lemma clip (L : R →+ K) (τ : R) {t : K} (ne : t ≠ 0) (p : R[X]) :
    ∃ q : K[X], ∀ j : ℕ, L (p.eval (τ*j)) = q.eval (t*j) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b, by simp [ha,hb]⟩
  | monomial n a =>
    refine ⟨C (L (a*τ^n)) * (C t⁻¹ * X)^n, fun j => ?_⟩
    rw [eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_X, inv_mul_cancel_left₀ ne]
    rw [eval_monomial,mul_pow, ←mul_assoc, mul_comm _ ((j:R)^n), mul_comm _ ((j:K)^n)]
    simpa using map_nsmul L (j^n) (a*τ^n)

lemma reef (h : Forecast g) (p : K[X]) :
    ∀ᶠ t in cofinite, (sail g t).eval (p.eval t) ≠ 0 := by
  have hn : (sail g X).eval p ≠ 0 := by
    intro bad
    have e := follow g (mapRingHom (algebraMap K (AlgebraicClosure K))) X p
    rw [bad,map_zero,coe_mapRingHom,map_X] at e
    exact h.obstruct _ e.symm
  refine (Polynomial.finite_setOfPred_isRoot hn).eventually_cofinite_notMem.mono ?_
  intro t nt e
  apply nt
  change eval t ((sail g X).eval p) = 0
  simpa [e] using follow g (evalRingHom t) X p

lemma cast_off (h : Forecast g) (i : R →+* K)
    {τ : R} (small : residue R τ = 0) (ne : i τ ≠ 0)
    (L : R →+ K) (n : ℕ) (kill : ∀ y, τ^n ∣ y → L y = 0) :
    ∀ᶠ j : ℕ in cofinite, ∀ y, L y = i y → (sail g (τ*j)).eval y ≠ 0 := by
  obtain ⟨s,hs⟩ := cable h small n
  have inj : Function.Injective (fun j : ℕ => i τ * j) :=
    fun _ _ e => Nat.cast_injective (mul_left_cancel₀ ne e)
  have ev : ∀ᶠ j : ℕ in cofinite, ∀ p ∈ s,
      (sail g (i τ * j)).eval (L (p.eval (τ*j))) ≠ 0 := by
    rw [eventually_all_finset]
    intro p _
    obtain ⟨q,hq⟩ := clip L τ ne p
    simpa only [hq] using inj.tendsto_cofinite.eventually (reef h q)

  refine ev.mono (fun j hj y hy e => ?_)
  obtain ⟨p,hp,w⟩ := hs _ _ (dvd_mul_right ..) e
  apply hj p hp
  have l := kill _ w
  rw [map_sub,hy,sub_eq_zero] at l
  rw [l]
  simpa [e] using (follow g i (τ*j) y).symm
end Halcyon
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Ballast -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Halcyon
open Polynomial IsLocalRing
open Filter Ultrafilter

def grid : Subring ℚ := (algebraMap ℤ ℚ).range

lemma tested (p : ℚ[X]) (hp : p.Monic) (c : ℚ) (hc : ∀ i, c*p.coeff i ∈ grid)
    {y : ℚ} (hy : p.eval y = 0) : c*y ∈ grid := by
  have : C c * p ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => by rw [coeff_C_mul]; exact hc i
  obtain ⟨q,hq⟩ := (mem_lifts _).mp this
  have r : aeval y q = 0 := by
    rw [← eval_map_algebraMap,hq,eval_mul,hy,mul_zero]
  have l := isIntegral_leadingCoeff_smul q y r
  rw [Algebra.smul_def,
    ← leadingCoeff_map_of_injective (IsFractionRing.injective ℤ ℚ),
    hq, leadingCoeff_mul, leadingCoeff_C, hp.leadingCoeff, mul_one] at l
  exact IsIntegrallyClosed.isIntegral_iff.mp l

lemma clear {g : ℚ[X][X]} (m : g.Monic) :
    ∃ d c : ℕ, c ≠ 0 ∧ ∀ j n : ℕ, n ≠ 0 → ∀ y : ℚ,
      (sail g ((n:ℚ)⁻¹*j)).eval y = 0 → c*(n:ℚ)^d*y ∈ grid := by
  let d := g.support.sup fun i => (g.coeff i).natDegree
  let den (p : ℚ[X]) := ∏ i ∈ p.support, (p.coeff i).den
  let c := ∏ i ∈ g.support, den (g.coeff i)
  have pos : 0 < c := Finset.prod_pos fun i _ => Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨d,c,pos.ne',fun j n hn y h => tested _ (m.map _) _ ?_ h⟩
  intro i
  rw [coeff_map]

  by_cases hi : g.coeff i = 0
  · simp [hi]
  replace hi := mem_support_iff.mpr hi
  let p := g.coeff i
  change _ * aeval ((n:ℚ)⁻¹*j) p ∈ grid
  rw [aeval_def,eval₂_eq_sum,sum,Finset.mul_sum]
  refine grid.sum_mem fun k hk => ?_
  let b := p.coeff k
  have kd : k ≤ d := calc
    _ ≤ p.natDegree := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
    _ ≤ d := Finset.le_sup (f := fun i => (g.coeff i).natDegree) hi
  have bc : b.den ∣ c := calc
    _ ∣ den p := Finset.dvd_prod_of_mem (fun k => (p.coeff k).den) hk
    _ ∣ c := Finset.dvd_prod_of_mem (fun i => den (g.coeff i)) hi
  obtain ⟨a,ha⟩ := bc
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le kd
  change (c:ℚ) * n ^ d * (b * _) ∈ _
  rw [ha,hl]
  refine ⟨a * b.num * n^l * j^k, ?_⟩
  simp
  rw [← Rat.den_mul_eq_num]
  rw [pow_add,mul_pow,inv_pow]
  field_simp

abbrev U : Filter ℕ := hyperfilter ℕ
abbrev H := Germ U ℚ

def push : (ℕ → ℚ) →+* H := Germ.coeRingHom U
def N : H := push Nat.cast

lemma high (m : ℕ) : (m:H) < N := by
  have ev : ∀ᶠ n : ℕ in U, (m:ℚ) < (n:ℚ) := by
    apply hyperfilter_le_cofinite
    rw [Nat.cofinite_eq_atTop]
    simpa using eventually_gt_atTop m
  exact Germ.coe_lt.mpr ev

lemma positive : 0 < N := by simpa using high 0

def shore : ValuationSubring H where
        carrier := {x | ∃ m : ℕ, |x| ≤ m}
        zero_mem' := ⟨0,by simp⟩
        one_mem' := ⟨1,by simp⟩
        neg_mem' := by
          rintro x ⟨m,h⟩
          exact ⟨m, by rwa [abs_neg]⟩
        mul_mem' := by
          rintro x y ⟨m,h⟩ ⟨n,l⟩
          exact ⟨m*n,by rw [abs_mul,Nat.cast_mul]; exact mul_le_mul h l (by positivity) (by positivity)⟩
  /- -/ add_mem' := by
          rintro x y ⟨m,h⟩ ⟨n,l⟩
          exact ⟨m+n,by rw [Nat.cast_add]; exact (abs_add_le ..).trans (add_le_add h l)⟩
        mem_or_inv_mem' x := by
          rcases le_total |x| 1 with h|h
          · exact Or.inl ⟨1, by simpa⟩
          · exact Or.inr ⟨1, by simpa using inv_le_one_of_one_le₀ h⟩

lemma fenced (x : shore) : |(x:H)| < N := by
  obtain ⟨m,h⟩ := x.property
  exact h.trans_lt (high m)

local instance : Algebra ℚ shore :=
  ((Rat.castHom H).codRestrict shore fun q => by
    obtain ⟨m,h⟩ := exists_nat_gt |q|
    refine ⟨m, ?_⟩
    change |(q:H)| ≤ _
    exact_mod_cast h.le).toAlgebra

def τ : shore :=
  ⟨N⁻¹, 1, by
    rw [abs_of_pos (inv_pos.mpr positive)]
    simpa using inv_le_one_of_one_le₀ (show 1 ≤ N by simpa using (high 1).le)⟩

def inc := algebraMap shore H
lemma small : residue shore τ = 0 := by
  by_contra ne
  obtain ⟨x,h⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp ne)
  apply (fenced x).ne
  have l := congrArg inc h
  rw [map_mul,map_one] at l
  change N⁻¹ * (x:H) = 1 at l
  rw [inv_mul_eq_iff_eq_mul₀ positive.ne',mul_one] at l
  rw [l,abs_of_pos positive]

def ballast : AddSubgroup H where
        carrier := {x | ∃ f, push f = x ∧ ∀ᶠ n in U, f n ∈ grid}
        zero_mem' := ⟨0,map_zero _,Eventually.of_forall fun _ => grid.zero_mem⟩
        neg_mem' := by
          rintro _ ⟨f,rfl,h⟩
          exact ⟨-f,map_neg .., h.mono fun _ hx => grid.neg_mem hx⟩
  /- -/ add_mem' := by
          rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
          exact ⟨f+g,map_add ..,(hf.and hg).mono fun _ hl => grid.add_mem hl.1 hl.2⟩

lemma discrete {x : H} (hx : x ∈ ballast) (h : |x| < 1) : x = 0 := by
  obtain ⟨f,rfl,hf⟩ := hx
  obtain ⟨lo,up⟩ := abs_lt.mp h
  have l : ∀ᶠ n in U, -1 < f n := Germ.coe_lt.mp lo
  have u : ∀ᶠ n in U, f n < 1 := Germ.coe_lt.mp up
  change push f = push 0
  refine Germ.coe_eq.mpr ?_
  filter_upwards [hf,l,u] with n fn ln un
  obtain ⟨i,hi⟩ := fn
  simp at hi
  change f n = 0
  rw [←hi] at ln un ⊢
  norm_cast at ln un ⊢
  omega

def slow (d : ℕ) : Submodule ℚ shore where
        carrier := {x | ∃ c : ℕ, c ≠ 0 ∧ c * N^d * inc x ∈ ballast}
        zero_mem' := ⟨1,one_ne_zero,by simp⟩
  /- -/ add_mem' := by
          rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
          refine ⟨a*b,mul_ne_zero ha hb,?_⟩
          have l := ballast.add_mem (ballast.nsmul_mem hx b) (ballast.nsmul_mem hy a)
          rw [nsmul_eq_mul,nsmul_eq_mul] at l
          rw [Nat.cast_mul,map_add]
          convert l using 1
          ring
        smul_mem' := by
          rintro q x ⟨a,ha,hx⟩
          refine ⟨a*q.den,mul_ne_zero ha q.den_ne_zero,?_⟩
          have l := ballast.zsmul_mem hx q.num
          have hq : (q.den:H) * (q:H) = q.num := by exact_mod_cast q.den_mul_eq_num
          rw [zsmul_eq_mul,←hq] at l
          rw [Nat.cast_mul,Algebra.smul_def,map_mul]
          change _ * ((q:H) * _) ∈ _
          convert l using 1
          ring

variable {g : ℚ[X][X]}

lemma no_slow (h : Forecast g) (d : ℕ) :
    ∀ᶠ j : ℕ in cofinite, ∀ y ∈ slow d, (sail g (τ*j)).eval y ≠ 0 := by
  let dust := (Ideal.span {τ^(d+1)}).restrictScalars ℚ
  have dis : Disjoint (slow d) dust := by
    rw [Submodule.disjoint_def]
    rintro x ⟨c,hc,hx⟩ hd
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hd
    have eq : c * N^d * inc x = inc (c*z) / N := by
      rw [hz,map_mul,map_mul,map_pow,map_natCast]
      change _ * (N⁻¹^(d+1) * _) = _
      have := positive
      rw [pow_succ,inv_pow]
      field_simp
    have lt : |c * N^d * inc x| < 1 := by
      rw [eq,abs_div,abs_of_pos positive,div_lt_one positive]
      exact fenced (c*z)
    have zero := discrete hx lt
    rw [mul_eq_zero, or_iff_right (mul_ne_zero (Nat.cast_ne_zero.mpr hc)
      (pow_ne_zero _ positive.ne'))] at zero
    exact Subtype.ext zero
  obtain ⟨p,hp,compl⟩ := dis.exists_isCompl
  let L := inc.toAddMonoidHom.comp (p.projection dust compl).toAddMonoidHom
  have kill : ∀ y, τ^(d+1) ∣ y → L y = 0 := by
    intro y dy
    have l : p.projection dust compl y = 0 :=
      Submodule.projection_apply_right compl ⟨y,Ideal.mem_span_singleton.mpr dy⟩
    simp [L,l]

  have ne : inc τ ≠ 0 := inv_ne_zero positive.ne'
  refine (cast_off h inc small ne L (d+1) kill).mono (fun j hj y hy => hj y ?_)
  exact congrArg inc (Submodule.projection_apply_left compl ⟨y,hp hy⟩)

lemma pulls (h : Forecast g) (t : shore) (x : H)
    (hx : (sail g (inc t)).eval x = 0) :
    ∃ y : shore, inc y = x ∧ (sail g t).eval y = 0 := by
  have xi : IsIntegral shore x := by
    rw [← sail_map] at hx
    exact ⟨sail g t,h.monic.map _,(eval_map_algebraMap _ _).symm.trans hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp xi
  refine ⟨y,rfl,?_⟩
  exact Subtype.ext ((follow g inc t y).trans hx)


theorem halcyon (h : Forecast g) :
    ∀ᶠ j : ℕ in cofinite, ∀ᶠ n : ℕ in U, ¬ ∃ y : ℚ, (sail g ((n:ℚ)⁻¹*j)).eval y = 0 := by
  obtain ⟨d,c,hc,hgrid⟩ := clear h.monic
  refine (no_slow h d).mono fun j hj => ?_
  rcases (hyperfilter ℕ).em
    (fun n : ℕ => ∃ y : ℚ, (sail g ((n:ℚ)⁻¹*j)).eval y = 0) with ev | ev
  swap; · exact ev
  obtain ⟨x,hx⟩ := ev.choice
  let r : ℕ → ℚ := fun n => (n:ℚ)⁻¹*j
  have hx' : (sail g (inc (τ*j))).eval (push x) = 0 := by
    rw [map_mul,map_natCast]
    change (sail g (push r)).eval (push x) = push 0
    rw [← follow]
    refine Germ.coe_eq.mpr (hx.mono fun n hn => ?_)
    have hf := follow g (Pi.evalRingHom (fun _ : ℕ => ℚ) n) r x
    dsimp only [Pi.evalRingHom_apply, r] at hf
    exact hf.trans hn
  obtain ⟨y,hy,e⟩ := pulls h _ _ hx'
  refine (hj y ⟨c,hc,?_⟩ e).elim
  rw [hy]
  refine ⟨fun n => c*(n:ℚ)^d*x n,rfl, ?_⟩

  have nz : ∀ᶠ n : ℕ in U, n ≠ 0 := hyperfilter_le_cofinite (eventually_cofinite_ne 0)
  exact (nz.and hx).mono fun n hn => hgrid j n hn.1 _ hn.2

theorem two {f : ℚ[X][X]} (hf : Forecast f) (hg : Forecast g) :
    ∃ t : ℚ, (∀ y, (sail f t).eval y ≠ 0) ∧ (∀ y, (sail g t).eval y ≠ 0) := by
  obtain ⟨j,hj,kj⟩ := ((halcyon hf).and (halcyon hg)).exists
  obtain ⟨n,h,k⟩ := (hj.and kj).exists
  exact ⟨_, not_exists.mp h, not_exists.mp k⟩
end Halcyon
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Turn -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Turn
open Polynomial Halcyon OAI.NumberTheory.RankCircuits.XL.EC.Star

variable (A B : ℚ[X])

def spume : ℚ[X][X] := X^3 - C (shock A B)
def crest : ℚ[X][X] :=
  X^4 + (C (18*A) * X^2 + C (108*B)*X - C (27*A^2))

variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma ahead (t : R) :
    sail (spume A B) t = X^3 - C (shock (aeval t A) (aeval t B)) := by
  simp [sail,spume,shock,map_ofNat]

lemma astern (t : R) :
    sail (crest A B) t =
      X^4 + (C (18*aeval t A) * X^2 + C (108*aeval t B)*X - C (27*(aeval t A)^2)) := by
  simp [sail,crest,map_ofNat]

lemma splash (t y : R) :
    (sail (crest A B) t).eval (3*y) = 27*psi (aeval t A) (aeval t B) y := by
  rw [astern]
  simp [psi]
  ring

variable {A B}
  (n : shock (A.eval 0) (B.eval 0) ≠ 0)
include n

lemma calm (k : Type) [Field k] [Algebra ℚ k] :
    shock (aeval (0:k) A) (aeval 0 B) ≠ 0 := by
  rw [← map_zero (algebraMap ℚ k),
    aeval_algebraMap_apply,aeval_algebraMap_apply,←map_shock]
  exact (algebraMap ℚ k).injective.ne (by simpa)

lemma first (m : Meridian A B) : Forecast (spume A B) where
  monic := monic_X_pow_sub_C _ (by decide)
  simple := by
    intro k _ _ z
    have hn := calm n k
    have := (RingHom.charZero_iff (algebraMap ℚ k).injective).mp inferInstance
    rw [ahead]
    simp
    intro h
    constructor <;> grind
  obstruct := by
    intro K _ _ _ p
    rw [ahead,aeval_X_left_eq_map,aeval_X_left_eq_map,eval_sub,eval_C,eval_pow,eval_X]
    obtain ⟨t⟩ := m K
    exact sub_ne_zero.mpr (t.no_cube p)

lemma second (m : Meridian A B) : Forecast (crest A B) where
  monic := by
    apply monic_X_pow_add
    compute_degree!
  simple := by
    intro k _ _ z
    have hn := calm n k
    have := (RingHom.charZero_iff (algebraMap ℚ k).injective).mp inferInstance
    rw [astern]
    simp [derivative_pow]
    intro h
    unfold shock at hn
    grind
  obstruct := by
    intro K _ _ _ p
    have : IsUnit (3 : K[X]) := by
      simpa [map_ofNat] using ((isUnit_iff_ne_zero.mpr (show (3:K) ≠ 0 by norm_num)).map C)
    obtain ⟨y,e⟩ := this.dvd (a := p)
    rw [e,splash,aeval_X_left_eq_map,aeval_X_left_eq_map]
    obtain ⟨t⟩ := m K
    exact mul_ne_zero (by norm_num) (t.no_flex _)

end Turn

open Turn OAI.NumberTheory.RankCircuits.XL.EC.Star Reef

theorem spinnaker [Geometry] [Ledge] : Spinnaker where
  light := by
    intro E _ _ h k F _ _ l
    exact luminous h k l
  turn := by
    intro E _ _ V hv
    obtain ⟨A,B,a,b,m⟩ := compass E
    have n : shock (A.eval 0) (B.eval 0) ≠ 0 := by
      rw [a,b,shock,← E.Δ_of_isShortNF]
      exact edisc E
    obtain ⟨t,ht,kt⟩ := Halcyon.two (first n m) (second n m)
    let D := short (A.eval t) (B.eval t)
    have dry (y : ℚ) : y^3 ≠ D.Δ := by
      rw [D.Δ_of_isShortNF]
      specialize ht y
      rw [ahead] at ht
      change y^3 ≠ shock (A.eval t) (B.eval t)
      simpa [sub_eq_zero] using ht
    have : D.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by simpa using (dry 0).symm)⟩
    refine ⟨D,inferInstance,inferInstance,?_,Harbor.ferry m (Harbor.pier a b) hv
      (Harbor.pier (s := t) rfl rfl)⟩
    by_contra no
    rcases Catch.three_cases no with ⟨s,hs⟩ | ⟨x,hx⟩
    · exact dry _ hs
    · apply kt (3*x)
      rw [splash]
      change psi (A.eval t) (B.eval t) x = 0 at hx
      simp [hx]
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Spy -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function
open scoped Matrix

variable {p : Nat.Primes} {G : Type} [Group G]

abbrev Gl (p : Nat.Primes) := (Mat (ZMod p))ˣ

def dm : Gl p →* (ZMod p)ˣ := Matrix.GeneralLinearGroup.det

lemma dm_val (x : Gl p) : (dm x).val = x.val.det := rfl

structure Spy (p : Nat.Primes) (G : Type) [Group G] where
  R : G →* Gl p
  mono : Injective R
  det : Surjective (dm.comp R)
  wide : Submodule.span (ZMod p)
    ((fun g ↦ (R g).val) '' {g | dm (R g) = 1}) = ⊤
  hp : (p:ℕ) = 3 ∨ (p:ℕ) = 5

namespace Spy
variable (S : Spy p G)

lemma reach (P : Mat (ZMod p) → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (gen : ∀ g, dm (S.R g) = 1 → P (S.R g).val) (x : Mat (ZMod p)) : P x := by
  refine Submodule.span_induction (p := fun y _ ↦ P y)
    (by rintro _ ⟨g,hg,rfl⟩; exact gen g hg) zero
    (fun _ _ _ _ ↦ add _ _) ?_ (S.wide.ge (show x ∈ ⊤ from trivial))
  · intro a y _ hy
    rw [← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul]
    induction a.val with
    | zero => simpa using zero
    | succ n ih => rw [succ_nsmul]; exact add _ _ ih hy

def up (x : (ZMod p)) : Gl p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,x; 0,1] (by simp [Matrix.det_fin_two])

lemma up_val (x : (ZMod p)) : (up x).val = !![1,x;0,1] := rfl

lemma dm_up (x : (ZMod p)) : dm (up x) = 1 :=
  Units.ext (by simp [dm_val,up_val,Matrix.det_fin_two])


lemma up_zero : up (0:(ZMod p)) = 1 := Units.ext (by
  rw [up_val,Units.val_one]; exact Matrix.one_fin_two.symm)

lemma up_add (x y : (ZMod p)) : up (x+y) = up x * up y := Units.ext (by
  simp [up_val,add_comm])

lemma up_inj : Injective (up (p := p)) :=
  fun _ _ h ↦ congrArg (fun u : Gl p ↦ u.val 0 1) h

def us (p : Nat.Primes) : Multiplicative (ZMod p) →* Gl p where
  toFun x := up x.toAdd
  map_one' := up_zero
  map_mul' _ _ := up_add _ _

lemma south_ne {x : Gl p} (z : x.val 1 0 = 0) :
    x.val 0 0 ≠ 0 ∧ x.val 1 1 ≠ 0 := by
  have h := (dm x).ne_zero
  rwa [dm_val,Matrix.det_fin_two,z,mul_zero,sub_zero,mul_ne_zero_iff] at h

lemma fill {H : Subgroup (Gl p)} (U : ∀ x, up x ∈ H)
    (g : Gl p) (mem : g ∈ H) (dg : dm g = 1) (low : g.val 1 0 ≠ 0)
    (x : Gl p) (dx : dm x = 1) : x ∈ H := by
  have base (y : Gl p) (dy : dm y = 1) (l : y.val 1 0 = 0)
      (r : y.val 1 1 = 1) : y ∈ H := by
    have eq := congrArg Units.val dy
    rw [dm_val,Matrix.det_fin_two,l,r,mul_one,mul_zero,sub_zero,Units.val_one] at eq
    have : y = up (y.val 0 1) := Units.ext (by
      ext i j
      fin_cases i <;> fin_cases j
      · exact eq
      · rfl
      · exact l
      · exact r)
    rw [this]; exact U _
  have base' (y : Gl p) (dy : dm y = 1) (l : y.val 1 0 = g.val 1 0)
      (r : y.val 1 1 = g.val 1 1) : y ∈ H := by
    have eq (j) : (y * g⁻¹).val 1 j = (1 : Mat (ZMod p)) 1 j := by
      rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,l,r,← Units.mul_inv g]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact (H.mul_mem_cancel_right (H.inv_mem mem)).mp (base _ (by simp [dg,dy]) (eq 0) (eq 1))
  have tune (y : Gl p) (l : y.val 1 0 ≠ 0) (z : (ZMod p)) :
      ∃ u, (y * up u).val 1 0 = y.val 1 0 ∧ (y * up u).val 1 1 = z := by
    refine ⟨(z - y.val 1 1) / y.val 1 0,?_⟩
    simp [up_val,Matrix.mul_apply,Fin.sum_univ_two,mul_div_cancel₀ _ l]
  have split (y : Gl p) (dy : dm y = 1) (l : y.val 1 0 ≠ 0) : y ∈ H := by
    obtain ⟨u,c,d⟩ := tune y l ((g.val 1 0 - y.val 1 0 * g.val 0 0) / g.val 1 0)
    have e : (y * up u * g).val 1 0 = g.val 1 0 := by
      rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,c,d,
        div_mul_cancel₀ _ low,add_sub_cancel]
    obtain ⟨w,c',d'⟩ := tune _ (e ▸ low) (g.val 1 1)
    rw [← H.mul_mem_cancel_right (U u),← H.mul_mem_cancel_right mem,
      ← H.mul_mem_cancel_right (U w)]
    exact base' _ (by simp [dy,dm_up,dg]) (c'.trans e) d'
  by_cases z : x.val 1 0 = 0
  · refine (H.mul_mem_cancel_right mem).mp (split _ (by simp [dg,dx]) ?_)
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,z,zero_mul,zero_add]
    exact mul_ne_zero (south_ne z).2 low
  · exact split _ dx z

lemma up_card : Nat.card (us p).range = p :=
  (Nat.card_range_of_injective
    (show Injective (us p) from fun _ _ h ↦ Multiplicative.toAdd.injective (up_inj h))).trans
    ((Nat.card_congr Multiplicative.toAdd).trans (by simp [Nat.card_eq_fintype_card,ZMod.card]))

lemma full (dvd : (p:ℕ) ∣ Nat.card G) : Surjective S.R := by
  have nd : ¬ (p:ℕ) ∣ S.R.range.index := by
    intro d
    have size : Nat.card (Gl p) = _ := Matrix.card_GL_field (𝔽 := (ZMod p)) 2
    have d2 : (p:ℕ) * p ∣ Nat.card (Gl p) := by
      rw [← S.R.range.index_mul_card,
        show Nat.card S.R.range = _ from Nat.card_range_of_injective S.mono]
      exact mul_dvd_mul d dvd
    rw [size,Fin.prod_univ_two,ZMod.card] at d2
    rcases S.hp with hp | hp <;> rw [hp] at d2 <;> revert d2 <;> decide
  have pg := IsPGroup.of_card (p := p) (G := (us p).range) (n := 1) (by rw [up_card,pow_one])
  obtain ⟨a,ha⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card (Gl p ⧸ S.R.range) nd
  obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective a
  let c := MulAut.conj w⁻¹
  let H := S.R.range.comap c.toMonoidHom
  have U (x) : up x ∈ H := by
    change w⁻¹ * _ * w⁻¹⁻¹ ∈ S.R.range
    rw [inv_inv,mul_assoc,← QuotientGroup.eq]
    exact (ha ⟨_,Multiplicative.ofAdd x,rfl⟩).symm
  let flip := MulAut.conj w
  have ff (x) : c (flip x) = x := by simp [c,flip,MulAut.conj_apply,mul_assoc]
  have df (x) : dm (flip x) = dm x := by simp [flip,MulAut.conj_apply]
  have : ∃ g, dm (S.R g) = 1 ∧ (flip (S.R g)).val 1 0 ≠ 0 := by
    by_contra! z
    let y := Matrix.single (α := (ZMod p)) (1 : Fin 2) (0 : Fin 2) 1
    have b := S.reach (fun x ↦ (w.val * x * (w⁻¹).val) 1 0 = 0)
      (by simp) (fun _ _ a b ↦ by rw [mul_add,add_mul,Matrix.add_apply,a,b,add_zero])
      z ((w⁻¹).val * y * w.val)
    simp [mul_assoc,y] at b
  obtain ⟨g,dg,hg⟩ := this
  have mg : flip (S.R g) ∈ H := ⟨_,(ff _).symm⟩
  intro x
  obtain ⟨h,dh⟩ := S.det (dm x)
  change dm (S.R h) = dm x at dh
  have hx := fill U _ mg ((df _).trans dg) hg (flip (x / S.R h))
    (by rw [df,map_div,dh,div_self'])
  change c _ ∈ S.R.range at hx
  rw [ff] at hx
  exact div_mul_cancel x (S.R h) ▸ S.R.range.mul_mem hx ⟨h,rfl⟩

include S

lemma either : p = ⟨3,by decide⟩ ∨ p = ⟨5,by decide⟩ :=
  S.hp.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)

lemma two : (2:(ZMod p)) ≠ 0 := by
  rcases S.either with rfl | rfl <;> decide

lemma cop : Nat.Coprime 4 p := by
  rcases S.hp with h | h <;> rw [h] <;> decide

def pair : (ZMod p)ˣ := Units.mk0 2 S.two

lemma pair_val : (S.pair).val = 2 := rfl

lemma pair_four : S.pair^4 = 1 := Units.ext (by
  rw [Units.val_pow_eq_pow_val,S.pair_val,Units.val_one]
  rcases S.either with rfl | rfl <;> decide)

lemma pair_gen (u : (ZMod p)ˣ) : ∃ n : ℕ, S.pair ^ n = u := by
  have : ∀ x : (ZMod p), x ≠ 0 → ∃ i : Fin 4, (2:(ZMod p)) ^ i.val = x := by
    rcases S.either with rfl | rfl <;> decide
  obtain ⟨i,hi⟩ := this _ u.ne_zero
  exact ⟨_,Units.ext ((Units.val_pow_eq_pow_val S.pair i.val).trans hi)⟩

omit S

structure Broad (p : Nat.Primes) (G : Type) [Group G] extends Spy p G where
  onto : Surjective R

namespace Broad
variable (F : Broad p G)

def lift : Gl p →* G :=
  (MulEquiv.ofBijective _ ⟨F.mono,F.onto⟩).symm.toMonoidHom

lemma peek (x : Gl p) : F.R (F.lift x) = x :=
  (MulEquiv.ofBijective _ ⟨F.mono,F.onto⟩).apply_symm_apply x

lemma inj : Injective F.lift := (show LeftInverse F.R F.lift from F.peek).injective

end Broad
end Spy
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Measure -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function
open Dance



variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

structure Pale (p : Nat.Primes) (A : Type) [AddCommGroup A] : Prop where
  fin : Finite A
  kills : ∀ x : A, (p:ℕ) • x = 0

lemma Pale.inj (h : Pale p B) (mono : Injective i) : Pale p A :=
  have := h.fin
  ⟨Finite.of_injective _ mono,fun a ↦ mono (by rw [map_nsmul,map_zero,h.kills])⟩

lemma Pale.surj (h : Pale p A) (onto : Surjective i) : Pale p B :=
  have := h.fin
  ⟨Finite.of_surjective _ onto, fun b ↦ by obtain ⟨a,rfl⟩ := onto b; rw [← map_nsmul,h.kills,map_zero]⟩

lemma Pale.sub (h : Pale p A) (S : AddSubgroup A) : Pale p S := h.inj S.subtype_injective

structure Test (p : Nat.Primes) (G : Type) [Group G] where
  val : {A : Type} → [AddCommGroup A] → Dance G A → ℝ
  cost {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {r : Dance G A} {s : Dance G B} {t : Dance G C}
    {i : A →+ B} {j : B →+ C} : Pale p B → Short r s t i j → val s = val r + val t

namespace Dance.Sync
variable (u : r.Sync s i)

def ker (u : r.Sync s i) : Dance G i.ker := r.sub u.stable_ker
def cok (u : r.Sync s i) : Dance G (B ⧸ i.range) := s.quotient u.stable_range
def ran (u : r.Sync s i) : Dance G i.range := s.sub u.stable_range
lemma rest : r.Sync u.ran i.rangeRestrict := fun g a ↦ Subtype.ext (u g a)
lemma in_ran : u.ran.Sync s i.range.subtype := fun _ _ ↦ rfl
lemma in_ker : u.ker.Sync r i.ker.subtype := fun _ _ ↦ rfl
lemma out : s.Sync u.cok (QuotientAddGroup.mk' _) := fun _ _ ↦ rfl

end Dance.Sync

namespace Test
variable (T : Test p G)

lemma zero (r : Dance G A) [Subsingleton A] : T.val r = 0 := by
  have h : Short r r r 0 0 :=
    ⟨fun _ _ ↦ Subsingleton.elim ..,fun _ _ ↦ Subsingleton.elim ..,
      fun _ _ _ ↦ Subsingleton.elim ..,fun _ ↦ ⟨0,Subsingleton.elim ..⟩,
      fun _ ↦ iff_of_true (Subsingleton.elim ..) ⟨0,Subsingleton.elim ..⟩⟩
  simpa using (T.cost ⟨inferInstance,fun _ ↦ Subsingleton.elim ..⟩ h).symm

lemma iso (u : r.Sync s i) (h : Pale p A) (bij : Bijective i) : T.val r = T.val s := by
  let r0 := r.sub (U := ⊥) (fun g _ (h : _ = 0) ↦ by rw [h,map_zero]; exact zero_mem _)
  have e : Short r0 r s (AddSubgroup.subtype _) i :=
    ⟨fun _ _ ↦ rfl,u,Subtype.val_injective,bij.surjective, fun a ↦ by
      rw [← i.map_zero,bij.injective.eq_iff]
      exact ⟨by rintro rfl; exact ⟨0,rfl⟩,by rintro ⟨a,rfl⟩; exact a.2⟩⟩
  simpa only [T.zero r0,zero_add] using T.cost h e

def index (u : r.Sync s i) := T.val u.ker - T.val u.cok

lemma index_iso (u : r.Sync s i) (bij : Bijective i) : T.index u = 0 := by
  have : Subsingleton i.ker :=
    ⟨fun x y ↦ Subtype.ext (bij.injective (x.2.trans y.2.symm))⟩
  have : Subsingleton (B ⧸ i.range) :=
    subsingleton_of_forall_eq 0 fun x ↦ by
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      exact (QuotientAddGroup.eq_zero_iff _).mpr (bij.surjective b)
  rw [index,T.zero,T.zero,sub_self]

end Test
variable {f : A →+ B} {g : B →+ A}

def Pairing (p : Nat.Primes) (f : A →+ B) (g : B →+ A) :=
  (∀ x, g (f x) = (p:ℕ) • x) ∧ (∀ y, f (g y) = (p:ℕ) • y)

lemma Pairing.swap (h : Pairing p f g) : Pairing p g f := ⟨h.2,h.1⟩

lemma Pairing.pale [Finite A] [Finite B] (h : Pairing p f g) :
    Pale p f.ker ∧ Pale p (B ⧸ f.range) := by
  refine ⟨⟨inferInstance, fun x ↦ Subtype.ext ?_⟩,⟨inferInstance,fun y ↦ ?_⟩⟩
  · change _ • x.val = 0
    rw [← h.1,show f x.val = 0 from x.2,map_zero]
  · obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,h.2 y⟩

def stampMul (p : Nat.Primes) (A : Type) [AddCommGroup A] :=
  (p:ℕ) • AddMonoidHom.id A

lemma stamp_apply (p : Nat.Primes) (x : A) :
    stampMul p A x = (p:ℕ) • x := AddMonoidHom.nsmul_apply ..

lemma Dance.stamp (r : Dance G A) (p : Nat.Primes) :
    r.Sync r (stampMul p A) :=
  fun _ _ ↦ by rw [stamp_apply,stamp_apply,map_nsmul]

namespace Test
variable (T : Test p G)


lemma compose [Finite A] [Finite B] (u : r.Sync s f) (v : s.Sync r g)
    (h : Pairing p f g) :
    T.index u + T.index v = T.index (r.stamp p) := by
  let m := stampMul p A
  have gf (x) : g (f x) = m x := (h.1 x).trans (stamp_apply ..).symm
  have w : r.Sync r m := r.stamp p
  have hp : Pairing p m (.id _) := ⟨stamp_apply p,stamp_apply p⟩
  let i : m.ker →+ g.ker := (f.comp m.ker.subtype).codRestrict _
    (fun x ↦ (gf x.val).trans x.2)
  let j : g.ker →+ B ⧸ f.range := (QuotientAddGroup.mk' _).comp g.ker.subtype
  let k : B ⧸ f.range →+ A ⧸ m.range := QuotientAddGroup.map _ _ g
    (by rintro _ ⟨x,rfl⟩; exact ⟨x,(gf x).symm⟩)
  have si : w.ker.Sync v.ker i := fun _ _ ↦ Subtype.ext (u ..)
  have sj : v.ker.Sync u.cok j := fun _ _ ↦ rfl
  have sk : u.cok.Sync w.cok k := fun σ x ↦ by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact congrArg (QuotientAddGroup.mk' _) (v σ y)
  have le : f.ker ≤ m.ker := fun x (hx : f x = 0) ↦ by
    rw [AddMonoidHom.mem_ker,← gf,hx,map_zero]
  have e1 : Short u.ker w.ker si.ran (AddSubgroup.inclusion le) i.rangeRestrict := by
    refine ⟨fun _ _ ↦ rfl,si.rest,?_,i.rangeRestrict_surjective,fun y ↦ ?_⟩
    · exact fun x y hxy ↦ Subtype.ext (congrArg m.ker.subtype hxy)
    · rw [Subtype.ext_iff,Subtype.ext_iff]
      change f y.val = 0 ↔ _
      exact ⟨fun hy ↦ ⟨⟨_,hy⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.2⟩
  have e2 : Short si.ran v.ker sj.ran i.range.subtype j.rangeRestrict := by
    refine ⟨si.in_ran,sj.rest,Subtype.val_injective,j.rangeRestrict_surjective,fun y ↦ ?_⟩
    rw [Subtype.ext_iff]
    change (y.val : B ⧸ f.range) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨⟨y,⟨x,?_⟩,Subtype.ext hx⟩,rfl⟩
      rw [AddMonoidHom.mem_ker,← gf,hx]; exact y.2
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x.val,rfl⟩
  let q := QuotientAddGroup.mk' f.range
  have e3 : Short sj.ran u.cok sk.ran j.range.subtype k.rangeRestrict := by
    refine ⟨sj.in_ran,sk.rest,Subtype.val_injective,k.rangeRestrict_surjective,fun y ↦ ?_⟩
    rw [Subtype.ext_iff]
    constructor
    · obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      change ((g y : A) : A ⧸ m.range) = 0 → _
      rw [QuotientAddGroup.eq_zero_iff]
      rintro ⟨x,hx⟩
      have d : y - f x ∈ g.ker := by rw [AddMonoidHom.mem_ker,map_sub,gf,hx,sub_self]
      refine ⟨⟨_,⟨_,d⟩,rfl⟩, ?_⟩
      have : q (f x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
      exact show q (y - f x) = q y from by rw [map_sub,this,sub_zero]
    · rintro ⟨⟨_,y,rfl⟩,rfl⟩
      exact (QuotientAddGroup.eq_zero_iff (g y.val)).mpr
        (show g y.val ∈ m.range by rw [show g y.val = 0 from y.2]; exact zero_mem _)
  let l : A ⧸ m.range →+ A ⧸ g.range := QuotientAddGroup.map _ _ (.id _)
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,gf x⟩)
  have e4 : Short sk.ran w.cok v.cok k.range.subtype l := by
    refine ⟨sk.in_ran,?_,Subtype.val_injective,?_,fun x ↦ ⟨?_,?_⟩⟩
    · intro σ x; obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x; rfl
    · intro x; obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x; exact ⟨x,rfl⟩
    · obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change (x : A ⧸ g.range) = 0 → _
      rw [QuotientAddGroup.eq_zero_iff]
      rintro ⟨y,rfl⟩
      exact ⟨⟨_, q y,rfl⟩,rfl⟩
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      exact show (g x : A ⧸ g.range) = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  change T.val u.ker - T.val u.cok + (T.val v.ker - T.val v.cok) =
    T.val w.ker - T.val w.cok
  rw [T.cost hp.pale.1 e1, T.cost h.swap.pale.1 e2, T.cost h.pale.2 e3, T.cost hp.pale.2 e4]
  abel

lemma stamp_zero [Finite A] (r : Dance G A) : T.index (r.stamp p) = 0 := by
  induction hn : Nat.card A using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    let m := stampMul p A
    have w : r.Sync r m := r.stamp p
    by_cases e : Nat.card m.range < n
    · have h : Pairing p m.rangeRestrict m.range.subtype :=
        ⟨stamp_apply p,fun _ ↦ Subtype.ext (stamp_apply ..)⟩
      rw [← T.compose w.rest w.in_ran h,add_comm,T.compose w.in_ran w.rest h.swap]
      exact ih _ e _ rfl
    · have le : Nat.card A ≤ Nat.card m.range := hn.symm ▸ not_lt.mp e
      have surj := (m.range.subtype_injective.bijective_of_nat_card_le le).surjective
      have onto : Surjective m := fun x ↦ by obtain ⟨x,rfl⟩ := surj x; exact x.2
      exact T.index_iso w ((Finite.surjective_iff_bijective).mp onto)

lemma balance [Finite A] [Finite B] (u : r.Sync s f) (v : s.Sync r g)
    (h : Pairing p f g) : T.val u.ker + T.val v.ker = T.val u.cok + T.val v.cok := by
  rw [← sub_eq_zero,add_sub_add_comm]
  exact (T.compose u v h).trans (T.stamp_zero _)

end Test

def logSize (X : Type) : ℝ := Real.log (Nat.card X)

lemma card_ses (mono : Injective i) (onto : Surjective j)
    (exact : ∀ b, j b = 0 ↔ ∃ a, i a = b) :
    Nat.card B = Nat.card A * Nat.card C := by
  have ib : Bijective i.rangeRestrict :=
    ⟨fun _ _ h ↦ mono (congrArg Subtype.val h),i.rangeRestrict_surjective⟩
  have jb : Bijective j.range.subtype :=
    ⟨Subtype.val_injective,fun c ↦ ⟨⟨_,onto c⟩,rfl⟩⟩
  rw [← j.ker.card_mul_index,AddSubgroup.index_ker,
    show j.ker = i.range from SetLike.ext exact,Nat.card_congr (.ofBijective _ ib),
    Nat.card_congr (.ofBijective _ jb)]

lemma logSize_ses [Finite B] (mono : Injective i) (onto : Surjective j)
    (exact : ∀ b, j b = 0 ↔ ∃ a, i a = b) :
    logSize B = logSize A + logSize C := by
  have := Finite.of_injective _ mono
  have := Finite.of_surjective _ onto
  rw [logSize,card_ses mono onto exact,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

lemma logSize_sub_ses [Finite B] (e : Short r s t i j)
    {U : AddSubgroup A} {V : AddSubgroup B} {W : AddSubgroup C}
    (left : ∀ a, i a ∈ V ↔ a ∈ U)
    (right : ∀ b ∈ V, j b ∈ W) (lift : ∀ c ∈ W, ∃ b ∈ V, j b = c) :
    logSize V = logSize U + logSize W := by
  let k := (i.comp U.subtype).codRestrict V (fun u ↦ (left _).mpr u.2)
  let l := (j.comp V.subtype).codRestrict W (fun v ↦ right _ v.2)
  refine logSize_ses (i := k) (j := l)
    (fun _ _ h ↦ Subtype.ext (e.inj (congrArg V.subtype h))) ?_ ?_
  · intro c; obtain ⟨b,hb,eq⟩ := lift _ c.2
    exact ⟨⟨_,hb⟩,Subtype.ext eq⟩
  · intro b
    rw [Subtype.ext_iff]
    change j b.val = 0 ↔ _
    refine ⟨fun h ↦ ?_, by rintro ⟨_,rfl⟩; exact e.vanish _⟩
    obtain ⟨a,ha⟩ := (e.exact _).mp h
    exact ⟨⟨_,(left _).mp (ha.symm ▸ b.2)⟩,Subtype.ext ha⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Duet -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

lemma Pale.left (h : Pale p B) (mono : Injective i) :
    ∃ f : B →+ A, LeftInverse f i := by
  let _ := AddCommGroup.zmodModule h.kills
  let _ := AddCommGroup.zmodModule (h.inj (i:=i) mono).kills
  obtain ⟨f,hf⟩ := (i.toZModLinearMap p).exists_leftInverse_of_injective
    (by rw [LinearMap.ker_eq_bot]; exact mono)
  exact ⟨f.toAddMonoidHom,fun x ↦ by
    simpa only [LinearMap.id_apply,LinearMap.toAddMonoidHom_coe,
      LinearMap.comp_apply,AddMonoidHom.coe_toZModLinearMap] using DFunLike.congr_fun hf x⟩

lemma pale_aux_right (p : Nat.Primes) [Module (ZMod p) A] [Module (ZMod p) B] (onto : Surjective i) :
    ∃ f : B →+ A, RightInverse f i := by
  obtain ⟨f,hf⟩ := (i.toZModLinearMap p).exists_rightInverse_of_surjective
    (by rw [LinearMap.range_eq_top]; exact onto)
  exact ⟨f.toAddMonoidHom,fun x ↦ by
    simpa only [LinearMap.id_apply,LinearMap.toAddMonoidHom_coe,
      LinearMap.comp_apply,AddMonoidHom.coe_toZModLinearMap] using DFunLike.congr_fun hf x⟩

lemma Pale.right (h : Pale p A) (onto : Surjective i) :
    ∃ f : B →+ A, RightInverse f i := by
  let _ := AddCommGroup.zmodModule h.kills
  let _ := AddCommGroup.zmodModule (h.surj onto).kills
  exact pale_aux_right p onto

lemma Pale.duet [Finite A] (h : Pale p B) : Pale p (A →+ B) :=
  have := h.fin
  ⟨Finite.of_injective _ DFunLike.coe_injective,
    fun _ ↦ DFunLike.ext _ _ fun _ ↦ by rw [AddMonoidHom.nsmul_apply,h.kills]; rfl⟩

namespace Dance
def duet (r : Dance G A) (s : Dance G B) : Dance G (A →+ B) where
  act g :=
    { toFun := fun f ↦ (s g).comp (f.comp (r g⁻¹))
      map_zero' := DFunLike.ext _ _ fun _ ↦ map_zero (s g)
      map_add' := fun f k ↦ DFunLike.ext _ _ fun x ↦ map_add (s g) (f (r g⁻¹ x)) (k (r g⁻¹ x)) }
  one f := DFunLike.ext _ _ fun x ↦ by change s 1 (f (r _ x)) = _; simp
  mul g h f := DFunLike.ext _ _ fun x ↦ by
    change s _ (f (r _ x)) = _
    rw [s.mul,mul_inv_rev,r.mul]
    rfl

lemma duet_apply (g : G) (f : A →+ B) (x : A) :
    r.duet s g f x = s g (f (r g⁻¹ x)) := rfl

lemma duet_fix (g : G) (f : A →+ B) :
    r.duet s g f = f ↔ ∀ x, f (r g x) = s g (f x) :=
  ⟨fun e x ↦ by simpa only [duet_apply,inv_act] using DFunLike.congr_fun e.symm (r g x),
   fun e ↦ DFunLike.ext _ _ fun x ↦ by rw [duet_apply,← e,act_inv]⟩



abbrev still (r : Dance G A) := r.fixed ⊤

lemma still_mem {x : A} : x ∈ r.still ↔ ∀ g, r g x = x :=
  ⟨fun h g ↦ h g True.intro,fun h g _ ↦ h g⟩

lemma duet_still {f : A →+ B} :
    f ∈ (r.duet s).still ↔ r.Sync s f := by
  rw [still_mem]
  simp only [duet_fix]
  rfl

variable {L : Type} [AddCommGroup L]

lemma Sync.duet (u : r.Sync s i) (l : Dance G L) :
    (l.duet r).Sync (l.duet s) (AddMonoidHom.compHom i) :=
  fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ u ..

lemma Short.duet (e : Short r s t i j) (l : Dance G L) (h : Pale p B) :
    Short (l.duet r) (l.duet s) (l.duet t)
      (AddMonoidHom.compHom i) (AddMonoidHom.compHom j) := by
  refine ⟨e.left.duet _,e.right.duet _,?_,?_,fun f ↦ ⟨fun hf ↦ ?_,?_⟩⟩
  · exact fun f g eq ↦ DFunLike.ext _ _ fun x ↦ e.inj (DFunLike.congr_fun eq x)
  · obtain ⟨s,hs⟩ := h.right e.surj
    exact fun f ↦ ⟨s.comp f,DFunLike.ext _ _ fun _ ↦ hs _⟩
  · obtain ⟨s,hs⟩ := h.left e.inj
    refine ⟨s.comp f,DFunLike.ext _ _ fun x ↦ ?_⟩
    obtain ⟨a,ha⟩ := (e.exact (f x)).mp (DFunLike.congr_fun hf x)
    change i (s (f x)) = f x
    rw [← ha,hs]
  · rintro ⟨g,rfl⟩
    exact DFunLike.ext _ _ fun _ ↦ e.vanish _

end Dance

def Test.duet {L : Type} [AddCommGroup L] [Finite L]
    (T : Test p G) (l : Dance G L) : Test p G where
  val r := T.val (l.duet r)
  cost h e := T.cost h.duet (e.duet l h)

lemma Dance.Sync.fixed_iff (u : r.Sync s i) (mono : Injective i)
    (Q : Subgroup G) (a : A) :
    i a ∈ s.fixed Q ↔ a ∈ r.fixed Q :=
  ⟨fun h g hg ↦ mono ((u g a).trans (h g hg)),fun h ↦ u.map_fixed h⟩

variable [Finite G]

lemma Dance.Sync.reach_fixed (u : r.Sync s i) (Q : Subgroup G)
    (cop : Nat.Coprime (Nat.card Q) p) {b : B}
    (hb : b ∈ s.fixed Q) (zero : (p:ℕ) • b = 0)
    (pre : b ∈ i.range) :
    ∃ a ∈ r.fixed Q, i a = b := by
  change b ∈ (r.fixed Q).map i
  refine cop_mem cop ?_ (zero.symm ▸ zero_mem _ : (p:ℕ) • b ∈ _)
  obtain ⟨x,hx⟩ := pre
  exact ⟨_, r.sweep_fixed Q x, by rw [u.map_sweep,hx,s.sweep_card Q hb]⟩

lemma Dance.Sync.reach (u : r.Sync s i) (cop : Nat.Coprime (Nat.card G) p)
    (h : Pale p B) {b : B} (hb : b ∈ s.still) (pre : b ∈ i.range) :
    ∃ a ∈ r.still, i a = b :=
  u.reach_fixed ⊤ (by simpa using cop) hb (h.kills _) pre

def stillTest (cop : Nat.Coprime (Nat.card G) p) : Test p G where
  val r := logSize r.still
  cost h e :=
    have := h.fin
    logSize_sub_ses e (e.left.fixed_iff e.inj _) (fun _ hb ↦ e.right.map_fixed hb)
      (fun c hc ↦ e.right.reach cop (h.surj e.surj) hc (e.surj c))

lemma Dance.Sync.retract (u : r.Sync s i) (cop : Nat.Coprime (Nat.card G) p)
    (h : Pale p B) (mono : Injective i) :
    ∃ f : B →+ A, s.Sync r f ∧ LeftInverse f i := by
  let k : (B →+ A) →+ A →+ A :=
    { toFun := fun f ↦ f.comp i
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have v : (s.duet r).Sync (r.duet r) k := fun g f ↦ DFunLike.ext _ _ fun a ↦ by
    change r g (f (s g⁻¹ (i a))) = r g (f (i (r g⁻¹ a)))
    rw [u]
  obtain ⟨f,hf⟩ := h.left mono
  have := (h.inj mono).fin
  obtain ⟨f,h1,h2⟩ := v.reach cop (h.inj mono).duet (b := AddMonoidHom.id _)
    (duet_still.mpr (fun _ _ ↦ rfl)) ⟨f,DFunLike.ext _ _ (fun x ↦ hf x)⟩
  exact ⟨_,duet_still.mp h1,fun x ↦ DFunLike.congr_fun h2 x⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Pulse -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function
open scoped Matrix

variable {p : Nat.Primes} {G : Type} [Group G]

namespace Spy

def pr : Mat (ZMod p) →+ sl p where
  toFun x := ⟨(2:(ZMod p)) • x - x.trace • 1,(mem_sl _).mpr (by simp [mul_comm])⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    simp only [Matrix.trace_add,smul_add,add_smul,Submodule.coe_add]
    abel)

lemma pr_val (x : Mat (ZMod p)) :
    (pr x).val = (2:(ZMod p)) • x - x.trace • 1 := rfl

lemma pale_sl (p : Nat.Primes) : Pale p (sl p) :=
  ⟨inferInstance,fun x ↦ by rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]⟩

lemma card_sl (p : Nat.Primes) : Nat.card (sl p) = (p:ℕ)^3 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),finrank_sl,Nat.card_eq_fintype_card,ZMod.card]

def flash : sl p →+ sl p →+ (ZMod p) where
  toFun x :=
    { toFun := fun y ↦ (x.val * y.val).trace
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [mul_add] }
  map_zero' := DFunLike.ext _ _ fun _ ↦ by change ((0:sl p).val * _).trace = 0; simp
  map_add' x y := DFunLike.ext _ _ fun _ ↦ by simp [add_mul]

lemma flash_val (x y : sl p) : flash x y = (x.val * y.val).trace := rfl

lemma anti (x y : sl p) :
    x.val * y.val + y.val * x.val = flash x y • (1 : Mat (ZMod p)) := by
  have d (z : sl p) : z.val 1 1 = -z.val 0 0 :=
    eq_neg_of_add_eq_zero_right (by rw [← Matrix.trace_fin_two]; exact sl_trace z)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flash_val,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,d] <;> ring

lemma pr_sq (x : Mat (ZMod p)) :
    (pr x).val * (pr x).val = (x.trace^2 - 4*x.det) • (1 : Mat (ZMod p)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pr_val,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply] <;> ring

variable (S : Spy p G)

include S in
lemma pr_onto : Surjective (pr (p := p)) := by
  intro x
  exact ⟨(2:(ZMod p))⁻¹ • x.val, Subtype.ext (by
    rw [pr_val,Matrix.trace_smul,sl_trace,smul_zero,zero_smul,sub_zero,
      smul_smul,mul_inv_cancel₀ S.two,one_smul])⟩

include S in
lemma flash_inj : Injective (flash (p := p)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  have e : flash x (pr (Matrix.single j i 1)) = 0 := by rw [hx]; rfl
  rw [flash_val,pr_val,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,
      Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,sl_trace,smul_zero,sub_zero,
      Matrix.trace_mul_single,MulOpposite.op_one,one_smul] at e
  exact (smul_eq_zero.mp e).resolve_left S.two

def beat : Dance G (sl p) where
  act g := (dm (S.R g)).val • (slAdj p (S.R g)).toAddMonoidHom
  one x := by
    change (_:(ZMod p)) • slAdj p (S.R _) x = _
    rw [map_one,map_one,map_one,Units.val_one,one_smul]; rfl
  mul g h x := by
    change (_:(ZMod p)) • slAdj p (S.R _) x = (_:(ZMod p)) • slAdj p (S.R g) ((_:(ZMod p)) • slAdj p (S.R h) x)
    rw [map_mul,map_mul,map_mul,map_smul,smul_smul,Units.val_mul]; rfl

lemma beat_do (g : G) (x : sl p) :
    S.beat g x = (dm (S.R g)).val • slAdj p (S.R g) x := rfl

lemma flash_map (g : G) (x y : sl p) :
    flash (slAdj p (S.R g) x) (S.beat g y) = (dm (S.R g)).val * flash x y := by
  rw [beat_do,flash_val,flash_val,Submodule.coe_smul_of_tower,mul_smul_comm,Matrix.trace_smul]
  simp [slAdj_val,mul_assoc,Matrix.trace_mul_comm (S.R g).val]

lemma beat_mul {g : G} (d : dm (S.R g) = 1) (x : sl p) :
    (S.beat g x).val * (S.R g).val = (S.R g).val * x.val := by
  rw [beat_do,d,Units.val_one,one_smul,slAdj_val]
  simp [mul_assoc]

lemma beat_pr {g : G} (d : dm (S.R g) = 1) (x : Mat (ZMod p)) :
    S.beat g (pr x) =
      pr ((S.R g).val * x * ((S.R g)⁻¹).val) := by
  rw [beat_do,d,Units.val_one,one_smul]
  apply Subtype.ext
  rw [slAdj_val,pr_val,pr_val,Matrix.trace_units_conj,mul_sub,sub_mul]
  simp

lemma pr_fixed {g : G} (d : dm (S.R g) = 1) :
    S.beat g (pr (S.R g).val) = pr (S.R g).val := by
  simp [S.beat_pr d,mul_assoc]

lemma coin {A : Type} [AddCommGroup A] (f : sl p →+ A)
    (h : ∀ g x, f (S.beat g x) = f x) (x : sl p) :
    f x = 0 := by
  have swap (a b : Mat (ZMod p)) : f (pr (a*b)) = f (pr (b*a)) := by
    refine S.reach (fun y ↦ f (pr (y*b)) = f (pr (b*y))) (by rw [zero_mul,mul_zero])
      (fun y z hx hz ↦ by rw [add_mul,mul_add,map_add,map_add,map_add,map_add,hx,hz])
      (fun g d ↦ ?_) a
    rw [← h g (pr (b*(S.R g).val)),beat_pr S d]
    simp [mul_assoc]
  let half := (2:(ZMod p))⁻¹
  have xx : x = pr ((half • x).val) := Subtype.ext (by
    rw [pr_val,sl_trace,zero_smul,sub_zero,Submodule.coe_smul_of_tower,
      smul_smul,show (2:(ZMod p))*half = 1 from mul_inv_cancel₀ S.two,one_smul])
  rw [xx]
  generalize half • x = y
  let top : Mat (ZMod p) := !![1,0;0,0]
  let rt : Mat (ZMod p) := !![0,1;0,0]
  let D : Mat (ZMod p) := !![0,0;y.val 0 0,0]
  let e : Mat (ZMod p) := !![0,y.val 0 1;-y.val 1 0,0]
  have rel : y.val = (top*e-e*top)+(rt*D-D*rt) := by
    have m := sl_trace y
    rw [Matrix.trace_fin_two,add_comm,← eq_neg_iff_add_eq_zero] at m
    ext i j; fin_cases i <;> fin_cases j <;> simp [top,rt,D,e,m]
  rw [rel,map_add,map_add,map_sub,map_sub,map_sub,map_sub,swap top,swap rt,
    sub_self,sub_self,add_zero]

lemma string {g : G} (d : dm (S.R g) = 1) (x : sl p) (hx : S.beat g x = x) :
    (2*((S.R g).val.trace^2-4)) • x = flash (pr (S.R g).val) x • pr (S.R g).val := by
  let b := pr (S.R g).val
  have eg := S.beat_mul d x
  rw [hx] at eg
  have c : x.val * b.val = b.val * x.val := by
    rw [show b = pr (S.R g).val from rfl,pr_val]
    simp [mul_sub,sub_mul,eg]
  have e := congrArg (b.val * ·) (anti b x)
  have sq : b.val * b.val = ((S.R g).val.trace^2-4) • (1 : Mat (ZMod p)) := by
    rw [pr_sq,← dm_val,d,Units.val_one,mul_one]
  rw [c,mul_add,← mul_assoc,sq,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one] at e
  exact Subtype.ext (by rw [Submodule.coe_smul_of_tower,mul_smul,two_smul (ZMod p)]; exact e)

lemma detects {g : G} (cop : Nat.Coprime (orderOf g) p) [Finite G]
    (f : sl p →+ (ZMod p)) (fix : ∀ x, f (S.beat g x) = f x)
    (nil : ∀ x, S.beat g x = x → f x = 0) : f = 0 := by
  let H : Subgroup G :=
    { carrier := {a | ∀ x, f (S.beat a x) = f x}
      one_mem' := fun x ↦ by rw [Dance.one]
      mul_mem' := fun {a b} ha hb x ↦ by rw [Dance.mul,ha,hb]
      inv_mem' := fun {a} ha x ↦ by rw [← ha (S.beat _ x),Dance.act_inv] }
  let Q := Subgroup.zpowers g
  have le : Q ≤ H := Subgroup.zpowers_le.mpr fix
  apply DFunLike.ext
  intro x
  let _ := Fintype.ofFinite Q
  have e := nil (S.beat.sweep Q x) (S.beat.sweep_fixed Q x _ (Subgroup.mem_zpowers _))
  rw [Dance.sweep_apply,map_sum,Finset.sum_congr rfl (fun a _ ↦ le a.2 x),
    Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_zpowers,
    nsmul_eq_mul] at e
  have nz : (orderOf g : (ZMod p)) ≠ 0 :=
    fun z ↦ p.2.coprime_iff_not_dvd.mp cop.symm ((ZMod.natCast_eq_zero_iff ..).mp z)
  exact (mul_eq_zero.mp e).resolve_left nz

lemma dim_probe {g : G} (d : dm (S.R g) = 1)
    (cop : Nat.Coprime (orderOf g) p) [Finite G]
    (reg : (S.R g).val.trace^2 ≠ 4)
    (f : sl p →+ (ZMod p)) (fix : ∀ x, f (S.beat g x) = f x)
    (nil : f (pr (S.R g).val) = 0) : f = 0 := by
  refine S.detects cop f fix (fun x hx ↦ ?_)
  have e := congrArg f (S.string d x hx)
  rw [ZMod.map_smul f (_ : (ZMod p)),ZMod.map_smul f (_ : (ZMod p)),nil,smul_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (mul_ne_zero S.two (sub_ne_zero.mpr reg))

lemma repeated {g : G} (d : dm (S.R g) = 1)
    (cop : Nat.Coprime (orderOf g) p) [Finite G]
    (bad : (S.R g).val.trace^2 = 4) : pr (S.R g).val = 0 := by
  by_contra ne
  refine ne (S.flash_inj ?_)
  rw [map_zero]
  apply S.detects cop
  · intro x
    have e := S.flash_map g (pr (S.R g).val) x
    have p := S.pr_fixed d
    rw [beat_do,d,Units.val_one,one_smul] at p
    rwa [p,d,Units.val_one,one_mul] at e
  · intro x hx
    have e := S.string d x hx
    rw [bad,sub_self,mul_zero,zero_smul] at e
    exact (smul_eq_zero.mp e.symm).resolve_right ne

def hi (p : Nat.Primes) : sl p := ⟨!![0,1;0,0],(mem_sl _).mpr (by simp [Matrix.trace_fin_two])⟩
def lo (p : Nat.Primes) : sl p := ⟨!![0,0;1,0],(mem_sl _).mpr (by simp [Matrix.trace_fin_two])⟩

lemma days_probe {g : G} (day : (S.R g).val = !![1,0;0,-1])
    (f : sl p →+ (ZMod p)) (fix : ∀ x, f (S.beat g x) = f x)
    (hh : f (hi p) = 0) (hl : f (lo p) = 0) : f = 0 := by
  have iv : (S.R g)⁻¹ = S.R g :=
    inv_eq_of_mul_eq_one_left (Units.ext (by simp [day,Matrix.one_fin_two]))
  apply DFunLike.ext
  intro x
  have rel : x + S.beat g x =
      (2*x.val 0 1) • hi p + (2*x.val 1 0) • lo p := by
    apply Subtype.ext
    rw [beat_do]
    ext i j
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, slAdj_val,
      Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [hi,lo,dm_val,day,iv,Matrix.det_fin_two,two_mul]
  have e := congrArg f rel
  rw [map_add,fix,← two_mul,map_add,ZMod.map_smul f (_ : (ZMod p)),
    ZMod.map_smul f (_ : (ZMod p)),hh,hl,smul_zero,smul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left S.two
end Spy
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Airy -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

lemma Pale.pi (h : Pale p B) (X : Type) [Finite X] : Pale p (X → B) :=
  have := h.fin
  ⟨inferInstance, fun _ ↦ funext fun _ ↦ h.kills _⟩

namespace Dance

lemma Sync.mono (u : r.Sync s i) (ord : Nat.card G = p) (h : Pale p A)
    (det : ∀ x ∈ r.still, i x = 0 → x = 0) : Injective i := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have cp : (p:ℕ).Coprime (Nat.card i.ker) := by
    rw [p.2.coprime_iff_not_dvd]
    intro dvd
    have := h.fin
    let _ : MulAction G i.ker :=
      { smul := fun g ↦ u.ker g
        one_smul := u.ker.one
        mul_smul := u.ker.mul }
    have pg := IsPGroup.of_card (p := p) (n := 1) (by rw [ord,pow_one])
    obtain ⟨x,hx,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      i.ker dvd (a := 0) (fun g ↦ map_zero (u.ker g))
    have fx : x.val ∈ r.still := fun g _ ↦ congrArg Subtype.val (hx g)
    exact ne (Subtype.ext (det _ fx x.2).symm)
  have d := addOrderOf_dvd_natCard (⟨a,ha⟩ : i.ker)
  suffices e : (⟨a,ha⟩ : i.ker) = 0 from congrArg Subtype.val e
  rw [← AddMonoid.addOrderOf_eq_one_iff]
  apply Nat.eq_one_of_dvd_one
  rw [← cp.gcd_eq_one]
  exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero ((h.sub i.ker).kills _)) d

variable [Finite G]
variable {Q : Subgroup G}


def Airy (r : Dance G A) (Q : Subgroup G) := r.fixed Q ≤ (r.sweep Q).range

def breeze (r : Dance G A) (Q : Subgroup G) (f : A →+ B) : A →+ Q → B where
  toFun x g := f (r g x)
  map_zero' := funext fun _ ↦ by rw [map_zero,map_zero]; rfl
  map_add' := fun _ _ ↦ funext fun _ ↦ by rw [map_add,map_add]; rfl

omit [Finite G] in
lemma breeze_apply (x : A) (g : Q) (f : A →+ B) :
    breeze r Q f x g = f (r g x) := rfl

lemma Airy.bij (e : r.Airy Q) (ord : Nat.card Q = p)
    (h : Pale p A) {f : A →+ r.fixed Q}
    (inv : LeftInverse f (r.fixed Q).subtype) :
    Bijective (breeze r Q f) := by
  let _ := Fintype.ofFinite Q
  have := h.fin
  let move : Move Q Q := ⟨fun g x ↦ x * g⁻¹,by simp,by simp [mul_assoc]⟩
  let act := move.row (r.fixed Q)
  have app (g x : Q) y : act g y x = y (x*g) := by
    change y (_ * g⁻¹⁻¹) = _
    rw [inv_inv]
  let a := r.pre Q.subtype
  have u : a.Sync act (breeze r Q f) := fun g x ↦ funext fun k ↦ by
    rw [app,breeze_apply,breeze_apply,Q.coe_mul,r.mul]; rfl
  refine (u.mono ord h ?_).bijective_of_nat_card_le ?_
  · intro x hx hz
    let y : r.fixed Q := ⟨x,fun g hg ↦ still_mem.mp hx ⟨g,hg⟩⟩
    have : y = 0 := by
      rw [← inv y]
      have h1 := congrFun hz 1
      rw [breeze_apply,Q.coe_one,Dance.one] at h1
      exact h1
    exact congrArg Subtype.val this
  let sw := (r.sweep Q).codRestrict _ (r.sweep_fixed Q)
  obtain ⟨s,hs⟩ := h.right (i := sw) (by
    intro x; obtain ⟨a,ha⟩ := e x.2
    exact ⟨a,Subtype.ext ha⟩)
  let j : (Q → r.fixed Q) →+ A :=
    { toFun := fun y ↦ ∑ g : Q, r g (s (y g⁻¹))
      map_zero' := by simp
      map_add' := by simp [Finset.sum_add_distrib] }
  have v : act.Sync a j := fun g y ↦ by
    change ∑ k : Q, r k (s (act g y k⁻¹)) = r g (∑ k : Q, r k (s (y k⁻¹)))
    rw [map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun k ↦ ?_)).symm
    rw [Equiv.coe_mulLeft, app,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,Q.coe_mul,r.mul]
  refine Nat.card_le_card_of_injective _ (v.mono ord ((h.sub _).pi _) ?_)
  intro y hy hz
  have const (k : Q) : y k = y 1 := by
    have eq := congrFun (still_mem.mp hy k) 1
    rwa [app,one_mul] at eq
  have : j y = r.sweep Q (s (y 1)) := by
    rw [sweep_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun x ↦ r k.val (s x)) (const _)
  funext k
  rw [const k,← hs (y 1)]
  exact Subtype.ext (this.symm.trans hz)

lemma Airy.contract (e : r.Airy Q) (ord : Nat.card Q = p) (h : Pale p A) [Fintype Q] :
    ∃ m : A →+ A, ∀ x, ∑ g : Q, r g (m (r (g.val)⁻¹ x)) = x := by
  obtain ⟨f,hf⟩ := h.left (r.fixed Q).subtype_injective
  let b := r.breeze Q f
  have bij := e.bij ord h hf
  obtain ⟨s,hs⟩ := h.right bij.surjective
  let k : A →+ Q → r.fixed Q :=
    { toFun := fun x g ↦ if g = 1 then f x else 0
      map_zero' := by ext; simp
      map_add' := fun x y ↦ funext fun g ↦ by rw [map_add,Pi.add_apply]; split <;> simp }
  refine ⟨s.comp k,fun x ↦ bij.injective (funext fun j ↦ ?_)⟩
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single j⁻¹]
  · rw [breeze_apply,breeze_apply,← r.mul,Q.coe_inv,mul_inv_cancel,Dance.one,
      AddMonoidHom.comp_apply,inv_inv]
    have eq := congrFun (hs (k (r j x))) 1
    rw [breeze_apply,Q.coe_one,Dance.one] at eq
    exact eq.trans (ite_eq_left rfl)
  · intro g _ ne
    rw [breeze_apply,← r.mul,← Q.coe_mul,AddMonoidHom.comp_apply]
    exact (congrFun (hs _) (j*g)).trans (ite_eq_right (mt mul_eq_one_iff_eq_inv'.mp ne))
  · simp

lemma Airy.duet_left (e : r.Airy Q) (ord : Nat.card Q = p) (h : Pale p A) (s : Dance G B) :
    (r.duet s).Airy Q := by
  let _ := Fintype.ofFinite Q
  obtain ⟨m,hm⟩ := e.contract ord h
  intro f hf
  refine ⟨f.comp m,DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [sweep_apply,AddMonoidHom.finsetSum_apply]
  calc
    _ = f (∑ g : Q, r g (m (r (g.val)⁻¹ x))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ ((duet_fix _ _).mp (hf _ g.2) _).symm
    _ = _ := by rw [hm]

lemma Airy.duet_right (e : s.Airy Q) (ord : Nat.card Q = p) (h : Pale p B) (r : Dance G A) :
    (r.duet s).Airy Q := by
  let _ := Fintype.ofFinite Q
  obtain ⟨m,hm⟩ := e.contract ord h
  intro f hf
  refine ⟨m.comp f,DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [sweep_apply,AddMonoidHom.finsetSum_apply]
  refine Eq.trans ?_ (hm (f x))
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [duet_apply,AddMonoidHom.comp_apply,(duet_fix _ _).mp (hf _ (Q.inv_mem g.2))]

lemma Airy.pull (e : s.Airy Q) (u : r.Sync s i) (bij : Bijective i) :
    r.Airy Q := by
  intro a ha
  obtain ⟨x,hx⟩ := e (u.map_fixed ha)
  obtain ⟨y,rfl⟩ := bij.surjective x
  exact ⟨y,bij.injective ((u.map_sweep Q y).trans hx)⟩

lemma Airy.push (e : r.Airy Q) (u : r.Sync s i) (bij : Bijective i) :
    s.Airy Q := by
  intro b hb
  obtain ⟨a,rfl⟩ := bij.surjective b
  obtain ⟨x,hx⟩ := e ((u.fixed_iff bij.injective Q _).mp hb)
  exact ⟨i x,by rw [← u.map_sweep,hx]⟩

lemma Airy.prod (e : r.Airy Q) (f : s.Airy Q) : (r.prod s).Airy Q := by
  rintro ⟨a,b⟩ h
  have ha : a ∈ r.fixed Q := fun k hk ↦ congrArg Prod.fst (h k hk)
  have hb : b ∈ s.fixed Q := fun k hk ↦ congrArg Prod.snd (h k hk)
  obtain ⟨x,hx⟩ := e ha
  obtain ⟨y,hy⟩ := f hb
  exact ⟨(x,y), by rw [product_sweep]; exact Prod.ext hx hy⟩

lemma airy_row {X : Type} (m : Move G X) (h : ∀ x, m.Free Q x) :
    (m.row A).Airy Q :=
  fun x hx ↦ ⟨_,m.sweep_slice Q x ((m.row_fixed Q x).mp hx) (fun x _ ↦ h x)⟩
end Dance
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Shutter -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}


structure Eye (p : Nat.Primes) (G : Type) [Group G] where
  z : G
  central : ∀ g, Commute z g
  order : z ^ 4 = 1
  cop : Nat.Coprime 4 p

namespace Eye
variable (e : Eye p G)

def lit (r : Dance G A) := r.fixed (Subgroup.zpowers e.z)

lemma mem_lit (x : A) : x ∈ e.lit r ↔ r e.z x = x := by
  rw [lit,fixed_powers,AddMonoidHom.mem_ker,delta_apply,sub_eq_zero]

lemma lit_stable (r : Dance G A) : r.Stable (e.lit r) :=
  fun g x hx ↦ (e.mem_lit _).mpr (by rw [r.commute (e.central g),(e.mem_lit x).mp hx])

def light (r : Dance G A) : Dance G (e.lit r) := r.sub (e.lit_stable r)

lemma bright (x : e.lit r) : e.light r e.z x = x :=
  Subtype.ext ((e.mem_lit _).mp x.2)

lemma light_size (r : Dance G A) :
    logSize (e.light r).still = logSize r.still := by
  let f : (e.light r).still → r.still := fun x ↦ ⟨x.val.val,
    fun g h ↦ congrArg (e.lit r).subtype (x.2 g h)⟩
  have bij : Bijective f :=
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg r.still.subtype h)),
      fun x ↦ ⟨⟨⟨x.val,fun g _ ↦ still_mem.mp x.2 g⟩,fun g h ↦ Subtype.ext (x.2 g h)⟩,rfl⟩⟩
  rw [logSize,logSize,Nat.card_congr (.ofBijective _ bij)]

lemma lit_cop : Nat.Coprime (Nat.card (Subgroup.zpowers e.z)) p := by
  rw [Nat.card_zpowers]
  exact e.cop.of_dvd_left (orderOf_dvd_of_pow_eq_one e.order)

def litMap (u : r.Sync s i) : e.lit r →+ e.lit s :=
  (i.comp (e.lit r).subtype).codRestrict _ (fun x ↦ u.map_fixed x.2)

lemma light_map (u : r.Sync s i) :
    (e.light r).Sync (e.light s) (e.litMap u) :=
  fun _ _ ↦ Subtype.ext (u ..)

lemma light_cost [Finite G] (h : Short r s t i j) (pale : Pale p C) :
    Short (e.light r) (e.light s) (e.light t) (e.litMap h.left) (e.litMap h.right) where
  left := e.light_map _
  right := e.light_map _
  inj _ _ eq := Subtype.ext (h.inj (congrArg (e.lit s).subtype eq))
  surj x := by
    obtain ⟨b,hb,y⟩ := h.right.reach_fixed _ e.lit_cop x.2 (pale.kills _) (h.surj _)
    exact ⟨⟨_,hb⟩,Subtype.ext y⟩
  exact b :=
    ⟨fun eq ↦ by
      obtain ⟨x,hx⟩ := (h.exact _).mp (congrArg (e.lit t).subtype eq)
      exact ⟨⟨_,(h.left.fixed_iff h.inj _ _).mp (hx.symm ▸ b.2)⟩,Subtype.ext hx⟩,
      by rintro ⟨a,rfl⟩; exact Subtype.ext (h.vanish _)⟩

lemma light_airy [Finite G] {Q : Subgroup G}
    (pale : Pale p A) (h : r.Airy Q) : (e.light r).Airy Q := by
  let U := Subgroup.zpowers e.z
  intro x hx
  have v : x.val ∈ r.fixed Q := (r.sync_sub (e.lit_stable r)).map_fixed hx
  obtain ⟨a,ha⟩ := h v
  refine Dance.cop_mem e.lit_cop ?_ ?_
  · refine ⟨⟨_,r.sweep_fixed U a⟩,Subtype.ext ?_⟩
    change (e.lit r).subtype ((r.sub (e.lit_stable r)).sweep Q _) = _ • x.val
    rw [(r.sync_sub _).map_sweep]
    have cx : (r.sweep Q) (r.sweep U a) = r.sweep U (r.sweep Q a) := by
      let _ := Fintype.ofFinite U
      rw [r.sweep_apply U,r.sweep_apply U,map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ (r.central_sweep Q (z := g.val) ?_ a).symm
      intro k _
      obtain ⟨i,hi⟩ := g.2
      exact hi ▸ (e.central k).zpow_left i
    exact cx.trans (ha.symm ▸ r.sweep_card U x.2)
  · rw [(pale.sub _).kills]
    exact zero_mem _

def dusk (r : Dance G A) : AddSubgroup A := (r e.z + AddMonoidHom.id _).ker

lemma dusk_mem (x : A) : x ∈ e.dusk r ↔ r e.z x = -x := eq_neg_iff_add_eq_zero.symm

lemma dusk_map (u : r.Sync s i) {x : A} (h : x ∈ e.dusk r) :
    i x ∈ e.dusk s := by
  rw [dusk_mem,← u,(e.dusk_mem _).mp h,map_neg]

lemma dusk_stable (r : Dance G A) : r.Stable (e.dusk r) :=
  fun g x hx ↦ (e.dusk_mem _).mpr (by
    rw [r.commute (e.central g),(e.dusk_mem _).mp hx,map_neg])

def shadow (r : Dance G A) : Dance G (e.dusk r) := r.sub (e.dusk_stable r)

def blot (r : Dance G A) : A →+ A :=
  (r e.z).comp (r e.z) + AddMonoidHom.id _ -
    (r e.z).comp ((r e.z).comp (r e.z) + AddMonoidHom.id _)

lemma blot_apply (x : A) :
    e.blot r x = (r e.z (r e.z x) + x) - r e.z (r e.z (r e.z x) + x) := rfl

lemma blot_dusk (x : A) : e.blot r x ∈ e.dusk r := by
  have q : r e.z (r e.z (r e.z (r e.z x))) = x := by
    rw [← r.mul,← r.mul,← r.mul,show e.z * e.z * e.z * e.z = e.z ^ 4 by simp [pow_succ], e.order]
    exact r.one _
  rw [dusk_mem,blot_apply,map_sub,map_add,map_add,q]
  abel

lemma blot_map (u : r.Sync s i) (x : A) :
    i (e.blot r x) = e.blot s (i x) := by
  rw [blot_apply,blot_apply,map_sub,u,map_add,u,u]

lemma blot_sync (r : Dance G A) : r.Sync r (e.blot r) := fun g x ↦ by
  simp only [blot_apply,map_sub,map_add,r.commute (e.central g)]

lemma blot_eq {x : A} (h : x ∈ e.dusk r) :
    e.blot r x = (4:ℕ) • x := by
  rw [blot_apply,(e.dusk_mem _).mp h,map_neg,(e.dusk_mem _).mp h,neg_neg,
      map_add,(e.dusk_mem _).mp h]
  abel

variable [Finite G] {Q : Subgroup G}

def Lucid (e : Eye p G) (r : Dance G A) (Q : Subgroup G) :=
  ∀ x ∈ r.fixed Q, e.blot r x ∈ (r.sweep Q).range

lemma Lucid.of_airy (e : Eye p G) (h : r.Airy Q) : e.Lucid r Q :=
  fun _ hx ↦ h ((e.blot_sync r).map_fixed hx)

lemma Lucid.shadow_airy {e : Eye p G} (l : e.Lucid r Q)
    (h : Pale p A) : (e.shadow r).Airy Q := by
  intro x hx
  have v : (e.shadow r).Sync r (e.dusk r).subtype := r.sync_sub _
  obtain ⟨a,ha⟩ := l _ (v.map_fixed hx)
  refine Dance.cop_mem (e.cop.mul_left e.cop) ?_ ?_
  · refine ⟨⟨_,e.blot_dusk a⟩,(e.dusk r).subtype_injective ?_⟩
    rw [v.map_sweep,map_nsmul]
    change (r.sweep Q) (e.blot r a) = _
    rw [← (e.blot_sync r).map_sweep,ha,e.blot_eq (e.blot_dusk _)]
    change _ • (e.blot r x.val) = _
    rw [e.blot_eq x.2,mul_smul]; rfl
  · rw [(h.sub _).kills]; exact zero_mem _

lemma Lucid.duet {e : Eye p G} (neg : ∀ x, r e.z x = -x)
    (l : e.Lucid s Q) (ord : Nat.card Q = p) (h : Pale p B) :
    (e.light (r.duet s)).Airy Q := by
  have v : (e.shadow s).Sync s (e.dusk s).subtype := s.sync_sub _
  let k := AddMonoidHom.compHom (M := A) (e.dusk s).subtype
  have wk : (r.duet (e.shadow s)).Sync (r.duet s) k := v.duet r
  have image (f) : k f ∈ e.lit (r.duet s) := by
    rw [mem_lit,duet_fix]
    intro x
    rw [neg,map_neg]
    exact ((e.dusk_mem _).mp (f x).2).symm
  have u : (r.duet (e.shadow s)).Sync (e.light (r.duet s)) (k.codRestrict _ image) :=
    fun g f ↦ Subtype.ext (wk g f)
  refine ((l.shadow_airy h).duet_right ord (h.sub _) r).push u ⟨?_,?_⟩
  · intro f g eq
    exact DFunLike.ext _ _ fun x ↦ Subtype.ext
      (DFunLike.congr_fun (show k f = k g from congrArg Subtype.val eq) x)
  · rintro ⟨f,hf⟩
    rw [mem_lit,duet_fix] at hf
    refine ⟨f.codRestrict _ (fun x ↦ ?_),rfl⟩
    rw [dusk_mem,← hf,neg,map_neg]

def Vivid (e : Eye p G) (r : Dance G A) (Q : Subgroup G) (g : G) :=
  ∀ x, r.sweep Q x = 0 → e.blot r x ∈ (r.delta g).range

lemma vivid (g : G)
    (neg : ∀ x, r.sweep Q x = 0 → r e.z x - x ∈ (r.delta g).range) :
    e.Vivid r Q g := by
  intro x hx
  rw [blot_apply]
  rw [← neg_sub]
  apply neg_mem
  apply neg
  rw [map_add,hx,← r.central_sweep Q (fun k _ ↦ e.central k),
    ← r.central_sweep Q (fun k _ ↦ e.central k),hx,map_zero,map_zero,add_zero]

lemma Vivid.lucid [Finite A] {e : Eye p G} {g : G}
    (v : e.Vivid r Q g) (gen : Subgroup.zpowers g = Q) (ord : Nat.card Q = p) :
    e.Lucid r Q :=
  r.transfer Q gen (e.blot_sync r) (fun _ ↦ e.blot_eq (e.blot_dusk _)) (ord ▸ e.cop) v

lemma Lucid.short {e : Eye p G} (l : e.Lucid r Q)
    (ses : Short r s t i j) (h : t.Airy Q) : e.Lucid s Q := by
  intro x hx
  obtain ⟨c,hc⟩ := h (ses.right.map_fixed hx)
  obtain ⟨y,rfl⟩ := ses.surj c
  obtain ⟨a,ha⟩ := (ses.exact (x - s.sweep Q y)).mp
    (by rw [map_sub,ses.right.map_sweep,hc,sub_self])
  obtain ⟨b,hb⟩ := l a ((ses.left.fixed_iff ses.inj _ _).mp
    (ha.symm ▸ sub_mem hx (s.sweep_fixed Q y)))
  exact ⟨i b + e.blot s y,by
    rw [map_add,← ses.left.map_sweep,hb,e.blot_map ses.left,ha,
      map_sub,(e.blot_sync s).map_sweep,sub_add_cancel]⟩

lemma Lucid.kernel {e : Eye p G} (l : e.Lucid r Q)
    (u : r.Sync s i)
    {g : G} (hg : g ∈ Q) (v : e.Vivid s Q g)
    (h : Pale p i.ker) (off : ∀ x, e.blot u.cok x = 0) :
    e.Lucid u.ker Q := by
  intro x hx
  obtain ⟨y,hy⟩ := l _ (u.in_ker.map_fixed hx)
  obtain ⟨a,ha⟩ := v (i y) (by
    rw [← u.map_sweep,hy,e.blot_map u,
      show i (i.ker.subtype x) = 0 from x.2,map_zero])
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff (N := i.range) (e.blot s a)).mp
    ((e.blot_map u.out _).trans (off _))
  have hk : e.blot r (e.blot r y) - r.delta g b ∈ i.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,e.blot_map u,e.blot_map u,
      delta_apply,map_sub,u,hb,← ha,delta_apply,map_sub,(e.blot_sync s),sub_self]
  refine Dance.cop_mem (e.cop.mul_left e.cop) ?_ (by rw [h.kills]; exact zero_mem _)
  refine ⟨⟨_,hk⟩, i.ker.subtype_injective ?_⟩
  rw [u.in_ker.map_sweep,map_nsmul,e.blot_map u.in_ker]
  change r.sweep Q (_ - r.delta g b) = _
  rw [map_sub,delta_apply,map_sub,r.sweep_act Q hg,sub_self,sub_zero,
    ← (e.blot_sync r).map_sweep,← (e.blot_sync r).map_sweep,hy,
    e.blot_eq (e.blot_dusk _),e.blot_eq (e.blot_dusk _),mul_smul]
end Eye
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Fan -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

def fanStep {Q : Subgroup G} (w : G) : Option Q → G
  | none => 1
  | some q => q.val * w

structure Fan (p : Nat.Primes) (G : Type) [Group G] where
  eye : Eye p G
  Q : Subgroup G
  ord : Nat.card Q = p
  t : (ZMod p)ˣ →* G
  norm (u : (ZMod p)ˣ) (q) : q ∈ Q → (t u)⁻¹ * q * t u ∈ Q
  q : Q
  ne : q.val ≠ 1
  orbit (g) : g ∈ Q → g ≠ 1 → ∃! u, (t u)⁻¹ * q.val * t u = g
  B : Subgroup G
  tq : Q ≤ B
  tt (u) : t u ∈ B
  gen (H : Subgroup G) : Q ≤ H → (∀ u, t u ∈ H) → eye.z ∈ H → B ≤ H
  w : G
  cell (g : G) : ∃! j : Option Q, (fanStep w j)⁻¹ * g ∈ B

namespace Fan
variable (F : Fan p G)

abbrev tor (r : Dance G A) := r.pre F.t

def Sun (r : Dance G A) := ∀ x, r F.eye.z x = x

lemma light_sun (r : Dance G A) : F.Sun (F.eye.light r) := F.eye.bright

lemma in_B {x : A} (hs : F.Sun r) (hq : x ∈ r.fixed F.Q)
    (ht : x ∈ (F.tor r).still) : x ∈ r.fixed F.B :=
  fun _ h ↦ F.gen (r.stab x) (fun _ h ↦ hq _ h) (still_mem.mp ht) (hs x) h

lemma to_tor (r : Dance G A) : r.fixed F.B ≤ (F.tor r).still :=
  fun _ h u _ ↦ h _ (F.tt u)

lemma stable (r : Dance G A) : (F.tor r).Stable (r.fixed F.Q) := by
  intro u x hx g hg
  have e := congrArg (r (F.t u)) (hx _ (F.norm u g hg))
  rwa [r.mul, r.mul, r.act_inv] at e

lemma tor_cop (p : Nat.Primes) : Nat.Coprime (Nat.card (ZMod p)ˣ) p := by
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  exact ((p.2.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt p.2.one_lt)
    (Nat.sub_lt p.2.pos Nat.one_pos))).symm

variable [Finite G]

lemma borel (hs : F.Sun r) (h : Pale p A) (a : r.Airy F.Q) :
    logSize (r.fixed F.B) = logSize (F.tor r).still - logSize A / p := by
  have := h.fin
  obtain ⟨f,v,hf⟩ := ((F.tor r).sync_sub (F.stable r)).retract
    (tor_cop p) h (r.fixed _).subtype_injective
  have bij := a.bij F.ord h hf
  let b := r.breeze F.Q f
  let d := f.comp (r.delta F.q)
  let c (u) : F.Q := ⟨_,F.norm u _ F.q.2⟩
  let r' := (F.tor r).sub (F.stable r)
  have eq (x) (u) :
      d ((F.tor r) u x) = r' u (b x (c u) - f x) := by
    rw [map_sub]
    change f (r F.q (r (F.t u) x) - (F.tor r) u x) =
      ((F.tor r).sub (F.stable r)) u (f (r _ x)) -
      ((F.tor r).sub (F.stable r)) u (f x)
    rw [← v,← v,map_sub]
    change _ = f (r _ (r (_ * _ * _) x)) - _
    rw [r.mul, r.mul, r.act_inv]
  have size : logSize A / p = logSize (r.fixed F.Q) := by
    rw [logSize,logSize,Nat.card_congr (.ofBijective _ bij),Nat.card_fun,F.ord,
      Nat.cast_pow,Real.log_pow,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast p.2.ne_zero)]
  rw [size,eq_sub_iff_add_eq]
  refine (logSize_ses (i := AddSubgroup.inclusion (F.to_tor r))
    (j := d.comp ((F.tor r).still.subtype)) (fun _ _ h ↦ ?_) ?_ ?_).symm
  · exact Subtype.ext (congrArg (F.tor r).still.subtype h)
  · intro y
    obtain ⟨x,hx⟩ := bij.surjective (fun g ↦ if g = F.q then y else 0)
    change b x = _ at hx
    have hfx : f x = 0 := by
      have be : b x 1 = 0 := by
        rw [hx]
        exact ite_eq_right (fun h ↦ F.ne (congrArg Subtype.val h.symm))
      rwa [breeze_apply,F.Q.coe_one,r.one] at be
    let _ := Fintype.ofFinite (⊤ : Subgroup (ZMod p)ˣ)
    refine ⟨⟨_,(F.tor r).sweep_fixed ⊤ x⟩,?_⟩
    change d ((F.tor r).sweep _ x) = y
    rw [sweep_apply,map_sum,Finset.sum_eq_single 1]
    · have c1 : c 1 = F.q := Subtype.ext (by simp [c])
      rw [eq,hfx,sub_zero,hx]
      simp [c1]
    · intro u _ ne
      have cu : c u ≠ F.q := fun eq ↦ ne (Subtype.ext
        ((F.orbit _ F.q.2 F.ne).unique (congrArg Subtype.val eq) (by simp)))
      rw [eq,hfx,sub_zero,hx]
      simp only [ite_eq_right cu,map_zero]
    · simp
  · rintro ⟨x,hx⟩
    constructor
    · intro (hz : d x = 0)
      have ex : x = (f x).val := by
        apply bij.injective
        funext g
        rw [breeze_apply (f x).val,(f x).2 _ g.2]
        change b x g = f ((r.fixed F.Q).subtype (f x))
        rw [hf]
        by_cases hg : g.val = 1
        · rw [breeze_apply,hg,r.one]
        obtain ⟨u,hu⟩ := (F.orbit _ g.2 hg).exists
        have eu := eq x u
        rw [still_mem.mp hx,hz,show c u = g from Subtype.ext hu] at eu
        exact sub_eq_zero.mp (r'.injective u (eu.symm.trans (map_zero _).symm))
      have hq : x ∈ r.fixed F.Q := by rw [ex]; exact (f x).2
      exact ⟨⟨_,F.in_B hs hq hx⟩,rfl⟩
    · rintro ⟨y,hy⟩
      rw [← hy]
      change f (r F.q y.val - y.val) = 0
      rw [y.2 _ (F.tq F.q.2),sub_self,map_zero]

def roll (r : Dance G A) : A →+ A :=
  AddMonoidHom.id _ + (r.sweep F.Q).comp (r F.w)

lemma roll_apply (x : A) : F.roll r x = x + r.sweep F.Q (r F.w x) := rfl

lemma roll_map (u : r.Sync s i) (x : A) : i (F.roll r x) = F.roll s (i x) := by
  rw [roll_apply,roll_apply,map_add,u.map_sweep,u]

lemma roll_still (h : Pale p A) {x : A} (hx : x ∈ r.still) : F.roll r x = x := by
  have fx := still_mem.mp hx
  rw [roll_apply,fx,r.sweep_card F.Q (fun g _ ↦ fx g),F.ord,h.kills,add_zero]

lemma roll_mem {x : A} (hx : x ∈ r.fixed F.B) : F.roll r x ∈ r.still := by
  intro g _
  let d : Option F.Q → G := fanStep F.w
  choose σ hσ using fun j ↦ (F.cell (g * d j)).exists
  have inj : Injective σ := by
    intro j k eq
    have hk := F.B.mul_mem (F.B.inv_mem (hσ j)) (hσ k)
    change ((d (σ j))⁻¹ * _)⁻¹ * ((d (σ k))⁻¹ * _) ∈ F.B at hk
    rw [eq] at hk
    have : (d j)⁻¹ * d k ∈ F.B := by
      simpa [mul_inv_rev,mul_assoc] using hk
    exact (F.cell (d k)).unique this (show (d k)⁻¹ * d k ∈ F.B from by simp)
  let _ := Fintype.ofFinite F.Q
  have sum : F.roll r x = ∑ j, r (d j) x := by
    rw [roll_apply,sweep_apply,Fintype.sum_option]
    simp only [d,fanStep,Dance.one,Dance.mul]
  rw [sum,map_sum]
  refine Fintype.sum_equiv (.ofBijective _ (Finite.injective_iff_bijective.mp inj)) _ _ (fun j ↦ ?_)
  change _ = r (d (σ j)) x
  exact r.injective (d (σ j))⁻¹ (by rw [inv_act,← r.mul g,← r.mul]; exact hx _ (hσ j))

def stein (r : Dance G A) := r.fixed F.B ⊓ (F.roll r).ker

lemma stein_map (u : r.Sync s i) {x : A} (hx : x ∈ F.stein r) :
    i x ∈ F.stein s :=
  ⟨u.map_fixed hx.1,(F.roll_map u x).symm.trans
    ((congrArg i (show F.roll r x = 0 from hx.2)).trans i.map_zero)⟩

lemma stein_size (h : Pale p A) (r : Dance G A) :
    logSize (r.fixed F.B) = logSize (F.stein r) + logSize r.still := by
  have := h.fin
  let d := ((F.roll r).comp (r.fixed F.B).subtype).codRestrict _ (fun x ↦ F.roll_mem x.2)
  have le : F.stein r ≤ r.fixed F.B := inf_le_left
  refine logSize_ses (i := AddSubgroup.inclusion le) (j := d)
    (fun _ _ eq ↦ Subtype.ext (congrArg (r.fixed _).subtype eq)) ?_ ?_
  · exact fun x ↦ ⟨⟨x,fun g _ ↦ still_mem.mp x.2 g⟩,Subtype.ext (F.roll_still h x.2)⟩
  · intro x; rw [Subtype.ext_iff]
    change F.roll r x.val = 0 ↔ _
    exact ⟨fun hx ↦ ⟨⟨_,x.2,hx⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.2.2⟩

lemma stein_lift (h : Pale p A) (hs : F.Sun r)
    (u : r.Sync s i) (onto : Surjective i) {y : B} (hy : y ∈ F.stein s) :
    ∃ x ∈ F.stein r, i x = y := by
  let sub := (F.tor r).sub (F.stable r)
  have v : sub.Sync (F.tor s) (i.comp (r.fixed F.Q).subtype) :=
    fun _ _ ↦ u ..
  have ky : F.roll s y = 0 := hy.2
  obtain ⟨x,hx,ex⟩ := v.reach (tor_cop p) (h.surj onto) (F.to_tor _ hy.1) (by
    obtain ⟨a,ha⟩ := onto (-(s F.w y))
    rw [roll_apply,← eq_neg_iff_add_eq_zero] at ky
    exact ⟨⟨_,r.sweep_fixed F.Q a⟩,
      show i (r.sweep _ a) = y from by rw [u.map_sweep,ha,map_neg,← ky]⟩)
  have bx := F.in_B hs x.2 (fun g hg ↦ congrArg (r.fixed F.Q).subtype (hx g hg))
  change i x.val = y at ex
  have rr := F.roll_mem bx
  refine ⟨x.val - F.roll r x.val, ⟨(r.fixed _).sub_mem bx (fun g _ ↦ still_mem.mp rr g),?_⟩,?_⟩
  · change F.roll r _ = 0
    rw [map_sub,F.roll_still h rr,sub_self]
  · rw [map_sub,F.roll_map u,ex,ky,sub_zero]

def readCost (r : Dance G A) :=
  logSize (F.tor r).still - logSize A / p - logSize (F.stein r)

lemma cost_eq (hs : F.Sun r) (h : Pale p A) (a : r.Airy F.Q) :
    F.readCost r = logSize r.still := by
  rw [readCost,← F.borel hs h a,F.stein_size h,add_sub_cancel_left]

lemma cost_add (e : Short r s t i j) (hs : F.Sun s) (h : Pale p B) :
    F.readCost s = F.readCost r + F.readCost t := by
  have := h.fin
  have short : Short (F.tor r) (F.tor s) (F.tor t) i j :=
    ⟨fun _ ↦ e.left _,fun _ ↦ e.right _,e.inj,e.surj,e.exact⟩
  have et : logSize (F.tor s).still = logSize (F.tor r).still + logSize (F.tor t).still :=
    (stillTest (tor_cop p)).cost h short
  have ea : logSize (F.stein s) = logSize (F.stein r) + logSize (F.stein t) := by
    refine logSize_sub_ses e ?_ (fun _ hb ↦ F.stein_map e.right hb)
      (fun _ hc ↦ F.stein_lift h hs e.right e.surj hc)
    intro x
    exact ⟨fun hx ↦ ⟨(e.left.fixed_iff e.inj _ _).mp hx.1,
        show F.roll r x = 0 from e.inj (by rw [map_zero,F.roll_map e.left]; exact hx.2)⟩,
      fun hx ↦ F.stein_map e.left hx⟩
  rw [readCost,readCost,readCost,et,ea,logSize_ses e.inj e.surj e.exact,add_div]
  abel

def test : Test p G where
  val r := F.readCost (F.eye.light r)
  cost h e := F.cost_add (F.eye.light_cost e (h.surj e.surj)) (F.light_sun _) (h.sub _)

lemma test_eq (h : Pale p A) (a : (F.eye.light r).Airy F.Q) :
    F.test.val r = logSize r.still :=
  (F.cost_eq (F.light_sun _) (h.sub _) a).trans (F.eye.light_size r)
end Fan
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Vane -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function
open scoped Matrix

variable {p : Nat.Primes} {G : Type} [Group G]

namespace Spy

def rob : (ZMod p)ˣ →* Gl p :=
  Units.map (algebraMap (ZMod p) (Mat (ZMod p))).toMonoidHom

lemma rob_val (u : (ZMod p)ˣ) : (rob u).val = u.val • (1 : Mat (ZMod p)) :=
  Algebra.algebraMap_eq_smul_one _

lemma rob_comm (u : (ZMod p)ˣ) (x : Gl p) : Commute (rob u) x :=
  Units.ext (Algebra.commutes _ _)

def sw : Gl p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0,1;1,0] (by simp [Matrix.det_fin_two])

lemma sw_val : (sw : Gl p).val = !![0,1;1,0] := rfl

lemma sw_inv : (sw : Gl p)⁻¹ = sw := inv_eq_of_mul_eq_one_left (Units.ext
  (by simp [sw_val,Matrix.one_fin_two]))

def band (u : (ZMod p)ˣ) : Gl p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;0,u.val] (by simp [Matrix.det_fin_two])

lemma band_val (u : (ZMod p)ˣ) : (band u).val = !![1,0;0,u.val] := rfl

def drum : (ZMod p)ˣ →* Gl p where
  toFun := band
  map_one' := Units.ext (by simp [band_val,Matrix.one_fin_two])
  map_mul' u v := Units.ext (by simp [band_val])

lemma drum_mul (u : (ZMod p)ˣ) (x : (ZMod p)) :
    (drum u)⁻¹ * up x * drum u = up (x * u.val) := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  change _ * band u = band u * _
  exact Units.ext (by simp [band_val,up_val])

namespace Broad
variable (F : Broad p G)

def pupil : Eye p G where
  z := F.lift (rob F.pair)
  central g := F.mono (by rw [map_mul,map_mul,F.peek]; exact rob_comm ..)
  order := by rw [← map_pow,← map_pow,F.pair_four,map_one,map_one]
  cop := F.cop

def sky : Subgroup G where
  carrier := {g | (F.R g).val 1 0 = 0}
  one_mem' := by rw [Set.mem_ofPred,map_one]; rfl
  mul_mem' := fun {g h} (x : _ = _) (y : _ = _) ↦ by
    rw [Set.mem_ofPred,map_mul,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,x,y]
    simp
  inv_mem' := fun {g} (x : _ = _) ↦ by
    rw [Set.mem_ofPred,map_inv]
    have eq : ((F.R g).val * ((F.R g)⁻¹).val) 1 0 = 0 := by rw [Units.mul_inv]; rfl
    rw [Matrix.mul_apply,Fin.sum_univ_two,x,zero_mul,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left (south_ne x).2

def wing := (F.lift.comp (us p)).range

lemma wing_mem (x : (ZMod p)) : F.lift (up x) ∈ F.wing := ⟨Multiplicative.ofAdd x,rfl⟩

lemma wing_pre {g : G} (h : g ∈ F.wing) : ∃ x, F.lift (up x) = g := by
  obtain ⟨x,hx⟩ := h; exact ⟨x.toAdd,hx⟩

def drumG := F.lift.comp drum

lemma sky_gen (H : Subgroup G) (q : F.wing ≤ H) (t : ∀ u, F.drumG u ∈ H)
    (z : F.pupil.z ∈ H) : F.sky ≤ H := by
  intro g (hg : _ = _)
  let a := Units.mk0 _ (south_ne hg).1
  let d := Units.mk0 _ (south_ne hg).2
  let x := (F.R g).val 0 1 / a.val
  have hz : F.lift (rob a) ∈ H := by
    obtain ⟨n,e⟩ := F.pair_gen a
    rw [← e,map_pow,map_pow]
    exact pow_mem z _
  have eq : g = F.lift (rob a) * F.drumG (d/a) * F.lift (up x) := by
    apply F.mono
    rw [map_mul,map_mul,F.peek,F.peek,drumG,MonoidHom.comp_apply,F.peek]
    apply Units.ext
    change (F.R g).val = (rob a).val * (band (d/a)).val * (up x).val
    rw [rob_val,smul_mul_assoc,smul_mul_assoc,one_mul,band_val,up_val]
    ext i j; fin_cases i <;> fin_cases j
    · simp [a]
    · simpa [x] using (mul_div_cancel₀ ((F.R g).val 0 1) a.ne_zero).symm
    · simp [hg]
    · simpa [d] using (mul_div_cancel₀ d.val a.ne_zero).symm
  exact eq.symm ▸ H.mul_mem (H.mul_mem hz (t _)) (q (F.wing_mem x))

def branch (x : (ZMod p)) : F.wing := ⟨_,F.wing_mem x⟩

lemma branch_surj : Surjective F.branch := by
  intro q
  obtain ⟨x,hx⟩ := F.wing_pre q.2
  exact ⟨_,Subtype.ext hx⟩

lemma cells (g : G) :
    ∃! j : Option F.wing, (fanStep (F.lift sw) j)⁻¹ * g ∈ F.sky := by
  let P (j : Option F.wing) := (fanStep (F.lift sw) j)⁻¹ * g ∈ F.sky
  let a := (F.R g).val 0 0
  let c := (F.R g).val 1 0
  have no : P none ↔ c = 0 := by
    rw [show P none = (1⁻¹ * g ∈ F.sky) from rfl,inv_one,one_mul]
    rfl
  have yes (x) : P (some (F.branch x)) ↔ x*c = a := by
    change (F.R ((F.lift (up x) * F.lift sw)⁻¹ * g)).val 1 0 = 0 ↔ _
    have iv : (up x)⁻¹ = up (-x) :=
      inv_eq_of_mul_eq_one_left (by rw [← up_add,neg_add_cancel,up_zero])
    rw [map_mul,map_inv,map_mul,F.peek,F.peek,mul_inv_rev,iv,sw_inv,
      Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,Units.val_mul,sw_val,up_val]
    simp [a,c,← sub_eq_add_neg,sub_eq_zero]
    exact eq_comm
  change ∃! j, P j
  by_cases z : c = 0
  · refine ⟨none,no.mpr z,?_⟩
    rintro (_ | q) h
    · rfl
    · obtain ⟨x,rfl⟩ := F.branch_surj q
      have e := (yes x).mp h
      rw [z,mul_zero] at e
      exact ((south_ne z).1 e.symm).elim
  · refine ⟨some (F.branch (a/c)),(yes _).mpr (div_mul_cancel₀ _ z),?_⟩
    rintro (_ | q) h
    · exact (z (no.mp h)).elim
    · obtain ⟨x,rfl⟩ := F.branch_surj q
      rw [(eq_div_iff z).mpr ((yes x).mp h)]

lemma swap_up (u) (x) :
    (F.drumG u)⁻¹ * F.lift (up x) * F.drumG u = F.lift (up (x * u.val)) := by
  rw [drumG,MonoidHom.comp_apply,← map_inv,← map_mul,← map_mul,drum_mul]

lemma branch_inj : Injective F.branch :=
  fun _ _ e ↦ up_inj (F.inj (congrArg Subtype.val e))

def fan : Fan p G where
  eye := F.pupil
  Q := F.wing
  ord := by
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨F.branch_inj,F.branch_surj⟩),
        Nat.card_eq_fintype_card,ZMod.card]
  t := F.drumG
  norm u g h := by
    obtain ⟨x,rfl⟩ := F.wing_pre h; rw [F.swap_up]; exact F.wing_mem _
  q := F.branch 1
  ne := by
    change F.lift (up 1) ≠ 1
    rw [← F.lift.map_one,← up_zero]
    exact F.inj.ne (up_inj.ne one_ne_zero)
  orbit g h ne := by
    obtain ⟨x,rfl⟩ := F.wing_pre h
    have x0 : x ≠ 0 := by rintro rfl; rw [up_zero,map_one] at ne; contradiction
    change ∃! u, _ * F.lift (up 1) * _ = _
    simp only [swap_up,one_mul,F.inj.eq_iff,up_inj.eq_iff]
    exact ⟨Units.mk0 x x0,rfl,fun _ h ↦ Units.ext h⟩
  B := F.sky
  tq := by
    intro g h; obtain ⟨x,rfl⟩ := F.wing_pre h
    change (F.R _).val 1 0 = _
    rw [F.peek]; rfl
  tt u := by
    change (F.R (F.lift _)).val 1 0 = _
    rw [F.peek]; rfl
  gen := F.sky_gen
  w := F.lift sw
  cell := F.cells
end Broad
end Spy
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Crisp -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function
open scoped Matrix

variable {p : Nat.Primes} {G : Type} [Group G]

namespace Spy
variable (S : Spy p G)


structure Crisp (S : Spy p G) (g : G) : Prop where
  det : dm (S.R g) = 1
  reg : (S.R g).val.trace^2 ≠ 4
  cop : Nat.Coprime (orderOf g) p

lemma Crisp.conj {S : Spy p G} {g} (h : S.Crisp g) (t : G) :
    S.Crisp (t * g * t⁻¹) where
  det := by simp [h.det]
  reg := by
    rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,Matrix.trace_units_conj]
    exact h.reg
  cop := by
    change Nat.Coprime (orderOf ((MulAut.conj t) g)) _
    rw [MulEquiv.orderOf_eq]
    exact h.cop

variable {A : Type} [AddCommGroup A]

def Dimmed [Finite G] (r : Dance G A) :=
  ∀ g, S.Crisp g → ∀ t x, r.sweep (.zpowers g) (r t x) = r.sweep (.zpowers g) x

include S in
lemma four_ne : (4:(ZMod p)) ≠ 0 :=
  (show (4:(ZMod p)) = 2*2 by ring) ▸ mul_ne_zero S.two S.two

lemma crisp_small [Finite G] (cop : Nat.Coprime (Nat.card G) p)
    (f : sl p →+ A)
    (h : ∀ g, S.Crisp g → f (pr (S.R g).val) = 0) :
    ∀ x, f x = 0 := by
  intro x
  obtain ⟨y,rfl⟩ := S.pr_onto x
  refine S.reach (fun y ↦ f (pr y) = 0) (by simp)
    (fun _ _ a b ↦ by rw [map_add,map_add,a,b,add_zero]) (fun g d ↦ ?_) y
  have cg := cop.of_dvd_left (orderOf_dvd_natCard g)
  by_cases bad : (S.R g).val.trace^2 = 4
  · rw [S.repeated d cg bad,map_zero]
  · exact h g ⟨d,bad,cg⟩

lemma exists_small [Finite G] (cop : Nat.Coprime (Nat.card G) p) :
    ∃ g, S.Crisp g := by
  by_contra! n
  have h := S.crisp_small cop (.id _) (fun g hg ↦ (n g hg).elim) (hi p)
  exact one_ne_zero (α := (ZMod p)) (congrArg (fun x ↦ x.val 0 1) h)

lemma Dimmed.swept [Finite G] {S : Spy p G} {r : Dance G A}
    (h : S.Dimmed r) {f} (u : S.beat.Sync r f) (x) (g) (c : S.Crisp g) :
    r.sweep (.zpowers g) (f x) = 0 :=
  S.coin ((r.sweep _).comp f) (fun t x ↦ by
    rw [AddMonoidHom.comp_apply,u,h g c]
    rfl) x

lemma Crisp.unswept [Finite G] {S : Spy p G} {g : G} (c : S.Crisp g)
    {r : Dance G A} {x : A} (pale : Pale p A)
    (fix : r g x = x) (nil : r.sweep (.zpowers g) x = 0) :
    x = 0 := by
  have z : x ∈ r.fixed (.zpowers g) := by
    rw [Dance.fixed_powers,AddMonoidHom.mem_ker,Dance.delta_apply,fix,sub_self]
  rw [r.sweep_card _ z,Nat.card_zpowers] at nil
  exact Dance.cop_mem (U := ⊥) c.cop nil (pale.kills x)

lemma dim_small [Finite G] (cop : Nat.Coprime (Nat.card G) p) (pale : Pale p A)
    {r : Dance G A} (h : S.Dimmed r) {f} (u : S.beat.Sync r f) :
    ∀ x, f x = 0 :=
  S.crisp_small cop f (fun g c ↦ c.unswept pale
    (by rw [← u,S.pr_fixed c.det]) (h.swept u _ g c))

namespace Broad
variable (F : Broad p G)

def duskG : G := F.lift (-1)

lemma dark : ∀ x, F.beat F.duskG x = x := by
  intro x
  rw [beat_do,duskG,F.peek]
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,slAdj_val,dm_val]
  simp [Matrix.det_neg]

structure Dart (F : Broad p G) (g : G) : Prop extends Crisp F.toSpy g where
  sq : g * g = F.duskG

lemma dart (x : Gl p) (d : x.val.det = 1) (h : x.val.trace = 0) :
    Dart F (F.lift x) := by
  rw [Matrix.trace_fin_two,← eq_neg_iff_add_eq_zero] at h
  have z : x*x = -1 := by
    rw [Matrix.det_fin_two,h] at d
    apply Units.ext
    rw [Units.val_mul,Units.val_neg,Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h]
    · linear_combination -d
    · ring
    · ring
    · linear_combination -d
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [F.peek]; exact Units.ext d
  · rw [F.peek,Matrix.trace_fin_two,h,neg_add_cancel]
    simpa using F.four_ne.symm
  · refine F.cop.of_dvd_left (orderOf_dvd_of_pow_eq_one ?_)
    rw [← map_pow,show 4 = 2*2 from rfl,pow_mul,sq,sq,z]
    simp
  · rw [← map_mul,z]; rfl

lemma darts : ∃ i j, Dart F i ∧ Dart F j ∧ Dart F (i*j) := by
  have : ∃ a b : (ZMod p), a*a+b*b = -1 := by
    rcases F.either with rfl | rfl
    · exact ⟨1,1,by decide⟩
    · exact ⟨2,0,by decide⟩
  obtain ⟨a,b,h⟩ := this
  let x : Mat (ZMod p) := !![0,1;-1,0]
  let y : Mat (ZMod p) := !![a,b;b,-a]
  have dx : x.det = 1 := by simp [x,Matrix.det_fin_two]
  have dy : y.det = 1 := by
    simp [y,Matrix.det_fin_two]
    linear_combination -h
  let i : Gl p := Matrix.GeneralLinearGroup.mkOfDetNeZero x (dx.symm ▸ one_ne_zero)
  let j : Gl p := Matrix.GeneralLinearGroup.mkOfDetNeZero y (dy.symm ▸ one_ne_zero)
  refine ⟨_,_,F.dart i dx ?_,F.dart j dy ?_,?_⟩
  · change x.trace = _
    simp [x,Matrix.trace_fin_two]
  · change y.trace = _
    simp [y,Matrix.trace_fin_two]
  · rw [← map_mul]
    apply F.dart
    · change (x*y).det = _
      rw [Matrix.det_mul,dx,dy,one_mul]
    · change (x*y).trace = _
      simp [x,y,Matrix.trace_fin_two]

lemma detect [Finite G] (pale : Pale p A)
    {r : Dance G A} (x : A) (dark : r F.duskG x = x)
    (nil : ∀ g, F.toSpy.Crisp g → r.sweep (.zpowers g) x = 0) :
    x = 0 := by
  have minus (g) (d : F.Dart g) : r g x = -x := by
    rw [eq_neg_iff_add_eq_zero]
    apply d.toCrisp.unswept (r := r) pale
    · rw [map_add,← r.mul,d.sq,dark,add_comm]
    · rw [map_add,r.sweep_act _ (Subgroup.mem_zpowers _),nil g d.toCrisp,add_zero]
  obtain ⟨i,j,hi,hj,hij⟩ := F.darts
  apply hij.toCrisp.unswept (r := r) pale _ (nil _ hij.toCrisp)
  rw [r.mul,minus j hj,map_neg,minus i hi,neg_neg]

lemma dim [Finite G] (pale : Pale p A)
    {r : Dance G A} (h : F.toSpy.Dimmed r) {f} (u : F.beat.Sync r f) (x) :
    f x = 0 := F.detect pale _ (by rw [← u,F.dark]) (h.swept u x)

lemma minus_eq (hp : (p:ℕ) = 5) : (2:(ZMod p)) * 2 = -1 := by
  have e : p = ⟨5,by decide⟩ := Subtype.ext hp
  subst p
  decide

lemma five_dark (hp : (p:ℕ) = 5) :
    F.fan.eye.z * F.fan.eye.z = F.duskG := by
  change F.lift (rob F.pair) * F.lift (rob F.pair) = F.lift (-1)
  rw [← map_mul,← map_mul]
  congr 1
  exact Units.ext (by
    rw [rob_val,Units.val_mul,F.pair_val,minus_eq hp,neg_smul,one_smul]
    rfl)

lemma five_off (hp : (p:ℕ) = 5) [Finite G] (pale : Pale p A)
    {r : Dance G A} (h : F.toSpy.Dimmed r) (x : A) :
    F.fan.eye.blot r x = 0 := by
  apply F.detect pale (r := r)
  · have e := (F.fan.eye.dusk_mem _).mp (F.fan.eye.blot_dusk (r := r) x)
    rw [← F.five_dark hp,r.mul,e,map_neg,e,neg_neg]
  · intro g c
    rw [Eye.blot_apply,map_sub,h g c,sub_self]

lemma five_sign (hp : (p:ℕ) = 5) (x) :
    F.beat F.fan.eye.z x = -x := by
  rw [beat_do]
  have rz : F.R F.fan.eye.z = rob F.pair := F.peek _
  apply Subtype.ext
  rw [rz,Submodule.coe_smul_of_tower,slAdj_val]
  have c : (rob F.pair).val * x.val = x.val * (rob F.pair).val :=
    Algebra.commutes _ _
  rw [c,mul_assoc,Units.mul_inv,mul_one,dm_val,rob_val,
    Matrix.det_smul,Matrix.det_one,mul_one,F.pair_val,Fintype.card_fin,sq,minus_eq hp,
    neg_smul,one_smul]; rfl

end Broad

lemma exists_crisp [Finite G] : ∃ g, S.Crisp g := by
  by_cases d : (p:ℕ) ∣ Nat.card G
  · obtain ⟨i,_,hi,_⟩ := (Broad.mk S (S.full d)).darts
    exact ⟨i,hi.toCrisp⟩
  exact S.exists_small (p.2.coprime_iff_not_dvd.mpr d).symm

lemma Dimmed.zero [Finite G] {S : Spy p G}
    {r : Dance G A} (h : S.Dimmed r) (pale : Pale p A)
    {f} (u : S.beat.Sync r f) (x) : f x = 0 := by
  by_cases d : (p:ℕ) ∣ Nat.card G
  · exact (Broad.mk S (S.full d)).dim pale h u x
  exact S.dim_small (p.2.coprime_iff_not_dvd.mpr d).symm pale h u x

namespace Broad
variable (F : Broad p G)

lemma three_airy [Finite G] (hp : (p:ℕ) = 3) : F.beat.Airy F.fan.Q := by
  let Q := F.fan.Q
  let f : sl p →+ (ZMod p) :=
    { toFun := fun x ↦ x.val 0 1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have fixed (x : sl p) (h : x ∈ F.beat.fixed Q) (z : f x = 0) : x = 0 := by
    have hu := F.beat_mul (g := F.lift (up 1)) (by rw [F.peek,dm_up]) x
    rw [h _ (F.wing_mem 1),F.peek] at hu
    have e := Matrix.ext_iff.mpr hu 0 0
    have d := Matrix.ext_iff.mpr hu 0 1
    rw [Matrix.mul_apply, Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two] at e d
    simp [up_val] at e d
    have tr := sl_trace x
    rw [Matrix.trace_fin_two] at tr
    change x.val 0 1 = 0 at z
    rw [z,zero_add,add_zero] at d
    rw [d,← two_mul] at tr
    have r := (mul_eq_zero.mp tr).resolve_left F.two
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [d,r,z,e]
  let b := F.beat.breeze Q f
  let mv : Move Q Q := ⟨fun g x ↦ x * g⁻¹,by simp,by simp [mul_assoc]⟩
  have u : (F.beat.pre Q.subtype).Sync (mv.row (ZMod p)) b := fun g x ↦ funext fun j ↦ by
    change f (F.beat j (F.beat g x)) = f (F.beat (j * g⁻¹⁻¹ : Q) x)
    rw [inv_inv,Q.coe_mul,Dance.mul]
  have inj : Injective b := u.mono F.fan.ord (pale_sl p) fun x h z ↦
    fixed x (fun g hg ↦ h ⟨g,hg⟩ True.intro) (by
      have := congrFun z 1
      rwa [Dance.breeze_apply,Q.coe_one,Dance.one] at this)
  have surj := (inj.bijective_of_nat_card_le
    (by rw [Nat.card_fun,show Nat.card Q = p from F.fan.ord,
      Nat.card_eq_fintype_card,ZMod.card,card_sl,hp])).surjective
  intro x hx
  obtain ⟨y,hy⟩ := surj (fun g ↦ if g = 1 then f x else 0)
  refine ⟨y,?_⟩
  rw [← sub_eq_zero]
  let _ := Fintype.ofFinite Q
  apply fixed _ (sub_mem (F.beat.sweep_fixed Q y) hx)
  rw [map_sub,sub_eq_zero,Dance.sweep_apply,map_sum]
  change ∑ g : Q, b y g = f x
  rw [hy]; simp
end Broad
end Spy
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Verse -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function Dance

variable {G : Type} [Group G]
variable {p : Nat.Primes} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C}
variable {i : A →+ B} {j : B →+ C}

namespace Spy
variable [Finite G] (S : Spy p G)


def Sight (e : Eye p G) :=
  ∀ {A : Type} [AddCommGroup A] (r : Dance G A), Pale p A → S.Dimmed r →
    ∀ x, e.blot r x = 0

def Verse (r : Dance G A) :=
  ∀ (Q : Subgroup G) (g), Subgroup.zpowers g = Q → Nat.card Q = p →
    ∀ e, S.Sight e → e.Lucid r Q

def Poem (r : Dance G A) :=
  ∀ (Q : Subgroup G) (g), Subgroup.zpowers g = Q → Nat.card Q = p →
    ∀ e, S.Sight e → e.Vivid r Q g

def Winged (p : Nat.Primes) (r : Dance G A) :=
  ∀ (Q : Subgroup G), Nat.card Q = p → r.Airy Q

lemma Winged.verse (h : Winged p r) : S.Verse r :=
  fun Q _ _ ord e _ ↦ Eye.Lucid.of_airy e (h Q ord)

lemma Poem.verse [Finite A] {S : Spy p G} (h : S.Poem r) : S.Verse r :=
  fun Q g gen ord e a ↦ (h Q g gen ord e a).lucid gen ord

lemma Dimmed.verse {S : Spy p G} (h : S.Dimmed r) (pale : Pale p A) : S.Verse r :=
  fun _ _ _ _ _ a x _ ↦ by rw [a r pale h x]; exact zero_mem _

def sil (r : Dance G A) := (S.beat.duet r).still

def Accurate (T : Test p G) :=
  ∀ {A : Type} [AddCommGroup A] (r : Dance G A), Pale p A → S.Verse r →
    T.val r = logSize (S.sil r)

lemma broad_accurate (F : Broad p G) :
    F.toSpy.Accurate (F.fan.test.duet F.beat) := by
  intro X _ r pale h
  apply F.fan.test_eq pale.duet
  rcases F.hp with hp | hp
  · exact F.fan.eye.light_airy pale.duet
      ((F.three_airy hp).duet_left F.fan.ord (pale_sl p) r)
  · let Q := F.fan.Q
    have : IsCyclic Q := isCyclic_of_prime_card F.fan.ord
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Q)
    have gen : Subgroup.zpowers g.val = Q := by
      refine le_antisymm (Subgroup.zpowers_le.mpr g.2) (fun x hx ↦ ?_)
      obtain ⟨n,hn⟩ := hg ⟨x,hx⟩
      exact ⟨n,congrArg Subtype.val hn⟩
    have a : F.toSpy.Sight F.fan.eye := fun _ p h ↦ F.five_off hp p h
    exact (h Q _ gen F.fan.ord _ a).duet (F.five_sign hp) F.fan.ord pale

lemma accurate : ∃ T : Test p G, S.Accurate T := by
  by_cases d : (p:ℕ) ∣ Nat.card G
  · exact ⟨_,broad_accurate ⟨S,S.full d⟩⟩
  · have cp := (p.2.coprime_iff_not_dvd.mpr d).symm
    exact ⟨(stillTest cp).duet S.beat, fun _ _ _ ↦ rfl⟩

lemma Dimmed.mass_zero {S : Spy p G} (d : S.Dimmed r)
    (pale : Pale p A) : logSize (S.sil r) = 0 := by
  have : Subsingleton (S.sil r) :=
    subsingleton_of_forall_eq 0 fun x ↦ Subtype.ext (DFunLike.ext _ _
      (d.zero pale (duet_still.mp x.2)))
  simp [logSize]

end Spy

lemma Dance.Short.finite [Finite A] [Finite C]
    (e : Short r s t i j) : Finite B := by
  have cn := card_ses e.inj e.surj e.exact
  exact (Nat.card_pos_iff.mp (cn.symm ▸ Nat.mul_pos Nat.card_pos Nat.card_pos)).2

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
    {u : Dance G D} {w : Dance G E} {l : C →+ D} {q : D →+ E}

lemma Test.balanced [Finite B] [Finite D] (T : Test p G)
    (h1 : Short r s t i j) (h2 : Short t u w l q)
    {f : D →+ B} (v : u.Sync s f) (pair : Pairing p f (l.comp j)) :
    T.val v.ker + T.val r = T.val v.cok + T.val w := by
  have h : s.Sync u (l.comp j) := fun g x ↦ by
    rw [AddMonoidHom.comp_apply,h1.right,h2.left]; rfl
  have k : T.val r = T.val h.ker := by
    let k := i.codRestrict (l.comp j).ker (fun x ↦ by
      rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,h1.vanish,map_zero])
    have uk : r.Sync h.ker k := fun g x ↦ Subtype.ext (h1.left ..)
    have inj : Injective k := fun _ _ eq ↦ h1.inj (congrArg Subtype.val eq)
    refine T.iso uk (pair.swap.pale.1.inj inj) ⟨inj,?_⟩
    intro x
    obtain ⟨a,ha⟩ := (h1.exact x.val).mp (h2.inj (by rw [map_zero]; exact x.2))
    exact ⟨_,Subtype.ext ha⟩
  have m : T.val h.cok = T.val w := by
    let m := QuotientAddGroup.lift (l.comp j).range q
      (by rintro _ ⟨x,rfl⟩; exact h2.vanish (j x))
    have vm : h.cok.Sync w m := fun g x ↦ by
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      exact h2.right g x
    refine T.iso vm pair.swap.pale.2 ⟨?_,?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨c,hc⟩ := (h2.exact _).mp hx
      obtain ⟨b,rfl⟩ := h1.surj c
      exact (QuotientAddGroup.eq_zero_iff x).mpr ⟨_,hc⟩
    · intro x
      obtain ⟨d,rfl⟩ := h2.surj x
      exact ⟨QuotientAddGroup.mk' _ d,rfl⟩
  rw [k,← m,T.balance v h pair]

namespace Spy
lemma verse_balance [Finite G] [Finite B] [Finite C]
    (S : Spy p G) (h1 : Short r s t i j) (h2 : Short t u w l q)
    {f : D →+ B} (v : u.Sync s f) (pair : Pairing p f (l.comp j))
    (pa : Pale p A) (va : S.Verse r)
    (pe : Pale p E) (we : Winged p w)
    (pb : S.Poem s) (pc : S.Poem t) (dim : S.Dimmed v.cok) :
    Nat.card (S.sil v.ker) * Nat.card (S.sil r) = Nat.card (S.sil w) := by
  have := pe.fin
  have := h2.finite
  have vd : S.Verse u :=
    fun Q g gen ord e a ↦ (pc.verse Q g gen ord e a).short h2 (we Q ord)
  have vx : S.Verse v.ker :=
    fun Q g gen ord e a ↦
      (vd Q g gen ord e a).kernel v (gen ▸ Subgroup.mem_zpowers g)
        (pb Q g gen ord e a) pair.pale.1 (a _ pair.pale.2 dim)
  obtain ⟨T,acc⟩ := S.accurate
  have c := T.balanced h1 h2 v pair
  rw [acc _ pair.pale.1 vx,acc _ pa va,acc _ pair.pale.2 (dim.verse pair.pale.2),
    acc _ pe (we.verse S),dim.mass_zero pair.pale.2,zero_add] at c
  have pos {X : Type} [AddCommGroup X] (r : Dance G X) (pale : Pale p X) :
      (0:ℝ) < Nat.card (S.sil r) :=
    have : Finite (S.sil r) := (pale.duet.sub _).fin
    Nat.cast_pos.mpr Nat.card_pos
  apply_fun Real.exp at c
  rw [Real.exp_add,logSize,logSize,logSize,
    Real.exp_log (pos _ pair.pale.1),Real.exp_log (pos _ pa),Real.exp_log (pos _ pe)] at c
  exact_mod_cast c

lemma Winged.prod [Finite G] (h : Winged p r) (k : Winged p s) :
    Winged p (r.prod s) :=
  fun Q gen ↦ (h Q gen).prod (k Q gen)

lemma verse_trivial [Finite G] (S : Spy p G) (A : Type) [AddCommGroup A] :
    S.Verse (Dance.trivial G A) := by
  intro Q g gen ord e a x hx
  rw [Eye.blot_apply]
  simp

lemma Verse.prod [Finite G] {S : Spy p G} (h : S.Verse r) (k : S.Verse s) :
    S.Verse (r.prod s) := by
  have i : (r.prod s).Sync r (AddMonoidHom.fst A B) := fun _ _ ↦ rfl
  have j : (r.prod s).Sync s (AddMonoidHom.snd A B) := fun _ _ ↦ rfl
  intro Q g gen ord e a x hx
  obtain ⟨u,hu⟩ := h Q g gen ord e a _ (i.map_fixed hx)
  obtain ⟨v,hv⟩ := k Q g gen ord e a _ (j.map_fixed hx)
  refine ⟨(u,v),?_⟩
  rw [product_sweep]
  exact Prod.ext (hu.trans (e.blot_map i _).symm) (hv.trans (e.blot_map j _).symm)
end Spy
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

