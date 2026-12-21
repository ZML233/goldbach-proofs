import Conjectures.Goldbach.FcxValues.XAProfile
import Conjectures.Goldbach.FcxValues.ShortArithmetic

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWMass.
-/

/-
SPDX-License-Identifier: Apache-2.0
Gaussian profile with three intervals, of orders one, two and one.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Energy
open Real OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

def LGW : Cell := ⟨1/23,1/16,1⟩
def MGW : Cell := ⟨1/16,1/9,2⟩
def HGW : Cell := ⟨1/9,1/8,1⟩

def RGW (_k : Cover) : ℝ := LGW.mass + MGW.mass + HGW.mass

lemma R_valGW (k : Cover) : RGW k = 431/3312 := by norm_num [RGW,Cell.mass,LGW,MGW,HGW]
lemma mass_posGW (k : Cover) : 0 < RGW k := by norm_num [R_valGW]

def archGW (_k : Cover) := same LGW +
    same MGW +
    same HGW +
    cross LGW MGW +
    cross LGW HGW +
    cross MGW HGW +
    reflection LGW LGW +
    reflection LGW MGW +
    reflection LGW HGW +
    reflection MGW LGW +
    reflection MGW MGW +
    reflection MGW HGW +
    reflection HGW LGW +
    reflection HGW MGW +
    reflection HGW HGW

lemma arch_valGW (k : Cover) : archGW k = (-251/2208)*Γ + (707/2208)*log 2 + (-61/184)*log 3 + (-355/1656)*log 5 + (-7/144)*log 7 + (39/736)*log 13 + (17/144)*log 17 + (25/144)*log 23 + (-31/368)*log 31 := by
  norm_num [archGW,same,cross,reflection,LGW,MGW,HGW,F]
  have h9 : log 9 = log 3+log 3 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h18 : log 18 = log 2+log 9 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h36 : log 36 = log 2+log 18 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h72 : log 72 = log 2+log 36 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h46 : log 46 = log 2+log 23 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h92 : log 92 = log 2+log 46 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h184 : log 184 = log 2+log 92 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h368 : log 368 = log 2+log 184 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h144 : log 144 = log 2+log 72 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h4 : log 4 = log 2+log 2 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h8 : log 8 = log 2+log 4 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h16 : log 16 = log 2+log 8 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h14 : log 14 = log 2+log 7 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h69 : log 69 = log 3+log 23 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h207 : log 207 = log 3+log 69 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h15 : log 15 = log 3+log 5 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h39 : log 39 = log 3+log 13 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h32 : log 32 = log 2+log 16 := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have h25 : log 25 = log 5+log 5 := by
    rw [← log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num)]
    norm_num
  simp (disch := norm_num) only [log_div,log_one,h4,h8,h9,h14,h15,h16,h18,h25,h32,h36,h39,h46,h69,h72,h92,h144,h184,h207,h368]
  ring

def overlapGW (_k : Cover) (q : ℝ) := intersection LGW LGW q +
    intersection LGW MGW q +
    intersection LGW HGW q +
    intersection MGW LGW q +
    intersection MGW MGW q +
    intersection MGW HGW q +
    intersection HGW LGW q +
    intersection HGW MGW q +
    intersection HGW HGW q

lemma largeGW {q : ℝ} (k : Cover) (hq : 3 ≤ q) : overlapGW k q = 0 := by
  have hz (a b : Cell) (ha : a.hi ≤ 1/8) (hb : 1/23 ≤ b.lo) : intersection a b q = 0 := by
    have hh : a.hi/q ≤ 1/23 := by
      rw [div_le_iff₀ (by linarith : 0 < q)]; linarith
    rw [intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hh.trans (hb.trans (le_max_right ..))))),mul_zero]
  rw [overlapGW,hz LGW LGW,hz LGW MGW,hz LGW HGW,hz MGW LGW,hz MGW MGW,hz MGW HGW,hz HGW LGW,hz HGW MGW,hz HGW HGW] <;>
    norm_num [LGW,MGW,HGW]

def contactGW (k : Cover) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapGW k (p.val^(i+1) : ℕ))

lemma contact_eqGW (k : Cover) (p : Nat.Primes) :
    contactGW k p = log p.val * (overlapGW k p.val + overlapGW k (p.val^2 : ℕ)) := by
  have h : Function.support (fun i : ℕ => overlapGW k (p.val^(i+1) : ℕ)) ⊆
      (↑({0,1} : Finset ℕ) : Set ℕ) := by
    intro i hi
    by_contra hi'
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi'
    have hl : 5 ≤ p.val ^ (i+1) := calc
      5 ≤ (2:ℕ)^3 := by decide
      _ ≤ p.val ^ 3 := Nat.pow_le_pow_left p.prop.two_le _
      _ ≤ p.val ^ (i+1) := Nat.pow_le_pow_right p.prop.pos (by omega)
    have h : 3 ≤ p.val ^ (i+1) := by omega
    exact hi (largeGW k (by exact_mod_cast h))
  rw [contactGW,finsum_eq_sum_of_support_subset _ h]; simp


lemma supportGW (k : Cover) : Function.support (contactGW k) ⊆
    (↑({p₂} : Finset Nat.Primes) : Set Nat.Primes) := by
  intro p hp
  by_contra hn
  have hp₂ : p.val ≠ 2 := fun h => hn (by
    have : p = p₂ := Subtype.ext h
    simp [this])
  have hl : 3 ≤ p.val := by have := p.prop.two_le; omega
  have hl' : 3 ≤ p.val^2 := hl.trans (Nat.le_self_pow (by decide) p.val)
  apply hp
  rw [contact_eqGW,largeGW k (by exact_mod_cast hl),largeGW k (by exact_mod_cast hl'),
    zero_add,mul_zero]

def CGW (k : Cover) := ∑ᶠ p, contactGW k p

lemma C_valGW (k : Cover) : CGW k = 103/3312 * log 2 := by
  rw [CGW,finsum_eq_sum_of_support_subset _ (supportGW k),Finset.sum_singleton,contact_eqGW]
  norm_num [p₂,overlapGW,intersection,LGW,MGW,HGW]
  ring

lemma total_contactGW (K : Type) [Field K] [NumberField K] (k : Cover) :
    Total (fun v : FinPlace K => contactGW k v.resPrime) (CGW k) :=
  total_resPrime K (Finset.finite_toSet _ |>.subset (supportGW k))

end OrderTriple.Energy

namespace OrderTriple
open Real Energy

def Cover.feeGW (k : Cover) : ℝ := (archGW k+CGW k)/(2*RGW k)

lemma fee_eqGW (k : Cover) : (archGW k + CGW k)/(2*RGW k) = k.feeGW := rfl

lemma lx17 : 2833213343/1000000000 ≤ log 17 ∧ log 17 ≤ 2833213346/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 17 1 2833213343 2833213346 (by decide) (by decide +kernel)

lemma lx23 : 3135494214/1000000000 ≤ log 23 ∧ log 23 ≤ 3135494217/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 23 1 3135494214 3135494217 (by decide) (by decide +kernel)

lemma lx31 : 3433987203/1000000000 ≤ log 31 ∧ log 31 ≤ 3433987206/1000000000 := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    enclose 31 1 3433987203 3433987206 (by decide) (by decide +kernel)

lemma fee_upperGW (k : Cover) : k.feeGW < -0.42030 := by
  rw [Cover.feeGW,arch_valGW,C_valGW,R_valGW]
  norm_num
  linarith only [gamma_lower,log_two_lt_d9,log_three_gt_d9,log_five_gt_d9,lx7.1,
    lx13.2,lx17.2,lx23.2,lx31.1]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
Three intervals of orders one, two and one on [8,23).
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def radialGW (φ : K →+* ℂ) (z : K) := log (Bridge.size .square φ (monic z))/2

omit [NumberField K] in
lemma pole_radialGW (φ : K →+* ℂ) (z : K) :
    radialGW φ z = log (Shape.square.Q ((poleMatrix (φ z)) 0))/2 := by
  have he : (fun i => φ (monic z i)) = (poleMatrix (φ z)) 0 := by
    funext i; fin_cases i <;> simp [monic,poleMatrix]
  simp only [radialGW,Bridge.size,he]

omit [NumberField K] in
lemma radial_conjGW (φ : K →+* ℂ) (z : K) :
    radialGW (ComplexEmbedding.conjugate φ) z = radialGW φ z := by
  rw [pole_radialGW,pole_radialGW]
  have hn : ‖2 * conj (φ z) + (Shape.square.e:ℂ)‖ = ‖2 * φ z + (Shape.square.e:ℂ)‖ := by
    simpa [map_ofNat] using Complex.norm_conj (2 * φ z + (Shape.square.e:ℂ))
  simp [Shape.Q,poleMatrix,hn]

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
lemma ideal_frameGW (φ : K →+* ℂ) (z : K) (n : ℕ) :
    ∃ U : Square n, U.IsUpperTriangular ∧
      (∀ i, exp (-logsize (radialGW φ z) i) < ‖U i i‖) ∧
      Good (U * (route n z 1).map φ * lens .square n) 1 := by
  rw [route_at,pole_radialGW]
  let M := poleMatrix (φ z)
  let r := log (Shape.square.Q (M 0))/2
  obtain ⟨A⟩ := orthogonalize Shape.square n (M:=M) (by simp [M,poleMatrix,det_fin_two])
  let c : N n → ℝ := fun _ => 1
  let y := c-logsize r
  refine ⟨scale y * A.changeRow,?_,?_,?_⟩
  · intro i j hj
    rw [scale,diagonal_mul,A.vanishes i j hj,mul_zero]
  · intro i
    rw [scale,diagonal_mul,A.leading,mul_one,gain_norm]
    exact exp_lt_exp.mpr (show -logsize r i < 1-logsize r i by linarith)
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A.changeRow,A.eq,← Matrix.mul_assoc,← scale_add,
    show y + logsize r = c from sub_add_cancel ..]
  exact axis_good A.unity

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}

lemma lens_conjGW (n : ℕ) :
    (lens .square n).map (starRingEnd ℂ) = lens .square n := by
  have he : (plane .square).map (starRingEnd ℂ) = plane .square := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [plane,map_ofNat]
  have hf : (scale (baseLog (n:=n))).map (starRingEnd ℂ) = scale (baseLog (n:=n)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp only [scale,map_apply,diagonal_apply_eq,gain,Complex.conj_ofReal]
    simp [scale,h]
  rw [lens,mapped_mul,rep_map,he,hf]

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def AimGW (z : K) (φ : K →+* ℂ) (M : Matrix (N n) (N n) K) :=
  (∀ i, exp (-logsize (radialGW φ z) i) < ‖φ (M i i)‖) ∧
  Good ((M * route n z 1).map φ * lens .square n) 2

lemma AimGW.conj {M : Matrix (N n) (N n) K} (h : AimGW z φ M) :
    AimGW z (ComplexEmbedding.conjugate φ) M := by
  constructor
  · intro i; rw [radial_conjGW]
    simpa using h.1 i
  have he := h.2.conj
  rw [mapped_mul,lens_conjGW] at he
  exact he

lemma aim_allGW {M : Matrix (N n) (N n) K}
    (h : ∀ v : InfinitePlace K, AimGW z v.embedding M) (φ : K →+* ℂ) : AimGW z φ M := by
  rcases InfinitePlace.embedding_mk_eq φ with he|he
  · rw [← he]; exact h _
  have ht := (h (InfinitePlace.mk φ)).conj
  have hh : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := by ext x; simp
  rw [he,hh] at ht
  exact ht

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
lemma approximate_frameGW [IsTotallyComplex K] (z : K) (n : ℕ) :
    ∃ M : Matrix (N n) (N n) K, M.IsUpperTriangular ∧ ∀ φ, AimGW z φ M := by
  choose U hU hdiag hu using fun v : InfinitePlace K => ideal_frameGW v.embedding z n
  obtain ⟨M,hM,hv⟩ := approximate_upper U hU
  have he (v : InfinitePlace K) : ∀ᶠ k in atTop, AimGW z v.embedding (M k) := by
    have ha : ∀ᶠ k in atTop, ∀ i,
        exp (-logsize (radialGW v.embedding z) i) < ‖v.embedding (M k i i)‖ := by
      refine eventually_all.mpr fun i => ?_
      have ht : Tendsto (fun k => v.embedding (M k i i)) atTop (𝓝 (U v i i)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hv v) i) i
      exact ht.norm.eventually (lt_mem_nhds (hdiag v i))
    have hg : Continuous (fun T : Square n => T * (route n z 1).map v.embedding * lens .square n) :=
      (continuous_id.matrix_mul continuous_const).matrix_mul continuous_const
    have hb := good_limit ((hg.tendsto _).comp (hv v)) (hu v)
    filter_upwards [ha,hb] with k hk hk'
    refine ⟨hk,?_⟩
    rw [mapped_mul]
    exact hk'
  obtain ⟨k,hk⟩ := (eventually_all.mpr he).exists
  exact ⟨M k,hM k,aim_allGW hk⟩

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
structure ReferenceGW (z : K) (n : ℕ) where
  A : Matrix (N n) (N n) K
  upper : A.IsUpperTriangular
  aim : ∀ φ, AimGW z φ A

def chooseRefGW [IsTotallyComplex K] (z : K) (n : ℕ) : ReferenceGW z n :=
  let he := approximate_frameGW z n
  ⟨he.choose,he.choose_spec.1,he.choose_spec.2⟩

namespace ReferenceGW
variable (R : ReferenceGW z n)
def raw := R.A * route n z 1
lemma normalized (φ : K →+* ℂ) : Good (R.raw.map φ * lens .square n) 2 := (R.aim φ).2
lemma unit : IsUnit R.A.det := by
  have he := good_unit _ (R.normalized (Classical.arbitrary _))
  rw [raw,det_mul] at he
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (isUnit_iff_ne_zero.mp he))

def bases (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) : Bases K Gal(K/ℚ) (N n) w :=
  orbitBases R.normalized hc

lemma correct (σ : Gal(K/ℚ)) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) :
    acted σ R.A⁻¹ * (R.bases hc).mat σ * R.raw = route n z σ := by
  change acted σ R.A⁻¹ * (acted σ R.raw * R.raw⁻¹) * R.raw = _
  have hu := good_unit _ (R.normalized (Classical.arbitrary _))
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  unfold acted
  rw [← mapped_mul,raw,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ R.unit,Matrix.one_mul]
  ext i j
  exact (route_apply z σ 1 i j).trans (by rw [mul_one])
end ReferenceGW

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous first columns at two successive frequencies of a prime orbit.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open Real NumberField
open scoped Classical Matrix

variable {p : Nat.Primes} {ι : Type} {F : Fontaine p} {s : ℂ_[p]} {R : F.A}
  {m : ι → ℕ} {i j : ι} {x c d g w : ℝ}

def Duo (F : Fontaine p) (s : ℂ_[p]) (x g : ℝ) : Prop :=
  ∀ R ∈ F.T, VExact p (F.θ R) x → ∃ a b : ℝ,
    (∀ z t, VBound p (first F s (R*z) t) a) ∧
    (∀ z t, first F s (R*z) t = 0 →
      VBound p (first F s (F.frob 1 (R*z)) (F.frob 1 t)) (p.val*b)) ∧
    g ≤ a+b-x

lemma Duo.isolated {a b : ℝ} (ha : One F s x a) (hb : One F s (p.val*x) b) :
    Duo F s x (a+b/p.val) := by
  intro r hr hv
  refine ⟨a+x/2,b/p.val+x/2,ha r hr hv,?_,by linarith⟩
  intro z t _
  have he : VExact p (F.θ (F.frob 1 r)) (p.val*x) := by
    rw [F.frob_teich _ hr,map_pow]
    rw [pow_one]; exact hv.pow p.val
  rw [map_mul,mul_add,mul_div_cancel₀ _ (show (p.val:ℝ) ≠ 0 by exact_mod_cast p.prop.ne_zero),← mul_div_assoc]
  exact hb _ (source_mem F _ hr) he _ _

lemma Duo.silent (F : Fontaine p) (hp : p.val=2) (hs : VBound p s c)
    (hc : 0 ≤ c) (hl : c ≤ 1) : Duo F s 0 (c/2) := by
  intro r _ hv
  refine ⟨0,c/2,fun z t => (iso_first F hs hv z t).mono (by simp [hc]),?_,by linarith⟩
  intro z t he
  have ht : VBound p (F.θ (r*z)) c := by
    rw [eq_neg_of_add_eq_zero_left he]
    simpa using (hs.mul (zero_bound F t)).neg
  have hu : VBound p (F.atShift 1 (r*z)) c := by
    apply (transport F 1 ht).mono
    norm_num [hp,le_min_iff]
    exact ⟨hl,by linarith⟩
  rw [show (p.val:ℝ)*(c/2) = c by rw [hp]; norm_num; ring]
  exact hu.add (by simpa using hs.mul (zero_bound F (F.frob 1 t)))

lemma Duo.play (h : Duo (rebase F (m i)) s x g)
    (hR : R ∈ F.T) (hv : VExact p (F.atShift (m i) R) x) (hm : m j = m i+1) :
    Plays F s R m (bump (once i) j) ((g+x)*threshold p (m i)) := by
  obtain ⟨a,b,ha,hb,he⟩ := h _ (source_mem F _ hR) hv
  have hn : j ≠ i := fun h' => by subst j; omega
  have h₁ : Plays F s R m (once i) (a*threshold p (m i)) := by
    rw [← zero_add (a*_)]
    refine Plays.start.step (by exact Nat.zero_le _) (fun z t _ => ?_)
    rw [Pi.zero_apply,tap_zero]
    exact ha ..
  have ht : b*threshold p (m i) = (p.val*b)*threshold p (m j) := by
    rw [hm,threshold,threshold,pow_add]
    have hp := p.prop.pos
    field_simp
  have hj : once i j = 0 := by simp [once,bump_other _ hn]
  have h₂ : Plays F s R m (bump (once i) j) (a*threshold p (m i)+b*threshold p (m i)) := by
    rw [ht]
    refine h₁.step (by omega) fun z y hz => ?_
    have hi := hz i 0 (by simp [once])
    rw [tap_zero] at hi
    rw [hj,hm,tap_aux]
    exact hb _ _ hi
  apply h₂.lower
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (threshold_pos ..).le

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Order patterns for the three Gaussian intervals. Only singletons and adjacent pairs occur.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

inductive CadenceGW where
  | blank | one | two | three | duo

def CadenceGW.test (C : Fontaine p) (s : ℂ_[p]) : CadenceGW → ℝ → ℝ → Prop
  | .blank => fun _ g => g = 0
  | .one => One C s
  | .two => Two C s
  | .three => Three C s
  | .duo => Duo C s

inductive TraceGW (m : ι → ℕ) (l : ℕ) : CadenceGW → (ι → ℕ) → Prop
  | blank : TraceGW m l .blank 0
  | one (i) : m i = l → TraceGW m l .one (once i)
  | two (i) : m i = l → TraceGW m l .two (twice i)
  | three (i j) : m i = l → m j = l+1 → TraceGW m l .three (Prism.bump (twice i) j)
  | duo (i j) : m i = l → m j = l+1 → TraceGW m l .duo (Prism.bump (once i) j)

variable [Fintype ι] {a : CadenceGW}
lemma TraceGW.play (ht : TraceGW m l a q) (htest : a.test (rebase C l) s x g)
    (hR : R ∈ C.T) (hv : VExact p (C.θ R) x) :
    ∃ z ∈ C.T, VExact p (C.atShift l z) x ∧
      Plays C s z m q (g*threshold p l + (∑ i, (q i:ℝ))*(x*threshold p l)/2) := by
  let y := (C.frob l).symm R
  have hy : y ∈ C.T := C.frob_mem l hR
  have hh : VExact p (C.atShift l y) x := by
    rwa [Fontaine.atShift_apply,show C.frob l y = R from (C.frob l).apply_symm_apply R]
  cases ht with
  | blank =>
    change g = 0 at htest
    exact ⟨y,hy,hh,by simpa [htest] using (Plays.start (F:=C) (s:=s) (R:=y) (m:=m))⟩
  | one i hi =>
    subst l
    refine ⟨y,hy,hh,?_⟩
    rw [sum_orders_one]
    exact (One.play (m:=m) (i:=i) htest hy hh).lower (le_of_eq (by ring))
  | two i hi =>
    subst l
    refine ⟨y,hy,hh,?_⟩
    rw [sum_orders_two]
    exact (Two.play (m:=m) (i:=i) htest hy hh).lower (le_of_eq (by ring))
  | three i j hi hj =>
    subst l
    refine ⟨y,hy,hh,?_⟩
    rw [sum_order_step,sum_orders_two]
    exact (Three.play (m:=m) (i:=i) htest hy hh hj).lower (le_of_eq (by ring))
  | duo i j hi hj =>
    subst l
    refine ⟨y,hy,hh,?_⟩
    rw [sum_order_step,sum_orders_one]
    exact (Duo.play (m:=m) (i:=i) htest hy hh hj).lower (le_of_eq (by ring))

def CadenceGW.list : CadenceGW → ℕ → ℕ
  | .blank => fun _ => 0
  | .one => fun i => if i=0 then 1 else 0
  | .two => fun i => if i=0 then 2 else 0
  | .three => fun i => if i=0 then 2 else if i=1 then 1 else 0
  | .duo => fun i => if i=0 ∨ i=1 then 1 else 0

lemma CadenceGW.after (a : CadenceGW) {n : ℕ} (h : 3 ≤ n) : a.list n = 0 := by
  cases a <;> simp only [list] <;> split_ifs <;> omega

def CadenceGW.pattern (l : ℕ) : CadenceGW → ℕ → ℕ
  | .blank => 0
  | .one => once l
  | .two => twice l
  | .three => Prism.bump (twice l) (l+1)
  | .duo => Prism.bump (once l) (l+1)

lemma CadenceGW.after_start (a : CadenceGW) (l n : ℕ) : a.pattern l (l+n) = a.list n := by
  cases a <;> simp only [pattern,list,once,twice,Prism.bump,Pi.zero_apply] <;> grind

lemma CadenceGW.before_start (a : CadenceGW) {n l : ℕ} (hl : n < l) :
    a.pattern l n = 0 := by
  cases a <;> simp only [pattern,once,twice,Prism.bump,Pi.zero_apply] <;> grind

omit [Fintype ι] in
lemma trace_of_positionsGW (a : CadenceGW) (l : ℕ) (hm : Function.Injective m)
    (hn : ∀ n, 0 < a.list n → ∃ i, m i = l+n) :
    TraceGW m l a (a.pattern l ∘ m) := by
  cases a with
  | blank => exact .blank
  | one =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    rw [CadenceGW.pattern,once_pull hm hi]
    exact .one i hi
  | two =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    rw [CadenceGW.pattern,twice_pull hm hi]
    exact .two i hi
  | three =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    rw [CadenceGW.pattern,bump_pull hm _ hj,twice_pull hm hi]
    exact .three i j hi hj
  | duo =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    rw [CadenceGW.pattern,bump_pull hm _ hj,once_pull hm hi]
    exact .duo i j hi hj

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Isolated readings and the zero-weight test on dyadic orbits.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Real Energy

variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p])


inductive PayGW (k : Cover) : ℝ → ℝ → Prop
  | iso {w g : ℝ} {f h j : ℝ → ℝ}
      (hf : Segment (One F s) w 8 9 f) (hh : Segment (Two F s) w 9 16 h)
      (hj : Segment (One F s) w 16 23 j)
      (hg : g ≤ amount 8 9 f + amount 9 16 h + amount 16 23 j) : PayGW k w g
  | dyad {a b d g : ℝ} (hp : p.val=2)
      (ha : Duo F s 0 a) (hb : Three F s 0 b) (hd : Two F s 0 d)
      (hn : g ≤ 103/3312)
      (hg : g ≤ (1/8-1/9)*a+(1/9-2/23)*b+(2/23-1/16)*d) : PayGW k 0 g

def BGW (_k : Cover) := (log 9-log 8)+2*(log 16-log 9)+(log 23-log 16)

lemma B_valueGW (k : Cover) : BGW k = log 2 + log 23 - 2*log 3 := by
  have h₁ : log 9 = 2*log 3 := by rw [show (9:ℝ)=3^2 by norm_num,log_pow,Nat.cast_ofNat]
  have h₂ : log 16 = 4*log 2 := by rw [show (16:ℝ)=2^4 by norm_num,log_pow,Nat.cast_ofNat]
  have h₃ : log 8 = 3*log 2 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow,Nat.cast_ofNat]
  rw [BGW,h₁,h₂,h₃]
  ring

def scalarGW (k : Cover) (p : Nat.Primes) := overlapGW k p.val + overlapGW k (p.val^2 : ℕ)

lemma scalar_nonnegGW (k : Cover) (p : Nat.Primes) : 0 ≤ scalarGW k p := by
  have h (a b : Cell) (q : ℝ) (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
      0 ≤ intersection a b q :=
    mul_nonneg (mul_nonneg ha hb) (le_max_left ..)
  unfold scalarGW overlapGW; repeat' first | apply add_nonneg | apply h
  all_goals norm_num [LGW,MGW,HGW]

variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {g w c : ℝ} {k : Cover}

lemma envelopeGW (hs : VExact p s c) (hc : 0 ≤ c) (hw : 0 ≤ w) (h : PayGW F s k w g) :
    g ≤ scalarGW k p+BGW k/2*w ∧ g ≤ scalarGW k p+RGW k*c-BGW k/2*w := by
  have hh := scalar_nonnegGW k p
  cases h with
  | iso hf hh' hj hg =>
    obtain ⟨h₁,h₂⟩ := caps_one hs (by norm_num) (by norm_num) hw hf
    obtain ⟨h₃,h₄⟩ := caps_two hs (by norm_num) (by norm_num) hw hh'
    obtain ⟨h₅,h₆⟩ := caps_one hs (by norm_num) (by norm_num) hw hj
    rw [BGW,R_valGW]
    norm_num at h₁ h₂ h₃ h₄ h₅ h₆
    constructor <;> linarith
  | dyad hp _ _ _ hn _ =>
    have he : scalarGW k p = 103/3312 := by
      norm_num [hp,scalarGW,overlapGW,intersection,LGW,MGW,HGW]
    rw [he,R_valGW]
    constructor <;> linarith

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
Three intervals of orders one, two and one on [8,23).
-/
noncomputable section
namespace OrderTriple.Quadratic
open NumberField OAI.NumberTheory.Beal.Cyclic
variable {K : Type} [Field K] [NumberField K]

structure ReadyGW (y : Fin 2 → K) : Prop where
  cube : ∃ w : K, Shape.hex.Root w
  two : ∃ a : K, a^2 = 2
  split : ∀ [IsGalois ℚ K], Nonempty (Split (y 1 / y 0))

end OrderTriple.Quadratic

namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
variable {K : Type} [Field K] [NumberField K]

lemma penalty_nonnegGW (A : Flag) : 0 ≤ Shape.square.penalty A := by
  rw [Shape.penalty_eq,Shape.Q_alpha]
  apply div_nonneg _ (by norm_num)
  apply log_nonneg
  rw [one_le_div Shape.square.D_pos]
  have hq : (0:ℤ) < (A.α 0)^2 + (A.α 1)^2 := by
    by_cases h : A.α 0 = 0
    · have h₁ : A.α 1 ≠ 0 := by
        intro hh
        exact A.α_ne_zero (R:=ℤ) (by ext i; fin_cases i <;> simp [h,hh])
      rw [h]; simpa using sq_pos_of_ne_zero h₁
    nlinarith [sq_pos_of_ne_zero h,sq_nonneg (A.α 1)]
  have h₁ : (1:ℝ) ≤ (A.α 0:ℝ)^2 + (A.α 1:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ (A.α 0)^2 + (A.α 1)^2 by omega)
  have h₂ := Shape.square.D_sq
  norm_num [Shape.e] at h₂ ⊢
  nlinarith

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Column Energy
variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K} {w r : ℝ} {A : Flag}

lemma aligned_eqGW {A A' : Flag} (h : Aligned A A') (y : Fin 2 → K) (v : FinPlace K) :
    depth A y v = depth A' y v ∧ Shape.square.penalty A = Shape.square.penalty A' := by
  rcases h with h|h
  · simp only [depth,Flag.cross,Shape.penalty,h,and_self]
  have he : A.cross y = -(A'.cross y) := by
    simp only [Flag.cross,h,Pi.neg_apply,Int.cast_neg]
    ring
  rw [depth,depth,he,v.abv.map_neg]
  exact ⟨rfl,by simp [Shape.penalty,h]⟩

def AcceptGW (k : Cover) (y : Fin 2 → K) (v : FinPlace K) (w r : ℝ) (A : Flag) : Prop :=
  0 ≤ w ∧ A.pivot y ≠ 0 ∧ VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayGW F (v.embedding (A.slope y)) k w
      ((r + contactGW k v.resPrime/2)/lp v + Shape.square.penalty A*w)

lemma val_slopeGW (hn : A.cross y ≠ 0) (hh : AcceptGW k y v w r A) :
    VExact v.resPrime.val (v.embedding (A.slope y)) (depth A y v/lp v) := by
  obtain ⟨_,hp,hv,_⟩ := hh
  have he : ‖v.embedding (A.slope y)‖ ≤ 1 := by simpa [VBound] using hv
  rw [v.norm_embedding,Flag.slope,map_div₀,
    div_le_iff₀ (v.abv.pos hp),one_mul] at he
  have hn' : v.embedding (A.slope y) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hn hp)
  have hl : -log ‖v.embedding (A.slope y)‖ = depth A y v := by
    rw [depth,delta,v.norm_embedding,Flag.slope,map_div₀,log_div (v.abv.pos hn).ne'
      (v.abv.pos hp).ne',A.max_abv_eq,max_eq_left he]
    ring
  rw [← hl]
  exact VExact.of_log hn'

lemma local_capsGW (hn : A.cross y ≠ 0) (h : AcceptGW k y v w r A) :
    r ≤ contactGW k v.resPrime/2 + Column.BGW k/2*(w*lp v) - Shape.square.penalty A*(w*lp v) ∧
    r ≤ contactGW k v.resPrime/2 + RGW k*depth A y v - Column.BGW k/2*(w*lp v) -
      Shape.square.penalty A*(w*lp v) := by
  obtain ⟨F⟩ := Jets.nonempty_fontaine v.resPrime
  have hs := (val_slopeGW hn h).coe
  have hp := lp_pos v
  obtain ⟨hu,hv⟩ := envelopeGW hs (hs.bound_iff.mp h.2.2.1.coe) h.1 (h.2.2.2 F)
  have he : contactGW k v.resPrime = lp v*scalarGW k v.resPrime := contact_eqGW k _
  have hu' := mul_le_mul_of_nonneg_right hu hp.le
  have hv' := mul_le_mul_of_nonneg_right hv hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu' hv'
  rw [sub_mul,add_mul,mul_assoc (RGW k),div_mul_cancel₀ _ hp.ne'] at hv'
  rw [he] at hu' hv' ⊢
  constructor <;> linarith only [hu',hv']

end OrderTriple.Mass
end

noncomputable section
namespace OrderTriple.Mass
open Real Energy Column

lemma base_nonnegGW (k : Cover) : 0 ≤ BGW k := by
  rw [B_valueGW]
  linarith only [log_two_gt_d9,lx23.1,log_three_lt_d9]

lemma scalar_boundGW (k : Cover) : CGW k - BGW k*RGW k ≤ archGW k := by
  have hΓ : Γ ≤ 2.8 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  rw [C_valGW,R_valGW,B_valueGW,arch_valGW]
  linarith only [hΓ,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_five_lt_d9,lx7.2,lx13.1,lx17.1,lx23.1,lx31.2]

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Energy Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : Cover} {v : FinPlace K}

def BalancedGW (k : Cover) (f : FinPlace K → Flag) (w : FinPlace K → ℝ) : Prop :=
  ∀ A : Flag, wsum (excess A f w) < RGW k

lemma column_boundGW (A : Flag) (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w : FinPlace K → ℝ} {r : ℝ}
    (h : AcceptGW k y v (w v) r (f v)) :
    r ≤ contactGW k v.resPrime/2 + RGW k*depth A y v -
      (Column.BGW k/2+Shape.square.penalty A)*excess A f w v := by
  obtain ⟨h₁,h₂⟩ := local_capsGW (nonzero _ h₀ hi) h
  rw [excess]
  split
  next h =>
    rw [(aligned_eqGW h y v).1,(aligned_eqGW h y v).2]
    linarith only [h₂]
  have hw := mul_nonneg h.1 (lp_pos v).le
  linarith only [h₁,mul_nonneg (mass_posGW k).le (depth_nonneg A (nonzero A h₀ hi) v),
    mul_nonneg (penalty_nonnegGW A) hw, mul_nonneg (penalty_nonnegGW (f v)) hw]

lemma unbalancedGW (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w r : FinPlace K → ℝ} {T : ℝ}
    (hw : w.HasFiniteSupport) (hr : Total r T) (h : ∀ v, AcceptGW k y v (w v) (r v) (f v))
    (hu : ¬BalancedGW k f w) : T ≤ RGW k * (ht .square y/2) + archGW k/2 := by
  unfold BalancedGW at hu
  push Not at hu
  obtain ⟨A,hA⟩ := hu
  have hx := total_wsum' (f:=excess A f w) (by
    filter_upwards [(total_wsum hw).eventually] with v hv
    simp [excess,hv])
  have hy : y ≠ 0 := fun e => h₀ (by rw [e]; rfl)
  obtain ⟨D,hD,hd⟩ := total_depth .square A (nonzero A h₀ hi) hy
  have hs := hr.le ((((total_contactGW K k).div 2).add (hD.mul (RGW k))).sub
    (hx.mul (Column.BGW k/2 + Shape.square.penalty A))) (fun v => column_boundGW A h₀ hi (h v))
  have hm := mul_le_mul_of_nonneg_left hd (mass_posGW k).le
  have hp := mul_le_mul_of_nonneg_left hA
    (add_nonneg (div_nonneg (base_nonnegGW k) (by norm_num : (0:ℝ) ≤ 2)) (penalty_nonnegGW A))
  linarith only [scalar_boundGW k,hs,hm,hp]

end OrderTriple.Mass
end
