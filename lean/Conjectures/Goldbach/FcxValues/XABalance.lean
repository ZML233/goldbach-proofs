import Conjectures.Goldbach.FcxValues.XAProfile
import Conjectures.Goldbach.FcxValues.XASpectrum
import Conjectures.Goldbach.FcxValues.XAComparison
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.XABalance.
-/

/-
SPDX-License-Identifier: Apache-2.0
Mass and autocorrelations of the two bands.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
def baseFnXA (k : CoverXA) (t : ℝ) := (Column.multiplicityXA k t : ℝ)

lemma low_coreXA : inCoreWide LXA := by norm_num [inCoreWide,LXA]

lemma high_coreXA : inCoreWide HXA := by norm_num [inCoreWide,HXA]

lemma base_cellXA (k : CoverXA) (ht : 0 < t) : baseFnXA k t = cell LXA t + cell HXA t := by
  rw [cell_val _ (by norm_num [LXA]) (by norm_num [LXA]) ht,
    cell_val _ (by norm_num [HXA]) (by norm_num [HXA]) ht]
  norm_num [baseFnXA,Column.multiplicityXA,LXA,HXA]
  split_ifs <;> norm_num <;> grind

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
lemma base_pairXA (k : CoverXA) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d) (hr : 0 < r) :
    Scored c d (fun t => baseFnXA k t * (baseFnXA k (t/r) + baseFnXA k (r*t) / r))
      (2*overlapXA k r) := by
  have h := (((paired_cellWide hc h₁ hd low_coreXA LXA hr).add
      (paired_cellWide hc h₁ hd low_coreXA HXA hr)).add
      (paired_cellWide hc h₁ hd high_coreXA LXA hr)).add
      (paired_cellWide hc h₁ hd high_coreXA HXA hr)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [overlapXA]; ring
  intro t ht
  have hp := hc.trans_le ht.1
  rw [base_cellXA k hp,base_cellXA k (div_pos hp hr),base_cellXA k (mul_pos hr hp)]
  ring

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma jump_contactXA (p : Nat.Primes) (k : CoverXA) (hN : 4 ≤ N) :
    log p.val * ∑ j ∈ jumps p N, Energy.overlapXA k (p.val^j:ℕ) = Energy.contactXA k p := by
  let S := (jumps p N).image Nat.pred
  have hh : Function.support (fun i : ℕ => Energy.overlapXA k (p.val^(i+1):ℕ)) ⊆ ↑S := by
    intro i hi
    have hle : p.val^(i+1) ≤ 4 := by
      by_contra! h
      exact hi (Energy.largeXA k (by exact_mod_cast (show 4 ≤ p.val^(i+1) by omega)))
    exact mem_image.mpr ⟨i+1,jumps_mem.mpr ⟨by omega,hle.trans hN⟩,rfl⟩
  rw [Energy.contactXA,finsum_eq_sum_of_support_subset _ hh]
  unfold S
  rw [sum_image]
  · exact congrArg (log p.val * ·) (sum_congr rfl fun j hj => by
      rw [show j.pred + 1 = j from Nat.succ_pred_eq_of_pos (jumps_mem.mp hj).1])
  intro i hi j hj he
  exact (Nat.succ_pred_eq_of_pos (jumps_mem.mp hi).1).symm.trans
    ((congrArg Nat.succ he).trans (Nat.succ_pred_eq_of_pos (jumps_mem.mp hj).1))

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def baseSignalXA (k : CoverXA) (t : ℝ) : UnitsM M → ℝ := fun _ => baseFnXA k t

lemma base_readXA (k : CoverXA) (p : Nat.Primes) (j : UnitsM M) (hc : 0 < c)
    (h₁ : c ≤ 1) (hd : 32 ≤ d) (hN : 4 ≤ N) :
    Scored c d (fun t => baseFnXA k t * readPrime p N (baseSignalXA k) t j)
      (-(2*Energy.contactXA k p)) := by
  have hr (i : ℕ) : 0 < ((p.val^i:ℕ):ℝ) := by exact_mod_cast pow_pos p.prop.pos i
  have h := (Scored.sum (jumps p N) (fun i _ => base_pairXA k hc h₁ hd (hr i))).scale (-log p.val)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [← mul_sum,← jump_contactXA p k hN]; ring
  intro t _
  unfold readPrime down up baseSignalXA
  simp only [extend_flat,sub_self,mul_zero,zero_sub,← mul_sum]
  ring

omit [Fintype α] [IsGalois ℚ K] in
lemma base_encXA {q : α → ℕ} {k : CoverXA} (hζ : IsPrimitiveRoot ζ M)
    (he : Graph.DepictsXA f q k) :
    Encoded f hζ (fun i _ => (q i:ℝ)) (baseSignalXA k) where
  atBand i t ht := by funext σ; simp [baseSignalXA,baseFnXA,he.val i t ht]
  away t _ ho := by
    have he' : Column.multiplicityXA k t = 0 := by
      by_contra! h
      exact (not_exists.mpr ho) (he.cover t (Nat.pos_of_ne_zero h))
    funext j; simp [baseSignalXA,baseFnXA,he']

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma base_totalXA (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    {q : α → ℕ} {k : CoverXA} (he : Graph.DepictsXA f q k) :
    localForm A F hζ (fun i _ => q i) (fun i _ => q i) =
      Module.finrank ℚ K * (-(2 * Energy.contactXA k v.resPrime)) := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_spanWide f
  obtain ⟨N,hN⟩ := exists_nat_ge (max (d/c) 4)
  have hn' := (div_le_iff₀ hf.start).mp ((le_max_left _ _).trans hN)
  have h4 : 4 ≤ N := by exact_mod_cast ((le_max_right _ _).trans hN)
  have hb := base_encXA hζ he
  have h := score_prime A F hf hn' hb hb.records
  have hl (σ : Gal(K/ℚ)) (_ : σ ∈ univ) := base_readXA k v.resPrime (shade hζ σ) hf.start hc hd h4
  apply h.unique
  have hh := Scored.sum univ hl
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at hh
  exact hh

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open OrderTriple.Graph Module
include hζ in
lemma base_debitXA (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime)
    {q : α → ℕ} {k : CoverXA} (he : Graph.DepictsXA f q k) :
    finrank ℚ K * (Energy.contactXA k v.resPrime/2) + residualBase A F q =
      levy v F * (finrank ℚ K * squareR f q)/2 := by
  let a : Profile K α := fun i _ => q i
  have ht := base_totalXA A F hζ he
  change localForm A F hζ a a = _ at ht
  have hi : inner f a a = finrank ℚ K * squareR f q := by
    simpa only [inner,mass,a,sq] using flat_square K f q
  have hl := local_uniform A F hζ (fun i => (q i:ℝ))
  change localForm A F hζ a a = 2 * levy v F * inner f a a - raw A F a a at hl
  rw [hl,hi,raw_match] at ht
  change 2 * levy v F * _ - 2 * A.contact (F.prism K) (allBranches K q) = _ at ht
  have hd : (F.prism K).diag 0 = levy v F * finrank ℚ K := by
    rw [levy,div_mul_cancel₀ _ (by exact_mod_cast finrank_pos.ne')]
  rw [residualBase,hd]
  linear_combination ht/4

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Energy

lemma base_measureXA (k : CoverXA) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 32 ≤ d) :
    Scored c d (baseFnXA k) (RXA k) := by
  exact ((cell_measureWide hc h₁ hd low_coreXA (by norm_num [LXA])).add
      (cell_measureWide hc h₁ hd high_coreXA (by norm_num [HXA]))).congr (by linarith)
        fun _ ht => (base_cellXA k (hc.trans_le ht.1)).symm

lemma depicts_massXA {q : α → ℕ} {k : CoverXA} (he : Graph.DepictsXA f q k) (hs : Apart f) :
    Graph.weightR f q = RXA k := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_spanWide f
  have h := score_partition hf (y:=fun i => (q i:ℝ)) (Y:=baseFnXA k) hs
    (fun i t ht => by rw [baseFnXA,he.val i t ht]) (by
      intro t _ hh
      have he' : Column.multiplicityXA k t = 0 := Nat.eq_zero_of_not_pos
        fun h => (not_exists.mpr hh) (he.cover t h)
      simp [baseFnXA,he'])
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (h.unique (base_measureXA k hf.start hc hd))

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Geometric comparison for tariffs with the two frequency intervals.
Adapted for the interval [2,5) and [5,8) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include OldMarkers2, Ledger2, GraphBalance, OldMarkers, GraphBalance2, Lengths2.
-/

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar Bridge
open OrderTriple.Press OrderTriple.Scale Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
    {v : FinPlace K} {κ w₀ t : ℝ} {E : EndowmentXA K} {g : Rate}
    {c : D × Channel P rank → ℝ} {C : PriceSystem K}

local instance : Costs := Cone.costs
local instance : Bose := bose

lemma ordinary_lossXA (hk : 0 < κ) (hv : E.w v = 0)
    (hs : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, Allow C v κ t m s (exp (g.r 100010)) (g.r 4) (c i) (V i))
    (hu : Tiers w₀ U u) (hd : ∀ i, d i + U ≤ g.r 60004)
    (he : Limit g 1 (Module.finrank ℚ K)) :
    q*I.mass*((∑ i, c i) - Fintype.card (D × Channel P rank)*(t*g.r 170000)) ≤
      loss V M L m s U d u κ C v (E.flag v) := by
  have hb : ∀ i : D × Channel P rank, paired d (heat (P:=P) U u) i ≤ g.r 60004 := by
    rintro ⟨i,j|j⟩
    · exact hd i
    exact le_trans (add_le_add le_rfl
      ((le_add_of_nonneg_right hu.pos.le).trans (hu.bound j.1))) (hd i)
  rw [loss]
  refine (exponent_saving h profiles hk hs hb he (M ⊗ₖ diff L)).trans
    (sub_le_sub le_rfl ?_)
  change (C.W v κ).cost _ ≤ (C.W v κ).cost (primeTest V M (diff L) m s d (heat U u))
  rw [base_test,flag_test]
  exact (coords V M d u).free (f:=E.flag) (v:=v) hk C _ (by simp [EndowmentXA.flag,Task.setWeights,hv])

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame OrderTriple.Column
variable [LinearOrder H] {α : Type} [Fintype α]
    {v : FinPlace K} {f : α → Band} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {q : α → ℕ} {O : H → Orders K α} {d : 𝓞 K} {x : Fin 2 → 𝓞 K}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {g : ℝ} {C : Fontaine v.resPrime}
open OrderTriple.Mass OrderTriple.Energy Cyclic Weighted Cyclic.Bridge
variable {E : EndowmentXA K} {r : FinPlace K → ℝ}

namespace EndowmentXA

def principal (E : EndowmentXA K) (r : FinPlace K → ℝ) (v : FinPlace K) :=
  (r v + Energy.contactXA E.cover v.resPrime/2)/lp v + Shape.hex.penalty (E.f v)*E.w v

lemma normal (E : EndowmentXA K) : E.y 0 * E.z = E.y 1 := mul_div_cancel₀ _ E.first

lemma lift_point (E : EndowmentXA K) :
    ∃ x : Fin 2 → 𝓞 K, x 0 ≠ 0 ∧ (x 0:K)*E.z = x 1 := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) E.y
  choose y hy using hd
  have he (j) : (y j:K) = (d.val:K)*E.y j := hy j
  refine ⟨y,?_,?_⟩
  · have hz := mul_ne_zero (show (d.val:K) ≠ 0 by
      exact_mod_cast nonZeroDivisors.coe_ne_zero d) E.first
    rw [← he] at hz
    exact_mod_cast hz
  rw [he,he,mul_assoc,normal]

lemma recenter (h : AcceptXA E.cover E.y v (E.w v) (r v) (E.f v))
    (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) :
    (E.flag v).pivot (position x) ≠ 0 ∧
      ∀ C : Fontaine v.resPrime,
        PayXA C (emb v 1 ((E.flag v).slope (position x))) E.cover (E.w v) (E.principal r v) := by
  have h₁ : position x 0 ≠ 0 := by unfold position; exact_mod_cast h₀
  change position x 0 * E.z = position x 1 at he
  have hp : (E.flag v).pivot E.y ≠ 0 := h.2.1
  rw [pivot_monic E.normal] at hp
  refine ⟨by rw [pivot_monic he]; exact mul_ne_zero h₁ (right_ne_zero_of_mul hp),?_⟩
  rw [slope_monic he h₁,← slope_monic E.normal E.first]
  exact h.2.2.2

end EndowmentXA

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Atlas Jets Jets.Prism Jets.Frame OrderTriple.Column
variable [LinearOrder H] {α : Type} [Fintype α]
    {v : FinPlace K} {f : α → Band} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {q : α → ℕ} {O : H → Orders K α} {d : 𝓞 K} {x : Fin 2 → 𝓞 K}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {g : ℝ} {C : Fontaine v.resPrime}
open OrderTriple.Mass OrderTriple.Energy Cyclic Weighted Cyclic.Bridge
variable {E : EndowmentXA K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K] 
    (hpay : ∀ v, AcceptXA E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsXA f q E.cover) (hf : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j)

def SelectedXA (E : EndowmentXA K) (r : FinPlace K → ℝ) (q : α → ℕ)
    (x : Fin 2 → 𝓞 K) (v : FinPlace K) (M : Mosaic v.resPrime f) :=
  ∃ hp : (E.flag v).pivot (position x) ≠ 0,
    Nonempty (Portfolio (ground v) M q hp (E.principal r v))

include hpay hs hf in
lemma select_portfolioXA (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) (v : FinPlace K) :
    ∃ M : Mosaic v.resPrime f, SelectedXA E r q x v M := by
  obtain ⟨hp,hp'⟩ := EndowmentXA.recenter (hpay v) h₀ he
  obtain ⟨M,hM⟩ := portfolioXA hp hs (uniform_coherent _) (E.pos v) rfl (hp' (ground v)) hf
  exact ⟨M,hp,hM⟩

variable [DecidableEq P]
lemma chosen_ordersXA
    (T : ∀ i τ, Adapted L E.z τ (w i τ) (demand rank q O i τ))
    (hw : ∀ i τ j, w i τ j ≤ N₀) (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1)
    (hv : Available v ((ground v).prism K)) (hM : SelectedXA E r q x v M) :
    Late ((ground v).prism K) f w N₀ L (E.flag v) M.base
      (fun u => netAt T M (ground v) (E.flag v) N₀ (E.principal r v) +
        obligation f (demand rank q O) u) := by
  obtain ⟨d,hd,J,hJ⟩ := factor_boards h₀ he T
  obtain ⟨_,⟨D⟩⟩ := hM
  exact net_bid J T hJ h₀ hd hw he D hv

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentXA K} {A₁ : TariffXA E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
def extraOrderXA (A₁ : TariffXA E G rank) (h : H) : Orders K α :=
  fun i τ => A₁.offset h (A₁.residue τ) i

omit [LinearOrder H] [Fintype H] in
lemma tariffsXA (A₁ : TariffXA E G rank) :
    A₁.orders = demand rank A₁.base (extraOrderXA A₁) := rfl

variable [IsGalois ℚ K]
local instance : Costs := Cone.costs
local instance : Bose := bose
def scoreXA (ho : Organized R E.z Y sym A₁.orders)
    (M : Mosaic v.resPrime (tile G A₁.origin)) (r : FinPlace K → ℝ) :=
  netAt (q:=A₁.base) (O:=extraOrderXA A₁) ho M (ground v) (E.flag v) (Fintype.card T.Loc)
    (E.principal r v)

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffXA E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
def MatchesXA (a : TariffXA E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  volumes G a.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1

omit [DecidableEq J] [LinearOrder H'] in
lemma remove_widthXA (a : TariffXA E G rank) (X : Tensor.RowData K (Channel J rank))
    (hm : MatchesXA a Y sym) (W : ℝ) (m : ℕ) :
    Graph.saving G a.orders X a.discount (finrank ℚ K*(W-log m)) +
      volumes G a.origin Y (Graph.symbols rank sym)*W =
    Graph.saving G a.orders X a.discount 0 +
      log m * volumes G a.origin Y (Graph.symbols rank sym) := by
  have he : ∀ x : ℝ, Graph.saving G a.orders X a.discount x =
      Graph.saving G a.orders X a.discount 0 - (∑ i : BlockIndex rank, a.discount i.1)*x := by
    intro x
    rw [Graph.saving,Graph.saving,Finset.sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he,show volumes G a.origin Y (Graph.symbols rank sym) = finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1 from hm]
  ring

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Cascade
open Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K]
open Cyclic OrderTriple.Graph
lemma supply_denseXA (E : EndowmentXA K) (τ : K →+* ℂ) : DenseRange (intEmb τ) := by
  obtain ⟨w,hw⟩ := E.ready.cube
  obtain ⟨a,ha⟩ := E.ready.two
  have hw' : w^2+w+1=0 := by simpa [Shape.Root,Shape.e] using hw
  have hx : w^3=1 := by linear_combination (w-1)*hw'
  have hw₀ : IsIntegral ℤ w := IsIntegral.of_pow (by decide : 0 < 3)
    (hx.symm ▸ isIntegral_one)
  have ha₀ : IsIntegral ℤ a := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [ha,show (2:K) = 1+1 by ring]
    exact isIntegral_one.add isIntegral_one)
  have ht : (τ a)^2=2 := by rw [← map_pow,ha,show (2:K) = 1+1 by ring,map_add,map_one]; ring
  have hi : (τ w).im ≠ 0 := by
    intro he
    have hc := congrArg Complex.re (congrArg τ hw')
    simp [pow_two,he] at hc
    nlinarith [sq_nonneg ((τ w).re+1/2)]
  intro x
  exact full_plane (intEmb τ).range ⟨(⟨a,ha₀⟩ : 𝓞 K),rfl⟩ ht
    ⟨(⟨w,hw₀⟩ : 𝓞 K),rfl⟩ hi x

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} (a₀ : TariffXA E G rank) (sym : J → Fin (n+1))
    (R' : Forms K J rank) {d : H' → ℝ}
open Spectral
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

include hp hx in
theorem compare_trialXA [IsGalois ℚ K] (ht : Stage G Y n g F.ε a₀.origin)
    (hg : Tiers w₀ U' d) (hw : 1 ≤ w₀) (hf : Formula L.C)
    (ho : Organized R' E.z Y sym a₀.orders)
    (m : ℕ) (S' : Finset (FinPlace K)) (hS : E.includes S') :
    let Q := Reduction.current L.office X' a j (Graph.symbols rank sym)
    let p := Tensor.raised L.floor X'.depth
    let κ := V.graphDilation a j a₀.origin
    (∑ v ∈ S', v.place.weight * loss Q X'.mat R' m L.top U' p d κ L.C v (E.flag v)) ≤
      discounted Q X'.mat R' m L.top U' p d L.C a₀.discount +
        billTotal L X' a (Graph.symbols rank sym) a₀.origin := by
  have hr := hp.ready (Nat.zero_le _)
  have hk : 0 < V.graphDilation a j a₀.origin := exp_pos _
  have hb := current_supply (s:=sym) (L':=R') (m:=m) (c₀:=j) (t:=d)
    L hk profiles hx hr.sign hr.pad (hg.pos.le.trans hg.top)
    (hr.range 0 (Nat.zero_le _)).height
  refine hb.comparisonXA hg hw (fun i => hx.floor.le.trans (hx.height i).1) a₀
    (V.dilation_folds a j a₀.origin) ho hk (fun i => ?_) hp.low L.C _ ?_ S' hS
  · exact (L.unit _ _ _).pure
  intro d' hd' _
  obtain ⟨b,t,hb',ht',hh⟩ := paid_capture hp ht j hx sym m R'
  exact joint_budget _ hd' hk hf hb' ht' hh

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}

include hp h hs hf se in
lemma old_lossXA (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
    (hv : g.r 2 ≤ log v.resPrime.val) (hS : E.includes S₀) :
    let sym' := Graph.symbols rank sym
    let p := Tensor.raised L.floor X'.depth
    q*I.mass*((∑ i, currentRefund L X' a j sym' z v i) -
      Fintype.card (A' × Channel J rank)*(fraction g v.resPrime*g.r 170000)) ≤
      loss (Reduction.current L.office X' a j sym') X'.mat R' (D^m) L.top U' p d
        (V.graphDilation a j z) L.C v (E.flag v) := by
  have hr := fraction_range g v.resPrime
  exact ordinary_lossXA _ _ _ _ _ _ _ _ (exp_pos _) (hS _ (hf.free _ hv).1)
    ⟨hr.1.le,hr.2⟩ (current_allowance hp hs j h hf se (Graph.symbols rank sym) hm hv)
    hg (h.bound hp) hp.coeff.degree

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp hs h hf se hb in
lemma large_primesXA (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
    (hS : E.includes S₀) :
    let sym' := Graph.symbols rank sym
    let p := Tensor.raised L.floor X'.depth
    let Q := Reduction.current L.office X' a j sym'
    ∃ S₁ : Finset (FinPlace K), Disjoint S₀ S₁ ∧
      billTotal L X' a sym' z - terminal L X' a sym' z -
        q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) ≤
      ∑ v ∈ S₁, v.place.weight * loss Q X'.mat R' (D^m) L.top U' p d
        (V.graphDilation a j z) L.C v (E.flag v) := by
  obtain ⟨Q,hQ,hq,hw⟩ := old_pool hp.toPlaced h.level j hf.size hf.estimate
  have hv (v : FinPlace K) (hv : v ∈ places K Q) := hQ _ (mem_places.mp hv)
  have ht := all_balance hp hs h.level j hf (Graph.symbols rank sym) hb
    (P':=Q) (fun x p h => hq p ⟨x,h⟩) X'
  refine ⟨places K Q,Finset.disjoint_left.mpr fun {v} he hu =>
    (hf.free v (hv v hu)).1 he,?_⟩
  exact aggregate (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)
    hw ht (fun v hu => old_lossXA hp hs j h hf se sym R' hg hm (hv v hu) hS)

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp h se hb in
lemma restricted_comparisonXA (a₀ : TariffXA E G rank) (ht : Stage G Y n g F.ε a₀.origin)
    (hg : Tiers w₀ U' d) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (ho : Organized R' E.z Y sym a₀.orders)
    (hm : m ≤ 2*g.n 50000) (hS : E.includes S₀) (hw' : Wide G a₀.origin S₀ g) :
    let sym' := Graph.symbols rank sym
    let Q := Reduction.current L.office X' a j sym'
    let p := Tensor.raised L.floor X'.depth
    let κ := V.graphDilation a j a₀.origin
    (∑ v ∈ S₀, v.place.weight * loss Q X'.mat R' (D^m) L.top U' p d κ L.C v (E.flag v)) ≤
      discounted Q X'.mat R' (D^m) L.top U' p d L.C a₀.discount +
        terminal L X' a sym' a₀.origin +
        q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) := by
  obtain ⟨S₁,hn,h₁⟩ := large_primesXA hp ht j h hw' se sym R' hb hg hm hS
  have hs' : E.includes (S₀∪S₁) := fun v hv =>
    hS v (fun h => hv (mem_union_left _ h))
  have hc := compare_trialXA hp j h.toPrimed a₀ sym R' ht hg hw hF ho (D^m) _ hs'
  dsimp only at hc ⊢
  rw [sum_union hn] at hc
  linarith only [h₁,hc]

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffXA E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesXA A₁ Y sym)

include ch hb ho ht hd in
lemma Checked.width_rebateXA :
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) ≤
      q*I.mass*Fintype.card A'*((𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount
        (L.office.total (stepAt D g i) X')) + g.r (-35)) := by
  have hc := credit_bound ho V.room.empty hb.mat hb.rank_eq ch.cal.entry
  have hf : Falling R₁.rank (heat U' (d-A₁.discount)) U' := by
    rw [hb.rank_eq]
    exact ht.rebate _ _ hd
  exact ch.refund hf (fun y => forecast_sub _ _ _ _ _ hb.depth A₁.discount_pos hc)

include ch hm in
omit [Nonempty A'] in
lemma Checked.width_freeXA :
    (𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount (L.office.total (stepAt D g i) X')) +
      volumes G A₁.origin Y (Graph.symbols rank sym) * L.office.meanWidth X' =
    Graph.saving G A₁.orders R₁ A₁.discount 0 +
      (𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have hh := expect_congr (s:=univ) (t:=univ) rfl
    (fun i _ => remove_widthXA A₁ R₁ hm (L.office.meanWidth X') (stepAt D g i))
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const] at hh
  simp only [ch.short.width]
  exact hh

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffXA E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesXA A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable (hv' : ∀ v ∈ places K Q, Payable (U':=U') (B v) Y sym (R₂ v) D g (t₀ v))
    (hf' : Remote g) (hz : Limit g 1 (exp (-z)))

def advantageXA (B : ∀ v : FinPlace K, Bank G z v) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (A₁ : TariffXA E G rank) (d : H' → ℝ)
    (R₁ : Tensor.RowData K (Channel J rank))
    (R₂ : FinPlace K → Tensor.RowData K (Channel J rank))
    (t₀ : FinPlace K → ℝ) (Q : Finset Nat.Primes) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((B v).deposits Y (Graph.symbols rank sym) + t₀ v -
      (Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d))

include ch hb ho ht hD hv hv' hf' hz se in
lemma Checked.lowerXA [Nonempty J] :
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G z Y (Graph.symbols rank sym)) +
      advantageXA B Y sym A₁ d R₁ R₂ t₀ Q - supportWeight K Q*g.r (-30)) ≤
      ∑ v ∈ places K Q, v.place.weight *
        meanGap L X' a j (Graph.symbols rank sym) z v R₁ (R₂ v) := by
  refine sum_balances hD B Y (Graph.symbols rank sym) g t₀
    (fun v => Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d) _ _ ?_
  intro v hv₀
  obtain ⟨hc,hs,u,hu,hg,l,hl,h⟩ := hv' v hv₀
  have hm := hv v hv₀
  have hd := credit_bound ho V.room.empty hb.mat hb.rank_eq ch.cal.entry
  have he : v.resPrime.val ∣ D := (prime_factor hv₀).trans hD.symm.dvd
  refine ch.loss (s:=sym) (e:=Sum.inl) (R':=R₂ v) se (fun _ => rfl) he hu hg hl h hf' hz hc hs ?_
  intro y
  exact
    forecast_mixed R₁ (R₂ v) d U' y (E.flag v) hb.depth hm.depth (hb.lengths hm)
      (fun i => ht.pos.le.trans (ht.bot i)) hd

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffXA E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesXA A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)

include ch hb ho ht hv hbal hst hw hF hS hw' se in
omit [Nonempty A'] in
lemma Checked.upper_meanXA :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) +
      terminal L X' a (Graph.symbols rank sym) A₁.origin +
      q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have he (i : Fin (g.n 50000)) := restricted_comparisonXA ch.mount j ch.short se sym R
    hbal A₁ hst ht hw hF ho (m:=i.val+1) (by omega) hS hw'
  have hg := expect_le_expect (s:=univ) fun i _ => he i
  dsimp only [meanGap,meanCut] at hg ⊢
  rw [expect_sum_comm,expect_add_distrib,expect_add_distrib,Fintype.expect_const,
    Fintype.expect_const] at hg
  simp only [hb.mat,hb.depth,stepAt,Ladder.prefixList]
  refine le_trans (sum_le_sum ?_) hg
  intro v hx
  rw [mul_expect,(hv v hx).mat,(hv v hx).depth]
  exact le_rfl

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentXA K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffXA E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesXA A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)

include ch hb ho ht hd hm hv hbal hst hw hF hS hw' se in
lemma Checked.upperXA :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) +
       (Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin F.ε Y (Graph.symbols rank sym)) +
        (g.r (-35)+Fintype.card (Channel J rank)*g.r (-1000000))) := by
  have h₁ := ch.upper_meanXA se hb ho ht hv hbal hst hw hF hS hw'
  have h₂ := ch.width_rebateXA hb ho ht hd
  have h₃ := ch.width_freeXA hm
  rw [terminal_eq,Fintype.card_prod,Nat.cast_mul] at h₁
  refine le_trans (h₁.trans (add_le_add (add_le_add h₂ le_rfl) le_rfl)) ?_
  exact le_of_eq (by linear_combination q*I.mass*Fintype.card A' * h₃)

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentXA K} {A₁ : TariffXA E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
open Short
omit [Fintype J] [DecidableEq J] [LinearOrder H] in
lemma flag_voidXA (v : FinPlace K) (X : Tensor.RowData K (Channel J rank))
    (h : E.w v = 0) : effect X (E.flag v) = flagPay K (E.flag v) γ D := by
  have he : (E.flag v).w = 0 := by change E.w v * lp v = 0; rw [h,zero_mul]
  simp [effect,flagPay,flagWeight,he]

end OrderTriple.Press
end
