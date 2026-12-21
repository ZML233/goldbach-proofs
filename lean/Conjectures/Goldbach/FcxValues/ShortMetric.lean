import Conjectures.Goldbach.FcxValues.ShortPort

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortMetric.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Price with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
def baseFnGLG (k : Cover) (t : ℝ) := (Column.multiplicityGLG k t : ℝ)

lemma low_coreGLG : inCore DLGLG := by norm_num [inCore,DLGLG]

lemma base_cellGLG (k : Cover) (ht : 0 < t) : baseFnGLG k t = cell DLGLG t + cell DH t := by
  rw [cell_val _ (by norm_num [DLGLG]) (by norm_num [DLGLG]) ht,
    cell_val _ (by norm_num [DH]) (by norm_num [DH]) ht]
  norm_num [baseFnGLG,Column.multiplicityGLG,DLGLG,DH]
  split_ifs <;> norm_num <;> grind

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
lemma base_pairGLG (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) (hr : 0 < r) :
    Scored c d (fun t => baseFnGLG k t * (baseFnGLG k (t/r) + baseFnGLG k (r*t) / r))
      (2*overlapGLG k r) := by
  have h := (((paired_cell hc h₁ hd low_coreGLG DLGLG hr).add
      (paired_cell hc h₁ hd low_coreGLG DH hr)).add
      (paired_cell hc h₁ hd high_core DLGLG hr)).add
      (paired_cell hc h₁ hd high_core DH hr)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [overlapGLG]; ring
  intro t ht
  have hp := hc.trans_le ht.1
  rw [base_cellGLG k hp,base_cellGLG k (div_pos hp hr),base_cellGLG k (mul_pos hr hp)]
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
lemma jump_contactGLG (p : Nat.Primes) (k : Cover) (hN : 4 ≤ N) :
    log p.val * ∑ j ∈ jumps p N, Energy.overlapGLG k (p.val^j:ℕ) = Energy.contactGLG k p := by
  let S := (jumps p N).image Nat.pred
  have hh : Function.support (fun i : ℕ => Energy.overlapGLG k (p.val^(i+1):ℕ)) ⊆ ↑S := by
    intro i hi
    have hle : p.val^(i+1) ≤ 4 := by
      by_contra! h
      exact hi (Energy.largeGLG k (by exact_mod_cast (show 3 ≤ p.val^(i+1) by omega)))
    exact mem_image.mpr ⟨i+1,jumps_mem.mpr ⟨by omega,hle.trans hN⟩,rfl⟩
  rw [Energy.contactGLG,finsum_eq_sum_of_support_subset _ hh]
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
def baseSignalGLG (k : Cover) (t : ℝ) : UnitsM M → ℝ := fun _ => baseFnGLG k t

lemma base_readGLG (k : Cover) (p : Nat.Primes) (j : UnitsM M) (hc : 0 < c)
    (h₁ : c ≤ 1) (hd : 5 ≤ d) (hN : 4 ≤ N) :
    Scored c d (fun t => baseFnGLG k t * readPrime p N (baseSignalGLG k) t j)
      (-(2*Energy.contactGLG k p)) := by
  have hr (i : ℕ) : 0 < ((p.val^i:ℕ):ℝ) := by exact_mod_cast pow_pos p.prop.pos i
  have h := (Scored.sum (jumps p N) (fun i _ => base_pairGLG k hc h₁ hd (hr i))).scale (-log p.val)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [← mul_sum,← jump_contactGLG p k hN]; ring
  intro t _
  unfold readPrime down up baseSignalGLG
  simp only [extend_flat,sub_self,mul_zero,zero_sub,← mul_sum]
  ring

omit [Fintype α] [IsGalois ℚ K] in
lemma base_encGLG {q : α → ℕ} {k : Cover} (hζ : IsPrimitiveRoot ζ M)
    (he : Graph.DepictsGLG f q k) :
    Encoded f hζ (fun i _ => (q i:ℝ)) (baseSignalGLG k) where
  atBand i t ht := by funext σ; simp [baseSignalGLG,baseFnGLG,he.val i t ht]
  away t _ ho := by
    have he' : Column.multiplicityGLG k t = 0 := by
      by_contra! h
      exact (not_exists.mpr ho) (he.cover t (Nat.pos_of_ne_zero h))
    funext j; simp [baseSignalGLG,baseFnGLG,he']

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
lemma base_totalGLG (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    {q : α → ℕ} {k : Cover} (he : Graph.DepictsGLG f q k) :
    localForm A F hζ (fun i _ => q i) (fun i _ => q i) =
      Module.finrank ℚ K * (-(2 * Energy.contactGLG k v.resPrime)) := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_span f
  obtain ⟨N,hN⟩ := exists_nat_ge (max (d/c) 4)
  have hn' := (div_le_iff₀ hf.start).mp ((le_max_left _ _).trans hN)
  have h4 : 4 ≤ N := by exact_mod_cast ((le_max_right _ _).trans hN)
  have hb := base_encGLG hζ he
  have h := score_prime A F hf hn' hb hb.records
  have hl (σ : Gal(K/ℚ)) (_ : σ ∈ univ) := base_readGLG k v.resPrime (shade hζ σ) hf.start hc hd h4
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
lemma base_debitGLG (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime)
    {q : α → ℕ} {k : Cover} (he : Graph.DepictsGLG f q k) :
    finrank ℚ K * (Energy.contactGLG k v.resPrime/2) + residualBase A F q =
      levy v F * (finrank ℚ K * squareR f q)/2 := by
  let a : Profile K α := fun i _ => q i
  have ht := base_totalGLG A F hζ he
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

lemma base_measureGLG (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) :
    Scored c d (baseFnGLG k) (RGLG k) := by
  exact ((cell_measure hc h₁ hd low_coreGLG (by norm_num [DLGLG])).add
      (cell_measure hc h₁ hd high_core (by norm_num [DH]))).congr (by linarith)
        fun _ ht => (base_cellGLG k (hc.trans_le ht.1)).symm

lemma depicts_massGLG {q : α → ℕ} {k : Cover} (he : Graph.DepictsGLG f q k) (hs : Apart f) :
    Graph.weightR f q = RGLG k := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_span f
  have h := score_partition hf (y:=fun i => (q i:ℝ)) (Y:=baseFnGLG k) hs
    (fun i t ht => by rw [baseFnGLG,he.val i t ht]) (by
      intro t _ hh
      have he' : Column.multiplicityGLG k t = 0 := Nat.eq_zero_of_not_pos
        fun h => (not_exists.mpr hh) (he.cover t h)
      simp [baseFnGLG,he'])
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (h.unique (base_measureGLG k hf.start hc hd))

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def shapeGLG (_k : Cover) (i : ℕ) : ℕ :=
  if i < 1 then 2 else if i < 2 then 1 else 0

lemma shape_shortGLG (h : 4 ≤ i) : shapeGLG c i = 0 := by
  cases c <;> simp only [shapeGLG] <;> split_ifs <;> omega

lemma shape_leGLG (i : ℕ) : shapeGLG c i ≤ 2 := by
  cases c <;> simp only [shapeGLG] <;> split_ifs <;> omega

lemma depicts_shapeGLG (hN : 4 ≤ N) : DepictsGLG (units N) (fun i => shapeGLG c i.val) c where
  val i y hy := by
    obtain ⟨he,ht⟩ := (units_mem i).mp hy
    have h₁ : ¬ y < 1 := by unfold edge at he; linarith [(show 0 ≤ (i.val:ℝ) by positivity)]
    have h₂ := edge_iff he ht 1
    have h₄ := edge_iff he ht 2
    norm_num at h₂ h₄
    cases c <;> simp [shapeGLG,Column.multiplicityGLG,h₁,h₂,h₄]
  cover y hy := by
    have h : 1 ≤ y ∧ y < 5 := by
      cases c <;> simp only [Column.multiplicityGLG] at hy <;>
        split_ifs at hy <;> first | contradiction | exact ⟨by linarith,by linarith⟩
    apply units_cover h.1
    exact lt_of_lt_of_le h.2 ((show (5:ℝ) ≤ edge 4 by norm_num [edge]).trans
      (edge_mono.monotone hN))

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)

lemma beam_domGLG (hB : 4 ≤ B) (r : ℕ) : shapeGLG c r ≤ 2 * beam B r := by
  by_cases hr : r < 4
  · rw [beam,ite_eq_left (hr.trans_le hB)]
    exact (shape_leGLG c r).trans (by have := brightness_pos r hr; omega)
  rw [shape_shortGLG c (le_of_not_gt hr)]
  exact Nat.zero_le _

def targetRecipeGLG (hB : 4 ≤ B) (hZ : 8*l ≤ Z) : Recipe B l Z where
  base := shapeGLG c
  shift r := 2*l*beam B r - l*shapeGLG c r
  away r hr := by simp [shape_shortGLG c (hB.trans hr),beam,hr.not_gt]
  size r := by
    have he : l * shapeGLG c r ≤ 2*l*beam B r :=
      (Nat.mul_le_mul_left l (beam_domGLG c hB r)).trans_eq (by ring)
    have hv := Nat.mul_le_mul_left (2*l) (beam_le B r)
    have hw := Nat.mul_le_mul_left l (shape_leGLG c r)
    rw [show shapeGLG c r * (2*l) = 2*(l*shapeGLG c r) by ring]
    omega

lemma target_midGLG (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (r : ℕ) :
    (targetRecipeGLG c hB hZ).atLevel l r = 2*l*beam B r := by
  change 2*l*beam B r - l*shapeGLG c r + shapeGLG c r*l = _
  rw [mul_comm (shapeGLG c r),Nat.sub_add_cancel]
  exact (Nat.mul_le_mul_left l (beam_domGLG c hB r)).trans_eq (by ring)

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Metric with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
def radialGLG (φ : K →+* ℂ) (z : K) := log (Bridge.size .square φ (monic z))/2

omit [NumberField K] in
lemma pole_radialGLG (φ : K →+* ℂ) (z : K) :
    radialGLG φ z = log (Shape.square.Q ((poleMatrix (φ z)) 0))/2 := by
  have he : (fun i => φ (monic z i)) = (poleMatrix (φ z)) 0 := by
    funext i; fin_cases i <;> simp [monic,poleMatrix]
  simp only [radialGLG,Bridge.size,he]

omit [NumberField K] in
lemma radial_conjGLG (φ : K →+* ℂ) (z : K) :
    radialGLG (ComplexEmbedding.conjugate φ) z = radialGLG φ z := by
  rw [pole_radialGLG,pole_radialGLG]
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
lemma ideal_frameGLG (φ : K →+* ℂ) (z : K) (n : ℕ) :
    ∃ U : Square n, U.IsUpperTriangular ∧
      (∀ i, exp (-logsize (radialGLG φ z) i) < ‖U i i‖) ∧
      Good (U * (route n z 1).map φ * lens .square n) 1 := by
  rw [route_at,pole_radialGLG]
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

lemma lens_conjGLG (n : ℕ) :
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
def AimGLG (z : K) (φ : K →+* ℂ) (M : Matrix (N n) (N n) K) :=
  (∀ i, exp (-logsize (radialGLG φ z) i) < ‖φ (M i i)‖) ∧
  Good ((M * route n z 1).map φ * lens .square n) 2

lemma AimGLG.conj {M : Matrix (N n) (N n) K} (h : AimGLG z φ M) :
    AimGLG z (ComplexEmbedding.conjugate φ) M := by
  constructor
  · intro i; rw [radial_conjGLG]
    simpa using h.1 i
  have he := h.2.conj
  rw [mapped_mul,lens_conjGLG] at he
  exact he

lemma aim_allGLG {M : Matrix (N n) (N n) K}
    (h : ∀ v : InfinitePlace K, AimGLG z v.embedding M) (φ : K →+* ℂ) : AimGLG z φ M := by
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
lemma approximate_frameGLG [IsTotallyComplex K] (z : K) (n : ℕ) :
    ∃ M : Matrix (N n) (N n) K, M.IsUpperTriangular ∧ ∀ φ, AimGLG z φ M := by
  choose U hU hdiag hu using fun v : InfinitePlace K => ideal_frameGLG v.embedding z n
  obtain ⟨M,hM,hv⟩ := approximate_upper U hU
  have he (v : InfinitePlace K) : ∀ᶠ k in atTop, AimGLG z v.embedding (M k) := by
    have ha : ∀ᶠ k in atTop, ∀ i,
        exp (-logsize (radialGLG v.embedding z) i) < ‖v.embedding (M k i i)‖ := by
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
  exact ⟨M k,hM k,aim_allGLG hk⟩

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
structure ReferenceGLG (z : K) (n : ℕ) where
  A : Matrix (N n) (N n) K
  upper : A.IsUpperTriangular
  aim : ∀ φ, AimGLG z φ A

def chooseRefGLG [IsTotallyComplex K] (z : K) (n : ℕ) : ReferenceGLG z n :=
  let he := approximate_frameGLG z n
  ⟨he.choose,he.choose_spec.1,he.choose_spec.2⟩

namespace ReferenceGLG
variable (R : ReferenceGLG z n)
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
end ReferenceGLG

end OrderTriple.Exchange
end
