import Conjectures.Goldbach.FctBalanced.Port

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
def baseFnGP (k : Cover) (t : ℝ) := (Column.multiplicityGP k t : ℝ)

lemma low_coreGP : inCore DLGP := by norm_num [inCore,DLGP]

lemma base_cell (k : Cover) (ht : 0 < t) : baseFnGP k t = cell DLGP t + cell DH t := by
  rw [cell_val _ (by norm_num [DLGP]) (by norm_num [DLGP]) ht,
    cell_val _ (by norm_num [DH]) (by norm_num [DH]) ht]
  norm_num [baseFnGP,Column.multiplicityGP,DLGP,DH]
  split_ifs <;> norm_num <;> grind

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
lemma base_pairGP (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) (hr : 0 < r) :
    Scored c d (fun t => baseFnGP k t * (baseFnGP k (t/r) + baseFnGP k (r*t) / r))
      (2*overlapGP k r) := by
  have h := (((paired_cell hc h₁ hd low_coreGP DLGP hr).add
      (paired_cell hc h₁ hd low_coreGP DH hr)).add
      (paired_cell hc h₁ hd high_core DLGP hr)).add
      (paired_cell hc h₁ hd high_core DH hr)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [overlapGP]; ring
  intro t ht
  have hp := hc.trans_le ht.1
  rw [base_cell k hp,base_cell k (div_pos hp hr),base_cell k (mul_pos hr hp)]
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
lemma jump_contactGP (p : Nat.Primes) (k : Cover) (hN : 4 ≤ N) :
    log p.val * ∑ j ∈ jumps p N, Energy.overlapGP k (p.val^j:ℕ) = Energy.contactGP k p := by
  let S := (jumps p N).image Nat.pred
  have hh : Function.support (fun i : ℕ => Energy.overlapGP k (p.val^(i+1):ℕ)) ⊆ ↑S := by
    intro i hi
    have hle : p.val^(i+1) ≤ 4 := by
      by_contra! h
      exact hi (Energy.largeGP k (by exact_mod_cast (show 3 ≤ p.val^(i+1) by omega)))
    exact mem_image.mpr ⟨i+1,jumps_mem.mpr ⟨by omega,hle.trans hN⟩,rfl⟩
  rw [Energy.contactGP,finsum_eq_sum_of_support_subset _ hh]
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
def baseSignalGP (k : Cover) (t : ℝ) : UnitsM M → ℝ := fun _ => baseFnGP k t

lemma base_readGP (k : Cover) (p : Nat.Primes) (j : UnitsM M) (hc : 0 < c)
    (h₁ : c ≤ 1) (hd : 5 ≤ d) (hN : 4 ≤ N) :
    Scored c d (fun t => baseFnGP k t * readPrime p N (baseSignalGP k) t j)
      (-(2*Energy.contactGP k p)) := by
  have hr (i : ℕ) : 0 < ((p.val^i:ℕ):ℝ) := by exact_mod_cast pow_pos p.prop.pos i
  have h := (Scored.sum (jumps p N) (fun i _ => base_pairGP k hc h₁ hd (hr i))).scale (-log p.val)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [← mul_sum,← jump_contactGP p k hN]; ring
  intro t _
  unfold readPrime down up baseSignalGP
  simp only [extend_flat,sub_self,mul_zero,zero_sub,← mul_sum]
  ring

omit [Fintype α] [IsGalois ℚ K] in
lemma base_encGP {q : α → ℕ} {k : Cover} (hζ : IsPrimitiveRoot ζ M)
    (he : Graph.DepictsGP f q k) :
    Encoded f hζ (fun i _ => (q i:ℝ)) (baseSignalGP k) where
  atBand i t ht := by funext σ; simp [baseSignalGP,baseFnGP,he.val i t ht]
  away t _ ho := by
    have he' : Column.multiplicityGP k t = 0 := by
      by_contra! h
      exact (not_exists.mpr ho) (he.cover t (Nat.pos_of_ne_zero h))
    funext j; simp [baseSignalGP,baseFnGP,he']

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
lemma base_totalGP (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    {q : α → ℕ} {k : Cover} (he : Graph.DepictsGP f q k) :
    localForm A F hζ (fun i _ => q i) (fun i _ => q i) =
      Module.finrank ℚ K * (-(2 * Energy.contactGP k v.resPrime)) := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_span f
  obtain ⟨N,hN⟩ := exists_nat_ge (max (d/c) 4)
  have hn' := (div_le_iff₀ hf.start).mp ((le_max_left _ _).trans hN)
  have h4 : 4 ≤ N := by exact_mod_cast ((le_max_right _ _).trans hN)
  have hb := base_encGP hζ he
  have h := score_prime A F hf hn' hb hb.records
  have hl (σ : Gal(K/ℚ)) (_ : σ ∈ univ) := base_readGP k v.resPrime (shade hζ σ) hf.start hc hd h4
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
lemma base_debitGP (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime)
    {q : α → ℕ} {k : Cover} (he : Graph.DepictsGP f q k) :
    finrank ℚ K * (Energy.contactGP k v.resPrime/2) + residualBase A F q =
      levy v F * (finrank ℚ K * squareR f q)/2 := by
  let a : Profile K α := fun i _ => q i
  have ht := base_totalGP A F hζ he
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

lemma base_measureGP (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) :
    Scored c d (baseFnGP k) (RGP k) := by
  exact ((cell_measure hc h₁ hd low_coreGP (by norm_num [DLGP])).add
      (cell_measure hc h₁ hd high_core (by norm_num [DH]))).congr (by linarith)
        fun _ ht => (base_cell k (hc.trans_le ht.1)).symm

lemma depicts_massGP {q : α → ℕ} {k : Cover} (he : Graph.DepictsGP f q k) (hs : Apart f) :
    Graph.weightR f q = RGP k := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_span f
  have h := score_partition hf (y:=fun i => (q i:ℝ)) (Y:=baseFnGP k) hs
    (fun i t ht => by rw [baseFnGP,he.val i t ht]) (by
      intro t _ hh
      have he' : Column.multiplicityGP k t = 0 := Nat.eq_zero_of_not_pos
        fun h => (not_exists.mpr hh) (he.cover t h)
      simp [baseFnGP,he'])
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (h.unique (base_measureGP k hf.start hc hd))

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
def shapeGP (_k : Cover) (i : ℕ) : ℕ :=
  if i < 1 then 2 else if i < 2 then 1 else 0

lemma shape_shortGP (h : 4 ≤ i) : shapeGP c i = 0 := by
  cases c <;> simp only [shapeGP] <;> split_ifs <;> omega

lemma shape_leGP (i : ℕ) : shapeGP c i ≤ 2 := by
  cases c <;> simp only [shapeGP] <;> split_ifs <;> omega

lemma depicts_shapeGP (hN : 4 ≤ N) : DepictsGP (units N) (fun i => shapeGP c i.val) c where
  val i y hy := by
    obtain ⟨he,ht⟩ := (units_mem i).mp hy
    have h₁ : ¬ y < 1 := by unfold edge at he; linarith [(show 0 ≤ (i.val:ℝ) by positivity)]
    have h₂ := edge_iff he ht 1
    have h₄ := edge_iff he ht 2
    norm_num at h₂ h₄
    cases c <;> simp [shapeGP,Column.multiplicityGP,h₁,h₂,h₄]
  cover y hy := by
    have h : 1 ≤ y ∧ y < 5 := by
      cases c <;> simp only [Column.multiplicityGP] at hy <;>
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

lemma beam_domGP (hB : 4 ≤ B) (r : ℕ) : shapeGP c r ≤ 2 * beam B r := by
  by_cases hr : r < 4
  · rw [beam,ite_eq_left (hr.trans_le hB)]
    exact (shape_leGP c r).trans (by have := brightness_pos r hr; omega)
  rw [shape_shortGP c (le_of_not_gt hr)]
  exact Nat.zero_le _

def targetRecipeGP (hB : 4 ≤ B) (hZ : 8*l ≤ Z) : Recipe B l Z where
  base := shapeGP c
  shift r := 2*l*beam B r - l*shapeGP c r
  away r hr := by simp [shape_shortGP c (hB.trans hr),beam,hr.not_gt]
  size r := by
    have he : l * shapeGP c r ≤ 2*l*beam B r :=
      (Nat.mul_le_mul_left l (beam_domGP c hB r)).trans_eq (by ring)
    have hv := Nat.mul_le_mul_left (2*l) (beam_le B r)
    have hw := Nat.mul_le_mul_left l (shape_leGP c r)
    rw [show shapeGP c r * (2*l) = 2*(l*shapeGP c r) by ring]
    omega

lemma target_midGP (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (r : ℕ) :
    (targetRecipeGP c hB hZ).atLevel l r = 2*l*beam B r := by
  change 2*l*beam B r - l*shapeGP c r + shapeGP c r*l = _
  rw [mul_comm (shapeGP c r),Nat.sub_add_cancel]
  exact (Nat.mul_le_mul_left l (beam_domGP c hB r)).trans_eq (by ring)

end OrderTriple.Realization
end
