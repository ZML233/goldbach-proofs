import Conjectures.Erdos.Oai14OrderTriple.Matching2
import Conjectures.Erdos.Oai14OrderTriple.Scales2

/-
SPDX-License-Identifier: Apache-2.0
Triangular integral multipliers with modular relations at all diagonal primes.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [LinearOrder J] [LocallyFiniteOrderBot J]
  {M L S : Matrix J J ℂ} {i j : J}
  {u w : J → ℝ} {t d h : ℝ}
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)}
variable {X : Tensor.RowData K J}
omit [LocallyFiniteOrderBot J]
variable {R A₀ : Matrix J J (𝓞 K)} {π₀ : J → ℕ} {p : ℝ}

lemma rounded (hx : Normal X) (hr : StrictMono X.rank) (ha : Accurate K d)
    (hp : ∀ i, (π₀ i).Prime) (he : ∀ i, finrank ℚ K < π₀ i)
    (hc : Pairwise fun i j => (π₀ i).Coprime (π₀ j)) :
    ∃ R, Tracks X π₀ R d ∧ R.IsLowerTriangular ∧ R.det ≠ 0 ∧
      ∀ i, ∃ x, Relation (π₀ i) R i x := by
  obtain ⟨A,hl,hd,hb⟩ := approximation hx hr ha π₀
  obtain ⟨R,hR⟩ := Polar.tune hl hd hp he hc univ
  refine ⟨R,?_,hR.lower,?_,fun i => hR.relations i (mem_univ i)⟩
  · intro i j σ
    obtain ⟨k,hk,h⟩ := hR.close i j
    rw [h]
    simp only [map_add,map_natCast, add_sub_right_comm]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl (by
      rw [Complex.norm_natCast]; exact_mod_cast hk)).trans (hb i j σ))
  rw [Matrix.det_of_isLowerTriangular _ hR.lower]
  exact prod_ne_zero_iff.mpr (fun i _ => by rw [hR.diag]; exact_mod_cast (hp i).ne_zero)

omit [LinearOrder J] [Fintype J] in
lemma Tracks.cap (ht : Tracks X π₀ R t) (hu : ∀ i, (π₀ i:ℝ) ≤ exp p)
    (hl : ∀ σ i j, ‖X.lo σ i j‖ ≤ exp h) :
    Capped (max t (p+h)+1) R := by
  intro i j σ
  have hv := norm_le_norm_sub_add (σ (R i j:K)) ((π₀ i:ℂ)*X.lo σ i j)
  rw [norm_mul,Complex.norm_natCast] at hv
  apply hv.trans
  have hm := mul_le_mul (hu i) (hl σ i j) (norm_nonneg _) (exp_pos _).le
  rw [← exp_add] at hm
  refine (add_le_add ((ht i j σ).trans (exp_le_exp.mpr (le_max_left _ (p+h))))
    (hm.trans (exp_le_exp.mpr (le_max_right t _)))).trans ?_
  rw [exp_add,← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
A permutation of the active tags suffices for the forward ledger.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [LinearOrder J] [LocallyFiniteOrderBot J]
  {M L S : Matrix J J ℂ} {i j : J}
  {u w : J → ℝ} {t d h : ℝ}
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)}
variable {X : Tensor.RowData K J}
omit [LocallyFiniteOrderBot J]
variable {R A₀ : Matrix J J (𝓞 K)} {π₀ : J → ℕ} {p : ℝ}
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}

omit [LinearOrder J] in
lemma mass_eq (e : α → Gal(K/ℚ) → ℕ → Equiv.Perm J)
    (he : ∀ u σ k, paid u σ k = active Y sym u σ k ∘ e u σ k) :
    ∑ j, credit (T:=T) G paid j = ∑ j, wager G Y (sym j) := by
  simp_rw [← active_width (G:=G) (sym:=sym), Terrace.credit]
  rw [sum_comm,sum_comm (f:=fun j a => ∑ σ, ∑ k ∈ range (Fintype.card T.Loc),
    G.step a * (if active Y sym a σ k j then 1 else 0))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_comm (s:=univ (α:=J))]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm,sum_comm (s:=univ (α:=J))]
  refine sum_congr rfl fun k _ => ?_
  exact Fintype.sum_equiv (e a σ k) _ _ fun j => by rw [he]; rfl

omit [Fintype α] in
lemma lead_of_hit {i' : α} {τ : Gal(K/ℚ)} {k : ℕ} (hp : PivotBasis X.mat (active Y sym i' τ k) (paid i' τ k) d B)
    (hr : StrictMono X.rank) (hd : Antitone X.depth) (ht : d < 2*Width.start v₀)
    (hj : paid i' τ k j) :
    Leads v₀ τ X.mat X.rank X.depth j (active Y sym i' τ k) := by
  refine ⟨B j,short_unit (hp.diag j) (hp.bound j j) ht τ,?_,hp.hit j hj⟩
  intro l hl hn
  have h : l < j := lt_of_le_of_ne (le_of_not_gt fun h => hn (hp.lower h)) hl
  exact ⟨hr h,hd h.le⟩

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit size conditions for the family of reverse multipliers.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [LinearOrder J] [LocallyFiniteOrderBot J]
  {M L S : Matrix J J ℂ} {i j : J}
  {u w : J → ℝ} {t d h : ℝ}
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)}
variable {X : Tensor.RowData K J}
omit [LocallyFiniteOrderBot J]
variable {R A₀ : Matrix J J (𝓞 K)} {π₀ : J → ℕ} {p : ℝ}
open Bridge OrderTriple.Placement OrderTriple.Placement.Terrace OrderTriple.Tree
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice OrderTriple.Sweep
variable {T : Layout} {α : Type} [LinearOrder α] [Fintype α] {v₀ : FinPlace K}
  {G : Mesh α} {Y : ℕ → Pattern T K α} {g₀ : Rate} {C₀ z : ℝ}
  {n ν : ℕ} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {Y₁ : Tensor.RowData K (J ⊕ J)}
open Slips
variable {π₁ : Fin ν → J → ℕ} {h₁ : ℝ}

def turn (K J : Type) [Field K] [NumberField K] [Fintype J] (d p : ℝ) :=
  max d (p + loBound K J d) + 1

structure RoomFor (K J : Type) [Field K] [NumberField K] [Fintype J]
    (v₀ : FinPlace K) (C₀ d p : ℝ) : Prop where
  front : ceiling K J d ≤ C₀
  back : ceiling K (J ⊕ J) (raised J d (turn K J d p)) ≤ C₀
  short : pivotLimit J d < 2*Width.start v₀
  both : maxCost J (pivotLimit J d) (turn K J d p) < 2*Width.start v₀

structure PrimesFor (v₀ : FinPlace K) (n : ℕ) (π₁ : Fin ν → J → ℕ) (d p : ℝ) : Prop where
  prime (i : Fin ν) (j : J) : (π₁ i j).Prime
  large (i : Fin ν) (j : J) : finrank ℚ K < π₁ i j
  pair : Pairwise fun a b => (mods v₀ n π₁ a).Coprime (mods v₀ n π₁ b)
  low (i : Fin ν) (j : J) : margin K J d ≤ log (π₁ i j)
  high (i : Fin ν) (j : J) : (π₁ i j:ℝ) ≤ exp p

lemma reversals [IsTotallyComplex K] (hx : Tidy X d) (hd : 0 ≤ d)
    (hr : StrictMono X.rank) (ha : Accurate K d) (hp : PrimesFor v₀ n π₁ d p)
    (h : ℝ) (i : Fin ν) :
    ∃ R Y, Reversal X (π₁ i) R Y d (turn K J d p) h ∧ R.IsLowerTriangular ∧ R.det ≠ 0 ∧
      Capped (turn K J d p) R ∧ ∀ j, ∃ x, Relation (π₁ i j) R j x := by
  have hc : Pairwise fun a b => (π₁ i a).Coprime (π₁ i b) :=
    fun a b h => hp.pair (i:=some (i,a)) (j:=some (i,b)) (by simpa using h)
  obtain ⟨R,ht,hl,he,hm⟩ := rounded hx.1 hr ha (hp.prime i) (hp.large i) hc
  have hb := ht.cap (hp.high i) (hx.1.bound_lo hd hx.2.1 hx.2.2)
  obtain ⟨Y,hy⟩ := reverse hx hd ht (fun j => (hp.prime i j).pos) (hp.low i) hb h
  exact ⟨R,Y,hy,hl,he,hb,hm⟩

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Extend arbitrary admissible matrices by trivial blank coordinates.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge
variable {Y : Tensor.RowData K (J ⊕ J)} {R : Matrix J J (𝓞 K)} {p : ℝ}

def extend (X : Tensor.RowData K J) : Tensor.RowData K (J ⊕ J) where
  mat := forwards X.mat
  depth := Sum.elim X.depth 0
  rank := Sum.elim X.rank 0
  size := Sum.elim X.size 0
  len σ := Sum.elim (X.len σ) 0
  lo σ := fromBlocks (X.lo σ) 0 0 1

omit [NumberField K] [Fintype J] in
lemma at_forwards (σ : K →+* ℂ) (B : Matrix J J (𝓞 K)) :
    atPlace σ (forwards B) = fromBlocks (atPlace σ B) 0 0 1 := by
  ext (i|i) (j|j) <;> simp [atPlace,forwards,Matrix.one_apply,apply_ite]

lemma extend_valid (hx : X.Valid) : (extend X).Valid where
  unit := first_unit hx.unit
  diag σ := by rintro (i|i) <;> simp [extend,hx.diag]
  tri σ := by
    rintro (i|i) (j|j) h
    · rcases hx.tri σ i j h with h|h
      · exact Or.inl (congrArg _ h)
      exact Or.inr h
    · exact (h rfl).elim
    · exact (h rfl).elim
    by_cases he : i = j
    · exact Or.inl (congrArg _ he)
    exact (h (Matrix.one_apply_ne he)).elim
  norm σ := by
    have he : (extend X).lo σ * atPlace σ (extend X).mat =
        fromBlocks (X.lo σ * atPlace σ X.mat) 0 0 1 := by
      simp [extend,at_forwards,Matrix.fromBlocks_multiply]
    intro i
    change energy (_ * atPlace σ _) _ _ ≤ _
    rw [he,energy,Fintype.sum_sum_type]
    cases i with
    | inl i => simpa [extend,energy,atPlace] using hx.norm σ i
    | inr i => simp [extend,Matrix.one_apply,apply_ite]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Put every reserve coordinate after the charged coordinates in an arbitrary ranking.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge
variable {Y : Tensor.RowData K (J ⊕ J)} {R : Matrix J J (𝓞 K)} {p : ℝ}

def tailRank (r : J → ℕ) : J ⊕ J → ℕ :=
  Sum.elim r (fun j => (∑ i, r i)+1+r j)

omit [DecidableEq J] in
lemma tail_high (i j : J) :
    tailRank r (.inl i) < tailRank r (.inr j) := by
  have h : r i ≤ ∑ i, r i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  simp only [tailRank,Sum.elim_inl,Sum.elim_inr]
  omega

omit [DecidableEq J] in
lemma tail_inj (hr : Function.Injective r) : Function.Injective (tailRank r) := by
  rintro (i|i) (j|j) h
  · exact congrArg _ (hr h)
  · exact ((tail_high (r:=r) i j).ne h).elim
  · exact ((tail_high (r:=r) j i).ne' h).elim
  exact congrArg _ (hr (Nat.add_left_cancel h))

omit [DecidableEq J] in
lemma tail_decreasing (hu : ∀ i j, r i ≤ r j → u j ≤ u i) (hh : ∀ i, 0 ≤ u i) :
    ∀ i j, tailRank r i ≤ tailRank r j →
      Sum.elim u (0:J → ℝ) j ≤ Sum.elim u 0 i := by
  rintro (i|i) (j|j) h
  · exact hu i j h
  · exact hh i
  · exact ((tail_high j i).not_ge h).elim
  exact le_rfl

omit [DecidableEq J] [Fintype J] in
lemma tail_cap (hh : ∀ i, u i ∈ Set.Icc 0 h) (hp : 0 ≤ h) :
    ∀ i, Sum.elim u (0:J → ℝ) i ∈ Set.Icc 0 h := by
  rintro (i|i)
  · exact hh i
  exact ⟨le_rfl,hp⟩

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
The unimodular mixing of current and reserve variables.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge
variable {Y : Tensor.RowData K (J ⊕ J)} {R : Matrix J J (𝓞 K)} {p : ℝ}

def echo (B : Matrix J J (𝓞 K)) : Matrix (J ⊕ J) (J ⊕ J) (𝓞 K) :=
  fromBlocks B B 0 1

omit [NumberField K] in
lemma echo_unit (hb : IsUnit B) : IsUnit (echo B) := by
  rw [Matrix.isUnit_iff_isUnit_det,echo,det_fromBlocks_zero₂₁,det_one,mul_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hb

omit [NumberField K] [Fintype J] in
lemma pair_caps (hb : Capped d B) (hd : 0 ≤ d) :
    Capped d (forwards B) ∧ Capped d (echo B) := by
  have hw (i j : J) (σ : K →+* ℂ) : ‖σ ((1 : Matrix J J (𝓞 K)) i j:K)‖ ≤ exp d := by
    rw [Matrix.one_apply]; split
    · simpa using one_le_exp hd
    simp [(exp_pos d).le]
  constructor
  · rintro (i|i) (j|j) σ
    · exact hb i j σ
    · simp [forwards,(exp_pos d).le]
    · simp [forwards,(exp_pos d).le]
    exact hw i j σ
  rintro (i|i) (j|j) σ
  · exact hb i j σ
  · exact hb i j σ
  · simp [echo,(exp_pos d).le]
  exact hw i j σ

omit [NumberField K] [Fintype J] in
lemma at_echo (σ : K →+* ℂ) (B : Matrix J J (𝓞 K)) :
    atPlace σ (echo B) = fromBlocks (atPlace σ B) (atPlace σ B) 0 1 := by
  ext (i|i) (j|j) <;> simp [atPlace,echo,Matrix.one_apply,apply_ite]

lemma twin_trial (hx : X.Valid) (σ : K →+* ℂ) :
    ∀ i j, tailRank X.rank i < tailRank X.rank j → (extend X).lo σ i j = 0 := by
  rintro (i|i) (j|j) h
  · by_contra hn
    rcases hx.tri σ i j hn with he|he
    · exact h.ne (by rw [he])
    exact (not_lt_of_ge he.1.le h).elim
  · rfl
  · rfl
  exact Matrix.one_apply_ne (fun e => h.ne (by rw [e]))

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Mixing reserve inputs costs exponentially little logarithmic residual length.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge
variable {Y : Tensor.RowData K (J ⊕ J)} {R : Matrix J J (𝓞 K)} {p : ℝ}

omit [DecidableEq J] in
lemma second_energy (M : Matrix J J ℂ) (hu : ∀ j, 0 ≤ u j)
    (he : energy M u i ≤ exp (2*h)) :
    energy M u i + energy M (fun _ => -t) i ≤ exp (2*(h + exp (-2*t))) := by
  have hs : energy M (fun _ => -t) i ≤ energy M u i * exp (-2*t) := by
    rw [energy,energy,sum_mul]
    refine sum_le_sum (fun j _ => ?_)
    rw [mul_neg,neg_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by have := hu j; positivity))
  refine (add_le_add he (hs.trans (mul_le_mul_of_nonneg_right he (exp_pos _).le))).trans ?_
  rw [mul_add,exp_add,← mul_one (exp (2*h))] 
  simp only [mul_one]
  have hb := mul_le_mul_of_nonneg_left (add_one_le_exp (2*exp (-2*t))) (exp_pos (2*h)).le
  nlinarith only [hb,mul_nonneg (exp_pos (2*h)).le (exp_pos (-2*t)).le]

lemma echo_length (hx : X.Valid) (hu : ∀ j, 0 ≤ X.size j) (hy : Normal Y)
    (hm : Y.mat = echo X.mat) (hs : Y.size = Sum.elim X.size (fun _ => -t))
    (hr : Y.rank = tailRank X.rank) (σ : K →+* ℂ) (i : J) :
    Y.len σ (.inl i) ≤ X.len σ i + exp (-2*t) := by
  have he := hy.least σ ((extend X).lo σ) (by rw [hr]; exact twin_trial hx σ)
    (.inl i) (hx.diag σ i)
  rw [hm,hs,at_echo] at he
  have hb := second_energy (t:=t) _ hu (hx.norm σ i)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← exp_le_exp]
  apply he.trans
  rw [energy,Fintype.sum_sum_type]
  simpa [extend,Matrix.fromBlocks_multiply,energy,atPlace] using hb

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Orthogonal lengths of the current rows are unchanged by unused reserve coordinates.
-/
noncomputable section
namespace OrderTriple.Reduction
open OrderTriple.Tensor OrderTriple.Polar OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix ComplexOrder ComplexConjugate
open Finset Filter NumberField Real Matrix InnerProductSpace Module
variable {J : Type} [Fintype J] [DecidableEq J] 
  {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {B : Matrix J J (𝓞 K)} {X : Tensor.RowData K J}
  {i j : J} {u w : J → ℝ} {d h t : ℝ} {r : J → ℕ}
open ComplexEmbedding
open Bridge
variable {Y : Tensor.RowData K (J ⊕ J)} {R : Matrix J J (𝓞 K)} {p : ℝ}

lemma first_energy (D : Matrix (J ⊕ J) (J ⊕ J) ℂ) (M : Matrix J J ℂ) :
    energy (D.submatrix Sum.inl Sum.inl * M) u i ≤
      energy (D * fromBlocks M 0 0 1) (Sum.elim u w) (.inl i) := by
  conv_rhs => rw [energy,Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity)))
  simp [energy,Matrix.mul_apply,Fintype.sum_sum_type]

lemma plain_length (hx : Normal X) (hy : Normal Y)
    (hm : Y.mat = forwards X.mat) (hs : Y.size = Sum.elim X.size w)
    (hr : Y.rank = tailRank X.rank) (σ : K →+* ℂ) (i : J) :
    Y.len σ (.inl i) = X.len σ i := by
  apply (mul_right_injective₀ (by norm_num : (2:ℝ) ≠ 0))
  apply exp_injective
  apply le_antisymm
  · have he := hy.least σ ((extend X).lo σ) (by rw [hr]; exact twin_trial hx.toValid σ)
      (.inl i) (hx.diag σ i)
    rw [hm,hs,at_forwards] at he
    refine he.trans_eq ?_
    rw [← hx.exact_length,energy,Fintype.sum_sum_type]
    simp [extend,Matrix.fromBlocks_multiply,energy]
  have h₁ (j k) (h : X.rank j < X.rank k) : Y.lo σ (.inl j) (.inl k) = 0 := by
    by_contra hn
    rcases hy.tri σ _ _ hn with h'|h'
    · exact h.ne (congrArg _ (Sum.inl.inj h'))
    rw [hr] at h'
    exact h.asymm h'.1
  refine (hx.least σ ((Y.lo σ).submatrix Sum.inl Sum.inl) h₁ i (hy.diag σ _)).trans ?_
  rw [← hy.exact_length,hm,hs,at_forwards]
  exact first_energy ..

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Zero-depth literals are free, giving the prior cost from individual quotes.
-/
noncomputable section
namespace OrderTriple.Tensor
open OrderTriple.Hall OrderTriple.Sweep OrderTriple.Placement
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple.Tree OAI.NumberTheory.Beal.ProbeCalculus
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open SectorTap Module Jets
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
variable {S A J : Type} [Fintype A] [Fintype J]
variable {l k o : ℕ} {ε d : ℝ}
variable {R : Type} [Fintype R] [DecidableEq R]
  {X : History K S J} {U : Menu K S A} {O : Office K S q I}
  {a : Act K S A} {r : R → ℕ}
variable {α β : Type} [Fintype α] [Fintype β]
  {Y : RowData K J} {L : Register K J α} {V : RowData K A} {M : Register K A β}
  {v : FinPlace K} {g : Rate} {B : ℝ}
variable {P : Press K S} {δ : A → ℕ} [Nonempty J] [DecidableEq J]
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable [NeZero q] {N m' : ℕ} {ξ : ℝ}

omit [NeZero q] [Nonempty J] [DecidableEq J] in
lemma orders_cost (pr : Profiles) (P : J → Panel K q I) (C : PriceSystem K) (m : ℕ) (H : ℝ) :
    C.C.cost (orders P m H) = ∑ i, C.C.cost ((P i).inspect m 0 H) := by
  rw [← split_price pr C.C_transfer P (fun _ => 0)]
  apply TestPrice.At.cost_congr C.C_transfer
  intro Z
  rw [survey_id,orders,pool_read]
  congr 1
  funext i
  refine Read.ext fun W x _ => ?_
  rw [inspect_iff,up_zero]
  exact ⟨fun h => ⟨h,h.assigns.zero.map fun _ => (P i).out⟩,And.left⟩

omit [NeZero q] [Nonempty J] [DecidableEq J] in
lemma prior_error (pr : Profiles) (hc : Circulation P O N m d ε)
    (hl : l ≤ N) (hh : 0 ≤ O.top) (hr : ∀ i, o + X.count i ≤ N) :
    |O.C.C.cost (orders (O.desk l o X) m O.top) - ∑ i, O.quote l o m X i| ≤
      Fintype.card J * (q*I.mass*ε) := by
  have he (i : J) :
      |O.C.C.cost ((O.desk l o X i).inspect m 0 O.top) - O.quote l o m X i| ≤
      q*I.mass*ε := by
    have hb := hc.price l _ (X.word i) hl (hr i) 0 le_rfl hh
    rw [zero_mul,mul_zero,sub_zero] at hb
    exact hb
  rw [orders_cost pr,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => he i).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
The scale gaps permit every completion and every individual ticket.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}

lemma SpacedPrimes.price (hp : SpacedPrimes K D n g P p₀) {i : ℕ} (hi : i ≤ n) :
    log (P i).val ≤ g.r 10 :=
  (hp.ordinary i hi).2.2.trans (((large g (x:=3)).mul (hp.targets.pitch i hi)).to (reach g 10))

lemma SpacedPrimes.floor (hp : SpacedPrimes K D n g P p₀) {i : ℕ} (hi : i ≤ n) :
    g.r 5 ≤ log (P i).val := (tone_start ..).trans (hp.ordinary i hi).2.1.le

omit [LinearOrder α] in
lemma SpacedPrimes.spend (hp : SpacedPrimes K D n g P p₀)
    (hg : Limit g 1 G.size) (hξ : Limit g (tinyPower (Axis n)) ξ)
    (Y : ℕ → Pattern T K α) {i : ℕ} (hi : i < n) (k : Key T K) :
    finrank ℚ K * (g.r 2 + ξ) ≤ quota G P Y i k ∧
      quota G P Y i k ≤ finrank ℚ K * g.r 10 := by
  have hξ' := hξ.widen (j:=1) ((tiny_lt _).trans (by decide))
  have hh := (hp.targets.degree.mul ((power g 2).add hξ')).to (reach g 5)
  have hu := (hp.ordinary _ hi.le).2.2
  have hv := (hp.ordinary (i+1) hi).2.1
  rw [tone_step] at hv
  have hw := hg.to (reach g 5)
  have hx := hw.trans (hp.floor hi.le)
  have ha : g.r 10 ≤ finrank ℚ K*g.r 10 :=
    le_mul_of_one_le_left (g.r_pos _).le (by exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos))
  unfold quota difference
  constructor
  · linarith only [hh,hu,hv,hw,tone_start g i,G.width_le (Y (i+1) k),G.width_ge (Y i k),
      g.r_pos 5]
  linarith only [hp.price (i:=i+1) hi,hx,G.width_ge (Y (i+1) k),G.width_le (Y i k),ha]

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Fitting every mesh cell and leaf shift inside the placement clock.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}

omit [LinearOrder α]
lemma SpacedPrimes.room (hp : SpacedPrimes K D n g P p₀)
    (hf : Scales g F) (hgap : Gap F (g.r 40))
    (hs : Supply K D (g.r 2) ξ) (hξ : Limit g (tinyPower (Axis n)) ξ) (hξ' : 0 ≤ ξ)
    (hg : Limit g 1 G.size) (hr : 0 < ρ) (hr' : Limit g 1 ρ)
    (hc : ∀ a, ρ ≤ G.step a) (he : ∀ k, Y 0 k = ∅)
    (hz : ∀ i, Limit g 1 (shade T i)) :
    Room F Z G Y ρ (g.r 2) ξ := by
  refine ⟨hgap,fun i => ?_,hs,hξ',hr,hr'.to (reach g 2),?_,hc,he,
    fun i hi => (hp.ordinary i hi).1,fun i hi => (hg.to (reach g 5)).trans (hp.floor hi),
    fun i hi => ?_,fun i hi => ?_,fun i hi k => (hp.spend hg hξ Y hi k).1,fun i hi k => ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact ((hz i).abs.mul (large g (x:=2))).to (reach g 40)
  · exact ((hg.add hr').to (reach g 5)).trans (hp.floor (Nat.zero_le _))
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_right (hp.price hi) (by norm_num : (0:ℝ) ≤ 2)).trans
      (((power g 10).mul (large g (x:=2))).to (reach g 40))
  · rw [hf.prime]; exact hp.price hi
  rw [hf.prime]; exact (hp.spend hg hξ Y hi k).2

lemma cell_min (G : Mesh α) : ∃ ρ, 0 < ρ ∧ ∀ i, ρ ≤ G.step i := by
  rcases isEmpty_or_nonempty α with h|h
  · exact ⟨1,one_pos,fun i => isEmptyElim i⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ G.step univ_nonempty
  exact ⟨_,G.pos a,fun i => ha i (mem_univ i)⟩

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Every clipped reserve offset meets the width and price constraints.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}

structure Placed (V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)) : Prop where
  coeff : Terms K T n ρ g
  grid : SpacedPrimes K D n g P p₀
  sizes : Sizes S T g
  widths : Widths S T g
  scales : Scales g F
  small : Limit g (tinyPower (Axis n)) ξ

lemma Placed.rich (ha : Placed V) (o : ℕ) : V.Rich (rawSteps g T o) := by
  have h := ha.coeff
  have hf := ha.scales
  have hc := h.gal.mul hf.span_cost
  have hh := h.expense ha.small
  have hw := ha.widths.high o
  have hd := large g (x:=2)
  have hn := V.room.price
  have hp : 0 < padding g := g.r_pos _
  have h₁ := F.a_pos
  refine ⟨dvd_mul_right _ _,h.step.pos,by positivity,
    (hd.mul (hd.mul (power g (-5000000)))).to h.step,by positivity,
    by unfold levelExpense; positivity,?_,?_,?_⟩
  · rw [hf.size]
    exact ((hw.add (h.loc.mul (hc.add hh))).add (hf.overhead h.loc h.join)).to (reach g 100010)
  · rw [hf.span]
    exact (h.loc.mul (hd.mul hc)).to (reach g 10030)
  rw [hf.rate,hf.cost]
  exact (h.shape.add (power g 100020)).to ((reach g 100030).mul h.step)

lemma Placed.drift (ha : Placed V) : Limit g (-4900000) V.drift := by
  have h := ha.coeff
  have he := h.gal.mul ha.scales.span_cost
  have hd := large g (x:=2)
  have hp := hd.mul (hd.mul (power g (-5000000)))
  exact (h.loc.mul ((h.expense ha.small).add ((he.div h.step).mul hp))).widen

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit bounds for all residual errors of the selected levels.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}

lemma Placed.headroom (ha : Placed V) : Limit g 30 V.overhead := by
  have h := ha.coeff
  exact ((h.loc.mul (h.expense ha.small)).add (ha.scales.overhead h.loc h.join)).widen

lemma Placed.headroom_pos (ha : Placed V) : 0 ≤ V.overhead := by
  have hh := ha.scales.slack
  have he := V.room.price
  rw [Terrace.overhead,hh]
  unfold levelExpense
  have := g.r_pos 20
  have := T.joins_pos
  positivity

lemma Placed.cost (ha : Placed V) : Limit g 2 (V.costError (g.r (-1))) := by
  have hh : Limit g 3000000 H := ha.scales.heat.symm ▸ power g 3000000
  have he := ha.scales.small.abs
  have h₁ := ha.coeff.count
  have h₂ : Limit g 10001 ((g.n 10000 * levelCount T K n : ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact (cast g 10000).mul h₁
  have ht : Limit g (-4000000) F.t := by rw [ha.scales.loss]; exact power ..
  exact (((power g (-1)).add ((large g (x:=2)).mul ht)).add (h₂.mul he)).add (hh.mul ha.drift)

lemma Placed.change (ha : Placed V) : Limit g (-1800000) V.transition := by
  have hh : Limit g 3000000 H := by rw [ha.scales.heat]; exact power ..
  have he := ha.scales.small.abs
  have h₁ := ha.coeff.count
  exact ((h₁.mul he).add (((large g (x:=2)).mul hh).mul ha.drift)).widen

lemma Placed.adv (ha : Placed V) : Limit g 12 V.addWidth := by
  have h₀ (k : Key T K) : Limit g 10 (difference G P Y n k) := by
    have hh := (V.room.low n le_rfl)
    exact (power g 10).of (sub_nonneg.mpr ((G.width_le _).trans hh))
      ((sub_le_self _ (G.width_ge _)).trans (ha.grid.price le_rfl))
  have hl : MinPow g 0 (finrank ℚ K) := (one_hi g).up (by
    exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos))
  exact ((limit_sum ha.coeff.key h₀).div hl).widen

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
The choice of raw offsets and temperatures for a placed family.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}

structure Mounted (R : Ladder V) (v : FinPlace K) : Prop extends Placed V where
  steps : R.u = rawSteps g T
  base : R.base = S.baseWidth (rawSteps g T 0)
  reserve : R.reserve = separation g T D
  floor : R.floor = g.r 60000
  top : R.top = g.r 250000
  degree : 1 < D
  logD : Limit g 1 (log D)
  rep : Limit g 1 (cell K)
  place : v.resPrime = p₀
  unram : v.abv (discr K) = 1
  low : Jets.Lower K

lemma mount (ha : Placed V) (hd : 1 < D) (hl : Limit g 1 (log D))
    (hc : Limit g 1 (cell K)) (lo : Jets.Lower K) (C : PriceSystem K) :
    ∃ R : Ladder V, ∃ v, Mounted R v ∧ R.C = C := by
  obtain ⟨v,hv,hu⟩ := ha.grid.free.witness
  exact ⟨⟨rawSteps g T,ha.rich,S.baseWidth (rawSteps g T 0),separation g T D,
    fun _ => raw_eq S T,C,g.r 60000,g.r 250000⟩,v,
    ⟨ha,rfl,rfl,rfl,rfl,rfl,hd,hl,hc,hv,hu,lo⟩,rfl⟩

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
All readout estimates are uniform through twice the chosen initial segment range.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}

lemma Mounted.ready (h : Mounted R v) {m : ℕ} (hm : m ≤ 2*g.n 50000) :
    R.ReadyPack v m (g.r (-1)) (g.r 2000000) (g.r (-5000000)) := by
  have hh := h.scales
  have hx := h.sizes
  have hw := h.widths
  refine ⟨pow_pos (Nat.zero_lt_of_lt h.degree) _,?_,h.unram,h.low,
    fun o _ => ?_,fun o _ => ?_,fun o _ => ?_,(g.r_pos _).le,?_,?_⟩
  · rw [h.place]
    exact fun he => h.grid.free.1 (p₀.prop.dvd_of_dvd_pow he)
  · rw [h.top,h.steps,hh.angle,hh.heat]
    exact hx.range hh.count (hw.size o) b
  · rw [h.top,h.steps,hh.angle]
    exact hx.allowance hh.count (hw.size o) (hw.high o) b
  · rw [h.steps]; exact hm.trans (step_budget ..)
  · rw [hh.angle]; exact (g.r_pos _).le
  rw [hh.angle]
  exact hx.pad

lemma Mounted.reserve_small (h : Mounted R v) : |R.reserve| ≤ g.r 100 := by
  rw [h.reserve]; exact h.widths.sep.widen

lemma Mounted.initialPart (h : Mounted R v) {N : ℕ} (hn : N ≤ 2*g.n 50000) (i : Fin N) :
    Limit g 50002 (log (Ladder.prefixList D N i)) := by
  have hb : Limit g 50001 ((2*g.n 50000:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (large g (x:=2)).mul (cast g 50000)
  have hh := hb.of (Nat.cast_nonneg (α:=ℝ) (i.val+1))
    (Nat.cast_le.mpr (Nat.le_trans i.isLt hn))
  rw [Ladder.prefixList,Nat.cast_pow,log_pow]
  exact hh.mul h.logD

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Ample room for all raw offsets, prefixes and ordinary sweep moduli.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}

lemma Mounted.lower [NeZero q] (h : Mounted R v) {o : ℕ} (ho : o ≤ g.n 10000) :
    MinPow g 99998 (R.office.raw o) := by
  change MinPow g 99998 (R.base - o*R.reserve)
  rw [← R.raw _ ho,h.steps]
  exact h.widths.low o

lemma Mounted.sweep (h : Mounted R v) :
    cell K * (p₀.val:ℝ)^(Fintype.card T.Loc) ≤ exp (g.r 20005) := by
  have hh : Limit g 20001 (log (p₀.val:ℝ)) :=
    ((large g (x:=3)).mul (power g 20000)).of
      ((g.r_pos _).trans h.grid.min).le h.grid.max
  have he := ((power g 1).add (h.coeff.loc.mul hh)).to (reach g 20005)
  have hp : 0 < (p₀.val:ℝ) := by exact_mod_cast p₀.prop.pos
  refine le_trans ?_ (exp_le_exp.mpr he)
  rw [exp_add,exp_nat_mul,exp_log hp]
  exact mul_le_mul_of_nonneg_right (h.rep.le.trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))) (by positivity)

lemma Placed.budget (h : Placed V) :
    Limit g 11001 (g.n 10000 * (g.r 1000 + |V.addWidth|)) :=
  (cast g 10000).mul ((power g 1000).add h.adv.abs)

lemma Mounted.breathe [NeZero q] (h : Mounted R v) {o : ℕ} (ho : o ≤ g.n 10000)
    {y : ℝ} (hy : Limit g 11001 y) {x : ℝ} (hx : Limit g 50002 x) :
    0 ≤ R.office.raw o+y ∧ x ≤ R.office.raw o+y+V.overhead ∧
      cell K * (p₀.val:ℝ)^(Fintype.card T.Loc) ≤ exp (R.office.raw o+y+V.overhead-x) := by
  have h₀ := hy.neg.to (h.lower ho)
  have h₁ := (((power g 20005).add hx).sub hy).to (h.lower ho)
  have h₂ := h.headroom_pos
  refine ⟨by linarith only [h₀],by linarith only [h₁,h₂,g.r_pos 20005],
    h.sweep.trans (exp_le_exp.mpr ?_)⟩
  linarith only [h₁,h₂]

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
The width and temperature margins for the common selection argument.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}

lemma Placed.toll (h : Placed V) : Limit g 32 (Tensor.toll K V.overhead) :=
  h.coeff.degree.mul (h.headroom.add (large g (x:=10)))

lemma Placed.toll_pos (h : Placed V) : 0 ≤ Tensor.toll K V.overhead :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg h.headroom_pos (by norm_num))

lemma Mounted.busy (h : Mounted R v) : 0 ≤ Tensor.toll K V.overhead +
    finrank ℚ K * (R.base + g.n 10000*(g.r 1000 + |V.addWidth|)) := by
  have hb : 0 ≤ R.base := by rw [h.base]; exact (h.widths.low _).pos.le
  have he := g.r_pos 1000
  exact add_nonneg h.toll_pos (by positivity)

lemma Mounted.requirements [NeZero q] (h : Mounted R v) {N : ℕ} (hn : N ≤ 2*g.n 50000) :
    R.Requirements v N g (g.r 1000) (g.r (-1)) (g.r 2000000) (g.r (-5000000)) := by
  refine ⟨fun i => h.ready (Nat.le_trans i.isLt hn),fun i l k o hl y hy => ?_,
    ?_,?_,(g.cast_n 10000).le,h.busy,?_⟩
  · have hh : (l+k:ℕ) ≤ g.n 10000 := by omega
    have hc : Limit g 11001 y := hy.trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh)
        (add_nonneg (g.r_pos _).le (abs_nonneg _))).trans h.budget.le)
    exact h.breathe (by omega) hc (h.initialPart hn i)
  · rw [h.floor]; exact g.r_strictMono.monotone (by decide)
  · rw [h.floor,h.top]
    exact ((power g 60000).add ((cast g 10000).mul (power g 1))).to (reach g 250000)
  exact h.reserve_small.trans ((g.r_strictMono.monotone (by decide : (100:ℤ) ≤ 1000)).trans
    (le_add_of_nonneg_right (abs_nonneg _)))

lemma Mounted.strict (h : Mounted R v) :
    R.strict g (g.r 1000) (g.r (-1)) (g.r (-50)) := by
  have hb : Limit g 100005 R.base := by rw [h.base]; exact h.widths.high 0
  have hh := h.toll.add (h.coeff.degree.mul (hb.add h.budget))
  have he := h.cost.add ((power g 6000).mul h.toll)
  have ht := (he.add ((power g (-9000000)).mul hh)).add h.cost
  have hx := ht.lt ((cast_lo g 10000).mul (reach g (-50)))
  rw [Ladder.strict]
  linarith only [hx]

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
Sizes of the finite-dimensional row approximations.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

structure Axes (K J : Type) [Field K] [NumberField K] [Fintype J] (g : Rate) : Prop where
  dim : Limit g 1 (Fintype.card J)
  dbl : Limit g 1 (Fintype.card (J ⊕ J))
  e : Limit g 1 (finrank ℚ K)
  det : Limit g 1 (Fintype.card J).factorial
  chain : Limit g 1 (3^(Fintype.card J*Fintype.card J))
  accurate : Accurate K (g.r 100)

lemma eventually_axes (K J : Type) [Field K] [NumberField K] [Fintype J] :
    ∀ᶠ g : Rate in atTop, Axes K J g := by
  obtain ⟨a,-,ha⟩ := accurate K
  filter_upwards [eventual (Fintype.card J),eventual (Fintype.card (J ⊕ J)),
    eventual (finrank ℚ K),eventual (Fintype.card J).factorial,
    eventual (3^(Fintype.card J*Fintype.card J)),eventual a] with g hd hh he hf hc hp
  refine ⟨hd,hh,he,hf,hc,fun u hu => ?_⟩
  obtain ⟨x,hx⟩ := ha u hu
  exact ⟨x,fun σ => (hx σ).trans (exp_le_exp.mpr (hp.to (reach g 100)))⟩

lemma Axes.front (h : Axes K J g) : Limit g 110 (ceiling K J (g.r 100)) :=
  (((h.dim.mul h.e).add (one g)).mul
    (h.dim.add ((large g (x:=3)).mul (power g 100)))).widen

lemma Axes.guard (h : Axes K J g) : Limit g 120 (margin K J (g.r 100)) := by
  have hd := power g 100
  exact (((((h.dim.add (h.dim.add (hd.add hd))).add hd).add hd).add h.front)).widen

lemma Axes.rot (h : Axes K J g) : Limit g 320 (turn K J (g.r 100) (g.r 310)) := by
  have hd := power g 100
  have hm := h.det.add (h.dim.mul hd)
  have ht := ((h.dim.add h.front).add hd).add (h.e.mul hm)
  exact ((hd.max ((power g 310).add ht)).add (one g)).widen

end OrderTriple.Scale
end

/-
SPDX-License-Identifier: Apache-2.0
A separated block of fresh primes in logarithmic intervals.
-/
noncomputable section
namespace OrderTriple.Scale
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {g : Rate} {i j k : ℤ} {x y z : ℝ}
open OrderTriple.Placement OrderTriple.Shaping OrderTriple.Shaping.Batch
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {D q n : ℕ} {S : Sites K D}
  {T : Layout} {I : Sector} {b : Batch S T q} {η ε C H ρ ξ : ℝ}
  {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {Y : ℕ → Pattern T K α}
open BlockPrime
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
open OrderTriple.Tensor Terrace
variable {R : Ladder V} {v : FinPlace K}
open OrderTriple.Reduction OrderTriple.Polar OrderTriple.Polar.Slips
variable {J : Type} [Fintype J] {h₁ : ℝ}

lemma Placed.obtain_primes (h : Placed V) (hJ : Limit g 101 (Fintype.card J)) :
    ∃ f : J → Nat.Primes, Function.Injective f ∧
      ∀ j, Free K D (f j) ∧ g.r 300 < log (f j).val ∧ log (f j).val ≤ g.r 310 := by
  have ht : ξ ≤ 1 := h.small.to (one_hi g) ((tiny_lt _).trans (by decide))
  let a := Fintype.equivFin J
  have hn (j : J) : g.r 2 ≤ g.r 300 + (a j).val :=
    (g.r_strictMono.monotone (by decide : (2:ℤ) ≤ 300)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  choose f hf hl hu using fun j => V.room.prime _ (hn j)
  have hlt {i j : J} (ha : (a i).val < (a j).val) : log (f i).val < log (f j).val := by
    apply lt_of_le_of_lt (le_trans (hu i) _) (hl j)
    rw [add_assoc]
    exact add_le_add_right ((add_le_add_right ht _).trans (by exact_mod_cast ha)) _
  refine ⟨f,fun i j he => a.injective (Fin.ext ?_),fun j => ⟨hf j,
    lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hl j),?_⟩⟩
  · by_contra ne
    rcases lt_or_gt_of_ne ne with h₁|h₁
    · exact (hlt h₁).ne (by rw [he])
    exact (hlt h₁).ne (by rw [he])
  exact (hu j).trans ((((power g 300).add (hJ.of (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (a j).isLt.le))).add (h.small.widen (j:=0) ((tiny_lt _).trans
      (by decide)))).to (reach g 310))

end OrderTriple.Scale
end
