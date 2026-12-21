import Conjectures.Erdos.Oai14OrderTriple.Graph
import Conjectures.Erdos.Oai14OrderTriple.Rectangular
import Conjectures.Erdos.Oai14OrderTriple.Symmetric

/-
SPDX-License-Identifier: Apache-2.0
Triangular adapted rows and zero extension at each level.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} (A : Adapted L z τ q b)
open Jets Prism Matrix

include A in
lemma Adapted.unit : IsUnit A.M := by
  let f := fun i => order (P:=P) rank false (.inr i)
  have hi : Function.Injective f := (distinct P rank false).comp Sum.inr_injective
  let _ := LinearOrder.lift' f hi
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ (fun i j h => A.lower i j h)]
  simp

def splice {ι : Type} {r : ι → ℕ} {l : ℕ} (c : Belt r l → K) (i : ι) : K :=
  if h : l < r i then c ⟨i,h⟩ else 0

section
omit [NumberField K]
variable {ι δ : Type} [Fintype ι] {r : ι → ℕ} {l : ℕ}
    (c : Belt r l → K)
omit [Fintype ι] in
lemma splice_pos (i : ι) (hi : splice c i ≠ 0) : l < r i := by
  by_contra e
  simp [splice,e] at hi

omit [Fintype ι] in
lemma splice_inj : Function.Injective (splice (K:=K) (r:=r) (l:=l)) := by
  intro a b e
  funext i
  simpa [splice,i.property] using congrFun e i.val

lemma splice_vec (B : Matrix ι δ K) :
    splice c ᵥ* B = c ᵥ* B.submatrix Subtype.val id := by
  funext j
  rw [vecMul,dotProduct,← sum_filter_of_ne (p:=fun i => l < r i)
    (fun i _ hi => splice_pos c i (left_ne_zero_of_mul hi)),sum_subtype (p:=fun i => l < r i) _ (by simp)]
  exact sum_congr rfl fun i _ => by simp [splice,i.property]

omit [Fintype ι] in
lemma splice_eq (v : ι → K) (h : ∀ i, v i ≠ 0 → l < r i) :
    splice (fun i : Belt r l => v i.val) = v := by
  funext i
  unfold splice
  split
  · rfl
  exact (not_ne_iff.mp (mt (h i) (by assumption))).symm
end

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Packet rows form an independent generating family in every positive layer.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} (A : Adapted L z τ q b)
open Jets Prism Matrix

def extendK (L : Forms K P rank) : Matrix P (BlockIndex rank) K := L.map (algebraMap (𝓞 K) K)

variable (l : ℕ)

include A in
lemma Adapted.span (c : Belt q l → K) :
    ∃ a : Belt b l → K,
      a ᵥ* A.M.submatrix Subtype.val id = c ᵥ* (extendK L).submatrix Subtype.val id ∧
      (a = 0 → c = 0) := by
  obtain ⟨v,hv,he,hz⟩ := A.back l (splice c) (splice_pos c)
  refine ⟨fun i => v i.val,?_,?_⟩
  · rw [← splice_vec,← splice_vec,splice_eq v hv]
    exact funext he
  intro h
  have hv0 : v = 0 := by
    funext i
    by_contra e
    exact e (congrFun h ⟨i,hv i e⟩)
  funext i
  simpa [splice,i.property] using congrFun (hz hv0) i.val

include A in
lemma Adapted.right_inj :
    Function.Injective (fun c : Belt b l → K => c ᵥ* A.M.submatrix Subtype.val id) := by
  intro a b h
  dsimp only at h
  rw [← splice_vec,← splice_vec] at h
  exact splice_inj (vecMul_injective_of_isUnit A.unit h)

include A in
lemma Adapted.left_inj :
    Function.Injective (fun c : Belt q l → K => c ᵥ* (extendK L).submatrix Subtype.val id) := by
  intro c d h
  dsimp only at h
  obtain ⟨a,he,hz⟩ := A.span l (c-d)
  rw [sub_vecMul,h,sub_self] at he
  exact sub_eq_zero.mp (hz (A.right_inj l (by dsimp only; rw [he,zero_vecMul])))

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Transition matrix on the nested packet filtration.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} (A : Adapted L z τ q b)
open Jets Prism Matrix

def Adapted.transition : Matrix (BlockIndex rank) P K :=
  of fun i => if h : 0 < b i then (A.forward i h).choose else 0

lemma Adapted.support (i p) (h : A.transition i p ≠ 0) : b i ≤ q p := by
  rcases Nat.eq_zero_or_pos (b i) with hi|hi
  · exact hi ▸ Nat.zero_le _
  exact (A.forward i hi).choose_spec.1 p (by simpa [transition,hi] using h)

lemma Adapted.transition_eq (i) (hi : 0 < b i) :
    A.transition i ᵥ* extendK L = A.M i := by
  funext j
  have he : A.transition i = (A.forward i hi).choose := by funext p; simp [transition,hi]
  rw [he]
  exact ((A.forward i hi).choose_spec.2 j).symm

def Adapted.layer (l : ℕ) : Matrix (Belt b l) (Belt q l) K :=
  A.transition.submatrix Subtype.val Subtype.val

lemma Adapted.transport_layer (l : ℕ) :
    A.layer l * (extendK L).submatrix (Subtype.val : Belt q l → P) id = A.M.submatrix Subtype.val id := by
  ext i j
  change ((fun p : Belt q l => A.transition i.val p.val) ᵥ*
    (extendK L).submatrix (Subtype.val : Belt q l → P) id) j = A.M i.val j
  rw [← splice_vec,splice_eq (A.transition i.val) (fun p h => i.property.trans_le (A.support i.val p h)),
    A.transition_eq _ (Nat.zero_le l |>.trans_lt i.property)]

lemma Adapted.transition_bij (l : ℕ) : Function.Bijective (A.layer l).vecMulLinear := by
  constructor
  · intro a b h
    change a ᵥ* A.layer l = b ᵥ* A.layer l at h
    apply A.right_inj l
    dsimp only
    rw [← A.transport_layer,← vecMul_vecMul,h,vecMul_vecMul]
  · intro c
    obtain ⟨a,ha,_⟩ := A.span l c
    refine ⟨a,A.left_inj l ?_⟩
    change a ᵥ* A.layer l ᵥ* _ = _
    rw [vecMul_vecMul,A.transport_layer]
    exact ha

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The square restriction after relabelling has nonzero determinant.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} (A : Adapted L z τ q b)
open Jets Prism Matrix

def Adapted.label (l : ℕ) : Belt b l ≃ Belt q l :=
  Fintype.equivOfCardEq (by
    simpa using (LinearEquiv.ofBijective _ (A.transition_bij l)).finrank_eq)

lemma Adapted.det_ne (l : ℕ) :
    (cutMatrix A.transition (A.label l)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.vecMul_injective_iff_isUnit]
  intro v w h
  apply (A.transition_bij l).1
  funext j
  obtain ⟨i,rfl⟩ := (A.label l).surjective j
  exact congrFun h i

lemma Adapted.scaled_det (l : ℕ) (d : BlockIndex rank → K) (hd : ∀ i, d i ≠ 0)
    (C : Matrix (BlockIndex rank) P (𝓞 K))
    (hc : ∀ i p, (C i p : K) = d i * A.transition i p) :
    (cutMatrix C (A.label l)).det ≠ 0 := by
  have he : (algebraMap (𝓞 K) K).mapMatrix (cutMatrix C (A.label l)) =
      Matrix.diagonal (fun i : Belt b l => d i.val) * cutMatrix A.transition (A.label l) := by
    ext i j
    rw [diagonal_mul]
    exact hc _ _
  have hn : algebraMap (𝓞 K) K (cutMatrix C (A.label l)).det ≠ 0 := by
    rw [RingHom.map_det,he,det_mul,det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hd _) (A.det_ne _)
  exact fun h => hn (by rw [h,map_zero])

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
An integral representative of the dominant graph block.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Jets Prism Matrix
variable {x : Fin 2 → 𝓞 K} {z : K} {τ : Gal(K/ℚ)}

def pole (x : Fin 2 → 𝓞 K) : Two (𝓞 K) := !![x 0,x 1;0,x 0]
def twist (τ : Gal(K/ℚ)) := RingOfIntegers.mapRingHom τ.toRingHom
def atPole (x : Fin 2 → 𝓞 K) (τ : Gal(K/ℚ)) : Two (𝓞 K) := (pole x).map (twist τ)

lemma pole_over (hx : (x 0 : K) * z = (x 1 : K)) (τ : Gal(K/ℚ)) :
    (atPole x τ).map (algebraMap (𝓞 K) K) = τ (x 0) • poleMatrix (τ z) := by
  have he (a : 𝓞 K) : algebraMap (𝓞 K) K (twist τ a) = τ a := rfl
  ext i j
  simp only [atPole,Matrix.map_apply,he,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [pole,poleMatrix,← map_mul,hx]

lemma pole_power (hx : (x 0 : K) * z = (x 1 : K)) (τ : Gal(K/ℚ)) (n : ℕ) :
    (rep n (atPole x τ)).map (algebraMap (𝓞 K) K) = (τ (x 0))^n • route n z τ := by
  rw [rep_map,pole_over hx,← one_mul (poleMatrix (τ z)),← Matrix.smul_mul,rep_mul,
    rep_scalar,Matrix.smul_mul,one_mul]
  rfl

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Integral triangular substitution with a common nonzero multiplier.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
open Jets Prism Matrix

structure Board (L : Forms K P rank) (x : Fin 2 → 𝓞 K) (d : 𝓞 K) (τ : Gal(K/ℚ))
    (q : P → ℕ) (b : BlockIndex rank → ℕ) where
  C : Matrix (BlockIndex rank) P (𝓞 K)
  valid : ∀ i p, C i p ≠ 0 → b i ≤ q p
  label (l : ℕ) : Belt b l ≃ Belt q l
  unit (l : ℕ) : (cutMatrix C (label l)).det ≠ 0
  above (i j) : 0 < b i → i.1 < j.1 → (C * L) i j = 0
  diag (h : H) (i j) : 0 < b ⟨h,i⟩ → (C * L) ⟨h,i⟩ ⟨h,j⟩ =
    d * rep (rank h) (atPole x τ) i j

def multiple (x : Fin 2 → 𝓞 K) (τ : Gal(K/ℚ)) (i : BlockIndex rank) :=
  τ (x 0) ^ rank i.1

def Adapted.board (A : Adapted L z τ q b)
    (h₀ : x 0 ≠ 0) (hx : (x 0 : K)*z = (x 1 : K)) (hd : d ≠ 0)
    (C : Matrix (BlockIndex rank) P (𝓞 K))
    (hc : ∀ i p, (C i p : K) = (d:K) * (multiple x τ i * A.transition i p)) :
    Board L x d τ q b := by
  let f := algebraMap (𝓞 K) K
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have he (i) (hi : 0 < b i) (j) : f ((C*L) i j) =
      (d:K) * (multiple x τ i * A.M i j) := by
    rw [← A.transition_eq i hi,Matrix.mul_apply,map_sum,vecMul,dotProduct,mul_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have ht : f (C i p) = _ := hc i p
    rw [map_mul,ht,mul_assoc,mul_assoc]
    rfl
  refine ⟨C,?_,A.label,?_,?_,?_⟩
  · intro i p hp
    exact A.support i p fun ht => hp (hf (by
      rw [map_zero]; change (C i p : K) = 0
      rw [hc,ht,mul_zero,mul_zero]))
  · intro l
    apply A.scaled_det l (fun i => (d:K) * multiple x τ i) _ C
    · exact fun i p => (hc i p).trans (mul_assoc _ _ _).symm
    intro i
    exact mul_ne_zero (by exact_mod_cast hd)
      (pow_ne_zero _ ((map_ne_zero τ).mpr (by exact_mod_cast h₀)))
  · intro i j hi hij
    exact hf (by rw [he i hi,A.block i j hij,mul_zero,mul_zero,map_zero])
  · intro h i j hi
    apply hf
    rw [he _ hi,A.diag,map_mul]
    exact congrArg ((d:K) * ·) (congrArg (fun M => M i j) (pole_power hx τ (rank h))).symm

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Clearing all adapted changes simultaneously.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
open Jets Prism Matrix

variable {α : Type} [Fintype α] {w : α → Gal(K/ℚ) → P → ℕ}
    {a : α → Gal(K/ℚ) → BlockIndex rank → ℕ}

abbrev Boards (L : Forms K P rank) (x : Fin 2 → 𝓞 K) (d : 𝓞 K)
    (w : α → Gal(K/ℚ) → P → ℕ) (a : α → Gal(K/ℚ) → BlockIndex rank → ℕ) :=
  ∀ u τ, Board L x d τ (w u τ) (a u τ)

lemma boards (h₀ : x 0 ≠ 0) (hx : (x 0 : K)*z = (x 1 : K))
    (A : ∀ u τ, Adapted L z τ (w u τ) (a u τ)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ Nonempty (Boards L x d w a) := by
  obtain ⟨e,he⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) (fun t : α × Gal(K/ℚ) × BlockIndex rank × P =>
      multiple x t.2.1 t.2.2.1 * (A t.1 t.2.1).transition t.2.2.1 t.2.2.2)
  choose c hc using he
  have hd := nonZeroDivisors.coe_ne_zero e
  exact ⟨e.val,hd,⟨fun u τ => (A u τ).board h₀ hx hd
    (Matrix.of fun i p => c (u,τ,i,p)) (fun i p => hc (u,τ,i,p))⟩⟩

lemma labels_bound {ι δ : Type} {a : ι → ℕ} {w : δ → ℕ}
    (f : ∀ l, Belt a l ≃ Belt w l) (N : ℕ) (h : ∀ j, w j ≤ N) (i) : a i ≤ N := by
  by_contra! hi
  exact (h _).not_gt ((f N ⟨i,hi⟩).property)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit inverse for the two triangular graph operations.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [DecidableEq P] [DecidableEq H] (L : Forms K P rank) (F : Spectral.Flag)
open Matrix

def unflag (K : Type) [Field K] [NumberField K] (F : Spectral.Flag) : Two (𝓞 K) :=
  (F.mat⁻¹).map (Int.castRingHom (𝓞 K))

def reversed (K : Type) [Field K] [NumberField K]
    (rank : H → ℕ) (F : Spectral.Flag) : Matrix (BlockIndex rank) (BlockIndex rank) (𝓞 K) :=
  Matrix.blockDiagonal' (fun h => rep (rank h) (unflag K F))

lemma reversed_flags : reversed K rank F * flags K rank F = 1 := by
  let f := blockDiagonal'RingHom (fun h => N (rank h)) (𝓞 K)
  let A (h) := rep (rank h) (unflag K F)
  let B (h) := (rep (rank h) F.mat).map (Int.castRingHom (𝓞 K))
  change f A * f B = 1
  rw [← map_mul,← map_one f]
  congr 1
  funext h
  change A h * B h = 1
  unfold A B unflag
  rw [← rep_map,← Matrix.map_mul,← rep_mul,Matrix.nonsing_inv_mul _ (F.det.symm ▸ isUnit_one),
    rep_one,Matrix.map_one _ (map_zero _) (map_one _)]

def recovery : Matrix (Channel P rank) (Channel P rank) (𝓞 K) :=
  Matrix.fromBlocks 1 (L * reversed K rank F) 0 (reversed K rank F)

lemma recover : recovery L F * flagged L F = 1 := by
  rw [recovery,flagged,Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc,reversed_flags]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Block entries after the inverse flag has been applied.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ}
    {b : BlockIndex rank → ℕ} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
open Jets Prism Matrix

variable [DecidableEq P] (B : Board L x d τ q b) (F : Spectral.Flag)

def rowPull (B : Board L x d τ q b) (F : Spectral.Flag) :
    Matrix (BlockIndex rank) (Channel P rank) (𝓞 K) :=
  B.C * (recovery L F).submatrix Sum.inl id

lemma rowPull_entry (i) (h : H) (j : N (rank h)) :
    rowPull B F i (.inr ⟨h,j⟩) =
      ∑ k, (B.C * L) i ⟨h,k⟩ * rep (rank h) (unflag K F) k j := by
  have hr : rowPull B F i (.inr ⟨h,j⟩) =
      (B.C * (L * reversed K rank F)) i ⟨h,j⟩ := rfl
  rw [hr,← Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_sigma,reversed]
  rw [sum_eq_single_of_mem h (mem_univ _)]
  · simp
  intro g _ hg
  refine sum_eq_zero fun j _ => ?_
  rw [blockDiagonal'_apply_ne _ _ _ hg,mul_zero]

lemma rowPull_above (i) (hi : 0 < b i) (h : H) (hu : i.1 < h) (j : N (rank h)) :
    rowPull B F i (.inr ⟨h,j⟩) = 0 := by
  rw [rowPull_entry]
  exact sum_eq_zero fun j _ => by rw [B.above _ _ hi hu,zero_mul]

lemma rowPull_diag (h : H) (i j : N (rank h)) (hi : 0 < b ⟨h,i⟩) :
    rowPull B F ⟨h,i⟩ (.inr ⟨h,j⟩) =
      d * rep (rank h) (atPole x τ * unflag K F) i j := by
  rw [rowPull_entry,rep_mul,Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun k _ => by rw [B.diag h i k hi,mul_assoc]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The determinant correction for each integral packet substitution.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix

def taps (k : κ) := (B k).C.map V.of

omit [Fintype κ] in
lemma cut_of (k : κ) (l : ℕ) :
    (cutMatrix (taps V B k) ((B k).label l)).det =
      V.of (cutMatrix (B k).C ((B k).label l)).det :=
  (RingHom.map_det V.of _).symm

def Board.vol {t : Gal(K/ℚ)} {q : P → ℕ} {b : BlockIndex rank → ℕ}
    (A : Board L x d t q b) (l : ℕ) := (cutMatrix A.C (A.label l)).det

omit [Fintype κ] in
lemma cut_any (k : κ) (l : ℕ) (D : DecidableEq (Belt (a k) l)) :
    @Matrix.det _ D _ _ _ (cutMatrix (taps V B k) ((B k).label l)) =
      V.of ((B k).vol l) := by
  have aux : ∀ (e : DecidableEq (Belt (a k) l)),
      @Matrix.det _ e _ _ _ (cutMatrix (taps V B k) ((B k).label l)) =
      V.of ((B k).vol l) → @Matrix.det _ D _ _ _ (cutMatrix (taps V B k) ((B k).label l)) =
      V.of ((B k).vol l) := fun e he => by rw [Subsingleton.elim D e]; exact he
  exact aux _ (cut_of V B k l)

def connect : V.Wiring s a w (taps V B) where
  order k i j h := (B k).valid i j (fun e => h (by simp [taps,e]))
  label k l := (B k).label l
  unit k l := by
    rw [cut_any V B k l,V.ev_of]
    have hz : (B k).vol l ≠ 0 := (B k).unit l
    exact (map_ne_zero _).mpr (by exact_mod_cast hz)

variable [DecidableEq P] (F : Spectral.Flag)
def reverseMap : Matrix (Channel P rank) (Channel P rank) V.R :=
  (recovery L F).map V.of

lemma reverseMap_inverse :
    reverseMap (L:=L) V F * (flagged L F).map V.of = 1 := by
  rw [reverseMap,← Matrix.map_mul,recover,Matrix.map_one _ (map_zero _) (map_one _)]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Exact composition of the packet substitution with the diagonal weighted inverse.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable [DecidableEq P] (F : Spectral.Flag)
    (r : Channel P rank → V.R)

def composite :
    Matrix (BlockIndex rank × κ) (Channel P rank) V.R :=
  bySlot (P:=V) (taps V B) * (chooseRow V κ (Sum.inl : P → Channel P rank) *
    reverseMap (L:=L) V F * Matrix.diagonal r)

omit [Fintype κ] in
lemma chosen (y : P × κ) (j : Channel P rank) :
    (chooseRow V κ (Sum.inl : P → Channel P rank) * reverseMap (L:=L) V F) y j =
      V.of (recovery L F (.inl y.1) j) := by
  simp [chooseRow,Matrix.mul_apply,reverseMap]

lemma composite_entry (k : κ) (i : BlockIndex rank) (j : Channel P rank) :
    composite V B F r (i,k) j = V.of (rowPull (B k) F i j) * r j := by
  rw [composite,← Matrix.mul_assoc,Matrix.mul_diagonal]
  congr 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,rowPull,Matrix.mul_apply,map_sum]
  refine sum_congr rfl fun p _ => ?_
  simp [chosen,bySlot_entry,taps]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Transporting the successive pivot certificate along an arbitrary relabelling.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ : Type} {m : ℕ} {s : κ → Slot p K} {q r t : κ → ℕ}
variable {U : P.Space κ} {i : κ} {d c : ℝ}

lemma Route.change {δ : Type} {V : P.Space δ} (h : P.Route s U q t d)
    (f : δ ≃ κ) (hf : ∀ v ∈ V, v ∘ f.symm ∈ U) :
    P.Route (s ∘ f) V (q ∘ f) (t ∘ f) d := by
  induction h with
  | finish => exact .finish
  | @add t i c d hl hc _ ih =>
    apply Route.add (i:=f.symm i)
    · simpa using hl
    · intro v hv hr a he hn
      simp only [Function.comp_apply,Equiv.apply_symm_apply]
      apply hc (v ∘ f.symm) (hf v hv)
      · intro j
        have hj : P.eta ((s ∘ f) (f.symm j)) ^ (t ∘ f) (f.symm j) ∣ v (f.symm j) :=
          hr (f.symm j)
        simpa using hj
      · simpa using he
      · simpa using hn
    · have he : bump t i ∘ f = bump (t ∘ f) (f.symm i) := by
        funext j
        simp [bump]
        rw [f.eq_symm_apply]
      rwa [he] at ih
  | lower _ hc ih => exact ih.lower hc

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
Earlier columns can be divided by the common weight at the depth guaranteed by saturation.
-/
noncomputable section
namespace OAI.NumberTheory.Beal.Jets.Prism
open NumberField Finset
open scoped Classical Matrix
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
variable {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β] {m : ℕ}
    {s : κ → Slot p K} {t q : κ → ℕ} {U V : P.Space κ}
    {d e : ℝ} {x : P.R} {B : Matrix κ β P.R}
lemma carry_deep (h : P.Priced m s q B d e) (hc : P.Comparable)
    (u : Slot p K) {y z : P.R} (hy : P.isTeich y) (hz : P.isTeich z)
    (hyn : y ≠ 0) (hzn : z ≠ 0) (hg : P.w u z + e ≤ P.w u y) (A : κ → P.R)
    (ha : ∀ i, y ∣ A i) :
    ∃ a : κ → P.R, (∀ i, 0 < q i → A i = z * a i) ∧
      (a ∈ B.mulVecLin.range ∨ P.Accepts e a) := by
  obtain ⟨t,ht,htn,htw,_⟩ := h.stair.sat
  have hn : t ≠ 0 := fun he => htn u (by rw [he,map_zero])
  have hz' := P.teich_ne hz hzn u
  have hd : z*t ∣ y := hc _ _ (P.teich_mul hz ht) hy u
    (by rw [map_mul]; exact mul_ne_zero hz' (htn u)) (P.teich_ne hy hyn u)
    (by rw [P.w_mul hz' (htn u),htw]; exact hg)
  choose a he using fun i => hd.trans (ha i)
  refine ⟨fun i => t * a i,fun i _ => ?_,Or.inr ⟨t,ht,hn,fun i => (htw i).ge,fun i => dvd_mul_right _ _⟩⟩
  rw [he,mul_assoc]

end OAI.NumberTheory.Beal.Jets.Prism
end

/-
SPDX-License-Identifier: Apache-2.0
After weighting, the current diagonal is a full symmetric power of a two-column input.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable [DecidableEq P] (F : Spectral.Flag)
    (r : Channel P rank → V.R)

def coreInput (x : Fin 2 → 𝓞 K) (τ : κ → Gal(K/ℚ)) (F : Spectral.Flag) (R : V.R)
    (k : κ) : Two V.R :=
  (atPole x (τ k) * unflag K F).map V.of * stretch R

def leading (x : Fin 2 → 𝓞 K) (d : 𝓞 K) (τ : κ → Gal(K/ℚ)) (F : Spectral.Flag)
    (R : V.R) (n : ℕ) : Matrix (κ × N n) (N n) V.R :=
  V.of d • homogeneous (P:=V) n (coreInput V x τ F R)

lemma composite_diag (h : H) (i j : N (rank h)) (k : κ)
    (hi : 0 < a k ⟨h,i⟩) {z R : V.R} (he : r (.inr ⟨h,j⟩) = z * R ^ j.val) :
    composite V B F r (⟨h,i⟩,k) (.inr ⟨h,j⟩) =
      z * leading V x d τ F R (rank h) (k,i) j := by
  rw [composite_entry,rowPull_diag _ _ _ _ _ hi,he,map_mul]
  simp only [leading,Matrix.smul_apply,smul_eq_mul,homogeneous,Matrix.of_apply,
    coreInput,rep_right,← rep_map,Matrix.map_apply]
  ring

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The triangular gap condition and its effect on the weighted columns.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable [DecidableEq P] {F : Spectral.Flag}
    {r : Channel P rank → V.R} {R : V.R} {c e : H → ℝ} {m : ℕ} {z : H → V.R}
    {u : Slot p K}

def quota (a : κ → BlockIndex rank → ℕ) (h : H) (k : κ × N (rank h)) :=
  a k.1 ⟨h,k.2⟩

structure Tempered (V : Prism p K) (u : Slot p K) (R : V.R) (z : H → V.R)
    (r : Channel P rank → V.R) (e : H → ℝ) : Prop where
  pure : ∀ j, V.isTeich (r j)
  nonzero : ∀ j, r j ≠ 0
  pureZ : ∀ h, V.isTeich (z h)
  nz : ∀ h, z h ≠ 0
  eqn : ∀ h i, r (.inr ⟨h,i⟩) = z h * R ^ i.val
  early : ∀ h p, V.w u (z h) + e h ≤ V.w u (r (.inl p))
  gap : ∀ h g, g < h → ∀ j, V.w u (z h) + e h ≤ V.w u (r (.inr ⟨g,j⟩))

def Scheme (V : Prism p K) (s : κ → Slot p K)
    (a : κ → BlockIndex rank → ℕ) (x : Fin 2 → 𝓞 K) (d : 𝓞 K) (τ : κ → Gal(K/ℚ))
    (F : Spectral.Flag) (m : ℕ) (R : V.R) (c e : H → ℝ) :=
  ∀ h, V.Priced m (repeatSlot (rank h) s) (quota a h)
    (leading V x d τ F R (rank h)) (c h) (e h)

def levy (V : Prism p K) (s : κ → Slot p K) (a : κ → BlockIndex rank → ℕ)
    (z : H → V.R) (c : H → ℝ) (h : H) :=
  c h + V.scaleVal (repeatSlot (rank h) s) (fun _ => z h) (quota a h)

def inBlock (F : Spectral.Flag) (r : Channel P rank → V.R) (h : H) : Channel P rank → κ × N (rank h) → V.R :=
  fun j y => composite V B F r (⟨h,y.2⟩,y.1) j

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The scaled graph is a family of paid jet blocks.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable [DecidableEq P] {F : Spectral.Flag}
    {r : Channel P rank → V.R} {R : V.R} {c e : H → ℝ} {m : ℕ} {z : H → V.R}
    {u : Slot p K}

variable (hc : V.Comparable) (hs : Scheme V s a x d τ F m R c e)
    (ht : Tempered V u R z r e)

def paid_graph (hc : V.Comparable) (hs : Scheme V s a x d τ F m R c e)
    (ht : Tempered V u R z r e) : Groups V m s a (composite V B F r) (levy V s a z c) := by
  intro h
  change V.Paid m (repeatSlot (rank h) s) (quota a h) (inBlock V B F r h) _
  refine { cols := N (rank h)
           B := leading V x d τ F R (rank h)
           e := e h
           net := c h
           price := hs h
           z := z h
           alive := fun i => V.teich_ne (ht.pureZ h) (ht.nz h) _
           fee := le_rfl
           carry := ?_ }
  intro j
  have hd (v : Channel P rank) (y : κ × N (rank h)) :
      r v ∣ inBlock V B F r h v y := by
    rw [inBlock,composite_entry]
    exact dvd_mul_left _ _
  rcases j with p|⟨g,j⟩
  · exact carry_deep (hs h) hc u (ht.pure _) (ht.pureZ h) (ht.nonzero _) (ht.nz h)
      (ht.early h p) _ (hd _)
  rcases lt_trichotomy g h with he|rfl|he
  · exact carry_deep (hs h) hc u (ht.pure _) (ht.pureZ h) (ht.nonzero _) (ht.nz h)
      (ht.gap h g he j) _ (hd _)
  · let M := leading V x d τ F R (rank g)
    refine ⟨M.col j,?_,Or.inl ⟨_,Matrix.mulVec_single_one M j⟩⟩
    exact fun y hi => composite_diag V B F r _ y.2 j y.1 hi (ht.eqn g j)
  refine ⟨0,?_,Or.inl (Submodule.zero_mem _)⟩
  intro y hy
  rw [inBlock,composite_entry,rowPull_above _ _ _ hy _ he, map_zero,zero_mul,Pi.zero_apply,mul_zero]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Specializing the jet exchange to a priced graph.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable [DecidableEq P] {F : Spectral.Flag}
    {r : Channel P rank → V.R} {R : V.R} {c e : H → ℝ} {m : ℕ} {z : H → V.R}
    {u : Slot p K}

variable (hc : V.Comparable) (hs : Scheme V s a x d τ F m R c e)
    (ht : Tempered V u R z r e)

def graph_case (hc : V.Comparable) (hs : Scheme V s a x d τ F m R c e)
    (ht : Tempered V u R z r e) (hi : Function.Injective s)
    (hm : ∀ k, (s k).1 ≤ m) {N₀ : ℕ} (hw : ∀ k j, w k j ≤ N₀)
    {D : Band} {U : ℝ} {f : Channel P rank → ℝ}
    (hr : ∀ j, V.w u (r j) ≤ D.lo * f j) (hu : ∀ j, f j ∈ Set.Icc 0 U) :
    SlotCase V m N₀ s w Sum.inl (flagged L F) f U D a (taps V B) where
  sel := Sum.inl_injective
  distinct := hi
  shifts := hm
  order k := labels_bound (B k).label N₀ (hw k)
  count := hw
  wiring := connect V B s
  u := u
  gain := levy V s a z c
  inv := reverseMap (L:=L) V F
  inverse := reverseMap_inverse V F
  weights := r
  pure := ht.pure
  nz := ht.nonzero
  room := hr
  range := hu
  groups := paid_graph V B s hc hs ht

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The determinant of the shifted two-column input, including its algebraic factor.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix

variable {F : Spectral.Flag} {R : V.R}

lemma eval_nonzero {y : 𝓞 K} (hy : y ≠ 0) (i : Slot p K) : V.ev i (V.of y) ≠ 0 := by
  rw [V.ev_of]
  exact (map_ne_zero _).mpr (by exact_mod_cast hy)

omit [Fintype κ] in
lemma core_det (τ : κ → Gal(K/ℚ)) (x : Fin 2 → 𝓞 K) (F : Spectral.Flag) (R : V.R) (k : κ) :
    (coreInput V x τ F R k).det = V.of (twist (τ k) (x 0)) ^ 2 * R := by
  have hu : (unflag K F).det = 1 := by
    unfold unflag
    change ((Int.castRingHom (𝓞 K)).mapMatrix (F.mat⁻¹)).det = 1
    rw [← RingHom.map_det,Matrix.det_nonsing_inv,F.det,Ring.inverse_one,map_one]
  have hd : (stretch R).det = R := by simp [stretch]
  rw [coreInput,Matrix.det_mul,hd]
  congr 1
  change (V.of.mapMatrix _).det = _
  rw [← RingHom.map_det,Matrix.det_mul,hu,mul_one,atPole]
  simp [Matrix.det_fin_two,pole,pow_two]

omit [Fintype κ] in
lemma twist_ne {y : 𝓞 K} (hy : y ≠ 0) (σ : Gal(K/ℚ)) : twist σ y ≠ 0 := by
  intro he
  have hz : σ (y : K) = 0 := congrArg (fun t : 𝓞 K => (t:K)) he
  exact hy (by exact_mod_cast (map_eq_zero_iff σ σ.injective).mp hz)

omit [Fintype κ] in
lemma regular_core (τ : κ → Gal(K/ℚ)) (h₀ : x 0 ≠ 0) (F : Spectral.Flag)
    (hr : ∀ i, V.ev i R ≠ 0) : Regular V s (coreInput V x τ F R) := by
  intro i
  rw [core_det,map_mul,map_pow]
  exact mul_ne_zero (pow_ne_zero _ (eval_nonzero V (twist_ne h₀ _) _)) (hr _)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Summation over all monomial coordinates at a single slot.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable (t : κ → ℕ) (o : H → κ → ℕ) (g r : ℝ) (R : V.R)
    (τ : κ → Gal(K/ℚ)) (F : Spectral.Flag)
open OrderTriple.Sym

def mult (rank : H → ℕ) (t : κ → ℕ) (o : H → κ → ℕ) (k : κ) (i : BlockIndex rank) :=
  o i.1 k + i.2.val * t k

def loadAt (t o : κ → ℕ) (n : ℕ) (k : κ) := (n+1:ℝ) * meanOrder n t o k

omit [Fintype H] [LinearOrder H] [Fintype κ] in
lemma quota_mult (h : H) :
    quota (mult rank t o) h = plus (orders (rank h) t) (o h) := by
  funext i
  exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))

omit [Fintype H] [LinearOrder H] [Fintype κ] in
lemma sum_mult (h : H) (k : κ) :
    ∑ i : N (rank h), (mult rank t o k ⟨h,i⟩ : ℝ) = loadAt t (o h) (rank h) k := by
  simp only [mult,Nat.cast_add,Nat.cast_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul,loadAt,meanOrder,Pi.add_apply,Pi.smul_apply,smul_eq_mul,count]
  rw [← linear,linear_eq]
  simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

omit [Fintype H] [LinearOrder H] in
lemma scale_mult (h : H) (y : V.R) :
    V.scaleVal (repeatSlot (rank h) s) (fun _ => y) (quota (mult rank t o) h) =
      ∑ k, loadAt t (o h) (rank h) k * V.w (s k) y := by
  rw [scaleVal,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mult t o h k,Finset.sum_mul]
  rfl

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The flag weight occurs with the mean order of each symmetric block.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable (t : κ → ℕ) (o : H → κ → ℕ) (g r : ℝ) (R : V.R)
    (τ : κ → Gal(K/ℚ)) (F : Spectral.Flag)
open OrderTriple.Sym

def stretchCost (t o : κ → ℕ) (n : ℕ) (k : κ) :=
  mixed n * (t k:ℝ) + linear n * (o k:ℝ)

def factorCost (s : κ → Slot p K) (t o : κ → ℕ) (x : Fin 2 → 𝓞 K)
    (d : 𝓞 K) (τ : κ → Gal(K/ℚ)) (n : ℕ) (k : κ) :=
  loadAt t o n k * V.w (s k) (V.of d) +
    2 * stretchCost t o n k * V.w (s k) (V.of (twist (τ k) (x 0)))

def basic (s : κ → Slot p K) (t o : κ → ℕ) (x : Fin 2 → 𝓞 K)
    (d : 𝓞 K) (τ : κ → Gal(K/ℚ)) (g : ℝ) (n : ℕ) :=
  index n * g + (n+1:ℝ)*V.quadratic s (meanOrder n t o) +
    ∑ k, factorCost V s t o x d τ n k

def assessed (s : κ → Slot p K) (t : κ → ℕ) (o : H → κ → ℕ)
    (x : Fin 2 → 𝓞 K) (d : 𝓞 K) (τ : κ → Gal(K/ℚ)) (g r : ℝ) (rank : H → ℕ) (h : H) :=
  basic V s t (o h) x d τ g (rank h) +
    ∑ k, loadAt t (o h) (rank h) k * (rank h : ℝ) / 2 * r

omit [Fintype κ] in
lemma stretch_eq (o : κ → ℕ) (n : ℕ) (k : κ) :
    2 * stretchCost t o n k = (n:ℝ) * loadAt t o n k - index n * (t k:ℝ) := by
  have he := eq_sub_of_add_eq (mixed_eq n)
  simp only [stretchCost,he,linear_eq,loadAt,meanOrder,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,count]
  ring

def gross (s : κ → Slot p K) (t : κ → ℕ) (g r : ℝ) :=
  g + V.quadratic s (count t) / 2 + (∑ k, (t k:ℝ)) * r/2

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Exact price after removing the trace contribution of the common flag.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable (t : κ → ℕ) (o : H → κ → ℕ) (g r : ℝ) (R : V.R)
    (τ : κ → Gal(K/ℚ)) (F : Spectral.Flag)
open OrderTriple.Sym

omit [Fintype κ] in
lemma core_charge (k) (hx : x 0 ≠ 0) (hr : ∀ i, V.ev i R ≠ 0) (hw : ∀ i, V.w i R = r) :
    V.w (s k) (coreInput V x τ F R k).det =
      2*V.w (s k) (V.of (twist (τ k) (x 0))) + r := by
  have hn := eval_nonzero V (twist_ne hx (τ k)) (s k)
  rw [core_det,V.w_mul (by rw [map_pow]; exact pow_ne_zero _ hn) (hr _),V.w_pow,hw]
  norm_num

omit [Fintype H] [LinearOrder H] in
lemma assess_eq (h : H) (hx : x 0 ≠ 0) (hr : ∀ i, V.ev i R ≠ 0) (hw : ∀ i, V.w i R = r) :
    expense (rank h) V s (coreInput V x τ F R) t (o h) (gross V s t g r) +
      V.scaleVal (repeatSlot (rank h) s) (fun _ => V.of d) (quota (mult rank t o) h) =
      assessed V s t o x d τ g r rank h := by
  rw [scale_mult,assessed,basic,expense,gross,add_sub_right_comm,add_sub_cancel_right,
    mul_add]
  have he (n : ℕ) : index n * ((∑ k, (t k:ℝ)) * r / 2) =
      ∑ k, index n * ((t k:ℝ) * r / 2) := by rw [← mul_sum,← Finset.sum_div,← Finset.sum_mul]
  rw [he]
  rw [add_right_comm (index _ * g)]
  simp only [add_assoc]
  congr 1
  congr 1
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [core_charge V s r R τ F k hx hr hw]
  change _ + (stretchCost t (o h) (rank h) k * _ + _) = _
  unfold factorCost
  linear_combination (r/2) * stretch_eq t (o h) (rank h) k

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Constructing all leading certificates from one primary route.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
variable [LinearOrder H] {L : Forms K P rank} {x : Fin 2 → 𝓞 K} {d : 𝓞 K}
    {p : Nat.Primes} (V : Jets.Prism p K) {κ : Type} [Fintype κ]
    {τ : κ → Gal(K/ℚ)} {w : κ → P → ℕ} {a : κ → BlockIndex rank → ℕ}
    (B : ∀ k, Board L x d (τ k) (w k) (a k)) (s : κ → Jets.Slot p K)
open Jets Jets.Prism Jets.Frame Matrix
variable (t : κ → ℕ) (o : H → κ → ℕ) (g r : ℝ) (R : V.R)
    (τ : κ → Gal(K/ℚ)) (F : Spectral.Flag)
open OrderTriple.Sym

omit [LinearOrder H] [Fintype H] in
lemma priced_lead (h : H) {m : ℕ} (hm : ∀ k, (s k).1 ≤ m)
    (hi : Function.Injective s) (hx : x 0 ≠ 0) (hd : d ≠ 0)
    (hr : ∀ i, V.ev i R ≠ 0) (hw : ∀ i, V.w i R = r)
    (hp : V.Route s (primary (P:=V) (coreInput V x τ F R)).mulVecLin.range t 0
      (gross V s t g r)) :
    ∃ e, V.Priced m (repeatSlot (rank h) s) (quota (mult rank t o) h)
      (leading V x d τ F R (rank h)) (assessed V s t o x d τ g r rank h) e := by
  have ht := regular_core V s τ hx F hr
  have hn (i) := eval_nonzero V hd (repeatSlot (rank h) s i)
  refine price (s:=repeatSlot (rank h) s) (fun i => hm i.1) ((homogeneous_full (rank h) hi ht).smul hn) ?_
  rw [← assess_eq V s t o g r R τ F h hx hr hw,quota_mult]
  exact (Sym.power hp hi ht (rank h) (o h)).smul hn

omit [LinearOrder H] [Fintype H] in
lemma assessment {m : ℕ} (hm : ∀ k, (s k).1 ≤ m)
    (hi : Function.Injective s) (hx : x 0 ≠ 0) (hd : d ≠ 0)
    (hr : ∀ i, V.ev i R ≠ 0) (hw : ∀ i, V.w i R = r)
    (hp : V.Route s (primary (P:=V) (coreInput V x τ F R)).mulVecLin.range t 0
      (gross V s t g r)) :
    ∃ e, Scheme V s (mult rank t o) x d τ F m R (assessed V s t o x d τ g r rank) e := by
  choose e he using fun h : H => priced_lead (rank:=rank) V s t o g r R τ F h hm hi hx hd hr hw hp
  exact ⟨e,he⟩

end OrderTriple.Graph
end
