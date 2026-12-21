import Conjectures.Erdos.Oai14OrderTriple.Deductions
import Conjectures.Erdos.Oai14OrderTriple.Income
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-
SPDX-License-Identifier: Apache-2.0
Pulling scalar, packet and symmetric block orders onto an orbit.
-/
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

def demand (rank : H → ℕ) (q : α → ℕ) (O : H → Orders K α)
    (u : α) (τ : Gal(K/ℚ)) (i : BlockIndex rank) := O i.1 u τ + i.2.val*q u

def activeOrders (A : ↥M.pieces) (q : α → ℕ) :=
  Prism.across (Gal(K/ℚ)) (patternAt A q)
def extras (A : ↥M.pieces) (O : H → Orders K α) (h : H) := M.orders A (O h)

variable (J : Boards L x d w (demand rank q O))
def onCell (A : ↥M.pieces) (k : M.Bundle A) :
    Board L x d k.2 (M.input w A k) (mult rank (activeOrders A q) (extras A O) k) :=
  J k.1.val.2 k.2

def offersAt (V : Prism v.resPrime K) (M : Mosaic v.resPrime f) (N₀ : ℕ) :=
  ∑ A, (A : ↥M.pieces).val.width * revenue V (M.slot A) (onCell J A) N₀ 0

def obligation (f : α → Band) (a : α → Gal(K/ℚ) → BlockIndex rank → ℕ) (u : H → ℝ) :=
  ∑ i : BlockIndex rank, u i.1 * breadth f (fun j τ => a j τ i)

omit [LinearOrder H] [Fintype H] in
lemma fuel_slot (A : ↥M.pieces) (h : H) :
    fuel rank (activeOrders A q) (extras A O) h =
      ∑ i : N (rank h), ∑ k, (M.orders A (fun j τ => demand rank q O j τ ⟨h,i⟩) k : ℝ) := by
  rw [fuel,sum_comm (f:=fun i k => (M.orders A
    (fun j τ => demand rank q O j τ ⟨h,i⟩) k : ℝ))]
  exact sum_congr rfl fun k _ => (sum_mult (rank:=rank)
    (activeOrders A q) (extras A O) h k).symm

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Factoring the determinant of each integral restriction into its intrinsic determinant and the clearing factors.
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

def Adapted.vol (A : Adapted L z τ q b) (l : ℕ) :=
  (cutMatrix A.transition (A.label l)).det

def Consistent (A : Adapted L z τ q b) (B : Board L x d τ q b) :=
  ∀ l, (B.vol l:K) =
    (∏ i : Belt b l, (d:K)*multiple x τ i.val) * A.vol l

lemma consistent (A : Adapted L z τ q b) (h₀ : x 0 ≠ 0) (hx : (x 0 : K)*z = (x 1 : K))
    (hd : d ≠ 0) (C : Matrix (BlockIndex rank) P (𝓞 K))
    (hc : ∀ i p, (C i p : K) = (d:K) * (multiple x τ i * A.transition i p)) :
    Consistent A (A.board h₀ hx hd C hc) := by
  intro l
  let e (i : Belt b l) := (d:K)*multiple x τ i.val
  have he : (algebraMap (𝓞 K) K).mapMatrix (cutMatrix C (A.label l)) =
      Matrix.diagonal e * cutMatrix A.transition (A.label l) := by
    ext i j
    rw [diagonal_mul]
    exact (hc _ _).trans (mul_assoc _ _ _).symm
  change algebraMap (𝓞 K) K (cutMatrix C (A.label l)).det = _
  rw [RingHom.map_det,he,det_mul,det_diagonal]
  rfl

variable {α : Type} [Fintype α] {w : α → Gal(K/ℚ) → P → ℕ}
    {a : α → Gal(K/ℚ) → BlockIndex rank → ℕ}

lemma factor_boards (h₀ : x 0 ≠ 0) (hx : (x 0 : K)*z = (x 1 : K))
    (A : ∀ u τ, Adapted L z τ (w u τ) (a u τ)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∃ J : Boards L x d w a, ∀ u τ, Consistent (A u τ) (J u τ) := by
  obtain ⟨e,he⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) (fun t : α × Gal(K/ℚ) × BlockIndex rank × P =>
      multiple x t.2.1 t.2.2.1 * (A t.1 t.2.1).transition t.2.2.1 t.2.2.2)
  choose c hc using he
  have hd := nonZeroDivisors.coe_ne_zero e
  exact ⟨e.val,hd,fun u τ => (A u τ).board h₀ hx hd
    (Matrix.of fun i p => c (u,τ,i,p)) (fun i p => hc (u,τ,i,p)),
    fun u τ => consistent _ _ _ _ _ _⟩

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Discounted valuations and the number of counted layers in an integral restriction.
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

def chargeAt (v : FinPlace K) (τ : Gal(K/ℚ)) (y : K) : ℝ := -log ‖emb v τ y‖

lemma charge_mul (v : FinPlace K) (τ : Gal(K/ℚ)) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    chargeAt v τ (y*z) = chargeAt v τ y + chargeAt v τ z := by
  simp only [chargeAt,map_mul,norm_mul,log_mul (norm_ne_zero_iff.mpr ((map_ne_zero (emb v τ)).mpr hy))
    (norm_ne_zero_iff.mpr ((map_ne_zero (emb v τ)).mpr hz)),neg_add]

lemma charge_prod {ι : Type} [Fintype ι] (v : FinPlace K) (τ : Gal(K/ℚ))
    (y : ι → K) (hy : ∀ i, y i ≠ 0) :
    chargeAt v τ (∏ i,y i) = ∑ i, chargeAt v τ (y i) := by
  rw [chargeAt,map_prod,norm_prod,log_prod
    (fun i _ => norm_ne_zero_iff.mpr ((map_ne_zero (emb v τ)).mpr (hy i))),← sum_neg_distrib]
  rfl

lemma charge_twist (v : FinPlace K) (τ : Gal(K/ℚ)) (y : K) :
    chargeAt v τ (τ y) = chargeAt v 1 y := by
  have he : emb v τ (τ y) = emb v 1 y := by
    rw [emb_apply,emb_apply]
    simp
  rw [chargeAt,he,chargeAt]

omit [Fintype H] [LinearOrder H] in
lemma charge_multiple (v : FinPlace K) (τ : Gal(K/ℚ)) (x : Fin 2 → 𝓞 K)
    (i : BlockIndex rank) :
    chargeAt v τ (multiple x τ i) = rank i.1 * chargeAt v 1 (x 0) := by
  rw [← charge_twist v τ (x 0),multiple,chargeAt,chargeAt,map_pow,norm_pow,log_pow,mul_neg]

lemma layer_sum {ι : Type} [Fintype ι] (b : ι → ℕ) {N : ℕ} (h : ∀ i, b i ≤ N)
    (w : ι → ℝ) :
    ∑ l ∈ range N, ∑ i : Belt b l, w i.val = ∑ i, (b i:ℝ)*w i := by
  have he (l) : ∑ i : Belt b l, w i.val = ∑ i, if l < b i then w i else 0 := by
    rw [← sum_filter,sum_subtype _ (by simp : ∀ i, i ∈ univ.filter (fun i => l < b i) ↔ l < b i)]
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show (range N).filter (· < b i) = range (b i) by
    ext l; simp only [mem_filter,mem_range]; exact and_iff_right_of_imp fun hl => hl.trans_le (h i)]
  simp

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The intrinsic change of basis cost left after stripping out both clearing factors.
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

variable {A : Adapted L z τ q b} {B : Board L x d τ q b} (v : FinPlace K)

lemma charge_layer (h : Consistent A B) (h₀ : x 0 ≠ 0) (hd : d ≠ 0) (l) :
    chargeAt v τ (B.vol l) =
      (∑ i : Belt b l, (chargeAt v τ d + rank i.val.1 * chargeAt v 1 (x 0))) +
        chargeAt v τ (A.vol l) := by
  have h₁ : (d : K) ≠ 0 := by exact_mod_cast hd
  have h₂ (i : BlockIndex rank) : multiple x τ i ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero τ).mpr (by exact_mod_cast h₀))
  have he (i : Belt b l) : (d:K)*multiple x τ i.val ≠ 0 := mul_ne_zero h₁ (h₂ _)
  rw [h,charge_mul _ _ (show (∏ i : Belt b l,(d:K)*multiple x τ i.val) ≠ 0 from prod_ne_zero_iff.mpr fun i _ => he i) (show A.vol l ≠ 0 from A.det_ne l),
    charge_prod _ _ _ he]
  apply congrArg (· + _)
  exact sum_congr rfl fun i _ => by rw [charge_mul _ _ h₁ (h₂ _),charge_multiple]

def Adapted.localDet (A : Adapted L z τ q b) (v : FinPlace K) (N : ℕ) :=
  ∑ l ∈ range N, chargeAt v τ (A.vol l)

lemma charge_layers (h : Consistent A B) (h₀ : x 0 ≠ 0) (hd : d ≠ 0) {N : ℕ}
    (hm : ∀ j, q j ≤ N) :
    ∑ l ∈ range N, chargeAt v τ (B.vol l) =
      (∑ i, (b i:ℝ) * (chargeAt v τ d + rank i.1 * chargeAt v 1 (x 0))) +
        A.localDet v N := by
  simp only [charge_layer v h h₀ hd]
  rw [sum_add_distrib,layer_sum b (labels_bound B.label N hm) (fun i => chargeAt v τ d + rank i.1 * chargeAt v 1 (x 0))]
  rfl

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The effect of every algebraic multiplier at an incident prime-power lift.
-/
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
variable {A : ↥M.pieces} {z : K}
    (J : Boards L x d w (demand rank q O))
    (T : ∀ u τ, Adapted L z τ (w u τ) (demand rank q O u τ))
    (hc : ∀ u τ, Consistent (T u τ) (J u τ))
    (h₀ : x 0 ≠ 0) (hd : d ≠ 0) (hw : ∀ i τ j, w i τ j ≤ N₀)

lemma branch_charge (A : ↥M.pieces) (k : M.Bundle A) (y : 𝓞 K) :
    V.w (M.slot A k) (V.of y) =
      chargeAt v k.2 y / Atlas.factor v.resPrime (shiftAt A k.1) := by
  rw [Prism.w,V.ev_of]
  rfl

lemma branch_twist (A : ↥M.pieces) (k : M.Bundle A) (y : 𝓞 K) :
    V.w (M.slot A k) (V.of (twist k.2 y)) =
      chargeAt v 1 y / Atlas.factor v.resPrime (shiftAt A k.1) := by
  rw [branch_charge,chargeAt,emb_twist]
  rfl

lemma slot_fee (V : Prism v.resPrime K) (A : ↥M.pieces) (k : M.Bundle A) (l : ℕ) :
    (connect V (onCell J A) (M.slot A)).fee k l =
      chargeAt v k.2 ((J k.1.val.2 k.2).vol l) / Atlas.factor v.resPrime (shiftAt A k.1) := by
  unfold Wiring.fee
  simp only [connect]
  rw [cut_any,branch_charge]
  rfl

omit [LinearOrder H] [Fintype H] in
lemma slot_factor (V : Prism v.resPrime K) (A : ↥M.pieces) (k : M.Bundle A) (h : H) :
    factorCost V (M.slot A) (activeOrders A q) (extras A O h) x d Prod.snd (rank h) k =
      ((∑ i : N (rank h), (demand rank q O k.1.val.2 k.2 ⟨h,i⟩:ℝ) *
        (chargeAt v k.2 d + (rank h : ℝ) * chargeAt v 1 (x 0))) -
        index (rank h)*(q k.1.val.2:ℝ)*chargeAt v 1 (x 0)) /
          Atlas.factor v.resPrime (shiftAt A k.1) := by
  rw [factorCost,branch_charge,branch_twist,stretch_eq,← Finset.sum_mul]
  have he : (∑ i : N (rank h), (demand rank q O k.1.val.2 k.2 ⟨h,i⟩:ℝ)) =
      loadAt (activeOrders A q) (extras A O h) (rank h) k :=
    sum_mult (rank:=rank) (activeOrders A q) (extras A O) h k
  rw [he,show activeOrders A q k = q k.1.val.2 from rfl]
  ring

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of denominator factors between leading rows and filtration determinants.
-/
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
variable {A : ↥M.pieces} {z : K}
    (J : Boards L x d w (demand rank q O))
    (T : ∀ u τ, Adapted L z τ (w u τ) (demand rank q O u τ))
    (hc : ∀ u τ, Consistent (T u τ) (J u τ))
    (h₀ : x 0 ≠ 0) (hd : d ≠ 0) (hw : ∀ i τ j, w i τ j ≤ N₀)

def intrinsic (v : FinPlace K) (N₀ : ℕ) (x : Fin 2 → 𝓞 K) (i : α) (τ : Gal(K/ℚ)) :=
  (T i τ).localDet v N₀ + totalIndex rank*(q i:ℝ)*chargeAt v 1 (x 0)

include hc h₀ hd hw in
lemma clear_one (V : Prism v.resPrime K) (A : ↥M.pieces) (k : M.Bundle A) :
    (∑ h, factorCost V (M.slot A) (activeOrders A q) (extras A O h) x d Prod.snd (rank h) k) -
      (∑ l ∈ range N₀, (connect V (onCell J A) (M.slot A)).fee k l) =
    -intrinsic T v N₀ x k.1.val.2 k.2 / Atlas.factor v.resPrime (shiftAt A k.1) := by
  simp only [slot_fee,slot_factor,← Finset.sum_div,← sub_div]
  rw [charge_layers v (hc _ _) h₀ hd (hw _ _),Fintype.sum_sigma,sum_sub_distrib]
  simp only [intrinsic,totalIndex,Finset.sum_mul]
  ring

include hc h₀ hd hw in
lemma clear_cell (V : Prism v.resPrime K) (A : ↥M.pieces) :
    revenue V (M.slot A) (onCell J A) N₀ 0 =
      (∑ h, (rank h+1:ℝ)*V.quadratic (M.slot A)
        (meanOrder (rank h) (activeOrders A q) (extras A O h))) -
      (∑ k : M.Bundle A, intrinsic T v N₀ x k.1.val.2 k.2 /
        Atlas.factor v.resPrime (shiftAt A k.1)) - packets V (M.slot A) (M.input w A) := by
  unfold revenue
  simp only [basic,mul_zero,zero_add,sum_add_distrib]
  rw [add_sub_assoc,sub_eq_add_neg (∑ h, (rank h+1:ℝ)*_)]
  congr 2
  rw [sum_comm,Wiring.charge,← sum_sub_distrib,← sum_neg_distrib]
  exact sum_congr rfl fun k _ => (clear_one J T hc h₀ hd hw V A k).trans (neg_div ..)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Reassembling charges on the original mesh and isolating the quadratic contact terms.
-/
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
variable {A : ↥M.pieces} {z : K}
    (J : Boards L x d w (demand rank q O))
    (T : ∀ u τ, Adapted L z τ (w u τ) (demand rank q O u τ))
    (hc : ∀ u τ, Consistent (T u τ) (J u τ))
    (h₀ : x 0 ≠ 0) (hd : d ≠ 0) (hw : ∀ i τ j, w i τ j ≤ N₀)

def widthSum (f : α → Band) (a : α → Gal(K/ℚ) → ℝ) :=
  ∑ i, (f i).width * ∑ τ, a i τ

lemma sum_cells (M : Mosaic v.resPrime f) (a : α → Gal(K/ℚ) → ℝ) :
    ∑ A, (A : ↥M.pieces).val.width * ∑ k : M.Bundle A, a k.1.val.2 k.2 /
      Atlas.factor v.resPrime (shiftAt A k.1) = widthSum f a := by
  rw [widthSum,← M.every_width]
  simp only [Fintype.sum_prod_type,shiftAt,Finset.mul_sum,mul_div_assoc,div_mul_eq_mul_div]

def meanField (q : α → ℕ) (O : Orders K α) (n : ℕ) (u : α) (τ : Gal(K/ℚ)) : ℝ :=
  n/2 * q u + O u τ

def spectrum (M : Mosaic v.resPrime f) (V : Prism v.resPrime K) (a : α → Gal(K/ℚ) → ℝ) :=
  ∑ A : ↥M.pieces, A.val.width * V.quadratic (M.slot A) (fun k => a k.1.val.2 k.2)

def means (V : Prism v.resPrime K) (M : Mosaic v.resPrime f) (rank : H → ℕ)
    (q : α → ℕ) (O : H → Orders K α) :=
  ∑ h, (rank h+1:ℝ)*spectrum M V (meanField q (O h) (rank h))

def packetCharges (V : Prism v.resPrime K) (M : Mosaic v.resPrime f)
    (w : α → Gal(K/ℚ) → P → ℕ) :=
  ∑ j, M.contact V (fun i τ => w i τ j)

include hc h₀ hd hw in
lemma algebraic_bill (V : Prism v.resPrime K) (M : Mosaic v.resPrime f) :
    offersAt J V M N₀ =
    means V M rank q O - widthSum f (intrinsic T v N₀ x) - packetCharges V M w := by
  unfold offersAt
  simp only [clear_cell J T hc h₀ hd hw, mul_sub,sum_sub_distrib]
  rw [sum_cells]
  congr 1
  · congr 1
    simp only [means,spectrum,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun h _ => sum_congr rfl fun A _ => mul_left_comm _ _ _
  unfold packetCharges packets Mosaic.contact
  simp only [Finset.mul_sum]
  rw [sum_comm]
  rfl

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Independent reversal of the ordering within each symmetric block.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
def schedule (rank : H → ℕ) (a : H → Bool) : Channel P rank → ℕ :=
  Sum.elim (fun p => (Fintype.equivFin P p).val)
    (fun i => order (P:=P) rank (a i.1) (.inr i))

omit [DecidableEq P] in
lemma switches (a : H → Bool) (i j : BlockIndex rank) (h : i.1 < j.1) :
    schedule (P:=P) rank a (.inr i) < schedule (P:=P) rank a (.inr j) := by
  have hs : pos i.1 + 1 ≤ pos j.1 := pos_strict h
  have hi : rank i.1+1 ≤ pitch rank :=
    single_le_sum (f:=fun l => rank l+1) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hc := Nat.mul_le_mul_right (pitch rank) hs
  rw [Nat.add_mul,one_mul] at hc
  simp only [schedule,order,Sum.elim_inr]
  split_ifs <;> omega

omit [DecidableEq P] in
lemma schedule_inj (P : Type) [Fintype P] (rank : H → ℕ) (a : H → Bool) :
    Function.Injective (schedule (P:=P) rank a) := by
  rintro (p|⟨h,i⟩) (p'|⟨k,j⟩) he
  · exact distinct P rank false he
  · exact ((before P rank (a k) p ⟨k,j⟩).ne he).elim
  · exact ((before P rank (a h) p' ⟨h,i⟩).ne' he).elim
  rcases lt_trichotomy h k with e|e|e
  · exact ((switches (P:=P) a ⟨h,i⟩ ⟨k,j⟩ e).ne he).elim
  · subst k; exact distinct P rank (a h) he
  exact ((switches (P:=P) a ⟨k,j⟩ ⟨h,i⟩ e).ne' he).elim

omit [DecidableEq P] in
lemma fixed_schedule (P : Type) [Fintype P] (rank : H → ℕ) (a : Bool) :
    schedule (P:=P) rank (fun _ => a) = order rank a := by
  funext i; cases i <;> rfl

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Normal systems with independent block orderings.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
def optionBlock (K : Type) [Field K] [NumberField K] (n : ℕ) (F : Flag) (b : Bool) :
    Matrix (N n) (N n) (𝓞 K) :=
  if b then (rep n F.mat).map (Int.castRingHom (𝓞 K)) else 1

def combined (L : Forms K P rank) (F : Flag) (a : H → Bool) :
    Matrix (Channel P rank) (Channel P rank) (𝓞 K) :=
  fromBlocks 1 (-L) 0 (blockDiagonal' (fun h => optionBlock K (rank h) F (a h)))

lemma option_unit (K : Type) [Field K] [NumberField K] (n : ℕ) (F : Flag) (b : Bool) :
    IsUnit (optionBlock K n F b) := by
  cases b
  · exact isUnit_one
  exact power_unit _ _

lemma combined_unit (L : Forms K P rank) (F : Flag) (a : H → Bool) :
    IsUnit (combined L F a) := by
  rw [isUnit_iff_isUnit_det,combined,det_fromBlocks_zero₂₁,det_one,one_mul]
  have hu : IsUnit (fun h => optionBlock K (rank h) F (a h)) :=
    Pi.isUnit_iff.mpr fun h => option_unit _ _ _ _
  exact (isUnit_iff_isUnit_det _).mp
    (hu.map (blockDiagonal'RingHom (fun h => N (rank h)) (𝓞 K)))

omit [Fintype P] in
lemma combined_base (L : Forms K P rank) (F : Flag) :
    combined L F (fun _ => false) = diff L := by
  unfold combined diff
  congr 1
  exact map_one (blockDiagonal'RingHom (fun h => N (rank h)) (𝓞 K))

structure Combo (L : Forms K P rank) (size : Channel P rank → ℝ) (F : Flag)
    (a : H → Bool) (X : Tensor.RowData K (Channel P rank)) : Prop where
  normal : Normal X
  mat : X.mat = combined L F a
  width : X.size = size
  ranks : X.rank = schedule rank a

lemma combo [IsTotallyComplex K] (L : Forms K P rank) (size : Channel P rank → ℝ)
    (F : Flag) (a : H → Bool) : ∃ X, Combo L size F a X := by
  obtain ⟨X,hx,hm,hs,_,hr⟩ := obtain_system (w:=fun _ => 0) (combined_unit L F a)
    (schedule_inj P rank a) (fun _ _ _ => le_rfl) size
  exact ⟨X,hx,hm,hs,hr⟩

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Separating the common packet term from the basis-dependent term in a graph row.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
def atBlock (σ : K →+* ℂ) (n : ℕ) (F : Flag) (b : Bool) :=
  atPlace σ (optionBlock K n F b)

lemma at_unit (σ : K →+* ℂ) (n : ℕ) (F : Flag) (b : Bool) :
    IsUnit (atBlock σ n F b) :=
  (option_unit K n F b).map ((σ.comp (algebraMap (𝓞 K) K)).mapMatrix)

def parcel (c : Channel P rank → ℂ) (h : H) : N (rank h) → ℂ :=
  fun i => c (.inr ⟨h,i⟩)

variable (σ : K →+* ℂ) (L : Forms K P rank) (F : Flag) (a : H → Bool) (c : Channel P rank → ℂ)
lemma combo_left (p : P) :
    (c ᵥ* atPlace σ (combined L F a)) (.inl p) = c (.inl p) := by
  simp [vecMul,dotProduct,Fintype.sum_sum_type,combined,atPlace,Matrix.one_apply,apply_ite]

lemma combo_right (h : H) (i : N (rank h)) :
    (c ᵥ* atPlace σ (combined L F a)) (.inr ⟨h,i⟩) =
      (∑ p, c (.inl p) * σ (-(L p ⟨h,i⟩ : K))) +
      (parcel c h ᵥ* atBlock σ (rank h) F (a h)) i := by
  rw [Matrix.vecMul,dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  rw [Finset.sum_eq_single h]
  · simp [combined,atPlace,vecMul,dotProduct,parcel,atBlock]
  · intro g _ hg
    apply sum_eq_zero
    intro j _
    simp [combined,atPlace,blockDiagonal'_apply_ne _ _ _ hg]
  simp

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Changing the coefficients on earlier blocks without changing the represented row.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable (σ : K →+* ℂ) (F : Flag) (a b : H → Bool) (c : Channel P rank → ℂ)

def turn : Channel P rank → ℂ :=
  Sum.elim (fun p => c (.inl p)) (fun i =>
    if a i.1 = b i.1 then c (.inr i)
    else ((parcel c i.1 ᵥ* atBlock σ (rank i.1) F (b i.1)) ᵥ*
      (atBlock σ (rank i.1) F (a i.1))⁻¹) i.2)

lemma turn_apply (L : Forms K P rank) :
    turn σ F a b c ᵥ* atPlace σ (combined L F a) =
      c ᵥ* atPlace σ (combined L F b) := by
  ext (p|⟨h,i⟩)
  · rw [combo_left,combo_left]; rfl
  rw [combo_right,combo_right]
  congr 1
  by_cases e : a h = b h
  · have hq : parcel (turn σ F a b c) h = parcel c h := by funext j; simp [parcel,turn,e]
    rw [hq,e]
  have he : parcel (turn σ F a b c) h =
      (parcel c h ᵥ* atBlock σ (rank h) F (b h)) ᵥ*
      (atBlock σ (rank h) F (a h))⁻¹ := by funext j; simp [parcel,turn,e]
  rw [he,vecMul_vecMul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (at_unit _ _ _ _)),vecMul_one]

omit [Fintype P] [Fintype H] [LinearOrder H] [DecidableEq P] in
lemma turn_same (h : H) (i : N (rank h)) (he : a h = b h) :
    turn σ F a b c (.inr ⟨h,i⟩) = c (.inr ⟨h,i⟩) := by simp [turn,he]

omit [Fintype P] [Fintype H] [LinearOrder H] [DecidableEq P] in
lemma turn_zero (h : H) (i : N (rank h)) (he : ∀ j, c (.inr ⟨h,j⟩) = 0) :
    turn σ F a b c (.inr ⟨h,i⟩) = 0 := by
  have hn : parcel c h = 0 := funext he
  simp [turn,hn,he]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
An extremal residual only depends on the switch in its own block.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
def agrees (a b : H → Bool) : Channel P rank → Prop :=
  Sum.elim (fun _ => True) (fun i => a i.1 = b i.1)

lemma Combo.le (hx : Combo L size F a X) (hy : Combo L size F b X')
    (j : Channel P rank) (hj : agrees a b j) (σ) :
    X.len σ j ≤ X'.len σ j := by
  let c := X'.lo σ j
  have h₁ : turn σ F a b c j = 1 := by
    have hc : c j = 1 := hy.normal.diag σ j
    cases j with
    | inl p => exact hc
    | inr i => rw [turn_same _ _ _ _ _ _ _ hj,hc]
  have h₂ (i) (hi : X.rank j < X.rank i) : turn σ F a b c i = 0 := by
    rw [hx.ranks] at hi
    rcases i with p|⟨k,i⟩
    · rcases j with q|l
      · apply vanishes hy.normal
        rw [hy.ranks]; exact hi
      exact ((before P rank (a l.1) p l).not_gt hi).elim
    rcases j with q|⟨h,j⟩
    · apply turn_zero; intro u
      apply vanishes hy.normal
      rw [hy.ranks]
      exact before P rank (b k) q ⟨k,u⟩
    rcases lt_trichotomy h k with e|e|e
    · apply turn_zero; intro u
      apply vanishes hy.normal
      rw [hy.ranks]
      exact switches b _ _ e
    · subst k
      change a h = b h at hj
      rw [turn_same _ _ _ _ _ _ _ hj]
      apply vanishes hy.normal
      rw [hy.ranks]
      simp only [schedule,Sum.elim_inr,hj] at hi
      exact hi
    exact ((switches (P:=P) a ⟨k,i⟩ ⟨h,j⟩ e).not_gt hi).elim
  have hh := variational hx.normal σ j _ h₁ h₂
  rw [hx.mat,turn_apply,← hy.mat,hx.width,← hy.width,actual hy.normal,exp_le_exp] at hh
  linarith

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Pointwise estimates for a weighted row and its dual test column.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
omit [DecidableEq I] in
lemma small_entry {x : I → ℂ} {w : I → ℝ} (h : square w x ≤ exp (2*l)) (j : I) :
    ‖x j‖ ≤ exp (l - w j) := by
  have he : ‖x j‖^2 * exp (2*w j) ≤ exp (2*l) :=
    (single_le_sum (f:=fun i => ‖x i‖^2 * exp (2*w i))
      (fun _ _ => by positivity) (mem_univ j)).trans h
  rw [← le_div_iff₀ (exp_pos _),← exp_sub,← mul_sub,show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.exp_nat_mul] at he
  exact le_of_sq_le_sq he (exp_pos _).le

omit [DecidableEq I] in
lemma small_square {x : I → ℂ} {w : I → ℝ} (h : ∀ i, ‖x i‖ ≤ exp (l - w i))
    (hc : (Fintype.card I:ℝ) ≤ exp (2*g)) : square w x ≤ exp (2*(l+g)) := by
  calc
    _ ≤ ∑ _ : I, exp (2*l) := by
      refine sum_le_sum fun i _ => ?_
      rw [show exp (2*l) = exp (l-w i)^2 * exp (2*w i) by
        rw [← exp_nat_mul,← exp_add]; congr 1; push_cast; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (exp_pos _).le
    _ ≤ _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      rw [mul_add,exp_add,mul_comm]
      exact mul_le_mul_of_nonneg_left hc (exp_pos _).le

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Column and row criteria for a two-sided estimate of a normal residual.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
lemma dual_lower (h : Normal Y₀) {x : I → ℂ}
    (he : (atPlace σ Y₀.mat *ᵥ x) i = 1)
    (ht : ∀ j, Y₀.rank j < Y₀.rank i → (atPlace σ Y₀.mat *ᵥ x) j = 0)
    (hb : ∀ j, ‖x j‖ ≤ exp (Y₀.size j - l)) (hc : (Fintype.card I:ℝ) ≤ exp g) :
    l - g ≤ Y₀.len σ i := by
  let c := Y₀.lo σ i
  let y := c ᵥ* atPlace σ Y₀.mat
  have hp : y ⬝ᵥ x = 1 := by
    unfold y
    rw [← dotProduct_mulVec] 
    rw [dotProduct,sum_eq_single i]
    · simp [he,c,h.diag]
    · intro j _ hj
      by_cases hz : Y₀.lo σ i j = 0
      · rw [show c j = 0 from hz,zero_mul]
      rw [ht j ((h.tri σ i j hz).resolve_left (Ne.symm hj)).1,mul_zero]
    simp
  have hy : square Y₀.size y ≤ exp (2*Y₀.len σ i) := (actual h σ i).le
  have ha : 1 ≤ exp (g+(Y₀.len σ i-l)) := calc
    (1:ℝ) = ‖y ⬝ᵥ x‖ := by simp [hp]
    _ ≤ ∑ j, ‖y j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, exp (Y₀.len σ i-l) := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul]
      calc
        _ ≤ _ := mul_le_mul (small_entry hy j) (hb j) (norm_nonneg _) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,exp_add]
      exact mul_le_mul_of_nonneg_right hc (exp_pos _).le
  linarith [Real.one_le_exp_iff.mp ha]

lemma direct_upper (h : Normal Y₀) {x : I → ℂ}
    (he : x i = 1) (ht : ∀ j, Y₀.rank i < Y₀.rank j → x j = 0)
    (hb : ∀ j, ‖(x ᵥ* atPlace σ Y₀.mat) j‖ ≤ exp (l - Y₀.size j))
    (hc : (Fintype.card I:ℝ) ≤ exp (2*g)) : Y₀.len σ i ≤ l + g := by
  have ha := exp_le_exp.mp ((variational h σ i x he ht).trans (small_square hb hc))
  linarith

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Test vectors and test covectors in the archimedean graph chart.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
def atForms (σ : K →+* ℂ) (L : Forms K P rank) :=
  L.map (fun x => σ (x:K))

def blocksAt (σ : K →+* ℂ) (rank : H → ℕ) (F : Flag) (a : H → Bool) :=
  atPlace σ (blockDiagonal' (fun h => optionBlock K (rank h) F (a h)))

omit [Fintype P] [Fintype H] in
lemma combined_at (σ : K →+* ℂ) (L : Forms K P rank) (F : Flag) (a : H → Bool) :
    atPlace σ (combined L F a) = fromBlocks 1 (-atForms σ L) 0 (blocksAt σ rank F a) := by
  ext (p|i) (q|j) <;> simp [atPlace,combined,blocksAt,atForms,Matrix.one_apply,apply_ite]

lemma test_column (σ : K →+* ℂ) (L : Forms K P rank) (F : Flag) (a : H → Bool)
    (x : BlockIndex rank → ℂ) :
    atPlace σ (combined L F a) *ᵥ Sum.elim (atForms σ L *ᵥ x) x =
      Sum.elim (0 : P → ℂ) (blocksAt σ rank F a *ᵥ x) := by
  rw [combined_at,fromBlocks_mulVec]
  simp [Matrix.neg_mulVec]

lemma test_row (σ : K →+* ℂ) (L : Forms K P rank) (F : Flag) (a : H → Bool)
    (y : BlockIndex rank → ℂ) (c : P → ℂ)
    (he : c ᵥ* atForms σ L = y ᵥ* blocksAt σ rank F a) :
    Sum.elim c y ᵥ* atPlace σ (combined L F a) = Sum.elim c 0 := by
  rw [combined_at,vecMul_fromBlocks]
  simp [he,Matrix.vecMul_neg]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Dual columns and triangular row lifts at the unscaled metric.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
def prior (P : Type) [Fintype P] (a : H → Bool) (j k : BlockIndex rank) :=
  schedule (P:=P) rank a (.inr j) < schedule (P:=P) rank a (.inr k)

structure Bracket (m : Matrix P (BlockIndex rank) ℂ) (σ : K →+* ℂ) (F : Flag) (a : H → Bool)
    (k : BlockIndex rank) (r D : ℝ) where
  x : BlockIndex rank → ℂ
  leading : (blocksAt σ rank F a *ᵥ x) k = 1
  kills : ∀ j, prior P a j k → (blocksAt σ rank F a *ᵥ x) j = 0
  low : ∀ p, ‖(m *ᵥ x) p‖ ≤ exp (D-r)
  y : BlockIndex rank → ℂ
  top : y k = 1
  lower : ∀ j, prior P a k j → y j = 0
  c : P → ℂ
  span : c ᵥ* m = y ᵥ* blocksAt σ rank F a
  high : ∀ p, ‖c p‖ ≤ exp (D+r)

lemma Combo.lower (h : Combo L size F a X) (B : Bracket m σ F a k r D)
    (hb : ∀ p, ‖(atForms σ L *ᵥ B.x) p‖ ≤ exp (size (.inl p) - l))
    (hh : ∀ j, ‖B.x j‖ ≤ exp (size (.inr j) - l))
    (hc : (Fintype.card (Channel P rank):ℝ) ≤ exp g) :
    l-g ≤ X.len σ (.inr k) := by
  refine dual_lower h.normal (x:=Sum.elim (atForms σ L *ᵥ B.x) B.x) ?_ ?_ ?_ hc
  · rw [h.mat,test_column]; exact B.leading
  · rintro (p|j) hj
    · rw [h.mat,test_column]; rfl
    rw [h.mat,test_column]
    rw [h.ranks] at hj
    exact B.kills j hj
  rw [h.width]
  exact Sum.rec hb hh

lemma Combo.upper (h : Combo L size F a X) (B : Bracket m σ F a k r D)
    (c : P → ℂ) (he : c ᵥ* atForms σ L = B.y ᵥ* blocksAt σ rank F a)
    (hb : ∀ p, ‖c p‖ ≤ exp (l - size (.inl p)))
    (hc : (Fintype.card (Channel P rank):ℝ) ≤ exp (2*g)) :
    X.len σ (.inr k) ≤ l+g := by
  refine direct_upper h.normal (x:=Sum.elim c B.y) B.top ?_ ?_ hc
  · rintro (p|j) hj <;> rw [h.ranks] at hj
    · exact ((before P rank (a k.1) p k).not_gt hj).elim
    exact B.lower j hj
  rw [h.mat,test_row σ L F a B.y c he,h.width]
  rintro (p|j)
  · exact hb p
  exact (norm_zero.trans_le (exp_pos _).le)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Two-sided comparison at a fixed place after simultaneous scaling of the rows.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
structure Multiple (m : Matrix P (BlockIndex rank) ℂ) (σ : K →+* ℂ)
    (L : Forms K P rank) (size : Channel P rank → ℝ) (A : ℝ) where
  t : P → ℂ
  small : ∀ p, exp (A+size (.inl p)) ≤ ‖t p‖
  large : ∀ p, ‖t p‖ ≤ exp (A+size (.inl p)+1)
  row : ∀ p j, atForms σ L p j = t p * m p j

omit [DecidableEq P]
lemma Bracket.low_scaled (B : Bracket m σ F a k r D) (z : Multiple m σ L size A) (p : P) :
    ‖(atForms σ L *ᵥ B.x) p‖ ≤ exp (size (.inl p) - (r-A-D-1)) := by
  have he : (atForms σ L *ᵥ B.x) p = z.t p * (m *ᵥ B.x) p := by
    simp [mulVec,dotProduct,z.row,mul_sum,mul_assoc]
  rw [he,norm_mul]
  calc
    _ ≤ _ := mul_le_mul (z.large p) (B.low p) (norm_nonneg _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma Bracket.high_scaled (B : Bracket m σ F a k r D) (z : Multiple m σ L size A) :
    ∃ c : P → ℂ, c ᵥ* atForms σ L = B.y ᵥ* blocksAt σ rank F a ∧
      ∀ p, ‖c p‖ ≤ exp (r-A+D - size (.inl p)) := by
  refine ⟨fun p => B.c p / z.t p,?_,?_⟩
  · rw [← B.span]
    ext j
    apply sum_congr rfl
    intro p _
    change B.c p / z.t p * atForms σ L p j = _
    have ht := norm_pos_iff.mp ((exp_pos _).trans_le (z.small p))
    rw [z.row,← mul_assoc,div_mul_cancel₀ _ ht]
  intro p
  rw [norm_div]
  calc
    _ ≤ _ := div_le_div₀ (exp_pos _).le (B.high p) (exp_pos _) (z.small p)
    _ = _ := by rw [← exp_sub]; congr 1; ring

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform logarithmic tolerance for every sufficiently large common scaling.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
omit [DecidableEq P] in
lemma Bracket.sufficient (B : Bracket m σ F a k r D) (size : Channel P rank → ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ j, ‖B.x j‖ ≤ exp (size (.inr j) - (r-A-D-1)) := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop (‖B.x j‖ - size (.inr j) + r - D)] with A hA
  exact le_trans (by linarith) (Real.add_one_le_exp _)

lemma Combo.radius (h : Combo L size F a X) (B : Bracket m σ F a k r D)
    (z : Multiple m σ L size A)
    (hh : ∀ j, ‖B.x j‖ ≤ exp (size (.inr j) - (r-A-D-1)))
    (hc : (Fintype.card (Channel P rank):ℝ) ≤ exp g) (hg : 0 ≤ g) :
    |X.len σ (.inr k) - (r-A)| ≤ D+1+g := by
  have hi := h.lower B (B.low_scaled z) hh hc
  obtain ⟨c,hc',he⟩ := B.high_scaled z
  have hj := h.upper B c hc' he (hc.trans (exp_le_exp.mpr (by linarith : g ≤ 2*g)))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

abbrev RationalForms (K P : Type) {H : Type} (rank : H → ℕ) := Matrix P (BlockIndex rank) K
def atField (σ : K →+* ℂ) (M : RationalForms K P rank) := M.map σ

def Model (M : RationalForms K P rank) (F : Flag) (a : H → Bool) (γ : BlockIndex rank → ℝ)
    (D : ℝ) := ∀ (σ : K →+* ℂ) (k), Nonempty (Bracket (atField σ M) σ F a k (γ k) D)

def estimate (size : Channel P rank → ℝ) (M : RationalForms K P rank) (F : Flag)
    (a : H → Bool) (γ : BlockIndex rank → ℝ) (D A : ℝ) :=
  ∀ {L : Forms K P rank} {X : Tensor.RowData K (Channel P rank)},
    Combo L size F a X → (∀ σ : K →+* ℂ, Nonempty (Multiple (atField σ M) σ L size A)) →
    ∀ (σ : K →+* ℂ) (k), |X.len σ (.inr k) - (γ k-A)| ≤ D

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Common natural denominator for arbitrary packet rows over a number field.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
omit [DecidableEq P] [LinearOrder H] in
lemma clear_rows (M : RationalForms K P rank) :
    ∃ (d : ℕ) (L : Forms K P rank), 0 < d ∧ ∀ p j, (L p j:K) = d * M p j := by
  let f := fun i : P × BlockIndex rank => M i.1 i.2
  obtain ⟨⟨_,d,hd,rfl⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) f
  have hd' : d ≠ 0 := nonZeroDivisors.ne_zero hd
  choose y hy using h
  have hi (p j) : (y (p,j) : K) = (d:K) * M p j := by
    simpa [Algebra.smul_def,f] using hy (p,j)
  obtain ⟨n,rfl|rfl⟩ := d.eq_nat_or_neg
  · refine ⟨n,of fun p j => y (p,j),?_,?_⟩
    · exact Nat.pos_of_ne_zero fun e => hd' (by simp [e])
    intro p j
    simpa using hi p j
  refine ⟨n,of fun p j => - y (p,j),?_,?_⟩
  · exact Nat.pos_of_ne_zero fun e => hd' (by simp [e])
  intro p j
  simp [hi]

lemma within_one {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : (n:ℝ) ≤ exp x) :
    ∃ d : ℕ, 0 < d ∧ exp x ≤ ↑(d*n) ∧ (↑(d*n):ℝ) ≤ exp (x+1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let d := ⌈exp x / n⌉₊
  refine ⟨d,Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · push_cast; exact (div_le_iff₀ hn').mp (Nat.le_ceil _)
  push_cast
  have he : (d:ℝ) < exp x / n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm := mul_lt_mul_of_pos_right he hn'
  rw [add_mul,div_mul_cancel₀ _ hn'.ne',one_mul] at hm
  rw [exp_add]
  nlinarith [Real.add_one_le_exp 1,exp_pos x]

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Integral row scaling with the same tolerance at all embeddings.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
structure Enlargement (M : RationalForms K P rank) (size : Channel P rank → ℝ) (A : ℝ) where
  L : Forms K P rank
  t : P → ℕ
  pos : ∀ p, 0 < t p
  scaled : ∀ p j, (L p j:K) = t p * M p j
  small : ∀ p, exp (A+size (.inl p)) ≤ (t p:ℝ)
  large : ∀ p, (t p:ℝ) ≤ exp (A+size (.inl p)+1)

omit [DecidableEq P] [LinearOrder H] in
lemma enlarge (M : RationalForms K P rank) (size : Channel P rank → ℝ) :
    ∀ᶠ A in atTop, Nonempty (Enlargement M size A) := by
  obtain ⟨n,R,hn,hR⟩ := clear_rows M
  have hh : ∀ᶠ A in atTop, ∀ p : P, (n:ℝ) ≤ exp (A+size (.inl p)) := by
    refine eventually_all.mpr fun p => ?_
    filter_upwards [eventually_ge_atTop ((n:ℝ)-size (.inl p))] with A ha
    exact le_trans (by linarith) (add_one_le_exp _)
  filter_upwards [hh] with A hA
  choose d hd hl hu using fun p => within_one hn (hA p)
  refine ⟨⟨of (fun p j => (d p : 𝓞 K)*R p j), fun p => d p*n,
    fun p => Nat.mul_pos (hd p) hn,?_,hl,hu⟩⟩
  intro p j
  simp [hR,mul_assoc]

omit [Fintype H] [Fintype P] [LinearOrder H] [DecidableEq P] in
lemma Enlargement.multiples (z : Enlargement M size A) (σ : K →+* ℂ) :
    Nonempty (Multiple (atField σ M) σ z.L size A) := by
  refine ⟨⟨fun p => z.t p,fun p => ?_,fun p => ?_,?_⟩⟩
  · simpa using z.small p
  · simpa using z.large p
  intro p j
  simp [atForms,atField,z.scaled]

omit [Fintype H] [Fintype P] [LinearOrder H] [DecidableEq P] in
lemma Enlargement.log_min (z : Enlargement M size A) (p : P) :
    A+size (.inl p) ≤ log (z.t p) := by
  have hp : (0:ℝ) < z.t p := by exact_mod_cast z.pos p
  exact (le_log_iff_exp_le hp).mpr (z.small p)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A change of coordinates respecting every level of a filtration.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Jets Prism
variable {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ} {b₀ : BlockIndex rank → ℕ}
    {v : FinPlace K}
structure Passage {I J : Type} (K : Type) [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (b : I → ℕ) (q : J → ℕ) where
  via : Matrix I J K
  rev : Matrix J I K
  right : via * rev = 1
  left : rev * via = 1
  support : ∀ i j, via i j ≠ 0 → b i ≤ q j
  reverse : ∀ j i, rev j i ≠ 0 → q j ≤ b i

structure Tableau (M : RationalForms K P rank) (z : K) (τ : Gal(K/ℚ))
    (q : P → ℕ) (b : BlockIndex rank → ℕ) extends Passage K b q where
  block : ∀ i j, i.1 < j.1 → (via * M) i j = 0
  diag : ∀ h i j, (via * M) ⟨h,i⟩ ⟨h,j⟩ = route (rank h) z τ i j

namespace Tableau
variable (T : Tableau M z τ q b₀) (e : Enlargement M size A)

def factors : Matrix (BlockIndex rank) P K :=
  of fun i p => T.via i p / (e.t p:K)

lemma realizes : T.factors e * extendK e.L = T.via * M := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun p _ => ?_
  change T.via i p / (e.t p:K) * (e.L p j:K) = _
  have hn : (e.t p:K) ≠ 0 := by exact_mod_cast (e.pos p).ne'
  rw [e.scaled,← mul_assoc,div_mul_cancel₀ _ hn]

lemma recover (c : P → K) :
    let w := fun p => c p * (e.t p:K)
    (w ᵥ* T.rev) ᵥ* (T.via * M) = c ᵥ* extendK e.L := by
  intro w
  rw [vecMul_vecMul,← Matrix.mul_assoc,T.left,Matrix.one_mul]
  ext i
  simp [vecMul,dotProduct,w,extendK,e.scaled,mul_assoc]

end Tableau

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
An integral presentation of all positive levels, preserving the chosen leading rows.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Jets Prism
variable {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ} {b₀ : BlockIndex rank → ℕ}
    {v : FinPlace K}
namespace Tableau
variable (T : Tableau M z τ q b₀) (e : Enlargement M size A)
lemma limits (i p) (h : T.factors e i p ≠ 0) : b₀ i ≤ q p :=
  T.support i p fun he => h (by simp [factors,he])

def prepared : Adapted e.L z τ q b₀ where
  M := T.via * M
  block := T.block
  diag := T.diag
  forward i _ := ⟨T.factors e i,T.limits e i,fun j =>
    (congrArg (fun V => V i j) (T.realizes e)).symm⟩
  back k c hc := by
    let w (p) := c p * (e.t p:K)
    refine ⟨w ᵥ* T.rev,?_,congrFun (T.recover e c),?_⟩
    · intro i hi
      by_contra h
      apply hi
      apply sum_eq_zero
      intro p _
      by_cases he : c p = 0
      · simp [w,he]
      have he' : T.rev p i = 0 := by
        by_contra hv
        exact h ((hc p he).trans_le (T.reverse p i hv))
      exact mul_eq_zero_of_right _ he'
    intro h
    have he := congrArg (fun a => a ᵥ* T.via) h
    simp only [vecMul_vecMul,T.left,vecMul_one,zero_vecMul] at he
    funext p
    have hp : (e.t p:K) ≠ 0 := by exact_mod_cast (e.pos p).ne'
    exact (mul_eq_zero.mp (congrFun he p)).resolve_right hp

lemma factors_eq (i) (hi : 0 < b₀ i) :
    (T.prepared e).transition i = T.factors e i := by
  have hm := (T.prepared e).transition_eq i hi
  have hn : T.factors e i ᵥ* extendK e.L = (T.prepared e).M i :=
    congrArg (fun V => V i) (T.realizes e)
  have he : Function.Injective (fun c => c ᵥ* extendK e.L) := by
    intro c d h
    let w (v : P → K) (p) := v p * (e.t p:K)
    have hh : (w c ᵥ* T.rev) ᵥ* (T.prepared e).M = (w d ᵥ* T.rev) ᵥ* (T.prepared e).M :=
      (T.recover e c).trans (h.trans (T.recover e d).symm)
    have ht := vecMul_injective_of_isUnit (T.prepared e).unit hh
    have hw := congrArg (fun a => a ᵥ* T.via) ht
    simp only [vecMul_vecMul,T.left,vecMul_one] at hw
    funext p
    exact mul_right_cancel₀ (show (e.t p:K) ≠ 0 by exact_mod_cast (e.pos p).ne') (congrFun hw p)
  exact he (hm.trans hn.symm)

end Tableau

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
An exact product formula valid on every sufficiently large finite set of primes.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Jets Prism
variable {z : K} {τ : Gal(K/ℚ)} {q : P → ℕ} {b₀ : BlockIndex rank → ℕ}
    {v : FinPlace K}
open Relief Weighted
open scoped BigOperators
variable {Q : Finset Nat.Primes} {N : ℕ}
def localSum (Q : Finset Nat.Primes) (f : FinPlace K → ℝ) :=
  ∑ v ∈ places K Q, v.place.weight * f v

def atInfinity (x : K) := 𝔼 σ : K →+* ℂ, log ‖σ x‖

lemma enough_primes {f : FinPlace K → ℝ} (hf : f.HasFiniteSupport) :
    ∀ᶠ Q in (atTop : Filter (Finset Nat.Primes)), ∀ v, f v ≠ 0 → v ∈ places K Q := by
  filter_upwards [eventually_ge_atTop (hf.toFinset.image FinPlace.resPrime)] with Q hQ v hv
  exact mem_places.mpr (hQ (mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hv)))

lemma sum_total {f : FinPlace K → ℝ} {a : ℝ} (hf : Total f a) :
    ∀ᶠ Q in atTop, localSum Q f = a := by
  filter_upwards [enough_primes hf.finite] with Q hQ
  rw [← hf.eq,wsum,finsum_eq_sum_of_support_subset _ (s:=places K Q) ?_]
  · rfl
  exact fun v hv => hQ v (right_ne_zero_of_mul hv)

lemma all_charges (τ : Gal(K/ℚ)) (x : K) :
    ∀ᶠ Q in atTop, localSum Q (fun v => chargeAt v τ x) = atInfinity x := by
  filter_upwards [sum_total (total_log (τ⁻¹ x))] with Q hQ
  have he : atInfinity (τ⁻¹ x) = atInfinity x :=
    Emb.expect_comp (τ⁻¹).toRingHom (fun σ => log ‖σ x‖)
  unfold localSum at *
  simp only [chargeAt,emb_apply,mul_neg,sum_neg_distrib]
  change _ = atInfinity x
  rw [← he]
  apply neg_eq_iff_eq_neg.mpr
  refine Eq.trans ?_ hQ
  apply sum_congr rfl
  intro v _
  dsimp only
  rw [← v.norm_embedding]
  simp

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The symmetric metric counts ordered words of each weight.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
def mult (i : N n) : ℝ := (words i).card

lemma mult_pos (i : N n) : 0 < mult i := by
  unfold mult
  exact_mod_cast Finset.card_pos.mpr (show (words i).Nonempty from ⟨headWord i,by simp [words]⟩)

def other (u : Word n) : Word n := fun k => (u k).rev

lemma wt_other (u : Word n) : wt (other u) = (wt u).rev := by
  have he : zeros (other u) = univ \ zeros u := by
    ext k
    rw [Finset.mem_sdiff]
    rw [zeros,zeros,Finset.mem_filter,Finset.mem_filter]
    simp only [other,mem_univ,true_and]
    generalize u k = a
    fin_cases a <;> decide
  apply Fin.ext
  change (zeros (other u)).card = _
  rw [he,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,Fin.val_rev]
  change _ = n+1-((zeros u).card+1)
  omega

lemma mult_rev (i : N n) : mult i.rev = mult i := by
  unfold mult
  congr 1
  refine Finset.card_bij' (fun v _ => other v) (fun u _ => other u) ?_ ?_ ?_ ?_
  · intro v hv
    rw [words,mem_filter] at hv ⊢
    simp [wt_other,hv.2]
  · intro v hv
    rw [words,mem_filter] at hv ⊢
    simp [wt_other,hv.2]
  · intro v _; funext k; simp [other]
  intro v _; funext k; simp [other]

def baseLog (i : N n) := -(log (mult i))/2
@[simp] lemma baseLog_rev (i : N n) : baseLog i.rev = baseLog i := by
  simp [baseLog,mult_rev]

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Adjoint relation for monomial matrices via the two orders of summation.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
lemma sum_both (M : Two ℂ) (i j : N n) :
    (mult i:ℂ) * rep n M i j =
      ∑ u ∈ words i, ∑ v ∈ words j, entry M u v := by
  calc
    _ = ∑ _u ∈ words i, rep n M i j := by simp [mult]
    _ = _ := by
      refine sum_congr rfl fun u hu => ?_
      have he := rep_any M u j
      rw [(mem_filter.mp hu).2] at he
      exact he

lemma adjoint (M : Two ℂ) (i j : N n) :
    (mult i:ℂ) * rep n M i j = mult j * (rep n Mᴴ)ᴴ i j := by
  rw [sum_both,conjTranspose_apply,Complex.star_def,
    show (mult j:ℂ) * _ = conj ((mult j:ℂ)*rep n Mᴴ j i) by simp,
    sum_both,sum_comm]
  simp [entry,map_prod,map_sum]

def gain (x : ℝ) : ℂ := exp x
lemma gain_zero : gain 0 = 1 := by simp [gain]
lemma gain_add (x y : ℝ) : gain (x+y) = gain x * gain y := by simp [gain,exp_add]
lemma gain_norm (x : ℝ) : ‖gain x‖ = exp x := by simp [gain]
lemma gain_pos (x : ℝ) : gain x ≠ 0 := by simp [gain]

lemma mult_gain (i : N n) : (mult i:ℂ) = gain (-baseLog i)*gain (-baseLog i) := by
  rw [← gain_add,show -baseLog i + -baseLog i = log (mult i) by unfold baseLog; ring,
    gain,exp_log (mult_pos _)]

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Diagonal scaling in the orthonormal word coordinates.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
variable {I : Type} [Fintype I] [DecidableEq I]
def scale (f : I → ℝ) := diagonal (fun i => gain (f i))

lemma scale_add (f g : I → ℝ) : scale (f+g) = scale f * scale g := by
  ext i j
  simp [scale,diagonal_apply,gain_add]
  split <;> simp_all

omit [Fintype I] in
@[simp] lemma scale_zero : scale (0:I → ℝ) = 1 := by
  ext; simp [scale,gain_zero,diagonal_apply,Matrix.one_apply]

omit [Fintype I] in
@[simp] lemma scale_adj (f : I → ℝ) : (scale f)ᴴ = scale f := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [scale,conjTranspose_apply,diagonal_apply_eq,Complex.star_def,gain,Complex.conj_ofReal]
  simp [scale,e,Ne.symm e]

lemma scale_cancel {J : Type} (f : I → ℝ) (Y : Matrix I J ℂ) :
    scale (-f) * (scale f * Y) = Y := by
  rw [← Matrix.mul_assoc,← scale_add,neg_add_cancel,scale_zero,Matrix.one_mul]

def normalized (n : ℕ) (M : Two ℂ) :=
  scale (-baseLog (n:=n)) * rep n M * scale baseLog

lemma normalized_mul (n : ℕ) (X Y : Two ℂ) :
    normalized n (X * Y) = normalized n X * normalized n Y := by
  simp only [normalized,rep_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (scale baseLog) (scale _),← scale_add,add_neg_cancel,scale_zero,
    Matrix.one_mul]

lemma normalized_one (n : ℕ) : normalized n 1 = 1 := by
  rw [normalized,rep_one,Matrix.mul_one,← scale_add,neg_add_cancel,scale_zero]

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Symmetric powers preserve unitarity in the scaled coordinates.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
lemma gain_neg (x : ℝ) : gain (-x) = (gain x)⁻¹ := by simp [gain,exp_neg]
lemma normalized_adjoint (n : ℕ) (M : Two ℂ) :
    normalized n M = (normalized n Mᴴ)ᴴ := by
  unfold normalized
  rw [conjTranspose_mul,conjTranspose_mul,scale_adj,scale_adj]
  ext i j
  have h := adjoint M i j
  rw [mult_gain,mult_gain] at h
  simp only [scale,mul_diagonal,diagonal_mul,Pi.neg_apply]
  rw [gain_neg,gain_neg] at h ⊢
  have hi := gain_pos (baseLog i)
  have hj := gain_pos (baseLog j)
  field_simp at h ⊢
  linear_combination h

lemma normalized_isometry (n : ℕ) (h : M * Mᴴ = 1) :
    normalized n M * (normalized n M)ᴴ = 1 := by
  have hi := normalized_adjoint n Mᴴ
  rw [conjTranspose_conjTranspose] at hi
  rw [← hi,← normalized_mul,h,normalized_one]

lemma norm_unity {I : Type} [Fintype I] [DecidableEq I] {X : Matrix I I ℂ}
    (hu : X * Xᴴ = 1) (i j : I) : ‖X i j‖ ≤ 1 := by
  have h : ∑ k, ‖X i k‖^2 = 1 := by
    have he := congrArg Complex.re (congrArg (fun Y => Y i i) hu)
    simp_rw [← Complex.normSq_eq_norm_sq]
    simpa [Matrix.mul_apply,Complex.re_sum,Complex.star_def,Complex.mul_conj,
      Complex.ofReal_re] using he
  have he : ‖X i j‖^2 ≤ 1 :=
    (single_le_sum (f:=fun k => ‖X i k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq h
  nlinarith

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
A unipotent row operation diagonalizes a determinant-one Hermitian form.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
def shear (c : ℂ) : Two ℂ := !![1,0;c,1]
def axis (r : ℝ) : Two ℂ := diagonal ![gain r,gain (-r)]

lemma gram_diagonal (H : Two ℂ) (hh : Hᴴ = H) (hd : H.det = 1) {r : ℝ}
    (h : H 0 0 = gain r) :
    ∃ c : ℂ, shear c * H * (shear c)ᴴ = axis r := by
  have hb : conj (H 1 0) = H 0 1 := congrArg (fun T => T 0 1) hh
  rw [det_fin_two,h] at hd
  have hc (r : ℝ) : conj (gain r) = gain r := Complex.conj_ofReal _
  refine ⟨-(H 1 0)/gain r,?_⟩
  have hr := gain_pos r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear,axis,Matrix.mul_apply,Fin.sum_univ_two,vecMul,dotProduct,h,hb,hc,gain_neg] <;>
    field_simp <;> first | (ring1) | linear_combination hd

lemma gram_shear {r : ℝ} (hd : M.det = 1)
    (h : (M * Mᴴ) 0 0 = gain (2*r)) :
    ∃ c : ℂ, (shear c*M) * (shear c*M)ᴴ = axis (2*r) := by
  have hg : (M*Mᴴ).det = 1 := by rw [det_mul,det_conjTranspose,hd,star_one,mul_one]
  obtain ⟨c,hc⟩ := gram_diagonal _ (by simp) hg h
  exact ⟨c,by simpa only [conjTranspose_mul,Matrix.mul_assoc] using hc⟩

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Changing the length of the first factor in a normalized monomial.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
def slopeLog (r : ℝ) (i : N n) := (2*i.val-(n:ℝ))*r
def logsize (r : ℝ) (i : N n) := slopeLog r i + baseLog i

lemma axis_mul (r t : ℝ) : axis r * axis t = axis (r+t) := by
  unfold axis
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [gain_add,mul_comm]

lemma axis_unit : axis 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [axis,gain_zero]

lemma axis_adj (r : ℝ) : (axis r)ᴴ = axis r := by
  have he : axis r = scale ![r,-r] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [axis,scale]
  rw [he,scale_adj]

lemma power_axis (r : ℝ) (n : ℕ) : rep n (axis r) = scale (slopeLog r) := by
  rw [axis,rep_diag,scale]
  congr 1
  funext i
  have hp (r : ℝ) (m : ℕ) : (gain r)^m = gain (m*r) := by
    simp only [gain,exp_nat_mul,Complex.ofReal_pow]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,hp,← gain_add]
  rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  unfold slopeLog
  congr 1; ring

lemma split_axis (n : ℕ) {r : ℝ} (h : M * Mᴴ = axis (2*r)) :
    ∃ V : Matrix (N n) (N n) ℂ, V * Vᴴ = 1 ∧
      rep n M * scale baseLog = scale (logsize r) * V := by
  let U := axis (-r) * M
  have hu : U * Uᴴ = 1 := by
    unfold U
    rw [conjTranspose_mul,axis_adj,← Matrix.mul_assoc,
      Matrix.mul_assoc (axis (-r)) M,h,axis_mul,axis_mul,show -r+2*r+-r=0 by ring,axis_unit]
  refine ⟨normalized n U,normalized_isometry n hu,?_⟩
  have he : logsize (n:=n) r = slopeLog r + baseLog := rfl
  rw [he,scale_add,normalized,Matrix.mul_assoc,← Matrix.mul_assoc (scale baseLog),
    ← Matrix.mul_assoc (scale baseLog),← scale_add,add_neg_cancel,scale_zero,Matrix.one_mul,
    ← Matrix.mul_assoc,← power_axis,← rep_mul]
  unfold U
  rw [← Matrix.mul_assoc,axis_mul,add_neg_cancel,axis_unit,Matrix.one_mul]

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
The determinant-one hexagonal metric in complex row coordinates.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
def denom (s : Shape) : ℝ := √(2*s.D)
def plane (s : Shape) : Two ℂ := !![s.D/denom s,s.e/denom s;0,2/denom s]

lemma denom_pos (s : Shape) : 0 < denom s := sqrt_pos.mpr (mul_pos zero_lt_two s.D_pos)
lemma denom_sq (s : Shape) : denom s ^ 2 = 2*s.D := sq_sqrt (mul_pos zero_lt_two s.D_pos).le

lemma plane_det (s : Shape) : (plane s).det = 1 := by
  have he : (denom s:ℂ)^2 = 2*s.D := by exact_mod_cast denom_sq s
  have hn : (denom s:ℂ) ≠ 0 := by exact_mod_cast (denom_pos s).ne'
  simp [plane,det_fin_two]
  field_simp
  linear_combination -he

lemma plane_value (s : Shape) (M : Two ℂ) :
    ((M*plane s) * (M*plane s)ᴴ) 0 0 = (s.Q (M 0) : ℂ) := by
  have he : (M*plane s) 0 0 = (s.D:ℂ)*M 0 0 / denom s := by
    simp [Matrix.mul_apply,Fin.sum_univ_two,plane]; ring
  have hu : (M*plane s) 0 1 = (2*M 0 1 + s.e * M 0 0) / denom s := by
    simp [Matrix.mul_apply,Fin.sum_univ_two,plane]; ring
  rw [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.mul_conj,he,hu]
  rw [← Complex.ofReal_add]
  congr 1
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_div,norm_div,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.D_pos,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (denom_pos s),div_pow,div_pow,denom_sq,← add_div]
  rfl

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Triangular unit row operations and the exact metric of a full monomial flag.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
abbrev Square (n : ℕ) := Matrix (N n) (N n) ℂ

def lens (s : Shape) (n : ℕ) := rep n (plane s) * scale baseLog

structure Ortho (s : Shape) (n : ℕ) (M : Square n) (rev : Bool) (r : ℝ) where
  changeRow : Square n
  leading : ∀ i, changeRow i i = 1
  vanishes : ∀ i j, (if rev then j < i else i < j) → changeRow i j = 0
  V : Square n
  unity : V * Vᴴ = 1
  eq : changeRow * M * lens s n = scale (logsize r) * V

lemma orthogonalize (s : Shape) (n : ℕ) (hd : M.det = 1) :
    Nonempty (Ortho s n (rep n M) true (log (s.Q (M 0))/2)) := by
  let r := log (s.Q (M 0))/2
  have hn : M 0 ≠ 0 := by
    intro h
    rw [det_fin_two,h] at hd; simp at hd
  have he : ((M*plane s)*(M*plane s)ᴴ) 0 0 = gain (2*r) := by
    rw [plane_value,gain,show 2*r = log (s.Q (M 0)) by unfold r; ring,exp_log (s.Q_pos hn)]
  obtain ⟨c,hc⟩ := gram_shear (by rw [det_mul,hd,plane_det,one_mul]) he
  obtain ⟨V,hv,h⟩ := split_axis n hc
  refine ⟨⟨rep n (shear c),?_,?_,V,hv,?_⟩⟩
  · intro i
    rw [rep_tri_diag (by simp [shear])]
    simp [shear]
  · exact fun i j h => rep_tri (by simp [shear]) (by simpa using h)
  rw [lens,← Matrix.mul_assoc,← rep_mul,← rep_mul,Matrix.mul_assoc (shear c)]
  exact h

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Increasing monomial order for the unflagged basis and decreasing order for a flag.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
def naturalLog (s : Shape) := log (s.D / denom s)
def flipRow (s : Shape) : Two ℂ := !![1,-(s.e:ℂ)/2;0,1]

lemma flip_plane (s : Shape) : flipRow s * plane s = axis (naturalLog s) := by
  have hn : (denom s:ℂ) ≠ 0 := by exact_mod_cast (denom_pos s).ne'
  have hd : (s.D:ℂ) ≠ 0 := by exact_mod_cast s.D_pos.ne'
  have ht : (denom s:ℂ)^2 = 2*s.D := by exact_mod_cast denom_sq s
  have hg : gain (naturalLog s) = (s.D:ℂ)/denom s := by
    rw [gain,naturalLog,exp_log (div_pos s.D_pos (denom_pos s)),Complex.ofReal_div]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flipRow,plane,axis,Matrix.mul_apply,Fin.sum_univ_two,gain_neg,hg]
  · ring
  field_simp
  linear_combination -ht

lemma orthogonal_base (s : Shape) (n : ℕ) : Nonempty (Ortho s n 1 false (naturalLog s)) := by
  refine ⟨⟨rep n (flipRow s),?_,?_,1,by simp,?_⟩⟩
  · intro i
    rw [Graph.lower_diag (by simp [flipRow])]
    simp [flipRow]
  · exact fun i j h => Graph.rep_lower (by simp [flipRow]) (by simpa using h)
  have he : logsize (n:=n) (naturalLog s) = slopeLog (naturalLog s)+baseLog := rfl
  rw [Matrix.mul_one,lens,← Matrix.mul_assoc,← rep_mul,flip_plane,power_axis,he,
    scale_add,Matrix.mul_one]

lemma orthogonal_flag (s : Shape) (n : ℕ) (F : Flag) :
    Nonempty (Ortho s n (rep n (F.mat.map (Int.castRingHom ℂ))) true (s.penalty F)) := by
  rw [Shape.penalty_eq]
  apply orthogonalize
  exact ((Int.castRingHom ℂ).map_det F.mat).symm.trans (by rw [F.det,map_one])

end OrderTriple.Sym
end

/-
SPDX-License-Identifier: Apache-2.0
Solving a triangular system against a coordinate column.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Cyclic
variable {s : Shape} {U V W Z : Matrix I I ℂ} {f : I → ℝ}
    {B : Matrix (BlockIndex rank) (BlockIndex rank) ℂ}
    {h₀ : I → ℕ} {J : Type}
omit [DecidableEq I] in
lemma extreme (h₀ : I → ℕ) (x : I → ℂ) (i : I) (hx : x i ≠ 0) :
    ∃ j, x j ≠ 0 ∧ h₀ j ≤ h₀ i ∧ ∀ t, h₀ t < h₀ j → x t = 0 := by
  obtain ⟨j,hj,he⟩ := exists_min_image (univ.filter fun t => x t ≠ 0) h₀
    ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨j,(mem_filter.mp hj).2,he i (mem_filter.mpr ⟨mem_univ _,hx⟩),
    fun t ht => Classical.byContradiction fun hn => ht.not_ge (he t (mem_filter.mpr ⟨mem_univ _,hn⟩))⟩

lemma dual_column (h : ∀ i, U i i = 1) (ht : ∀ i j, i ≠ j → h₀ i ≤ h₀ j → U i j = 0)
    (he : U * V = 1) (k : I) :
    V k k = 1 ∧ ∀ j, h₀ j < h₀ k → V j k = 0 := by
  have hs (j) (hj : ∀ t, h₀ t < h₀ j → V t k = 0) : (1 : Matrix I I ℂ) j k = V j k := by
    rw [← he,Matrix.mul_apply,sum_eq_single j]
    · rw [h,one_mul]
    · intro t _ ht'
      rcases lt_or_ge (h₀ t) (h₀ j) with hl|hl
      · rw [hj t hl,mul_zero]
      rw [ht _ _ (Ne.symm ht') hl,zero_mul]
    simp
  have hc (j) (hj : h₀ j < h₀ k) : V j k = 0 := by
    by_contra hv
    obtain ⟨t,hv',ht',he'⟩ := extreme h₀ (fun l => V l k) j hv
    exact hv' ((hs t he').symm.trans (Matrix.one_apply_ne (ne_of_apply_ne h₀
      (ht'.trans_lt hj).ne)))
  exact ⟨(hs k hc).symm.trans (Matrix.one_apply_eq _),hc⟩

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Entrywise estimates on rectangular complex matrices and changes of coordinates.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Cyclic
variable {s : Shape} {U V W Z : Matrix I I ℂ} {f : I → ℝ}
    {B : Matrix (BlockIndex rank) (BlockIndex rank) ℂ}
    {h₀ : I → ℕ} {J : Type}
def Controls {I J : Type} (X : Matrix I J ℂ) (D : ℝ) := ∀ i j, ‖X i j‖ ≤ exp D

omit [DecidableEq I] in
lemma Controls.mul {A : Type} {X : Matrix A I ℂ} {Y : Matrix I J ℂ} (hx : Controls X D)
    (hy : Controls Y l) (hc : (Fintype.card I:ℝ) ≤ exp g) : Controls (X * Y) (D+l+g) := by
  intro p j
  rw [Matrix.mul_apply]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _ : I, exp D * exp l := by
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hx p i) (hy i j) (norm_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,exp_add,exp_add,mul_comm]
      exact mul_le_mul_of_nonneg_left hc (by positivity)

omit [Fintype I] [DecidableEq I] in
lemma Controls.widen {X : Matrix I J ℂ} (hx : Controls X D) (h : D ≤ l) : Controls X l :=
  fun i j => (hx i j).trans (exp_le_exp.mpr h)

lemma Controls.orthogonal (hu : U * Uᴴ = 1) : Controls U 0 :=
  fun i j => (norm_unity hu i j).trans_eq exp_zero.symm

structure Regular {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix I J ℂ) (D : ℝ) where
  inv : Matrix J I ℂ
  left : inv * X = 1
  right : X * inv = 1
  ok : Controls X D
  back : Controls inv D

structure Diagonalization (B W : Matrix I I ℂ) (h₀ : I → ℕ) (f : I → ℝ) where
  L : Matrix I I ℂ
  diag : ∀ i, L i i = 1
  tri : ∀ i j, i ≠ j → h₀ i ≤ h₀ j → L i j = 0
  V : Matrix I I ℂ
  unit : V * Vᴴ = 1
  eq : L * B * W = Sym.scale f * V

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit dual columns and normalized packet coefficients in an orthogonal chart.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Cyclic
variable {s : Shape} {U V W Z : Matrix I I ℂ} {f : I → ℝ}
    {B : Matrix (BlockIndex rank) (BlockIndex rank) ℂ}
    {h₀ : I → ℕ} {J : Type}
variable [Fintype J] [DecidableEq J] {R : Matrix J I ℂ}
namespace Diagonalization
variable (H : Diagonalization U W h₀ f) (T : Regular (R * W) D)
def dual := W * H.Vᴴ * Sym.scale (-f)
def lift := Sym.scale f * H.V * T.inv

lemma exact_dual : H.L * (U * H.dual) = 1 := by
  rw [dual,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,H.eq,
    Matrix.mul_assoc _ H.V,H.unit,Matrix.mul_one,← scale_add,add_neg_cancel,scale_zero]

lemma exact_lift : H.lift T * R = H.L * U := by
  have he : T.inv * R * W = 1 := by rw [Matrix.mul_assoc,T.left]
  have hu : W * (T.inv * R) = 1 := mul_eq_one_comm.mp he
  rw [lift,Matrix.mul_assoc,← H.eq,Matrix.mul_assoc _ W,hu,Matrix.mul_one]

include T in
lemma dual_size (hc : (Fintype.card I:ℝ) ≤ exp g) (p : J) (i : I) :
    ‖(R * H.dual) p i‖ ≤ exp (D+g-f i) := by
  have ho := Controls.orthogonal (show H.Vᴴ * H.Vᴴᴴ = 1 from by
    rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp H.unit)
  have hb := T.ok.mul ho hc p i
  rw [add_zero] at hb
  rw [dual,← Matrix.mul_assoc,← Matrix.mul_assoc,Sym.scale,mul_diagonal,norm_mul,
    Pi.neg_apply,gain_norm,sub_eq_add_neg,exp_add]
  exact mul_le_mul_of_nonneg_right hb (exp_pos _).le

lemma lift_size (hc : (Fintype.card I:ℝ) ≤ exp g) (i : I) (p : J) :
    ‖H.lift T i p‖ ≤ exp (D+g+f i) := by
  have hb := (Controls.orthogonal H.unit).mul T.back hc i p
  rw [zero_add] at hb
  rw [lift,Matrix.mul_assoc,Sym.scale,diagonal_mul,norm_mul,gain_norm,add_comm _ (f i),exp_add]
  exact mul_le_mul_of_nonneg_left hb (exp_pos _).le

end Diagonalization

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Passing from a bounded frame and a diagonalization to one pair of tests at every row.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
open Cyclic
variable {s : Shape} {U V W Z : Matrix I I ℂ} {f : I → ℝ}
    {B : Matrix (BlockIndex rank) (BlockIndex rank) ℂ}
    {h₀ : I → ℕ} {J : Type}
variable {W₀ : Matrix (BlockIndex rank) (BlockIndex rank) ℂ}

def orderIn (P : Type) [Fintype P] (rank : H → ℕ) (a : H → Bool) (i : BlockIndex rank) :=
  schedule (P:=P) rank a (.inr i)

def Diagonalization.bracket
    (H₀ : Diagonalization (blocksAt σ rank F a) W₀ (orderIn P rank a) γ)
    (T : Regular (m * W₀) D)
    (hc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp g) (k : BlockIndex rank) :
    Bracket m σ F a k (γ k) (D+g) where
  x := H₀.dual.col k
  leading := (dual_column H₀.diag H₀.tri H₀.exact_dual k).1
  kills := (dual_column H₀.diag H₀.tri H₀.exact_dual k).2
  low p := H₀.dual_size T hc p k
  y := H₀.L k
  top := H₀.diag k
  lower j hj := H₀.tri k j (ne_of_apply_ne (orderIn P rank a) (LT.lt.ne hj)) (LT.lt.le hj)
  c := H₀.lift T k
  span := congrArg (fun V => V k) (H₀.exact_lift T)
  high := H₀.lift_size T hc k

def metric (s : Shape) (rank : H → ℕ) :=
  blockDiagonal' (fun h => lens s (rank h))

def StableFrame (C : RationalForms K P rank) (s : Shape) (D : ℝ) :=
  ∀ σ : K →+* ℂ, Nonempty (Regular (atField σ C * metric s rank) D)

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The even and odd parts of the logarithmic profile under reversal.
-/
noncomputable section
namespace OrderTriple.Sym
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic
open Matrix Real Finset Filter NumberField
open scoped Classical Matrix ComplexConjugate
variable {n : ℕ} {i j : N n} {M U : Two ℂ} {s : Shape}
def totalLog (n : ℕ) := ∑ i : N n, baseLog i

lemma odd_sum (n : ℕ) (f : N n → ℝ) (hf : ∀ i, f i.rev = f i) :
    ∑ i : N n, (2*(i.val:ℝ)-n) * f i = 0 := by
  let g := fun i : N n => (2*(i.val:ℝ)-n)*f i
  have he : ∑ i, g i = ∑ i, -g i := by
    rw [← Equiv.sum_comp (Fin.revPerm (n:=n+1)) g]
    refine sum_congr rfl fun i _ => ?_
    change g i.rev = _
    unfold g
    rw [hf,Fin.val_rev,Nat.add_sub_add_right,Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    ring
  rw [sum_neg_distrib] at he
  change ∑ i, g i = 0
  linarith

lemma total_logsize (n : ℕ) (r : ℝ) :
    ∑ i : N n, logsize r i = totalLog n := by
  simp only [logsize,slopeLog,sum_add_distrib,odd_sum n (fun _ => r) (fun _ => rfl),
    zero_add,totalLog]

lemma packet_logsize (n : ℕ) (r x y : ℝ) :
    ∑ i : N n, (x*i.val+y)*logsize r i =
      index n*x*r + (n/2*x+y)*totalLog n := by
  have h : ∑ i : N n, ((2:ℝ)*i.val-n)*baseLog i = 0 :=
    odd_sum n baseLog baseLog_rev
  rw [← sym_trace n x y,totalLog,sum_mul,mul_sum,← sum_add_distrib]
  refine eq_of_sub_eq_zero ?_
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (show x/2*(∑ i : N n, ((2:ℝ)*i.val-n)*baseLog i) = 0 by rw [h,mul_zero])
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by unfold logsize slopeLog; ring

end OrderTriple.Sym
end
