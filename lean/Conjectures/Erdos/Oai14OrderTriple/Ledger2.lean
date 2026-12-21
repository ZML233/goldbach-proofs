import Conjectures.Erdos.Oai14OrderTriple.Graph2
import Conjectures.Erdos.Oai14OrderTriple.Ledger
import Conjectures.Erdos.Oai14OrderTriple.OldMarkers2

/-
SPDX-License-Identifier: Apache-2.0
Summing the linear temperature terms and the local quotations.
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
variable (J : Boards L x d w (demand rank q O))

omit [LinearOrder H] in
lemma settle (M : Mosaic v.resPrime f) (u : H → ℝ) :
    ∑ A : ↥M.pieces, A.val.len * credit rank (activeOrders A q) (extras A O) u =
    obligation f (demand rank q O) u := by
  simp only [credit,Finset.mul_sum,fuel_slot,Finset.sum_mul]
  rw [sum_comm,obligation,Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← M.orders_length,Finset.mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum,← Finset.sum_mul]
  ring

variable [IsGalois ℚ K] [DecidableEq P] {hp : F.pivot (position x) ≠ 0}

lemma Portfolio.late (D : Portfolio C M q hp g)
    (hv : Available v (C.prism K)) (hx : x 0 ≠ 0) (hd : d ≠ 0) (hw : ∀ i τ j, w i τ j ≤ N₀) :
    Late (C.prism K) f w N₀ L F M.base (fun u =>
      offersAt J (C.prism K) M N₀ + totalIndex rank * intake C M q hp g +
        obligation f (demand rank q O) u) := by
  have h (A : ↥M.pieces) := integral_tender (onCell J A) C hv (comparable C) hx hd hw
    le_rfl (D.cell A)
  have hh := Late.join (fun A : ↥M.pieces => M.inner _ A.property)
    (fun i j he r hr hr' => he (Subtype.ext (M.apart _ _ i.property j.property r hr hr'))) h
  apply hh.lower
  intro u
  unfold windowValue
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← settle (rank:=rank) M]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left D.total (totalIndex_pos rank))) le_rfl

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Integrating the algebraic pivot and the diagonal branch term.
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
variable [IsGalois ℚ K] (hp : F.pivot (position x) ≠ 0)

def weightR (f : α → Band) (q : α → ℕ) := (Short.Layers.mk f q).R
def squareR (f : α → Band) (q : α → ℕ) := ∑ i, (q i:ℝ)^2 * (f i).width

lemma add_column (M : Mosaic v.resPrime f) (C : Fontaine v.resPrime) (q : α → ℕ) :
    ∑ A : ↥M.pieces, A.val.width *
      (poleRow v hp).addition C (shiftAt A) (patternAt A q) =
    degreeR v * weightR f q * chargeAt v 1 (F.pivot (position x)) +
      squareR f q * (C.prism K).diag 0 := by
  let a (i : α) := degreeR v * (q i:ℝ) * chargeAt v 1 (F.pivot (position x)) +
    (q i:ℝ)^2 * (C.prism K).diag 0
  refine Eq.trans ?_ ((M.every_width a).trans ?_)
  · refine sum_congr rfl fun A _ => ?_
    rw [Row.addition,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Relabel.diag_shift]
    simp only [a,degreeR,chargeAt,poleRow,Row.charge,patternAt,Atlas.factor,shiftAt]
    ring
  · simp only [a,weightR,Layers.R,squareR,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

def allBranches (K : Type) [Field K] [NumberField K] (q : α → ℕ) : Orders K α :=
  fun i _ => q i

def residualBase (M : Mosaic v.resPrime f) (C : Fontaine v.resPrime) (q : α → ℕ) :=
  squareR f q * (C.prism K).diag 0 - M.contact (C.prism K) (allBranches K q)/2

lemma intake_eq (M : Mosaic v.resPrime f) (C : Fontaine v.resPrime) (q : α → ℕ) :
    intake C M q hp g = degreeR v*(lp v*g + weightR f q * chargeAt v 1 (F.pivot (position x))) +
      residualBase M C q := by
  have he (A : ↥M.pieces) :
      deltaBase A C hp (patternAt A q) = (poleRow v hp).addition C (shiftAt A) (patternAt A q) -
        M.fee (C.prism K) (allBranches K q) A / 2 := rfl
  simp only [intake,he,mul_sub,sum_sub_distrib,← mul_div_assoc,← Finset.sum_div]
  rw [add_column,residualBase,Mosaic.contact]
  ring

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Reduction to the representative whose first coordinate is one.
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

def monic (z : K) : Fin 2 → K := ![1,z]

omit [NumberField K] in
lemma pivot_monic {y : Fin 2 → K} (he : y 0*z = y 1) :
    F.pivot y = y 0*F.pivot (monic z) := by
  simp [Flag.pivot,monic,← he]; ring

omit [NumberField K] in
lemma slope_monic {y : Fin 2 → K} (he : y 0*z = y 1) (h : y 0 ≠ 0) :
    F.slope y = F.slope (monic z) := by
  have hc : F.cross y = y 0*F.cross (monic z) := by
    simp [Flag.cross,monic,← he]; ring
  rw [Flag.slope,hc,pivot_monic he,mul_div_mul_left _ _ h,Flag.slope]

variable [IsGalois ℚ K]

lemma width_intrinsic (f : α → Band) (v : FinPlace K) (N₀ : ℕ) (x : Fin 2 → 𝓞 K) :
    widthSum f (intrinsic T v N₀ x) = widthSum f (fun i τ => (T i τ).localDet v N₀) +
      totalIndex rank * (degreeR v * weightR f q * chargeAt v 1 (x 0)) := by
  simp only [widthSum,intrinsic,sum_add_distrib,mul_add,sum_const,card_univ,nsmul_eq_mul]
  congr 1
  simp only [weightR,Layers.R,Finset.mul_sum,Finset.sum_mul,degreeR,
    Fintype.card_congr (branches v)]
  exact sum_congr rfl fun i _ => by ring

def monicIncome (M : Mosaic v.resPrime f) (C : Fontaine v.resPrime) (q : α → ℕ)
    (z : K) (F : Spectral.Flag) (g : ℝ) :=
  degreeR v*(lp v*g + weightR f q * chargeAt v 1 (F.pivot (monic z))) + residualBase M C q

def netAt (M : Mosaic v.resPrime f) (C : Fontaine v.resPrime) (F : Spectral.Flag)
    (N₀ : ℕ) (g : ℝ) :=
  totalIndex rank * monicIncome M C q z F g + means (C.prism K) M rank q O -
    widthSum f (fun i τ => (T i τ).localDet v N₀) - packetCharges (C.prism K) M w

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
All integral clearing factors cancel in the lower bound on the graph exchange.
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

variable [IsGalois ℚ K] {hp : F.pivot (position x) ≠ 0}
    (he : (x 0 : K)*z = x 1)

include h₀ hd hw hc he in
lemma net_identity (M : Mosaic v.resPrime f) (C : Fontaine v.resPrime) (g : ℝ)
    (hp : F.pivot (position x) ≠ 0) :
    offersAt J (C.prism K) M N₀ + totalIndex rank * intake C M q hp g = netAt T M C F N₀ g := by
  rw [intake_eq,algebraic_bill J T hc h₀ hd hw,width_intrinsic,netAt,monicIncome]
  have hh : F.pivot (position x) = (x 0 : K)*F.pivot (monic z) := pivot_monic (y:=position x) he
  have hn := mul_ne_zero_iff.mp (hh ▸ hp : (x 0:K)*F.pivot (monic z) ≠ 0)
  rw [hh,charge_mul _ _ hn.1 hn.2]
  ring

variable [DecidableEq P]
include h₀ hd hw hc he in
lemma net_bid (D : Portfolio C M q hp g) (hv : Available v (C.prism K)) :
    Late (C.prism K) f w N₀ L F M.base
      (fun u => netAt T M C F N₀ g + obligation f (demand rank q O) u) := by
  have h := Portfolio.late J D hv h₀ hd hw
  rw [net_identity J T hc h₀ hd hw he M C g hp] at h
  exact h

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Normalizing the accepted flag and choosing one integral representative for all places.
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
open OrderTriple.Mass OrderTriple.Energy Cyclic Weighted Cyclic.Bridge
variable {E : Endowment K} {r : FinPlace K → ℝ}

namespace Endowment

def principal (E : Endowment K) (r : FinPlace K → ℝ) (v : FinPlace K) :=
  (r v + Energy.contact E.cover v.resPrime/2)/lp v + Shape.hex.penalty (E.f v)*E.w v

lemma normal (E : Endowment K) : E.y 0 * E.z = E.y 1 := mul_div_cancel₀ _ E.first

lemma lift_point (E : Endowment K) :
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

lemma recenter (h : Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) :
    (E.flag v).pivot (position x) ≠ 0 ∧
      ∀ C : Fontaine v.resPrime,
        Pay C (emb v 1 ((E.flag v).slope (position x))) E.cover (E.w v) (E.principal r v) := by
  have h₁ : position x 0 ≠ 0 := by unfold position; exact_mod_cast h₀
  change position x 0 * E.z = position x 1 at he
  have hp : (E.flag v).pivot E.y ≠ 0 := h.2.1
  rw [pivot_monic E.normal] at hp
  refine ⟨by rw [pivot_monic he]; exact mul_ne_zero h₁ (right_ne_zero_of_mul hp),?_⟩
  rw [slope_monic he h₁,← slope_monic E.normal E.first]
  exact h.2.2.2

end Endowment

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous selection of coherent local models and normalized estimates at all places.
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
open OrderTriple.Mass OrderTriple.Energy Cyclic Weighted Cyclic.Bridge
variable {E : Endowment K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K] 
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : Depicts f q E.cover) (hf : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j)

def ground (v : FinPlace K) : Fontaine v.resPrime :=
  uniform (nonempty_fontaine v.resPrime).some

def Selected (E : Endowment K) (r : FinPlace K → ℝ) (q : α → ℕ)
    (x : Fin 2 → 𝓞 K) (v : FinPlace K) (M : Mosaic v.resPrime f) :=
  ∃ hp : (E.flag v).pivot (position x) ≠ 0,
    Nonempty (Portfolio (ground v) M q hp (E.principal r v))

include hpay hs hf in
lemma select_portfolio (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) (v : FinPlace K) :
    ∃ M : Mosaic v.resPrime f, Selected E r q x v M := by
  obtain ⟨hp,hp'⟩ := Endowment.recenter (hpay v) h₀ he
  obtain ⟨M,hM⟩ := portfolio hp hs (uniform_coherent _) (E.pos v) rfl (hp' (ground v)) hf
  exact ⟨M,hp,hM⟩

variable [DecidableEq P]
lemma chosen_orders
    (T : ∀ i τ, Adapted L E.z τ (w i τ) (demand rank q O i τ))
    (hw : ∀ i τ j, w i τ j ≤ N₀) (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1)
    (hv : Available v ((ground v).prism K)) (hM : Selected E r q x v M) :
    Late ((ground v).prism K) f w N₀ L (E.flag v) M.base
      (fun u => netAt T M (ground v) (E.flag v) N₀ (E.principal r v) +
        obligation f (demand rank q O) u) := by
  obtain ⟨d,hd,J,hJ⟩ := factor_boards h₀ he T
  obtain ⟨_,⟨D⟩⟩ := hM
  exact net_bid J T hJ h₀ hd hw he D hv

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Using the coherent local model on the bands of a calibrated packet family.
-/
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
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
def extraOrder (A₁ : Tariff E G rank) (h : H) : Orders K α :=
  fun i τ => A₁.offset h (A₁.residue τ) i

omit [LinearOrder H] [Fintype H] in
lemma tariffs (A₁ : Tariff E G rank) :
    A₁.orders = demand rank A₁.base (extraOrder A₁) := rfl

omit [LinearOrder H] in
lemma obligation_eq (G : Mesh α) (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ) (d : H → ℝ) :
    obligation (tile G z) b d = pivotFee G b d := by
  unfold obligation pivotFee assigned breadth
  simp only [tile,Arc.band_len,Mesh.part,Finset.mul_sum]

omit [Fintype J] [Fintype α] [DecidableEq J] in
lemma symbol_limit (u : α) (τ : Gal(K/ℚ)) (j : J) :
    Graph.counts Y sym u τ j ≤ Fintype.card T.Loc := Terrace.layers_le

variable [IsGalois ℚ K]
local instance : Costs := Cone.costs
local instance : Bose := bose
def station (M : Mosaic v.resPrime (tile G z)) : Bank G z v where
  M := M
  P := (ground v).prism K
  ready := (ground v).available profiles

def score (ho : Organized R E.z Y sym A₁.orders)
    (M : Mosaic v.resPrime (tile G A₁.origin)) (r : FinPlace K → ℝ) :=
  netAt (q:=A₁.base) (O:=extraOrder A₁) ho M (ground v) (E.flag v) (Fintype.card T.Loc)
    (E.principal r v)

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Using total determinant identities with one independently reversed block.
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
lemma Combo.eq (hx : Combo L size F a X) (hy : Combo L size F b X')
    (j : Channel P rank) (hj : agrees a b j) : length X j = length X' j := by
  have he : agrees b a j := by
    cases j with
    | inl p => trivial
    | inr i => exact Eq.symm (show a i.1 = b i.1 from hj)
  exact Finset.sum_congr rfl fun σ _ => le_antisymm (hx.le hy j hj σ) (hy.le hx j he σ)

lemma Basis.combo (hx : Basis L U d size X) (F : Flag) :
    Combo L size F (fun _ => false) X :=
  ⟨hx.normal,hx.mat.trans (combined_base L F).symm,hx.width,
    hx.rank_eq.trans (fixed_schedule _ _ _).symm⟩

lemma Variant.combo (hx : Variant L U d size F X) :
    Combo L size F (fun _ => true) X :=
  ⟨hx.normal,hx.mat,hx.width,hx.rank_eq.trans (fixed_schedule _ _ _).symm⟩

lemma Basis.total [IsTotallyComplex K] (hx : Basis L U d size X)
    (hy : Variant L U d size F X') (h : H) :
    ∑ i, length X' (.inr ⟨h,i⟩) = ∑ i, length X (.inr ⟨h,i⟩) := by
  let a (k : H) := decide (k = h)
  obtain ⟨Y,hY⟩ := Graph.combo L size F a
  have eq : ∑ j, (length Y j - length X j) = 0 := by
    rw [sum_sub_distrib]
    unfold length
    rw [hY.normal.total,hx.normal.total,hY.width,hx.width,sub_self]
  rw [Fintype.sum_sum_type,Fintype.sum_sigma] at eq
  have hp (p : P) : length Y (.inl p) = length X (.inl p) :=
    hY.eq (hx.combo F) _ trivial
  have hi (i : N (rank h)) : length Y (.inr ⟨h,i⟩) = length X' (.inr ⟨h,i⟩) :=
    hY.eq hy.combo _ (show a h = true by simp [a])
  simp only [hp,sub_self,sum_const_zero,zero_add] at eq
  rw [sum_eq_single h] at eq
  · simp only [hi,sum_sub_distrib,sub_eq_zero] at eq; exact eq
  · intro k _ hk
    exact sum_eq_zero fun _ _ => sub_eq_zero.mpr
      (hY.eq (hx.combo F) _ (show a k = false by simp [a,hk]))
  simp

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Elimination of every auxiliary temperature from the flag contribution.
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
def effect (X : Tensor.RowData K (Channel P rank)) (F : Flag) :=
  ∑ i : BlockIndex rank, flagWeight F i.2 * length X (.inr i)

lemma Basis.shift_eq [IsTotallyComplex K] (hx : Basis L U d size X)
    (hy : Variant L U d size F X') : shift X X' d F = effect X' F := by
  rw [shift,effect,Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  simp only [add_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,hx.total hy h]
  ring

lemma Combo.equal (hx : Combo L size F a X) (hy : Combo L size F a X') :
    length X = length X' := by
  funext i
  apply hx.eq hy
  cases i
  · trivial
  exact rfl

structure Fixed (L : Forms K P rank) (size : Channel P rank → ℝ)
    (X : Tensor.RowData K (Channel P rank)) : Prop where
  normal : Normal X
  mat : X.mat = diff L
  width : X.size = size
  ranks : X.rank = order rank false

lemma Fixed.combo (hx : Fixed L size X) (F : Flag) : Combo L size F (fun _ => false) X :=
  ⟨hx.normal,hx.mat.trans (combined_base L F).symm,hx.width,
    hx.ranks.trans (fixed_schedule _ _ _).symm⟩

lemma fixed [IsTotallyComplex K] (L : Forms K P rank) (size : Channel P rank → ℝ) :
    ∃ X, Fixed L size X := by
  obtain ⟨U,d,ht⟩ := tiers H zero_lt_one
  obtain ⟨X,hx⟩ := ht.basis L size
  exact ⟨X,hx.normal,hx.mat,hx.width,hx.rank_eq⟩

end OrderTriple.Graph
end
