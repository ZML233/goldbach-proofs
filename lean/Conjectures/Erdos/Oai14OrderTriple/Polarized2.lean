import Conjectures.Erdos.Oai14OrderTriple.Matching

/-
SPDX-License-Identifier: Apache-2.0
Depths of pooled readings and their common upper increment.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)

def extraJet (x : D₁ × J) (y : N × β) (τ : Gal(K/ℚ)) (k : ℕ) :=
  if hk : k < n then (V y.1 (.inl (y.2,τ,⟨k,hk⟩))).gain x.2 / Fintype.card N else 0

def extraMod (x : D₁ × J) : Option (N × J) → ℝ
  | none => 0
  | some y => (V y.1 (.inr y.2)).gain x.2 / Fintype.card N

def startDepth (d₁ : D₁ → ℝ) (H : ℝ) (x : D₁ × J) := d₁ x.1 + H/2

def finishDepth (d₁ : D₁ → ℝ) (H : ℝ) (N : Type) [Fintype N] (x : D₁ × J) :=
  startDepth d₁ H x + liftBy H N

def depthRow (q : ℕ) (d₁ : D₁ → ℝ) (x : D₁ × Fin q) := d₁ x.1

def Covered (p₁ : Focus Z (Sum.elim L.arc E) n h) (π₀ : N → J → ℕ)
    (q : ℕ) (d₁ : D₁ → ℝ) (u : J → ℝ) (H : ℝ) :=
  ∀ i, Range p₁.b (stations p₁ π₀ i) (depthRow q d₁) u H h

variable (hr : Covered p₁ π₀ q d₁ u H)
omit [Fintype β] [Nonempty N] [Fintype α] [Fintype D₁]
include hr
lemma jet_range (x : D₁ × J) (y : N × β) (τ : Gal(K/ℚ)) {k : ℕ} (hk : k < n) :
    extraJet V x y τ k ∈ Set.Icc 0 (finishDepth d₁ H N x-startDepth d₁ H x) := by
  rw [extraJet,dite_eq_left hk,finishDepth,add_sub_cancel_left]
  exact lift_range V hr _ _ _

lemma mod_range (hh : 0 ≤ H) (x : D₁ × J) (r : Option (N × J)) :
    extraMod V x r ∈ Set.Icc 0 (finishDepth d₁ H N x-startDepth d₁ H x) := by
  rw [finishDepth,add_sub_cancel_left]
  cases r with
  | none => exact ⟨le_rfl,by rw [extraMod,liftBy]; positivity⟩
  | some y => exact lift_range V hr _ _ _

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Writing a survey on the primed letters as an array charge.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips

def board (P : D₁ × J → Panel K q I) (M : Matrix (D₁ × J) (D₁ × J) (𝓞 K)) :
    ArrayOf (floorEnv P) I (D₁ × Fin q) J K where
  out x a j := row P M a.2 (a.1,j) x
  typed := by
    simp_rw [row_eq]
    exact (sample_typed P).post (fun x (a : D₁ × Fin q) j => form (M (a.1,j)) x a.2)

omit [LinearOrder J] in
lemma as_survey (P : D₁ × J → Panel K q I) (M : Matrix (D₁ × J) (D₁ × J) (𝓞 K))
    (Z : ScaledModel v κ) (m : ℕ) (d₁ : D₁ → ℝ) (u : J → ℝ) (h : ℝ) :
    (board P M).charge ((orders P m h).read Z) (depthRow q d₁) u =
      (survey P m h M (paired d₁ u)).read Z := by
  rw [survey,Test.read_add,ArrayOf.charge,word_read]
  congr 1
  refine Read.ext fun W x hx => ?_
  rw [ArrayOf.report,and_iff_right hx,World.sees_finset_sup,and_iff_right hx]
  simp only [ArrayOf.heard,board,taps,World.sees_tap,hx,true_and,mem_univ,
    forall_true_left,Prod.forall,depthRow,paired]
  exact forall_congr' fun _ => forall_comm

omit [LinearOrder J] in
lemma mid_survey (P : D₁ × J → Panel K q I) (M : Matrix (D₁ × J) (D₁ × J) (𝓞 K))
    (Z : ScaledModel v κ) (m : ℕ) (d₁ : D₁ → ℝ) (H h : ℝ) :
    midPrice (board P M) ((orders P m h).read Z) (depthRow q d₁) H =
      (survey P m h M (startDepth d₁ H)).read Z :=
  as_survey P M Z m d₁ (fun _ => H/2) h

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
All positive-depth extra layers and all auxiliary residues are available in a single sweep.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)

def blankBill (P : D₁ × J → Panel K q I) (Y₁ : Tensor.RowData K (D₁ × J)) (m : ℕ) (d₁ : D₁ → ℝ) :=
  unionBill V p₁.T (board P Y₁.mat) ((orders P m h).read Z) (depthRow q d₁)

omit [Nonempty N] [Fintype α]
lemma baseline_bill :
    (survey P m h Y₁.mat (startDepth d₁ H)).read Z ≤ blankBill V P Y₁ m d₁ := by
  rw [← mid_survey]
  exact le_sup_left

lemma coupon (hr : Covered p₁ π₀ q d₁ u H)
    (hy : ∀ a i j, i < j → Y₁.rank (a,j) < Y₁.rank (a,i)) :
    Surplus p₁ (extraJet V) (mods v n π₀) (extraMod V)
      (blankBill V P Y₁ m d₁) Y₁ (startDepth d₁ H) (finishDepth d₁ H N) := by
  rintro ⟨a,j⟩ l D he ho W x hx
  have hq : ∀ k, j < k → W.At (up (d₁ a+H/2+liftBy H N))
      ((board P Y₁.mat).val x (a,l) k) :=
    fun k hk => (World.sees_tap.mp (hx.mono (ho _ (hy a j k hk)))).2
  have hw := hx.mono he
  unfold blankBill at hw
  constructor
  · rintro ⟨i,y⟩ τ k hk _
    rw [extraJet,dite_eq_left hk]
    exact reclaim V hr hw i (.inl (y,τ,⟨k,hk⟩)) (a,l) j hq
  rintro (_|⟨i,r⟩) ht
  · exact (lt_irrefl _ ht).elim
  exact reclaim V hr hw i (.inr r) (a,l) j hq

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Express the sweep saving as a candidate expectation over the channel weights.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)

def weight (K : Type) [Field K] [NumberField K] (n : ℕ) (E : N × β → Arc)
    (π₀ : N → J → ℕ) (i : N) : Channels K β J n → ℝ :=
  Sum.elim (fun x => (E (i,x.1)).w) (fun j => finrank ℚ K*log (π₀ i j))

omit [Nonempty N] [Fintype D₁] [Fintype α] in
lemma save_eq (x : D₁ × J) :
    savings E n (extraJet V) (mods v n π₀) (extraMod V) x =
      𝔼 i, ∑ r, weight K n E π₀ i r * (V i r).gain x.2 := by
  rw [savings,reduced,yieldSum,Fintype.expect_eq_sum_div_card]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_sum_type,weight,
    Sum.elim_inl,Sum.elim_inr,mods,extraMod,mul_zero,zero_add,sum_add_distrib, add_div,Finset.sum_div,← mul_div_assoc,← mul_assoc]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => sum_congr rfl fun τ _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [extraJet,dite_eq_left k.isLt,mul_div_assoc]

omit [Fintype N] [Nonempty N] [Fintype J] [LinearOrder J] [Fintype β] in
lemma weight_pos (hp : ∀ i j, (π₀ i j).Prime) (i : N) (r : Channels K β J n) :
    0 ≤ weight K n E π₀ i r := by
  rcases r with y|j
  · exact (E (i,y.1)).pos.le
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (hp i j).one_lt.le))

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The sum of all certified gains bounds half the forecast rebate on the priming factor.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)

def rebate (n : ℕ) (E : N × β → Arc) (π₀ : N → J → ℕ)
    (paid : β → Gal(K/ℚ) → ℕ → J → Prop) (u : J → ℝ) (H : ℝ) (i : N) :=
  ∑ r, weight K n E π₀ i r * earned n paid H u r

omit [Nonempty N] [Fintype α] in
lemma save_total (hp : ∀ i j, (π₀ i j).Prime) :
    (Fintype.card D₁ : ℝ) * (𝔼 i, rebate n E π₀ paid u H i) / 2 ≤
      ∑ x : D₁ × J, savings E n (extraJet V) (mods v n π₀) (extraMod V) x := by
  simp only [Fintype.sum_prod_type,save_eq V,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),← expect_sum_comm,Finset.expect_mul]
  refine expect_le_expect fun i _ => ?_
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro r _
  rw [← mul_sum,mul_assoc,mul_comm _ 2]
  exact mul_le_mul_of_nonneg_left (V i r).total (weight_pos hp i r)

omit [Fintype N] [Nonempty N] [LinearOrder J] in
lemma rebate_expr (i : N) :
    rebate n E π₀ paid u H i =
      ∑ j, (H-u j) * (yieldSum (fun y => E (i,y)) n
        (fun y τ k => if paid y τ k j then 1 else 0) + finrank ℚ K*log (π₀ i j)) := by
  simp only [rebate,Fintype.sum_sum_type,Fintype.sum_prod_type,weight,earned,Sum.elim_inl,
    Sum.elim_inr,profit,mul_add,sum_add_distrib,yieldSum]
  congr 1
  · simp only [mul_sum]
    rw [sum_comm (γ:=J)]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm (γ:=J)]
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_comm (γ:=J),← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    refine sum_congr rfl fun j _ => ?_
    split <;> simp [mul_comm]
  exact sum_congr rfl fun j _ => mul_comm ..

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Conditions on the auxiliary moduli and endpoint depths of the blank sweep.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)
variable [DecidableEq D₁] {l₁ : ℝ}

structure Spare (v : FinPlace K) (n m : ℕ) (π₀ : N → J → ℕ)
    (Y₁ : Tensor.RowData K (D₁ × J)) (t l₁ : ℝ) : Prop where
  prime (i j) : (π₀ i j).Prime
  pair : Pairwise (fun i j => (mods v n π₀ i).Coprime (mods v n π₀ j))
  coprime (i j) : m.Coprime (π₀ i j)
  size (j σ) : ModO.repConstant (RingOfIntegers.basis K) * ∏ r, (mods v n π₀ r : ℝ) ≤
        exp (t+Y₁.len σ j+l₁-log m)

omit [Nonempty N] [LinearOrder J] [Fintype D₁] [DecidableEq D₁] in
lemma Spare.nz (hs : Spare v n m π₀ Y₁ t l₁) (r) : NeZero (mods v n π₀ r) := by
  cases r with
  | none => exact ⟨pow_ne_zero _ v.resPrime.prop.ne_zero⟩
  | some y => exact ⟨(hs.prime y.1 y.2).ne_zero⟩

structure Setup (Y₁ : Tensor.RowData K (D₁ × J)) (d₁ : D₁ → ℝ) (u : J → ℝ) (H h : ℝ) :
    Prop where
  lo : 0 ≤ H
  hi : 0 ≤ h
  pos (a : D₁) : 0 ≤ d₁ a
  cap (a : D₁) : d₁ a + H ≤ h
  range (j : J) : u j ∈ Set.Icc 0 H
  rank (a i j) : i < j → Y₁.rank (a,j) < Y₁.rank (a,i)
  depth : Respects Y₁.depth (fun x => d₁ x.1)

omit [Fintype α] [Nonempty N] [Fintype D₁] [Fintype β] [DecidableEq D₁] [Fintype J] [Fintype N] in
lemma Setup.cover (hs : Setup Y₁ d₁ u H h) : Covered p₁ π₀ q d₁ u H :=
  fun _ => range_at hs.hi (fun a => hs.pos a.1) (fun a => hs.cap a.1) hs.range

omit [Fintype α] [Nonempty N] [Fintype D₁] [Fintype β] [DecidableEq D₁] in
lemma claims (hr : Setup Y₁ d₁ u H h) (hs : Spare v n m π₀ Y₁ t l₁) :
    Limits v n m (finishDepth d₁ H N) (startDepth d₁ H)
      (extraJet V) (mods v n π₀) none (extraMod V) Y₁ t l₁ where
  jet x y τ _ := jet_range V (hr.cover (q:=1)) x y τ
  heat := mod_range V (hr.cover (q:=1)) hr.lo
  skip _ := rfl
  modulus := rfl
  pair := hs.pair
  coprime := by
    rintro x (_|⟨i,j⟩) ht
    · exact (lt_irrefl _ ht).elim
    exact hs.coprime i j
  size := hs.size

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The additional price of raising all blank rows, including the certified saving.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)
variable [DecidableEq D₁] {l₁ : ℝ}

def finalBill (P : D₁ × J → Panel K q I) (Y₁ : Tensor.RowData K (D₁ × J))
    (m : ℕ) (d₁ : D₁ → ℝ) (H h : ℝ) (N : Type) [Fintype N] :=
  survey P m h Y₁.mat (finishDepth d₁ H N)

def billLimit (I : Sector) (q m n : ℕ) (Y₁ : Tensor.RowData K (D₁ × J))
    (L : Register K (D₁ × J) α) (E : N × β → Arc) (π₀ : N → J → ℕ)
    (paid : β → Gal(K/ℚ) → ℕ → J → Prop) (u : J → ℝ) (t l₁ H : ℝ) :=
  q*I.mass*(liftBy H N * ∑ x, (width Y₁ L n m t x + Tensor.toll K l₁) -
    Fintype.card D₁ * (𝔼 i, rebate n E π₀ paid u H i) / 2)

lemma pay (hr : Setup Y₁ d₁ u H h) (hs : Spare v n m π₀ Y₁ t l₁)
    (eq : Equipped Y₁ L P v n m h t l₁) :
    ((finalBill P Y₁ m d₁ H h N).read Z).cost -
      Asymptotic.const Z.U (billLimit I q m n Y₁ L E π₀ paid u t l₁ H) ≤
        (blankBill V P Y₁ m d₁).cost := by
  let _ := hs.nz
  have hl : 0 ≤ liftBy H N := div_nonneg (div_nonneg hr.lo (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)
  have hw : liftBy H N ≤ H/2 := div_le_self (by linarith [hr.lo])
    (by exact_mod_cast (show 1 ≤ Fintype.card N from Fintype.card_pos))
  have hd : Respects Y₁.depth (finishDepth d₁ H N) :=
    fun h' => add_le_add_left (add_le_add_left (hr.depth h') _) _
  have he := extra_bill (extended eq hd
    (fun x => add_nonneg (hr.pos _) (div_nonneg hr.lo (by norm_num : (0:ℝ) ≤ 2)))
    (fun _ => le_add_of_nonneg_right hl)
    (fun x => by unfold finishDepth startDepth; linarith only [hr.cap x.1,hw])
    (baseline_bill V) (claims V hr hs) (coupon V (hr.cover (q:=q)) hr.rank))
  refine le_trans (sub_le_sub_left (Asymptotic.const_le.mpr ?_) _) he
  rw [new_due,billLimit,sum_sub_distrib,Finset.mul_sum]
  simp only [finishDepth,startDepth,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (save_total V hs.prime) _)
    (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Evaluating the priming and letter matrices as successive integral operations.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {D₁ : Type} [Fintype D₁] [DecidableEq J]
  {P Q : D₁ × J → Panel K q I} {M : Matrix D₁ D₁ (𝓞 K)}
  {B R₀ : Matrix J J (𝓞 K)} {d : D₁ → ℝ}
namespace Bridge
open Slips Matrix

def input (P : D₁ × J → Panel K q I) (M : Matrix D₁ D₁ (𝓞 K)) :=
  board P (M ⊗ₖ (1 : Matrix J J (𝓞 K)))

lemma input_eq (P : D₁ × J → Panel K q I) (M : Matrix D₁ D₁ (𝓞 K)) (x : Points P)
    (a : D₁ × Fin q) (j : J) :
    (input P M).out x a j = ∑ i, M a.1 i * (P (i,j)).out (x (i,j)) a.2 := by
  change row P (M ⊗ₖ (1 : Matrix J J (𝓞 K))) a.2 (a.1,j) x = _
  rw [row_eq,slice_form]
  simp [form,sample,Finset.sum_apply]

lemma factor (B : Matrix J J (𝓞 K)) :
    board P (M ⊗ₖ B) = (input P M).act B := by
  have ext : ∀ F G : ArrayOf (floorEnv P) I (D₁ × Fin q) J K, F.out = G.out → F = G := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    congr
  apply ext
  funext x a j
  change row P (M ⊗ₖ B) a.2 (a.1,j) x = mix (B j) ((input P M).out x a)
  simp only [mix,input_eq,Sweep.row,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,
    Sweep.column,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma input_charge (S : Matrix J J (𝓞 K)) :
    ((input P M).act S).charge ((orders P m h).read Z) (depthRow q d) u =
      (survey P m h (M ⊗ₖ S) (paired d u)).read Z := by
  rw [← factor,as_survey]

end Bridge

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The two block matrices evaluate to the common forward and reverse literal arrays.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {D₁ : Type} [Fintype D₁] [DecidableEq J]
  {P Q : D₁ × J → Panel K q I} {M : Matrix D₁ D₁ (𝓞 K)}
  {B R₀ : Matrix J J (𝓞 K)} {d : D₁ → ℝ}
namespace Bridge
open Slips Matrix

variable (x : Points (join P Q)) (a : D₁ × Fin q) (j : J)
lemma sep_left :
    (input (join P Q) M).out x a ∘ Sum.inl = (input P M).out (sep P Q x).1 a := by
  funext i; rw [Function.comp_apply,input_eq,input_eq]; rfl
lemma sep_right :
    (input (join P Q) M).out x a ∘ Sum.inr = (input Q M).out (sep P Q x).2 a := by
  funext i; rw [Function.comp_apply,input_eq,input_eq]; rfl

lemma firstL :
    ((input (join P Q) M).act (forwards B)).out x a (.inl j) =
      ((input P M).act B).out (sep P Q x).1 a j := by
  simp only [ArrayOf.act,forwards,left_block,nil,add_zero,sep_left]

lemma firstR :
    ((input (join P Q) M).act (forwards B)).out x a (.inr j) =
      (input Q M).out (sep P Q x).2 a j := by
  simp only [ArrayOf.act,forwards,right_block,nil,zero_add,ident,sep_right]

lemma secondL :
    ((input (join P Q) M).act (backwardsMat B R₀)).out x a (.inl j) =
      (input P M).out (sep P Q x).1 a j := by
  simp only [ArrayOf.act,backwardsMat,left_block,nil,add_zero,ident,sep_left]

lemma secondR :
    ((input (join P Q) M).act (backwardsMat B R₀)).out x a (.inr j) =
      ((input P M).cross (input Q M) B R₀).out (sep P Q x) a j := by
  simp only [ArrayOf.cross,ArrayOf.both,ArrayOf.act,backwardsMat,right_block,ident,
    sep_left,sep_right,Pi.add_apply,enact_mul]

end Bridge

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Charges of the separated endpoint tests bounded by their full surveys.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {D₁ : Type} [Fintype D₁] [DecidableEq J]
  {P Q : D₁ × J → Panel K q I} {M : Matrix D₁ D₁ (𝓞 K)}
  {B R₀ : Matrix J J (𝓞 K)} {d : D₁ → ℝ}
namespace Bridge
open Slips Matrix

def primeTest (P : D₁ × J → Panel K q I) (M : Matrix D₁ D₁ (𝓞 K))
    (B : Matrix J J (𝓞 K)) (m : ℕ) (h : ℝ) (d : D₁ → ℝ) (u : J → ℝ) :=
  survey P m h (M ⊗ₖ B) (paired d u)

omit [DecidableEq J] in
lemma sep_cost {E : Bill Z.series ((floorEnv P).prod (floorEnv Q))}
    {D : Bill Z.series (floorEnv (join P Q))}
    (hs : ∀ (W : World Z.series) (x : W.Val (fun _ => Points (join P Q))), W.Sees D x →
      W.Sees E (fun i w => sep P Q (x i w))) : E.cost ≤ D.cost := by
  rw [← Read.cost_comap (.of_forall fun _ => sep_iso P Q)]
  exact Read.cost_mono (Read.le_iff.mpr fun W x hx =>
    (World.sees_comap (.of_forall fun _ => (sep_iso P Q).local)).mpr ⟨hx.assigns,hs W x hx⟩)

lemma forward_charge :
    ((input P M).face (input Q M) ((orders P m h).read Z) ((orders Q m h).read Z)
      B (depthRow q d) u H).cost ≤
    ((primeTest (join P Q) M (forwards B) m h d (upPair H u)).read Z).cost := by
  apply sep_cost
  intro W x hx
  rw [primeTest,← input_charge] at hx
  obtain ⟨hp,hy⟩ := World.sees_sup.mp hx
  obtain ⟨hp,hq⟩ := (joined_orders x).mp hp
  have hs := (ArrayOf.report.mp hy).2
  refine World.sees_prod.mpr ⟨World.sees_sup.mpr ⟨hp,ArrayOf.report.mpr
    ⟨hp.assigns,fun a j => ?_⟩⟩,World.sees_sup.mpr ⟨hq,ArrayOf.report.mpr
    ⟨hq.assigns,fun a j => ?_⟩⟩⟩
  · convert hs a (.inl j) using 1 <;> try rfl
    funext i w; exact (firstL (x i w) a j).symm
  convert hs a (.inr j) using 1 <;> try rfl
  funext i w; exact (firstR (x i w) a j).symm

lemma reverse_charge :
    ((input P M).back (input Q M) ((orders P m h).read Z) ((orders Q m h).read Z)
      B R₀ (depthRow q d) u H).cost ≤
    ((primeTest (join P Q) M (backwardsMat B R₀) m h d (downPair H u)).read Z).cost := by
  apply sep_cost
  intro W x hx
  rw [primeTest,← input_charge] at hx
  obtain ⟨hp,hy⟩ := World.sees_sup.mp hx
  obtain ⟨hp,hq⟩ := (joined_orders x).mp hp
  have hs := (ArrayOf.report.mp hy).2
  refine World.sees_sup.mpr ⟨World.sees_prod.mpr ⟨World.sees_sup.mpr ⟨hp,ArrayOf.report.mpr
    ⟨hp.assigns,fun a j => ?_⟩⟩,hq⟩,ArrayOf.report.mpr
    ⟨hx.assigns.map (.of_forall fun _ => (sep_iso P Q).local),fun a j => ?_⟩⟩
  · convert hs a (.inl j) using 1 <;> try rfl
    funext i w; exact (secondL (x i w) a j).symm
  convert hs a (.inr j) using 1 <;> try rfl
  funext i w; exact (secondR (x i w) a j).symm

end Bridge

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Current-marker tags pass through the entire integral priming at their common depth.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)
variable [DecidableEq D₁] {l₁ : ℝ}
open Bridge
variable {M : Matrix D₁ D₁ (𝓞 K)} {P₁ : N → D₁ × J → Panel K q I}

def fresh (E : N × β → Arc) (tag : β → Gal(K/ℚ) → ℕ → J → Prop) (i : N) :
    Register K (D₁ × J) β where
  arc y := E (i,y)
  tag y τ k x := tag y τ k x.2
  paid _ _ _ _ := False

omit [DecidableEq D₁] [Nonempty N] [Fintype N] [Fintype β] [Fintype α] in
lemma tagged {i : N}
    (hs : (fresh E tag i).Supplies v n P h) (hc : ∀ a, d₁ a+H ≤ h) :
    Tagged p₁.T (stations p₁ π₀ i) (marks n tag)
      (input P M) ((orders P m h).read Z) (depthRow q d₁) H := by
  intro W x hx
  rw [orders,pool_read] at hx
  have hw := hs κ p₁.ready.pos Z W x (fun j => (prior_iff.mp (sees_gather.mp hx j)).1)
  rintro (⟨y,τ,k⟩|j) a l ht
  · have h₁ : (input P M).val x a l = ∑ e, M a.1 e •
        (fun b w => column P a.2 (x b w) (e,l) : W.Val (fun _ => 𝓞 K)) := by
      funext b w
      change (input P M).out (x b w) a l = _
      simp [input_eq,Finset.sum_apply,column]
    rw [h₁]
    have hu : Serves W I (E (i,y)) τ (k.val+1) n h
        (∑ e, M a.1 e • (fun b w => column P a.2 (x b w) (e,l) : W.Val (fun _ => 𝓞 K))) :=
      Serves.sum _ _ fun e _ => (hw y τ k.val (e,l) k.isLt ht a.2).smul _
    exact (hu.mono (hc a.1)) p₁.ready p₁.orders _ (p₁.shift (.inr (i,y)))
  exact False.elim ht

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Data sufficient for the joint price inequality with a fixed height and priming matrix.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)
variable [DecidableEq D₁] {l₁ : ℝ}
open Bridge
variable {M : Matrix D₁ D₁ (𝓞 K)} {P₁ : N → D₁ × J → Panel K q I}

structure Desk (P : D₁ × J → Panel K q I) (P₁ : N → D₁ × J → Panel K q I)
    (v : FinPlace K) (n m : ℕ) (π₀ : N → J → ℕ)
    (Y₁ : Tensor.RowData K (D₁ × J)) (M : Matrix D₁ D₁ (𝓞 K))
    (L : Register K (D₁ × J) α) (E : N × β → Arc)
    (B₁ R₁ : N → Matrix J J (𝓞 K))
    (tag paid : β → Gal(K/ℚ) → ℕ → J → Prop)
    (d₁ : D₁ → ℝ) (u : J → ℝ) (H h t l₁ : ℝ) : Prop where
  setup : Setup Y₁ d₁ u H h
  equip : Equipped Y₁ L P v n m h t l₁
  spare : Spare v n m π₀ Y₁ t l₁
  front : ∀ i, (fresh E tag i).Supplies v n (P₁ i) h
  watch : ∀ i j, ((P₁ i j).watch).Pure
  legal : Sweep.Legal v.resPrime (Sum.elim L.arc E)
  iden : Y₁.mat = M ⊗ₖ (1 : Matrix J J (𝓞 K))
  dec : Antitone u
  regular : ∀ i, (B₁ i).det ≠ 0
  lower : ∀ i, (R₁ i).IsLowerTriangular
  nonsing : ∀ i, (R₁ i).det ≠ 0
  resource : ∃ a₀ a₁, 1 ≤ a₀ ∧ 0 ≤ a₁ ∧ (∀ i, Capped a₁ (R₁ i)) ∧
    maxCost J a₀ a₁ < 2 * Width.start v ∧
    (∀ i j, ∃ x, Relation (π₀ i j) (R₁ i) j x) ∧
    (∀ i y τ k, k < n → ∃ M, PivotBasis (B₁ i) (tag y τ k) (paid y τ k) a₀ M)

variable (hs : Desk P P₁ v n m π₀ Y₁ M L E B₁ R₁ tag paid d₁ u H h t l₁)

omit [Fintype α] [Fintype β] [Nonempty N] in
lemma Desk.combined (hs : Desk P P₁ v n m π₀ Y₁ M L E B₁ R₁ tag paid d₁ u H h t l₁)
    (i : N) (a) : ((Bridge.join (P₁ i) P a).watch).Pure := by
  rcases a with ⟨j,r|r⟩
  · exact hs.watch i (j,r)
  exact hs.equip.pure (j,r)

omit [Fintype α] [Fintype β] [Nonempty N] in
lemma Desk.issued [LocallyFiniteOrderBot J]
    (hs : Desk P P₁ v n m π₀ Y₁ M L E B₁ R₁ tag paid d₁ u H h t l₁) :
    Nonempty (SetOfRows p₁ B₁ R₁ π₀ tag paid u H) := by
  obtain ⟨_,_,hh,ha,hc,he,hk,hm⟩ := hs.resource
  exact issue hs.lower hs.nonsing hh ha hc he hs.spare.prime hk hm hs.dec
    (fun i => (hs.setup.range i).2)

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The price comparison on a fixed positive-scale frame.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)
variable [DecidableEq D₁] {l₁ : ℝ}
open Bridge
variable {M : Matrix D₁ D₁ (𝓞 K)} {P₁ : N → D₁ × J → Panel K q I}
variable (hs : Desk P P₁ v n m π₀ Y₁ M L E B₁ R₁ tag paid d₁ u H h t l₁)

def finished (c : TestPrice K) (P : D₁ × J → Panel K q I) (P₁ : N → D₁ × J → Panel K q I)
    (Y₁ : Tensor.RowData K (D₁ × J)) (M : Matrix D₁ D₁ (𝓞 K))
    (m : ℕ) (d₁ : D₁ → ℝ) (H h b₀ : ℝ) :=
  ∑ i, (c.cost (primeTest (P₁ i) M 1 m h d₁ (fun _ => H/2)) +
    (c.cost (finalBill P Y₁ m d₁ H h N) - b₀))

def endpoints (c : TestPrice K) (P : D₁ × J → Panel K q I) (P₁ : N → D₁ × J → Panel K q I)
    (M : Matrix D₁ D₁ (𝓞 K)) (B₁ R₁ : N → Matrix J J (𝓞 K))
    (m : ℕ) (d₁ : D₁ → ℝ) (u : J → ℝ) (H h : ℝ) :=
  ∑ i, (c.cost (primeTest (Bridge.join (P₁ i) P) M (forwards (B₁ i)) m h d₁ (upPair H u)) +
    c.cost (primeTest (Bridge.join (P₁ i) P) M (backwardsMat (B₁ i) (R₁ i)) m h d₁
      (downPair H u)))

include V hs in
lemma Desk.scale [Z.WindowLaws] :
    let s := finished Z.testPrice P P₁ Y₁ M m d₁ H h
      (billLimit I q m n Y₁ L E π₀ paid u t l₁ H)
    s + s ≤ endpoints Z.testPrice P P₁ M B₁ R₁ m d₁ u H h := by
  have hp := pay V hs.setup hs.spare hs.equip
  unfold blankBill at hp
  rw [hs.iden] at hp
  have hh := Slips.lower V (hs.setup.cover (p₁:=p₁) (q:=q) (π₀:=π₀)) hs.regular
    hs.nonsing hs.lower hs.dec (fun i => tagged (M:=M) (m:=m) (hs.front i) hs.setup.cap) hp
  dsimp only [finished,endpoints]
  rw [← Asymptotic.const_le (u:=Z.U)]
  simp only [map_add,map_sum,map_sub,Z.const_testPrice]
  simp only [Bridge.input,mid_survey] at hh
  refine hh.trans (sum_le_sum fun i _ => ?_)
  exact add_le_add (forward_charge (P:=P₁ i) (Q:=P) (M:=M) (B:=B₁ i) (d:=d₁) (u:=u) (Z:=Z) (h:=h) (H:=H) (m:=m))
    (reverse_charge (P:=P₁ i) (Q:=P) (M:=M) (B:=B₁ i) (R₀:=R₁ i) (d:=d₁) (u:=u) (Z:=Z) (h:=h) (H:=H) (m:=m))

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Transferring the joint lower bound from arbitrary positive scales to the base prices.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)
variable [DecidableEq D₁] {l₁ : ℝ}
open Bridge
variable {M : Matrix D₁ D₁ (𝓞 K)} {P₁ : N → D₁ × J → Panel K q I}
variable (hs : Desk P P₁ v n m π₀ Y₁ M L E B₁ R₁ tag paid d₁ u H h t l₁)

include hs in
lemma Desk.zero [LocallyFiniteOrderBot J] (pr : Profiles) (C₀ : PriceSystem K) :
    let s := finished C₀.C P P₁ Y₁ M m d₁ H h
      (billLimit I q m n Y₁ L E π₀ paid u t l₁ H)
    s + s ≤ endpoints C₀.C P P₁ M B₁ R₁ m d₁ u H h := by
  have hl : ContinuousPrice (fun c => finished c P P₁ Y₁ M m d₁ H h
      (billLimit I q m n Y₁ L E π₀ paid u t l₁ H)) :=
    ContinuousPrice.sum fun i =>
      (ContinuousPrice.cost (pure_survey (hs.watch i))).add
        ((ContinuousPrice.cost (pure_survey hs.equip.pure)).sub (.const _))
  have hr : ContinuousPrice (fun c => endpoints c P P₁ M B₁ R₁ m d₁ u H h) :=
    ContinuousPrice.sum fun i =>
      (ContinuousPrice.cost (pure_survey (hs.combined i))).add
        (ContinuousPrice.cost (pure_survey (hs.combined i)))
  apply (hl.add hl).settle hr C₀ v
  intro κ hκ Z
  let _ := pr.laws Z
  obtain ⟨p⟩ := focus Z hs.equip.lower hκ hs.legal n h
  obtain ⟨V'⟩ := hs.issued (p₁:=p)
  exact Desk.scale V' hs

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
A forward test has exactly additive cost on its two independent factors.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {D₁ : Type} [Fintype D₁] [DecidableEq J]
  {P Q : D₁ × J → Panel K q I} {M : Matrix D₁ D₁ (𝓞 K)}
  {B R₀ : Matrix J J (𝓞 K)} {d : D₁ → ℝ}
namespace Bridge
open Slips Matrix

lemma joint_eq {a : J → ℝ} :
    (primeTest (join P Q) M (forwards B) m h d (Sum.elim u a)).read Z =
      (((primeTest P M B m h d u).read Z).prod
        ((primeTest Q M 1 m h d a).read Z)).comap (fun _ => sep P Q) := by
  unfold primeTest
  rw [← input_charge,← input_charge,← input_charge]
  refine Read.ext fun W x hx => ?_
  rw [World.sees_comap (.of_forall fun _ => (sep_iso P Q).local),and_iff_right hx,
    World.sees_prod]
  have hz := hx.map (.of_forall fun _ => (sep_iso P Q).local)
  have hp := hz.map (.of_forall fun _ => Env.local_fst)
  have hq := hz.map (.of_forall fun _ => Env.local_snd)
  simp only [ArrayOf.charge,World.sees_sup,ArrayOf.report]
  rw [joined_orders,and_iff_right hx,and_iff_right hp,and_iff_right hq,and_and_and_comm]
  apply and_congr_right
  intro _
  simp only [ArrayOf.heard,Sum.forall,Sum.elim_inl,Sum.elim_inr,forall_and]
  have hid : (input Q M).act 1 = input Q M := by
    generalize input Q M = F
    cases F with
    | mk f hh =>
      unfold ArrayOf.act
      congr
      funext x y j
      exact ident _ _
  rw [hid]
  refine and_congr (forall_congr' fun y => forall_congr' fun j => ?_)
    (forall_congr' fun y => forall_congr' fun j => ?_)
  · apply iff_of_eq
    congr 1
    funext b w
    exact firstL _ _ _
  apply iff_of_eq
  congr 1
  funext b w
  exact firstR _ _ _

lemma separate {c₀ : TestPrice K} (hc : c₀.At v κ) (pr : Profiles) {a : J → ℝ} :
    c₀.cost (primeTest (join P Q) M (forwards B) m h d (Sum.elim u a)) =
      c₀.cost (primeTest P M B m h d u) + c₀.cost (primeTest Q M 1 m h d a) := by
  refine TestPrice.transferEq hc
    (fun c => c.cost (primeTest (join P Q) M (forwards B) m h d (Sum.elim u a)))
    (fun c => c.cost (primeTest P M B m h d u) + c.cost (primeTest Q M 1 m h d a))
    (.cost _) ((TestPrice.Aff.cost _).add (.cost _)) ?_
  intro Z
  let _ := pr.laws Z
  rw [← Asymptotic.const_inj (u:=Z.U),map_add,Z.const_testPrice,Z.const_testPrice,
    Z.const_testPrice,joint_eq,Read.cost_comap (.of_forall fun _ => sep_iso P Q),Read.prod_cost]

end Bridge

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Incremental prices in priming normalization and the exact blank bill.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)
variable [DecidableEq D₁] {l₁ : ℝ}
open Bridge
variable {M : Matrix D₁ D₁ (𝓞 K)} {P₁ : N → D₁ × J → Panel K q I}
variable (hs : Desk P P₁ v n m π₀ Y₁ M L E B₁ R₁ tag paid d₁ u H h t l₁)

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
def payAt (C₀ : PriceSystem K) (P : D₁ × J₀ → Panel K q I) (M : Matrix D₁ D₁ (𝓞 K))
    (B : Matrix J₀ J₀ (𝓞 K)) (m : ℕ) (h : ℝ) (d₁ : D₁ → ℝ) (u : J₀ → ℝ) :=
  C₀.C.cost (primeTest P M B m h d₁ u)

def changeBy (C₀ : PriceSystem K) (P : D₁ × J₀ → Panel K q I) (M : Matrix D₁ D₁ (𝓞 K))
    (B : Matrix J₀ J₀ (𝓞 K)) (m : ℕ) (h : ℝ) (d₁ : D₁ → ℝ) (u : J₀ → ℝ) :=
  (payAt C₀ P M B m h d₁ u - payAt C₀ P M 1 m h d₁ 0) / (q * I.mass * Fintype.card D₁)

omit [LinearOrder J] [DecidableEq D₁] [Nonempty N] in
lemma bill_eq [Nonempty D₁] [NeZero q] {y : ℝ}
    (hw : ∑ x, width Y₁ L n m t x = Fintype.card D₁*y) :
    billLimit I q m n Y₁ L E π₀ paid u t l₁ H / (q*I.mass*Fintype.card D₁) =
      liftBy H N*(y+Fintype.card J*Tensor.toll K l₁) -
        (𝔼 i, rebate n E π₀ paid u H i)/2 := by
  rw [billLimit,sum_add_distrib,hw,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,
    Nat.cast_mul]
  have ha := I.mass_pos
  have hb : (Fintype.card D₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

omit [Fintype N] [DecidableEq D₁] [Nonempty N] in
lemma joint_base (pr : Profiles) (C₀ : PriceSystem K) (i : N) :
    payAt C₀ (Bridge.join (P₁ i) P) M 1 m h d₁ 0 =
      payAt C₀ (P₁ i) M 1 m h d₁ 0 + payAt C₀ P M 1 m h d₁ 0 := by
  have he : forwards (1 : Matrix J J (𝓞 K)) = 1 := by
    ext (x|x) (y|y) <;> simp [forwards,Matrix.one_apply]
  have hz : Sum.elim (0 : J → ℝ) (0 : J → ℝ) = 0 := by funext x; cases x <;> rfl
  simpa only [he,hz,payAt] using separate (P:=P₁ i) (Q:=P) (B:=1) (M:=M) (m:=m)
    (h:=h) (d:=d₁) (u:=0) (a:=0) C₀.C_transfer pr

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The averaged lower bound for the sum of both normalized increments.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N α β D₁ : Type} [Fintype N] [Nonempty N] [Fintype α] [Fintype β] [Fintype D₁]
  [LinearOrder J] {π₀ : N → J → ℕ}
  {L : Register K (D₁ × J) α} {E : N × β → Arc} {p₁ : Focus Z (Sum.elim L.arc E) n h}
  {P : D₁ × J → Panel K q I} {Y₁ : Tensor.RowData K (D₁ × J)} {d₁ : D₁ → ℝ}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable {tag paid : β → Gal(K/ℚ) → ℕ → J → Prop}
variable (V : SetOfRows p₁ B₁ R₁ π₀ tag paid u H)
variable [DecidableEq D₁] {l₁ : ℝ}
open Bridge
variable {M : Matrix D₁ D₁ (𝓞 K)} {P₁ : N → D₁ × J → Panel K q I}
variable (hs : Desk P P₁ v n m π₀ Y₁ M L E B₁ R₁ tag paid d₁ u H h t l₁)

def Slides (C₀ : PriceSystem K) (P : D₁ × J → Panel K q I)
    (M : Matrix D₁ D₁ (𝓞 K)) (m : ℕ) (h : ℝ) (d₁ : D₁ → ℝ) (H y ε : ℝ) :=
  ∀ l ∈ Set.Icc (0:ℝ) H, |changeBy C₀ P M 1 m h d₁ (fun _ => l) - l*y| ≤ ε

include hs in
lemma Desk.net [LocallyFiniteOrderBot J] [Nonempty D₁] [NeZero q] (pr : Profiles)
    (C₀ : PriceSystem K) {y a ε : ℝ}
    (hw : ∑ x, width Y₁ L n m t x = Fintype.card D₁*y)
    (ht : ∀ i, Slides C₀ (P₁ i) M m h d₁ H a ε)
    (hy : Slides C₀ P M m h d₁ H y ε) :
    ∑ i, (H*a + rebate n E π₀ paid u H i -
      (changeBy C₀ (P₁ i) M (B₁ i) m h d₁ u +
       changeBy C₀ (Bridge.join (P₁ i) P) M (backwardsMat (B₁ i) (R₁ i)) m h d₁
         (downPair H u))) ≤
      Fintype.card N * (5*ε+2*liftBy H N*(Fintype.card J*Tensor.toll K l₁)) := by
  have hz := hs.zero pr C₀
  have hh := hs.setup.lo
  have hl : liftBy H N ≤ H/2 := div_le_self (by linarith)
    (by exact_mod_cast (show 1 ≤ Fintype.card N from Fintype.card_pos))
  have he : 0 ≤ liftBy H N := by unfold liftBy; positivity
  have ht' (i) := (abs_le.mp (ht i (H/2) ⟨by linarith,by linarith⟩)).1
  have hy' := (abs_le.mp (hy (H/2+liftBy H N) ⟨by linarith,by linarith⟩)).1
  have hh' := (abs_le.mp (hy H ⟨hh,le_rfl⟩)).2
  simp only [changeBy,joint_base pr]
  refine cancel_prices (fun i => payAt C₀ (P₁ i) M (B₁ i) m h d₁ u)
    (fun i => payAt C₀ (P₁ i) M 1 m h d₁ 0)
    (fun i => payAt C₀ (Bridge.join (P₁ i) P) M (backwardsMat (B₁ i) (R₁ i)) m h d₁ (downPair H u))
    (fun i => payAt C₀ (P₁ i) M 1 m h d₁ (fun _ => H/2)) (rebate n E π₀ paid u H)
    (a:=a) (H:=H) (y:=y) (D:=Fintype.card J*Tensor.toll K l₁) (l:=liftBy H N) (ε:=ε)
    (base:=payAt C₀ P M 1 m h d₁ 0) (bill:=billLimit I q m n Y₁ L E π₀ paid u t l₁ H)
    (midpaid:=payAt C₀ P M 1 m h d₁ (fun _ => H/2+liftBy H N))
    (high:=payAt C₀ P M 1 m h d₁ (fun _ => H))
    (volume_pos I q D₁) ?_ ?_ ?_ (bill_eq hw) ?_
  · intro i
    unfold changeBy at ht'
    linarith only [ht' i]
  · unfold changeBy at hy'
    linarith only [hy']
  · unfold changeBy at hh'
    linarith only [hh']
  dsimp only [finished,endpoints] at hz
  have hdepth : finishDepth d₁ H N = paired d₁ (fun _ : J => H/2+liftBy H N) := by
    funext x; exact add_assoc .. 
  simp only [upPair,separate C₀.C_transfer pr,finalBill,hs.iden,hdepth] at hz
  exact hz

end Slips

end OrderTriple.Polar
end
