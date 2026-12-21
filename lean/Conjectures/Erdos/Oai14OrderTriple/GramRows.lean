import Conjectures.Erdos.Oai14OrderTriple.Earnings
import Conjectures.Erdos.Oai14OrderTriple.Polarized
import Mathlib.Analysis.Matrix.LDL

/-
SPDX-License-Identifier: Apache-2.0
A single frame suffices for all candidates, batch coordinates and letters.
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
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {F : α → Arc} {G : β → Arc} {M : γ → ℕ} {r₀ : γ} {d : ℝ}

structure Focus (Z : ScaledModel v κ) (F : α → Arc) (n : ℕ) (H : ℝ) where
  prism : Prism v.resPrime K
  b : Budget v.resPrime
  T : Jets.Frame Z.series prism b
  fold : α → ℕ
  fits : Fold v.resPrime F fold
  ready : Ready T
  shift (i : α) : fold i ≤ b.shifts
  orders : 2*n ≤ b.n
  height : (Sweep.periodBand v.resPrime κ).hi*H ≤ b.energy

lemma focus (Z : ScaledModel v κ) (hlo : Jets.Lower K) (hk : 0 < κ)
    (hf : Sweep.Legal v.resPrime F) (n : ℕ) (H : ℝ) : Nonempty (Focus Z F n H) := by
  obtain ⟨m₀,hm⟩ := hf.fold
  obtain ⟨P,hP⟩ := hlo v
  obtain ⟨b,T,hr,he,hb,hb'⟩ := available hP Z hk ((Sweep.periodBand v.resPrime κ).hi*H)
    (univ.sup m₀) (2*n)
  exact ⟨⟨P,b,T,m₀,hm,hr,fun i => (le_sup (f:=m₀) (mem_univ i)).trans hb,hb',he⟩⟩

namespace Focus
variable (p : Focus Z F n H)
def medium (i : α) (τ : Gal(K/ℚ)) (k : ℕ) : Medium v :=
  .jet (p.fold i,emb v τ) (k+1) (folded v κ (p.fold i) (F i))

omit [Fintype α] in
lemma room (i : α) (τ : Gal(K/ℚ)) (k : ℕ) (ht : 0 ≤ t) (hh : t ≤ H) :
    (p.medium i τ k).room p.b t :=
  (mul_le_mul_of_nonneg_right (Band.le_iff.mp (p.fits.within p.ready.pos i)).2 ht).trans
    ((mul_le_mul_of_nonneg_left hh (Sweep.periodBand v.resPrime κ).hi_pos.le).trans p.height)

omit [Fintype α] in
lemma good (i : α) (τ : Gal(K/ℚ)) {k : ℕ} (hk : k < n) {c : 𝓞 K}
    (hc : ‖emb v τ c‖ = 1) : (p.medium i τ k).good p.b c :=
  ⟨p.shift _,by have := p.orders; omega,hc⟩
end Focus

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Combine fixed-frame jet savings with auxiliary reduction savings.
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
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {F : α → Arc} {G : β → Arc} {M : γ → ℕ} {r₀ : γ} {d : ℝ}
variable {B : Matrix J J (𝓞 K)} {len : (K →+* ℂ) → J → ℝ}
  {P : J → Panel K q I} {j : J} {i : Fin q}
  {E : Bill Z.series (floorEnv P)} {D₁ : Residual B u w len}
  {p : Focus Z F n H} {μ : α → Gal(K/ℚ) → ℕ → ℝ} {l : γ → ℝ}

def coupons (p : Focus Z F n H) (μ : α → Gal(K/ℚ) → ℕ → ℝ)
    (M : γ → ℕ) (l : γ → ℝ) (E : Bill Z.series (floorEnv P))
    (B : Matrix J J (𝓞 K)) (i : Fin q) (j : J) (t : ℝ) :=
  ∀ (W : World Z.series) (x : W.Val (fun _ => Points P)), W.Sees E x →
    (∀ y τ k, k < n → 0 < μ y τ k →
      (p.medium y τ k).sees p.T W I (t+μ y τ k) (fun a w => row P B i j (x a w))) ∧
    (∀ r, 0 < l r → W.At (up (t+l r)) (fun a w => modO (M r) (row P B i j (x a w))))

def reduced (K : Type) [Field K] [NumberField K] (M : γ → ℕ) (l : γ → ℝ) :=
  ∑ r, finrank ℚ K * (log (M r) * l r)

lemma fixed_earn [∀ r, NeZero (M r)]
    (hu : v.abv (discr K) = 1) (hc : ¬ v.resPrime.val ∣ m)
    (hp : Reached E D₁ m i j t) (ht : 0 ≤ t) (hh : t ≤ u j) (hH : u j ≤ H)
    (hn : 0 < n) (hd : ∀ y r k, k < n → μ y r k ∈ Set.Icc 0 (u j-t))
    (hl : ∀ r, l r ∈ Set.Icc 0 (u j-t)) (hz : l r₀ = 0) (hM : M r₀ = v.resPrime.val^n)
    (hpair : Pairwise (fun i j => (M i).Coprime (M j)))
    (hcop : ∀ r, 0 < l r → m.Coprime (M r))
    (hsize : ∀ σ, ModO.repConstant (RingOfIntegers.basis K) * ∏ r, (M r : ℝ) ≤
        exp (len σ j+d-log m))
    (h : coupons p μ M l E B i j t) :
    Earns E D₁ i j m d t (reduced K M l + yieldSum F n μ) := by
  have he := (mul_le_mul_of_nonneg_left hH
    (Sweep.periodBand v.resPrime κ).hi_pos.le).trans p.height
  have h₁ := p.fits.chart p.ready.pos ht hh he hd
  have h₂ := earns_joint (T:=p.T) hp (cast_norm hc) p.shift p.orders hn ht hh (emb_inj v)
    ((discr_norm v).trans hu) h₁ he (fun r => (hl r).1) hz hM hpair hsize (fun W x hx =>
      ⟨(h W x hx).1,fun r hr => ⟨hcop r hr,by linarith only [(hl r).2],(h W x hx).2 r hr⟩⟩)
  simpa only [Saved,folded_len,yieldSum,reduced] using h₂

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Indices of current marker layers and of auxiliary moduli, with one set per candidate.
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

abbrev Channels (K β J : Type) [Field K] [NumberField K] (n : ℕ) := (β × Gal(K/ℚ) × Fin n) ⊕ J

def stations (p₁ : Focus Z (Sum.elim L.arc E) n h) (π₀ : N → J → ℕ) (i : N) :
    Channels K β J n → Medium v :=
  Sum.elim (fun a => p₁.medium (.inr (i,a.1)) a.2.1 a.2.2.val) (fun j => .res (π₀ i j))

def marks (n : ℕ) (tag : β → Gal(K/ℚ) → ℕ → J → Prop) : Channels K β J n → J → Prop :=
  Sum.elim (fun a => tag a.1 a.2.1 a.2.2.val) (fun _ _ => False)

def earned (n : ℕ) (paid : β → Gal(K/ℚ) → ℕ → J → Prop) (H : ℝ) (u : J → ℝ) :
    Channels K β J n → ℝ :=
  Sum.elim (fun a => profit u H (paid a.1 a.2.1 a.2.2.val)) (fun j => H-u j)

def mods (v : FinPlace K) (n : ℕ) (π₀ : N → J → ℕ) : Option (N × J) → ℕ
  | none => v.resPrime.val^n
  | some x => π₀ x.1 x.2

omit [Fintype C] [Fintype J] [Fintype N] [Nonempty N] [Fintype D₁] [Fintype α] [Fintype β]
  [LinearOrder J] in
lemma range_at {i : N} (h₀ : 0 ≤ h) (hd : ∀ a, 0 ≤ d a) (hh : ∀ a, d a + H ≤ h)
    (hu : ∀ j, u j ∈ Set.Icc 0 H) : Range p₁.b (stations p₁ π₀ i) d u H h := by
  refine ⟨hd,hh,fun j => (hu j).1,fun j => (hu j).2,?_⟩
  rintro (⟨y,τ,k⟩|j)
  · exact p₁.room _ _ _ h₀ le_rfl
  trivial

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Producing all of the row certificates on the same frame.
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

abbrev SetOfRows (p₁ : Focus Z (Sum.elim L.arc E) n h) (B₁ R₁ : N → Matrix J J (𝓞 K))
    (π₀ : N → J → ℕ) (tag paid : β → Gal(K/ℚ) → ℕ → J → Prop)
    (u : J → ℝ) (H : ℝ) :=
  ∀ i, Slips (B₁ i) (R₁ i) u H p₁.b (stations p₁ π₀ i) (marks n tag) (earned n paid H u)

omit [Fintype N] [Nonempty N] [Fintype β] [Fintype D₁] [Fintype α] in
lemma issue [LocallyFiniteOrderBot J] {a₀ a₁ : ℝ}
    (hl : ∀ i, (R₁ i).IsLowerTriangular) (hr : ∀ i, (R₁ i).det ≠ 0)
    (hh : 1 ≤ a₀) (h₀ : 0 ≤ a₁) (hc : ∀ i, Capped a₁ (R₁ i))
    (he : maxCost J a₀ a₁ < 2 * Width.start v)
    (hp : ∀ i j, (π₀ i j).Prime) (hk : ∀ i j, ∃ x, Relation (π₀ i j) (R₁ i) j x)
    (hm : ∀ i y τ k, k < n → ∃ M, PivotBasis (B₁ i) (tag y τ k) (paid y τ k) a₀ M)
    (hu : Antitone u) (ht : ∀ i, u i ≤ H) :
    Nonempty (SetOfRows p₁ B₁ R₁ π₀ tag paid u H) := by
  refine ⟨fun i z => Classical.choice ?_⟩
  rcases z with (⟨y,τ,k⟩|j)
  · obtain ⟨M,hM⟩ := hm i y τ k k.isLt
    obtain ⟨D⟩ := matched hM hh (hl i) (hr i) h₀ (hc i) he τ hu ht
    exact ⟨Voucher.of_marked D (fun _ hz => p₁.good (.inr (i,y)) τ k.isLt hz)⟩
  · obtain ⟨x,hx⟩ := hk i j
    obtain ⟨D⟩ := residue_match (hp i j) hx hu ht
    exact ⟨Voucher.of_residue D⟩

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Unit diagonal normalization for complex Gram elimination.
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
lemma lower_diag (hS : S.PosDef) (i : J) : LDL.lowerInv hS i i = 1 := by
  let _ := Sᵀ.toNormedAddCommGroup hS.transpose
  let _ := Sᵀ.toInnerProductSpace hS.transpose.posSemidef
  have h := congrFun (gramSchmidt_def'' ℂ (Pi.basisFun ℂ J) i) i
  rw [Pi.add_apply,Finset.sum_apply,sum_eq_zero,add_zero] at h
  · exact h.symm.trans (by simp)
  intro j hj
  rw [Pi.smul_apply,smul_eq_mul]
  exact mul_eq_zero_of_right _ (LDL.isLowerTriangular_lowerInv hS (show j < i from mem_Iio.mp hj))

omit [LocallyFiniteOrderBot J] in
lemma product_diag (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular) (i : J) :
    (L*M) i i = L i i*M i i := by
  rw [Matrix.mul_apply,sum_eq_single i]
  · intro j _ hn
    rcases hn.lt_or_gt with h|h
    · rw [hM h,mul_zero]
    rw [hL h,zero_mul]
  simp

lemma lower_det (hS : S.PosDef) : (LDL.lowerInv hS).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (LDL.isLowerTriangular_lowerInv hS)]
  simp [lower_diag]

lemma lower_back (hS : S.PosDef) (i : J) : LDL.lower hS i i = 1 := by
  have h := product_diag (LDL.isLowerTriangular_lower hS)
    (LDL.isLowerTriangular_lowerInv hS) i
  have hu : IsUnit (LDL.lowerInv hS).det := by rw [lower_det]; exact isUnit_one
  rw [lower_diag,mul_one,LDL.lower,Matrix.nonsing_inv_mul _ hu,Matrix.one_apply_eq] at h
  exact h.symm

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Diagonal formula and positive definiteness of the weighted row Gram matrix.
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
def gram (M : Matrix J J ℂ) (u : J → ℝ) :=
  M * diagonal (fun k => (exp (2*u k) : ℂ)) * Mᴴ

omit [LocallyFiniteOrderBot J]
lemma gram_weight (M : Matrix J J ℂ) (u : J → ℝ) (i : J) :
    (M * diagonal (fun k => (u k:ℂ)) * Mᴴ) i i = ↑(∑ k, ‖M i k‖^2 * u k) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

lemma gram_diag (M : Matrix J J ℂ) (u : J → ℝ) (i : J) :
    gram M u i i = ↑(energy M u i) :=
  gram_weight M (fun k => exp (2*u k)) i

lemma gram_left (L M : Matrix J J ℂ) (u : J → ℝ) :
    gram (L*M) u = L * gram M u * Lᴴ := by
  simp only [gram,conjTranspose_mul,Matrix.mul_assoc]

lemma gram_pos (hm : IsUnit M) : (gram M u).PosDef :=
  (PosDef.diagonal (fun _ => Complex.zero_lt_real.mpr (exp_pos _))).mul_mul_conjTranspose_same
    (vecMul_injective_iff_isUnit.mpr hm)

lemma gram_product (M : Matrix J J ℂ) (u : J → ℝ) :
    (gram M u).det = ↑(‖M.det‖^2 * exp (2*∑ j, u j)) := by
  rw [gram,det_mul,det_mul,det_conjTranspose,Complex.star_def,det_diagonal,mul_right_comm,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Finset.mul_sum,exp_sum,
    Complex.ofReal_prod]

lemma diag_energy {d : J → ℂ} (hd : gram M u = diagonal d) :
    diagonal d = diagonal (fun i => (energy M u i:ℂ)) := by
  apply congrArg diagonal
  funext i
  rw [← gram_diag,hd,diagonal_apply_eq]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Exact determinant product and minimal row energy for triangular elimination.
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
structure Best (M : Matrix J J ℂ) (u : J → ℝ) (L : Matrix J J ℂ) : Prop where
  lower : L.IsLowerTriangular
  diag (i : J) : L i i = 1
  small (D : Matrix J J ℂ) (hl : D.IsLowerTriangular) (i : J) (hi : D i i = 1) :
    energy (L*M) u i ≤ energy (D*M) u i
  product : (∏ i, energy (L*M) u i) = ‖M.det‖^2*exp (2*∑ i, u i)

omit [LocallyFiniteOrderBot J] in
lemma gram_min (ha : gram M u = diagonal fun i => (energy M u i:ℂ)) (hi : L i i = 1) :
    energy M u i ≤ energy (L*M) u i := by
  have he := gram_diag (L*M) u i
  rw [gram_left,ha,gram_weight,Complex.ofReal_inj] at he
  rw [← he]
  simpa [hi] using (single_le_sum
    (f:=fun j => ‖L i j‖^2 * energy M u j)
    (fun j _ => mul_nonneg (sq_nonneg _) (energy_nonneg _ _)) (mem_univ i))

lemma choose_best (hm : IsUnit M) (u : J → ℝ) : ∃ L, Best M u L := by
  have hS := gram_pos (u:=u) hm
  let L := LDL.lowerInv hS
  let N := LDL.lower hS
  have hdet : L.det = 1 := lower_det hS
  have hb : N*L = 1 := Matrix.nonsing_inv_mul L (by rw [hdet]; exact isUnit_one)
  have hg : gram (L*M) u = diagonal (LDL.diagEntries hS) :=
    (gram_left L M u).trans (LDL.diag_eq_lowerInv_conj hS).symm
  have hd := hg.trans (diag_energy hg)
  refine ⟨L,LDL.isLowerTriangular_lowerInv hS,lower_diag hS,?_,?_⟩
  · intro D hD i hi
    have he : (D*N) i i = 1 := by
      rw [product_diag hD (LDL.isLowerTriangular_lower hS),hi,lower_back,one_mul]
    have hu := gram_min hd he
    rw [Matrix.mul_assoc,← Matrix.mul_assoc N,hb,one_mul] at hu
    exact hu
  have ht := congrArg Matrix.det hd
  rw [gram_product,det_diagonal,← Complex.ofReal_prod,Complex.ofReal_inj,det_mul,hdet,one_mul] at ht
  exact ht.symm

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Logarithmic normalization of the exact weighted residual lengths.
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
omit [LocallyFiniteOrderBot J]
namespace Best
variable (hL : Best M u L)

def level (M : Matrix J J ℂ) (u : J → ℝ) (L : Matrix J J ℂ) (i : J) :=
  log (energy (L*M) u i) / 2

include hL
lemma raw (i : J) : energy (L*M) u i ≤ energy M u i := by
  simpa using hL.small 1 (fun i j h => Matrix.one_apply_ne (show i ≠ j from
    (show i < j from h).ne)) i (Matrix.one_apply_eq i)

variable (hm : IsUnit M)
include hm
lemma pos (i : J) : 0 < energy (L*M) u i := by
  have hn : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hm).ne_zero
  have hp : 0 < ∏ j, energy (L*M) u j := by rw [hL.product]; positivity
  exact lt_of_le_of_ne (energy_nonneg _ _)
    ((prod_ne_zero_iff.mp hp.ne' i (mem_univ i)).symm)

lemma normalized (i : J) : exp (2*level M u L i) = energy (L*M) u i := by
  rw [level,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log (hL.pos hm i)]

lemma total : ∑ i, level M u L i = log ‖M.det‖ + ∑ i, u i := by
  have hn : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hm).ne_zero
  simp only [level,← sum_div,← Real.log_prod (fun i _ => (hL.pos hm i).ne'),hL.product,
    log_mul (by positivity : ‖M.det‖^2 ≠ 0) (exp_pos _).ne',log_pow,log_exp,Nat.cast_ofNat]
  ring

lemma le {D : Matrix J J ℂ} (hl : D.IsLowerTriangular) (hi : D i i = 1)
    (hh : energy (D*M) u i ≤ exp (2*t)) : level M u L i ≤ t :=
  le_of_mul_le_mul_left (exp_le_exp.mp (by
    rw [hL.normalized hm]
    exact (hL.small D hl i hi).trans hh)) (by norm_num : (0:ℝ) < 2)
end Best

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
The determinant term vanishes on integral unimodular changes of basis.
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

def atPlace (σ : K →+* ℂ) (B : Matrix J J (𝓞 K)) : Matrix J J ℂ :=
  B.map (fun x => σ x)

omit [LocallyFiniteOrderBot J]
omit [NumberField K] in
lemma at_unit (hb : IsUnit B) (σ : K →+* ℂ) : IsUnit (atPlace σ B) :=
  hb.map (σ.comp (algebraMap (𝓞 K) K)).mapMatrix

lemma unit_product {x : 𝓞 K} (hx : IsUnit x) :
    ∏ σ : K →+* ℂ, ‖σ x‖ = 1 := by
  calc
    _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings,norm_prod]
      exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun _ => rfl)
    _ = 1 := by
      rw [← Algebra.coe_norm_int,map_intCast]
      rcases Int.isUnit_iff.mp (hx.map (Algebra.norm ℤ)) with h|h <;> simp [h]

lemma det_arch (hb : IsUnit B) :
    ∑ σ : K →+* ℂ, log ‖(atPlace σ B).det‖ = 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hb
  have he (σ : K →+* ℂ) : (atPlace σ B).det = σ B.det :=
    ((σ.comp (algebraMap (𝓞 K) K)).map_det B).symm
  have hn : ∀ σ : K →+* ℂ, ‖σ B.det‖ ≠ 0 :=
    fun σ => norm_ne_zero_iff.mpr (hu.map (σ.comp (algebraMap (𝓞 K) K))).ne_zero
  simp only [he,← log_prod (fun i _ => hn i),unit_product hu,log_one]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Conjugating a weighted elimination preserves optimality and residual lengths.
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

def reflect (L : Matrix J J ℂ) := L.map (starRingEnd ℂ)

omit [LocallyFiniteOrderBot J]
omit [LinearOrder J] [Fintype J] in
lemma reflect_twice (L : Matrix J J ℂ) : reflect (reflect L) = L := by
  ext; simp [reflect]

omit [LinearOrder J] in
lemma reflect_mul (L M : Matrix J J ℂ) : reflect (L*M) = reflect L * reflect M :=
  map_mul (starRingEnd ℂ).mapMatrix L M

omit [Fintype J] in
lemma reflect_lower (hl : L.IsLowerTriangular) : (reflect L).IsLowerTriangular := by
  intro i j h
  simp [reflect,hl h]

omit [LinearOrder J] in
lemma reflect_energy (L : Matrix J J ℂ) (i : J) : energy (reflect L) u i = energy L u i := by
  simp [energy,reflect]

lemma Best.reflect (h : Best M u L) : Best (Reduction.reflect M) u (Reduction.reflect L) where
  lower := reflect_lower h.lower
  diag i := by simp [Reduction.reflect,h.diag]
  small D hl i hi := by
    have he := h.small _ (reflect_lower hl) i (by simp [Reduction.reflect,hi])
    rw [← reflect_mul,reflect_energy]
    rw [← reflect_energy (D * Reduction.reflect M) i]
    rw [reflect_mul,reflect_twice]
    exact he
  product := by
    have he : (Reduction.reflect M).det = conj M.det := ((starRingEnd ℂ).map_det M).symm
    simp only [← reflect_mul,reflect_energy,he,Complex.norm_conj,h.product]

open ComplexEmbedding
omit [LinearOrder J] [Fintype J] [NumberField K] in
lemma image_conj (σ : K →+* ℂ) : reflect (atPlace σ B) = atPlace (conjugate σ) B := rfl

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Coherent choices of conjugate triangular factors on the archimedean embeddings.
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

open ComplexEmbedding
lemma pick [IsTotallyComplex K] (hb : IsUnit B) (u : J → ℝ) :
    ∃ F : (K →+* ℂ) → Matrix J J ℂ, (∀ σ, Best (atPlace σ B) u (F σ)) ∧
      ∀ σ, F (conjugate σ) = reflect (F σ) := by
  choose F hf using fun σ => choose_best (at_unit hb σ) u
  let g := Fintype.equivFin (K →+* ℂ)
  let H := fun σ => if g σ < g (conjugate σ) then F σ else reflect (F (conjugate σ))
  refine ⟨H,fun σ => ?_,fun σ => ?_⟩
  · unfold H
    split
    · exact hf σ
    have he := (hf (conjugate σ)).reflect
    rw [image_conj,involutive_conjugate K σ] at he
    exact he
  have hn : g (conjugate σ) ≠ g σ := fun he =>
    IsTotallyComplex.complexEmbedding_not_isReal σ (isReal_iff.mpr (g.injective he))
  unfold H
  rw [involutive_conjugate K σ]
  rcases hn.lt_or_gt with h|h
  · rw [ite_eq_left h,ite_eq_right h.asymm,reflect_twice]
  rw [ite_eq_right h.asymm,ite_eq_left h]

def levelSum (J : Type) [Fintype J] [LinearOrder J] (i : J) :=
  (univ.filter (· < i)).card

omit [LocallyFiniteOrderBot J] in
lemma level_order : StrictMono (levelSum J) := by
  intro i j hij
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans hij⟩,?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,hij⟩))).2

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Normalized archimedean bases with an arbitrary order of the rows.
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
structure Normal (X : Tensor.RowData K J) : Prop extends X.Valid where
  exact_length (σ : K →+* ℂ) (j : J) :
    energy (X.lo σ * atPlace σ X.mat) X.size j = exp (2*X.len σ j)
  least (σ : K →+* ℂ) (D : Matrix J J ℂ)
      (hl : ∀ i j, X.rank i < X.rank j → D i j = 0) (i : J) (hi : D i i = 1) :
    exp (2*X.len σ i) ≤ energy (D * atPlace σ X.mat) X.size i
  total : ∑ j, ∑ σ, X.len σ j = ∑ j, finrank ℚ K * X.size j
  reality (σ : K →+* ℂ) : X.lo (conjugate σ) = reflect (X.lo σ)

lemma Normal.raw (hX : Normal X) (σ : K →+* ℂ) (i : J) :
    exp (2*X.len σ i) ≤ energy (atPlace σ X.mat) X.size i := by
  simpa using hX.least σ 1 (fun _ _ h => Matrix.one_apply_ne (ne_of_apply_ne X.rank h.ne))
    i (Matrix.one_apply_eq _)

section
variable {A : Type} [Fintype A] [LinearOrder A] [LocallyFiniteOrderBot A]
    {M : Matrix A A (𝓞 K)} {r₀ : A → ℕ} {z : A → ℝ}

lemma sys [IsTotallyComplex K] (hm : IsUnit M) (hr : StrictMono r₀)
    (hz : Antitone z) (s : A → ℝ) :
    ∃ Y : Tensor.RowData K A, Normal Y ∧ Y.mat = M ∧ Y.size = s ∧ Y.depth = z ∧ Y.rank = r₀ := by
  obtain ⟨F,hf,hc⟩ := pick hm s
  let L := fun σ => Best.level (atPlace σ M) s (F σ)
  have he (σ i) := (hf σ).normalized (at_unit hm σ) i
  refine ⟨⟨M,z,r₀,s,L,F⟩,⟨⟨hm,fun σ => (hf σ).diag,?_,fun σ i => (he σ i).symm.le⟩,
    fun σ i => (he σ i).symm,?_,?_,hc⟩,rfl,rfl,rfl,rfl⟩
  · intro σ i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact (hij ((hf σ).lower h)).elim
    · exact .inl h
    exact .inr ⟨hr h,hz h.le⟩
  · intro σ D hl i hi
    exact (he σ i).trans_le ((hf σ).small D (fun i j h => hl i j (hr h)) i hi)
  rw [sum_comm]
  simp only [L,fun σ => (hf σ).total (at_unit hm σ),sum_add_distrib,det_arch hm,
    zero_add,sum_const,card_univ,nsmul_eq_mul,Embeddings.card,Finset.mul_sum]
end

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Integral matrices have a normalized system in any injectively ranked order.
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
lemma obtain_system [IsTotallyComplex K] (hb : IsUnit B) (hr : Function.Injective r)
    (hz : ∀ i j, r i ≤ r j → w j ≤ w i) (u : J → ℝ) :
    ∃ Y : Tensor.RowData K J, Normal Y ∧ Y.mat = B ∧ Y.size = u ∧ Y.depth = w ∧ Y.rank = r := by
  let eq := ‹DecidableEq J›
  let h := LinearOrder.lift' r hr
  have he : eq = h.toDecidableEq := Subsingleton.elim _ _
  have hd : Antitone w := fun {i j} hij => hz i j hij
  have hr' : StrictMono r := fun _ _ hij => hij
  let _ : LocallyFiniteOrderBot J := {
    finsetIio := fun a => univ.filter (· < a)
    finsetIic := fun a => univ.filter (· ≤ a)
    finset_mem_Iic := by simp
    finset_mem_Iio := by simp }
  unfold eq at he
  rw [he] at hb
  have h₁ := sys hb hr' hd u
  rw [← he] at h₁
  exact h₁

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform upper bounds from row energy and lower bounds from total determinant length.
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
def ceiling (K J : Type) [Field K] [NumberField K] [Fintype J] (d : ℝ) :=
  (Fintype.card J * (finrank ℚ K : ℝ) + 1) * (Fintype.card J + 3*d)

omit [DecidableEq J] in
lemma raw_upper {M : Matrix J J ℂ} (he : energy M u i ≤ exp (2*t)) (j : J) :
    ‖M i j‖ * exp (u j) ≤ exp t := by
  have hl := (single_le_sum (f:=fun k => ‖M i k‖^2*exp (2*u k))
    (fun k _ => mul_nonneg (sq_nonneg _) (exp_pos _).le) (mem_univ j)).trans he
  rw [two_mul,two_mul,exp_add,exp_add,← sq,← sq,← mul_pow] at hl
  exact le_of_sq_le_sq hl (exp_pos _).le

omit [DecidableEq J] in
lemma cap_energy {M : Matrix J J ℂ} (hh : ∀ j, ‖M i j‖ ≤ exp d) (hu : ∀ j, u j ≤ t) :
    energy M u i ≤ exp (2*(Fintype.card J + d + t)) := by
  have hp : (Fintype.card J:ℝ) ≤ exp (2*Fintype.card J) := by
    linarith only [add_one_le_exp (2*(Fintype.card J:ℝ)),Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]
  refine (sum_le_sum (s:=univ) (fun j _ => mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) (hh j) 2)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu j) (by norm_num : (0:ℝ) ≤ 2)))
    (exp_pos _).le (sq_nonneg _))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_
  rw [sq,← exp_add,← exp_add,← exp_add]
  congr 1; ring

lemma lower_by_total {A : Type} [Fintype A] (f : A → ℝ) (h : ∀ x, f x ≤ t)
    (he : -(Fintype.card A*d) ≤ ∑ x, f x) (x : A) :
    t - Fintype.card A*(t+d) ≤ f x := by
  have hh := single_le_sum (f:=fun i => t-f i) (fun i _ => sub_nonneg.mpr (h i)) (mem_univ x)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
  linarith only [hh,he]

lemma Normal.length (hx : Normal X) (hd : 0 ≤ d)
    (hb : Capped d X.mat) (hu : ∀ j, |X.size j| ≤ d) (σ) (i : J) :
    |X.len σ i| ≤ ceiling K J d := by
  have hl (p : J × (K →+* ℂ)) : X.len p.2 p.1 ≤ Fintype.card J + d+d :=
    le_of_mul_le_mul_left (exp_le_exp.mp ((hx.raw p.2 p.1).trans
      (cap_energy (fun j => hb p.1 j p.2) (fun j => (abs_le.mp (hu j)).2)))) (by norm_num : (0:ℝ)<2)
  have ht : -(Fintype.card (J × (K →+* ℂ)) * d) ≤
      ∑ p : J × (K →+* ℂ), X.len p.2 p.1 := by
    rw [Fintype.sum_prod_type,hx.total,Fintype.card_prod,Nat.cast_mul,Embeddings.card]
    refine le_trans ?_ (sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left
      (abs_le.mp (hu j)).1 (Nat.cast_nonneg _))
    rw [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring)
  have he := lower_by_total _ hl ht (i,σ)
  rw [Fintype.card_prod,Nat.cast_mul,Embeddings.card] at he
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card J)
  have hp : 0 ≤ Fintype.card J * (finrank ℚ K : ℝ) * (Fintype.card J+3*d) := by positivity
  unfold ceiling
  rw [abs_le]
  constructor <;> linarith only [he,hd,hp,hn,hl (i,σ)]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
The determinant at any one embedding is bounded below by the unit product.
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

omit [LinearOrder J] in
lemma entry_mul (hl : ∀ k, ‖L i k‖ ≤ exp t) (hm : ∀ k, ‖M k j‖ ≤ exp d) :
    ‖(L*M) i j‖ ≤ exp (Fintype.card J+(t+d)) := by
  rw [Matrix.mul_apply,exp_add]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => exp (t+d)) fun k _ => ?_).trans ?_)
  · rw [norm_mul,exp_add]
    exact mul_le_mul (hl k) (hm k) (norm_nonneg _) (exp_pos _).le
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    (exp_pos _).le

lemma lower_arch (hb : IsUnit B) (hs : Capped d B) (σ : K →+* ℂ) :
    exp (detScale J d - finrank ℚ K * (detScale J d + 0)) ≤ ‖σ B.det‖ := by
  have hn (τ : K →+* ℂ) : 0 < ‖(atPlace τ B).det‖ :=
    norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (at_unit hb τ)).ne_zero
  have he (τ : K →+* ℂ) : (atPlace τ B).det = τ B.det :=
    ((τ.comp (algebraMap (𝓞 K) K)).map_det B).symm
  have hu (τ : K →+* ℂ) : log ‖(atPlace τ B).det‖ ≤ detScale J d :=
    (log_le_iff_le_exp (hn τ)).mpr (by rw [he]; exact hs.det τ)
  rw [← he,← le_log_iff_exp_le (hn σ),← Embeddings.card K ℂ]
  exact lower_by_total _ hu (by rw [det_arch hb]; simp) σ

omit [NumberField K] in
lemma entry_cancel (B : Matrix J J (𝓞 K)) (σ : K →+* ℂ) (L : Matrix J J ℂ) :
    (L * atPlace σ B) * atPlace σ B.adjugate = σ B.det • L := by
  let ρ := σ.comp (algebraMap (𝓞 K) K)
  rw [Matrix.mul_assoc]
  change L * (ρ.mapMatrix B * ρ.mapMatrix B.adjugate) = ρ B.det • L
  rw [← map_mul,mul_adjugate]
  have he : ρ.mapMatrix (B.det • (1:Matrix J J (𝓞 K))) = ρ B.det • (1:Matrix J J ℂ) := by
    ext; simp [RingHom.mapMatrix_apply,Matrix.one_apply,apply_ite ρ]
  rw [he,Matrix.mul_smul,mul_one]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Bounding the triangular coefficients by the adjugate, uniformly across embeddings.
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

def loBound (K J : Type) [Field K] [NumberField K] [Fintype J] (d : ℝ) :=
  Fintype.card J + ceiling K J d + d + finrank ℚ K * detScale J d

lemma Normal.bound_lo (hx : Normal X) (hd : 0 ≤ d)
    (hb : Capped d X.mat) (hu : ∀ j, |X.size j| ≤ d) (σ : K →+* ℂ) (i j : J) :
    ‖X.lo σ i j‖ ≤ exp (loBound K J d) := by
  have hm (k) : ‖(X.lo σ * atPlace σ X.mat) i k‖ ≤ exp (ceiling K J d+d) := by
    have he := raw_upper (hx.exact_length σ i).le k
    apply le_of_mul_le_mul_right _ (exp_pos (X.size k))
    rw [← exp_add]
    exact he.trans (exp_le_exp.mpr (by
      linarith only [(abs_le.mp (hx.length hd hb hu σ i)).2,(abs_le.mp (hu k)).1]))
  have hg : ∀ k, ‖atPlace σ X.mat.adjugate k j‖ ≤ exp (detScale J d) :=
    fun k => hb.adj hd k j σ
  have hl := entry_mul hm hg
  rw [entry_cancel,Matrix.smul_apply,smul_eq_mul,norm_mul] at hl
  have ht := lower_arch hx.unit hb σ
  apply le_of_mul_le_mul_left _ (exp_pos (detScale J d - finrank ℚ K * (detScale J d + 0)))
  refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (hl.trans_eq ?_)
  rw [← exp_add,loBound]; congr 1; ring

def Tidy (X : Tensor.RowData K J) (d : ℝ) :=
  Normal X ∧ Capped d X.mat ∧ ∀ i, |X.size i| ≤ d

def Tracks (X : Tensor.RowData K J) (π₀ : J → ℕ) (R : Matrix J J (𝓞 K)) (t : ℝ) :=
  ∀ i j (σ : K →+* ℂ), ‖σ (R i j:K) - (π₀ i : ℂ)*X.lo σ i j‖ ≤ exp t

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Approximating all complex triangular multipliers with prescribed prime diagonal.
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

def Accurate (K : Type) [Field K] [NumberField K] (d : ℝ) :=
  ∀ v : (K →+* ℂ) → ℂ, (∀ σ, v (star σ) = conj (v σ)) →
    ∃ x : 𝓞 K, ∀ σ : K →+* ℂ, ‖σ x - v σ‖ + finrank ℚ K ≤ exp d

lemma accurate (K : Type) [Field K] [NumberField K] : ∃ d : ℝ, 1 ≤ d ∧ Accurate K d := by
  obtain ⟨c,h⟩ := ArchApprox.rounding (K:=K)
  refine ⟨max (c+finrank ℚ K) 1,le_max_right ..,fun v hv => ?_⟩
  obtain ⟨x,hx⟩ := h v hv
  exact ⟨x,fun σ => (add_le_add_left (hx σ) _).trans ((le_max_left _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))⟩

lemma approximation (hx : Normal X) (hr : StrictMono X.rank) (ha : Accurate K d)
    (π₀ : J → ℕ) :
    ∃ A₀ : Matrix J J (𝓞 K), A₀.IsLowerTriangular ∧ (∀ i, A₀ i i = (π₀ i:𝓞 K)) ∧
      ∀ i j (σ : K →+* ℂ), ‖σ (A₀ i j:K) - (π₀ i : ℂ)*X.lo σ i j‖ + finrank ℚ K ≤ exp d := by
  have hz : (finrank ℚ K:ℝ) ≤ exp d := by
    obtain ⟨x,hx⟩ := ha 0 (by simp)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hx Classical.ofNonempty)
  have hv (i j : J) (σ : K →+* ℂ) :
      (π₀ i : ℂ) * X.lo (star σ) i j = conj ((π₀ i : ℂ)*X.lo σ i j) := by
    change _ * X.lo (ComplexEmbedding.conjugate σ) i j = _
    simp [hx.reality,reflect]
  choose a ha' using fun i j => ha (fun σ => (π₀ i : ℂ)*X.lo σ i j) (hv i j)
  refine ⟨Matrix.of (fun i j => if i < j then 0 else if i = j then (π₀ i:𝓞 K) else a i j),
    fun i j h => by simp [show i < j from h],fun i => by simp,fun i j σ => ?_⟩
  rcases lt_trichotomy i j with h|rfl|h
  · have he : X.lo σ i j = 0 := by
      by_contra hh
      rcases hx.tri σ i j hh with h'|⟨h',_⟩
      · exact h.ne h'
      exact (hr h).asymm h'
    simpa [h,he] using hz
  · simpa [hx.diag] using hz
  simpa [h.asymm,h.ne'] using ha' i j σ

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Quadratic control of row energy under small perturbations.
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
lemma young (a b : ℂ) (d : ℝ) : ‖a+b‖^2 ≤
    (1+exp (-d))*‖a‖^2 + (1+exp d)*‖b‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
  apply le_of_mul_le_mul_left _ (exp_pos d)
  rw [exp_neg]
  field_simp
  nlinarith only [sq_nonneg (‖a‖-exp d*‖b‖)]

omit [DecidableEq J] in
lemma young_energy (L M : Matrix J J ℂ) (d : ℝ) :
    energy (L+M) u i ≤ (1+exp (-d))*energy L u i + (1+exp d)*energy M u i := by
  simp only [energy,mul_sum,← sum_add_distrib,Matrix.add_apply]
  refine sum_le_sum (fun j _ => ?_)
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (young ..) (exp_pos _).le

lemma cover_error (hd : 0 ≤ d) (ht : 0 ≤ t) (hh : t+d ≤ h) :
    (1+exp (-d))*exp (2*h) + (1+exp d)*exp (2*t) + 1 ≤ exp (2*(h+2*exp (-d))) := by
  have h₁ : 1 ≤ exp d := one_le_exp hd
  have h₂ : 1 ≤ exp (2*t) := one_le_exp (by positivity)
  have h₃ : exp d * exp (2*t) ≤ exp (-d) * exp (2*h) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hh]
  rw [mul_add,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  nlinarith only [h₃,h₂,mul_le_mul_of_nonneg_right h₁ (exp_pos (2*t)).le]

omit [DecidableEq J] in
lemma perturbed {L M : Matrix J J ℂ} (hl : energy L u i = exp (2*h))
    (hm : energy M u i ≤ exp (2*t)) (hd : 0 ≤ d) (ht : 0 ≤ t) (hh : t+d ≤ h) :
    energy (L+M) u i + 1 ≤ exp (2*(h+2*exp (-d))) := by
  have h₁ := young_energy (i:=i) (u:=u) L M d
  rw [hl] at h₁
  exact (add_le_add_left (h₁.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) _)) _).trans (cover_error hd ht hh)

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
A prime-weighted residual absorbs both the rounding error and an extra unit column.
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

def margin (K J : Type) [Field K] [NumberField K] [Fintype J] (d : ℝ) :=
  Fintype.card J + (Fintype.card J+(d+d)) + d + d + ceiling K J d

omit [LinearOrder J] in
lemma scale_energy (M : Matrix J J ℂ) (k : ℕ) (hk : 0 < k)
    (he : energy M u i = exp (2*h)) :
    energy ((k:ℂ) • M) u i = exp (2*(h + log k)) := by
  have ht : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [mul_add,exp_add,← he,two_mul (log _),exp_add,exp_log ht]
  simp only [energy,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_natCast,mul_pow,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma Tracks.energy (hx : Tidy X d) (hd : 0 ≤ d) (ht : Tracks X π₀ R d)
    (hp : 0 < π₀ i) (hπ : margin K J d ≤ log (π₀ i)) (σ : K →+* ℂ) :
    Tensor.energy (atPlace σ R * atPlace σ X.mat) X.size i + 1 ≤
      exp (2*(X.len σ i + log (π₀ i) + 2*exp (-d))) := by
  let L := (π₀ i:ℂ) • X.lo σ
  let E := atPlace σ R - L
  have hh : atPlace σ R = L + E := by unfold E; abel
  have he (k) : ‖E i k‖ ≤ exp d := ht i k σ
  have hb (j) : ‖(E * atPlace σ X.mat) i j‖ ≤ exp (Fintype.card J+(d+d)) :=
    entry_mul he (fun k => hx.2.1 k j σ)
  rw [hh,add_mul]
  refine perturbed ?_ (cap_energy hb (fun j => le_trans (le_abs_self _) (hx.2.2 j))) hd ?_ ?_
  · unfold L
    rw [Matrix.smul_mul]
    exact scale_energy _ _ hp (hx.1.exact_length σ i)
  · positivity
  unfold margin at hπ
  linarith only [hπ,(abs_le.mp (hx.1.length hd hx.2.1 hx.2.2 σ i)).1]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Rank any finite family in nonincreasing order of depth.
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
omit [DecidableEq J] in
lemma rank_depth (w : J → ℝ) :
    ∃ r : J → ℕ, Function.Injective r ∧ ∀ i j, r i ≤ r j → w j ≤ w i := by
  let f := fun i => toLex (OrderDual.toDual (w i), Fintype.equivFin J i)
  have hf : Function.Injective f := fun i j h =>
    (Fintype.equivFin J).injective (congrArg (fun x => (ofLex x).2) h)
  let _ := LinearOrder.lift' f hf
  refine ⟨levelSum J,level_order.injective,fun i j h => ?_⟩
  have he : f i ≤ f j := (level_order (J:=J)).le_iff_le.mp h
  rcases Prod.Lex.le_iff.mp he with h'|⟨h',_⟩
  · exact (show w j < w i from h').le
  exact (show w i = w j from OrderDual.toDual.injective h').symm.le

lemma depth_system [IsTotallyComplex K] (hb : IsUnit B) (w u : J → ℝ) :
    ∃ Y : Tensor.RowData K J, Normal Y ∧ Y.mat = B ∧ Y.size = u ∧ Y.depth = w := by
  obtain ⟨r,hr,hh⟩ := rank_depth w
  obtain ⟨Y,hY,hm,hs,hd,_⟩ := obtain_system hb hr hh u
  exact ⟨Y,hY,hm,hs,hd⟩

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Energy and height of a reverse row including its extra identity entry.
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

omit [NumberField K] in
lemma reverse_energy (σ : K →+* ℂ) (B R : Matrix J J (𝓞 K)) (i : J) :
    energy (atPlace σ (backwardsMat B R)) (Sum.elim u 0) (.inr i) =
      energy (atPlace σ R * atPlace σ B) u i + 1 := by
  have he (j) : σ ((R*B) i j:K) = (atPlace σ R * atPlace σ B) i j := by
    exact congrArg (fun M : Matrix J J ℂ => M i j)
      (map_mul (σ.comp (algebraMap (𝓞 K) K)).mapMatrix R B)
  rw [energy,Fintype.sum_sum_type]
  simp [atPlace,backwardsMat,energy,Matrix.one_apply,he,apply_ite]

omit [NumberField K] in
lemma reverse_cap (hb : Capped d B) (hr : Capped t R) (hh : 0 ≤ h)
    (hh' : Fintype.card J + (t+d) ≤ h) :
    Capped h (backwardsMat B R) := by
  have hi (i j : J) (σ : K →+* ℂ) :
      ‖σ ((1 : Matrix J J (𝓞 K)) i j:K)‖ ≤ exp h := by
    rw [Matrix.one_apply]; split
    · simpa using one_le_exp hh
    simp [(exp_pos h).le]
  rintro (i|i) (j|j) σ
  · exact hi i j σ
  · simp [backwardsMat,(exp_pos h).le]
  · exact ((hr.mul hb).mono hh') i j σ
  exact hi i j σ

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Normalized reverse system and aggregate error over all complex embeddings.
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

open Bridge
def raised (J : Type) [Fintype J] (d t : ℝ) :=
  max d (Fintype.card J + (t+d))

def allowance (K : Type) [Field K] [NumberField K] (d : ℝ) :=
  finrank ℚ K * (2 * exp (-d))

structure Reversal (X : Tensor.RowData K J) (π₀ : J → ℕ) (R : Matrix J J (𝓞 K))
    (Y : Tensor.RowData K (J ⊕ J)) (d t h : ℝ) : Prop where
  tidy : Normal Y ∧ Capped (raised J d t) Y.mat ∧ ∀ i, |Y.size i| ≤ raised J d t
  mat : Y.mat = backwardsMat X.mat R
  size : Y.size = Sum.elim X.size 0
  depth : Y.depth = downPair h X.depth
  len (i : J) : ∑ σ, Y.len σ (.inr i) ≤
    (∑ σ, X.len σ i) + finrank ℚ K * log (π₀ i) + allowance K d

lemma reverse [IsTotallyComplex K] (hx : Tidy X d) (hd : 0 ≤ d) (ht : Tracks X π₀ R d)
    (hp : ∀ i, 0 < π₀ i) (hπ : ∀ i, margin K J d ≤ log (π₀ i))
    (hc : Capped t R) (h : ℝ) : ∃ Y, Reversal X π₀ R Y d t h := by
  obtain ⟨Y,hy,hm,hs,hw⟩ := depth_system (second_unit (B:=X.mat) (R₀:=R))
    (downPair h X.depth) (Sum.elim X.size 0)
  have hd' : d ≤ raised J d t := le_max_left .. 
  refine ⟨Y,⟨⟨hy,(by rw [hm]; exact reverse_cap hx.2.1 hc (hd.trans hd') (le_max_right ..)),?_⟩,
    hm,hs,hw,fun i => ?_⟩⟩
  · rw [hs]
    rintro (j|j)
    · exact (hx.2.2 j).trans hd'
    simpa using hd.trans hd'
  have hh (σ) : Y.len σ (.inr i) ≤ X.len σ i + log (π₀ i) + 2 * exp (-d) := by
    have hh := hy.raw σ (.inr i)
    rw [hm,hs,reverse_energy] at hh
    exact le_of_mul_le_mul_left (exp_le_exp.mp
      (hh.trans (ht.energy hx hd (hp i) (hπ i) σ))) (by norm_num : (0:ℝ)<2)
  refine (sum_le_sum (s:=univ) (fun σ _ => hh σ)).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Embeddings.card]
  simp [allowance]

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
Run fraction-free elimination in the reverse order to expose the paid rows.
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

omit [NumberField K]

def pivotLimit (J : Type) [Fintype J] (d : ℝ) :=
  (1 + detScale J d) * 3^(Fintype.card J * Fintype.card J)

lemma end_pivots (hb : IsUnit B) (hd : 0 ≤ d) (hc : Capped d B)
    (S : J → Prop) :
    ∃ (A : Matrix J J (𝓞 K)) (e : Equiv.Perm J),
      Capped (pivotLimit J d) A ∧ ∀ i, (A i i ≠ 0 ∧ ∀ k, i < k → A i k = 0) ∧
      (S (e i) → Marked B S (A i)) := by
  let w : J → ℝ := fun i => if S i then 1 else 0
  let Q : ℝ → (J → 𝓞 K) → Prop := fun t x => 0 < t → Marked B S x
  have hQ : Closed Q := by
    constructor
    intro s t x y hst hx hy r z h
    exact ((hx h).smul r).add ((hy (h.trans_le hst)).smul z)
  have hw (i) : Q (w i) (B.adjugate i) := by
    intro hi j hj
    have h : i = j := by
      by_contra hn
      change (B.adjugate * B) i j ≠ 0 at hj
      exact hj (by rw [Matrix.adjugate_mul,Matrix.smul_apply,Matrix.one_apply_ne hn,smul_zero])
    subst j
    by_contra hh
    simp [w,hh] at hi
  have hdet : B.adjugate.det ≠ 0 := by
    rw [Matrix.det_adjugate]
    exact pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).mp hb).ne_zero
  have hd' : 1 ≤ 1 + detScale J d := le_add_of_nonneg_right (by unfold detScale; positivity)
  obtain ⟨A,e,ha,he⟩ := @bounded_elimination K _ Jᵒᵈ _ (inferInstanceAs (LinearOrder Jᵒᵈ)) B.adjugate w _ Q hQ hd'
    ((hc.adj hd).mono (le_add_of_nonneg_left zero_le_one)) (by exact hdet) hw
  refine ⟨A,e,ha,fun i => ⟨(he i).1,fun hi => (he i).2 ?_⟩⟩
  unfold w; split
  · exact zero_lt_one
  next h => exact (h hi).elim

end OrderTriple.Reduction
end

/-
SPDX-License-Identifier: Apache-2.0
The paid set is a permutation of the active set, with a bounded pivot basis.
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

omit [NumberField K]
lemma pivot_pos (J : Type) [Fintype J] (hd : 0 ≤ d) : 1 ≤ pivotLimit J d := by
  unfold pivotLimit
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by unfold detScale; positivity))
    (one_le_pow₀ (by norm_num))

lemma shadow (hb : IsUnit B) (hd : 0 ≤ d) (hc : Capped d B) (S : J → Prop) :
    ∃ (e : Equiv.Perm J) (A : Matrix J J (𝓞 K)), PivotBasis B S (S ∘ e) (pivotLimit J d) A := by
  obtain ⟨A,e,ha,he⟩ := end_pivots hb hd hc S
  let V : Matrix J J (𝓞 K) := Matrix.of fun i => if S (e i) then A i else Pi.single i 1
  have yes (i) (hi : S (e i)) : V i = A i := ite_eq_left hi
  have no (i) (hi : ¬S (e i)) : V i = Pi.single i 1 := ite_eq_right hi
  refine ⟨e,V,fun i j hij => ?_,fun i => ?_,fun i j σ => ?_,fun i hi => ?_,no⟩
  · have h : i < j := hij
    by_cases hi : S (e i)
    · rw [yes i hi]; exact (he i).1.2 j h
    rw [no i hi]; exact Pi.single_eq_of_ne h.ne' _
  · by_cases hi : S (e i)
    · rw [yes i hi]; exact (he i).1.1
    simp [no i hi]
  · by_cases hi : S (e i)
    · rw [yes i hi]; exact ha i j σ
    rw [no i hi]
    by_cases h : j = i
    · subst j; simpa using one_le_exp (zero_le_one.trans (pivot_pos J hd))
    simp [Pi.single_eq_of_ne h,(exp_pos _).le]
  rw [yes i hi]; exact (he i).2 hi

end OrderTriple.Reduction
end
