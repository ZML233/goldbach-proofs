import Conjectures.Erdos.Oai14OrderTriple.Calibration2
import Conjectures.Erdos.Oai14OrderTriple.Selection

/-
SPDX-License-Identifier: Apache-2.0
Preservation of the local evidence, residual and mean predictions through one level.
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

lemma Office.penalty_add (O : Office K S q I) (l k : ℕ) :
    O.penalty (l+k) = O.penalty l + O.penalty k := by
  simp only [penalty,Nat.cast_add]; ring

omit [DecidableEq J] in
lemma paired_average [Nonempty A] (hx : (𝔼 j, X.score j) = 𝔼 j, O.penalty (X.count j))
    (ha : a.equalMean O δ) :
    (𝔼 j, paired X.score a.score j) = 𝔼 j, O.penalty (paired X.count δ j) := by
  unfold Act.equalMean at ha
  simp only [← univ_product_univ,expect_product,paired,O.penalty_add,expect_add_distrib,
    Fintype.expect_const,hx,ha]

lemma Carries.attach [Nonempty A] [DecidableEq A]
    (h : Carries P O g B l k X Y L) (ha : Authorized P O δ g B l a V M) :
    Carries P O g B (l+1) k (X.attach δ l a) (Y.prod V) (L.prod M) where
  counts z := by
    change X.count z.1 + δ z.2 ≤ l+1+k
    have h₀ := h.counts z.1
    have h₁ := ha.bool z.2
    omega
  valid := h.valid.prod ha.valid
  mat := by simp only [RowData.prod,History.attach,h.mat,ha.mat]
  depth := by simp only [RowData.prod,History.attach,h.depth,ha.depth]
  height j := by
    simp only [History.attach,paired,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ⟨add_nonneg (h.height j.1).1 (ha.height j.2).1, add_le_add (h.height j.1).2 (ha.height j.2).2⟩
  size j := by
    simp only [History.attach,RowData.prod,paired,h.size,ha.size,P.next,Nat.cast_add]
    ring
  price := by rw [slope_prod,h.price,ha.price]; rfl
  average := paired_average h.average ha.equal
  bound j σ := by
    rw [show l+1+k = l+k+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    simp only [RowData.prod,paired]
    exact (abs_add_le ..).trans (add_le_add (h.bound j.1 σ) (ha.bound j.2 σ))
  narrow := h.narrow.step fun i => by rw [abs_of_nonneg (ha.height i).1]; exact (ha.height i).2
  legal := by
    apply h.legal.sum ha.legal
    intro i j
    obtain ⟨k,hk,hg⟩ := h.region i
    exact P.separated hk hg (ha.region j)
  applies := h.applies.prod ha.applies
  region := by
    rintro (x|x)
    · obtain ⟨i,hi,hp⟩ := h.region x
      exact ⟨i,Nat.lt_succ_of_lt hi,hp⟩
    · exact ⟨l,Nat.lt_succ_self _,ha.region x⟩
  marked := by
    rintro (x|x) σ k ⟨j,i⟩ ht
    · obtain ⟨b,hb,hx⟩ := h.marked x σ k j ht
      refine ⟨b,Nat.lt_succ_of_lt hb,?_⟩
      simpa only [History.attach,post,Function.update_of_ne hb.ne,Register.prod,Sum.elim_inl] using hx
    · refine ⟨l,Nat.lt_succ_self _,?_⟩
      simpa only [History.attach,post,Function.update_self,Register.prod,Sum.elim_inr]
        using ha.marked x σ k i ht

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
The tensor certificate exists at every reachable stage of the selection process.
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

def Register.empty (K J : Type) [Field K] [NumberField K] : Register K J Empty :=
  ⟨Empty.elim,Empty.elim,Empty.elim⟩

lemma Carries.root (P : Press K S) (O : Office K S q I) (g : Rate) (B : ℝ) (s : S) :
    Carries P O g B 0 0 (History.root K s) (RowData.blank K 0) (Register.empty K Unit) where
  counts _ := le_rfl
  valid := blank_valid _
  mat := rfl
  depth := rfl
  height j := by simp [History.root]
  size j := by simp [RowData.blank,History.root,Press.gain]
  price := by ext; simp [History.root,RowData.blank,slope,Register.discount,yieldSum]
  average := by simp [History.root,Office.penalty]
  bound _ _ := by simp [RowData.blank]
  narrow := narrow_zero g 0
  legal := ⟨fun i => i.elim,fun i => i.elim⟩
  applies := fun i => i.elim
  region := fun i => i.elim
  marked := fun i => i.elim

variable [DecidableEq A]
def Allowed (P : Press K S) (O : Office K S q I) (g : Rate) (B : ℝ)
    (U : Menu K S A) (N : ℕ) :=
  ∀ l < N, ∀ a, U.allowed l a →
    ∃ (β : Type) (_ : Fintype β) (V : RowData K A) (M : Register K A β),
      Authorized P O U.reserve g B l a V M

lemma Built.realize {N : ℕ} (hx : Built U l X) (hl : l ≤ N) (h : Allowed P O g B U N) :
    ∃ (α : Type) (_ : Fintype α) (Y : RowData K J) (L : Register K J α),
      Carries P O g B l 0 X Y L := by
  let f₀ := (inferInstance : Fintype A)
  let d₀ := (inferInstance : DecidableEq A)
  induction hx with
  | root => exact ⟨Empty,inferInstance,_,_,Carries.root P O g B U.defaultSym⟩
  | @step fa na da l J fj nj dj X a hx ha ih =>
    have hf : fa = f₀ := Subsingleton.elim _ _
    have hn : da = d₀ := Subsingleton.elim _ _
    subst fa da
    obtain ⟨α,_,Y,L,hY⟩ := ih (by omega)
    obtain ⟨β,_,V,M,hV⟩ := h l hl a ha
    exact ⟨α ⊕ β,inferInstance,_,_,hY.attach hV⟩

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Per-packet estimates used for the terminal bound and the common-shift comparisons.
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

structure Circulation (P : Press K S) (O : Office K S q I) (N m : ℕ) (d ε : ℝ) : Prop where
  pos : 0 < m
  coprime : ¬ P.v.resPrime.val ∣ m
  unram : P.v.abv (discr K) = 1
  lower : Jets.Lower K
  pure (l o : ℕ) (x : ℕ → S) : l ≤ N → o ≤ N → (O.panel l x o).watch.Pure
  price (l o : ℕ) (x : ℕ → S) : l ≤ N → o ≤ N → ∀ h, 0 ≤ h → h ≤ O.top →
    |O.C.C.cost ((O.panel l x o).inspect m h O.top) -
      (O.rent l x o + q*I.mass*(O.top*(finrank ℚ K*log m))) -
      q*I.mass*(h*O.net o m)| ≤ q*I.mass*ε
  small (l o : ℕ) (x : ℕ → S) : l ≤ N → o ≤ N →
    ∀ y i (σ : K →+* ℂ), ‖σ ((O.panel l x o).out y i)‖ ≤ exp (O.raw o+P.gain l x+d)
  serves (l o : ℕ) (x : ℕ → S) : l ≤ N → o ≤ N →
    ∀ {κ : ℝ}, 0 < κ → ∀ (Z : ScaledModel P.v κ) (W : World Z.series)
      (z : W.Val (fun _ => (O.panel l x o).X)), W.Sees ((O.panel l x o).watch.read Z) z →
      ∀ i < l, ∀ D σ k, k < P.n → P.marks i (x i) D σ k →
      ∀ j, Serves W I D σ (k+1) P.n O.top (fun u w => (O.panel l x o).out (z u w) j)

def Spacious (P : Press K S) (O : Office K S q I) (N m : ℕ) (B d : ℝ) :=
  ∀ l k o : ℕ, l+k+o ≤ N → ∀ y : ℝ, |y| ≤ (l+k:ℕ)*B →
    0 ≤ O.raw o+y ∧ log m ≤ O.raw o+y+d ∧
      ModO.repConstant (RingOfIntegers.basis K) * (P.v.resPrime.val:ℝ)^P.n ≤
        exp (O.raw o+y+d-log m)

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Assemble the sweep hypotheses using the individual packet estimates.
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
variable {N : ℕ}
namespace Carries
variable (hx : Carries P O g B l k X Y L)
include hx

lemma equip (hc : Circulation P O N m d ε) (hs : Spacious P O N m B d)
    (hn : l+k+o ≤ N) :
    Equipped Y L (O.desk l o X) P.v P.n m O.top (O.raw o) d where
  valid := hx.valid
  legal := hx.legal
  applies := hx.applies
  supplies := by
    intro κ hk Z W z hz u σ b j hb ht i
    obtain ⟨a,ha,hs⟩ := hx.marked _ _ _ _ ht
    have hj := hx.counts j
    exact hc.serves l (o+X.count j) (X.word j) (by omega) (by omega) hk Z W
      (fun i w => z i w j) (hz j) _ ha _ σ b hb hs i
  pos := P.pos
  modulus := hc.pos
  coprime := hc.coprime
  unram := hc.unram
  lower := hc.lower
  pure j := hc.pure _ _ _ (by omega) (by have := hx.counts j; omega)
  nonnegative σ j := (hs l k o hn _ (hx.bound j σ)).1
  envelope := by
    intro j y i σ
    have he : raised (O.raw o) Y.size j = O.raw (o+X.count j) + P.gain l (X.word j) := by
      rw [raised,hx.size,Office.raw,Office.raw,Nat.cast_add]; ring
    rw [he]
    exact hc.small _ _ _ (by omega) (by have := hx.counts j; omega) y i σ
  length j σ := (hs l k o hn _ (hx.bound j σ)).2.1
  room j σ := (hs l k o hn _ (hx.bound j σ)).2.2

lemma quoted (hc : Circulation P O N m d ε) (hn : l+k+o ≤ N) :
    Quoted O.C (O.desk l o X) m O.top (O.quote l o m X)
      (fun j => O.net (o+X.count j) m) ε :=
  ⟨fun j => hc.price _ _ _ (by omega) (by have := hx.counts j; omega)⟩

lemma mean_width (m o : ℕ) :
    (𝔼 j, width Y L P.n m (O.raw o) j) = 𝔼 j, O.net (o+X.count j) m := by
  simp only [width,hx.price,O.net_add,expect_add_distrib,Fintype.expect_const,hx.average]
  rfl

end Carries

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Read the sweep and the total correction in the coordinates of a history.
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
variable {N : ℕ}
namespace Carries
variable (hx : Carries P O g B l k X Y L)
include hx

lemma estimate [NeZero q] (pr : Profiles) (hc : Circulation P O N m d ε)
    (hs : Spacious P O N m B d) (hn : l+k+o ≤ N) :
    Estimate (measure O.C (O.desk l o X) m O.top X.mat (∑ j, O.quote l o m X j))
      X.depth (raised (O.net o m) X.score) O.top (toll K d) ε := by
  have h := (hx.equip hc hs hn).ready pr (hx.quoted hc hn) (hx.mean_width m o)
  rw [hx.mat,hx.depth] at h
  have he : width Y L P.n m (O.raw o) = raised (O.net o m) X.score := by
    funext j
    rw [width,hx.price]; rfl
  rw [he] at h
  exact h

lemma ceiling (m : ℕ) (hm : 0 < m) (j : J) :
    O.net 0 m + X.score j ≤ finrank ℚ K * (O.base + (l+k:ℕ)*B) := by
  have hl : ∑ σ, Y.len σ j ≤ finrank ℚ K * ((l+k : ℕ)*B) := by
    refine le_trans (sum_le_sum (s:=univ) (fun σ _ => (abs_le.mp (hx.bound j σ)).2)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  have hd : 0 ≤ L.discount P.n j := by
    refine sum_nonneg fun u _ => sum_nonneg fun σ _ => sum_nonneg fun i _ =>
      mul_nonneg (L.arc u).pos.le ?_
    simp only [Register.layer]
    split <;> simp
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℚ K))
    (log_nonneg (show (1:ℝ) ≤ m from by exact_mod_cast hm))
  rw [Office.net,Office.raw,Nat.cast_zero,zero_mul,sub_zero,← hx.price,slope]
  linarith only [hl,hd,hn]

lemma terminal [NeZero q] (pr : Profiles) (hc : Circulation P O N m d ε)
    (hs : Spacious P O N m B d) (hn : l+k = N)
    (hg : (l:ℝ) ≤ g.r 10000) (hl : g.r 6000 ≤ O.floor)
    (ht : O.floor + l*g.r 1 ≤ O.top)
    (hp : 0 ≤ toll K d + finrank ℚ K*(O.base+N*B)) :
    O.value l 0 m X ≤ ε + g.r 6000*toll K d +
      g.r (-9000000)*(toll K d + finrank ℚ K*(O.base+N*B)) := by
  have he := hx.estimate (o:=0) pr hc hs (by omega)
  exact he.concentrated (respects_raised _ _) hg (hx.narrow.raised _)
    (fun j => hl.trans (le_add_of_nonneg_right (hx.height j).1))
    (fun j => (add_le_add_right (hx.height j).2 O.floor).trans ht)
    (fun j => by rw [← hn]; exact hx.ceiling m hc.pos j) hp

end Carries

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform initial estimates and a level-independent movement condition for packed arrays.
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

variable {N : ℕ}

lemma Circulation.initial [NeZero q] (hc : Circulation P O N m d ε)
    (pr : Profiles) (hs : Spacious P O N m B d)
    (g : Rate) (ht : 0 ≤ O.floor) (hf : O.floor ≤ O.top) (ho : o ≤ N) (s : S) :
    -ε ≤ O.value 0 o m (History.root K s) := by
  have he := (Carries.root P O g B s).estimate
    (o:=o) pr hc hs (by omega)
  have ha := (abs_le.mp (he.uniform O.floor ht hf)).1
  unfold Office.value gap
  have hr : raised O.floor (History.root K s).depth = fun _ => O.floor := by
    ext; simp [raised,History.root]
  rw [hr]
  exact ha

def Progression (O : Office K S q I) (N m : ℕ) (ε : ℝ) :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (X : History K S J) {l o : ℕ},
    l < N → l+o ≤ N → (∀ j, X.count j ≤ l) →
    (∀ j, O.floor + X.depth j ≤ O.top) →
    ∀ s, O.value l o m X ≤ O.value (l+1) o m (X.record l s) + ε

structure Course (P : Press K S) (O : Office K S q I) (U : Menu K S A)
    {F : ℕ} (μ : Fin F → ℕ) (N : ℕ) (g : Rate) (B d ε η : ℝ)
    [DecidableEq A] : Prop where
  law : Allowed P O g B U N
  reserve (i : A) : U.reserve i ≤ 1
  ready (i : Fin F) : Circulation P O N (μ i) d ε
  room (i : Fin F) : Spacious P O N (μ i) B d
  advances (i : Fin F) : Progression O N (μ i) η
  low : g.r 6000 ≤ O.floor
  high : O.floor + N*g.r 1 ≤ O.top
  size : (N:ℝ) ≤ g.r 10000
  positive : 0 ≤ toll K d + finrank ℚ K*(O.base+N*B)

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
A simultaneous level for all authorized extensions.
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

variable {N F : ℕ} [Nonempty A] [DecidableEq A] [NeZero F]
  {μ : Fin F → ℕ} {τ η : ℝ}

lemma Course.select [NeZero q] (hc : Course P O U μ N g B d ε η) (pr : Profiles)
    (ht : ε + g.r 6000*toll K d +
      g.r (-9000000)*(toll K d + finrank ℚ K*(O.base+N*B)) < -ε + N*τ) :
    Nonempty (Selected O U μ N (τ+η)) := by
  refine Contest.select ?_ pr ht
  refine ⟨hc.reserve,?_,?_,?_⟩
  · exact fun _ i ho => (hc.ready i).initial pr (hc.room i) g
      ((g.r_pos _).le.trans hc.low)
      ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (g.r_pos _).le)).trans hc.high)
      ho _
  · intro J _ _ _ X hx i
    obtain ⟨α,_,Y,L,hy⟩ := hx.realize le_rfl hc.law
    exact hy.terminal pr (hc.ready i) (hc.room i) rfl hc.size hc.low hc.high hc.positive
  · intro l o J _ _ _ X a hn hx _ ho i j
    obtain ⟨α,_,Y,L,hy⟩ := hx.realize hn.le hc.law
    apply hc.advances i X hn ho (hy.counts) _ (a.sym j)
    intro z
    exact le_trans (add_le_add_right ((hy.height z).2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (g.r_pos _).le)) _) hc.high

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Zero-depth identity factors retain all geometric certificates.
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

open OAI.NumberTheory.Beal.Calibration.Tree

lemma Carries.pad [Nonempty R] (h : Carries P O g B l 0 X Y L)
    (hr : ∀ i, r i ≤ k) (hb : |O.reserve| ≤ B) :
    Carries P O g B l k (O.pad X r)
      (Y.prod (RowData.blank K (fun i => -(r i:ℝ)*O.reserve))) (L.prod (Register.empty K R)) where
  counts z := Nat.add_le_add (h.counts z.1) (hr z.2)
  valid := h.valid.prod (blank_valid _)
  mat := by simp only [RowData.prod,Office.pad,RowData.blank,h.mat]
  depth := by ext; simp [RowData.prod,Office.pad,RowData.blank,paired,h.depth]
  height z := h.height z.1
  size z := by
    simp only [Office.pad,RowData.prod,RowData.blank,paired,h.size,Nat.cast_add]; ring
  price := by
    rw [slope_prod,h.price]
    ext
    simp [Office.pad,RowData.blank,slope,Register.discount,yieldSum,paired,
      Embeddings.card,Office.penalty]
    ring
  average := by
    simp only [Office.pad,← univ_product_univ,expect_product,paired,O.penalty_add,
      expect_add_distrib,Fintype.expect_const,h.average,Function.comp_apply]
  bound z σ := by
    rw [Nat.cast_add,add_mul]
    apply (abs_add_le ..).trans
    refine add_le_add (h.bound z.1 σ) ?_
    change |-(r z.2:ℝ)*O.reserve| ≤ _
    rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr (hr z.2)) hb (abs_nonneg _) (Nat.cast_nonneg _)
  narrow := by
    simpa only [Narrow,mgf,Office.pad,← univ_product_univ,expect_product,Fintype.expect_const]
      using h.narrow
  legal := by
    apply h.legal.sum (show Legal P.v.resPrime (Register.empty K R).arc from
      ⟨fun i => i.elim,fun i => i.elim⟩)
    exact fun _ i => i.elim
  applies := h.applies.prod (fun i => i.elim)
  region := by rintro (x|x); exact h.region x; exact x.elim
  marked := by
    rintro (x|x) σ k j ht
    · exact h.marked x σ k j.1 ht
    · exact x.elim

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Realize the selected priming as a matrix with all marker guarantees.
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

variable {N F : ℕ} [Nonempty A] [DecidableEq A] {μ : Fin F → ℕ}

lemma Selected.realize (s : Selected O U μ N ε) (ha : Allowed P O g B U N)
    (hr : ∀ i, U.reserve i ≤ 1) (hb : |O.reserve| ≤ B) :
    ∃ (α : Type) (_ : Fintype α) (Y : RowData K s.index) (L : Register K s.index α),
      Carries P O g B s.l s.k s.priming Y L := by
  have hn := s.size
  obtain ⟨α,_,Y,L,hy⟩ := s.built.realize (by omega) ha
  exact ⟨α ⊕ Empty,inferInstance,_,_,hy.pad (r:=stockpile U.reserve s.k)
    (fun i => stockpile_bound hr i) hb⟩

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
The mixed-price inequality bounds the change of discrepancy.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
namespace Ladder
variable {V} (R : Ladder V)

lemma progression (pr : Profiles) (ht : 0 ≤ R.top) (he : 3^T.height*R.top ≤ H)
    (m : ℕ) : Progression R.office m₀ (D^m) V.transition := by
  intro J _ _ X l o hl _ _ hd s
  let x := fun j => post (X.word j) l s
  let f := fun j => o + X.count j
  have hg := V.mixed_price (m:=m) x (fun j => R.rich (f j)) hl pr R.C ht he s
    (fun j => by simp [x,post]) X.mat (raised R.floor X.depth) hd
  have h₁ (j : J) : V.packet (x j) (R.rich (f j)) (Nat.le_of_succ_le hl) =
      R.unit l (X.word j) (f j) := by
    rw [← R.unit_eq]
    exact R.unit_post (Nat.le_of_succ_le hl) _ _ _
  have h₂ (j : J) : V.packet (x j) (R.rich (f j)) (show l+1 ≤ m₀ from hl) =
      R.unit (l+1) (x j) (f j) := (R.unit_eq _ _ _).symm
  unfold Office.value
  apply gap_move
  unfold Office.desk
  simp only [Office.quote,sum_add_distrib,office,History.record]
  rw [funext h₁,funext h₂] at hg
  unfold Crate.cost at hg
  dsimp [x,f] at hg
  linarith only [hg]

end Ladder

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Usable layer tags give physical jets on each packet component.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
variable {v₀ : FinPlace K} (hv : v₀.resPrime = p₀)

open ProbeCalculus
omit [NeZero q] in
lemma provides {v₀ : FinPlace K} {κ : ℝ} (hk : 0 < κ) {Z' : ScaledModel v₀ κ}
    {W' : World Z'.series} (pr : Profiles) (c : Crate b U H)
    {x : W'.Val (fun _ => c.panel.X)} (hx : W'.Sees (c.panel.watch.read Z') x)
    (ht : 0 ≤ t) (he : 3^T.height*t ≤ H)
    {σ : Gal(K/ℚ)} {k : ℕ} (hk' : k ≤ Fintype.card T.Loc)
    (y : T.Loc → ℕ) (hy : (∑ i, y i) = k)
    (hc : ∀ i, CheckMark (c.M i) σ (U.needs E.band i) (y i))
    (j : Fin q) :
    Serves W' I E σ k (Fintype.card T.Loc) t (fun u w => c.panel.out (x u w) j) := by
  intro P' b' G' hg hn m hm
  subst k
  apply given_of_glows hk _ j
  exact b.exhibit_jet U c.X c.ok pr (x:=x) hg hm y (le_trans (Nat.mul_le_mul_left _ hk') hn)
    hc zero_le_one le_rfl ht (by rwa [one_mul]) (by rw [Test.scale_one]; exact hx)

lemma supply_marks (x : ℕ → Pick ν n) {o : ℕ} (ho : V.Rich o) (hl : l ≤ m₀)
    (ha : a < l) {k : ℕ} {σ : Gal(K/ℚ)} (hg : V.marked a (x a) E σ k)
    (hη : 0 ≤ η) (hd : 3*T.height*η ≤ 2*τ) :
    ∃ y : T.Loc → ℕ, (∑ i, y i) = k+1 ∧
      ∀ i, CheckMark ((V.packet x ho hl).M i) σ (U.needs E.band i) (y i) := by
  obtain ⟨y,hy,hc⟩ := hg
  refine ⟨y,hy,fun i => ?_⟩
  rcases hc i with h|⟨h,hh⟩
  · exact Or.inl h
  rw [h,V.packet_marks]
  exact jet_pad U E i hη hd (include_print (V.retained x ha hh))

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Sum the input width ledger and bound the size of each actual output.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
variable {v₀ : FinPlace K} (hv : v₀.resPrime = p₀)

def overhead (_V : Terrace F Z G Y ρ L ξ ν m₀) :=
  Fintype.card T.Loc * (m₀*levelExpense T K n ξ) +
    (3*Fintype.card T.Loc+7*T.joins)*F.d

lemma size_bound (x : ℕ → Pick ν n) (ho : V.Rich o) (hl : l ≤ m₀) :
    (V.packet x ho hl).r ≤ S.baseWidth o + (V.press hv).gain l x + V.overhead := by
  change logBound (V.packet x ho hl).X F.d ≤ _
  rw [logBound_eq,overhead,← add_assoc]
  apply add_le_add_left
  have h₁ := sum_le_sum (s:=univ) (fun i _ => (abs_le.mp (V.packet_input x ho hl i)).2)
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,← sum_mul,T.sum_share,one_mul,
    ← V.press_gain hv,sum_const,card_univ,nsmul_eq_mul] at h₁
  have hx := V.room.price
  have he : (1:ℝ) ≤ finrank ℚ K := by exact_mod_cast (show 0 < finrank ℚ K from finrank_pos)
  have hm : (Fintype.card T.Loc:ℝ)*(l*levelExpense T K n ξ) ≤
      finrank ℚ K * (Fintype.card T.Loc * (m₀*levelExpense T K n ξ)) := by
    unfold levelExpense
    apply le_trans _ (le_mul_of_one_le_left (by positivity) he)
    gcongr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < finrank ℚ K by linarith only [he])
  linarith only [h₁,hm]

lemma size_packet (x : ℕ → Pick ν n) (ho : V.Rich o) (hl : l ≤ m₀)
    (y : (V.packet x ho hl).panel.X) (i : Fin q) (σ : K →+* ℂ) :
    ‖σ ((V.packet x ho hl).panel.out y i)‖ ≤ exp (S.baseWidth o+(V.press hv).gain l x+V.overhead) :=
  ((V.packet x ho hl).ok.small y i σ).trans (exp_le_exp.mpr (V.size_bound hv x ho hl))

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The calibrated packets satisfy the full interaction law for a initial segment.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)
open OrderTriple.Tensor OrderTriple.Hall OrderTriple.Sweep
variable [NeZero q] {l o m : ℕ}
namespace Ladder
variable {V} (R : Ladder V)

open Degree ProbeCalculus
variable {v₀ : FinPlace K}

structure ReadyPack (R : Ladder V) (v₀ : FinPlace K) (m : ℕ) (d z ε : ℝ) : Prop where
  pos : 0 < D^m
  coprime : ¬v₀.resPrime.val ∣ D^m
  unram : v₀.abv (discr K) = 1
  lower : Jets.Lower K
  range (o : ℕ) : o ≤ m₀ → Readout.RangeOK S.union T (b.N (R.u o)) η H H R.top z ε
  allowance (o : ℕ) : o ≤ m₀ → b.allowance (R.u o) η R.top ε ≤ q*d
  enough (o : ℕ) : o ≤ m₀ → m ≤ R.u o
  cost : 0 ≤ d
  sign : 0 ≤ η
  pad : 3*T.height*η ≤ 2*τ

set_option maxHeartbeats 520000 in
lemma circulate (hv : v₀.resPrime = p₀) (pr : Profiles) (bo : Bose) (se : SegreTheory)
    (hr : R.ReadyPack v₀ m d z ε) :
    Circulation (V.press hv) R.office m₀ (D^m) V.overhead (V.costError d) where
  pos := hr.pos
  coprime := hr.coprime
  unram := hr.unram
  lower := hr.lower
  pure l o x _ _ := (R.unit l x o).pure
  price l o x hl ho h hh ht := by
    let : NeZero (D^m) := ⟨hr.pos.ne'⟩
    have H₁ := V.calibrate x (R.rich o) hl pr bo se R.C (hr.range o ho)
      (hr.allowance o ho) hr.cost (hr.enough o ho) ht hh
    rw [← R.unit_eq hl,Crate.each,Crate.nominal,R.raw o ho] at H₁
    simp only [Office.net,Office.raw,office]
    convert H₁ using 2
    ring
  small l o x hl ho := by
    simp only [Office.raw,office,← R.raw o ho]
    rw [R.unit_eq hl]
    exact V.size_packet hv x (R.rich o) hl
  serves l o x hl ho := by
    intro κ hk Z' W' y hy a ha E σ k hk' hm j
    obtain ⟨f,hf,hc⟩ := V.supply_marks x (R.rich o) hl ha hm hr.sign hr.pad
    rw [← R.unit_eq hl] at hc
    exact provides hk pr (R.unit l x o) hy (hr.range o ho).pos
      (hr.range o ho).height hk' f hf hc j

end Ladder

end Terrace

end OrderTriple.Placement
end
