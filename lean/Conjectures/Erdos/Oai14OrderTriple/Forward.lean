import Conjectures.Erdos.Oai14OrderTriple.Matching2
import Conjectures.Erdos.Oai14OrderTriple.Polarized2

/-
SPDX-License-Identifier: Apache-2.0
Incremental cost of one letter matrix in the selected priming.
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
variable [DecidableEq A] {sym : A → S} {d₀ ε₀ z : ℝ}

def Office.sectionAt (O : Office K S q I) (X : History K S J) (l : ℕ) (δ : A → ℕ)
    (sym : A → S) :=
  O.desk (l+1) 0 (X.attach δ l (O.idle δ sym))

omit [Nonempty J] [DecidableEq J] in
lemma Office.invoice (m : ℕ) :
    O.increase X l m δ a =
      changeBy O.C (O.sectionAt X l δ a.sym) X.mat a.mat m O.top
        (raised O.floor X.depth) a.depth := by
  have hd : raised O.floor (X.attach δ l a).depth =
      paired (raised O.floor X.depth) a.depth := by
    funext j; exact (add_assoc ..).symm
  have he : raised O.floor (X.attach δ l (O.idle δ a.sym)).depth =
      paired (raised O.floor X.depth) (0:A → ℝ) := by
    funext j; exact (add_assoc ..).symm
  rw [Office.increase,Office.fee,Office.fee,hd,he]
  rfl

def Office.total (O : Office K S q I) (m : ℕ) (X : History K S J) :=
  O.net 0 m + 𝔼 i, X.score i

def Office.rateSum (O : Office K S q I) (X : History K S J) (m : ℕ) (δ : A → ℕ) :=
  ∑ i, (O.total m X + O.penalty (δ i))

omit [Nonempty J] [DecidableEq J] in
lemma Office.rate_total (m : ℕ) :
    ∑ j, raised (O.net 0 m) (X.attach δ l (O.idle δ sym)).score j =
      Fintype.card J * O.rateSum X m δ := by
  simp only [Fintype.sum_prod_type,raised,History.attach,Office.idle,Function.comp_apply,
    paired,rateSum,total]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.expect_eq_sum_div_card]
  by_cases hn : Fintype.card J = 0
  · have : IsEmpty J := Fintype.card_eq_zero_iff.mp hn
    simp
  rw [mul_add,mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]; ring

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Thermal translation of an idle test with the priming intercept and the reserve correction.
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
variable [LinearOrder A] {sym : A → S} {d₀ ε₀ z : ℝ}

variable [Nonempty A] [NeZero q] {N : ℕ}
def swing (O : Office K S q I) (H z d ε : ℝ) :=
  H/O.floor*(2*(ε+z*toll K d))

structure SwingRoom (O : Office K S q I) (H z d ε : ℝ) : Prop where
  height : H ≤ O.floor
  floor : 0 < O.floor
  top : O.floor + O.floor + z ≤ O.top
  toll : 0 ≤ Tensor.toll K d
  pos : 0 ≤ ε+z*Tensor.toll K d

omit [DecidableEq J] in
lemma translate (hs : SwingRoom O H z d ε)
    (he : Estimate (measure O.C (O.sectionAt X l δ sym) m O.top
      (X.mat ⊗ₖ (1 : Matrix A A (𝓞 K))) d₀)
      (X.attach δ l (O.idle δ sym)).depth
      (raised (O.net 0 m) (X.attach δ l (O.idle δ sym)).score) O.top (toll K d) ε)
    (hm : ∀ j, (X.attach δ l (O.idle δ sym)).depth j ∈ Set.Icc 0 z) :
    Slides O.C (O.sectionAt X l δ sym) X.mat m O.top (raised O.floor X.depth)
      H (O.rateSum X m δ) (Fintype.card A * swing O H z d ε) := by
  intro h hh
  have hw := he.slide hs.floor le_rfl hs.top hs.toll hm (h:=h) ⟨hh.1,hh.2.trans hs.height⟩
  have hp : |_| ≤ swing O H z d ε := hw.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hh.2 hs.floor.le) (mul_nonneg (by norm_num) hs.pos))
  have h₁ (s : ℝ) :
      raised (O.floor+s) (X.attach δ l (O.idle δ sym)).depth =
        paired (raised O.floor X.depth) (fun _ => s) := by
    funext j
    simp only [raised,History.attach,Office.idle,paired,Pi.zero_apply]
    ring
  have h₂ := h₁ 0
  rw [add_zero] at h₂
  change _ = paired (raised O.floor X.depth) (0:A → ℝ) at h₂
  rw [h₁,h₂,Fintype.expect_eq_sum_div_card,Office.rate_total,Fintype.card_prod,
    Nat.cast_mul] at hp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card A)),← abs_mul]
  unfold changeBy payAt primeTest measure
  simp only [Fintype.card_prod,Nat.cast_mul]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))]
  congr 1
  have hi := I.mass_pos
  have hj : (Fintype.card J:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have ha : (Fintype.card A:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp
  ring

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
Application of the shift estimate and sum of the row widths to an idle level.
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
variable [LinearOrder A] {sym : A → S} {d₀ ε₀ z : ℝ}
variable [Nonempty A] [NeZero q] {N : ℕ} 
  {Y₁ : RowData K (J × A)} {L₁ : Register K (J × A) α}

namespace Carries
variable (hx : Carries P O g B (l+1) k (X.attach δ l (O.idle δ sym)) Y₁ L₁)
include hx

lemma slide (pr : Profiles) (hc : Circulation P O N m d ε) (hs : Spacious P O N m B d)
    (hn : l+1+k = N) (ht : SwingRoom O H (N*g.r 1) d ε) :
    Slides O.C (O.sectionAt X l δ sym) X.mat m O.top (raised O.floor X.depth)
      H (O.rateSum X m δ) (Fintype.card A*swing O H (N*g.r 1) d ε) := by
  refine translate ht (hx.estimate (o:=0) pr hc hs (by omega)) ?_
  intro j
  refine ⟨(hx.height j).1,(hx.height j).2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (g.r_pos _).le
  exact_mod_cast (show l+1 ≤ N by omega)

omit [NeZero q] in
lemma width_sum (m : ℕ) :
    ∑ j, width Y₁ L₁ P.n m (O.raw 0) j = Fintype.card J * O.rateSum X m δ := by
  rw [← Office.rate_total (l:=l) (sym:=sym)]
  refine sum_congr rfl fun j _ => ?_
  rw [width,hx.price]; rfl

omit [NeZero q] in
lemma idle_setup (hn : l+1+k = N) (ht : SwingRoom O H (N*g.r 1) d ε)
    (h₀ : 0 ≤ H) {u : A → ℝ} (hu : ∀ i, u i ∈ Set.Icc 0 H)
    (hr : ∀ i j k, j < k → Y₁.rank (i,k) < Y₁.rank (i,j)) :
    Setup Y₁ (raised O.floor X.depth) u H O.top := by
  have h (j : J) (i : A) : (X.attach δ l (O.idle δ sym)).depth (j,i) = X.depth j := add_zero _
  obtain ⟨i⟩ := ‹Nonempty A›
  have hp : 0 ≤ N*g.r 1 := mul_nonneg (Nat.cast_nonneg _) (g.r_pos _).le
  refine ⟨h₀,by linarith only [ht.top,ht.floor,hp],fun j => ?_,fun j => ?_,hu,hr,?_⟩
  · rw [raised,← h j i]
    exact add_nonneg ht.floor.le (hx.height _).1
  · have hb : X.depth j ≤ N*g.r 1 := by
      rw [← h j i]
      exact (hx.height _).2.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show l+1 ≤ N by omega)) (g.r_pos _).le)
    rw [raised]
    linarith only [ht.height,ht.top,hb]
  intro ⟨a,j⟩ ⟨b,k⟩ hab
  rw [hx.depth,h,h] at hab
  exact add_le_add_right hab _

end Carries

end OrderTriple.Tensor
end

/-
SPDX-License-Identifier: Apache-2.0
A blank factor with the middle-level fillers and the letter order reversed for the closing sweep.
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
omit [NeZero q]
variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}

def filler (J : Type) (l : ℕ) : Register K J (V.Prior l) where
  arc := V.previous l
  tag i σ k _ := σ = i.1.2 ∧ k = 0
  paid i σ k _ := σ = i.1.2 ∧ k = 0

def flipped (J : Type) [Fintype J] [LinearOrder J] : Tensor.RowData K J :=
  { Tensor.RowData.blank K (fun _ => V.addWidth) with
    rank := fun j => (univ.filter (j < ·)).card }

omit [Nonempty J] in
lemma flipped_order {i j : J} (h : i < j) : (V.flipped J).rank j < (V.flipped J).rank i := by
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp ha).2⟩,?_⟩
  intro h'
  exact lt_irrefl _ (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ j,h⟩))).2

omit [Nonempty J] in
lemma flipped_valid : (V.flipped J).Valid where
  unit := isUnit_one
  diag := (blank_valid (K:=K) (J:=J) (fun _ => V.addWidth)).diag
  tri := by
    intro σ a b hab
    left
    by_contra h
    exact hab (Matrix.one_apply_ne h)
  norm := (blank_valid (K:=K) (J:=J) (fun _ => V.addWidth)).norm

omit [Nonempty J] [LinearOrder J] [Fintype J] in
lemma filler_discount (hl : l < m₀) (j : J) :
    (V.filler J l).discount (Fintype.card T.Loc) j = V.advance := by
  rw [← V.prior_total hl,Register.discount,yieldSum]
  apply sum_congr rfl
  intro u _
  have he : 0 < Fintype.card T.Loc := Fintype.card_pos
  simp only [Register.layer,filler]
  rw [sum_eq_single u.1.2]
  · simp [mul_ite,he]
  · intro σ _ hs; simp [hs]
  · simp

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Authorization and disjointness of the filler-only choice.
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
omit [NeZero q]
variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}

def nullSym (c₀ : Fin ν) (_ : J) : Pick ν n := (c₀,0)

omit [Nonempty J] in
lemma flipped_auth (hl : l < m₀) (hc : 0 ≤ C₀) (c₀ : Fin ν) :
    Authorized (V.press hv) O (0:J → ℕ) g₀ (C₀+|V.addWidth|) l
      (O.idle 0 (nullSym c₀)) (V.flipped J) (V.filler J l) where
  bool _ := Nat.zero_le _
  equal := rfl
  valid := V.flipped_valid
  mat := rfl
  depth := rfl
  height _ := ⟨le_rfl,(g₀.r_pos _).le⟩
  size j := by
    rw [V.slab_size hv hl]
    simp [flipped,Tensor.RowData.blank,Office.idle,nullSym,V.room.empty,Mesh.width,addWidth]
  price := by
    have hp : (finrank ℚ K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    funext j
    change (∑ _ : K →+* ℂ, V.addWidth) -
      (V.filler J l).discount (Fintype.card T.Loc) j = O.penalty 0
    simp [V.filler_discount hl,Office.penalty,Embeddings.card,addWidth,mul_div_cancel₀ _ hp]
  bound _ _ := le_add_of_nonneg_left hc
  legal := by
    change Sweep.Legal v₀.resPrime (V.previous l)
    rw [hv]
    exact V.previous_legal hl
  applies := by
    intro a σ k j _ ht
    refine ⟨Pi.single j 1,by simp,?_,fun _ _ => ht⟩
    intro i hij hi
    exact (hi (Pi.single_eq_of_ne hij _)).elim
  region i := ⟨hl,(V.previous_lands hl i).mono (Nat.le_add_right ..) le_rfl⟩
  marked := by
    rintro i σ k j ⟨rfl,rfl⟩
    exact V.old_marked _ i

omit [Nonempty J] [LinearOrder J] [Fintype J] in
lemma joint_legal (hx : Carries (V.press hv) O g₀ D₀ l k X₀ Y₀ L₀) (hl : l < m₀) :
    Sweep.Legal v₀.resPrime
      (Sum.elim (L₀.prod (V.filler J l)).arc (V.spread l)) := by
  have hp : Sweep.Legal v₀.resPrime (V.previous l) := by rw [hv]; exact V.previous_legal hl
  have hs : Sweep.Legal v₀.resPrime (V.spread l) := by rw [hv]; exact V.spread_legal hl
  refine Sweep.Legal.sum ?_ hs ?_
  · exact hx.legal.sum hp (fun i j => by
      obtain ⟨m,hm,hr⟩ := hx.region i
      exact (V.press hv).separated hm hr ⟨hl,(V.previous_lands hl j).mono (Nat.le_add_right ..) le_rfl⟩)
  rintro (i|i) j
  · obtain ⟨m,hm,hr⟩ := hx.region i
    exact (V.press hv).separated hm hr ⟨hl,by
      apply (V.live_lands j.1 hl j.2).mono le_rfl
      rw [blocks_step]
      exact scaffold_le⟩
  rw [hv]
  exact fun h => (V.live_lands j.1 hl j.2).before (V.previous_lands hl i) h.symm

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Blank coordinates form the identical packet at every candidate of the selected level.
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
variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}

namespace Ladder
variable {V} (R : Ladder V)

lemma fixed_unit (hl : l < m₀) (x : ℕ → Pick ν n) (i i' : Fin ν) (o : ℕ) :
    R.unit (l+1) (post x l (i,0)) o = R.unit (l+1) (post x l (i',0)) o := by
  rw [R.unit_eq hl,R.unit_eq hl]
  apply build_eq
  rw [V.recursive,V.recursive,run_post_product,run_post_product]
  simp only [post,Function.update_self]
  rw [V.fixed (V.level l) (u:=(i,0)) (v:=(i',0)) rfl rfl]
where
  run_post_product (s : Pick ν n) : V.product (post x l s) (R.u o) l =
      V.product x (R.u o) l := by
    rw [product,product,run_post V x s le_rfl]

omit [Nonempty J] [Nonempty A] [DecidableEq A] [Fintype A] [Fintype J] in
lemma fixed_section (hl : l < m₀) (i i' : Fin ν) :
    R.office.sectionAt X₀ l (0:J → ℕ) (nullSym i) =
      R.office.sectionAt X₀ l 0 (nullSym i') := by
  funext a
  exact congrArg Shaping.Batch.Crate.panel (R.fixed_unit hl (X₀.word a.1) i i' _)

end Ladder

def symbols (c₀ : Fin ν) (sym : J → Fin (n+1)) : J → Pick ν n := fun j => (c₀,sym j)

omit [Nonempty J] [Nonempty A] [DecidableEq A] [Fintype J] [Fintype A] [NeZero q] in
lemma split_section :
    O.sectionAt X₀ l (Sum.elim r₀ 0) (symbols c₀ (Sum.elim sym 0)) =
      Bridge.join (O.sectionAt X₀ l r₀ (symbols c₀ sym))
        (O.sectionAt X₀ l 0 (nullSym (J:=J) c₀)) := by
  funext a
  rcases a with ⟨a,j|j⟩ <;> rfl

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The joint Desk receives live marks through the raw packets and a reversed rank on blank letters.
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
omit [NeZero q]
variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}

variable (hx : Carries (V.press hv) O g₀ D₀ l k X₀ Y₀ L₀)

include hx in
omit [Nonempty J] [Fintype J] in
lemma live_received (hc : Circulation (V.press hv) O m₀ m d ε)
    (hn : l+1+k = m₀) (hr : ∀ j, r₀ j ≤ 1) (c₀ : Fin ν) :
    (fresh (V.spread l) (active Y sym) c₀).Supplies v₀ (Fintype.card T.Loc)
      (O.sectionAt X₀ l r₀ (symbols c₀ sym)) O.top := by
  intro κ hk Z₀ W₁ x ha u σ b i hb ht j
  have h₁ := hx.counts i.1
  have h₂ := hr i.2
  refine hc.serves (l+1) (0+(X₀.count i.1+r₀ i.2)) (post (X₀.word i.1) l (c₀,sym i.2))
    (by omega) (by omega) hk Z₀ W₁ (fun k v => x k v i) (ha i) l
    (Nat.lt_succ_self _) _ σ b hb ?_ j
  simp only [post,Function.update_self]
  exact V.live_marked _ ht

omit [Nonempty J] [Nonempty A] [DecidableEq A] [Fintype A] in
lemma rank_flip (a : A) (i j : J) (h : i < j) :
    (Y₀.prod (V.flipped J)).rank (a,j) < (Y₀.prod (V.flipped J)).rank (a,i) :=
  Nat.add_lt_add_left (V.flipped_order h) _

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Finite matrix conditions and total logarithmic room needed for all candidates.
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
omit [NeZero q]
variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}
variable {B₁ : Matrix J J (𝓞 K)} {R₁ : Fin ν → Matrix J J (𝓞 K)}
  {π₀ : Fin ν → J → ℕ} {u : J → ℝ} {h₁ : ℝ}

structure Exam (Y : ℕ → Pattern T K α) (v₀ : FinPlace K)
    (B₁ : Matrix J J (𝓞 K)) (R₁ : Fin ν → Matrix J J (𝓞 K)) (π₀ : Fin ν → J → ℕ)
    (sym : J → Fin (n+1)) (paid : α → Gal(K/ℚ) → ℕ → J → Prop) (u : J → ℝ) (h₁ : ℝ) :
    Prop where
  pos : 0 ≤ h₁
  cap (i : J) : u i ∈ Set.Icc 0 h₁
  dec : Antitone u
  reg : B₁.det ≠ 0
  lower (i : Fin ν) : (R₁ i).IsLowerTriangular
  nonzero (i : Fin ν) : (R₁ i).det ≠ 0
  prime (i : Fin ν) (j : J) : (π₀ i j).Prime
  pair : Pairwise (fun i j => (mods v₀ (Fintype.card T.Loc) π₀ i).Coprime
    (mods v₀ (Fintype.card T.Loc) π₀ j))
  resource : ∃ a₀ a₁, 1 ≤ a₀ ∧ 0 ≤ a₁ ∧ (∀ i, Capped a₁ (R₁ i)) ∧
    maxCost J a₀ a₁ < 2 * Width.start v₀ ∧
    (∀ i j, ∃ x, Relation (π₀ i j) (R₁ i) j x) ∧
    (∀ y τ k, k < Fintype.card T.Loc → ∃ M, PivotBasis B₁
      (active Y sym y τ k) (paid y τ k) a₀ M)

def EnoughFor (v₀ : FinPlace K) (n m : ℕ) (π₀ : Fin ν → J → ℕ) (t d B : ℝ) :=
  (∀ i j, m.Coprime (π₀ i j)) ∧
    ModO.repConstant (RingOfIntegers.basis K) * ∏ r, (mods v₀ n π₀ r : ℝ) ≤ exp (t-B+d-log m)

omit [Fintype α] [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] in
lemma room_blank (he : Exam Y v₀ B₁ R₁ π₀ sym paid u h₁)
    (hm : EnoughFor v₀ (Fintype.card T.Loc) m π₀ (O.raw 0) d (m₀*D₀))
    {Y₁ : Tensor.RowData K (A × J)} (hb : ∀ j σ, |Y₁.len σ j| ≤ m₀*D₀) :
    Spare v₀ (Fintype.card T.Loc) m π₀ Y₁ (O.raw 0) d where
  prime := he.prime
  pair := he.pair
  coprime := hm.1
  size j σ := hm.2.trans (exp_le_exp.mpr (by linarith only [(abs_le.mp (hb j σ)).1]))

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
A selected priming and an eligible forward matrix produce a joint two-sided price desk.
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
omit [NeZero q]
variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}
variable {B₁ : Matrix J J (𝓞 K)} {R₁ : Fin ν → Matrix J J (𝓞 K)}
  {π₀ : Fin ν → J → ℕ} {u : J → ℝ} {h₁ : ℝ}
variable (hx : Carries (V.press hv) O g₀ (C₀+|V.addWidth|) l k X₀ Y₀ L₀)
  (he : Exam Y v₀ B₁ R₁ π₀ sym paid u h₁)
  (hn : l+1+k = m₀) (hr : ∀ j, r₀ j ≤ 1) (hc : 0 ≤ C₀)
  (hb : ∀ j, |setting G Y r₀ sym O.reserve j| ≤ C₀)
  (ht : SwingRoom O h₁ (m₀*g₀.r 1) d ε)
  (hy : Circulation (V.press hv) O m₀ m d ε)
  (hs : Spacious (V.press hv) O m₀ m (C₀+|V.addWidth|) d)
  (hm : EnoughFor v₀ (Fintype.card T.Loc) m π₀ (O.raw 0) d (m₀*(C₀+|V.addWidth|)))

include hx he hn hr hc hb ht hy hs hm in
lemma sit (c₀ : Fin ν) :
    Desk (O.sectionAt X₀ l 0 (nullSym (J:=J) c₀))
      (fun i => O.sectionAt X₀ l r₀ (symbols i sym))
      v₀ (Fintype.card T.Loc) m π₀ (Y₀.prod (V.flipped J)) X₀.mat
      (L₀.prod (V.filler J l)) (V.spread l) (fun _ => B₁) R₁
      (active Y sym) paid (raised O.floor X₀.depth) u h₁ O.top (O.raw 0) d := by
  have hl : l < m₀ := by omega
  have hw := hx.attach (V.flipped_auth (J:=J) hv hl hc c₀)
  refine ⟨hw.idle_setup hn ht he.pos he.cap (V.rank_flip (Y₀:=Y₀)),
    hw.equip (o:=0) hy hs (by omega),room_blank (O:=O) (D₀:=C₀+|V.addWidth|) he hm ?_,
    V.live_received hv hx hy hn hr,?_,V.joint_legal hv hx hl,hw.mat,he.dec,fun _ => he.reg,
    he.lower,he.nonzero,?_⟩
  · simpa only [hn] using hw.bound
  · intro i
    have h₁ := hx.attach (V.idle_auth (c₀:=i) hv hl hr hb)
    exact (h₁.equip (o:=0) hy hs (by omega)).pure
  obtain ⟨a₀,a₁,h₀,h₁,h₂,h₃,h₄,h₅⟩ := he.resource
  exact ⟨a₀,a₁,h₀,h₁,h₂,h₃,h₄,fun _ => h₅⟩

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The two-sided lower bound after attaching a level to the selected priming.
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

variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}
variable {B₁ : Matrix J J (𝓞 K)} {R₁ : Fin ν → Matrix J J (𝓞 K)}
  {π₀ : Fin ν → J → ℕ} {u : J → ℝ} {h₁ : ℝ}
variable (hx : Carries (V.press hv) O g₀ (C₀+|V.addWidth|) l k X₀ Y₀ L₀)
  (he : Exam Y v₀ B₁ R₁ π₀ sym paid u h₁)
  (hn : l+1+k = m₀) (hr : ∀ j, r₀ j ≤ 1) (hc : 0 ≤ C₀)
  (hb : ∀ j, |setting G Y r₀ sym O.reserve j| ≤ C₀)
  (ht : SwingRoom O h₁ (m₀*g₀.r 1) d ε)
  (hy : Circulation (V.press hv) O m₀ m d ε)
  (hs : Spacious (V.press hv) O m₀ m (C₀+|V.addWidth|) d)
  (hm : EnoughFor v₀ (Fintype.card T.Loc) m π₀ (O.raw 0) d (m₀*(C₀+|V.addWidth|)))

def refund (G : Mesh α) (paid : α → Gal(K/ℚ) → ℕ → J → Prop)
    (u : J → ℝ) (h₁ : ℝ) (π₀ : Fin ν → J → ℕ) (i : Fin ν) :=
  ∑ j, (h₁-u j) * (credit (T:=T) G paid j + finrank ℚ K*log (π₀ i j))

def netError (ν : ℕ) (O : Office K (Pick ν n) q I) (J : Type) [Fintype J]
    (h₁ z d ε : ℝ) :=
  5*(Fintype.card J*swing O h₁ z d ε) + 2*liftBy h₁ (Fin ν)*(Fintype.card J*Tensor.toll K d)

include hx he hn hr hc hb ht hy hs hm in
lemma exam_net [LocallyFiniteOrderBot J] [NeZero ν] (pr : Profiles) (c₀ : Fin ν) :
    let sec i := O.sectionAt X₀ l r₀ (symbols i sym)
    let y := O.sectionAt X₀ l 0 (nullSym (J:=J) c₀)
    let d₁ := raised O.floor X₀.depth
    ∑ i, (h₁*O.rateSum X₀ m r₀ + refund (T:=T) G paid u h₁ π₀ i -
      (changeBy O.C (sec i) X₀.mat B₁ m O.top d₁ u +
       changeBy O.C (Bridge.join (sec i) y) X₀.mat (backwardsMat B₁ (R₁ i)) m O.top d₁
         (downPair h₁ u))) ≤
      Fintype.card (Fin ν) * netError ν O J h₁ (m₀*g₀.r 1) d ε := by
  have hl : l < m₀ := by omega
  have hw := hx.attach (V.flipped_auth (J:=J) hv hl hc c₀)
  have ht' := V.sit hv hx he hn hr hc hb ht hy hs hm c₀
  have ha (i : Fin ν) := (hx.attach (V.idle_auth (c₀:=i) hv hl hr hb)).slide pr hy hs hn ht
  have he' := ht'.net pr O.C (hw.width_sum m) ha (hw.slide pr hy hs hn ht)
  simp only [rebate_expr] at he'
  exact he'

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
For the two forecasts only a one-sided approximation on the positive reverse rows is needed.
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
omit [NeZero q]
variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}
variable {B₁ : Matrix J J (𝓞 K)} {R₁ : Fin ν → Matrix J J (𝓞 K)}
  {π₀ : Fin ν → J → ℕ} {u : J → ℝ} {h₁ : ℝ}
variable {X₁ : Fin ν → Tensor.RowData K (J ⊕ J)}
    {paid₁ : Fin ν → α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a₁ : ℝ}

def forecast (G : Mesh α) (paid : α → Gal(K/ℚ) → ℕ → J → Prop)
    (X : Tensor.RowData K J) (b : ℝ) :=
  ∑ j, X.depth j*(b + rateOf (T:=T) G paid X j)

omit [LinearOrder α] [Nonempty J] [LinearOrder J] [Fintype J] in
lemma credit_pos (j : J) : 0 ≤ credit (T:=T) G paid j := by
  refine sum_nonneg fun a _ => sum_nonneg fun σ _ => sum_nonneg fun k _ =>
    mul_nonneg (G.pos a).le ?_
  split <;> simp

include V in
lemma total_rates (hx : Entry G Y v₀ r₀ g₀ C₀ O.reserve sym paid X) :
    ∑ j, rateOf (T:=T) G paid X j = ∑ j, O.penalty (r₀ j) := by
  have ht := equalize (c₀:=(⟨0,V.nonempty⟩ : Fin ν)) (O:=O) hx
  unfold Act.equalMean at ht
  simp only [Fintype.expect_eq_sum_div_card,offer] at ht
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α:=J)).ne')).mp ht

omit [LinearOrder α] [Nonempty J] [LinearOrder J] in
lemma reverse_bound (i : Fin ν) (y : ℝ) (ht : (X₁ i).depth = downPair h₁ u)
    (ha : 0 ≤ a₁) (hu : ∀ j, u j ∈ Set.Icc 0 h₁)
    (h : ∀ j, ∑ σ, (X₁ i).len σ (.inr j) ≤
        (∑ σ, X.len σ j) + finrank ℚ K*log (π₀ i j) + a₁) :
    forecast (T:=T) G (paid₁ i) (X₁ i) y ≤
      (∑ j, (h₁-u j)*(y+rateOf (T:=T) G paid X j)) +
        refund (T:=T) G paid u h₁ π₀ i + Fintype.card J*(h₁*a₁) := by
  rw [forecast,ht,Fintype.sum_sum_type]
  simp only [downPair,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,zero_add]
  rw [refund,← sum_add_distrib,← nsmul_eq_mul,← card_univ,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hb := sub_nonneg.mpr (hu j).2
  have hc := credit_pos (T:=T) (G:=G) (paid:=paid₁ i) (.inr j)
  simp only [rateOf]
  linarith only [mul_le_mul_of_nonneg_left (h j) hb,
    mul_nonneg hb hc,mul_nonneg (hu j).1 ha]

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
A reverse entry turns the two normalized increments into complementary forecast errors.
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
omit [NeZero q]
variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}
variable {B₁ : Matrix J J (𝓞 K)} {R₁ : Fin ν → Matrix J J (𝓞 K)}
  {π₀ : Fin ν → J → ℕ} {u : J → ℝ} {h₁ : ℝ}
variable {X₁ : Fin ν → Tensor.RowData K (J ⊕ J)}
    {paid₁ : Fin ν → α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a₁ : ℝ}

structure Returnable (Y : ℕ → Pattern T K α) (G : Mesh α) (v₀ : FinPlace K)
    (g₀ : Rate) (C₀ d h₁ a₁ : ℝ) (r₀ : J → ℕ)
    (sym : J → Fin (n+1)) (paid : α → Gal(K/ℚ) → ℕ → J → Prop)
    (X : Tensor.RowData K J) (R₁ : Fin ν → Matrix J J (𝓞 K)) (π₀ : Fin ν → J → ℕ)
    (X₁ : Fin ν → Tensor.RowData K (J ⊕ J))
    (paid₁ : Fin ν → α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop) : Prop where
  front : Entry G Y v₀ r₀ g₀ C₀ d sym paid X
  back (i : Fin ν) : Entry G Y v₀ (Sum.elim r₀ 0) g₀ C₀ d
    (Sum.elim sym 0) (paid₁ i) (X₁ i)
  mat (i : Fin ν) : (X₁ i).mat = backwardsMat X.mat (R₁ i)
  depth (i : Fin ν) : (X₁ i).depth = downPair h₁ X.depth
  exam : Exam Y v₀ X.mat R₁ π₀ sym paid X.depth h₁
  error : 0 ≤ a₁
  len (i : Fin ν) (j : J) : ∑ σ, (X₁ i).len σ (.inr j) ≤
    (∑ σ, X.len σ j) + finrank ℚ K*log (π₀ i j) + a₁

include V in
omit [DecidableEq A] [Nonempty A] in
lemma forecasts (hc : Returnable Y G v₀ g₀ C₀ O.reserve h₁ a₁ r₀ sym paid X R₁ π₀ X₁ paid₁)
    (i : Fin ν) (m : ℕ) :
    forecast (T:=T) G paid X (O.total m X₀) +
      forecast (T:=T) G (paid₁ i) (X₁ i) (O.total m X₀) ≤
      h₁*O.rateSum X₀ m r₀ + refund (T:=T) G paid X.depth h₁ π₀ i +
        Fintype.card J*(h₁*a₁) := by
  refine le_trans (add_le_add le_rfl
    (reverse_bound (paid:=paid) (paid₁:=paid₁) i _ (hc.depth i) hc.error hc.exam.cap (hc.len i))) ?_
  have hu : ∑ j, (O.total m X₀ + rateOf (T:=T) G paid X j) = O.rateSum X₀ m r₀ := by
    rw [Office.rateSum,sum_add_distrib,sum_add_distrib,V.total_rates (O:=O) hc.front]
  simp only [forecast,sub_mul,sum_sub_distrib,← mul_sum,hu]
  exact le_of_eq (by ring)

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Putting the actual forward and reverse price increments into the same candidate average.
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

variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}
variable {B₁ : Matrix J J (𝓞 K)} {R₁ : Fin ν → Matrix J J (𝓞 K)}
  {π₀ : Fin ν → J → ℕ} {u : J → ℝ} {h₁ : ℝ}
variable {X₁ : Fin ν → Tensor.RowData K (J ⊕ J)}
    {paid₁ : Fin ν → α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a₁ : ℝ}
namespace Ladder
variable {V} (R : Ladder V)
variable (hx : Carries (V.press hv) R.office g₀ (C₀+|V.addWidth|) l k X₀ Y₀ L₀)
    (hx' : Returnable Y G v₀ g₀ C₀ R.reserve h₁ a₁ r₀ sym paid X R₁ π₀ X₁ paid₁)
    (hn : l+1+k = m₀) (hr : ∀ j, r₀ j ≤ 1) (hc : 0 ≤ C₀)
    (hb : ∀ j, |setting G Y r₀ sym R.reserve j| ≤ C₀)
    (ht : SwingRoom R.office h₁ (m₀*g₀.r 1) d ε)
    (hy : Circulation (V.press hv) R.office m₀ m d ε)
    (hs : Spacious (V.press hv) R.office m₀ m (C₀+|V.addWidth|) d)
    (hm : EnoughFor v₀ (Fintype.card T.Loc) m π₀ (R.office.raw 0) d (m₀*(C₀+|V.addWidth|)))

def miss {J : Type} [Fintype J] [DecidableEq J]
    (X₀ : History K (Pick ν n) A) (l m : ℕ) (r₀ : J → ℕ) (sym : J → Fin (n+1))
    (paid : α → Gal(K/ℚ) → ℕ → J → Prop) (X : Tensor.RowData K J) (i : Fin ν) :=
  forecast (T:=T) G paid X (R.office.total m X₀) -
    R.office.increase X₀ l m r₀ (offer G Y i sym paid X)

include hx' in
omit [Nonempty A] [DecidableEq A] [Nonempty J] in
lemma rev_quote (hl : l < m₀) (i c₀ : Fin ν) :
    R.office.increase X₀ l m (Sum.elim r₀ 0)
      (offer G Y i (Sum.elim sym 0) (paid₁ i) (X₁ i)) =
    changeBy R.C (Bridge.join (R.office.sectionAt X₀ l r₀ (symbols i sym))
      (R.office.sectionAt X₀ l 0 (nullSym (J:=J) c₀))) X₀.mat
      (backwardsMat X.mat (R₁ i)) m R.top (raised R.floor X₀.depth) (downPair h₁ X.depth) := by
  rw [Office.invoice]
  change changeBy R.C (R.office.sectionAt X₀ l (Sum.elim r₀ 0) (symbols i (Sum.elim sym 0)))
    X₀.mat (X₁ i).mat m R.top (raised R.floor X₀.depth) (X₁ i).depth = _
  rw [split_section,R.fixed_section hl i c₀,hx'.mat,hx'.depth]

include hx hx' hn hr hc hb ht hy hs hm in
lemma joint [LocallyFiniteOrderBot J] [NeZero ν] (pr : Profiles) :
    ∑ i, (R.miss X₀ l m r₀ sym paid X i +
      R.miss X₀ l m (Sum.elim r₀ 0) (Sum.elim sym 0) (paid₁ i) (X₁ i) i) ≤
      Fintype.card (Fin ν) *
        (netError ν R.office J h₁ (m₀*g₀.r 1) d ε + Fintype.card J*(h₁*a₁)) := by
  have h := V.exam_net hv hx hx'.exam hn hr hc hb ht hy hs hm pr 0
  have hj : (Fintype.card (Fin ν):ℝ)*(Fintype.card J*(h₁*a₁)) =
      ∑ _ : Fin ν, Fintype.card J*(h₁*a₁) := by simp [nsmul_eq_mul]
  rw [mul_add,hj]
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold miss
  rw [R.rev_quote hx' (by omega) i 0,Office.invoice]
  have hf := V.forecasts (O:=R.office) (X₀:=X₀) hx' i m
  rw [sub_add_sub_comm,sub_add_eq_add_sub]
  exact sub_le_sub_right hf _

end Ladder
end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The selected level gives a candidate with the lower price at the prescribed forward matrix.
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

variable {J : Type} [Fintype J] [LinearOrder J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open OrderTriple.Polar OrderTriple.Polar.Slips OrderTriple.Polar.Bridge
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Nonempty J] 
  {β : Type} [Fintype β]
  {X₀ : History K (Pick ν n) A} {Y₀ : Tensor.RowData K A} {L₀ : Register K A β}
  {k : ℕ} {D₀ : ℝ}
variable {B₁ : Matrix J J (𝓞 K)} {R₁ : Fin ν → Matrix J J (𝓞 K)}
  {π₀ : Fin ν → J → ℕ} {u : J → ℝ} {h₁ : ℝ}
variable {X₁ : Fin ν → Tensor.RowData K (J ⊕ J)}
    {paid₁ : Fin ν → α → Gal(K/ℚ) → ℕ → J ⊕ J → Prop}
    {a₁ : ℝ}
namespace Ladder
variable {V} (R : Ladder V)
variable (hx : Carries (V.press hv) R.office g₀ (C₀+|V.addWidth|) l k X₀ Y₀ L₀)
    (hx' : Returnable Y G v₀ g₀ C₀ R.reserve h₁ a₁ r₀ sym paid X R₁ π₀ X₁ paid₁)
    (hn : l+1+k = m₀) (hr : ∀ j, r₀ j ≤ 1) (hc : 0 ≤ C₀)
    (hb : ∀ j, |setting G Y r₀ sym R.reserve j| ≤ C₀)
    (ht : SwingRoom R.office h₁ (m₀*g₀.r 1) d ε)
    (hy : Circulation (V.press hv) R.office m₀ m d ε)
    (hs : Spacious (V.press hv) R.office m₀ m (C₀+|V.addWidth|) d)
    (hm : EnoughFor v₀ (Fintype.card T.Loc) m π₀ (R.office.raw 0) d (m₀*(C₀+|V.addWidth|)))
variable {N : ℕ} {μ : Fin N → ℕ} {η₁ : ℝ}
  (s₀ : Selected R.office (V.menu v₀ (Sum.elim r₀ (0:J → ℕ)) g₀ C₀ R.reserve) μ m₀ η₁)

def exposure (R : Ladder V) (J : Type) [Fintype J] (g₀ : Rate)
    (d ε h₁ a₁ η₁ : ℝ) :=
  netError ν R.office J h₁ (m₀*g₀.r 1) d ε + Fintype.card J*(h₁*a₁) +
    Fintype.card (J ⊕ J)*η₁

omit [Nonempty J] [LinearOrder J] [Fintype J] [NeZero q] in
lemma split_reserve (hr : ∀ j, r₀ j ≤ 1) : ∀ j, Sum.elim r₀ (0:J → ℕ) j ≤ 1 := by
  rintro (i|i)
  · exact hr i
  exact Nat.zero_le _

include hx' hr hc hb ht hv in
lemma select_forward [LocallyFiniteOrderBot J] [NeZero N] [NeZero ν] (pr : Profiles)
    (hrv : |R.reserve| ≤ C₀+|V.addWidth|)
    (hcir : ∀ i, Circulation (V.press hv) R.office m₀ (μ i) d ε)
    (hsp : ∀ i, Spacious (V.press hv) R.office m₀ (μ i) (C₀+|V.addWidth|) d)
    (hroom : ∀ i, EnoughFor v₀ (Fintype.card T.Loc) (μ i) π₀ (R.office.raw 0) d
      (m₀*(C₀+|V.addWidth|))) :
    ∃ i, (𝔼 j, R.miss s₀.priming s₀.l (μ j) r₀ sym paid X i) ≤
      R.exposure J g₀ d ε h₁ a₁ η₁ := by
  have ha := V.allowed (O:=R.office) (g₀:=g₀) (C₀:=C₀) hv (split_reserve hr)
  obtain ⟨β,_,Y₀,L₀,hx⟩ := s₀.realize ha (split_reserve hr) hrv
  refine pick_average _ (fun i j => R.miss s₀.priming s₀.l (μ j)
    (Sum.elim r₀ 0) (Sum.elim sym 0) (paid₁ i) (X₁ i) i) ?_ ?_
  · intro i
    exact R.joint hv hx hx' s₀.size hr hc hb ht (hcir i) (hsp i) (hroom i) pr
  intro i
  simp only [miss,neg_sub]
  exact V.upper s₀ (hx'.back i) i

end Ladder
end Terrace

end OrderTriple.Placement
end
