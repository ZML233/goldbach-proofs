import Conjectures.Erdos.Oai14OrderTriple.Matching
import Conjectures.Erdos.Oai14OrderTriple.Selection2

/-
SPDX-License-Identifier: Apache-2.0
A mesh cell carries exactly as many guaranteed layers as its number of selected leaves.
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
variable {J : Type} [Fintype J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {tag paid : α → Gal(K/ℚ) → ℕ → J → Prop}
open scoped Matrix

def layers (Y : ℕ → Pattern T K α) (d : ℕ) (u : α) (σ : Gal(K/ℚ)) :=
  (univ.filter fun i => u ∈ Y d (i,σ)).card

def active (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (u : α) (σ : Gal(K/ℚ)) (k : ℕ) (j : J) :=
  k < layers Y (sym j).val u σ

lemma live_marked (s : Fin (n+1)) {u : α} {σ : Gal(K/ℚ)} {k : ℕ}
    (h : k < layers Y s.val u σ) : V.marked l (c₀,s) (V.live l c₀ u) σ k := by
  obtain ⟨r,hr,he⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  refine ⟨fun i => if i ∈ r then 1 else 0,by simp [he],fun i => ?_⟩
  by_cases hi : i ∈ r
  · refine Or.inr ⟨by simp [hi],Multiset.mem_add.mpr (Or.inl ?_)⟩
    exact Multiset.mem_map.mpr ⟨u,(mem_filter.mp (hr hi)).2,rfl⟩
  · exact Or.inl (by simp [hi])

lemma old_marked (s : Pick ν n) (u : V.Prior l) :
    V.marked l s (V.previous l u) u.1.2 0 := by
  refine ⟨fun i => if i = u.1.1 then 1 else 0,by simp,fun i => ?_⟩
  by_cases hi : i = u.1.1
  · subst i
    exact Or.inr ⟨by simp,Multiset.mem_add.mpr (Or.inr (V.previous_mem u))⟩
  · exact Or.inl (by simp [hi])

omit [Fintype J] in
lemma includes_marked {sym : J → Fin (n+1)} (u : α ⊕ V.Prior l) (σ : Gal(K/ℚ)) (k : ℕ) (j : J)
    (h : (V.includes l c₀ (active Y sym) paid).tag u σ k j) :
    V.marked l (c₀,sym j) ((V.includes l c₀ (active Y sym) paid).arc u) σ k := by
  cases u with
  | inl u => exact V.live_marked _ h
  | inr u =>
    change σ = u.1.2 ∧ k = 0 at h
    obtain ⟨rfl,rfl⟩ := h
    exact V.old_marked _ u

omit [Fintype J] in
lemma includes_region (hl : l < m₀) (u : α ⊕ V.Prior l) :
    V.region l ((V.includes l c₀ tag paid).arc u) := by
  refine ⟨hl,?_⟩
  cases u with
  | inl u =>
    apply (V.live_lands c₀ hl u).mono le_rfl
    rw [blocks_step]
    exact scaffold_le
  | inr u => exact (V.previous_lands hl u).mono (Nat.le_add_right ..) le_rfl

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Every common filler adds equally to the log lengths and to the discounts.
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
variable {J : Type} [Fintype J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {tag paid : α → Gal(K/ℚ) → ℕ → J → Prop}
open scoped Matrix

def enlarged (X : Tensor.RowData K J) (d : ℝ) : Tensor.RowData K J :=
  { X with size := raised d X.size, len := fun σ => raised d (X.len σ) }

lemma enlarged_valid [DecidableEq J] (h : X.Valid) (d : ℝ) : (enlarged X d).Valid where
  unit := h.unit
  diag := h.diag
  tri := h.tri
  norm σ j := by
    simp only [enlarged,energy_shift]
    rw [raised,mul_add,exp_add]
    exact mul_le_mul_of_nonneg_left (h.norm σ j) (exp_pos _).le

def addWidth := V.advance / finrank ℚ K
def wager (G : Mesh α) (Y : ℕ → Pattern T K α) (s : Fin (n+1)) :=
  ∑ k, G.width (Y s.val k)
def rateOf (G : Mesh α) (paid : α → Gal(K/ℚ) → ℕ → J → Prop)
    (X : Tensor.RowData K J) (j : J) :=
  (∑ σ, X.len σ j) - credit (T:=T) G paid j

omit [Fintype J] in
lemma quote_rate (hl : l < m₀) :
    Tensor.slope (enlarged X V.addWidth) (V.includes l c₀ tag paid) (Fintype.card T.Loc) =
      rateOf (T:=T) G paid X := by
  have hp : (finrank ℚ K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  ext j
  simp only [Tensor.slope,V.includes_discount hl,rateOf,enlarged,raised,addWidth,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,Embeddings.card,mul_div_cancel₀ _ hp]
  ring

omit [Fintype J] in
lemma quote_size (hl : l < m₀) (r : J → ℕ) (sym : J → Fin (n+1))
    (h : ∀ j, X.size j = -(r j:ℝ)*d + wager G Y (sym j) / finrank ℚ K) (j : J) :
    (enlarged X V.addWidth).size j = -(r j:ℝ)*d + (V.press hv).size l (c₀,sym j) := by
  simp only [enlarged,raised,h,V.slab_size hv hl,addWidth,wager]
  ring

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Unshifted conditions suffice for admission to the selected stage.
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
variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix

def offer (G : Mesh α) (_Y : ℕ → Pattern T K α) (c₀ : Fin ν) (sym : J → Fin (n+1))
    (paid : α → Gal(K/ℚ) → ℕ → J → Prop) (X : Tensor.RowData K J) : Act K (Pick ν n) J where
  sym j := (c₀,sym j)
  mat := X.mat
  depth := X.depth
  score := rateOf (T:=T) G paid X

structure Entry (G : Mesh α) (Y : ℕ → Pattern T K α)
    (v₀ : FinPlace K) (r₀ : J → ℕ) (g₀ : Rate) (C₀ d : ℝ)
    (sym : J → Fin (n+1)) (paid : α → Gal(K/ℚ) → ℕ → J → Prop)
    (X : Tensor.RowData K J) : Prop where
  valid : X.Valid
  height (j : J) : X.depth j ∈ Set.Icc 0 (g₀.r 1)
  length (j : J) (σ) : |X.len σ j| ≤ C₀
  determinants : ∑ j, ∑ σ, X.len σ j = ∑ j, finrank ℚ K * X.size j
  mass : ∑ j, credit (T:=T) G paid j = ∑ j, wager G Y (sym j)
  size (j : J) : X.size j = -(r₀ j:ℝ)*d + wager G Y (sym j) / finrank ℚ K
  eligible (u : α) (σ) (k : ℕ) (j : J) : k < Fintype.card T.Loc → paid u σ k j →
    Leads v₀ σ X.mat X.rank X.depth j (active Y sym u σ k)

lemma equalize (h : Entry G Y v₀ r₀ g₀ C₀ O.reserve sym paid X) :
    (offer G Y c₀ sym paid X).equalMean O r₀ := by
  simp only [Act.equalMean,offer,rateOf,Fintype.expect_eq_sum_div_card
    ]
  rw [sum_sub_distrib,h.determinants,h.mass,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hp : (finrank ℚ K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [h.size,mul_add,mul_div_cancel₀ _ hp,Office.penalty]
  ring

lemma authorize (hl : l < m₀) (h : Entry G Y v₀ r₀ g₀ C₀ O.reserve sym paid X)
    (hr : ∀ j, r₀ j ≤ 1) :
    Authorized (V.press hv) O r₀ g₀ (C₀+|V.addWidth|) l (offer G Y c₀ sym paid X)
      (enlarged X V.addWidth) (V.includes l c₀ (active Y sym) paid) where
  bool := hr
  equal := equalize h
  valid := enlarged_valid h.valid _
  mat := rfl
  depth := rfl
  height := h.height
  size := V.quote_size hv hl r₀ sym h.size
  price := V.quote_rate hl
  bound j σ := by
    rw [add_comm C₀]
    exact (abs_add_le ..).trans (add_le_add le_rfl (h.length j σ))
  legal := by
    change Sweep.Legal v₀.resPrime _
    rw [hv]
    exact V.includes_legal hl
  applies := V.includes_applies (X:=X) h.eligible
  region := V.includes_region hl
  marked := V.includes_marked

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Allow every admissible integral test at every candidate.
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
variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix

def menu (v₀ : FinPlace K) (r₀ : J → ℕ) (g₀ : Rate) (C₀ d : ℝ) : Menu K (Pick ν n) J where
  defaultSym := (⟨0,V.nonempty⟩,0)
  reserve := r₀
  allowed _ a := ∃ c₀ : Fin ν, ∃ sym : J → Fin (n+1),
    ∃ paid : α → Gal(K/ℚ) → ℕ → J → Prop, ∃ X : Tensor.RowData K J,
      Entry G Y v₀ r₀ g₀ C₀ d sym paid X ∧ a = offer G Y c₀ sym paid X

lemma allowed (hr : ∀ j, r₀ j ≤ 1) :
    Allowed (V.press hv) O g₀ (C₀+|V.addWidth|) (V.menu v₀ r₀ g₀ C₀ O.reserve) m₀ := by
  rintro l hl a ⟨c₀,sym,paid,X,h,rfl⟩
  exact ⟨α ⊕ V.Prior l,inferInstance,_,_,V.authorize hv hl h hr⟩

variable [Nonempty J] [NeZero q] {N : ℕ} {μ : Fin N → ℕ}
lemma upper (s : Selected O (V.menu v₀ r₀ g₀ C₀ O.reserve) μ m₀ ε)
    (h : Entry G Y v₀ r₀ g₀ C₀ O.reserve sym paid X) (c₀ : Fin ν) :
    (𝔼 i, (O.increase s.priming s.l (μ i) r₀ (offer G Y c₀ sym paid X) -
      ∑ j, X.depth j * (O.net 0 (μ i) + (𝔼 j, s.priming.score j) +
        rateOf (T:=T) G paid X j))) ≤ Fintype.card J * ε :=
  s.upper (a:=offer G Y c₀ sym paid X) ⟨_,_,_,_,h,rfl⟩ (equalize h)

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Sufficient scalar conditions for choosing the level in a terrace.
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
variable {v₀ : FinPlace K} (hv : v₀.resPrime = p₀)
variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix
open Degree
variable {N : ℕ} {a₀' : ℝ}

def prefixList (D N : ℕ) := fun i : Fin N => D^(i.val+1)

structure Requirements (R : Ladder V) (v₀ : FinPlace K) (N : ℕ)
    (g₀ : Rate) (C₀ d z ε : ℝ) : Prop where
  ready (i : Fin N) : R.ReadyPack v₀ (i.val+1) d z ε
  room (i : Fin N) (l k o : ℕ) : l+k+o ≤ m₀ →
    ∀ y : ℝ, |y| ≤ (l+k:ℕ)*(C₀+|V.addWidth|) →
    0 ≤ R.office.raw o+y ∧ log (prefixList D N i) ≤ R.office.raw o+y+V.overhead ∧
      ModO.repConstant (RingOfIntegers.basis K) * (p₀.val:ℝ)^(Fintype.card T.Loc) ≤
        exp (R.office.raw o+y+V.overhead-log (prefixList D N i))
  low : g₀.r 6000 ≤ R.floor
  high : R.floor + m₀*g₀.r 1 ≤ R.top
  size : (m₀:ℝ) ≤ g₀.r 10000
  positive : 0 ≤ Tensor.toll K V.overhead + finrank ℚ K*(R.base+m₀*(C₀+|V.addWidth|))
  reserve : |R.reserve| ≤ C₀+|V.addWidth|

lemma course (pr : Profiles) (bo : Bose) (se : SegreTheory) (hr : ∀ j, r₀ j ≤ 1)
    (h : R.Requirements v₀ N g₀ C₀ d z ε) :
    Tensor.Course (V.press hv) R.office (V.menu v₀ r₀ g₀ C₀ R.reserve) (prefixList D N)
      m₀ g₀ (C₀+|V.addWidth|) V.overhead (V.costError d) V.transition where
  law := V.allowed hv hr
  reserve := hr
  ready i := R.circulate hv pr bo se (h.ready i)
  room i := by
    unfold Spacious
    simp only [press,hv]
    exact h.room i
  advances i := R.progression pr ((h.ready i).range 0 (Nat.zero_le _)).pos
    ((h.ready i).range 0 (Nat.zero_le _)).height _
  low := h.low
  high := h.high
  size := h.size
  positive := h.positive

def strict (R : Ladder V) (g₀ : Rate) (C₀ d a₀' : ℝ) :=
  V.costError d + g₀.r 6000*Tensor.toll K V.overhead +
    g₀.r (-9000000)*(Tensor.toll K V.overhead + finrank ℚ K*(R.base+m₀*(C₀+|V.addWidth|))) <
      -V.costError d + m₀*a₀'

include hv in
lemma play [Nonempty J] [NeZero N] (pr : Profiles) (bo : Bose) (se : SegreTheory)
    (hr : ∀ j, r₀ j ≤ 1) (h : R.Requirements v₀ N g₀ C₀ d z ε)
    (ht : R.strict g₀ C₀ d a₀') :
    Nonempty (Selected R.office (V.menu v₀ r₀ g₀ C₀ R.reserve)
      (prefixList D N) m₀ (a₀'+V.transition)) :=
  (R.course hv pr bo se hr h).select pr ht

end Ladder

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Counting all active layers gives the full unshifted column width.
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
variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix

omit [DecidableEq J] [Fintype J]

omit [Fintype α] in
lemma layers_le {s : ℕ} {u : α} {σ : Gal(K/ℚ)} :
    layers Y s u σ ≤ Fintype.card T.Loc :=
  (card_filter_le _ _).trans (le_of_eq card_univ)

omit [Fintype α] in
lemma layers_sum (s : ℕ) (u : α) (σ : Gal(K/ℚ)) (x : ℝ) :
    (∑ k ∈ range (Fintype.card T.Loc), x * if k < layers Y s u σ then 1 else 0) =
      ∑ i : T.Loc, if u ∈ Y s (i,σ) then x else 0 := by
  have he : (range (Fintype.card T.Loc)).filter (· < layers Y s u σ) =
      range (layers Y s u σ) := by
    ext j
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun h => h.trans_le layers_le
  rw [← mul_sum,← sum_filter,he,sum_const,card_range,← sum_filter,sum_const]
  simp [layers,mul_comm]

lemma active_width (j : J) :
    credit (T:=T) G (active Y sym) j = wager G Y (sym j) := by
  unfold credit wager
  have hw (a : α) (σ : Gal(K/ℚ)) : (∑ k ∈ range (Fintype.card T.Loc), G.step a *
      (if active Y sym a σ k j then (1:ℝ) else 0)) =
      ∑ i : T.Loc, if a ∈ Y (sym j).val (i,σ) then G.step a else 0 := by
    rw [← layers_sum]
    exact sum_congr rfl fun k _ => congrArg (G.step a * ·) (if_congr Iff.rfl rfl rfl)
  simp only [hw]
  rw [Fintype.sum_prod_type]
  unfold Mesh.width
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

omit [LinearOrder α] in
lemma vacant (j : J) :
    credit (T:=T) G (K:=K) (fun _ _ _ _ => False) j = 0 := by simp [credit]

include V in
lemma wager_zero : wager G Y (0 : Fin (n+1)) = 0 := by
  simp [wager,V.room.empty,Mesh.width]

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The identity factor has precisely the score dictated by its reserve offsets.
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
variable {J : Type} [Fintype J] [DecidableEq J] {c₀ : Fin ν} {X : Tensor.RowData K J}
  {paid : α → Gal(K/ℚ) → ℕ → J → Prop} {sym : J → Fin (n+1)} {r₀ : J → ℕ}
  {g₀ : Rate} {C₀ : ℝ} {O : Office K (Pick ν n) q I}
open scoped Matrix

def setting (G : Mesh α) (Y : ℕ → Pattern T K α) (r₀ : J → ℕ)
    (sym : J → Fin (n+1)) (d : ℝ) (j : J) :=
  -(r₀ j:ℝ)*d + wager G Y (sym j) / finrank ℚ K

lemma blank_entry (h : ∀ j, |setting G Y r₀ sym d j| ≤ C₀) :
    Entry G Y v₀ r₀ g₀ C₀ d sym (active Y sym)
      (Tensor.RowData.blank K (setting G Y r₀ sym d)) where
  valid := blank_valid _
  height j := ⟨le_rfl,(g₀.r_pos _).le⟩
  length j _ := h j
  determinants := by
    simp only [Tensor.RowData.blank,sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  mass := sum_congr rfl (fun j _ => active_width j)
  size _ := rfl
  eligible := by
    intro u σ k j _ ha
    refine ⟨Pi.single j 1,by simp,?_,?_⟩
    · exact fun i hi hn => (hn (Pi.single_eq_of_ne hi _)).elim
    intro i hi
    by_cases he : i=j
    · subst i; exact ha
    · exact (hi (by simp [Tensor.RowData.blank,Pi.single_eq_of_ne he])).elim

omit [Fintype J] in
lemma offer_idle :
    offer G Y c₀ sym (active Y sym) (Tensor.RowData.blank K (setting G Y r₀ sym O.reserve)) =
      O.idle r₀ (fun j => (c₀,sym j)) := by
  have hp : (finrank ℚ K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have he : rateOf (T:=T) G (active Y sym)
      (Tensor.RowData.blank K (setting G Y r₀ sym O.reserve)) = O.penalty ∘ r₀ := by
    funext j
    rw [rateOf,active_width]
    simp only [Tensor.RowData.blank,setting,sum_const,card_univ,nsmul_eq_mul,
      Embeddings.card,mul_add,mul_div_cancel₀ _ hp,Function.comp_apply,Office.penalty]
    ring
  unfold offer
  rw [he]
  rfl

lemma idle_auth (hl : l < m₀) (hr : ∀ j, r₀ j ≤ 1)
    (hb : ∀ j, |setting G Y r₀ sym O.reserve j| ≤ C₀) :
    Authorized (V.press hv) O r₀ g₀ (C₀+|V.addWidth|) l
      (O.idle r₀ (fun j => (c₀,sym j)))
      (enlarged (Tensor.RowData.blank K (setting G Y r₀ sym O.reserve)) V.addWidth)
      (V.includes l c₀ (active Y sym) (active Y sym)) := by
  rw [← offer_idle (G:=G) (Y:=Y) (c₀:=c₀) (sym:=sym) (O:=O) (r₀:=r₀)]
  exact V.authorize hv hl (blank_entry hb) hr

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous legality of all mesh arcs on the selected level.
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


def spread (l : ℕ) (y : Fin ν × α) := V.live l y.1 y.2

lemma located (hl : l < m₀) (i : Fin ν) (j : α) :
    let a := blocks T K α n ν (V.level l) + i.val
    Lands Z a (a+1) (V.live l i j) := by
  have ha := V.lane_bound (V.level_lt hl) (i,0)
  refine ⟨_,le_rfl,Nat.lt_succ_self _,ha,_,Z.zero_target,le_add_of_nonneg_right (G.first_ge _),?_⟩
  simp only [live,Arc.endPt,Mesh.part,Slots.anchor]
  linarith only [G.ends j,V.room.total,Z.pos]

lemma rank_apart (hl : l < m₀) {i j : Fin ν} (h : i < j) (a b : α) :
    ¬ Overlaps p₀ (V.live l i a) (V.live l j b) :=
  ((V.located hl i a).mono le_rfl
    (show blocks T K α n ν (V.level l) + i.val + 1 ≤ blocks T K α n ν (V.level l) + j.val by
      omega)).before (V.located hl j b)

lemma spread_legal (hl : l < m₀) : Sweep.Legal p₀ (V.spread l) := by
  apply Sweep.Legal.of_lands (F:=V.spread l) (fun y => V.live_lands y.1 hl y.2)
  rintro ⟨i,a⟩ ⟨j,b⟩ hn
  rcases lt_trichotomy i j with h|rfl|h
  · exact V.rank_apart hl h a b
  · exact (V.live_legal _ hl).apart (i:=a) (j:=b) fun he => hn (by cases he; rfl)
  exact fun he => V.rank_apart hl h b a he.symm

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Subtracting the averaged reverse bound selects a single candidate for all initial segment prices.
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
lemma pick_average [Nonempty J] [Nonempty A] (f g : J → A → ℝ) {x y : ℝ}
    (h : ∀ i, ∑ j, (f j i + g j i) ≤ Fintype.card J*x)
    (h' : ∀ j, (𝔼 i, (-g j i)) ≤ y) :
    ∃ j, (𝔼 i, f j i) ≤ x+y := by
  have hl (i : A) : (𝔼 j, (f j i + g j i)) ≤ x := by
    rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by exact_mod_cast Fintype.card_pos :
      (0:ℝ)<Fintype.card J),mul_comm]
    exact h i
  have he := expect_le (s:=univ) univ_nonempty (fun i _ => hl i)
  rw [expect_comm] at he
  have hg := expect_le (s:=univ) univ_nonempty (fun j _ => h' j)
  have hw := add_le_add he hg
  simp only [← expect_add_distrib,add_neg_cancel_right] at hw
  obtain ⟨i,_,hi⟩ := exists_le_of_expect_le univ_nonempty hw
  exact ⟨i,hi⟩

end OrderTriple.Tensor
end
