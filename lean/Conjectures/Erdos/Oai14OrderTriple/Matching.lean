import Conjectures.Erdos.Oai14OrderTriple.GramRows
import Conjectures.Erdos.Oai14OrderTriple.Selection

/-
SPDX-License-Identifier: Apache-2.0
Current mesh cells on a candidate occupy disjoint intervals modulo the sweep period.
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

variable (c₀ : Fin ν)
def live (l : ℕ) (c₀ : Fin ν) (j : α) :=
  G.part (Z.anchor (blocks T K α n ν (V.level l) + c₀.val) + G.first j) j

lemma level_lt (V : Terrace F Z G Y ρ L ξ ν m₀) (hl : l < m₀) : V.level l < m₀ := by
  unfold level; omega

lemma live_lands (hl : l < m₀) (j : α) :
    Lands Z (blocks T K α n ν (V.level l)) (blocks T K α n ν (V.level l)+ν)
      (V.live l c₀ j) := by
  have ha := V.lane_bound (V.level_lt hl) (c₀,0)
  refine ⟨_,Nat.le_add_right _ _,Nat.add_lt_add_left c₀.isLt _,ha,_,Z.zero_target,
    le_add_of_nonneg_right (G.first_ge _),?_⟩
  unfold live Arc.endPt Mesh.part
  simp only [Slots.anchor]
  linarith only [G.ends j,V.room.total,Z.pos]

lemma live_apart (hl : l < m₀) {i j : α} (hi : i < j) :
    ¬ Overlaps p₀ (V.live l c₀ i) (V.live l c₀ j) := by
  have ha : 1 ≤ N₀ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ne_of_gt (Nat.zero_lt_of_lt (V.lane_bound (V.level_lt hl) (c₀,0))))
  have hp := (sector_mono Z.pos ha).trans Z.cover
  simp only [sector,Nat.cast_one] at hp
  have he : G.first i + G.step i ≤ G.first j :=
    prefix_order (fun t => (G.pos t).le) (mem_univ i) hi
  rintro ⟨y,y',h₁,h₂,h₃,h₄,k,k',hk⟩
  simp only [live,Arc.endPt,Mesh.part] at h₁ h₂ h₃ h₄
  rcases le_or_gt k k' with h|h
  · have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (log_nonneg
      (show (1:ℝ) ≤ p₀.val by exact_mod_cast p₀.property.one_lt.le))
    linarith only [h₂,h₃,hk,he,hm]
  · have hm := mul_le_mul_of_nonneg_right
      (show (k':ℝ)+1 ≤ k by exact_mod_cast h)
      (log_nonneg (show (1:ℝ) ≤ p₀.val by exact_mod_cast p₀.property.one_lt.le))
    linarith only [h₁,h₄,hk,hm,G.ends j,G.first_ge i,hp,V.room.total,Z.pos]

lemma live_legal (hl : l < m₀) : Sweep.Legal p₀ (V.live l c₀) := by
  apply Sweep.Legal.of_lands (V.live_lands c₀ hl)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact V.live_apart c₀ hl h
  · exact fun he => V.live_apart c₀ hl h he.symm

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The common strips each contribute one usable layer and have no multiplicities.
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

abbrev Prior (l : ℕ) := Σ k, ↥((V.old (V.level l) k).toFinset)
def previous (l : ℕ) (u : V.Prior l) := u.2.val

lemma previous_mem (u : V.Prior l) : V.previous l u ∈ V.old (V.level l) u.1 :=
  Multiset.mem_toFinset.mp u.2.property

lemma previous_lands (hl : l < m₀) (u : V.Prior l) :
    Lands Z (blocks T K α n ν (V.level l)+ν) (blocks T K α n ν (V.level l+1))
      (V.previous l u) :=
  (V.stamped _ (V.level_lt hl)).puts _ _ (V.previous_mem u)

lemma previous_legal (hl : l < m₀) : Sweep.Legal p₀ (V.previous l) := by
  apply Sweep.Legal.of_lands (V.previous_lands hl)
  rintro ⟨i,e,he⟩ ⟨j,f,hf⟩ hij hh
  obtain ⟨rfl,rfl⟩ := (V.stamped _ (V.level_lt hl)).apart
    (Multiset.mem_toFinset.mp he) (Multiset.mem_toFinset.mp hf) hh
  exact hij rfl

def advance (_V : Terrace F Z G Y ρ L ξ ν m₀) := ∑ k : Key T K, difference G P₀ Y n k

lemma prior_total (hl : l < m₀) : ∑ u, (V.previous l u).w = V.advance := by
  rw [Fintype.sum_sigma,advance]
  refine sum_congr rfl fun i _ => ?_
  rw [← V.span _ (V.level_lt hl) i]
  let m := V.old (V.level l) i
  change ∑ u : ↥m.toFinset, u.val.w = spanOf m
  rw [← attach_eq_univ,Finset.sum_attach]
  change (m.toFinset.val.map Arc.w).sum = (m.map Arc.w).sum
  have hn : m.Nodup := (V.stamped _ (V.level_lt hl)).once i
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hn]

lemma slab_size (hl : l < m₀) (u : Pick ν n) :
    (V.press hv).size l u =
      ((∑ k : Key T K, G.width (Y u.2.val k)) + V.advance) / finrank ℚ K := by
  unfold press advance
  simp only [amount,slab,Pi.add_apply,map_add,Fintype.sum_prod_type,
    V.span _ (V.level_lt hl),current,pattern_span,sum_add_distrib]

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Add the automatic layer of every filler to a candidate's priced layers.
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

def now (l : ℕ) (c₀ : Fin ν) (tag paid : α → Gal(K/ℚ) → ℕ → J → Prop) : Register K J α :=
  ⟨V.live l c₀,tag,paid⟩

def credit (G : Mesh α) (paid : α → Gal(K/ℚ) → ℕ → J → Prop) (j : J) :=
  ∑ a, ∑ σ, ∑ k ∈ range (Fintype.card T.Loc), G.step a * (if paid a σ k j then 1 else 0)

def includes (l : ℕ) (c₀ : Fin ν) (tag paid : α → Gal(K/ℚ) → ℕ → J → Prop) :
    Register K J (α ⊕ V.Prior l) where
  arc := Sum.elim (V.live l c₀) (V.previous l)
  tag := Sum.elim tag (fun u σ k _ => σ = u.1.2 ∧ k = 0)
  paid := Sum.elim paid (fun u σ k _ => σ = u.1.2 ∧ k = 0)

omit [Fintype J] in
lemma includes_discount (hl : l < m₀) (j : J) :
    (V.includes l c₀ tag paid).discount (Fintype.card T.Loc) j =
      credit (T:=T) G paid j + V.advance := by
  rw [← V.prior_total hl,Register.discount,yieldSum,Fintype.sum_sum_type]
  congr 1
  apply sum_congr rfl
  intro u _
  have he : 0 < Fintype.card T.Loc := Fintype.card_pos
  simp only [Register.layer,includes,Sum.elim_inr]
  rw [sum_eq_single u.1.2]
  · simp [mul_ite,he]
  · intro σ _ hs
    simp [hs]
  · simp

omit [Fintype J] in
lemma includes_legal (hl : l < m₀) :
    Sweep.Legal p₀ (V.includes l c₀ tag paid).arc :=
  (V.live_legal c₀ hl).sum (V.previous_legal hl)
    (fun i j => (V.live_lands c₀ hl i).before (V.previous_lands hl j))

lemma includes_applies (h : (V.now l c₀ tag paid).Applies v₀ (Fintype.card T.Loc) X) :
    (V.includes l c₀ tag paid).Applies v₀ (Fintype.card T.Loc) X := by
  rintro (a|a) σ k j hk ht
  · exact h a σ k j hk ht
  · refine ⟨Pi.single j 1,by simp,?_,fun _ _ => ht⟩
    intro i hij hi
    exact (hi (Pi.single_eq_of_ne hij _)).elim

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
A sweep can charge its ordinary deductions and a surplus on disjoint slots.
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
variable [DecidableEq J] {Y₀ : Tensor.RowData K J} {L : Register K J α}
  {p₀ : Focus Z (Sum.elim L.arc G) n H}
  {δ : J → β → Gal(K/ℚ) → ℕ → ℝ} {ρ₀ : J → γ → ℝ}

def Surplus (p₀ : Focus Z (Sum.elim L.arc G) n H)
    (δ : J → β → Gal(K/ℚ) → ℕ → ℝ) (M : γ → ℕ) (ρ₀ : J → γ → ℝ)
    (E : Bill Z.series (floorEnv P)) (Y₀ : Tensor.RowData K J) (z u : J → ℝ) :=
  ∀ (j : J) (i : Fin q) (D : Bill Z.series (floorEnv P)), E ≤ D →
    (∀ k, Y₀.rank k < Y₀.rank j → taps P Y₀.mat u Z.series (k,i) ≤ D) →
    ∀ (W : World Z.series) (x : W.Val (fun _ => Points P)), W.Sees D x →
      (∀ y τ k, k < n → 0 < δ j y τ k →
        (p₀.medium (.inr y) τ k).sees p₀.T W I (z j+δ j y τ k)
          (fun a w => row P Y₀.mat i j (x a w))) ∧
      (∀ r, 0 < ρ₀ j r → W.At (up (z j+ρ₀ j r))
        (fun a w => modO (M r) (row P Y₀.mat i j (x a w))))

omit [DecidableEq J] [Fintype α] [Fintype β] [Fintype γ] in
lemma add_coupons (hp : (survey P m H Y₀.mat z).read Z ≤ E)
    (ha : L.Applies v n Y₀) (hs : L.Supplies v n P H)
    (hd : Respects Y₀.depth u) (hi : z j ≤ u j) (hu : u j ≤ H)
    (R : Residual Y₀.mat u w len) (hr : R.rank = Y₀.rank)
    (hx : Surplus p₀ δ M ρ₀ E Y₀ z u)
    (D : Bill Z.series (floorEnv P)) (he : E ≤ D) (ho : ordered Z.series P R j i D) :
    coupons p₀ (Sum.elim (L.layer j (u j-z j)) (δ j)) M (ρ₀ j) D Y₀.mat i j (z j) := by
  intro W x hh
  have h₁ := Register.offers ha hs R hr hd p₀.ready.pos (hp.trans he) ho hi hu W x hh
  have h₂ := hx j i D he (fun k hk => ho k (by rw [hr]; exact hk)) W x hh
  refine ⟨?_,h₂.2⟩
  rintro (a|a) τ k hk hδ
  · exact h₁ a τ k hk hδ p₀.ready p₀.orders _ (p₀.shift (.inl a))
  · exact h₂.1 a τ k hk hδ

def savings (G : β → Arc) (n : ℕ) (δ : J → β → Gal(K/ℚ) → ℕ → ℝ)
    (M : γ → ℕ) (ρ₀ : J → γ → ℝ) (j : J) :=
  reduced K M (ρ₀ j) + yieldSum G n (δ j)

omit [DecidableEq J] [Fintype J] in
lemma extra_price :
    reduced K M (ρ₀ j) + yieldSum (Sum.elim L.arc G) n
      (Sum.elim (L.layer j (u j-z j)) (δ j)) =
      (u j-z j)*L.discount n j + savings G n δ M ρ₀ j := by
  rw [← L.yield_layer,savings]
  simp only [yieldSum,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  ring

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Sweep cost with the combined deductions for all candidates.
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
variable [DecidableEq J] {Y₀ : Tensor.RowData K J} {L : Register K J α}
  {p₀ : Focus Z (Sum.elim L.arc G) n H}
  {δ : J → β → Gal(K/ℚ) → ℕ → ℝ} {ρ₀ : J → γ → ℝ}

structure Limits (v : FinPlace K) (n m : ℕ) (u z : J → ℝ)
    (δ : J → β → Gal(K/ℚ) → ℕ → ℝ) (M : γ → ℕ) (r₀ : γ) (ρ₀ : J → γ → ℝ)
    (Y₀ : Tensor.RowData K J) (t d : ℝ) : Prop where
  jet (j y r k) : k < n → δ j y r k ∈ Set.Icc 0 (u j-z j)
  heat (j r) : ρ₀ j r ∈ Set.Icc 0 (u j-z j)
  skip (j : J) : ρ₀ j r₀ = 0
  modulus : M r₀ = v.resPrime.val^n
  pair : Pairwise (fun i j => (M i).Coprime (M j))
  coprime (j r) : 0 < ρ₀ j r → m.Coprime (M r)
  size (j σ) : ModO.repConstant (RingOfIntegers.basis K) * ∏ r, (M r : ℝ) ≤
        exp (t+Y₀.len σ j+d-log m)

lemma extended [∀ r, NeZero (M r)]
    (eq : Equipped Y₀ L P v n m H t d)
    (hd : Respects Y₀.depth u) (hs : ∀ j, 0 ≤ z j)
    (hi : ∀ j, z j ≤ u j) (hu : ∀ j, u j ≤ H)
    (hp : (survey P m H Y₀.mat z).read Z ≤ E)
    (hc : Limits v n m u z δ M r₀ ρ₀ Y₀ t d)
    (hx : Surplus p₀ δ M ρ₀ E Y₀ z u) :
    Surveyed Z P (eq.valid.residual hd eq.nonnegative) m H d z
      (fun j => (u j-z j)*L.discount n j + savings G n δ M ρ₀ j) E where
  modulus := eq.modulus
  prior := hp
  size := eq.envelope
  length := eq.length
  pos := hs
  inc := hi
  ceiling := hu
  pays := by
    intro j i D he ho
    rw [← extra_price]
    refine fixed_earn eq.unram eq.coprime (reached_at (hp.trans he) ho (hu j))
      (hs j) (hi j) (hu j) eq.pos ?_ (hc.heat j) (hc.skip j) hc.modulus hc.pair
      (hc.coprime j) (hc.size j) (add_coupons hp eq.applies eq.supplies hd (hi j) (hu j)
        _ rfl hx D he ho)
    rintro (x|x) σ k hk
    · exact L.layer_depth (hi j) j x σ k
    · exact hc.jet j x σ k hk

omit [DecidableEq J] in
lemma new_due :
    due K I q m (fun σ => raised t (Y₀.len σ)) d z u
      (fun j => (u j-z j)*L.discount n j + savings G n δ M ρ₀ j) =
      q*I.mass*∑ j, ((u j-z j)*(width Y₀ L n m t j + Tensor.toll K d) -
        savings G n δ M ρ₀ j) := by
  refine congrArg (q*I.mass*·) (sum_congr rfl fun j _ => ?_)
  simp only [raised,sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,
    width,Tensor.toll,Tensor.slope]
  ring

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Perform the bounded perturbations without changing a prior relation.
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
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
variable {R₀ B : Matrix J J (𝓞 K)} {S : J → Prop} {τ : Gal(K/ℚ)}
  {x y : J → 𝓞 K}
variable {p : ℕ} {π₀ : J → ℕ}

structure Tuned (A₀ R₀ : Matrix J J (𝓞 K)) (π₀ : J → ℕ) (V : Finset J) : Prop where
  lower : R₀.IsLowerTriangular
  diag (i : J) : R₀ i i = (π₀ i:𝓞 K)
  spare (i : J) : i ∉ V → R₀ i = A₀ i
  close (i j : J) : ∃ k : ℕ, k ≤ finrank ℚ K ∧ R₀ i j = A₀ i j + (k:𝓞 K)
  relations (i : J) : i ∈ V → ∃ x, Relation (π₀ i) R₀ i x

lemma tune (ha : A₀.IsLowerTriangular) (ht : ∀ i, A₀ i i = (π₀ i:𝓞 K))
    (hp : ∀ i, (π₀ i).Prime) (he : ∀ i, finrank ℚ K < π₀ i)
    (hc : Pairwise fun i j => (π₀ i).Coprime (π₀ j)) (V : Finset J) :
    ∃ R₀, Tuned A₀ R₀ π₀ V := by
  induction V using Finset.induction_on_max with
  | empty =>
    exact ⟨A₀,ha,ht,fun _ _ => rfl,fun _ _ => ⟨0,Nat.zero_le _,by simp⟩,by simp⟩
  | insert i V hi ih =>
    obtain ⟨R,hR⟩ := ih
    have hn : i ∉ V := fun h => (hi i h).false
    let L := univ.filter (· < i)
    have hu (j : J) (hj : j ∈ L) : IsUnit (modO (π₀ i) (R j j)) := by
      rw [hR.diag]
      exact Shaping.Batch.unit_mod (hc (mem_filter.mp hj).2.ne)
    obtain ⟨x,e,hx⟩ := backwards (hp i) (he i) hR.lower (R i) L hu
    let M := R.updateRow i (adjustRow (R i) e)
    have hz (k : J) (hk : i ≤ k) : e k = 0 := (hx.1 k (by simp [L,hk.not_gt])).2
    refine ⟨M,?_,?_,?_,?_,?_⟩ <;> unfold M
    · intro j k h
      change j < k at h
      by_cases heq : j=i
      · subst j
        rw [updateRow_self,adjustRow,hz _ h.le,hR.lower h]
        simp
      rw [updateRow_ne heq]
      exact hR.lower h
    · intro k
      by_cases heq : k=i
      · subst k; simp [adjustRow,hz _ le_rfl,hR.diag]
      rw [updateRow_ne heq,hR.diag]
    · intro k hk
      obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_insert.mpr hk)
      exact (updateRow_ne h₁).trans (hR.spare k h₂)
    · intro j k
      by_cases h : j=i
      · subst j; refine ⟨e k,hx.2.1 k,?_⟩
        rw [updateRow_self,adjustRow,hR.spare i hn]
      rw [updateRow_ne h]
      exact hR.close j k
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨x+Pi.single _ 1,relation_step hR.lower (hR.diag _) hx⟩
      obtain ⟨y,hy⟩ := hR.relations j hj
      refine ⟨y,hy.diag,hy.past,hy.valid,fun k => ?_⟩
      rw [preserve (hy.past i (hi j hj))]
      exact hy.zero _

end OrderTriple.Polar
end
