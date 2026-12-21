import Conjectures.Erdos.Oai14OrderTriple.DigitRuns

/-
SPDX-License-Identifier: Apache-2.0
Separate slots on the line and modulo the sweep prime, retaining independent completion phases.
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

def boundary (B : ℝ) (a : ℕ) := start B a - B/2
def sector (W : ℝ) (a : ℕ) := (4*a:ℝ)*W
lemma boundary_mono (hB : 0 < B) : Monotone (boundary B) := by
  intro i j hij
  unfold boundary start
  gcongr

def periods (K : Type) [Field K] [NumberField K] (n : ℕ) (P : ℕ → Nat.Primes)
    (p : Nat.Primes) : Option (Fin (n+1)) → ℝ :=
  fun x => x.elim (log p.val) (fun j => ePeriod K (P j))

structure Slots (K : Type) [Field K] [NumberField K] (P : ℕ → Nat.Primes)
    (p : Nat.Primes) (n N : ℕ) (W B τ : ℝ) where
  pos : 0 < W
  big : 10*W ≤ B
  tiny : 0 ≤ τ
  precise : 2*τ ≤ W
  cover : sector W N ≤ log p.val
  size : log p.val ≤ B
  clock : Stamp (periods K n P p) τ B (2*N)

namespace Slots
variable {b : ℕ} (Z : Slots K P₀ p₀ n N₀ W B τ)

def target (W : ℝ) (a : ℕ) (z : ℕ → ℝ) (j : Option (Fin (n+1))) :=
  j.elim (sector W a + W) (fun i => z i)

def point (a : ℕ) (z : ℕ → ℝ) := Z.clock.atRank a (target W a z)

lemma bound (a : ℕ) (z : ℕ → ℝ) :
    start B a ≤ Z.point a z ∧ Z.point a z ≤ start B a+B := Z.clock.bound _ _

lemma gap {z y : ℕ → ℝ} (ha : a < b) : Z.point a z + B ≤ Z.point b y :=
  Z.clock.gap ha

include Z in
lemma fits {z : ℕ → ℝ} (ha : a < N₀) (hz : ∀ i ≤ n, 0 ≤ z i ∧ z i ≤ B) :
    ∀ j : Option (Fin (n+1)), 0 ≤ target W a z j ∧ target W a z j ≤ B := by
  rintro (_|j)
  · have hp := Z.pos
    have ht : (a:ℝ)+1 ≤ N₀ := by exact_mod_cast ha
    have hl := (mul_le_mul_of_nonneg_right ht hp.le)
    change 0 ≤ sector W a+W ∧ sector W a+W ≤ B
    constructor
    · unfold sector; positivity
    have hc := Z.cover.trans Z.size
    unfold sector at hc ⊢
    linarith
  exact hz j.val (Nat.le_of_lt_succ j.isLt)

lemma inner {z : ℕ → ℝ} (ha : a < N₀) (hz : ∀ i ≤ n, 0 ≤ z i ∧ z i ≤ B) (hj : j ≤ n) :
    Hits (2*τ) (ePeriod K (P₀ j)) (Z.point a z) (z j) :=
  Z.clock.phase _ _ (by omega) (Z.fits ha hz) (some ⟨j,by omega⟩)

lemma outer {z : ℕ → ℝ} (ha : a < N₀) (hz : ∀ i ≤ n, 0 ≤ z i ∧ z i ≤ B) :
    Hits (2*τ) (log p₀.val) (Z.point a z) (sector W a+W) :=
  Z.clock.phase _ _ (by omega) (Z.fits ha hz) none

end Slots

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform room for the tree dilation and sweep period in each slot.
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
namespace Slots
variable (Z : Slots K P₀ p₀ n N₀ W B τ) {a' : ℕ}

include Z in
lemma boundary_high (a : ℕ) : W ≤ boundary B a-W := by
  have hb := start_ge Z.clock.pos a
  unfold boundary
  linarith [Z.big,Z.pos]

lemma low (a : ℕ) (z : ℕ → ℝ) (he : -W ≤ shade T i) :
    boundary B a ≤ shade T i + Z.point a z - |2*τ| := by
  rw [abs_of_nonneg (by linarith [Z.tiny]),boundary]
  linarith only [he,(Z.bound a z).1,Z.precise,Z.big,Z.pos]

lemma high (a : ℕ) (z : ℕ → ℝ) (he : shade T i ≤ W) :
    shade T i + (Z.point a z + W) + |2*τ| ≤ boundary B (a+1)-W := by
  rw [abs_of_nonneg (by linarith [Z.tiny]),boundary]
  linarith only [he,(Z.bound a z).2,Z.precise,Z.big,Z.pos,
    start_gap Z.clock.pos (Nat.lt_succ_self a)]

lemma guarded (z : ℕ → ℝ) (he : |shade T i| ≤ W) (ha : j ≤ a) (ha' : a < a')
    (hl : Z.point a z ≤ E.x) (hu : E.endPt ≤ Z.point a z+W) :
    boundary B j ≤ shade T i + E.x - |2*τ| ∧
      shade T i + E.endPt + |2*τ| ≤ boundary B a'-W := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor
  · exact (boundary_mono Z.clock.pos ha).trans
      ((Z.low a z h₁).trans (sub_le_sub (add_le_add le_rfl hl) le_rfl))
  · refine le_trans (add_le_add (add_le_add le_rfl hu) le_rfl) ?_
    exact (Z.high a z h₂).trans
      (sub_le_sub (boundary_mono Z.clock.pos ha') le_rfl)

lemma shifted {z : ℕ → ℝ} (ha : a < N₀) (hz : ∀ i ≤ n, 0 ≤ z i ∧ z i ≤ B) :
    ∃ k : ℕ, sector W a + k*log p₀.val ≤ Z.point a z ∧
      Z.point a z+W ≤ sector W (a+1)+k*log p₀.val := by
  obtain ⟨k,hk⟩ := Z.outer ha hz
  obtain ⟨hr,hs⟩ := abs_le.mp hk
  refine ⟨k,?_,?_⟩
  · linarith only [hr,Z.precise]
  · unfold sector at hs ⊢
    push_cast
    linarith only [hs,Z.precise,Z.pos]
end Slots

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Ordered sectors stay disjoint after arbitrary positive prime-power translations.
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

def Occupies (p : Nat.Primes) (W : ℝ) (a j : ℕ) (E : Arc) :=
  ∃ k : ℕ, sector W a+k*log p.val ≤ E.x ∧ E.endPt ≤ sector W j+k*log p.val

def Overlaps (p : Nat.Primes) (E E' : Arc) :=
  ∃ y y' : ℝ, E.x ≤ y ∧ y < E.endPt ∧ E'.x ≤ y' ∧ y' < E'.endPt ∧
    ∃ k k' : ℕ, y+k*log p.val = y'+k'*log p.val

lemma Overlaps.symm {E' : Arc} (h : Overlaps p E E') : Overlaps p E' E := by
  obtain ⟨y,y',a,b,c,d,k,k',he⟩ := h
  exact ⟨y',y,c,d,a,b,k',k,he.symm⟩

lemma sector_mono (hw : 0 < W) : Monotone (sector W) := by
  intro i j hij
  unfold sector
  gcongr

lemma Occupies.mono {c d : ℕ} (h : Occupies p W a j E) (hw : 0 < W)
    (hc : c ≤ a) (hd : j ≤ d) : Occupies p W c d E := by
  obtain ⟨k,h₁,h₂⟩ := h
  exact ⟨k,(add_le_add (sector_mono hw hc) le_rfl).trans h₁,
    h₂.trans (add_le_add (sector_mono hw hd) le_rfl)⟩

lemma Occupies.disjoint {E' : Arc} {c d : ℕ}
    (h : Occupies p W a j E) (h' : Occupies p W c d E')
    (hw : 0 < W) (hd : sector W d ≤ log p.val) (he : j ≤ c) :
    ¬Overlaps p E E' := by
  obtain ⟨k,hk,hk'⟩ := h
  obtain ⟨l,hl,hl'⟩ := h'
  rintro ⟨y,y',ha,hb,hc,hd',m,m',hm⟩
  have h₀ : 0 ≤ sector W a := by unfold sector; positivity
  have he' := sector_mono hw he
  rcases le_or_gt (k+m) (l+m') with h|h
  · have ht := mul_le_mul_of_nonneg_right (show (k:ℝ)+m ≤ (l:ℝ)+m' by exact_mod_cast h)
      (logp p).le
    linarith only [ht,he',hb,hk',hc,hl,hm]
  have ht := mul_le_mul_of_nonneg_right
    (show (l:ℝ)+m'+1 ≤ (k:ℝ)+m by exact_mod_cast h) (logp p).le
  linarith only [ht,h₀,hd,hd',hl',ha,hk,hm]

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Certificates for a nominal arc that can be consumed by both the digit comparison and the sweep.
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

def Lands (Z : Slots K P₀ p₀ n N₀ W B τ) (a b : ℕ) (E : Arc) :=
  ∃ j : ℕ, a ≤ j ∧ j < b ∧ j < N₀ ∧
    ∃ z : ℕ → ℝ, (∀ i ≤ n, 0 ≤ z i ∧ z i ≤ B) ∧ Z.point j z ≤ E.x ∧ E.endPt ≤ Z.point j z+W

lemma Lands.mono (h : Lands Z a₁ a₂ E) (ha : a₀ ≤ a₁) (hb : a₂ ≤ a₃) :
    Lands Z a₀ a₃ E := by
  obtain ⟨j,hj,hj',hh⟩ := h
  exact ⟨j,ha.trans hj,hj'.trans_le hb,hh⟩

lemma Lands.guard (h : Lands Z a₁ a₂ E) (he : |shade T i| ≤ W) :
    boundary B a₁ ≤ shade T i+E.x-|2*τ| ∧
      shade T i + E.endPt + |2*τ| ≤ boundary B a₂-W := by
  obtain ⟨j,hj,hj',_,z,_,hl,hu⟩ := h
  exact Z.guarded z he hj hj' hl hu

lemma Lands.circle (h : Lands Z a₁ a₂ E) : Occupies p₀ W a₁ (min a₂ N₀) E := by
  obtain ⟨j,hj,hj',hn,z,hz,hl,hu⟩ := h
  obtain ⟨k,h₁,h₂⟩ := Z.shifted hn hz
  have hc : Occupies p₀ W j (j+1) E := ⟨k,h₁.trans hl,hu.trans h₂⟩
  exact hc.mono Z.pos hj (le_min hj' hn)

lemma Lands.before (h : Lands Z a₀ a₁ E) (h' : Lands Z a₁ a₂ E') :
    ¬Overlaps p₀ E E' :=
  h.circle.disjoint h'.circle Z.pos ((sector_mono Z.pos (min_le_right _ _)).trans Z.cover)
    (min_le_left _ _)

lemma overlaps_self : Overlaps p E E := by
  exact ⟨E.x,E.x,le_rfl,lt_add_of_pos_right _ E.pos,le_rfl,lt_add_of_pos_right _ E.pos,0,0,rfl⟩

structure Stamped (Z : Slots K P₀ p₀ n N₀ W B τ) (a b : ℕ) (L : ℝ)
    (M : Book T K) : Prop where
  puts (k : Key T K) (E : Arc) : E ∈ M k → Lands Z a b E
  length (k : Key T K) (E : Arc) : E ∈ M k → L ≤ E.w
  once (k : Key T K) : (M k).Nodup
  apart {k k' : Key T K} {E E' : Arc} :
    E ∈ M k → E' ∈ M k' → Overlaps p₀ E E' → k=k' ∧ E=E'

end OrderTriple.Placement
end
