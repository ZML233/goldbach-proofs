import Conjectures.Erdos.Oai14OrderTriple.LiveRows

/-
SPDX-License-Identifier: Apache-2.0
Supply a packet and immediately put away the larger of two scalar orders.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
abbrev line (K : Type) [Field K] (a : Ω → ℕ) := scalar K Unit a

lemma Runs.trade (hg : ι₀ a₁ c) (hh : ρ a₃ d)
    (hmin : ∀ ω, a₂ ω = min (a₀ ω) (a₁ ω)) (hmax : ∀ ω, a₃ ω = max (a₀ ω) (a₁ ω)) :
    Runs ι₀ ρ (line K a₀) (line K a₂) 1 (c+d) 1 := by
  have ht : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  exact ⟨⟨Deck.simple hg,Deck.simple hh,fun _ => 1,Step.compare K Unit zero_le_one hmin hmax,
    le_rfl,by norm_num; linarith,by simp,by simp⟩⟩

lemma Runs.minimum [Nonempty Ω] (hg : ι₀ a₁ c)
    (hh : Runs ι₀ ρ (line K a₃) (empty K Ω) p d D)
    (hmin : ∀ ω, a₂ ω = min (a₀ ω) (a₁ ω)) (hmax : ∀ ω, a₃ ω = max (a₀ ω) (a₁ ω)) :
    Runs ι₀ ρ (line K a₀) (line K a₂) (1+p) (c+d) (2*(2+2*(1+D))) := by
  have hs := (Runs.self (ι₀:=ι₀) (ρ:=ρ) (line K a₀) (show (1:ℝ) ≤ 1 from le_rfl)
    (by simp)).pair (Runs.beginLine hg)
  have hs' := hs.same (Same.unit _) (Same.refl _)
  have ht : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have he : (Fintype.card (Unit ⊕ Unit):ℝ) ≤ exp 1 := by norm_num; linarith
  have hb := Runs.keepLeft (Step.compare K Unit zero_le_one hmin hmax) le_rfl he hh
  exact (hs'.thenDo hb).mono (by linarith) (by linarith) (by linarith)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Extension and sign information for the scalar construction.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
structure Locality (Ω Λ : Type) where
  here : Ω → Bool
  spot : Ω → Λ
  far : Ω → Prop
  extn : (Λ → ℕ) → Ω → ℕ
  zero : extn 0 = 0
  mono : Monotone extn
  core : ∀ L i, here i → extn L i = L (spot i)
  support : ∀ L i, here i = false → 0 < extn L i → far i

structure Mask (Ω Λ : Type) where
  vary : Λ → Bool
  high : Ω → Bool

def Mask.all (Ω Λ : Type) : Mask Ω Λ := ⟨fun _ => true,fun _ => true⟩
def cap (Λ : Type) (n : ℕ) := fun _ : Λ => n
def limited (L : Λ → ℕ) (n : ℕ) := ∀ k, L k ≤ n
def Active (m : Mask Ω Λ) (V : Λ → ℕ) := ∀ k, m.vary k = false → V k = 0
def sides (m : Mask Ω Λ) (n : ℕ) (k : Λ) := if m.vary k then n else 0

namespace Locality
variable (B : Locality Ω Λ) (m : Mask Ω Λ) (U V b₀ : Λ → ℕ)

def coreLine (i : Ω) := if B.here i then U (B.spot i) else 0
def marked (i : Ω) := if m.high i then B.coreLine V i else 0
def request := B.coreLine U + B.marked m V
def loadLine := B.extn b₀ + B.request m U V

structure Gaps (B : Locality Ω Λ) (m : Mask Ω Λ) (f g : Ω → ℕ) (T D : ℕ) (side : Bool) : Prop where
  pos : ∀ i, g i < f i → B.here i ∧ m.vary (B.spot i) ∧ m.high i = side ∧ f i ≤ g i + T
  neg : ∀ i, f i < g i →
    (B.here i ∧ m.vary (B.spot i) ∧ m.high i ≠ side) ∨ (B.far i ∧ g i ≤ D)

end Locality

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform numerical parameters and the local catalogue of allowed charges.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
structure Rates where
  Z : ℕ
  T : ℕ
  k : ℕ
  spread : ℕ
  room : 2*Z ≤ k*T
  pay : ℝ
  result : ℝ
  tail : ℝ
  pay0 : 0 ≤ pay
  result0 : 0 ≤ result
  tail0 : 0 ≤ tail

def Rates.fee (s : Rates) := s.pay + s.result + s.tail * s.T
def Rates.sink (s : Rates) := 2 * s.k * s.fee + s.result
def Rates.supply (s : Rates) := 3*s.pay + 2*s.sink + 2*s.tail*s.Z
def Rates.loose (s : Rates) := s.supply + s.sink

structure Bank (B : Locality Ω Λ) (m : Mask Ω Λ) (A : (Ω → ℕ) → ℝ)
    (ι₀ ρ : (Ω → ℕ) → ℝ → Prop) (s : Rates) : Prop where
  bound : ∀ L, limited L (2*s.Z) → limited (B.extn L) s.spread
  packet : ∀ L, limited L (2*s.Z) → ι₀ (B.extn L) (A (B.extn L)+s.pay)
  sign : ι₀ (B.coreLine (cap Λ s.Z)) (A (B.coreLine (cap Λ s.Z))+s.pay)
  boost : ∀ L, limited L s.Z → ι₀ (B.extn L + B.marked m (sides m s.Z))
    (A (B.extn L + B.marked m (sides m s.Z)) + s.pay)
  residue : ∀ L V, limited L (2*s.Z) → Active m V → limited V s.T →
    ρ (B.extn L + B.marked m V) (-A (B.extn L + B.marked m V) + s.result)
  trade : ∀ f g t side, B.Gaps m f g t s.spread side →
    A f + A g ≤ A (f ⊓ g) + A (f ⊔ g) + s.tail*t

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The two scalar orders produced by a descending minimum.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
lemma sink_order (B : Locality Ω Λ) (m : Mask Ω Λ) (b₀ U : Λ → ℕ) (h : V' ≤ V) :
    B.loadLine m U V b₀ ⊓ B.extn (b₀+U+V') = B.loadLine m U V' b₀ ∧
    B.loadLine m U V b₀ ⊔ B.extn (b₀+U+V') =
      B.extn (b₀+U+V') + B.marked m (V-V') := by
  have hl : b₀ ≤ b₀+U+V' := by intro i; simp only [Pi.add_apply]; omega
  constructor <;> funext i
  all_goals
    have hv : V' (B.spot i) ≤ V (B.spot i) := h _
    by_cases h₀ : B.here i
    · cases he : m.high i <;>
        simp [Locality.loadLine,Locality.request,Locality.marked,Locality.coreLine,h₀,he,
          B.core _ i h₀]; omega
    · have he : B.extn b₀ i ≤ B.extn (b₀+U+V') i := B.mono hl i
      simp [Locality.loadLine,Locality.request,Locality.marked,Locality.coreLine,h₀,he]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
In a sink the positive gap is confined to the high labels.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
lemma sink_gaps (B : Locality Ω Λ) (b₀ U : Λ → ℕ) (h : V' ≤ V)
    (hm : Active m V) (hl : limited (V - V') T) (hd : limited (B.extn (b₀+U+V')) D₀) :
    B.Gaps m (B.loadLine m U V b₀) (B.extn (b₀+U+V')) T D₀ true := by
  have hle : b₀ ≤ b₀+U+V' := by intro i; simp only [Pi.add_apply]; omega
  constructor <;> intro i hi
  all_goals
    have h₁ : V' (B.spot i) ≤ V (B.spot i) := h _
    have h₂ := hm (B.spot i)
    have h₃ := hl (B.spot i)
    rw [Pi.sub_apply] at h₃
    by_cases h₀ : B.here i
  · cases he : m.high i <;> cases he' : m.vary (B.spot i) <;>
      simp [Locality.loadLine,Locality.request,Locality.marked,Locality.coreLine,h₀,he,he',
        B.core _ i h₀] at hi h₂ ⊢ <;> omega
  · have he : B.extn b₀ i ≤ B.extn (b₀+U+V') i := B.mono hle i
    simp [Locality.loadLine,Locality.request,Locality.marked,Locality.coreLine,h₀] at hi
    omega
  · left
    cases he : m.high i <;> cases he' : m.vary (B.spot i) <;>
      simp [Locality.loadLine,Locality.request,Locality.marked,Locality.coreLine,h₀,he,he',
        B.core _ i h₀] at hi h₂ ⊢ <;> omega
  right
  exact ⟨B.support _ i (Bool.eq_false_iff.mpr h₀) (Nat.zero_le _ |>.trans_lt hi),hd i⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Price of lowering the variable order by at most one prescribed step.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
omit [Nonempty Ω] in
lemma Bank.sink_step (H : Bank B m A ι₀ ρ s) (hc : limited (b₀+U+V) (2*s.Z))
    (ha : Active m V) (h : V' ≤ V) (hl : limited (V-V') s.T) :
    Runs ι₀ ρ (line K (B.loadLine m U V b₀)) (line K (B.loadLine m U V' b₀))
      1 (A (B.loadLine m U V' b₀) - A (B.loadLine m U V b₀) + s.fee) 1 := by
  have hd : limited (b₀+U+V') (2*s.Z) := by
    intro k
    exact (Nat.add_le_add_left (h k) ((b₀+U) k)).trans (hc k)
  have hw : Active m (V-V') := fun i hi => by simp [ha i hi]
  have hh := H.residue _ _ hd hw hl
  obtain ⟨hm,he⟩ := sink_order B m b₀ U h
  have ht := H.trade _ _ _ _ (sink_gaps B b₀ U h ha hl (H.bound _ hd))
  rw [hm,he] at ht
  have hb := Runs.trade (K:=K) (a₀:=B.loadLine m U V b₀) (a₂:=B.loadLine m U V' b₀)
    (H.packet _ hd) hh (fun i => congrFun hm.symm i) (fun i => congrFun he.symm i)
  apply hb.mono le_rfl _ le_rfl
  unfold Rates.fee
  linarith

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A descending sequence of profiles with uniformly bounded changes.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates}
def effort : ℕ → ℝ
  | 0 => 1
  | j+1 => 1+effort j + (1+effort j)

lemma reduce_level (hc : limited (b₀+U+V) (2*Z))
    (ha : Active m V) (hv : limited V ((h+1)*T)) :
    ∃ V' : Λ → ℕ, limited (b₀+U+V') (2*Z) ∧ Active m V' ∧ limited V' (h*T) ∧
      V' ≤ V ∧ limited (V-V') T := by
  let W := fun k => V k - T
  refine ⟨W,?_,?_,?_,?_,?_⟩
  · intro k
    exact (Nat.add_le_add_left (Nat.sub_le (V k) T) ((b₀+U) k)).trans (hc k)
  · exact fun k hk => by simp [W,ha k hk]
  · intro k
    have he := hv k
    rw [Nat.succ_mul] at he
    unfold W
    omega
  · exact fun _ => Nat.sub_le .. 
  intro k
  change V k - (V k - T) ≤ T
  omega

lemma limited_zero (h : limited V 0) : V = 0 :=
  funext fun k => Nat.eq_zero_of_le_zero (h k)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Reduction of marked requests at zero and at the constant mask.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
@[simp] lemma core_zero (B : Locality Ω Λ) : B.coreLine 0 = 0 := by
  funext i; simp [Locality.coreLine]
@[simp] lemma mark_zero (B : Locality Ω Λ) (m : Mask Ω Λ) : B.marked m 0 = 0 := by
  funext i; simp [Locality.marked]
@[simp] lemma request_zero (B : Locality Ω Λ) (m : Mask Ω Λ) (U : Λ → ℕ) :
    B.request m U 0 = B.coreLine U := by simp [Locality.request]
@[simp] lemma load_zero (B : Locality Ω Λ) (m : Mask Ω Λ) (U b₀ : Λ → ℕ) :
    B.loadLine m U 0 b₀ = B.extn b₀ + B.coreLine U := by simp [Locality.loadLine]
@[simp] lemma load_all (B : Locality Ω Λ) (U b₀ : Λ → ℕ) :
    B.loadLine (Mask.all Ω Λ) 0 U b₀ = B.extn b₀ + B.coreLine U := by
  simp only [Locality.loadLine,Locality.request,core_zero,zero_add]
  congr 1

lemma active_all (Ω : Type) (U : Λ → ℕ) : Active (Mask.all Ω Λ) U :=
  fun _ h => by cases h

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Telescoping the order charges for a prescribed number of decreases.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
lemma Bank.stage (H : Bank B m A ι₀ ρ s) (hc : limited (b₀+U+V) (2*s.Z))
    (ha : Active m V) (hv : limited V (h*s.T)) :
    Runs ι₀ ρ (line K (B.loadLine m U V b₀)) (line K (B.extn b₀ + B.coreLine U))
      h (A (B.extn b₀ + B.coreLine U) - A (B.loadLine m U V b₀) + h*s.fee) (effort h) := by
  induction h generalizing V with
  | zero =>
    rw [zero_mul] at hv
    rw [limited_zero hv,load_zero]
    simp only [Nat.cast_zero,sub_self,zero_mul,add_zero,effort]
    exact Runs.self _ le_rfl (by simp)
  | succ j ih =>
    obtain ⟨W,hw,hw',ht,h₁,h₂⟩ := reduce_level hc ha hv
    have hg := H.sink_step (K:=K) hc ha h₁ h₂
    apply (hg.thenDo (ih hw hw' ht)).mono _ _ le_rfl
    · push_cast; linarith
    push_cast
    linarith

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The last line is entirely an extension.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
omit [Nonempty Ω] in
lemma Bank.finish (H : Bank B m A ι₀ ρ s) (h : limited L (2*s.Z)) :
    Runs ι₀ ρ (line K (B.extn L)) (empty K Ω) 0 (-A (B.extn L)+s.result) 1 := by
  have hr := H.residue L 0 h (fun _ _ => rfl) (fun _ => Nat.zero_le _)
  rw [mark_zero,add_zero] at hr
  exact Runs.endLine hr

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Absorption of an arbitrary scalar request over its prescribed exterior.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
def Rates.timeIn (s : Rates) :=
  let x := effort s.k
  x+x+(x+x)+1+(x+x+(x+x)+1)

lemma Bank.sink (H : Bank B m A ι₀ ρ s) (H₀ : Bank B (Mask.all Ω Λ) A ι₀ ρ s)
    (hc : limited (b₀+U+V) (2*s.Z)) (ha : Active m V) :
    Runs ι₀ ρ (line K (B.loadLine m U V b₀)) (empty K Ω)
      (2*s.k) (-A (B.loadLine m U V b₀)+s.sink) s.timeIn := by
  have h₀ : limited b₀ (2*s.Z) := by
    intro i; have h := hc i; simp only [Pi.add_apply] at h; omega
  have h₁ : limited (b₀+0+U) (2*s.Z) := by
    rw [add_zero]; intro i; have h := hc i; simp only [Pi.add_apply] at h ⊢; omega
  have h₂ : limited U (s.k*s.T) := by
    intro i; have h := (hc i).trans s.room; simp only [Pi.add_apply] at h; omega
  have h₃ : limited V (s.k*s.T) := by
    intro i; have h := (hc i).trans s.room; simp only [Pi.add_apply] at h; omega
  have hi := H.stage (K:=K) hc ha h₃
  have hj := H₀.stage (K:=K) h₁ (active_all Ω U) h₂
  simp only [load_all,core_zero,add_zero] at hj
  apply ((hi.thenDo hj).thenDo (H.finish h₀)).mono _ _ le_rfl
  · linarith
  unfold Rates.sink
  linarith

lemma Bank.close (H : Bank B m A ι₀ ρ s) (H₀ : Bank B (Mask.all Ω Λ) A ι₀ ρ s)
    (hc : limited (U+V) (2*s.Z)) (ha : Active m V) :
    Runs ι₀ ρ (line K (B.request m U V)) (empty K Ω)
      (2*s.k) (-A (B.request m U V)+s.sink) s.timeIn := by
  have hg := H.sink (K:=K) H₀ (b₀:=0) (U:=U) (by simpa using hc) ha
  simpa only [Locality.loadLine,B.zero,zero_add] using hg

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Localizing an extension by comparison with a full core packet.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
lemma first_order (B : Locality Ω Λ) (h : limited L Z) :
    B.coreLine (cap Λ Z) ⊓ B.extn L = B.coreLine L ∧
    B.coreLine (cap Λ Z) ⊔ B.extn L = B.extn L + B.coreLine (cap Λ Z - L) := by
  constructor <;> funext i
  all_goals
    have hi := h (B.spot i)
    by_cases hh : B.here i
    · simp [Locality.coreLine,hh,B.core _ i hh,cap,hi]
    simp [Locality.coreLine,hh]

lemma first_gaps (B : Locality Ω Λ) (h : limited L Z) (hd : limited (B.extn L) D₀) :
    B.Gaps (Mask.all Ω Λ) (B.coreLine (cap Λ Z)) (B.extn L) Z D₀ true := by
  constructor <;> intro i hi
  · by_cases hh : B.here i
    · simp [Locality.coreLine,hh,Mask.all,cap]
    simp [Locality.coreLine,hh] at hi
  by_cases hh : B.here i
  · simp [Locality.coreLine,hh,B.core _ i hh,cap] at hi
    exact False.elim (hi.not_ge (h _))
  exact Or.inr ⟨B.support _ i (Bool.eq_false_iff.mpr hh) ((Nat.zero_le _).trans_lt hi), hd i⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The high label comparison determines the requested scalar line.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
lemma second_order (B : Locality Ω Λ) (h : limited (L+V) Z) (ha : Active m V) :
    B.coreLine (L+V) ⊓ (B.extn L + B.marked m (sides m Z)) = B.request m L V ∧
    B.coreLine (L+V) ⊔ (B.extn L + B.marked m (sides m Z)) =
      B.loadLine m V (sides m Z - V) L := by
  constructor <;> funext i
  all_goals
    have hi := h (B.spot i)
    rw [Pi.add_apply] at hi
    have hv := ha (B.spot i)
    by_cases hh : B.here i
    · cases hd : m.high i <;> cases hm : m.vary (B.spot i) <;>
        simp [Locality.coreLine,Locality.marked,Locality.request,Locality.loadLine,
          hh,B.core _ i hh,sides,hd,hm] at hv ⊢ <;> omega
    simp [Locality.coreLine,Locality.marked,Locality.request,Locality.loadLine,hh]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Only low labels can give a positive difference in the second comparison.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
lemma second_gaps (B : Locality Ω Λ) (h : limited (L+V) Z) (ha : Active m V)
    (hd : limited (B.extn L) D₀) :
    B.Gaps m (B.coreLine (L+V)) (B.extn L + B.marked m (sides m Z)) Z D₀ false := by
  constructor <;> intro i hi
  all_goals
    have hl := h (B.spot i)
    rw [Pi.add_apply] at hl
    have hv := ha (B.spot i)
    by_cases hh : B.here i
  · cases he : m.high i <;> cases hm : m.vary (B.spot i) <;>
      simp [Locality.coreLine,Locality.marked,hh,B.core _ i hh,sides,he,hm] at hi hv ⊢ <;> omega
  · simp [Locality.coreLine,hh] at hi
  · left
    cases he : m.high i <;> cases hm : m.vary (B.spot i) <;>
      simp [Locality.coreLine,Locality.marked,hh,B.core _ i hh,sides,he,hm] at hi hv ⊢
  right
  simp [Locality.coreLine,Locality.marked,hh] at hi ⊢
  exact ⟨B.support _ i (Bool.eq_false_iff.mpr hh) hi, hd i⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform source localized to the cluster.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
def Rates.phase (s : Rates) := 2*(2+2*(1+s.timeIn))
def Rates.phaseCost (s : Rates) := s.pay + s.sink + s.tail*s.Z

lemma Bank.first (H : Bank B (Mask.all Ω Λ) A ι₀ ρ s) (h : limited L s.Z) :
    Runs ι₀ ρ (line K (B.coreLine (cap Λ s.Z))) (line K (B.coreLine L))
      (1+2*s.k) (A (B.coreLine L) - A (B.coreLine (cap Λ s.Z)) + s.phaseCost) s.phase := by
  have hx : limited (L+0+(cap Λ s.Z - L)) (2*s.Z) := by
    intro i; have hi := h i; simp [cap]; omega
  have ha := H.sink (K:=K) H hx (active_all _ _)
  rw [load_all] at ha
  obtain ⟨hm,hb⟩ := first_order B h
  have hd : limited L (2*s.Z) := fun i => (h i).trans (by omega)
  have ht := H.trade _ _ _ _ (first_gaps B h (H.bound L hd))
  rw [hm,hb] at ht
  have hc := Runs.minimum (a₀:=B.coreLine (cap Λ s.Z)) (a₂:=B.coreLine L) (H.packet _ hd)
    ha (fun i => congrFun hm.symm i) (fun i => congrFun hb.symm i)
  apply hc.mono le_rfl _ le_rfl
  unfold Rates.phaseCost
  linarith

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Localize the unequal pair using an indicator packet.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
lemma Bank.second (H : Bank B m A ι₀ ρ s) (H₀ : Bank B (Mask.all Ω Λ) A ι₀ ρ s)
    (h : limited (L+V) s.Z) (hv : Active m V) :
    Runs ι₀ ρ (line K (B.coreLine (L+V))) (line K (B.request m L V))
      (1+2*s.k) (A (B.request m L V) - A (B.coreLine (L+V)) + s.phaseCost) s.phase := by
  have hx : limited (L+V+(sides m s.Z - V)) (2*s.Z) := by
    intro i; have hi := h i
    cases he : m.vary i <;> simp [sides,he] at hi ⊢ <;> omega
  have hh : Active m (sides m s.Z - V) := fun i hi => by simp [sides,hi]
  have ha := H.sink (K:=K) H₀ hx hh
  obtain ⟨hm,hb⟩ := second_order B h hv
  have hd : limited L s.Z := by intro i; have hi := h i; rw [Pi.add_apply] at hi; omega
  have hd' : limited L (2*s.Z) := fun i => (hd i).trans (by omega)
  have ht := H.trade _ _ _ _ (second_gaps B h hv (H.bound L hd'))
  rw [hm,hb] at ht
  have hc := Runs.minimum (a₀:=B.coreLine (L+V)) (a₂:=B.request m L V) (H.boost _ hd)
    ha (fun i => congrFun hm.symm i) (fun i => congrFun hb.symm i)
  apply hc.mono le_rfl _ le_rfl
  unfold Rates.phaseCost
  linarith

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Construct any permissible scalar line from fresh packets.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
def Rates.timeOut (s : Rates) :=
  let x := s.phase
  let y := x+x+(x+x)
  1+y+(1+y)

lemma Bank.supply (H : Bank B m A ι₀ ρ s) (H₀ : Bank B (Mask.all Ω Λ) A ι₀ ρ s)
    (h : limited (L+V) s.Z) (hv : Active m V) :
    Runs ι₀ ρ (empty K Ω) (line K (B.request m L V))
      (3+4*s.k) (A (B.request m L V) + s.supply) s.timeOut := by
  have hs := Runs.beginLine (K:=K) (ρ:=ρ) H.sign
  have ht := (H₀.first (K:=K) h).thenDo (H.second H₀ h hv)
  apply (hs.thenDo ht).mono _ _ le_rfl
  · linarith
  unfold Rates.phaseCost Rates.supply
  linarith

lemma Bank.useLine (H : Bank B m A ι₀ ρ s) (H₀ : Bank B (Mask.all Ω Λ) A ι₀ ρ s)
    (h : limited (L+V) s.Z) (hv : Active m V) :
    Runs ι₀ ρ (line K (B.request m L V)) (empty K Ω)
      (2*s.k) (-A (B.request m L V) + s.sink) s.timeIn :=
  H.close H₀ (fun i => (h i).trans (by omega)) hv

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform bounds for supplying and absorbing a collection of orders.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
def Served (K : Type) [Field K] [NumberField K]
    (ι₀ ρ : (Ω → ℕ) → ℝ → Prop) (A : (Ω → ℕ) → ℝ) (s : Rates) (f : Ω → ℕ) :=
  Runs ι₀ ρ (empty K Ω) (line K f) (3+4*s.k) (A f+s.supply) s.timeOut ∧
  Runs ι₀ ρ (line K f) (empty K Ω) (2*s.k) (-A f+s.sink) s.timeIn

lemma Bank.service (H : Bank B m A ι₀ ρ s) (H₀ : Bank B (Mask.all Ω Λ) A ι₀ ρ s)
    (h : limited (L+V) s.Z) (hv : Active m V) :
    Served K ι₀ ρ A s (B.request m L V) :=
  ⟨H.supply H₀ h hv,H.useLine H₀ h hv⟩

def emptyFamily (K Ω I : Type) [Field K] [DecidableEq I] :
    Same (empty K Ω) (Space.family fun _ : I => empty K Ω) where
  e := Equiv.equivOfIsEmpty _ _
  ord := fun _ i => i.elim
  face := fun _ i => i.elim

def Same.lines (K : Type) [Field K] (f : Ω → I → ℕ) :
    Same (Space.plain K f) (Space.family fun i : I => line K (fun ω => f ω i)) where
  e := { toFun := fun i => ⟨i,()⟩
         invFun := Sigma.fst
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }
  ord := fun _ _ => rfl
  face := by
    intro ω i j
    by_cases h : i = j
    · subst j; simp [line,scalar,Space.plain,Space.family]
    simp [line,scalar,Space.plain,Space.family,blockDiagonal'_apply',h]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Positivity of the numerical overheads.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} [Nonempty Ω]
lemma effort_ge (k : ℕ) : 1 ≤ effort k := by
  induction k with
  | zero => exact le_rfl
  | succ _ ih => rw [effort]; linarith

lemma Rates.in_ge (s : Rates) : 1 ≤ s.timeIn := by
  unfold timeIn
  dsimp only
  linarith [effort_ge s.k]

lemma Rates.out_ge (s : Rates) : 1 ≤ s.timeOut := by
  simp only [timeOut,phase]
  linarith [s.in_ge]

lemma Rates.sink_ge (s : Rates) : 0 ≤ s.sink := by
  have := s.pay0
  have := s.result0
  have := s.tail0
  unfold sink fee
  positivity

lemma Rates.supply_ge (s : Rates) : 0 ≤ s.supply := by
  have := s.pay0
  have := s.sink_ge
  have := s.tail0
  unfold supply
  positivity

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Supply or absorb all the ordinary coordinates in parallel.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
def value (A : (Ω → ℕ) → ℝ) (f : Ω → I → ℕ) := ∑ i, A fun ω => f ω i

lemma serve_many (hs : ∀ i, Served K ι₀ ρ A s (fun ω => f ω i))
    (hw : 0 ≤ w) (hc : (Fintype.card I:ℝ) ≤ exp w) :
    Runs ι₀ ρ (empty K Ω) (Space.plain K f) (Fintype.card I*(3+4*s.k))
      (value A f + Fintype.card I*s.supply) (s.timeOut+w) := by
  have h := Runs.many (fun i => (hs i).1) s.out_ge hw hc
  have h' := h.same (emptyFamily ..) (Same.lines K f)
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,value,mul_add] using h'

lemma take_many (hs : ∀ i, Served K ι₀ ρ A s (fun ω => f ω i))
    (hw : 0 ≤ w) (hc : (Fintype.card I:ℝ) ≤ exp w) :
    Runs ι₀ ρ (Space.plain K f) (empty K Ω) (Fintype.card I*(2*s.k))
      (-value A f + Fintype.card I*s.sink) (s.timeIn+w) := by
  have h := Runs.many (fun i => (hs i).2) s.in_ge hw hc
  have h' := h.same (Same.lines K f) (emptyFamily ..)
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,value,sum_neg_distrib] using h'

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Common logarithmic budget for a symmetric space and its auxiliary lines.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
structure Capacity (I : Type) [Fintype I] (s : Rates) (w : ℝ) : Prop where
  one : 1 ≤ w
  input : s.timeIn ≤ w
  output : s.timeOut ≤ w
  double : (Fintype.card (I ⊕ I):ℝ) ≤ exp w

omit [DecidableEq I] in
lemma Capacity.nonneg (h : Capacity I s w) : 0 ≤ w := zero_le_one.trans h.one

omit [DecidableEq I] in
lemma Capacity.small (h : Capacity I s w) : (Fintype.card I:ℝ) ≤ exp w := by
  apply le_trans _ h.double
  rw [Fintype.card_sum,Nat.cast_add]
  exact le_add_of_nonneg_right (by positivity)

def Rates.packets (s : Rates) : ℝ := 3+6*s.k

lemma Rates.packets_ge (s : Rates) : 0 ≤ s.packets := by unfold packets; positivity

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Supply and absorb all auxiliary lines around a two-block exchange.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable [Nonempty Ω] {X₀ X₁ : Space K Ω I} {D₁ : Matrix I I K}
lemma raise_cost (h : Capacity I s w) (hf : ∀ i, Served K ι₀ ρ A s (fun ω => f ω i))
    (hg : ∀ i, Served K ι₀ ρ A s (fun ω => g ω i))
    (P : Step ((Space.plain K f).plus X₀) ((Space.plain K g).plus X₁) (splitStamp I I) w) :
    Runs ι₀ ρ X₀ X₁ (Fintype.card I * s.packets)
      (value A f - value A g + Fintype.card I*s.loose) (18*w) := by
  have ha := (serve_many hf h.nonneg h.small).pair (Runs.self X₀ h.one h.small)
  have hb := Runs.keepRight P h.one h.double (take_many hg h.nonneg h.small)
  apply ((ha.same (Same.zero _) (Same.refl _)).thenDo hb).mono
  · unfold Rates.packets; exact le_of_eq (by ring)
  · unfold Rates.loose; exact le_of_eq (by ring)
  linarith [h.input,h.output]

lemma lower_cost (h : Capacity I s w) (hf : ∀ i, Served K ι₀ ρ A s (fun ω => f ω i))
    (hg : ∀ i, Served K ι₀ ρ A s (fun ω => g ω i))
    (P : Step (X₀.plus (Space.plain K f)) (X₁.plus (Space.plain K g)) (splitStamp I I) w) :
    Runs ι₀ ρ X₀ X₁ (Fintype.card I * s.packets)
      (value A f - value A g + Fintype.card I*s.loose) (18*w) := by
  have ha := (Runs.self (ι₀:=ι₀) (ρ:=ρ) X₀ h.one h.small).pair (serve_many hf h.nonneg h.small)
  have hb := Runs.keepLeft P h.one h.double (take_many hg h.nonneg h.small)
  apply ((ha.same (Same.unit _) (Same.refl _)).thenDo hb).mono
  · unfold Rates.packets; exact le_of_eq (by ring)
  · unfold Rates.loose; exact le_of_eq (by ring)
  linarith [h.input,h.output]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Local exchanges for increasing one family of coordinates.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable [Nonempty Ω] {X₀ X₁ : Space K Ω I} {D₁ : Matrix I I K}
def raiseStep (h : Capacity I s w) (hd : Hinge D₁ w) (hF : ∀ ω, Hinge (X₀.face ω) w)
    (he : X₀.face = X₁.face)
    (hp : ∀ ω, (X₀.face ω = D₁ ∧ f ω = X₁.ord ω ∧ g ω = X₀.ord ω ∧ X₀.ord ω ≤ X₁.ord ω)
      ∨ (X₀.ord ω = X₁.ord ω ∧ f ω = g ω ∧ ∀ i j, f ω i ≤ X₀.ord ω j)) :
    Step ((Space.plain K f).plus X₀) ((Space.plain K g).plus X₁) (splitStamp I I) w := by
  refine Step.exchange h.nonneg hd.small ?_ he ?_
  · rfl
  intro ω
  rcases hp ω with ⟨hu,hf,hg,hle⟩|⟨hx,hf,hg⟩
  · right
    exact ⟨hg,hf.symm,(Matrix.one_mul D₁).trans hu.symm,fun i => (hle i).trans_eq (congrFun hf.symm i)⟩
  left
  refine ⟨hf.symm,hx.symm,D₁*(hF ω).back,?_,fun i j _ => hg i j⟩
  change _ = (1 : Matrix I I K) * D₁
  rw [Matrix.mul_assoc,(hF ω).left,Matrix.mul_one,Matrix.one_mul]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Dual local exchanges for decreasing a family of coordinates.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable [Nonempty Ω] {X₀ X₁ : Space K Ω I} {D₁ : Matrix I I K}
def lowerStep (h : Capacity I s w) (hd : Hinge D₁ w) (he : X₀.face = X₁.face)
    (hp : ∀ ω, (X₀.face ω = D₁ ∧ f ω = X₁.ord ω ∧ g ω = X₀.ord ω ∧ X₁.ord ω ≤ X₀.ord ω)
      ∨ (X₀.ord ω = X₁.ord ω ∧ f ω = g ω ∧ ∀ i j, X₀.ord ω i ≤ f ω j)) :
    Step (X₀.plus (Space.plain K f)) (X₁.plus (Space.plain K g)) (splitStamp I I) w := by
  refine Step.exchange h.nonneg hd.small' he ?_ ?_
  · rfl
  intro ω
  rcases hp ω with ⟨hu,hf,hg,hle⟩|⟨hx,hf,hg⟩
  · right
    refine ⟨hf.symm,hg,?_,fun i => (congrFun hf i).trans_le (hle i)⟩
    rw [hu,hd.right]; rfl
  left
  exact ⟨hx.symm,hf.symm,X₀.face ω*hd.back,Matrix.mul_one _,fun i j _ => hg i j⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Insertion and removal of a unit-volume basis on a constant order list.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable [Nonempty Ω] {X₀ X₁ : Space K Ω I} {D₁ : Matrix I I K}
def Lift.full (t : ℕ) (hd : Hinge D₁ w) (h : atInfinity D₁.det = 0) :
    Lift K (fun _ : I => t) (fun _ : I => t) where
  via := D₁
  rev := hd.back
  right := hd.right
  left := hd.left
  support _ _ _ := le_rfl
  reverse _ _ _ := le_rfl
  tag := Equiv.refl _
  aligned _ := rfl
  clean l := by
    by_cases ht : l < t
    · have he : trim (fun _ => t) l D₁ (Equiv.refl _) = D₁ := by
        ext i j; simp [trim_apply,ht]
      rwa [he]
    have he : trim (fun _ => t) l D₁ (Equiv.refl _) = 1 := by
      ext i j; simp [trim_apply,ht]
    rw [he,Matrix.det_one,unit_log]

def Hinge.symm (h : Hinge D₁ w) : Hinge h.back w :=
  ⟨D₁,h.right,h.left,h.small',h.small⟩

lemma Hinge.clean (hd : Hinge D₁ w) (h : atInfinity D₁.det = 0) :
    atInfinity hd.back.det = 0 := by
  have he := congrArg Matrix.det hd.right
  rw [det_mul,det_one] at he
  have h' := he.trans_ne one_ne_zero
  have hh := times_log (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')
  rwa [he,unit_log,h,zero_add,eq_comm] at hh

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A basis for every flag, normalized simultaneously in the complex metrics.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable {G : Type} [DecidableEq G] {t : Ω → G} {σ τ : G}
    {n : ℕ} {L : ℕ}
structure Bases (K G I : Type) [Field K] [NumberField K] [Fintype I] [DecidableEq I] (w : ℝ) where
  mat : G → Matrix I I K
  nice : ∀ σ, Hinge (mat σ) w
  pure : ∀ σ, atInfinity (mat σ).det = 0

namespace Bases
variable (F : Bases K G I w) (t : Ω → G)

def live (b : Ω → I → ℕ) : Space K Ω I :=
  ⟨b,fun ω => F.mat (t ω)⟩

def inStep (h : 0 ≤ w) (b : Ω → ℕ) :
    Step (scalar K I b) (F.live t (fun ω _ => b ω)) 0 w where
  coord := 1
  tame := Hinge.unit _ _ h
  link ω := Lift.full (b ω) (F.nice (t ω)) (F.pure (t ω))
  lead ω _ _ _ := by simp [Lift.full,live,scalar,Space.plain]

def outStep (h : 0 ≤ w) (b : Ω → ℕ) :
    Step (F.live t (fun ω _ => b ω)) (scalar K I b) 0 w where
  coord := 1
  tame := Hinge.unit _ _ h
  link ω := Lift.full (b ω) (F.nice (t ω)).symm ((F.nice (t ω)).clean (F.pure (t ω)))
  lead ω _ _ _ := by simp [Lift.full,live,scalar,Space.plain,Hinge.left]

end Bases

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Terminate a zero space or start it without requiring a positive order.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable {G : Type} [DecidableEq G] {t : Ω → G} {σ τ : G}
    {n : ℕ} {L : ℕ}
variable {F : Bases K G I w} {h : Capacity I s w} {S : Finset G} [Nonempty Ω]
def blankDeck (I : Type) [Fintype I] [DecidableEq I] (h₀ : ρ 0 0) : Deck ρ :=
  ⟨I,inferInstance,inferInstance,fun _ => 0,fun _ => 0,fun _ => h₀⟩

omit [Nonempty Ω] in
lemma blank_total (I : Type) [Fintype I] [DecidableEq I] (h₀ : ρ 0 0) :
    (blankDeck I h₀).total = 0 := sum_eq_zero fun _ _ => rfl

omit [Nonempty Ω] [DecidableEq G] in
lemma Bases.stop (F : Bases K G I w) (t : Ω → G) (h : Capacity I s w) (h₀ : ρ 0 0) :
    Runs ι₀ ρ (F.live t 0) (empty K Ω) 0 0 w := by
  have hr := Runs.finish (ι₀:=ι₀) (blankDeck I h₀) (t:=0) (F.outStep t h.nonneg 0)
    h.one h.small
  rw [blank_total] at hr
  exact hr

omit [Nonempty Ω] [DecidableEq G] in
lemma Bases.startZero (F : Bases K G I w) (t : Ω → G) (h : Capacity I s w) (h₀ : ι₀ 0 0) :
    Runs ι₀ ρ (empty K Ω) (F.live t 0) (Fintype.card I) 0 w := by
  let P := blankDeck I h₀
  have hP : P.total = 0 := blank_total _ _
  let a := (Same.zero (P.rows K)).symm
  refine ⟨⟨P,Deck.nil _,0,(F.inStep t h.nonneg 0).pull a (Deck.skip _ _) ?_,h.one,?_,
    le_rfl,?_⟩⟩
  · exact fun _ _ _ => le_rfl
  · rw [Fintype.card_eq_zero,Nat.cast_zero,zero_add]
    exact h.small
  rw [hP,Deck.total_nil,add_zero]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A quotient onto one active copy when two lists have disjoint support.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable {G : Type} [DecidableEq G] {t : Ω → G} {σ τ : G}
    {n : ℕ} {L : ℕ}
variable {F : Bases K G I w} {h : Capacity I s w} {S : Finset G} [Nonempty Ω]
def Bases.glue (F : Bases K G I w) (t : Ω → G) (h : Capacity I s w)
    (hz : ∀ ω, f ω = 0 ∨ g ω = 0) :
    Step ((F.live t f).plus (F.live t g)) ((F.live t 0).plus (F.live t (f+g)))
      (splitStamp I I) w := by
  refine Step.exchange h.nonneg (modest_one K h.nonneg) ?_ ?_ ?_
  · rfl
  · rfl
  intro ω
  change SwitchAt (F.mat (t ω)) (F.mat (t ω)) 1 (f ω) 0 (g ω) (f ω + g ω)
  rcases hz ω with he|he
  · left
    rw [he,zero_add]
    exact ⟨rfl,rfl,1,by simp,fun _ _ _ => Nat.zero_le _⟩
  right
  rw [he,add_zero]
  exact ⟨rfl,rfl,Matrix.mul_one _,fun _ => Nat.zero_le _⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Add two scalar constructions with disjoint order supports.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable {G : Type} [DecidableEq G] {t : Ω → G} {σ τ : G}
    {n : ℕ} {L : ℕ}
variable {F : Bases K G I w} {h : Capacity I s w} {S : Finset G} [Nonempty Ω]
omit [DecidableEq G] in
lemma Runs.join (h : Capacity I s w) (h₀ : ρ 0 0)
    (hz : ∀ ω, f ω = 0 ∨ g ω = 0)
    (ha : Runs ι₀ ρ (empty K Ω) (F.live t f) p c D)
    (hb : Runs ι₀ ρ (empty K Ω) (F.live t g) q' d E) :
    Runs ι₀ ρ (empty K Ω) (F.live t (f+g)) (p+q') (c+d) (2*(D+E+4*w)) := by
  have hu := (ha.pair hb).same (Same.zero _) (Same.refl _)
  have hv := Runs.keepRight (F.glue t h hz) h.one h.double (F.stop (ι₀:=ι₀) t h h₀)
  exact (hu.thenDo hv).mono (by linarith) (by linarith) (by linarith)

omit [DecidableEq G] in
lemma Bases.initial (F : Bases K G I w) (t : Ω → G) (h : Capacity I s w)
    (hs : Served K ι₀ ρ A s a₀) :
    Runs ι₀ ρ (empty K Ω) (F.live t fun _k _ => a₀ _k) (Fintype.card I * (3+4*s.k))
      (Fintype.card I * (A a₀ + s.supply)) (6*w) := by
  let u := fun k (_ : I) => a₀ k
  have he : value A u = Fintype.card I * A a₀ := by simp [value,u]
  have hc := serve_many (f:=u) (fun _ => hs) h.nonneg h.small
  have hd := Runs.ofStep (ι₀:=ι₀) (ρ:=ρ) (F.inStep t h.nonneg a₀) h.one h.small
  apply (hc.thenDo hd).mono (by simp) _ (by linarith [h.output])
  rw [he,mul_add (Fintype.card I:ℝ) (A a₀),add_zero]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The potential for common orders, with an error proportional to the step size.
-/
noncomputable section
namespace OrderTriple.Exchange
open Real Finset OrderTriple.Sym
open scoped Classical
variable {l j k u v d H h m : ℕ} {α β γ x y z D : ℝ}
def motion (α β γ x y z : ℝ) :=
  γ*(y-x) + α*(y^2-x^2) + 2*β*z*(y-x)

def gauge (α β γ D x : ℝ) :=
  γ*x + (α-β)*x^2 + 2*D*|β| * |x|

lemma motion_up (hx : 0 ≤ x) (hy : x ≤ y) (hz : z + y ≤ 0) (hd : 0 ≤ z+x+D) :
    motion α β γ x y z ≤ gauge α β γ D y - gauge α β γ D x := by
  rw [motion,gauge,gauge,abs_of_nonneg hx,abs_of_nonneg (hx.trans hy)]
  have hh : β * (x+y+2*z) ≤ 2*D*|β| := by
    have h₁ := mul_le_mul_of_nonneg_right (neg_le_abs β)
      (show 0 ≤ -(x+y+2*z) by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (show -(x+y+2*z) ≤ 2*D by linarith) (abs_nonneg β)
    linarith
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hy)]

lemma motion_down (hx : x ≤ 0) (hy : y ≤ x) (hz : 0 ≤ z + y) (hd : z+x ≤ D) :
    motion α β γ x y z ≤ gauge α β γ D y - gauge α β γ D x := by
  have hu := motion_up (γ:=-γ) (α:=α) (β:=β) (D:=D) (z:=-z) (x:=-x) (y:=-y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold motion gauge at *
  rw [abs_neg,abs_neg] at hu
  linarith

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The symmetric list with independent upper and lower clipping thresholds.
-/
noncomputable section
namespace OrderTriple.Exchange
open Real Finset OrderTriple.Sym
open scoped Classical
variable {l j k u v d H h m : ℕ} {α β γ x y z D : ℝ}
abbrev MonoIdx (l : ℕ) := Fin (2*l+1)
def levels (l u v : ℕ) (i : MonoIdx l) := min (l+u) (max (l-v) i.val)
def nearby (l i : ℕ) : ℝ := (i:ℝ) - l

lemma levels_start : levels l 0 0 = fun _ => l := by
  funext i; simp [levels]
lemma levels_end : levels l l l = fun i => i.val := by
  funext i; unfold levels; omega

lemma level_upper (i : MonoIdx l) : levels l u v i ≤ l+u := min_le_left .. 
lemma level_lower (i : MonoIdx l) : l-v ≤ levels l u v i := by unfold levels; omega

lemma level_top (hu : u ≤ l) (i : MonoIdx l) : levels l u v i ≤ 2*l :=
  (level_upper i).trans (by omega)

lemma level_up (h₀ : h ≤ H) (i : MonoIdx l) :
    levels l h h i ≤ levels l H h i := by unfold levels; omega

lemma level_down (h₀ : h ≤ H) (i : MonoIdx l) :
    levels l H H i ≤ levels l H h i := by unfold levels; omega

lemma near_le (h₀ : j ≤ k) : nearby l j ≤ nearby l k :=
  by unfold nearby; gcongr

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A transition of all indices compatible with both the comparison and the potential.
-/
noncomputable section
namespace OrderTriple.Exchange
open Real Finset OrderTriple.Sym
open scoped Classical
variable {l j k u v d H h m : ℕ} {α β γ x y z D : ℝ}
structure Leap (l d m : ℕ) (a b : MonoIdx l → ℕ) : Prop where
  edge : m ≤ 2*l
  old : ∀ i, a i ≤ 2*l
  now : ∀ i, b i ≤ 2*l
  direction : ((∀ i, m ≤ a i) ∧ a ≤ b) ∨ ((∀ i, a i ≤ m) ∧ b ≤ a)
  cost : ∀ (α β γ : ℝ) i, motion α β γ (nearby l (a i)) (nearby l (b i)) (nearby l m) ≤
    gauge α β γ d (nearby l (b i)) - gauge α β γ d (nearby l (a i))

lemma leap_up (h₀ : h ≤ H) (h₁ : H ≤ l) (h₂ : H ≤ h+d) :
    Leap l d (l-H) (levels l h h) (levels l H h) where
  edge := by omega
  old := level_top (h₀.trans h₁)
  now := level_top h₁
  direction := Or.inl ⟨fun i => le_trans (by omega) (level_lower i),level_up h₀⟩
  cost α β γ i := by
    have hu := level_up h₀ i
    rcases hu.eq_or_lt with he|he
    · rw [he]; simp [motion]
    have he' : levels l h h i = l+h := by unfold levels at *; omega
    have hlo : (l:ℝ) ≤ levels l h h i := by exact_mod_cast (show l ≤ levels l h h i by omega)
    have hhi : (levels l H h i:ℝ) ≤ l+H := by exact_mod_cast level_upper i
    have h₂' : (H:ℝ) ≤ h+d := by exact_mod_cast h₂
    apply motion_up
    · exact sub_nonneg.mpr hlo
    · exact near_le hu
    · unfold nearby; rw [Nat.cast_sub h₁]; linarith
    unfold nearby; rw [Nat.cast_sub h₁,he',Nat.cast_add]; linarith

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The lower threshold moves after the upper threshold.
-/
noncomputable section
namespace OrderTriple.Exchange
open Real Finset OrderTriple.Sym
open scoped Classical
variable {l j k u v d H h m : ℕ} {α β γ x y z D : ℝ}
lemma leap_down (h₀ : h ≤ H) (h₁ : H ≤ l) (h₂ : H ≤ h+d) :
    Leap l d (l+H) (levels l H h) (levels l H H) where
  edge := by omega
  old := level_top h₁
  now := level_top h₁
  direction := Or.inr ⟨level_upper,level_down h₀⟩
  cost α β γ i := by
    have hu := level_down h₀ i
    rcases hu.eq_or_lt with he|he
    · rw [he]; simp [motion]
    have he' : levels l H h i = l-h := by unfold levels at *; omega
    have hlo : (levels l H h i:ℝ) ≤ l := by exact_mod_cast (show levels l H h i ≤ l by omega)
    have hhi : (l:ℝ) - H ≤ levels l H H i := by
      rw [← Nat.cast_sub h₁]; exact_mod_cast level_lower i
    have h₂' : (H:ℝ) ≤ h+d := by exact_mod_cast h₂
    apply motion_down
    · exact sub_nonpos.mpr hlo
    · exact near_le hu
    · unfold nearby; rw [Nat.cast_add]; linarith
    unfold nearby; rw [Nat.cast_add,he',Nat.cast_sub (h₀.trans h₁)]; linarith

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The order lists on a group of automorphisms and their auxiliary scalar lines.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
open OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K I J U : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U] {b : I → ℕ} {q : J → ℕ} {r : U → ℕ}
variable [NumberField K]
variable {Ω : Type} {D E w : ℝ}
variable {X : Space K Ω I} {Y : Space K Ω J} {Z : Space K Ω U}
   {x : I → ℤ} {y : J → ℤ} {z : U → ℤ}
variable {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {p q' c d : ℝ}
variable {a₀ a₁ a₂ a₃ : Ω → ℕ}
variable {Λ : Type}
variable {B : Locality Ω Λ} {m : Mask Ω Λ} {L U V V' b₀ : Λ → ℕ}
    {T Z D₀ h : ℕ} {A : (Ω → ℕ) → ℝ}
variable {s : Rates} {f g : Ω → I → ℕ}
variable {G : Type} [DecidableEq G] {t : Ω → G} {σ τ : G}
    {n : ℕ} {L : ℕ}
open OrderTriple.Sym
variable {l d₀ m h₀ j : ℕ} {a b : MonoIdx l → ℕ} {α β : ℝ} {γ : G → ℝ}
  {S : Finset G} {F : Bases K G (MonoIdx l) w}
structure Cluster (Ω G : Type) where
  point : Ω → G
  group : Finset G
  base : Ω → ℕ
  offset : Ω → ℕ
  inactive : ∀ ω, point ω ∉ group → base ω = 0 ∧ offset ω = 0

namespace Cluster
variable (C : Cluster Ω G)

def row (ω : Ω) (k : ℕ) := C.offset ω + C.base ω * k
def single (σ : G) (m k : ℕ) (ω : Ω) := C.row ω (if C.point ω = σ then k else m)
def lines (σ : G) (m : ℕ) (a : I → ℕ) (ω : Ω) (i : I) := C.single σ m (a i) ω
def place (a : I → ℕ) (ω : Ω) (i : I) := C.row ω (a i)
def midway (S : Finset G) (a b : I → ℕ) (ω : Ω) (i : I) :=
  C.row ω (if C.point ω ∈ S then b i else a i)

omit [DecidableEq G] in
lemma row_le (ω : Ω) {i k : ℕ} (hi : i ≤ k) : C.row ω i ≤ C.row ω k := by
  unfold row; gcongr

omit [Fintype I] [DecidableEq I]
lemma finish (a b : I → ℕ) : C.midway C.group a b = C.place b := by
  funext ω i
  by_cases he : C.point ω ∈ C.group
  · simp [midway,place,he]
  simp [midway,place,row,(C.inactive _ he).2,(C.inactive _ he).1]

lemma start (a b : I → ℕ) : C.midway ∅ a b = C.place a := by
  funext ω i; simp [midway,place]

end Cluster

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Hypotheses for one cluster and the resulting potential on order lists.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
structure Supply (K : Type) [Field K] [NumberField K] (C : Cluster Ω G)
    (ι₀ ρ : (Ω → ℕ) → ℝ → Prop) (A : (Ω → ℕ) → ℝ) (s : Rates)
    (l : ℕ) (α β : ℝ) (γ : G → ℝ) : Prop where
  center : Served K ι₀ ρ A s (fun ω => C.row ω l)
  edge : ∀ σ ∈ C.group, ∀ m k, m ≤ 2*l → k ≤ 2*l →
    Served K ι₀ ρ A s (C.single σ m k)
  change : ∀ σ ∈ C.group, ∀ m i k, m ≤ 2*l → i ≤ 2*l → k ≤ 2*l →
    A (C.single σ m k) - A (C.single σ m i) =
      motion α β (γ σ) (nearby l i) (nearby l k) (nearby l m)

def potential (α β : ℝ) (γ : G → ℝ) (d₀ : ℕ) (a : MonoIdx l → ℕ) (σ : G) :=
  ∑ i, gauge α β (γ σ) d₀ (nearby l (a i))

def rows (l : ℕ) : ℝ := Fintype.card (MonoIdx l)

lemma Supply.pay (H : Supply K C ι₀ ρ A s l α β γ)
    (hs : σ ∈ C.group) (ha : Leap l d₀ m a b) :
    value A (C.lines σ m b) - value A (C.lines σ m a) ≤
      potential α β γ d₀ b σ - potential α β γ d₀ a σ := by
  unfold value potential
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  change A (C.single σ m (b i)) - A (C.single σ m (a i)) ≤ _
  rw [H.change σ hs _ _ _ ha.edge (ha.old i) (ha.now i)]
  exact ha.cost α β (γ σ) i

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
One chosen automorphism moves, while all others retain their lists.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
lemma Cluster.at_spot (C : Cluster Ω G) (hs : σ ∉ S) (a b : MonoIdx l → ℕ)
    (m : ℕ) (ω : Ω) (he : C.point ω = σ) :
    C.lines σ m b ω = C.midway (insert σ S) a b ω ∧
      C.lines σ m a ω = C.midway S a b ω := by
  constructor <;> funext i <;> simp [lines,single,midway,he,hs]

lemma Cluster.away (C : Cluster Ω G) (S : Finset G) (a b : MonoIdx l → ℕ)
    (m : ℕ) (ω : Ω) (he : C.point ω ≠ σ) :
    C.midway S a b ω = C.midway (insert σ S) a b ω ∧
    C.lines σ m b ω = C.lines σ m a ω := by
  constructor <;> funext i <;> simp [lines,single,midway,he]

lemma Cluster.ordered {U : Finset G} (C : Cluster Ω G) (he : a ≤ b) (hS : S ⊆ U)
    (ω : Ω) : C.midway S a b ω ≤ C.midway U a b ω := by
  intro i
  apply C.row_le
  by_cases ht : C.point ω ∈ S
  · simp [ht,hS ht]
  simp only [ite_eq_right ht]
  split
  · exact he i
  exact le_rfl

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The auxiliary block is the earlier of the two factors for an increase.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
def Bases.spotRaise (F : Bases K G (MonoIdx l) w) (C : Cluster Ω G)
    (h : Capacity (MonoIdx l) s w) (hs : σ ∉ S)
    (ha : ∀ i, m ≤ a i) (hab : a ≤ b) :
    Step ((Space.plain K (C.lines σ m b)).plus (F.live C.point (C.midway S a b)))
      ((Space.plain K (C.lines σ m a)).plus (F.live C.point (C.midway (insert σ S) a b)))
      (splitStamp _ _) w := by
  refine raiseStep h (F.nice σ) ?_ ?_ ?_
  · exact fun ω => F.nice (C.point ω)
  · rfl
  intro ω
  by_cases he : C.point ω = σ
  · left
    obtain ⟨hc,hd⟩ := C.at_spot hs a b m ω he
    exact ⟨congrArg F.mat he,hc,hd,C.ordered hab (subset_insert ..) ω⟩
  right
  obtain ⟨hc,hd⟩ := C.away S a b m ω he
  refine ⟨hc,hd,?_⟩
  intro i j
  change C.single σ m (b i) ω ≤ C.midway S a b ω j
  simp only [Cluster.single,ite_eq_right he,Cluster.midway]
  apply C.row_le
  split
  · exact (ha j).trans (hab j)
  exact ha j

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The live block is the earlier factor for a decrease.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
def Bases.spotLower (F : Bases K G (MonoIdx l) w) (C : Cluster Ω G)
    (h : Capacity (MonoIdx l) s w) (hs : σ ∉ S)
    (ha : ∀ i, a i ≤ m) (hab : b ≤ a) :
    Step ((F.live C.point (C.midway S a b)).plus (Space.plain K (C.lines σ m b)))
      ((F.live C.point (C.midway (insert σ S) a b)).plus (Space.plain K (C.lines σ m a)))
      (splitStamp _ _) w := by
  refine lowerStep h (F.nice σ) ?_ ?_
  · rfl
  intro ω
  by_cases he : C.point ω = σ
  · left
    obtain ⟨hc,hd⟩ := C.at_spot hs a b m ω he
    refine ⟨congrArg F.mat he,hc,hd,?_⟩
    intro i
    change C.midway (insert σ S) a b ω i ≤ C.midway S a b ω i
    simp only [Cluster.midway,he,mem_insert_self,ite_true,ite_eq_right hs]
    exact C.row_le _ (hab i)
  right
  obtain ⟨hc,hd⟩ := C.away S a b m ω he
  refine ⟨hc,hd,?_⟩
  intro i j
  change C.midway S a b ω i ≤ C.single σ m (b j) ω
  simp only [Cluster.single,ite_eq_right he,Cluster.midway]
  apply C.row_le
  split
  · exact (hab i).trans (ha i)
  exact ha i

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Cost of changing a single automorphism in the interlacing schedule.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
lemma Supply.spot (H : Supply K C ι₀ ρ A s l α β γ) (F : Bases K G (MonoIdx l) w)
    (hc : Capacity (MonoIdx l) s w) (ha : Leap l d₀ m a b)
    (hσ : σ ∈ C.group) (hs : σ ∉ S) :
    Runs ι₀ ρ (F.live C.point (C.midway S a b)) (F.live C.point (C.midway (insert σ S) a b))
      (rows l * s.packets)
      (potential α β γ d₀ b σ - potential α β γ d₀ a σ + rows l*s.loose) (18*w) := by
  have hf : ∀ i, Served K ι₀ ρ A s (fun ω => C.lines σ m b ω i) :=
    fun i => H.edge σ hσ m _ ha.edge (ha.now i)
  have hg : ∀ i, Served K ι₀ ρ A s (fun ω => C.lines σ m a ω i) :=
    fun i => H.edge σ hσ m _ ha.edge (ha.old i)
  have he := add_le_add_left (H.pay hσ ha) (rows l*s.loose)
  rcases ha.direction with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · exact (raise_cost hc hf hg (F.spotRaise C hc hs h₀ h₁)).mono le_rfl he le_rfl
  exact (lower_cost hc hf hg (F.spotLower C hc hs h₀ h₁)).mono le_rfl he le_rfl

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Perform one transition on a finite subset of the cluster.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
def walk : ℕ → ℝ
  | 0 => 1
  | j+1 => 2*(walk j+18)

lemma Supply.sweep (H : Supply K C ι₀ ρ A s l α β γ) (F : Bases K G (MonoIdx l) w)
    (hc : Capacity (MonoIdx l) s w) (ha : Leap l d₀ m a b) (hs : S ⊆ C.group) :
    Runs ι₀ ρ (F.live C.point (C.place a)) (F.live C.point (C.midway S a b))
      (S.card * (rows l * s.packets))
      ((∑ σ ∈ S, potential α β γ d₀ b σ) - (∑ σ ∈ S, potential α β γ d₀ a σ) +
        S.card * (rows l*s.loose)) (walk S.card * w) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [C.start]
    simp only [card_empty,Nat.cast_zero,zero_mul,sum_empty,sub_zero,add_zero,walk,one_mul]
    exact Runs.self _ hc.one hc.small
  | @insert σ S hσ ih =>
    have he := H.spot F hc ha (hs (mem_insert_self ..)) hσ
    have hu := ih ((subset_insert _ _).trans hs)
    rw [card_insert_of_notMem hσ,sum_insert hσ,sum_insert hσ,walk,Nat.cast_add,Nat.cast_one]
    exact (hu.thenDo he).mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Move the upper and then the lower edge. The intermediate potential cancels.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
def levelPot (S : Finset G) (α β : ℝ) (γ : G → ℝ) (l d₀ h : ℕ) :=
  ∑ σ ∈ S, potential α β γ d₀ (levels l h h) σ

lemma Supply.round (H : Supply K C ι₀ ρ A s l α β γ) (F : Bases K G (MonoIdx l) w)
    (hc : Capacity (MonoIdx l) s w) (hh : h+d₀ ≤ l) :
    Runs ι₀ ρ (F.live C.point (C.place (levels l h h)))
      (F.live C.point (C.place (levels l (h+d₀) (h+d₀))))
      (2*C.group.card * (rows l * s.packets))
      (levelPot C.group α β γ l d₀ (h+d₀) - levelPot C.group α β γ l d₀ h +
        2*C.group.card * (rows l*s.loose)) (4*walk C.group.card*w) := by
  have hx := H.sweep F hc (leap_up (Nat.le_add_right h d₀) hh le_rfl) (Subset.refl C.group)
  have hy := H.sweep F hc (leap_down (Nat.le_add_right h d₀) hh le_rfl) (Subset.refl C.group)
  rw [C.finish] at hx hy
  unfold levelPot
  exact (hx.thenDo hy).mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
An arbitrary prescribed number of equal-width clipping rounds.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
def tower (m : ℕ) : ℕ → ℝ
  | 0 => 6
  | j+1 => 2*(tower m j + 4*walk m)

omit [DecidableEq G] in
lemma start_pot (S : Finset G) (α β : ℝ) (γ : G → ℝ) (l d₀ : ℕ) :
    levelPot S α β γ l d₀ 0 = 0 := by simp [levelPot,potential,levels_start,gauge,nearby]

lemma Supply.rounds (H : Supply K C ι₀ ρ A s l α β γ) (F : Bases K G (MonoIdx l) w)
    (hc : Capacity (MonoIdx l) s w) (hh : j*d₀ ≤ l) :
    Runs ι₀ ρ (empty K Ω) (F.live C.point (C.place (levels l (j*d₀) (j*d₀))))
      (rows l * (3+4*s.k) + j*(2*C.group.card * (rows l*s.packets)))
      (rows l * (A (fun ω => C.row ω l) + s.supply) +
        levelPot C.group α β γ l d₀ (j*d₀) + j*(2*C.group.card * (rows l*s.loose)))
      (tower C.group.card j*w) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,levels_start,add_zero,start_pot,tower]
    exact F.initial C.point hc H.center
  | succ j ih =>
    rw [Nat.succ_mul j d₀] at hh ⊢
    have ht := (ih (by omega)).thenDo (H.round F hc hh)
    rw [tower,Nat.cast_add j 1,Nat.cast_one]
    exact ht.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The first, second and absolute centered moments of the full list.
-/
noncomputable section
namespace OrderTriple.Exchange
open Real Finset OrderTriple.Sym
open scoped Classical
variable {l j k u v d H h m : ℕ} {α β γ x y z D : ℝ}
def radiusSum (l : ℕ) := ∑ i : MonoIdx l, |nearby l i.val|

lemma first_end (l : ℕ) : ∑ i : MonoIdx l, nearby l i.val = 0 := by
  unfold nearby
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  change linear (2*l) - (Fintype.card (Fin (2*l+1)):ℝ) * l = 0
  rw [linear_eq,Fintype.card_fin]
  push_cast
  ring

lemma second_end (l : ℕ) : ∑ i : MonoIdx l, (nearby l i.val)^2 = index (2*l)/2 := by
  rw [index_square]
  suffices ∀ i : MonoIdx l, nearby l i.val = i.val - (↑(2*l:ℕ):ℝ)/2 by
    simp only [this,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  intro i
  unfold nearby
  push_cast
  ring

lemma radius_sum_le (l : ℕ) : radiusSum l ≤ Fintype.card (MonoIdx l) * (l:ℝ) := by
  unfold radiusSum
  apply le_trans (b:=∑ _ : MonoIdx l, (l:ℝ))
  · apply sum_le_sum
    intro i _
    have he : (i.val:ℝ) ≤ 2*l := by exact_mod_cast (show i.val ≤ 2*l by omega)
    unfold nearby
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  simp

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The terminal potential for a common nonnegative order profile.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
def capEnd (α β : ℝ) (l d₀ : ℕ) :=
  (α-β)*(index (2*l)/2) + 2*d₀*|β| * (rows l*l)

omit [DecidableEq G] in
lemma terminal_le (α β : ℝ) (γ : G → ℝ) (l d₀ : ℕ) (σ : G) :
    potential α β γ d₀ (levels l l l) σ ≤ capEnd α β l d₀ := by
  rw [levels_end]
  simp only [potential,gauge,sum_add_distrib,← mul_sum,first_end,second_end,mul_zero,zero_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (radius_sum_le l) (by positivity)) _

omit [DecidableEq G] in
lemma end_pot (S : Finset G) (α β : ℝ) (γ : G → ℝ) (l d₀ : ℕ) :
    levelPot S α β γ l d₀ l ≤ S.card * capEnd α β l d₀ := by
  apply le_trans (sum_le_sum (s:=S) (fun σ _ => terminal_le α β γ l d₀ σ))
  rw [sum_const,nsmul_eq_mul]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform scalar-operation overhead per automorphism.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
def Rates.packetQuota (s : Rates) (j : ℕ) := 3+4*(s.k:ℝ)+2*j*s.packets
def Rates.costQuota (s : Rates) (j : ℕ) := s.supply+2*j*s.loose

lemma rows_pos (l : ℕ) : 0 < rows l := by simp [rows,MonoIdx]; positivity

lemma packet_budget (s : Rates) {k : ℕ} (hk : 0 < k) (j l : ℕ) :
    rows l * (3+4*s.k) + j*(2*k * (rows l*s.packets)) ≤
      k * (rows l * s.packetQuota j) := by
  have he : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp := rows_pos l
  have h := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ rows l * (3+4*s.k) by positivity)
  unfold Rates.packetQuota
  linarith only [h]

lemma fee_budget (s : Rates) {k : ℕ} (hk : 0 < k) (j l : ℕ) (X Y : ℝ) :
    rows l * (X + s.supply) + k*Y + j*(2*k*(rows l*s.loose)) ≤
      rows l * X + k * (Y + rows l*s.costQuota j) := by
  have he : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h := mul_nonneg (sub_nonneg.mpr he) (mul_nonneg (rows_pos l).le s.supply_ge)
  unfold Rates.costQuota
  linarith only [h]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Terminal bound for the complete symmetric block over one cluster.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
lemma Supply.all (H : Supply K C ι₀ ρ A s l α β γ) (F : Bases K G (MonoIdx l) w)
    (hc : Capacity (MonoIdx l) s w) (hj : j*d₀ = l) (hne : C.group.Nonempty) :
    Runs ι₀ ρ (empty K Ω) (F.live C.point (C.place (fun i : MonoIdx l => i.val)))
      (C.group.card * (rows l * s.packetQuota j))
      (rows l * A (fun ω => C.row ω l) + C.group.card *
        (capEnd α β l d₀ + rows l*s.costQuota j)) (tower C.group.card j*w) := by
  have hg := H.rounds F hc hj.le
  rw [hj,levels_end] at hg
  have he := card_pos.mpr hne
  apply hg.mono (packet_budget s he _ _) _ le_rfl
  exact le_trans (add_le_add_left (add_le_add_right
    (end_pot C.group α β γ l d₀) _) _) (fee_budget s he _ _ _ _)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Disjoint full fibres of the order list.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
variable [Fintype G] {part : G → Finset G} {t : Ω → G}
    {f : Ω → MonoIdx l → ℕ} {p c R : ℝ}
def isolate (t : Ω → G) (f : Ω → MonoIdx l → ℕ) (S : Finset G) (ω : Ω) :=
  if t ω ∈ S then f ω else 0

omit [Nonempty Ω] [Fintype G] in
lemma isolate_disjoint {T : Finset G} (h : Disjoint S T) :
    ∀ ω, isolate t f S ω = 0 ∨ isolate t f T ω = 0 := by
  intro ω
  by_cases he : t ω ∈ S
  · right; simp [isolate,Finset.disjoint_left.mp h he]
  left; simp [isolate,he]

omit [Nonempty Ω] [Fintype G] in
lemma isolate_add {T : Finset G} (h : Disjoint S T) :
    isolate t f S + isolate t f T = isolate t f (S ∪ T) := by
  funext ω
  by_cases he : t ω ∈ S
  · simp [isolate,he,Finset.disjoint_left.mp h he]
  simp [isolate,he]

def Closed (part : G → Finset G) (S : Finset G) := ∀ σ ∈ S, part σ ⊆ S

omit [Nonempty Ω] [Fintype G] in
lemma Closed.diff (h : Closed part S) (he : ∀ i k, k ∈ part i → part i = part k) (hr : ∀ i, i ∈ part i) (σ : G) :
    Closed part (S \ part σ) := by
  intro i hi k hk
  obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨h i hi' hk,fun hh => hi'' ?_⟩
  rw [he σ k hh,← he i k hk]
  exact hr i

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Width of a sequence of disjoint sums.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
variable [Fintype G] {part : G → Finset G} {t : Ω → G}
    {f : Ω → MonoIdx l → ℕ} {p c R : ℝ}
def stack (R : ℝ) (n : ℕ) := 16^n * (1+|R|)

lemma stack_one (R : ℝ) (j : ℕ) : 1 ≤ stack R j := by
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_right (abs_nonneg _))

lemma stack_ge (R : ℝ) (j : ℕ) : R ≤ stack R j := by
  unfold stack
  calc
    R ≤ 1 + |R| := by linarith [le_abs_self R]
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

lemma stack_add (R : ℝ) {m n : ℕ} (h : m < n) :
    2 * (stack R m + R + 4) ≤ stack R n := by
  have he : stack R (m+1) ≤ stack R n :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) h) (by positivity)
  have hh : stack R (m+1) = 16 * stack R m := by unfold stack; rw [pow_succ]; ring
  linarith [stack_one R m,stack_ge R m]

def drift (e j : ℕ) := ∑ k ∈ range (e+1), |tower k j|

lemma drift_ge {k e : ℕ} (hk : k ≤ e) (j : ℕ) : tower k j ≤ drift e j :=
  (le_abs_self _).trans (single_le_sum (fun i _ => abs_nonneg (tower i j))
    (mem_range.mpr (Nat.lt_succ_of_le hk)))

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Take one completed cluster at a time and sum into a single symmetric block.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
variable [Fintype G] {part : G → Finset G} {t : Ω → G}
    {f : Ω → MonoIdx l → ℕ} {p c R : ℝ}
omit [Fintype G] in
lemma gather_closed (hc : Capacity (MonoIdx l) s w) (h₀ : ρ 0 0)
    (hr : ∀ i, i ∈ part i) (he : ∀ i k, k ∈ part i → part i = part k)
    (hf : ∀ i, Runs ι₀ ρ (empty K Ω) (F.live t (isolate t f (part i)))
      ((part i).card*p) ((part i).card*c) (R*w))
    (hs : Closed part S) (hn : S.Nonempty) :
    Runs ι₀ ρ (empty K Ω) (F.live t (isolate t f S)) (S.card*p) (S.card*c)
      (stack R S.card * w) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨i,hi⟩ := hn
    have hsub := hs i hi
    by_cases hh : S = part i
    · rw [hh]
      exact (hf i).mono le_rfl le_rfl (mul_le_mul_of_nonneg_right (stack_ge ..) hc.nonneg)
    have hlt : S \ part i ⊂ S := by
      refine ⟨sdiff_subset,fun hu => ?_⟩
      exact (mem_sdiff.mp (hu hi)).2 (hr i)
    have hn' : (S \ part i).Nonempty := sdiff_nonempty.mpr fun h' => hh (Subset.antisymm h' hsub)
    have ha := ih _ hlt (hs.diff he hr i) hn'
    have hd : Disjoint (S \ part i) (part i) := Finset.disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
    have hb := Runs.join hc h₀ (isolate_disjoint hd) ha (hf i)
    rw [isolate_add hd,sdiff_union_of_subset hsub] at hb
    have hsum : ((S \ part i).card:ℝ) + (part i).card = S.card := by
      rw [← Nat.cast_add,← card_union_of_disjoint hd,sdiff_union_of_subset hsub]
    apply hb.mono
    · rw [← add_mul,hsum]
    · rw [← add_mul,hsum]
    calc
      _ = 2*(stack R (S \ part i).card + R + 4) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (stack_add _ (card_lt_card hlt)) hc.nonneg

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
An abstract symmetric packet presentation for common orders.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real
open scoped Classical BigOperators Matrix
variable {K G Ω : Type} [Field K] [NumberField K] [DecidableEq G]
  {ι₀ ρ : (Ω → ℕ) → ℝ → Prop} {A : (Ω → ℕ) → ℝ} {s : Rates} {C : Cluster Ω G}
  {l d₀ m h j : ℕ} {a b : MonoIdx l → ℕ} {α β w : ℝ} {γ : G → ℝ}
  {S : Finset G} {σ : G} {F : Bases K G (MonoIdx l) w}
variable [Nonempty Ω] 
variable [Fintype G] {part : G → Finset G} {t : Ω → G}
    {f : Ω → MonoIdx l → ℕ} {p c R : ℝ}
def overhead (e j : ℕ) := stack (drift e j) e

lemma gather_all [Nonempty G] (F : Bases K G (MonoIdx l) w) (hc : Capacity (MonoIdx l) s w)
    (h₀ : ρ 0 0) (hj : j*d₀ = l) (C : G → Cluster Ω G) {μ : ℝ}
    (ht : ∀ i, (C i).point = t)
    (hr : ∀ i, i ∈ (C i).group) (he : ∀ i k, k ∈ (C i).group → (C i).group = (C k).group)
    (hf : ∀ i, (C i).place (fun k : MonoIdx l => k.val) = isolate t f (C i).group)
    (hs : ∀ i, ∃ γ, Supply K (C i) ι₀ ρ A s l α β γ)
    (hm : ∀ i, A (fun ω => (C i).row ω l) = (C i).group.card * μ) :
    Runs ι₀ ρ (empty K Ω) (F.live t f)
      (Fintype.card G * (rows l*s.packetQuota j))
      (Fintype.card G * (rows l*μ + (capEnd α β l d₀ + rows l*s.costQuota j)))
      (overhead (Fintype.card G) j*w) := by
  let part := fun i => (C i).group
  have h (i : G) := ((hs i).choose_spec).all F hc hj ⟨i,hr i⟩
  have hu : Closed part univ := fun i _ => subset_univ _
  have hw (i : G) : Runs ι₀ ρ (empty K Ω) (F.live t (isolate t f (part i)))
      ((part i).card * (rows l*s.packetQuota j))
      ((part i).card * (rows l*μ + (capEnd α β l d₀ + rows l*s.costQuota j)))
      (drift (Fintype.card G) j*w) := by
    have hu' := h i
    rw [ht,hf,hm] at hu'
    unfold part
    exact hu'.mono le_rfl (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (drift_ge (card_le_univ _) _) hc.nonneg)
  have he' := gather_closed hc h₀ hr he hw hu univ_nonempty
  have hv : isolate t f univ = f := by funext ω; simp [isolate]
  rw [hv,card_univ] at he'
  exact he'

end OrderTriple.Exchange
end
