import Conjectures.Erdos.Oai14OrderTriple.Calibration

/-
SPDX-License-Identifier: Apache-2.0
Full price estimate, uniform in the word, initial segment and literal depth.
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
variable {u₀ m : ℕ} [NeZero q] (x : ℕ → Pick ν n) (hu : V.Rich u₀) (ha : a ≤ m₀)
open Degree

def costError (_V : Terrace F Z G Y ρ L ξ ν m₀) (d : ℝ) :=
  d+2*F.t + (m₀*levelCount T K n : ℕ)*|F.error| + H*_V.drift

lemma calibrate (pr : Profiles) (bo : Bose) (se : SegreTheory) (P : PriceSystem K)
    (hr : Readout.RangeOK S.union T (b.N u₀) η H H t z ε)
    (hd : b.allowance u₀ η t ε ≤ q*d) (h0 : 0 ≤ d)
    (hm : m ≤ u₀) [NeZero (D^m)] (hh : h ≤ t) (hl : 0 ≤ h) :
    |Crate.each P.C (V.packet x hu ha) (D^m) h t -
      Crate.nominal I q (D^m) (finrank ℚ K) (finrank ℚ K*S.baseWidth u₀) h t| ≤
      q*I.mass*V.costError d := by
  have hH : h ≤ H := hh.trans (le_trans (le_add_of_nonneg_right
    (add_nonneg hr.slope (mul_nonneg (Nat.cast_nonneg _) hr.tol))) (by
      rw [← add_assoc]; exact hr.room))
  have hI := I.mass_pos
  have hq : 0 ≤ (q:ℝ)*I.mass := by positivity
  have hs := V.close_spread x hu ha
  have hv := V.close_width x hu ha
  have hD := le_trans (abs_nonneg _) hv
  have hp : 0 ≤ (m₀*levelCount T K n : ℕ)*|F.error| := by positivity
  rw [costError,abs_le]
  constructor
  · obtain ⟨hc,hp',hn⟩ := V.flow x ha
    have h₀ := V.room_for x hu (Nat.zero_le _)
    have hb := history_lower (l:=V.run x a) pr bo se P hu.divides hr hm hh
      h₀ (V.room_for x hu ha) hc hp'
    have hfee : (V.run x a).length*F.error ≤ (m₀*levelCount T K n : ℕ)*|F.error| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.trans (Nat.mul_le_mul_right _ ha)) (abs_nonneg _))
    have hff := mul_le_mul_of_nonneg_left hfee hq
    have hbud := mul_le_mul_of_nonneg_left hd hI.le
    have hw := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 (mul_nonneg hq F.top)
    have hz := V.close_spread x hu (Nat.zero_le _)
    change Crate.nominal I q (D^m) (finrank ℚ K) (finrank ℚ K*S.baseWidth u₀) h t -
      (I.mass*b.allowance u₀ η t ε + 2*(V.packet x hu (Nat.zero_le _)).e +
      q*I.mass*((V.run x a).length*F.error)) - q*I.mass*H*(finrank ℚ K*S.baseWidth u₀) ≤
      Crate.each P.C (V.packet x hu ha) (D^m) h t - q*I.mass*H*(V.packet x hu ha).width at hb
    linarith only [hb,hff,hbud,hw,hz]
  · have hb := Crate.ceiling (m:=D^m) pr P (V.packet x hu ha) hl hh hH
    have hh' := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hl).trans (mul_le_mul_of_nonneg_right hH hD)) hq
    unfold Crate.nominal at hb ⊢
    linarith only [hb,hs,hh',mul_nonneg hq h0,mul_nonneg hq hp]

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Apply one collection of instructions to all packets at the last position.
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

variable {m : ℕ} [NeZero q] {J : Type} [Fintype J] [Nonempty J]
  (x : J → ℕ → Pick ν n) {u : J → ℕ} (hu : ∀ j, V.Rich (u j))
  (ha : a+1 ≤ m₀)

omit [NeZero q] in
lemma same_build {c c' : Load K T q} (hc : Suited c F) (hc' : Suited c' F)
    (he : c = c') : hc.build = hc'.build := by subst c'; rfl

lemma pass_level (pr : Profiles) (P : PriceSystem K) (ht : 0 ≤ t) (he : 3^T.height*t ≤ H)
    (y : Pick ν n) (hy : ∀ j, V.moves (V.level a) (x j a) = V.moves (V.level a) y) :
    Crate.Moves P (D^m) t (fun j => V.packet (x j) (hu j) (Nat.le_of_succ_le ha))
      (fun j => V.packet (x j) (hu j) ha) (levelCount T K n*|F.error|) := by
  let l := V.moves (V.level a) y
  let c := fun j => V.product (x j) (u j) a
  have h₀ := Nat.le_of_succ_le ha
  have hc (j) := V.room_for (x j) (hu j) h₀
  have hq (j) : V.product (x j) (u j) (a+1) = applyAll (c j) l := by
    rw [recursive,hy]
  have hf (j) : Suited (applyAll (c j) l) F := hq j ▸ V.room_for (x j) (hu j) ha
  have hq' : (fun j => V.packet (x j) (hu j) ha) = fun j => (hf j).build :=
    funext fun j => same_build _ _ (hq j)
  rw [hq']
  obtain ⟨hl,hs,_,_,hn⟩ := V.service (a:=V.level a) (by unfold level; omega) y
  apply Crate.Moves.mono (r:=l.length*F.error)
  · apply drive (R:=c) (l:=l) pr P ht he hc hf
    · exact fun j => (hl _ (V.record (x j) (hu j).divides h₀).fresh).1
    · intro j
      apply (hs _ _).1
      rw [show V.level a + 1 = m₀-a by unfold level; omega]
      exact V.above (x j) (u j) h₀
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (abs_nonneg _))

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The mixed output price falls by at most the total error for one level.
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

variable {m : ℕ} [NeZero q] {J : Type} [Fintype J] [Nonempty J]
  (x : J → ℕ → Pick ν n) {u : J → ℕ} (hu : ∀ j, V.Rich (u j))
  (ha : a+1 ≤ m₀)

def transition (_V : Terrace F Z G Y ρ L ξ ν m₀) :=
  levelCount T K n*|F.error| + 2*H*_V.drift

lemma mixed_price (pr : Profiles) (P : PriceSystem K) (ht : 0 ≤ t) (he : 3^T.height*t ≤ H)
    (y : Pick ν n) (hy : ∀ j, V.moves (V.level a) (x j a) = V.moves (V.level a) y)
    {A : Type} [Fintype A] (G' : Matrix A J (𝓞 K)) (d' : A → ℝ) (hd : ∀ i, d' i ≤ t) :
    Crate.cost P (fun j => V.packet (x j) (hu j) (Nat.le_of_succ_le ha)) (D^m) t G' d' ≤
      Crate.cost P (fun j => V.packet (x j) (hu j) ha) (D^m) t G' d' +
      ∑ _ : J, q*I.mass*V.transition := by
  have h₀ := Nat.le_of_succ_le ha
  have hb := V.pass_level (m:=m) x hu ha pr P ht he y hy G' d' hd
  have hi := I.mass_pos
  have hi' := F.top
  have hv : ∑ j, (q*I.mass*H*(V.packet (x j) (hu j) h₀).width -
      q*I.mass*H*(V.packet (x j) (hu j) ha).width) ≤ ∑ _ : J, q*I.mass*(2*H*V.drift) := by
    refine sum_le_sum fun j _ => ?_
    have hi : (V.packet (x j) (hu j) h₀).width -
        (V.packet (x j) (hu j) ha).width ≤ 2*V.drift := by
      linarith only [(abs_le.mp (V.close_width (x j) (hu j) h₀)).2,
        (abs_le.mp (V.close_width (x j) (hu j) ha)).1]
    rw [← mul_sub,show (q:ℝ)*I.mass*(2*H*V.drift) = q*I.mass*H*(2*V.drift) by ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [sum_sub_distrib] at hv
  unfold Crate.credit at hb
  simp only [transition,mul_add (q*I.mass),sum_add_distrib]
  linarith only [hb,hv]

end Terrace

end OrderTriple.Placement
end
