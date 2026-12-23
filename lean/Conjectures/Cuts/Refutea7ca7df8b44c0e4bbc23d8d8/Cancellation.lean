import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner005

-- SPDX-License-Identifier: Apache-2.0

/-!
# Cancellation with a repeated column

Independent proof from the last argument of the appendix of ZeHua Lu's
*Prime divisors of quotients of consecutive products and a problem of Erdős*
(2026), https://doi.org/10.5281/zenodo.25519038. At most one of the two
negative terms in the covariance identity can come close to the resonance 1:2.
-/
namespace Paired686
open Singmaster

def Estimate (N M e δ z : ℝ) : Prop :=
  |z| ≤ δ ∨ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
    |(a:ℝ)*N - b*M| ≤ e ∧ |z - 1/(12*a*b)| ≤ δ

theorem Estimate.lower {N M e δ z : ℝ} (h : Estimate N M e δ z) : -δ ≤ z := by
  rcases h with h | ⟨a,b,_,_,_,h⟩
  · exact (abs_le.mp h).1
  have hn : 0 ≤ (1:ℝ)/(12*a*b) := by positivity
  linarith [(abs_le.mp h).1]

theorem Estimate.upper {N M e δ z : ℝ} (h : Estimate N M e δ z)
    (he : 0 < e) (hM : 0 ≤ M) (hs : e < N-M) :
    z ≤ 1/24+δ ∧ (z ≤ 1/36+δ ∨ |N-2*M| ≤ e) := by
  rcases h with h | ⟨a,b,ha,hb,hab,hz⟩
  · have hz := (abs_le.mp h).2
    exact ⟨by linarith,Or.inl (by linarith)⟩
  have hlt : a < b := by
    by_contra! hge
    have h₁ : (b:ℝ) ≤ a := by exact_mod_cast hge
    have h₂ : (1:ℝ) ≤ b := by exact_mod_cast hb
    have h₃ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ N)
    have h₄ := le_mul_of_one_le_left (by linarith : 0 ≤ N-M) h₂
    linarith [(abs_le.mp hab).2]
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hmul := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) b)
  have ht := (abs_le.mp hz).2
  constructor
  · have hdiv : (1:ℝ)/(12*a*b) ≤ 1/24 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · by_cases h3 : 3 ≤ b
    · have hb3 : (3:ℝ) ≤ b := by exact_mod_cast h3
      have hdiv : (1:ℝ)/(12*a*b) ≤ 1/36 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      left; linarith
    · right
      have hb2 : b = 2 := by omega
      have ha1 : a = 1 := by omega
      simpa only [hb2,ha1,Nat.cast_ofNat,Nat.cast_one,one_mul] using hab

theorem one_column_fail {m x y e G B δ : ℝ} (c : ℝ → ℝ → ℝ)
    (hmx : 2*m ≤ x) (he : 0 < e) (heG : e < G) (hB : 8 ≤ B)
    (hδ : δ ≤ 1/10000)
    (hS : G ≤ m-m ∨ (G ≤ m ∧ G ≤ y-x))
    (hnear : ∀ N M : ℝ, Six m m x y N → Six m m x y M → e < N → e < M →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a:ℝ) ≤ B → (b:ℝ) ≤ B → Nat.Coprime a b →
        |(a:ℝ)*N - b*M| ≤ e → |c N M - 1/(12*a*b)| ≤ δ)
    (hfar : ∀ N M : ℝ, Six m m x y N → Six m m x y M → e < N → e < M →
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a:ℝ) ≤ B → (b:ℝ) ≤ B → Nat.Coprime a b →
        e < |(a:ℝ)*N - b*M|) → |c N M| ≤ δ)
    (hid : ∀ N : ℝ, Six m m x y N →
      |(c N m + c N (x-m) - c N x) - (c N m + c N (y-m) - c N y)| ≤ δ) :
    False := by
  obtain ⟨hm,hgap⟩ := hS.resolve_left (by linarith)
  have hy : e < y := by linarith
  have sy : Six m m x y y := by unfold Six; tauto
  have hx : Six m m x y x := by unfold Six; tauto
  have hxm : Six m m x y (x-m) := by unfold Six; tauto
  have hym : Six m m x y (y-m) := by unfold Six; tauto
  have est (M : ℝ) (hM : Six m m x y M) (h : e < M) :
      Estimate y M e δ (c y M) := by
    by_cases hno : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a:ℝ) ≤ B → (b:ℝ) ≤ B → Nat.Coprime a b →
        e < |(a:ℝ)*y - b*M|
    · exact Or.inl (hfar y M sy hM hy h hno)
    push Not at hno
    obtain ⟨a,b,ha,hb,ha',hb',hab,hclose⟩ := hno
    exact Or.inr ⟨a,b,ha,hb,hclose,hnear y M sy hM hy h a b ha hb ha' hb' hab hclose⟩
  have hy1 := hnear y y sy sy hy hy 1 1 le_rfl le_rfl
    (by push_cast; linarith) (by push_cast; linarith) (by decide) (by simpa using he.le)
  norm_num at hy1
  have h₁ := (est (x-m) hxm (by linarith)).lower
  obtain ⟨h₂,r₂⟩ := (est x hx (by linarith)).upper he (by linarith) (by linarith)
  obtain ⟨h₃,r₃⟩ := (est (y-m) hym (by linarith)).upper he (by linarith) (by linarith)
  have h₄ := (abs_le.mp (hid y sy)).2
  have h₅ := (abs_le.mp hy1).1
  rcases r₂ with r₂|r₂
  · linarith only [hδ,h₁,r₂,h₃,h₄,h₅]
  rcases r₃ with r₃|r₃
  · linarith only [hδ,h₁,h₂,r₃,h₄,h₅]
  linarith only [(abs_le.mp r₂).1,(abs_le.mp r₃).1,heG,hm,hmx]

end Paired686
