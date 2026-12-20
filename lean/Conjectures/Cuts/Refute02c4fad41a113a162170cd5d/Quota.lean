import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Packet

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

def credit (c l : ℕ) := min c (l / 128)
def total (R c l : ℕ) :=
  if l = 0 then 0 else if l < 128*c then (2*l+1)*R else c*(256*R+2)
def lane (R c l : ℕ) := total R c l - credit c l * (256*R+2)
def load (R c l : ℕ) := total R c (l+1) - total R c l
def slots (t c l : ℕ) := t-2+(credit c (l+1)-credit c l)
def SafeLane (t a : ℕ) := a = 0 ∨ 3 ≤ a ∧ a ≤ t-3

theorem credit_zero (c : ℕ) : credit c 0 = 0 := by simp [credit]
theorem credit_end {c l : ℕ} (h : 128*c ≤ l) : credit c l = c := by unfold credit; omega

@[simp] theorem lane_zero (R c : ℕ) : lane R c 0 = 0 := by simp [lane, total, credit_zero]

theorem lane_end (R : ℕ) {c l : ℕ} (h : 128*c ≤ l) : lane R c l = 0 := by
  rw [lane, credit_end h]
  by_cases hl : l = 0
  · subst l; simp [total]
  · simp [total, hl, not_lt.mpr h]

structure Quota (t R c : ℕ) : Prop where
  big : 1000000000 ≤ R
  scale : t = 256*R+1
  pos : 0 < c
  cap : c ≤ 32

namespace Quota
variable {t R c : ℕ} (Q : Quota t R c)
include Q

theorem width : 32 ≤ t := by have := Q.scale; have := Q.big; omega

theorem accounting (l : ℕ) :
    total R c l = credit c l * (t+1) + lane R c l ∧ SafeLane t (lane R c l) ∧
    (lane R c l = 0 → l = 0 ∨ credit c l = c) := by
  have hR := Q.big
  have hc := Q.cap
  have ht := Q.scale
  by_cases h : l = 0
  · subst l; simp [total,credit_zero,SafeLane]
  by_cases h₁ : 128*c ≤ l
  · rw [lane_end R h₁, credit_end h₁, ht]
    simp [total, h, not_lt.mpr h₁, SafeLane]
  have hg : credit c l = l / 128 := by unfold credit; omega
  have h₂ : l % 128 < 128 := Nat.mod_lt _ (by decide)
  have h₃ : 1*R ≤ (2*(l % 128)+1)*R := Nat.mul_le_mul_right _ (by omega)
  have h₄ : (2*(l % 128)+1)*R ≤ 255*R := Nat.mul_le_mul_right _ (by omega)
  have e : (2*l+1)*R = (l/128)*(256*R)+(2*(l % 128)+1)*R := by
    calc
      _ = (2*(128*(l/128)+l % 128)+1)*R := by rw [Nat.div_add_mod]
      _ = _ := by ring
  rw [lane, total, ite_eq_right h, ite_eq_left (lt_of_not_ge h₁), hg, ht, e,
    Nat.mul_add (l/128) (256*R) 2]
  unfold SafeLane
  omega

theorem safe (l : ℕ) : SafeLane t (lane R c l) := (Q.accounting l).2.1

theorem load_bound (l : ℕ) :
    (l < 128*c ∧ R ≤ load R c l ∧ load R c l ≤ 3*R) ∨
    (128*c ≤ l ∧ load R c l = 0) := by
  have hR := Q.big
  have hc := Q.pos
  have he := Q.cap
  unfold load
  by_cases h : 128*c ≤ l
  · right; refine ⟨h, ?_⟩
    simp only [total, ite_eq_right (by omega : l ≠ 0), ite_eq_right (by omega : l+1 ≠ 0),
      ite_eq_right (by omega : ¬ l < 128*c), ite_eq_right (by omega : ¬ l+1 < 128*c),
      Nat.sub_self]
  left; refine ⟨by omega,?_⟩
  by_cases h₀ : l = 0
  · subst l
    simp only [total, ite_true, ite_eq_right (by decide : (0:ℕ)+1 ≠ 0),
      ite_eq_left (by omega : 0+1 < 128*c)]
    omega
  by_cases h₁ : l+1 < 128*c
  · have e : (2*(l+1)+1)*R = (2*l+1)*R + 2*R := by ring
    simp only [total, ite_eq_right h₀, ite_eq_right (by omega : l+1 ≠ 0),
      ite_eq_left h₁, ite_eq_left (by omega : l < 128*c), e]
    omega
  · have e : c*(256*R+2) = (2*l+1)*R + R+2*c := by
      calc
        _ = (256*c)*R + 2*c := by ring
        _ = _ := by rw [show 256*c = 2*l+1+1 by omega, Nat.add_mul, one_mul]
    simp only [total, ite_eq_right h₀, ite_eq_right (by omega : l+1 ≠ 0),
      ite_eq_right h₁, ite_eq_left (by omega : l < 128*c), e]
    omega

theorem load_le (l : ℕ) : load R c l ≤ 3*R := by have := Q.load_bound l; omega

theorem balance (l : ℕ) : slots t c l * (t+1) + lane R c (l+1) =
    lane R c l + (t-2)*(t+1) + load R c l := by
  have h₀ := (Q.accounting l).1
  have h₁ := (Q.accounting (l+1)).1
  have hg : credit c l + (credit c (l+1)-credit c l) = credit c (l+1) := by unfold credit; omega
  have em := congrArg (fun a => a*(t+1)) hg
  rw [Nat.add_mul] at em
  have hle : total R c l ≤ total R c (l+1) := by
    rcases Q.load_bound l with ⟨_,hl,_⟩ | ⟨hl,_⟩
    · have := Q.big; unfold load at hl; omega
    · have := Q.pos
      rw [total, total, ite_eq_right (by omega : l+1 ≠ 0), ite_eq_right (by omega : l ≠ 0),
        ite_eq_right (by omega : ¬ l < 128*c), ite_eq_right (by omega : ¬ l+1 < 128*c)]
  rw [slots, Nat.add_mul, load]
  omega

theorem counts (l : ℕ) : slots t c l + 2 + credit c l = t + credit c (l+1) := by
  have := Q.width
  unfold slots credit
  omega

end Quota
end ThreePCP
