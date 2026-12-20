import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Weights
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

structure Affine where
  m : ℕ
  pos : 0 < m
  row : ℕ → ℕ × ℕ

def Affine.step (A : Affine) (x : ℕ) : ℕ :=
  let r := A.row (x % A.m)
  r.1 * (x / A.m) + r.2

inductive Affine.Hit (A : Affine) : ℕ → ℕ → Prop
  | stop {x} : x % A.m = 0 → A.Hit x 0
  | more {x n} : x % A.m ≠ 0 → A.Hit (A.step x) n → A.Hit x (n+1)

def Affine.Stops (A : Affine) (x : ℕ) := ∃ n, A.Hit x n

namespace Affine
variable {A : Affine} {x y z n : ℕ}

theorem Hit.tail (h : A.Hit x n) (hx : x % A.m ≠ 0) :
    ∃ m < n, A.Hit (A.step x) m := by
  cases h with
  | stop e => exact False.elim (hx e)
  | more _ h' => exact ⟨_, Nat.lt_succ_self _, h'⟩

def Pass (A : Affine) (x y : ℕ) :=
  (A.Stops y → A.Stops x) ∧ (∀ n, A.Hit x n → ∃ m ≤ n, A.Hit y m)

theorem Pass.refl (A : Affine) (x : ℕ) : A.Pass x x :=
  ⟨id, fun n h => ⟨n, le_refl _, h⟩⟩

theorem Pass.one (hx : x % A.m ≠ 0) (he : A.step x = y) : A.Pass x y := by
  subst y
  refine ⟨fun ⟨n, hn⟩ => ⟨n+1, .more hx hn⟩, fun n h => ?_⟩
  obtain ⟨m, hm, hh⟩ := h.tail hx
  exact ⟨m, le_of_lt hm, hh⟩

theorem Pass.trans (h : A.Pass x y) (g : A.Pass y z) : A.Pass x z := by
  refine ⟨fun e => h.1 (g.1 e), fun n hn => ?_⟩
  obtain ⟨m, hm, hh⟩ := h.2 n hn
  obtain ⟨l, hl, he⟩ := g.2 m hh
  exact ⟨l, le_trans hl hm, he⟩

end Affine

noncomputable section

def dispatch (K Q : ℕ) (op : Op) (z : ℕ) : ℕ × ℕ :=
  match op with
  | .inc i b => (K * (Q * wt i), K * (z * wt i) + (b+1))
  | .dec i b =>
    if wt i ∣ z then (K * (Q / wt i), K * (z / wt i) + (b+1))
    else (K * Q, K * z + (b+1))
  | .test i b c => (K * Q, K * z + ((if wt i ∣ z then c else b)+1))
  | .halt => (0,0)

namespace Search
variable (S : Search)

def sys : Affine :=
  ⟨S.K * prodW S.bound, Nat.mul_pos (by have := S.hk; omega) (prodW_pos _),
    fun j => dispatch S.K (prodW S.bound) (S.f (j % S.K - 1)) (j / S.K)⟩

def enc (a : ℕ) (s : Store) := S.K * pack S.bound s + (a+1)

theorem addr {a : ℕ} (ha : a+1 < S.K) (s : Store) :
    S.enc a s % S.sys.m % S.K = a+1 := by
  unfold enc
  rw [show S.sys.m = S.K * prodW S.bound from rfl, Nat.mod_mul_right_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ha]

theorem live {a : ℕ} (ha : a+1 < S.K) (s : Store) : S.enc a s % S.sys.m ≠ 0 := by
  intro h
  have hh := S.addr ha s
  rw [h, Nat.zero_mod] at hh
  omega

theorem decode {a : ℕ} (ha : a+1 < S.K) (s : Store) :
    S.sys.step (S.enc a s) =
    let r := dispatch S.K (prodW S.bound) (S.f a) (pack S.bound s % prodW S.bound)
    r.1 * (pack S.bound s / prodW S.bound) + r.2 := by
  have ed : S.enc a s / S.K = pack S.bound s := by
    unfold enc
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
  have e₁ : S.enc a s % S.sys.m / S.K = pack S.bound s % prodW S.bound := by
    rw [show S.sys.m = prodW S.bound * S.K from Nat.mul_comm _ _, Nat.mod_mul_left_div_self, ed]
  have e₂ : S.enc a s / S.sys.m = pack S.bound s / prodW S.bound := by
    rw [show S.sys.m = S.K * prodW S.bound from rfl, ← Nat.div_div_eq_div_mul, ed]
  unfold Affine.step
  rw [e₂]
  change (dispatch _ _ (S.f (S.enc a s % S.sys.m % S.K - 1)) (S.enc a s % S.sys.m / S.K)).1 *
      _ + (dispatch _ _ (S.f (S.enc a s % S.sys.m % S.K - 1)) (S.enc a s % S.sys.m / S.K)).2 = _
  rw [S.addr ha, e₁, Nat.add_sub_cancel]

private theorem linear (K Q w b : ℕ) :
    K * Q * (w / Q) + (K * (w % Q) + (b+1)) = K * w + (b+1) := by
  rw [← Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]

theorem inc {a b i : ℕ} (ha : a+1 < S.K) (hf : S.f a = .inc i b) (s : Store) :
    S.sys.step (S.enc a s) = S.enc b (up s i) := by
  have hi : i < S.bound := by simpa [hf, Op.reg] using S.inBound ha
  rw [S.decode ha, hf]
  simp only [dispatch, enc, pack_up hi]
  generalize pack S.bound s = w
  generalize prodW S.bound = Q
  calc
    _ = S.K * ((Q * (w / Q) + w % Q) * wt i) + (b+1) := by ring
    _ = _ := by rw [Nat.div_add_mod]

theorem dec {a b i : ℕ} (ha : a+1 < S.K) (hf : S.f a = .dec i b) (s : Store) :
    S.sys.step (S.enc a s) = S.enc b (down s i) := by
  have hi : i < S.bound := by simpa [hf, Op.reg] using S.inBound ha
  rw [S.decode ha, hf]
  simp only [dispatch, pack_test hi]
  by_cases h : s i = 0
  · have eq : down s i = s := by
      funext j
      by_cases hj : j = i <;> simp [down, put, h, hj]
    simp only [eq, h, ne_eq, not_true_eq_false, ite_false, enc]
    exact linear _ _ _ _
  · simp only [ite_eq_left h, enc]
    let Q := prodW S.bound
    let w := pack S.bound s
    have hq : wt i ∣ Q := wt_dvd hi
    have hz : wt i ∣ w % Q := (pack_test hi s).mpr h
    have e : (Q / wt i) * (w / Q) + (w % Q / wt i) = pack S.bound (down s i) := by
      apply Nat.eq_of_mul_eq_mul_left (prime_wt i).pos
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hq, Nat.mul_div_cancel' hz,
        Nat.div_add_mod, Nat.mul_comm (wt i)]
      exact pack_down hi s h
    rw [← Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, e]

theorem dispatchTest {a b c i : ℕ} (ha : a+1 < S.K) (hf : S.f a = .test i b c) (s : Store) :
    S.sys.step (S.enc a s) = S.enc (if s i = 0 then b else c) s := by
  have hi : i < S.bound := by simpa [hf, Op.reg] using S.inBound ha
  rw [S.decode ha, hf]
  simp only [dispatch, pack_test hi, ne_eq, ite_not, enc]
  exact linear _ _ _ _

theorem halt {a : ℕ} (ha : a+1 < S.K) (hf : S.f a = .halt) (s : Store) :
    S.sys.step (S.enc a s) = 0 := by
  rw [S.decode ha, hf]
  simp [dispatch]

theorem pass {a b : ℕ} {s t : Store} (p : Path S.f S.K a s b t) :
    S.sys.Pass (S.enc a s) (S.enc b t) := by
  induction p with
  | nil => exact .refl _ _
  | inc ha hf => exact .one (S.live ha _) (S.inc ha hf _)
  | dec ha hf => exact .one (S.live ha _) (S.dec ha hf _)
  | test ha hf => exact .one (S.live ha _) (S.dispatchTest ha hf _)
  | join _ _ ih jh => exact ih.trans jh

end Search
end
end ThreePCP
