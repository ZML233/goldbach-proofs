import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridScale

/-!
Exact sizes for one scale change. The available length counts
multiples of the full base modulus and is rounded down just once.
-/

namespace GN06.SizeBudget

open GN06.Segments Finset

variable {S : Segment} {s j K M X N b p : ℕ}

def length (S : Segment) (s j : ℕ) : ℕ :=
  scale (advance j) / (10000 * baseModulus S (2^s) j)

/-- All statements use natural numbers, including both sides of
the comparisons involving the rounded length. -/
structure Bounds (s j K M X N : ℕ) : Prop where
  powerN : 2^(3*K) ≤ N
  wideN : 2^(3000000*j) ≤ N
  lower : 10000*M*N ≤ X
  upper : X ≤ 20000*M*N
  extra : M*(N+2) ≤ X
  old : 10000*(Layout.bound j+1) ≤ X
  newCut : 2*cut (2^s) K ≤ X
  prime : ∀ p : ℕ, p.Prime → ¬ p ∣ M → 2^j ≤ p
  window : K^500 < 2^(1024*j)
  modulus : 10000*M ≤ X

theorem base_pos (hS : S.Fits b j) : 0 < baseModulus S b j := by
  unfold baseModulus Centers.modulus
  exact Nat.mul_pos (by decide) (prod_pos fun p hp => (hS.primes p hp).pos)

theorem old_cut (hb : 0 < b) (hj : b ≤ j) : 2^j ≤ cut b j := by
  rw [cut, Nat.le_div_iff_mul_le hb, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hj

theorem outside (hb : 0 < b) (hj : b ≤ j) (hp : p.Prime)
    (hn : ¬ p ∣ baseModulus S b j) : 2^j < p := by
  apply (old_cut hb hj).trans_lt
  by_contra! hc
  have hu : p ∈ S.used (cut b j) :=
    mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc),hp⟩)
  have hd : p ∣ Centers.modulus (S.used (cut b j)) :=
    dvd_prod_of_mem (fun q => q) hu
  exact hn (dvd_mul_of_dvd_right hd 4)

theorem advance_lower (hj : 24 ≤ j) : 1000000*j ≤ advance j := by
  have hp : 10000000 ≤ copies j :=
    (by decide : 10000000 ≤ 2^24).trans (Nat.pow_le_pow_right (by decide) hj)
  have hh := Nat.mul_le_mul_left j hp
  unfold advance cost
  omega

theorem cost_bound (k : ℕ) : cost k ≤ 2^(k+k) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

theorem new_cut (b : ℕ) (hK : 1 ≤ K) : 2*cut b K ≤ scale K := by
  have hh : cut b K ≤ 2^(K+K) := (Nat.div_le_self _ _).trans (cost_bound K)
  calc
    _ ≤ 2 * 2^(K+K) := Nat.mul_le_mul_left 2 hh
    _ = 2^(1+(K+K)) := by rw [Nat.pow_add 2 1, Nat.pow_one]
    _ ≤ scale K := Nat.pow_le_pow_right (by decide) (by omega)

theorem below_power {a c : ℕ} (hj : (j+j)*a < c) :
    (advance j)^a < 2^c := by
  have hu : advance j ≤ 2^(j+j) := (Nat.div_le_self _ _).trans (cost_bound j)
  apply (Nat.pow_le_pow_left hu a).trans_lt
  rw [← Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) hj

theorem window_bound (hj : 0 < j) : (advance j)^500 < 2^(1024*j) :=
  below_power (by omega)

theorem old_bound (hs : 32 ≤ s) (hj : 239*2^s ≤ j) :
    10000*(Layout.bound j+1) ≤ scale (advance j) := by
  have ht : s < 2^s := Nat.lt_two_pow_self
  have hb : 2^13 ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans _ (GridBounds.old_span (by omega : 5 ≤ j) (by omega : s ≤ j))
  exact Nat.mul_le_mul_right _ (by omega)

theorem power_length (hK : 32 ≤ K) (hm : 0 < M)
    (hsize : M^100000 ≤ scale K) : 2^(3*K) ≤ scale K / (10000*M) := by
  have hM := GridScale.modulus_le hK hsize
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10000) hm)]
  have hP := Nat.mul_le_mul (by decide : 10000 ≤ 2^14) hM
  apply (Nat.mul_le_mul_left _ hP).trans
  rw [← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The only rounding argument. The remainder is less than one
modulus block, and at least one such block was retained. -/
theorem rounding (hm : 0 < M) (hN : N = X / (10000*M)) (hn : 1 ≤ N) :
    10000*M*N ≤ X ∧ X ≤ 20000*M*N ∧ M*(N+2) ≤ X ∧ 10000*M ≤ X := by
  have hp : 0 < 10000*M := Nat.mul_pos (by decide) hm
  have hl : 10000*M*N ≤ X := hN.symm ▸ Nat.mul_div_le X (10000*M)
  have hu := Nat.mod_add_div X (10000*M)
  have hr := Nat.mod_lt X hp
  have hv : 10000*M ≤ 10000*M*N := Nat.le_mul_of_pos_right _ hn
  rw [← hN] at hu
  rw [Nat.mul_assoc 10000 M] at hl hu hv
  rw [Nat.mul_assoc 10000 M, Nat.mul_assoc 20000 M, Nat.mul_add, Nat.mul_two]
  exact ⟨hl,by omega,by omega,hv.trans hl⟩

theorem base_power (hS : S.Fits (2^s) j) (hs : 32 ≤ s) (hj : 239*2^s ≤ j) :
    (baseModulus S (2^s) j)^100000 ≤ scale (advance j) := by
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  have h₁ := old_cut hb (by omega : 2^s ≤ j)
  have h₂ : 239 ≤ 2^j :=
    (by decide : 239 ≤ 2^8).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm := Nat.pow_le_pow_right (base_pos hS) (by decide : 1 ≤ 7)
  rw [Nat.pow_one] at hm
  exact enlarged_modulus hS (by omega) (h₂.trans h₁) (Nat.pow_le_pow_right (by decide) hs) hm

/-- A single threshold is sufficient. It already forces j above 24
and above s, which are the requirements in the old-segment estimates. -/
theorem bounds (hS : S.Fits (2^s) j) (hs : 32 ≤ s) (hj : 239*2^s ≤ j) :
    Bounds s j (advance j) (baseModulus S (2^s) j) (scale (advance j)) (length S s j) := by
  have hb : 0 < 2^s := Nat.pow_pos (by decide)
  have hk := advance_lower (by omega : 24 ≤ j)
  have hm := base_pos hS
  have hn : 2^(3*advance j) ≤ length S s j :=
    power_length (by omega) hm (base_power hS hs hj)
  have hw : 2^(3000000*j) ≤ length S s j :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3000000*j ≤ 3*advance j)).trans hn
  have hp : 0 < length S s j := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  obtain ⟨hl,hu,he,hmod⟩ := rounding (X := scale (advance j)) hm rfl hp
  exact ⟨hn,hw,hl,hu,he,old_bound hs hj,new_cut _ (by omega),
    fun _ hp' hd => (outside hb (by omega) hp' hd).le,window_bound (by omega),hmod⟩


end GN06.SizeBudget
