import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Tests
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Height
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Exclusion

/-
SPDX-License-Identifier: Apache-2.0
Connection between the height bound and the finite certificates.
-/

/-
The integer tests compute the analytic bounds. They are decreasing
in each coordinate when the orders at two and three are fixed.
-/
namespace Neighbours.Check

variable {z t : Cell} {k r : ℕ}

lemma unit_pos (n : ℕ) : 0 < unitAt n := by unfold unitAt; omega

lemma unit_mono {m n : ℕ} (h : m ≤ n) : unitAt m ≤ unitAt n := by
  unfold unitAt
  omega

lemma fits_entry (a x d n : ℕ) :
    Nat.ble (Nat.add (Nat.mul a (Nat.pow x d)) 1) (Nat.pow 2 n) = true ↔ a*x^d < 2^n := by
  rw [Nat.ble_eq]
  rfl

lemma fits_iff : fits z k = true ↔
    (lead z*k^3 < 2^53 ∨
      (lead z*k^3 < 2^65 ∧ cost z*k^13 < 2^390) ∨
      (lead z*k^3 < 2^73 ∧ cost z*k^13 < 2^383) ∨ cost z*k^13 < 2^381) := by
  simp only [fits,Bool.or_eq_true,Bool.and_eq_true,fits_entry]

lemma as_limit : fits z k = true ↔
    Limits (lead z*k^3) z.a z.b k (unitAt z.i) (unitAt z.j) := by
  have he : weight z.a z.b k (unitAt z.i) (unitAt z.j) = cost z*k^13 := by
    unfold weight load cost
    change 2^(tax2 z.a+tax3 z.b)*(k^13*unitAt z.i^25*unitAt z.j^36) =
      2^(tax2 z.a+tax3 z.b)*unitAt z.i^25*unitAt z.j^36*k^13
    ring
  rw [fits_iff,Limits,he]

theorem fits_down (ha : t.a = z.a) (hb : t.b = z.b) (hj : z.j ≤ t.j) (hi : z.i ≤ t.i)
    (hk : k ≤ r) (h : fits t r = true) : fits z k = true := by
  have h₁ : lead z*k^3 ≤ lead t*r^3 := by
    rw [lead,lead,ha,hb]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
      (Nat.pow_le_pow_left (unit_mono hi) _)) (Nat.pow_le_pow_left (unit_mono hj) _))
      (Nat.pow_le_pow_left hk _)
  have h₂ : cost z*k^13 ≤ cost t*r^13 := by
    rw [cost,cost,ha,hb]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
      (Nat.pow_le_pow_left (unit_mono hi) _)) (Nat.pow_le_pow_left (unit_mono hj) _))
      (Nat.pow_le_pow_left hk _)
  rw [fits_iff] at h ⊢
  rcases h with h|⟨h,v⟩|⟨h,v⟩|h
  · exact .inl (h₁.trans_lt h)
  · exact .inr (.inl ⟨h₁.trans_lt h,h₂.trans_lt v⟩)
  · exact .inr (.inr (.inl ⟨h₁.trans_lt h,h₂.trans_lt v⟩))
  exact .inr (.inr (.inr (h₂.trans_lt h)))

lemma fits_small (hk : 0 < k) (he : fits z k = true) : z.a < 53 ∧ z.b < 53 := by
  rw [fits_iff] at he
  have hi := unit_pos z.i
  have hj := unit_pos z.j
  rcases he with h|⟨_,h⟩|⟨_,h⟩|h
  · have h₁ : 2^z.a*3^z.b ≤ lead z*k^3 := Nat.le_of_dvd (by unfold lead; positivity)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
    have h₂ : 2^(z.a+z.b) ≤ 2^z.a*3^z.b := by
      rw [pow_add]
      exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by decide) _)
    have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((h₂.trans h₁).trans_lt h)
    omega
  all_goals
    have h₁ : 2^(price2 z.a+price3 z.b) ≤ cost z*k^13 := Nat.le_of_dvd (by unfold cost; positivity)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
    have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h₁.trans_lt h)
    have hlo (a : ℕ) : 9*a ≤ price2 a+63 := by unfold price2; split_ifs <;> omega
    have hhi (b : ℕ) : 14*b ≤ price3 b+70 := by unfold price3; split_ifs <;> omega
    have := hlo z.a
    have := hhi z.b
    omega

end Neighbours.Check

/-
A missing solution would have to come after every visited cell. The
invariant uses only the ordering of indices and the checked inequalities.
-/
namespace Neighbours.Check

structure Missing (t : Cell) (k : ℕ) : Prop where
  firstOrd : t.a = 0 ∨ 3 ≤ t.a
  secondOrd : t.b = 0 ∨ 3 ≤ t.b
  pos : 0 < k
  occurs : fits t k = true
  other : pureCell t ≠ true
  fails : ∀ N, RangeOK (lead t) 0 N → k < 12*N → False

def Before (z t : Cell) : Prop :=
  z.a < t.a ∨ z.a = t.a ∧
    (z.b < t.b ∨ z.b = t.b ∧ (z.j < t.j ∨ z.j = t.j ∧ z.i ≤ t.i))

variable {k v : ℕ} {t z : Cell}

lemma nat_beq_no {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false :=
  Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)

lemma Missing.exclude (h : Missing t k) (hh : Complete 0 count)
    (hv : v ≠ 0) (hc : cleared t v = true) : False := by
  rw [cleared,nat_beq_no hv,Bool.cond_false] at hc
  by_cases he : v = 1
  · rw [Nat.beq_eq.mpr he,Bool.cond_true] at hc
    exact h.other hc
  rw [nat_beq_no he,Bool.cond_false] at hc
  have wall (n : ℕ) (hn : (!fits t (Nat.mul 12 n)) = true) : k < 12*n := by
    by_contra! hle
    change (!fits t (12*n)) = true at hn
    rw [fits_down (z:=t) rfl rfl le_rfl le_rfl hle h.occurs] at hn
    contradiction
  cases hx : Nat.ble v 1023 with
  | true =>
    rw [hx,Bool.cond_true] at hc
    obtain ⟨hs,hs'⟩ := (Bool.and_eq_true _ _).mp hc
    exact h.fails _ (thin_ok hs') (wall _ hs)
  | false =>
    rw [hx,Bool.cond_false] at hc
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hc
    apply h.fails _ _ (wall _ hc.2)
    rw [hc.1.2]
    exact hh _ (Nat.zero_le _) hc.1.1

lemma Before.step (h : Before z t) (hn : z ≠ t) :
    Before ⟨z.a,z.b,z.j,z.i+1⟩ t := by
  have hs : ¬(z.a = t.a ∧ z.b = t.b ∧ z.j = t.j ∧ z.i = t.i) := by
    intro hh
    apply hn
    cases z; cases t
    rw [Cell.mk.injEq]
    exact hh
  simp only [Before] at *
  omega

lemma next_le {a b : ℕ} (hb : b = 0 ∨ 3 ≤ b) (ha : a < b) : succOrd a ≤ b := by
  by_cases he : a = 0
  · rw [succOrd,Nat.beq_eq.mpr he,Bool.cond_true]
    omega
  rw [succOrd,nat_beq_no he,Bool.cond_false]
  omega

lemma Missing.stop (h : Missing t k) (hp : Before z t) (hc : cleared z 0 = true) :
    Before (nextCell z 0) t := by
  rw [cleared,show Nat.beq 0 0 = true by decide,Bool.cond_true] at hc
  have hs : ¬(z.a = t.a ∧ z.b = t.b ∧ z.j ≤ t.j ∧ z.i ≤ t.i) := by
    rintro ⟨ha,hb,hj,hi⟩
    have hh := fits_down (z:=z) ha.symm hb.symm hj hi h.pos h.occurs
    change fits z 1 = true at hh
    rw [hh] at hc
    contradiction
  rw [nextCell,show Nat.beq 0 0 = true by decide,Bool.cond_true]
  unfold Before at hp
  by_cases hi : z.i = 0
  · rw [Nat.beq_eq.mpr hi,Bool.cond_true]
    have hh : z.a < t.a ∨ z.a = t.a ∧ z.b < t.b := by omega
    by_cases hb : z.b = 52
    · rw [Nat.beq_eq.mpr hb,Bool.cond_true]
      have hl := (fits_small h.pos h.occurs).2
      have hv := next_le h.firstOrd (show z.a < t.a by omega)
      simp only [Before]
      omega
    rw [nat_beq_no hb,Bool.cond_false]
    rcases hh with h₀|⟨h₀,h₁⟩
    · exact .inl h₀
    have hv := next_le h.secondOrd h₁
    simp only [Before]
    omega
  rw [nat_beq_no hi,Bool.cond_false]
  simp only [Before]
  omega

lemma Missing.advance (h : Missing t k) (hh : Complete 0 count) (z : Cell) (v : ℕ)
    (hc : cleared z v = true) (hp : Before z t) : Before (nextCell z v) t := by
  by_cases hv : v = 0
  · subst v
    exact h.stop hp hc
  rw [nextCell,nat_beq_no hv,Bool.cond_false]
  exact hp.step fun he => h.exclude hh hv (he ▸ hc)

theorem Missing.impossible (h : Missing t k) (hh : Complete 0 count)
    (hc : Path ⟨0,0,0,0⟩ ⟨53,0,0,0⟩) : False := by
  have hs : Before ⟨0,0,0,0⟩ t := by simp only [Before]; omega
  have ht := hc (fun z => Before z t) (h.advance hh) hs
  have hu := (fits_small h.pos h.occurs).1
  simp only [Before] at ht
  omega

end Neighbours.Check

/-
Reduction to the two finite certificates. The pure cubes were treated
separately using the factorization of a difference of cubes.
-/
namespace Neighbours.Check
open OAI.NumberTheory.Beal

lemma unitAt_of_coprime {x : ℕ} (hx : x.Coprime 6) : unitAt (x/3) = x := by
  have he := residues hx
  unfold Residue at he
  unfold unitAt
  omega

theorem no_neighbours (hh : Complete 0 count) (hp : Path ⟨0,0,0,0⟩ ⟨53,0,0,0⟩)
    {n : ℕ} (hn : 0 < n) (hx : Full 2 n) (hy : Full 3 (n+1)) : False := by
  obtain ⟨k,i,j,f⟩ := form3 (Nat.succ_pos n) hy
  have hm := caps hx hy f
  let a := (n+1).factorization 2
  let b := (n+1).factorization 3
  let z : Cell := ⟨a,b,j/3,i/3⟩
  have hi : unitAt z.i = i := unitAt_of_coprime f.ycop
  have hj : unitAt z.j = j := unitAt_of_coprime f.zcop
  have he : lead z*k^3 = n+1 := by
    rw [lead,hi,hj]
    apply Eq.trans _ f.prod.symm
    change 2^a*3^b*i^4*j^5*k^3 = small a b*k^3*i^4*j^5
    rw [small]
    ring
  have hz : 0 < lead z := by
    rw [lead,hi,hj]
    have := f.ypos
    have := f.zpos
    positivity
  have hf : fits z k = true := by
    rw [as_limit,he,hi,hj]
    exact hm
  have ho : pureCell z ≠ true := by
    intro hu
    simp only [pureCell,Bool.and_eq_true,Nat.beq_eq] at hu
    obtain ⟨⟨⟨h₁,h₂⟩,ha⟩,hb⟩ := hu
    rw [h₁] at hi
    rw [h₂] at hj
    obtain ⟨u,hn'⟩ := f.as_cube hi.symm hj.symm ha hb
    exact no_cube hn hn' hx (f.height hm)
  have h : Missing z k :=
    ⟨f.ca,f.cb,f.xpos,hf,ho,fun _ hR => hR.elim f.xcop hz hn he hx⟩
  exact h.impossible hh hp

lemma full_of_powers {d n : ℕ} (hn : 0 < n) (h : ∀ p ∈ n.primeFactors, p^d ∣ n) :
    Full d n := by
  intro p hp hd
  exact (hp.pow_dvd_iff_le_factorization hn.ne').mp
    (h _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩))

end Neighbours.Check
