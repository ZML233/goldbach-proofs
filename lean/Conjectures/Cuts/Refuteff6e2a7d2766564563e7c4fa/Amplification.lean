import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Segments

/-!
The dyadic recursion for GN06, with explicit arithmetic costs. Two
existence propositions are isolated below. The deduction uses no
infinite sequence, logarithm approximation, or assumed bit inequality.
-/

namespace GN06.Segments

open GN06.Obstruction

variable {b k k₀ C G j : ℕ} {S S' : Segment}

/-- A step with G retained columns, b internal links per column and
exactly 2 * copies (advance k) moves outside the lower-scale templates. -/
def Packed (b k G : ℕ) (S S' : Segment) : Prop :=
  copies (advance k) ≤ 2 * ((b + 1) * G) ∧
  S'.length = (b + 1) * G * S.length + 2 * copies (advance k) ∧
  S'.Fits b (advance k)

/-- The one-scale construction is a separate mathematical obligation. -/
def Extension (b k₀ : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k → ∃ G S', Packed b k G S S'

/-- Parameters for the two three-step trees. Their allowed bit cost
depends only on k and C. No comparison with S.length is made here. -/
def Terminal (b k₀ C : ℕ) : Prop :=
  ∀ k ≥ k₀, ∀ S : Segment, S.Fits b k →
    ∃ (Q ell r u : ℕ) (T U : Tree),
      Q * ell ≤ 2 ^ (C * cost k) ∧
      Frame (2*Q) ell r ∧ ell ≤ u ∧ u < 2*ell ∧
      T.Fixed S.input₁ S.block (2*Q) ell r ∧
      U.Fixed S.input₁ S.block (2*Q) ell (2*Q-r) ∧
      Pass (2*Q) ell r u (T.attach S.input₁ S.block) (U.attach S.input₁ S.block)

theorem cost_pos (h : 1 ≤ k) : 0 < cost k :=
  Nat.mul_pos h (Nat.pow_pos (by decide : 0 < 2))

theorem advance_ge (h : 4 ≤ k) : k ≤ advance k := by
  have hp : 2 ^ 4 ≤ copies k := Nat.pow_le_pow_right (by decide) h
  have hx : 10*k ≤ cost k := by
    rw [cost, Nat.mul_comm 10]
    exact Nat.mul_le_mul_left k (by omega)
  unfold advance
  omega

theorem advance_upper (k : ℕ) : 10 * advance k ≤ cost k := by
  unfold advance
  omega

theorem Packed.gain (h : Packed b k G S S') :
    4 * cost (advance k) ≤ cost k * ((b+1)*G) := by
  calc
    4 * cost (advance k)
        = (4 * advance k) * copies (advance k) := (Nat.mul_assoc ..).symm
    _ ≤ (4 * advance k) * (2 * ((b+1)*G)) := Nat.mul_le_mul_left _ h.1
    _ = (4 * advance k * 2) * ((b+1)*G) := (Nat.mul_assoc ..).symm
    _ ≤ cost k * ((b+1)*G) := Nat.mul_le_mul_right _ (by have := advance_upper k; omega)

theorem Packed.amplifies (h : Packed b k G S S')
    (hprev : 4 ^ j * cost k ≤ S.length * cost k₀) :
    4 ^ (j+1) * cost (advance k) ≤ S'.length * cost k₀ := by
  calc
    4 ^ (j+1) * cost (advance k)
        = 4^j * (4 * cost (advance k)) := by rw [pow_succ, Nat.mul_assoc]
    _ ≤ 4^j * (cost k * ((b+1)*G)) := Nat.mul_le_mul_left _ h.gain
    _ = (4^j * cost k) * ((b+1)*G) := (Nat.mul_assoc ..).symm
    _ ≤ S.length * cost k₀ * ((b+1)*G) := Nat.mul_le_mul_right _ hprev
    _ = ((b+1)*G*S.length) * cost k₀ := by
      rw [Nat.mul_comm (S.length * cost k₀), Nat.mul_assoc ((b+1)*G)]
    _ ≤ S'.length * cost k₀ := Nat.mul_le_mul_right _ (by rw [h.2.1]; omega)

/-- Arbitrarily long finite amplification, starting from the explicit seed. -/
theorem grow (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀) (h : Extension b k₀) (j : ℕ) :
    ∃ k ≥ k₀, ∃ S : Segment, S.Fits b k ∧ 4 ^ j * cost k ≤ S.length * cost k₀ := by
  induction j with
  | zero =>
    exact ⟨k₀, le_rfl, seed, seed_fits (by omega) hz, by simp [seed]⟩
  | succ j ih =>
    obtain ⟨k,hk',S,hS,hprev⟩ := ih
    obtain ⟨G,S',hs⟩ := h k hk' S hS
    exact ⟨advance k, le_trans hk' (advance_ge (le_trans hk hk')), S', hs.2.2,
      hs.amplifies hprev⟩

/-- A finite logarithmic number of iterations suffices. -/
theorem exceed (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀) (h : Extension b k₀) (C : ℕ) :
    ∃ k ≥ k₀, ∃ S : Segment, S.Fits b k ∧ C * cost k < S.length := by
  let j := Nat.log 4 (C * cost k₀) + 1
  have hj : C * cost k₀ < 4^j := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨k,hk',S,hS,hprev⟩ := grow hk hz h j
  have hkp : 0 < cost k := cost_pos (by omega)
  have hs : C * cost k * cost k₀ < S.length * cost k₀ := by
    rw [Nat.mul_right_comm C]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj hkp) hprev
  exact ⟨k,hk',S,hS, Nat.lt_of_mul_lt_mul_right hs⟩

theorem Segment.Fits.entry (hs : S.Fits b k) :
    0 < S.input₁ ∧ S.block.Entry S.input₁ ∧ S.block.Closed := by
  obtain ⟨_,h1,_,_,_,_,hf,_,hc,_⟩ := hs
  refine ⟨by omega, ?_, hc⟩
  intro s
  rw [hf]
  cases s <;> simp [pair, neighbor]

/-- Produce actual finite data whose Boolean verifier returns true,
conditional on the two displayed existence statements. -/
theorem checked_of_extension_terminal (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀)
    (he : Extension b k₀) (ht : Terminal b k₀ C) :
    ∃ D : Data, D.check = true := by
  obtain ⟨k,hk',S,hS,hlarge⟩ := exceed hk hz he C
  obtain ⟨Q,ell,r,u,T,U,hsize,hf,hu,hu',hr,hl,hp⟩ := ht k hk' S hS
  obtain ⟨hc,hentry,hclosed⟩ := hS.entry
  have hbits : Q * ell < 2 ^ (S.length+1) := by
    have hlo := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge.le
    have hpos : 0 < 2 ^ S.length := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega
  let D : Data := ⟨3+S.length, 2*Q, ell, r, u, T.attach S.input₁ S.block, U.attach S.input₁ S.block⟩
  exact ⟨D, D.check_iff.mpr ⟨hf, hu, hu', Tree.ready hr hc hentry hclosed, Tree.ready hl hc hentry hclosed,
    hp, terminal_bits.mpr hbits⟩⟩

theorem refute_of_extension_terminal (hk : 4 ≤ k₀) (hz : 239 ≤ cut b k₀)
    (he : Extension b k₀) (ht : Terminal b k₀ C) : ¬ Frozen := by
  obtain ⟨D,hD⟩ := checked_of_extension_terminal hk hz he ht
  exact D.refute hD

end GN06.Segments
