import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Populate
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Dyadic
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.TreeBuild

/-! The final two number-theoretic inputs can be stated entirely in
terms of one generation of row coordinates and one terminal tree.
In particular no sieve, logarithmic comparison or path is assumed. -/

namespace GN06.Segments

open GN06.Obstruction

variable {b k k₀ k₁ A ρ : ℕ} {S : Segment} {F : Gate.Plan}

theorem large_cut (hb : 0 < b) (hk : 10000*b ≤ k) :
    10000 * copies k ≤ cut b k := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hk

/-- All conditions concern the fixed 28 terminal labels, the 16
leaf shifts and the separate size bounds from TreeBuild.Limits. -/
def Branches (b k₁ A : ℕ) : Prop :=
  ∀ k ≥ k₁, ∀ S : Segment, S.Fits b k →
    ∃ (ρ : ℕ) (F : Gate.Plan), S.Matches b k ρ ∧
      Gate.TreeBuild.Raw S F b k A ρ ∧ 2 ^ (3000000*cost k) ≤ F.ell

theorem Branches.finish (ht : Branches b k₁ A) (hb : 0 < b) :
    Finish b (k₁ + 10000*b + 4) A := by
  intro k hk S hs
  obtain ⟨ρ,F,hr,hraw,hell⟩ := ht k (by omega) S hs
  obtain ⟨hp,hf⟩ := hraw.price_sound
  exact ⟨ρ,F,hr,hp,hf,Dyadic.sifted_of_bounds (by omega) (large_cut hb (by omega)) hs hf
    hraw.limits.top hell⟩

theorem certificate_of_rows_branches (hb : 2^32 ≤ b) (ha : Row.Populate b k₀)
    (ht : Branches b k₁ A) : ∃ D : Data, D.check = true :=
  Row.checked_of_populate_finish hb ha (ht.finish (by omega))

/-- The starting point is the same for both strict directions and is
in the inner half of the left side of the even row. -/
theorem witness_of_check {D : Data} (h : D.check = true) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x := by
  obtain ⟨hf,hu,hu',hr,hl,hp,hb⟩ := D.check_iff.mp h
  obtain ⟨hn,he,hv,hlo,hhi,_⟩ := hf.bounds ⟨hu,hu'⟩
  obtain ⟨hi,hd⟩ := both_fail hf ⟨hu,hu'⟩ hr hl hp
  have hlog := (budget_iff (by omega : 0 < total D.modulus D.ell)).mpr hb
  refine ⟨_,_,hn,he,hv,?_,?_,?_⟩
  · rw [total_eq]
    omega
  · rw [total_eq]
    omega
  · intro inc hpath
    cases inc
    · exact hd (hpath.can.mono hlog)
    · exact hi (hpath.can.mono hlog)

theorem witness_of_rows_branches (hb : 2^32 ≤ b) (ha : Row.Populate b k₀)
    (ht : Branches b k₁ A) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x := by
  obtain ⟨D,hD⟩ := certificate_of_rows_branches hb ha ht
  exact witness_of_check hD

theorem refute_of_rows_branches (hb : 2^32 ≤ b) (ha : Row.Populate b k₀)
    (ht : Branches b k₁ A) : ¬ Frozen := by
  obtain ⟨D,hD⟩ := certificate_of_rows_branches hb ha ht
  exact D.refute hD


/-- For each of the 28 positions, only a list of at least 1569 primes
in one admissible class is needed. The lists may overlap. -/
def Lists (b k₁ : ℕ) : Prop :=
  ∀ k ≥ k₁, ∀ S : Segment, S.Fits b k →
    ∃ (ρ N a : ℕ) (r : Gate.TreeBuild.Labels), S.Matches b k ρ ∧
      N % 2 = 1 ∧ 3 ∣ N ∧ Centers.modulus (S.oddSet b k) ∣ N ∧
      N ≤ (baseModulus S b k)^7 ∧ Gate.TreeBuild.Classes S b k ρ N a r ∧
      Gate.TreeBuild.Supply N (scale (advance k)) r

theorem Lists.branches (h : Lists b k₁) : Branches b (k₁+6) 3000000 := by
  intro k hk S hs
  obtain ⟨ρ,N,a,r,hr,hn,h3,hd,hN,hc,hp⟩ := h k (by omega) S hs
  obtain ⟨F,_,_,he,hraw⟩ := Gate.TreeBuild.build_dyadic hs (by omega)
    (by decide : 1 ≤ 3000000) hn h3 hd hN hc hp
  exact ⟨ρ,F,hr,hraw,he.ge⟩

theorem checked_of_rows_lists (hb : 2^32 ≤ b) (ha : Row.Populate b k₀)
    (ht : Lists b k₁) : ∃ D : Data, D.check = true :=
  certificate_of_rows_branches hb ha ht.branches

theorem witness_of_rows_lists (hb : 2^32 ≤ b) (ha : Row.Populate b k₀)
    (ht : Lists b k₁) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x :=
  witness_of_rows_branches hb ha ht.branches

theorem refute_of_rows_lists (hb : 2^32 ≤ b) (ha : Row.Populate b k₀)
    (ht : Lists b k₁) : ¬ Frozen :=
  refute_of_rows_branches hb ha ht.branches


variable {L X₀ : ℕ}

theorem lists_of_intervals (hi : Gate.TreeBuild.PrimeIntervals L X₀)
    (hb : 0 < b) (hL : 2520*L ≤ b) : Lists b (X₀ + 239*b + 6) := by
  intro k hk S hs
  exact Gate.TreeBuild.of_intervals hi hb hL (by omega) (by omega)
    (cutoff_at hb (by omega)) hs

/-- These two propositions are not established here. Each concerns
one scale. In particular neither quantifies over successful GN06 paths. -/
def ManyRows : Prop := ∀ B : ℕ, ∃ b ≥ B, ∃ k₀, Row.Populate b k₀

def PrimeSupply : Prop := ∃ L X₀ : ℕ, Gate.TreeBuild.PrimeIntervals L X₀

theorem checked_of_rows_primes (ha : ManyRows) (hp : PrimeSupply) :
    ∃ D : Data, D.check = true := by
  obtain ⟨L,X₀,hi⟩ := hp
  obtain ⟨b,hb,k₀,h⟩ := ha (2^32 + 2520*L)
  exact checked_of_rows_lists (by omega) h (lists_of_intervals hi (by omega) (by omega))

theorem counterexample_of_rows_primes (ha : ManyRows) (hp : PrimeSupply) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x := by
  obtain ⟨D,hD⟩ := checked_of_rows_primes ha hp
  exact witness_of_check hD

theorem refute_of_rows_primes (ha : ManyRows) (hp : PrimeSupply) : ¬ Frozen := by
  obtain ⟨D,hD⟩ := checked_of_rows_primes ha hp
  exact D.refute hD

end GN06.Segments
