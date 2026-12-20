import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Harmonic
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ProgressionSupply

/-! A joint scale has one modulus and a single pair of weights.
No vertex density, independent terminal interval theorem, or given
list of terminal labels occurs in the arithmetic conditions. -/

namespace GN06.ColumnGraph

open GN06.Segments GN06.ReuseRows GN06.GridStep GN06.Obstruction
open GN06.Segments.Gate.TreeBuild

noncomputable section

variable {s j k : ℕ} {S : Segment} {H : BoxSpec s} {F G : ℤ → ℝ} {D B δ ε : ℝ}

structure Arithmetic (H : BoxSpec s) (S : Segment) (j : ℕ)
    (F G : ℤ → ℝ) (D B δ ε : ℝ) : Prop where
  modulus : H.M = baseModulus S (2^s) j
  cutoff : 2 * cut (2^s) (advance j) ≤ scale (advance j)
  estimate : Estimate H.M (scale (advance j)) H.P F G D B δ
  geometry : H.Geometry S (advance j) D δ ε
  loss_ok : Loss s (loss s) H.R D B ε
  terminal : ∃ L : ℕ, 2^(3000000*H.a) ≤ L ∧ H.M*(L+2) ≤ scale (advance j) ∧
    (2:ℝ)^1450 * (1568 * D + δ) < L

theorem Arithmetic.ready (h : Arithmetic H S j F G D B δ ε) :
    (H.anchor S (advance j)).Ready S (advance j) :=
  h.geometry.ready h.estimate h.loss_ok h.cutoff

theorem base_eq (S : Segment) (b : ℕ) (hz : 2 ≤ cut b j) :
    baseModulus S b j = 8 * Centers.modulus (S.oddSet b j) := by
  have h₂ : 2 ∈ S.used (cut b j) := Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩)
  have h : 2 * Centers.modulus (S.oddSet b j) = Centers.modulus (S.used (cut b j)) :=
    Finset.mul_prod_erase _ (fun p => p) h₂
  rw [baseModulus, ← h, ← Nat.mul_assoc]

theorem nat_inBand {X z : ℕ} (h : X < z) (h' : z ≤ 2*X) : inBand X z := by
  unfold inBand
  omega

/-- Only one fixed exponent s is needed for the entire recursion. -/
def Work (s j₀ : ℕ) : Prop :=
  ∀ j ≥ j₀, ∀ S : Segment, S.Fits (2^s) j →
    ∃ (H : BoxSpec s) (F G : ℤ → ℝ) (D B δ ε : ℝ),
      Arithmetic H S j F G D B δ ε ∧ (H.anchor S (advance j)).Complete S j (advance j)

theorem Work.grids (h : Work s j) : Realize s j := by
  intro i hi S hs
  obtain ⟨H,_,_,_,_,_,_,ha,hc⟩ := h i hi S hs
  obtain ⟨C,⟨T⟩⟩ := ha.ready.extract
  obtain ⟨x,hx,P,r,c,I,θ,A,_,hf⟩ := hc C T
  exact ⟨_,P,r,c,I,θ,A,ha.ready.good (T := T) hx,hf⟩


set_option maxRecDepth 16384 in
theorem Arithmetic.supply (h : Arithmetic H S j F G D B δ ε) (hz : 2 ≤ cut (2^s) j)
    {N : ℕ} (hN : N = Centers.modulus (S.oddSet (2^s) j)) (hn : 0 < N)
    (r : Labels) (hr : ∀ e, (r e).Coprime (2*N)) :
    Supply N (scale (advance j)) r := by
  have hm : H.M = 8*N := by rw [h.modulus,hN,base_eq S _ hz]
  have hb := h.geometry.sizing.band
  have he := h.estimate
  obtain ⟨L,hl,hs,hcost⟩ := h.terminal
  apply Progression.supply (F := F) (G := G) hn hm hb.cutoff hl hs hb.primes hb.coprime
    (zero_le_one.trans (he.one.trans he.large)) hcost _ _ he.zero_error r hr
  · intro z h₁ h₂
    obtain ⟨_,hu,hp⟩ := he.prime _ (nat_inBand h₁ h₂)
    rw [Int.toNat_natCast] at hp
    exact ⟨hu,hp⟩
  · intro z h₁ h₂
    obtain ⟨hnn,_,hr'⟩ := he.model _ (nat_inBand h₁ h₂)
    exact ⟨hnn,hr'⟩

theorem Work.lists (h : Work s j) : Lists (2^s) (j + 239*2^s + 6) := by
  intro i hi S hs
  obtain ⟨H,F,G,D,B,δ,ε,ha,_⟩ := h i (by omega) S hs
  have hz : 239 ≤ cut (2^s) i := cutoff_at (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨ρ,_,hρ⟩ := hs.odd_crt
  obtain ⟨a,r,hc⟩ := old_classes hs (by omega) hρ
  let N := Centers.modulus (S.oddSet (2^s) i)
  have hn : N % 2 = 1 := old_odd hs
  have h3 : 3 ∣ N := (hs.odd_dvd_iff Nat.prime_three).mpr
    (S.small_odd_mem Nat.prime_three (by decide) (by omega))
  have hu : N ≤ (baseModulus S (2^s) i)^7 :=
    ((Nat.le_mul_of_pos_left N (by decide : 0 < 2)).trans
      (twice_old_le S (by omega : 2 ≤ cut (2^s) i))).trans (Nat.le_self_pow (by decide) _)
  exact ⟨ρ,N,a,r,hρ,hn,h3,dvd_refl _,hu,hc,ha.supply (by omega) rfl (by omega) r hc.labels⟩

theorem Work.checked (h : Work s j) (hs : 32 ≤ s) : ∃ D : Data, D.check = true :=
  checked_of_rows_lists (Nat.pow_le_pow_right (by decide) hs) h.grids.populate h.lists

theorem Work.witness (h : Work s j) (hs : 32 ≤ s) :
    ∃ n x : ℕ, 16384 ≤ n ∧ Even n ∧ Valid n x ∧ n ≤ 4*x ∧ 2*x < n ∧
      ∀ inc : Bool, ¬ Path n inc (Nat.log 2 n) x := by
  obtain ⟨D,hD⟩ := h.checked hs
  exact witness_of_check hD

theorem Work.refute (h : Work s j) (hs : 32 ≤ s) : ¬ Frozen := by
  obtain ⟨D,hD⟩ := h.checked hs
  exact D.refute hD

end
end GN06.ColumnGraph
