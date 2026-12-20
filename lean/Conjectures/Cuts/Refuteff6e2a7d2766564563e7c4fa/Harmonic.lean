import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.EdgeFourier
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ColumnSupply

/-! A single analytic input for the prime labels of a column and the
terminal lists. The latter use only frequency zero. -/

namespace GN06.ColumnGraph

open GN06.Segments GN06.Reuse GN06.ReuseBridge GN06.ReuseRows
open GN06.EdgeTransfer GN06.Intersections GN06.GridStep GN06.EdgeFourier Finset

noncomputable section

variable {s k M X a : ℕ} {S : Segment} {P : Finset ℕ}
  {F G : ℤ → ℝ} {D B δ ε : ℝ}

def inBand (X : ℕ) (z : ℤ) : Prop := (X:ℤ) < 2*z ∧ z ≤ 2*(X:ℤ)

/-- The distribution input is uniform on intervals in each reduced
progression. The diameter of the interval need not be fixed. -/
structure Estimate (M X : ℕ) (P : Finset ℕ) (F G : ℤ → ℝ) (D B δ : ℝ) : Prop where
  one : 1 ≤ B
  large : B ≤ D
  prime : ∀ z : ℤ, inBand X z → 0 ≤ F z ∧ F z ≤ D ∧ (F z ≠ 0 → z.toNat.Prime)
  model : ∀ z : ℤ, inBand X z → 0 ≤ G z ∧ G z ≤ B ∧ ((∀ p ∈ P, ¬(p:ℤ) ∣ z) → 1 ≤ G z)
  frequency : ∀ r : ℤ, r.natAbs.Coprime M → ∀ l h : ℤ,
    (∀ t ∈ Icc l h, inBand X (r + (M:ℤ)*t)) → ∀ ξ : ℝ,
      ‖fourier (Icc l h) (progression M r F) ξ -
        fourier (Icc l h) (progression M r G) ξ‖ ≤ δ

namespace Estimate

theorem at_zero (F : ℤ → ℝ) (M r L : ℕ) :
    fourier (Icc (0:ℤ) ((L:ℤ)-1)) (progression M r F) 0 =
      ↑(∑ t ∈ range L, F (↑(r+M*t))) := by
  rw [Complex.ofReal_sum]
  simp only [fourier,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]
  apply sum_nbij' Int.toNat Nat.cast
  · intro t ht
    simp only [mem_Icc] at ht
    exact mem_range.mpr (by omega)
  · intro t ht
    have := mem_range.mp ht
    exact mem_Icc.mpr (by omega)
  · intro t ht
    exact Int.toNat_of_nonneg (mem_Icc.mp ht).1
  · exact fun _ _ => Int.toNat_natCast _
  · intro t ht
    simp only [progression,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (mem_Icc.mp ht).1]

theorem zero_error (h : Estimate M X P F G D B δ) {L : ℕ} (r : ℕ)
    (hr : r.Coprime M) (hlo : X < r) (hhi : r+M*L ≤ 2*X) :
    (∑ t ∈ range L, (G (↑(r+M*t)) - F (↑(r+M*t)))) ≤ δ := by
  have hi (t) (ht : t ∈ Icc (0:ℤ) ((L:ℤ)-1)) : inBand X ((r:ℤ) + (M:ℤ)*t) := by
    obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
    have h₁ := mul_nonneg (Int.natCast_nonneg M) ht₁
    have h₂ := mul_le_mul_of_nonneg_left (show t ≤ (L:ℤ) by omega) (Int.natCast_nonneg M)
    unfold inBand
    omega
  have he := h.frequency r (by simpa using hr) _ _ hi 0
  rw [at_zero,at_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at he
  rw [sum_sub_distrib]
  exact (le_abs_self _).trans he

end Estimate

namespace BoxSpec

def initial (H : BoxSpec s) (S : Segment) (a : ℕ) : ℤ :=
  H.c (V S s a) - H.c (U S s a) + (link S a).delta

def window (H : BoxSpec s) (S : Segment) (a : ℕ) :=
  Icc ((0:ℤ) - ↑(H.side (U S s a)) + 1) (0 + ↑(H.side (V S s a)) - 1)

structure Geometry (H : BoxSpec s) (S : Segment) (k : ℕ) (D δ ε : ℝ) : Prop where
  sizing : H.Sizing k
  reduced : ∀ a < size s, (H.initial S a).natAbs.Coprime H.M
  range : ∀ a < size s, ∀ t ∈ H.window S a,
    inBand (scale k) (H.initial S a + (H.M:ℤ)*t)
  error : 0 ≤ ε
  small : (all s).card * ε ≤ 1/2
  cost : ∀ a < size s, δ^2 * (D^8)^4 ≤ ε^2 * H.side (U S s a) * H.side (V S s a)
  rare : ∀ a ∈ all s, size s ≤ a →
    (H.Y a).card * (D^8 * D^8) ≤ ε * H.side (U S s a)

variable {H : BoxSpec s}

theorem Geometry.in_band (h : H.Geometry S k D δ ε) (ha : a < size s)
    {x : coords s} (hx : x ∈ H.domain) : inBand (scale k) (value S s a x) := by
  have hr : H.c (V S s a) - H.c (U S s a) + (link S a).delta =
      H.initial S a + (H.M:ℤ)*0 := by rw [mul_zero,add_zero]; rfl
  rw [value,ite_eq_left ha,difference_index h.sizing.band.modulus hr hx]
  exact h.range a ha _ (index_window h.sizing.band.modulus _ _ _ hx)

theorem Geometry.pairs (h : H.Geometry S k D δ ε)
    (he : Estimate H.M (scale k) H.P F G D B δ) :
    H.Pairs S (fun _ => F) (fun _ => G) D ε := by
  intro a ha
  have hr : H.c (V S s a) - H.c (U S s a) + (link S a).delta =
      H.initial S a + (H.M:ℤ)*0 := by rw [mul_zero,add_zero]; rfl
  have hij : U S s a ≠ V S s a := (show U S s a < V S s a from (edge_ordered S s a).1).ne
  exact bilinear_label (v := value S s a) h.sizing.band.modulus hij
    (fun _ _ => by rw [value,ite_eq_left ha]) hr
    (fun _ hx => index_window h.sizing.band.modulus _ _ _ hx)
    (he.frequency _ (h.reduced a ha) _ _ (h.range a ha)) h.error (h.cost a ha)

theorem Geometry.labels (h : H.Geometry S k D δ ε)
    (he : Estimate H.M (scale k) H.P F G D B δ)
    (hl : Loss s (loss s) H.R D B ε)
    (hc : 2*cut (2^s) k ≤ scale k) :
    H.Labels S k (fun _ => F) (fun _ => G) D B ε := by
  refine ⟨he.one,he.large,h.error,h.small,?_,?_,?_,?_,h.rare,hl⟩
  · intro a ha x hx hn
    have hb := h.in_band ha hx
    have hp := (he.prime _ hb).2.2 hn
    unfold inBand at hb
    exact ⟨hp, by omega, by omega, by omega⟩
  · intro a ha x hx
    obtain ⟨h₁,h₂,_⟩ := he.prime _ (h.in_band ha hx)
    exact ⟨h₁,h₂⟩
  · intro a ha x hx
    obtain ⟨h₁,h₂,_⟩ := he.model _ (h.in_band ha hx)
    exact ⟨h₁,h₂⟩
  · exact fun _ ha _ hx => (he.model _ (h.in_band ha hx)).2.2

theorem Geometry.ready (h : H.Geometry S k D δ ε)
    (he : Estimate H.M (scale k) H.P F G D B δ)
    (hl : Loss s (loss s) H.R D B ε)
    (hc : 2*cut (2^s) k ≤ scale k) :
    (H.anchor S k).Ready S k :=
  (h.labels he hl hc).ready h.sizing (h.pairs he)

end BoxSpec
end
end GN06.ColumnGraph
