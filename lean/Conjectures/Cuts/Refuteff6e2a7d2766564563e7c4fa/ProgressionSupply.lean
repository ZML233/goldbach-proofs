import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.LineSieve
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.TreeBuild
import Mathlib.Basic.Real.Basic

/-!
Terminal prime lists from one-sided bounds on progression sums.
The same real-valued weights may be used for every label.
-/

namespace GN06.Segments.Progression
open Finset
open scoped Classical

variable {M X L : ℕ} {D δ : ℝ}

private theorem start {u : ℕ} (hM : 0 < M) (hsize : M*(L+2) ≤ X)
    (hu : u.Coprime M) :
    ∃ x, x ≡ u [MOD M] ∧ x.Coprime M ∧ X < x ∧ x + M*L ≤ 2*X := by
  let x := u % M + M*(X/M+1)
  have he : x ≡ u [MOD M] :=
    (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_mod u M)
  have hcop : x.Coprime M := Nat.coprime_iff_gcd_eq_one.mpr
    (he.gcd_eq.trans (Nat.coprime_iff_gcd_eq_one.mp hu))
  refine ⟨x, he, hcop, ?_⟩
  have hX := Nat.mod_add_div X M
  have hX' := Nat.mod_lt X hM
  have hu' := Nat.mod_lt u hM
  rw [Nat.mul_add, Nat.mul_two] at hsize
  unfold x
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The total mass of the model on a sifted set forces a large
support for the prime weight. No lower bound on that weight is needed. -/
private theorem support_size {K : ℕ} {A : Finset ℕ} {f g : ℕ → ℝ}
    (hD : 0 ≤ D) (hcost : (2:ℝ)^K * (1568*D + δ) < L)
    (hsub : A ⊆ range L) (hA : L ≤ 2^K * A.card)
    (hf : ∀ t ∈ range L, f t ≤ D) (hg : ∀ t ∈ range L, 0 ≤ g t)
    (hgood : ∀ t ∈ A, 1 ≤ g t)
    (hsum : (∑ t ∈ range L, (g t - f t)) ≤ δ) :
    1568 < ((range L).filter (fun t => f t ≠ 0)).card := by
  let S := (range L).filter (fun t => f t ≠ 0)
  by_contra! hs
  have hs' : (S.card : ℝ) ≤ 1568 := by exact_mod_cast hs
  have hF : (∑ t ∈ range L, f t) ≤ 1568 * D := by
    calc
      _ = ∑ t ∈ S, f t := by
        symm
        apply sum_subset (filter_subset ..)
        intro t ht hno
        by_contra hn
        exact hno (mem_filter.mpr ⟨ht,hn⟩)
      _ ≤ ∑ _t ∈ S, D := sum_le_sum fun t ht => hf t (mem_filter.mp ht).1
      _ = (S.card:ℝ) * D := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hs' hD
  have hG : (A.card:ℝ) ≤ ∑ t ∈ range L, g t := by
    calc
      _ = ∑ _t ∈ A, (1:ℝ) := by simp
      _ ≤ ∑ t ∈ A, g t := sum_le_sum hgood
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hg t ht)
  rw [sum_sub_distrib] at hsum
  have htotal : (A.card:ℝ) ≤ 1568 * D + δ := by linarith only [hF,hG,hsum]
  have hL : (L:ℝ) ≤ (2:ℝ)^K * A.card := by exact_mod_cast hA
  exact (not_le_of_gt hcost)
    (hL.trans (mul_le_mul_of_nonneg_left htotal (by positivity)))

-- Normalizing the real power in the cost hypothesis needs the extra depth.
set_option maxRecDepth 16384 in
/-- Each of the 28 prescribed residue classes contains enough primes
for the terminal selection, provided the comparison holds on every
length-L progression in the window. -/
theorem supply {M N X L a : ℕ} {P : Finset ℕ} {F G : ℤ → ℝ} {D δ : ℝ}
    (hN : 0 < N) (hm : M = 8*N) (ha : 5 ≤ a)
    (hlen : 2^(3000000*a) ≤ L) (hsize : M*(L+2) ≤ X)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^a ≤ p ∧ p < 2^(1024*a))
    (hd : ∀ p ∈ P, ¬p ∣ M)
    (hD : 0 ≤ D) (hcost : (2:ℝ)^1450*(1568*D+δ) < L)
    (hf : ∀ z : ℕ, X < z → z ≤ 2*X → F z ≤ D ∧ (F z ≠ 0 → z.Prime))
    (hg : ∀ z : ℕ, X < z → z ≤ 2*X → 0 ≤ G z ∧
      ((∀ p ∈ P, ¬(p:ℤ) ∣ (z:ℤ)) → 1 ≤ G z))
    (hsum : ∀ r : ℕ, r.Coprime M → X < r → r+M*L ≤ 2*X →
      (∑ t ∈ range L, (G (↑(r+M*t)) - F (↑(r+M*t)))) ≤ δ)
    (r : Gate.TreeBuild.Labels) (hr : ∀ e, (r e).Coprime (2*N)) :
    Gate.TreeBuild.Supply N X r := by
  intro e
  have hM : 0 < M := by omega
  have hm' : M = 2^2 * (2*N) := by omega
  have hdiv : 2*N ∣ M := hm' ▸ Nat.dvd_mul_left _ _
  have hcop : (r e).Coprime M := by
    rw [hm']
    exact ((Nat.coprime_mul_iff_right.mp (hr e)).1.pow_right 2).mul_right (hr e)
  obtain ⟨x,he,hx,h1,h2⟩ := start hM hsize hcop
  let z (t : ℕ) := x + M*t
  have hz (t : ℕ) (ht : t ∈ range L) : X < z t ∧ z t ≤ 2*X :=
    ⟨h1.trans_le (Nat.le_add_right ..),
     (Nat.add_le_add_left (Nat.mul_le_mul_left M (mem_range.mp ht).le) x).trans h2⟩
  -- With n = t = 0 the two target residues in Residues.bad coincide.
  let B (p : ℕ) := Residues.bad M 0 x p {0}
  let A := (range L).filter (fun t => ∀ p ∈ P, t % p ∉ B p)
  have hA : L ≤ 2^1450 * A.card := by
    apply LineSieve.lower_bound ha hlen P B hp
    intro p ht
    refine ⟨filter_subset .., ?_⟩
    exact (Residues.bad_card (M := M) (n := 0) (r := x) (Z := {0})
      (hp p ht).1 (hd p ht)).trans (by simp)
  have hgood (t : ℕ) (ht : t ∈ A) : 1 ≤ G (z t) := by
    obtain ⟨ht,hclean⟩ := mem_filter.mp ht
    apply (hg _ (hz t ht).1 (hz t ht).2).2
    intro p hpt
    have h := (Residues.not_bad_iff (hp p hpt).1.pos).mp (hclean p hpt) 0 (by simp)
    simpa only [add_zero, z, GN06.Obstruction.origin] using h.1
  let S := (range L).filter (fun t => F (z t) ≠ 0)
  have hcard : 1568 < S.card := by
    refine support_size (f := fun t => F (z t)) (g := fun t => G (z t))
      (K := 1450) (δ := δ) hD hcost (filter_subset ..) hA ?_ ?_ hgood (hsum x hx h1 h2)
    · exact fun t ht => (hf _ (hz t ht).1 (hz t ht).2).1
    · exact fun t ht => (hg _ (hz t ht).1 (hz t ht).2).1
  have hinj : Function.Injective z :=
    fun _ _ ht => Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel ht)
  refine ⟨S.image z, (card_image_of_injective _ hinj).symm ▸ hcard, ?_⟩
  intro p hpt
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hpt
  obtain ⟨ht,hnz⟩ := mem_filter.mp ht
  obtain ⟨hlo,hhi⟩ := hz t ht
  have hmod : z t ≡ x [MOD M] := Nat.add_mul_mod_self_left _ _ _
  exact ⟨(hf _ hlo hhi).2 hnz, hlo, hhi, (hmod.trans he).of_dvd hdiv⟩

end GN06.Segments.Progression
