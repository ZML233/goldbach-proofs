import Conjectures.Goldbach.FerrLagBalancedClass.CutLine
import Conjectures.Goldbach.FerrLagBalancedClass.MaskTotal
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.WrapPair
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeCarry

/- Transfer a useful edge to the residue-filtered ordered sum.
   Adapted from Goldbach Proofs EdgePhysical and WrapPair. -/
noncomputable section
open Finset
open GBLin.Fiber (primeSite primeAt shifts)
open scoped BigOperators Classical
namespace LagBalanced.Pivot
open Five.Line (arg arg_lt arg_inj buffer carry)

private lemma pair_cost {n Q T L s : ℕ} [NeZero Q] [NeZero T]
    (ho : Odd Q) (hN : 2*Q*T ≤ n) (hs : 5*2^L < n)
    (hcost : 2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤
        0.0005 * (T:ℝ))
    (x y : ZMod Q) (r : ZMod T) (e f : ℕ)
    (hsmall : s ≤ 5*2^L)
    (h : ∀ t, (arg Q T x e t : ZMod (2*Q*T)) + arg Q T y f (r - t) + s =
      (n : ZMod (2*Q*T))) :
    (T:ℝ) * (𝔼 t : ZMod T, primeAt (2*Q) (2*Q*T) (arg Q T x e t) *
        primeAt (2*Q) (2*Q*T) (arg Q T y f (r - t))) ≤
      Five.rep (n-s) + 0.0005 * (T:ℝ) := by
  have hw := Five.wrap_pair (M := 2*Q) (T := T) rfl hN (hsmall.trans_lt hs)
    (arg Q T x e) (fun t => arg Q T y f (r - t)) (arg_lt ho x e)
    (fun t => arg_lt ho y f (r - t)) (arg_inj x e) h
  have hs' : (s:ℝ) ≤ 5*2^L := by exact_mod_cast hsmall
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne T : (T:ℝ) ≠ 0)]
  refine hw.trans (add_le_add le_rfl (le_trans ?_ hcost))
  gcongr

private lemma signal_pair {n Q T L : ℕ} [NeZero Q] [NeZero T]
    (ho : Odd Q) (hN : 2*Q*T ≤ n) (hs : 5*2^L < n)
    (hcost : 2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤
        0.0005 * (T:ℝ))
    (x y : ZMod Q) (r : ZMod T) (l : ℕ) (σ ρ : Bool)
    (hx : (slice Q l σ x).Nonempty) (hy : (slice Q l ρ y).Nonempty)
    (s : ℕ → ℕ → ℕ)
    (hsmall : ∀ e ∈ slice Q l σ x, ∀ f ∈ slice Q l ρ y, s e f ≤ 5*2^L)
    (h : ∀ e f t, (arg Q T x e t : ZMod (2*Q*T)) + arg Q T y f (r - t) + s e f =
      (n : ZMod (2*Q*T))) :
    (T:ℝ) * (𝔼 t : ZMod T, line Q T l σ x t * line Q T l ρ y (r - t)) ≤
      (𝔼 e ∈ slice Q l σ x, 𝔼 f ∈ slice Q l ρ y, Five.rep (n-s e f)) + 0.0005 * (T:ℝ) := by
  have hb := expect_le_expect fun e he => expect_le_expect fun f hf =>
    pair_cost ho hN hs hcost x y r e f (hsmall e he f hf) (h e f)
  simp_rw [expect_add_distrib, expect_const hy, expect_const hx, ← mul_expect] at hb
  refine le_trans ?_ hb
  unfold line buffer
  simp_rw [expect_mul_expect]
  rw [expect_comm]
  apply le_of_eq
  congr 1
  refine expect_congr rfl fun e _ => ?_
  rw [expect_comm]
  rfl

theorem physical (n Q T d m L r : ℕ) [NeZero Q] [NeZero T] [NeZero d] [NeZero m]
    (ho : Odd Q) (hpow : 2^d ≡ 1 [MOD Q]) (hd : 2 ∣ d)
    (ht3 : 3 ∣ Q) (hr : Good Q T d m ht3) (hr₀ : r < 3) (hne : r ≠ n % 3)
    (he : Even n) (hN : 2*Q*T ≤ n) (hl : d*m ≤ L) (hs : 5*2^L < n)
    (hcost : 2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤
        0.0005 * (T:ℝ)) :
    0.0005 * (T:ℝ) * (m:ℝ)^5 ≤ ordered n L r := by
  obtain ⟨x,y,σ,ρ,a,b,c,hxy,px,py,hx,hy,hm⟩ :=
    hr (target n r) (target_ne hr₀ hne) ((n/2:ℕ) : ZMod Q)
  obtain ⟨z, hz⟩ := carry (m := m) (T := T) ho he hpow hxy
  have hcx := le_card hpow hd σ x hx m
  have hcy := le_card hpow hd ρ y hy m
  have hnx := card_pos.mp ((NeZero.pos m).trans_le hcx)
  have hny := card_pos.mp ((NeZero.pos m).trans_le hcy)
  let V := shifts T (2*Q) d m
  have hb := expect_le_expect fun i (_ : i ∈ univ) =>
    expect_le_expect fun k (_ : k ∈ univ) =>
    expect_le_expect fun l (_ : l ∈ univ) =>
    signal_pair ho hN hs hcost x y (z - V a i - V b k - V c l) (d*m) σ ρ hnx hny
      (edgeSum a b c i k l) (fun _ h₁ _ h₂ => edgeSum_le hl a b c i k l h₁ h₂)
      (hz i k l)
  simp_rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at hb
  have ht : 0.001 * (T:ℝ) ≤ (T:ℝ) * centered Q T d m σ ρ x y a b c z := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hm z) (by positivity)
  have hu := ht.trans hb
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (edge_total n r hl ht3 hpow he hr₀ a b c x y σ ρ hxy px py hcx hcy)
  linarith only [hu]

end LagBalanced.Pivot
