import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Products
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.BBHigh
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.HybridMark
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.LowFull
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.PrimeInput

/- Uniform estimates for rectangular products give distribution for
   ordered distinct tuples. The seed and tail keep their individual
   mass cutoffs when the product is passed to the counting theorem. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open L2c07.Ordered (T P uniform_convolution)
open scoped Classical

variable {N : ℕ} {l : Box} {η z θ g e : ℝ} {a : Weight} {u : Bool}
    {X : ℕ → Finset ℕ} {V : ℕ → ℝ} {D : ℕ → ℕ}

def amount (l : Box) (θ : ℝ) := (l.map Prod.snd).sum + 1/100000 + θ

def basket (N : ℕ) (η z θ : ℝ) (u : Bool) (L : List (Finset ℕ)) (a : Weight) :=
  a * ((L.map BB.Mark.tags).prod * tail N η z θ u)

def OnProducts (l : Box) (X : ℕ → Finset ℕ) (V : ℕ → ℝ)
    (D : ℕ → ℕ) (z θ : ℝ) (u : Bool) : Prop :=
  ∀ η : ℝ, 0 < η → η < min z (1/10^10) → ∀ e : ℝ, 0 < e →
    ∀ᶠ N : ℕ in atTop, Even N → ∀ L : List (Finset ℕ),
      MarkFit N L l → L.Pairwise Disjoint → ∀ a : Weight, Seed η N a →
      let w := basket N η z θ u L a
      |(∑ p ∈ X N, Real.log p * divisorSum w (N-p)) -
         V N * (N:ℝ) * oddTotientMass (D N) w| ≤ e * base N

private theorem floor_cap (hN : 1 < N) (l : Box) (θ : ℝ) :
    L2c07.Ordered.limit N l * (smallLevel N * ⌊(N:ℝ)^θ⌋₊) ≤ ⌊(N:ℝ)^(amount l θ)⌋₊ := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold L2c07.Ordered.limit smallLevel amount
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul,Real.rpow_add hp,Real.rpow_add hp,mul_assoc]
  exact mul_le_mul (Nat.floor_le (by positivity))
    (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)

theorem product_dist (ha : Admissible l) (hz : z ≤ 7/100)
    (hx : ∀ N, X N ⊆ primeInputs N)
    (hD : ∀ N : ℕ, 1 < N → ⌊(N:ℝ)^(amount l θ)⌋₊ ≤ D N)
    (hh : OnProducts l X V D z θ u) :
    Dist X (T l) (fun N => V N * P l N) 1 z θ u := by
  intro η hη hη' e he
  have hηz := (lt_min_iff.mp hη').1.le
  filter_upwards [hh η hη hη' (e/27) (by positivity),eventually_gt_atTop 1]
    with N hc hN hev a hs
  have hbase := base_pos universal_half hN
  have ht : L2c07.Ordered.Cut ⌊(N:ℝ)^θ⌋₊ (tail N η z θ u) := by
    intro n hn
    by_contra ht
    obtain ⟨_,ho,hlt,_⟩ := rosserArithmeticWeight_support (band η z N) ⌊(N:ℝ)^θ⌋₊ u
      (fun _ hp => band_info hp) ht
    exact hn ⟨ho,hlt.le⟩
  have htc : HasPrimeSupport (primeSet z N) (a * tail N η z θ u) :=
    prime_support_mul (prime_support_le hs.prime (primeSet_mono hN.le hηz))
      (prime_support_le tail_prime sdiff_subset)
  unfold weighted mainValue
  rw [one_mul,show (N:ℝ)*(V N * P l N) = (V N * N) * P l N by ring]
  refine uniform_convolution (tag:=BB.Mark.tags) hN hev (hx N) ha.2.1
    (fun s _ hn => tag_apply s hn) ((floor_cap hN l θ).trans (hD N hN))
    hs.support ht (fun i j hi hj => coprime_of_disjoint_prime_support
      (band_disjoint η z N) hs.prime tail_prime hi hj) ?_ (mul_nonneg he.le hbase.le) ?_
  · intro U hU i j hi hj
    have hu : MarkFit N U l := hU
    exact coprime_of_disjoint_prime_support (marks_disjoint hN hev ha hu hz) (tags_support hu) htc hi hj
  intro U hU hd
  rw [show e*base N/27 = e/27 * base N by ring]
  exact hc hev U hU hd a hs

theorem full_dist (ha : Admissible l) (hz : z ≤ 7/100)
    (hD : ∀ N : ℕ, 1 < N → ⌊(N:ℝ)^(amount l θ)⌋₊ ≤ D N)
    (h : ∀ η : ℝ, 0 < η → η < min z (1/10^10) → ∀ e : ℝ, 0 < e →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ L : List (Finset ℕ),
        MarkFit N L l → L.Pairwise Disjoint → ∀ a : Weight, Seed η N a →
        let w := basket N η z θ u L a
        |FIGold.upperSum N w - (N:ℝ) * oddTotientMass (D N) w| ≤ e * base N) :
    Dist primeInputs (T l) (P l) 1 z θ u := by
  have hh : OnProducts l primeInputs (fun _ => 1) D z θ u := by
    intro η hη hη' e he
    have he' : 0 < e/2 := by positivity
    filter_upwards [h η hη hη' _ he',prime_transfer he',eventually_gt_atTop 1]
      with N hc hp hN hev L ht hd a hs
    dsimp only
    rw [one_mul,show e * base N = 2*(e/2)*base N by ring]
    exact hp hev (D N) _ (whole_bound hN hev ha ht hd hs (lt_min_iff.mp hη').1.le hz _ _)
      (hc hev L ht hd a hs)
  simpa only [one_mul] using product_dist ha hz (fun _ => Subset.rfl) hD hh

def fraction (N : ℕ) := BB.Count.volume N / (N:ℝ)
def corePrice (l : Box) (N : ℕ) := fraction N * P l N

theorem core_dist (ha : Admissible l) (hz : z ≤ 7/100) (hc : amount l θ ≤ 1)
    (h : ∀ η : ℝ, 0 < η → η < min z (1/10^10) → ∀ e : ℝ, 0 < e →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ L : List (Finset ℕ),
        MarkFit N L l → L.Pairwise Disjoint → ∀ a : Weight, Seed η N a →
        let w := basket N η z θ u L a
        |BB.Count.revenue N w - BB.Count.volume N * BB.Count.Price (Nat.clog 2 N) w| ≤ e * base N) :
    Dist BB.Count.pool (T l) (corePrice l) 1 z θ u := by
  refine product_dist (V:=fraction) (D:=fun N => 2^(Nat.clog 2 N)) ha hz BB.Count.pool_subset ?_ ?_
  · intro N hN
    refine le_trans ?_ (FIGold.upper_clog_bounds hN).2
    exact Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN.le : (1:ℝ) ≤ N) hc).trans_eq (Real.rpow_one _))
  intro η hη hη' e he
  filter_upwards [h η hη hη' e he,eventually_gt_atTop 0] with N hp hN hev L ht hd a hs
  dsimp only
  rw [fraction,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  exact hp hev L ht hd a hs

end L2cCurve
end
