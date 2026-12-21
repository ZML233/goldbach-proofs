import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.ShortBound
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Sufficient
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Tiny
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Front
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Unit

/- The cut at m is kept fixed. Every physical rectangle can choose
   its own admissible short exponent. Four divisor factors suffice for
   the exceptional set, independently of the size of the sign family. -/
noncomputable section
namespace L4Edge
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical ArithmeticFunction.zeta

theorem high_of_twisted (hgrh : DirichletGRH)
    (ht : ∀ U : ℕ, ∀ᶠ H : ℕ in atTop, Twisted H U)
    {m : ℝ} (hm : 1/3 < m) (hm' : m ≤ 0.361)
    (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ w : Ar, (∀ r ∈ WangS7.r7High k, |w r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      Ready m J k w →
      |weightedError (WangS7.r7Above (49999/100000) k) w (FIGold.apSum L (W L m))| ≤
        ε * ((2^k:ℕ):ℝ)/(Real.log (2^k:ℕ))^2 := by
  let P := r3Power J 4
  have he' : 0 < ε/3 := by positivity
  obtain ⟨U,hu⟩ := unit_test hgrh m J P (P+6)
  have hk := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  filter_upwards [hu,hk.eventually (ht U),sufficient P he',front_error J he',
    sparse_error J 4 he'] with k hu ht hs hf hr L hL hlo hhi w hw hready
  let H : ℕ := 2^k
  let z := ablRoughPrimeBound (H:ℝ)
  let E := ε/3 * (H:ℝ)/Real.log H^2
  let C := (H:ℝ)/Real.log H^(P+6)
  let K := kernel k L w
  obtain ⟨h,hsize,hcost⟩ := hs
  obtain ⟨h,hz⟩ := h L m hlo hhi hm hm'
  obtain ⟨B,hB,hB',hfull⟩ := tiny_front h
  let F : Ar := B * WangS7.r7Long H (ζ : Ar)
  let G := proxy k L P m z F
  have hc : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_natCast_nonneg _) _)
  have hp : PerPanel k L P z m C K := panel_bound h ht w (hu L hL hlo hhi w hready)
  have hfront : |total L K F| ≤ E := by
    rw [show K = kernel k L w from rfl,total_kernel]
    exact hf L hL hlo hhi w hw B hB
  have hproxy : |total L K (W L m) - total L K G| ≤ E := by
    rw [show K = kernel k L w from rfl,total_kernel,total_kernel]
    refine hr L hL hlo hhi w hw _ _ (fun n hn => W_bound h.level (mem_Ico.mp hn).1)
      (fun n hn => proxy_bound h.level (hB' n (mem_Ico.mp hn).1) (mem_Ico.mp hn).1) ?_
    intro n hn _ hcore hcut
    obtain ⟨hn₀,hnL⟩ := mem_Ico.mp hn
    have hnH := hnL.le.trans hhi
    have hb := hsize n hn₀ hcore.1
    exact proxy_eq h hz hn₀ hnH hb hcore.1 hcut
      (hfull n (mem_Ioc.mpr ⟨hn₀,hnH⟩) hcore.2.2 hb)
  rw [← total_kernel]
  exact (total_cost h hz hc hp hfront hproxy hcost).trans_eq (by unfold E H;ring)

end L4Edge
end
