import Conjectures.TriangleLogSaving.Fb03.CutBase
import Conjectures.TriangleLogSaving.Fb13.Gaps
import Conjectures.TriangleLogSaving.Fb13.Phi
import Conjectures.TriangleLogSaving.Fb13.PrimeMajor
import Conjectures.TriangleLogSaving.Fb13.PrimeFourier
import Conjectures.TriangleLogSaving.Fb13.RamMean

noncomputable section
namespace Rect
open Finset Filter Real ArithmeticFunction
open scoped Classical BigOperators

/- As in FB13 PrimeProduct, we factor the weighted Ramanujan sum.
   Here the weight occurs to the first power, so the sign at a prime is essential. -/
private def sigTerm (t : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q => FB.wt q * FB.clockSum q t, by simp [FB.wt, FB.mu]⟩

private theorem sig_mul (t : ℕ) : (sigTerm t).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  constructor
  · change FB.wt 1 * FB.clockSum 1 t = 1
    simp [FB.wt, FB.mu, FB.clockSum, FB.units, PF.phase]
  · intro q r hq hr hc
    change FB.wt (q*r) * FB.clockSum (q*r) t =
      (FB.wt q * FB.clockSum q t) * (FB.wt r * FB.clockSum r t)
    rw [FB.clock_mul (Nat.one_le_iff_ne_zero.mpr hq) (Nat.one_le_iff_ne_zero.mpr hr) hc]
    unfold FB.wt FB.mu
    rw [Nat.totient_mul hc, isMultiplicative_moebius.map_mul_of_coprime hc,
      Int.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    ring

private theorem sig_prime {n a b p : ℕ} (h : a*b ≤ n) (hp : p.Prime) :
    sigTerm (n-a*b) p = (loc p n a b : ℂ) := by
  have hc : n % p = (a*b) % p ↔ p ∣ n-a*b := by
    rw [← Nat.modEq_iff_dvd' h]
    exact eq_comm
  have hne : (p:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  change FB.wt p * FB.clockSum p (n-a*b) = _
  rw [FB.wt, FB.mu, FB.clock_prime hp, Nat.totient_prime hp, moebius_apply_prime hp,
    Nat.cast_sub hp.one_le, loc]
  simp only [hc]
  split
  · push_cast
    exact div_mul_cancel₀ _ hne
  · push_cast
    ring

private theorem sig_atom {n a b : ℕ} (h : a*b ≤ n) (q : ℕ) :
    FB.wt q * FB.clockSum q (n-a*b) = (atom q n a b : ℂ) := by
  by_cases hq : Squarefree q
  · change sigTerm (n-a*b) q = _
    rw [← (sig_mul _).prod_primeFactors hq, atom, ite_eq_left hq, Complex.ofReal_prod]
    exact prod_congr rfl fun _ hp => sig_prime h (Nat.prime_of_mem_primeFactors hp)
  · simp [FB.wt, FB.mu, moebius_eq_zero_of_not_squarefree hq, atom, hq]

theorem model_identity {n a b : ℕ} (h : a*b ≤ n) (Q : ℕ) :
    FB.ram Q (n-a*b) = (model Q n (a,b) : ℂ) := by
  rw [FB.ram, FB.packet, sum_sigma, model, Complex.ofReal_sum]
  apply sum_congr rfl
  intro q _
  rw [← sig_atom h q, FB.clockSum, mul_sum]
  rfl


private theorem sig_sum {X : ℕ} (g : Z X → ℂ) :
    (∑ z, g z) = ∑ i ∈ range (4*X+1), g i := by
  refine sum_bij' (fun z _ => z.val) (fun i _ => (i : Z X)) ?_ ?_ ?_ ?_ ?_
  · intro z _
    exact mem_range.mpr (ZMod.val_lt _)
  · intro i _
    exact mem_univ _
  · intro z _
    exact ZMod.natCast_zmod_val _
  · intro i hi
    exact ZMod.val_natCast_of_lt (mem_range.mp hi)
  · intro z _
    rw [ZMod.natCast_zmod_val]

private theorem sig_fill {X x : ℕ} (hx : x ∈ Ioc ((2*X)/4-1) (2*X)) :
    (signal X (x : Z X) : ℂ) = (FB.theta x : ℂ) - FB.ram (FB.cap (2*X)) x := by
  have hx' := mem_Ioc.mp hx
  have hv : (x : Z X).val = x := ZMod.val_natCast_of_lt (by omega)
  have hq : limitQ X = FB.cap (2*X) := by simp [limitQ, FB.cap]
  have hr := model_identity (n := x) (a := 0) (b := 0) (by simp) (limitQ X)
  rw [Nat.zero_mul, Nat.sub_zero] at hr
  rw [signal, hv, ite_eq_left hx, Complex.ofReal_sub, ← hq, hr, FB.theta]

private theorem sig_tf {X : ℕ} (k : Z X) :
    tf (signal X) k =
      (∑ x ∈ Ioc ((2*X)/4-1) (2*X), ((FB.theta x:ℂ) - FB.ram (FB.cap (2*X)) x) *
        PF.phase ((k.val:ℝ) / ((4*X+1:ℕ):ℝ)) x) / ((4*X+1:ℕ):ℂ) := by
  rw [tf, Fintype.expect_eq_sum_div_card, ZMod.card, sig_sum]
  refine congrArg (fun y : ℂ => y / ((4*X+1:ℕ):ℂ)) ?_
  symm
  have hs : Ioc ((2*X)/4-1) (2*X) ⊆ range (4*X+1) := by
    intro x hx
    have hx' := mem_Ioc.mp hx
    exact mem_range.mpr (by omega)
  apply sum_subset_zero_on_sdiff hs
  · intro x hx
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
    rw [signal, ZMod.val_natCast_of_lt (mem_range.mp hr), ite_eq_right hn]
    simp
  · intro x hx
    rw [sig_fill hx, PF.arc_phase_zmod]

private theorem sig_scale {A B C D : ℝ} (k : ℕ) (ha : A ≤ B) (hb : 0 < B)
    (hc : 0 < C) (hd : C ≤ D) : A / D^k / B ≤ 1 / C^k := by
  rw [div_right_comm]
  exact div_le_div₀ zero_le_one ((div_le_one hb).mpr ha) (pow_pos hc k)
    (pow_le_pow_left₀ hc.le hd k)

private theorem sig_save {X : ℕ} (hX : 1 < X) :
    PF.save (2*X) 100 / ((4*X+1:ℕ):ℝ) ≤ 1 / (Real.log X)^100 := by
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hx' : (0:ℝ) < X := by linarith only [hx]
  have hxx : (X:ℝ) ≤ ((2*X:ℕ):ℝ) := by exact_mod_cast (show X ≤ 2*X by omega)
  have hN : ((2*X:ℕ):ℝ) ≤ ((4*X+1:ℕ):ℝ) := by
    exact_mod_cast (show 2*X ≤ 4*X+1 by omega)
  exact sig_scale 100 hN (by positivity) (Real.log_pos hx) (Real.log_le_log hx' hxx)

theorem flat : Flat := by
  have hf := FB.prime_fourier FB.geometric FB.gap (FB.prime_major FB.ram_mean) FB.phi_bound
  have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (fun X => show X ≤ 2*X by omega) tendsto_id
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [ht.eventually hf, eventually_gt_atTop 1] with X h hX
  intro k
  have hspan : PF.span (2*X) ((2*X)/4-1) (2*X) := by unfold PF.span; omega
  rw [sig_tf, norm_div, Complex.norm_natCast]
  apply le_trans _ (sig_save hX)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact h ((k.val:ℝ) / ((4*X+1:ℕ):ℝ)) _ _ hspan

end Rect
end
