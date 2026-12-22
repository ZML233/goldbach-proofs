import Conjectures.Goldbach.RoughAlignmentOfResidueAveragesWithLatticeDensity.Sieve
open Finset
open scoped Classical
namespace Ral
noncomputable section

set_option maxHeartbeats 1400000 in
lemma av (M K N X : ℕ) (f : ℕ → ℝ) (hM : 1 ≤ M) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (dv : M.gcd K ∣ N)
    (ct : ∀ L : ℕ, 1 ≤ L →
      |total (fun x => M ∣ x ∧ x % L = 0 % L) f X -
       (M.gcd L:ℝ)/((M:ℝ)*L) * ∑ n ∈ Icc 1 X, f n| ≤ variation X f) :
    let g := N.gcd K
    let m := K / g
    |total (fun x => M ∣ x ∧ x.gcd K = g) f X / (m.totient:ℝ) -
      (M.gcd K:ℝ)/((M:ℝ)*K) * ∑ n ∈ Icc 1 X, f n| ≤
      (2:ℝ)^m.primeFactors.card / (m.totient:ℝ) * variation X f := by
  intro g m
  have gp : 0 < g := Nat.gcd_pos_of_pos_left K hN
  have gd : g ∣ K := Nat.gcd_dvd_right _ _
  have mp : 0 < m := Nat.div_pos (Nat.le_of_dvd hK gd) gp
  have gm : g*m = K := Nat.mul_div_cancel' gd
  have tp : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr mp
  let A := (M.gcd K:ℝ)/((M:ℝ)*K) * ∑ n ∈ Icc 1 X, f n
  let W := fun s : Finset ℕ => total (fun x => M ∣ x ∧ g*mulD s ∣ x) f X
  let U := m.primeFactors.powerset
  have bound (s : Finset ℕ) (hs : s ∈ U) :
      |(-1:ℝ)^s.card * W s - (-1:ℝ)^s.card/(mulD s:ℝ) * ((m:ℝ)*A)| ≤ variation X f := by
    have sub := mem_powerset.mp hs
    have sd : mulD s ∣ m :=
      (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans (Nat.prod_primeFactors_dvd m)
    have pd := Nat.pos_of_dvd_of_pos sd mp
    have dl : g*mulD s ∣ K := (Nat.mul_dvd_mul_left g sd).trans (dvd_of_eq gm)
    have kn : M.gcd K ∣ g := Nat.dvd_gcd dv (Nat.gcd_dvd_right _ _)
    have eg : M.gcd (g*mulD s) = M.gcd K :=
      Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans dl))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (kn.trans (Nat.dvd_mul_right _ _)))
    have h := ct (g*mulD s) (Nat.mul_pos gp pd)
    have eq : total (fun x => M ∣ x ∧ x % (g*mulD s) = 0 % (g*mulD s)) f X = W s := by
      unfold W total
      apply sum_congr _ fun _ _ => rfl
      apply filter_congr
      intro x _
      simp only [Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]
    rw [eq,eg] at h
    have e : (-1:ℝ)^s.card/(mulD s:ℝ) * ((m:ℝ)*A) =
        (-1:ℝ)^s.card * ((M.gcd K:ℝ) / ((M:ℝ)*↑(g*mulD s)) * ∑ n ∈ Icc 1 X, f n) := by
      unfold A
      have egm : (K:ℝ) = (g:ℝ)*m := by exact_mod_cast gm.symm
      rw [Nat.cast_mul,egm]
      field_simp
    rw [e,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact h
  have ee : total (fun x => M ∣ x ∧ x.gcd K = g) f X = ∑ s ∈ U, (-1:ℝ)^s.card * W s := by
    have e := convertSum g m M X gp mp f
    rw [gm] at e
    exact e
  have fin : |total (fun x => M ∣ x ∧ x.gcd K = g) f X - (m.totient:ℝ)*A| ≤
      (2:ℝ)^m.primeFactors.card * variation X f := by
    rw [ee,tot m,mul_comm (m:ℝ),mul_assoc,sum_mul,← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    have t := sum_le_sum bound
    simpa [U,sum_const] using t
  change |total _ f X / (m.totient:ℝ) - A| ≤ _
  rw [div_sub' tp.ne',abs_div,abs_of_pos tp,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ tp.le
  exact fin

end
end Ral
