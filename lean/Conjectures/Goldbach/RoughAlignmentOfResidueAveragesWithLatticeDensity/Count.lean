import Conjectures.Goldbach.RoughAlignmentOfResidueAveragesWithLatticeDensity.Abel
import Conjectures.Goldbach.RoughAlignedDensitiesForTwoDivisorWeights
open Finset
open scoped Classical
namespace Ral
noncomputable section

lemma stepBound (M K N X : ℕ) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (dv : M.gcd K ∣ N) (f : ℕ → ℝ) :
    |total (fun x => M ∣ x ∧ x % K = N % K) f X -
      (M.gcd K:ℝ) / ((M:ℝ)*K) * ∑ n ∈ Icc 1 X, f n| ≤ variation X f := by
  apply partial_est
  intro n hn
  let w := N + K * (n+1)
  have hw : n < w := by unfold w; nlinarith
  have ev : w ≡ N [MOD K] := by simp [w,Nat.ModEq,Nat.add_mod]
  have dv' : M.gcd K ∣ w := (ev.dvd_iff (Nat.gcd_dvd_right M K)).mpr dv
  have h := ACorr.ctCore w 1 M K n (by decide) hM hK hn (by simpa) (Nat.coprime_one_left _)
  rw [if_pos ⟨Nat.coprime_one_right _,dv'⟩] at h
  have e : ((Icc 1 n).filter (fun x => M ∣ x ∧ K ∣ w-1*x)) =
      ((Icc 1 n).filter (fun x => M ∣ x ∧ x % K = N % K)) := by
    apply filter_congr
    intro x hx
    have le := (mem_Icc.mp hx).2.trans hw.le
    rw [one_mul,← Nat.modEq_iff_dvd' le]
    exact and_congr_right fun _ => ⟨fun a => a.trans ev,fun a => Nat.ModEq.trans a ev.symm⟩
  rw [e] at h
  unfold num
  convert h using 3 <;> ring

end
end Ral
