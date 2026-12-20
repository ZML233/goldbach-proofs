import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Samples
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Increment

namespace Winding
open Finset Real
noncomputable section

variable {X L ω r : ℝ} {N k : ℕ}

lemma core_nat (N : ℕ) : core N = Icc N (5*N/4) := by
  ext k
  rw [core,mem_Icc,mem_Icc,Nat.ceil_natCast,
    Nat.le_floor_iff (by positivity : (0:ℝ) ≤ (1+1/4)*N),Nat.le_div_iff_mul_le (by decide)]
  have h : (k:ℝ) ≤ (1+1/4)*(N:ℝ) ↔ (k:ℝ)*4 ≤ 5*N := by
    constructor <;> intro h <;> linarith
  rw [h]
  norm_cast

lemma core_card (N : ℕ) : (N:ℝ) ≤ 4*(core N).card := by
  have h : N ≤ 4*(core N).card := by
    rw [core_nat,Nat.card_Icc]
    omega
  exact_mod_cast h

lemma core_full (s : Size N L ω r) : core N ⊆ full N := by
  have hl : 100 ≤ N := by exact_mod_cast s.xl
  intro k hk
  rw [core_nat,mem_Icc] at hk
  rw [full,mem_Icc]
  omega

lemma theta_distance (s : Size X L ω r) (hs : Slow X L ω)
    (hk : (k:ℝ) ∈ scan X) (hc : Clear (1/L) (ω*log (k/X))) :
    ‖twist ω k - e (theta X L ω k - π/4)‖ = ‖e (1/L)-1‖ := by
  rw [theta_exp s hs hk hc,twist,norm_sub_rev,chord,add_sub_cancel_left]

lemma disc_bound (s : Size X L ω r) (hs : Slow X L ω)
    (hk : (k:ℝ) ∈ scan X) (hc : Clear (1/L) (ω*log (k/X))) :
    discrepancy X L ω k ≤ 1/L + deviation X L ω k := by
  have lp := s.lp
  apply (tri (twist ω k) (e (theta X L ω k - π/4)) (e (beta X L ω k))).trans
  rw [theta_distance s hs hk hc,norm_sub_rev (e (theta X L ω k - π/4))]
  exact add_le_add_left ((chord_le _).trans_eq (abs_of_pos (by positivity))) _

lemma core_close (s : Size X L ω r) (hs : Slow X L ω) (est : Estimates X L ω)
    (hk : k ∈ core X) (ho : k ∉ strips X ω (1/L)) :
    discrepancy X L ω k ≤ 2*r := by
  have hc := core_clear s (by linarith [s.margin,s.rs] : 1/L ≤ 1) hk ho
  linarith [disc_bound s hs (core_scan s.xp hk) hc,est.small s hk,s.margin,s.rp]

/- The positive offset on a flat piece dominates the stationary error.
This makes it possible to set h from the actual normalized discrepancy. -/
lemma first_pos (s : Size N L ω r) (hs : Slow N L ω) (est : Estimates N L ω) :
    0 < discrepancy N L ω N := by
  have xp := s.xp
  have lp := s.lp
  have hk : N ∈ core N := by rw [core_nat,mem_Icc]; omega
  have hc : Clear (1/L) (ω*log ((N:ℝ)/N)) := by
    apply Clear.mono _ s.margin
    apply clear_near _ s.rs
    refine ⟨0,?_⟩
    rw [div_self xp.ne',log_one]
    norm_num
    linarith [s.rp]
  have h := tri (twist ω N) (e (beta N L ω N)) (e (theta N L ω N - π/4))
  rw [theta_distance s hs (core_scan xp hk) hc] at h
  change ‖e (1/L)-1‖ ≤ discrepancy N L ω N + deviation N L ω N at h
  have ha : 0 < 1/L := by positivity
  have hπ : |1/L| ≤ π := by rw [abs_of_pos ha]; linarith [s.margin,s.rs,pi_gt_three]
  have hl := chord_ge hπ
  rw [abs_of_pos ha] at hl
  linarith [est.small s hk]

end
end Winding
