import Conjectures.Goldbach.FerrLagBalancedClass.Slice
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineStrong

/- The mean and exceptional sets come from the verified family_strong
   on arbitrary subfamilies. Adapted from the Goldbach Proofs modules
   LineSites, EdgeDefs and LineStrong. -/
noncomputable section
open Finset Filter GBLin GBLin.Fiber
open scoped Classical BigOperators
namespace LagBalanced.Pivot
open Five.Line
variable {Q d m T : ℕ}

def line (Q T l : ℕ) [NeZero T] (b : Bool) (x : ZMod Q) : ZMod T → ℝ :=
  buffer (2*Q) T (Pivot.slice Q l b x) (site Q x) (offset Q T x)

def Lines (Q d : ℕ) (Z : ℝ) : Prop :=
  ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
    aligned d m (2*Q) T → Real.log ((2*Q*T:ℕ):ℝ) ≤ 32*((d*m:ℕ):ℝ) →
    ∀ b : Bool, ∀ x : ZMod Q, Z ≤ cut Q d b x → Strong (2*Q) T d m (line Q T (d*m) b x)


def centered (Q T d m : ℕ) [NeZero T] (σ ρ : Bool) (x y : ZMod Q) (a b c : Fin d)
    (z : ZMod T) : ℝ :=
  let V := shifts T (2*Q) d m
  𝔼 i : Fin m, 𝔼 k : Fin m, 𝔼 l : Fin m, 𝔼 t : ZMod T,
    line Q T (d*m) σ x t * line Q T (d*m) ρ y (z - V a i - V b k - V c l - t)

def Good (Q T d m : ℕ) [NeZero T] (ht : 3 ∣ Q) : Prop :=
  ∀ p : ZMod 3, p ≠ 0 → ∀ n : ZMod Q, ∃ (x y : ZMod Q) (σ ρ : Bool) (a b c : Fin d),
    x + y + 2^a.val + 2^b.val + 2^c.val = n ∧
    project ht x = p + 2^σ.toNat ∧ project ht y = p + 2^ρ.toNat ∧
    0 < cut Q d σ x ∧ 0 < cut Q d ρ y ∧
    ∀ z : ZMod T, 0.001 ≤ centered Q T d m σ ρ x y a b c z

def FittedWheel (Q d : ℕ) (ht : 3 ∣ Q) : Prop :=
  ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
    aligned d m (2*Q) T → Real.log ((2*Q*T:ℕ):ℝ) ≤ 32*((d*m:ℕ):ℝ) →
    Good Q T d m ht

private theorem slice_sub {l : ℕ} (b : Bool) (x : ZMod Q) : Pivot.slice Q l b x ⊆ range l :=
  filter_subset _ _

theorem cut_family [NeZero Q] [NeZero T] [NeZero d] [NeZero m] (ho : Odd Q) (hp : 2^d ≡ 1 [MOD Q])
    (hd : 2 ∣ d) (b : Bool) (x : ZMod Q) (hx : 0 < cut Q d b x) :
    Family (2*Q) T (d*m) (Pivot.slice Q (d*m) b x) (site Q x) (offset Q T x) := by
  refine ⟨slice_sub b x, card_pos.mp ?_, fun _ _ => rep_pos ho _, fun _ _ => rep_lt _,
    fun _ hi => (rep_coprime ho _).mpr (Pivot.slice_unit hi), ?_⟩
  · rw [Pivot.slices hp hd]
    exact Nat.mul_pos (NeZero.pos m) (Pivot.count_pos hp hd b x hx)
  intro i _ j _
  have h (n : ℕ) := translate ho x n (0 : ZMod T)
  simp only [zero_add, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h
  rw [Nat.cast_mul, Nat.cast_ofNat, h j, h i, sub_add_cancel]


theorem strong_lines : ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧
    ∀ (P Q d : ℕ) [NeZero Q] [NeZero d], 2 ≤ P → Odd Q → Squarefree Q →
    2^d ≡ 1 [MOD Q] → 2 ∣ d → (∀ p : ℕ, p.Prime → p ≤ P → p ∣ 2*Q) →
    C*(((2*Q:ℕ):ℝ) / (2*Q).totient)^6*(P:ℝ)^(-(1:ℝ)/8) ≤ 1/10^14 →
    Lines Q d Z := by
  obtain ⟨Z,C,hZ,hC,bound⟩ := family_strong
  refine ⟨Z,C,hZ,hC,?_⟩
  intro P Q d _ _ hP ho hs hp hd hpr hcost
  have hsq : Squarefree (2*Q) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr ho)).mpr ⟨Nat.prime_two.squarefree,hs⟩
  filter_upwards [bound P (2*Q) d hP hsq hpr hcost] with T hT
  intro _ m _ hal hl b x hx
  have hx' : 0 < cut Q d b x := zero_lt_one.trans_le (hZ.trans hx)
  apply hT m (wheel_shift hp m) hal hl _ _ _ (cut_family ho hp hd b x hx')
  rw [double_ratio ho, mul_assoc, ← Pivot.active_count hp hd b x m]
  exact le_trans (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end LagBalanced.Pivot
