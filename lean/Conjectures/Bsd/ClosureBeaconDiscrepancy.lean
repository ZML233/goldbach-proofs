import Mathlib



public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open scoped BigOperators
open AddCircle

lemma exists_short (x : UnitAddCircle) : ∃ r : ℝ, (r : UnitAddCircle) = x ∧ |r| = ‖x‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨r - round r, ?_, UnitAddCircle.norm_eq.symm⟩
  rw [coe_sub, (coe_eq_zero_iff _).mpr (show ∃ n : ℤ, n • (1:ℝ) = round r from
    ⟨round r, by rw [zsmul_one]⟩), sub_zero]

namespace Bin
variable (H : ℕ)

def data (x : UnitAddCircle) : ZMod H × ℝ :=
  let r := H * (exists_short x).choose
  (⌊r⌋, Int.fract r)

lemma data_coe (x : ℝ) :
    data H x = ((⌊H * x⌋ : ZMod H), Int.fract (H * x)) := by
  unfold data
  have := (exists_short (x : UnitAddCircle)).choose_spec.1
  generalize (exists_short (x : UnitAddCircle)).choose = y at *
  obtain ⟨n, hn⟩ := (coe_eq_zero_iff _).mp (show ((y - x : ℝ) : UnitAddCircle) = 0 by
    rw [coe_sub, this, sub_self])
  rw [zsmul_one] at hn
  have hy : H * y = H * x + ((H * n : ℤ) : ℝ) := by push_cast; rw [hn]; ring
  dsimp only
  rw [hy, Int.floor_add_intCast, Int.fract_add_intCast]
  simp

def idx (x : UnitAddCircle) : ZMod H := (data H x).1
def res (x : UnitAddCircle) : ℝ := (data H x).2

lemma idx_coe (x : ℝ) : idx H x = (⌊H * x⌋ : ZMod H) := by rw [idx, data_coe]

lemma res_coe (x : ℝ) : res H x = Int.fract (H * x) := by rw [res, data_coe]

lemma idx_add_toAddCircle [NeZero H] (x : UnitAddCircle) (y : ZMod H) :
    idx H (x + ZMod.toAddCircle y) = idx H x + y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [ZMod.toAddCircle_apply, ← coe_add, idx_coe, idx_coe, mul_add,
    mul_div_cancel₀ _ (NeZero.ne _), Int.floor_add_natCast]
  simp

lemma idx_carry (x y : UnitAddCircle) :
    idx H (x+y) - idx H y - idx H x ∈ ({0,1} : Finset (ZMod H)) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← coe_add, idx_coe, idx_coe, idx_coe, mul_add, ← Int.cast_sub, ← Int.cast_sub]
  generalize (H:ℝ) * x = a
  generalize (H:ℝ) * y = b
  have hl : ⌊a⌋ + ⌊b⌋ ≤ ⌊a+b⌋ :=
    Int.le_floor.mpr (by rw [Int.cast_add]; exact add_le_add (Int.floor_le _) (Int.floor_le _))
  have hor : ⌊a+b⌋ - ⌊b⌋ - ⌊a⌋ = 0 ∨ ⌊a+b⌋ - ⌊b⌋ - ⌊a⌋ = 1 := by
    have := Int.le_floor_add_floor a b
    omega
  rcases hor with h|h <;> simp [h]

lemma change_le (x : UnitAddCircle) {t : ℝ} (ht : 0 ≤ t) :
    (if idx H x = idx H (x+t) then (0:ℝ) else 1) ≤
      H*t + res H x - res H (x+t) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← coe_add, idx_coe, idx_coe, res_coe, res_coe,
    show H*t + Int.fract (H*x) - Int.fract (H*(x+t)) =
      ((⌊H*(x+t)⌋ - ⌊H*x⌋ : ℤ):ℝ) by unfold Int.fract; push_cast; ring]
  have h : ⌊H*x⌋ ≤ ⌊H*(x+t)⌋ := Int.floor_mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) (Nat.cast_nonneg _))
  split_ifs with he
  · exact Int.cast_nonneg (sub_nonneg.mpr h)
  · rw [← Int.cast_one, Int.cast_le]
    have : ⌊H*x⌋ ≠ ⌊H*(x+t)⌋ := fun h => he (congrArg _ h)
    omega

variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma discrepancy_pos {t : ℝ} (ht : 0 ≤ t)
    (p : ι → UnitAddCircle) (e : Equiv.Perm ι)
    (he : ∀ i, p (e i) = p i + t + t) :
    (𝔼 i, if idx H (p i) = idx H (p i+t) then (0:ℝ) else 1) ≤ 2*H*t := by
  refine le_trans (b := 𝔼 i, (2*H*t + res H (p i) - res H (p (e i))))
    (Finset.expect_le_expect (fun i _ => ?_)) ?_
  · rw [he]
    refine (change_le H (p i) ht).trans ?_
    have h := change_le H (p i+t) ht
    split_ifs at h <;> linarith only [h]
  · rw [Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Fintype.expect_equiv e _ (fun i => res H (p i)) (fun i => rfl)]
    simp

lemma discrepancy (a : UnitAddCircle) (p : ι → UnitAddCircle) (e : Equiv.Perm ι)
    (he : ∀ i, p (e i) = p i + a + a) :
    (𝔼 i, if idx H (p i) = idx H (p i+a) then (0:ℝ) else 1) ≤ 2*H*‖a‖ := by
  obtain ⟨t, rfl, ht⟩ := exists_short a
  rw [← ht]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact discrepancy_pos H h p e he
  rw [abs_of_nonpos h]
  refine le_trans (Finset.expect_le_expect (fun i _ => ?_))
    (discrepancy_pos H (neg_nonneg.mpr h) (fun i => p i+t) e.symm (fun i => ?_))
  · rw [coe_neg, add_neg_cancel_right]; simp only [eq_comm, le_refl]
  · rw [coe_neg]
    have := he (e.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    abel

end Bin

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon


theorem Conjectures.Bsd.ClosureBeaconDiscrepancy : (by classical exact ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (H : ℕ) (t : ℝ) (r : ι → ℝ) (e : Equiv.Perm ι), (∀ i, ∃ n : ℤ, r (e i) = r i + t + t + n) → (∑ i : ι, (if (⌊(H : ℝ) * r i⌋ : ZMod H) = (⌊(H : ℝ) * (r i + t)⌋ : ZMod H) then (0 : ℝ) else 1)) / (Fintype.card ι : ℝ) ≤ 2 * (H : ℝ) * |t|) := by
  classical
  intro ι _ _ H t r e he
  have he' : ∀ i, (r (e i) : UnitAddCircle) = (r i : UnitAddCircle) + (t : UnitAddCircle) + (t : UnitAddCircle) := by
    intro i
    obtain ⟨n, hn⟩ := he i
    have hn0 : ((n : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
    calc
      ((r (e i) : ℝ) : UnitAddCircle) = ((r i + t + t + (n : ℝ) : ℝ) : UnitAddCircle) := by rw [hn]
      _ = ((r i + t + t : ℝ) : UnitAddCircle) + ((n : ℝ) : UnitAddCircle) := AddCircle.coe_add _ _ _
      _ = ((r i + t + t : ℝ) : UnitAddCircle) := by rw [hn0, add_zero]
      _ = (r i : UnitAddCircle) + (t : UnitAddCircle) + (t : UnitAddCircle) := by
        rw [AddCircle.coe_add]
        rfl
  have hdisc := OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Bin.discrepancy H (t : UnitAddCircle)
    (fun i => (r i : UnitAddCircle)) e he'
  have hnorm : ‖(t : UnitAddCircle)‖ ≤ |t| := by
    exact QuotientAddGroup.norm_mk_le_norm
  rw [Fintype.expect_eq_sum_div_card] at hdisc
  have hind (i : ι) :
      (if OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Bin.idx H (r i : UnitAddCircle) =
          OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Bin.idx H ((r i : UnitAddCircle) + (t : UnitAddCircle)) then (0 : ℝ) else 1) =
        (if (⌊(H : ℝ) * r i⌋ : ZMod H) = (⌊(H : ℝ) * (r i + t)⌋ : ZMod H) then (0 : ℝ) else 1) := by
    rw [OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Bin.idx_coe]
    rw [← AddCircle.coe_add, OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Bin.idx_coe]
  have hdisc' :
      (∑ i : ι, (if (⌊(H : ℝ) * r i⌋ : ZMod H) = (⌊(H : ℝ) * (r i + t)⌋ : ZMod H) then (0 : ℝ) else 1)) /
          (Fintype.card ι : ℝ) ≤ 2 * (H : ℝ) * ‖(t : UnitAddCircle)‖ := by
    simpa only [hind] using hdisc
  exact hdisc'.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
