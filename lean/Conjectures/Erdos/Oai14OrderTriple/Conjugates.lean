import Conjectures.Erdos.Oai14OrderTriple.UnitModel
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-
SPDX-License-Identifier: Apache-2.0
The three floor frequencies giving one prescribed core interval on one side.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
def stride (M j : ℕ) := ((M:ℝ)*edge j)⁻¹
def widthRate (M j : ℕ) := ((M:ℝ)*edge j*edge (j+1))⁻¹

lemma stride_pos (j : ℕ) : 0 < stride M j :=
  inv_pos.mpr (mul_pos (aux_real M) (edge_pos j))

lemma widthRate_pos (j : ℕ) : 0 < widthRate M j :=
  inv_pos.mpr (mul_pos (mul_pos (aux_real M) (edge_pos _)) (edge_pos _))

lemma stride_join (j : ℕ) : stride M (j+1) + widthRate M j = stride M j := by
  have hm := aux_real M
  have hj := edge_pos j
  unfold stride widthRate
  rw [edge_add]
  field_simp

lemma stride_fixed (z : ZMod M) (j : ℕ) : FixedJump (stride M j) (phase z) := by
  have hm := aux_pos M
  have h := aux_real M
  refine ⟨M*(j+1),z.val*(j+1),by positivity,by simp [stride,edge],?_⟩
  unfold stride edge phase
  push_cast
  field_simp

def stripe (j : ℕ) (x : UnitsM M) : Pulse M where
  u := stride M (j+1)
  v := widthRate M j
  z := -(x⁻¹).val
  hu := stride_pos _
  hv := widthRate_pos _
  plus y := by rw [stride_join]; exact stride_fixed _ _
  left _ := stride_fixed _ _
  right := by
    have hm := aux_pos M
    exact ⟨M*(j+1)*(j+1+1),0,by positivity,by simp [widthRate,edge],by simp⟩

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Below the opposite-side threshold at most the first shifted jump can occur.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
lemma phase_one (M : ℕ) [Fact M.Prime] : phase (1 : ZMod M) = 1/(M:ℝ) := by
  have hv : (1 : ZMod M).val = 1 := by
    simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt (aux_prime M).one_lt)
  rw [phase,hv,Nat.cast_one]

lemma phase_minus (M : ℕ) [Fact M.Prime] : phase (-1 : ZMod M) = 1-1/(M:ℝ) := by
  rw [phase_neg,phase_one,Carry.mirror,ite_eq_right (by have h := aux_real M; positivity)]

lemma stride_small (j : ℕ) (ht : t < (M:ℝ)-1) :
    stride M j * t + 1/M < 1 := by
  have h := aux_real M
  have h₁ := aux_one M
  have he : 1 ≤ edge j := le_add_of_nonneg_left (by positivity)
  rw [stride,inv_mul_eq_div,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
  have hh : (1 - 1/(M:ℝ)) * (M * edge j) = ((M:ℝ)-1)*edge j := by field_simp
  rw [hh]
  exact ht.trans_le (le_mul_of_one_le_right (by linarith) he)

lemma jump_test (j : ℕ) :
    1 ≤ stride M j*t + (1-1/(M:ℝ)) ↔ edge j ≤ t := by
  have h := aux_real M
  have he := edge_pos j
  rw [stride,inv_mul_eq_div]
  field_simp
  constructor <;> intro h <;> linarith

lemma stair_first (j : ℕ) (ht : t < (M:ℝ)-1) :
    stair (stride M j) (phase (-1:ZMod M)) t = if edge j ≤ t then 1 else 0 := by
  rw [stair,phase_minus]
  split
  next h =>
    replace h := (jump_test (M:=M) j).mpr h
    have he : ⌊stride M j * t + (1-1/(M:ℝ))⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      push_cast
      exact ⟨h,by linarith [stride_small j ht,one_div_pos.mpr (aux_real M)]⟩
    rw [he,Nat.cast_one]
  next h => rw [Nat.floor_eq_zero.mpr (lt_of_not_ge (mt (jump_test (M:=M) j).mp h)),Nat.cast_zero]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
A four-point inequality for the logarithmic kernel on the nonnegative half line.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch
variable {a b c p q r s : ℝ} {i j F : ℕ}
lemma hinge_hook : Carry.hinge = hook := rfl

lemma hinge_chord (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : 0 < b+c) :
    hook (a+b) ≤ c/(b+c)*hook a + b/(b+c)*hook (a+b+c) := by
  have ht := Real.convexOn_mul_log.2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show a+b+c ∈ Set.Ici (0:ℝ) from add_nonneg (add_nonneg ha hb) hc)
    (div_nonneg hc h.le) (div_nonneg hb h.le)
    (by rw [← add_div,add_comm c,div_self h.ne'])
  simp only [smul_eq_mul] at ht
  have he : c/(b+c)*a + b/(b+c)*(a+b+c) = a+b := by field_simp; ring
  rw [he] at ht
  simpa only [hook,abs_of_nonneg ha,abs_of_nonneg (add_nonneg ha hb),
    abs_of_nonneg (add_nonneg (add_nonneg ha hb) hc)] using ht

lemma hinge_four (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    hook (a+b) + hook (a+c) ≤ hook a + hook (a+b+c) := by
  rcases (add_nonneg hb hc).eq_or_lt with h|h
  · have hb' : b = 0 := by linarith
    simp [hb']
  have h₁ := hinge_chord ha hb hc h
  have h₂ := hinge_chord ha hc hb (by rwa [add_comm])
  rw [add_comm c b,add_right_comm a c b] at h₂
  apply (add_le_add h₁ h₂).trans_eq
  rw [add_add_add_comm,← add_mul,← add_mul,← add_div,← add_div,add_comm c,
    div_self h.ne',one_mul,one_mul]

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Mixed differences of both same and opposite kernels are nonnegative away from the diagonal.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch
variable {a b c p q r s : ℝ} {i j F : ℕ}
def endValue (same : Bool) (p q t : ℝ) :=
  if same then hook (q-t) - hook (p-t) else hook (p+t) - hook (q+t)

lemma endValue_mono (same : Bool) (hp : q ≤ p) (hq : r ≤ q) (hr : s ≤ r) (hs : 0 ≤ s) :
    endValue same p q s ≤ endValue same p q r := by
  cases same with
  | true =>
    have h := hinge_four (sub_nonneg.mpr hq) (sub_nonneg.mpr hp) (sub_nonneg.mpr hr)
    rw [show q-r+(p-q) = p-r by ring,show q-r+(r-s) = q-s by ring,
      show p-r+(r-s) = p-s by ring] at h
    simp only [endValue,ite_true]
    linarith
  | false =>
    have h := hinge_four (show 0 ≤ q+s by linarith) (sub_nonneg.mpr hp) (sub_nonneg.mpr hr)
    rw [show q+s+(p-q) = p+s by ring,show q+s+(r-s) = q+r by ring,
      show p+s+(r-s) = p+r by ring] at h
    simp only [endValue,Bool.false_eq_true,ite_false]
    linarith

lemma endValue_cont (same : Bool) (p q : ℝ) : Continuous (endValue same p q) := by
  cases same
  · exact (hook_cont.comp (continuous_const.add continuous_id)).sub
      (hook_cont.comp (continuous_const.add continuous_id))
  exact (hook_cont.comp (continuous_const.sub continuous_id)).sub
    (hook_cont.comp (continuous_const.sub continuous_id))

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Exact cost of moving one coordinate of a symmetric quadratic form.
-/
noncomputable section
namespace OrderTriple.Realization
open OrderTriple.Exchange
variable {X : Type} [AddCommGroup X] [Module ℝ X]
lemma polar_move {W : X → X → ℝ} (H : Torus.Law W) (A D C : X) (x y z : ℝ) :
    W (C + z • (D-A) + y • A) (C + z • (D-A) + y • A) -
      W (C + z • (D-A) + x • A) (C + z • (D-A) + x • A) =
    motion (W A A) (W A D - W A A) (2*W A C) x y z := by
  let b := C + z • (D-A)
  have he (r : ℝ) : W b (r • A) = r * (W A C + z * (W A D - W A A)) := by
    rw [H.symm,H.scale,show b = C + z • (D-A) from rfl,H.symm,H.lin,H.sub,
      H.symm C A,H.symm D A]
  rw [H.double,H.double b,he,he,H.square,H.square]
  unfold motion
  ring

end OrderTriple.Realization
end
