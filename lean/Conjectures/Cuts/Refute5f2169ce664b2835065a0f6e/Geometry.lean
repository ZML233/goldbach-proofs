import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Phase
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Window
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Strips

namespace Winding
open Real Set
noncomputable section

def W (X ω y : ℝ) := win ((y - start X ω)/width X)
def scan (X : ℝ) := Icc (7/8*X) (11/8*X)
def core (X : ℝ) := Finset.Icc ⌈X⌉₊ ⌊(1+1/4)*X⌋₊
def invY (X L ω : ℝ) := Function.invFunOn (Y X L ω) (domain X ω)
def theta (X L ω : ℝ) (k : ℕ) :=
  B X L ω (invY X L ω k) + invY X L ω k * log k

variable {X L ω r t : ℝ} {k : ℕ}

lemma Y_strict (xp : 0 < X) (hs : Slow X L ω) : StrictMonoOn (Y X L ω) (domain X ω) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (Y_cont X L ω).continuousOn
  intro y hy
  have ha := (speed xp hs y (interior_subset hy)).1
  exact pos_of_mul_pos_right (by linarith : 0 < 2*π*deriv (Y X L ω) y) (by positivity)

lemma Y_at (s : Size X L ω r) (ht : t ∈ Icc (1/2:ℝ) 2)
    (hc : Clear (1/L) (ω*log t)) : Y X L ω (atT X ω t) = t*X := by
  have h := (stairs_flat s ht hc).2
  have hl : 1 < loc X ω (atT X ω t) := by
    rw [loc_atT s.xp]
    nlinarith [Real.pi_gt_three,ht.1]
  rw [Y_value s.xp hl,loc_atT s.xp,h,zero_div,Real.exp_zero,mul_one]
  field_simp

lemma endpoint_values (s : Size X L ω r) :
    Y X L ω (start X ω) = 7/8*X ∧
    Y X L ω (start X ω + width X) = 11/8*X ∧
    Y X L ω (start X ω + width X/4) = X ∧
    Y X L ω (start X ω + 3*width X/4) = (1+1/4)*X := by
  have h (i : ℕ) (hl : 7 ≤ i) (hu : i ≤ 11) :
      Y X L ω (atT X ω ((i:ℝ)/8)) = (i:ℝ)/8*X := by
    have hli : (7:ℝ) ≤ i := by exact_mod_cast hl
    have hui : (i:ℝ) ≤ 11 := by exact_mod_cast hu
    exact Y_at s ⟨by linarith, by linarith⟩ ((s.endpoint i (by omega) hu).mono s.margin)
  have a := h 7 (by decide) (by decide)
  have b := h 11 (by decide) (by decide)
  have c := h 8 (by decide) (by decide)
  have d := h 10 (by decide) (by decide)
  rw [at_end, show start X ω + width X/4 = atT X ω (8/8) by unfold start atT width; ring,
    show start X ω + 3*width X/4 = atT X ω (10/8) by unfold start atT width; ring]
  unfold start
  norm_num at a b c d ⊢
  exact ⟨a,b,c,d⟩

lemma scan_eq (s : Size X L ω r) :
    scan X = Icc (Y X L ω (start X ω)) (Y X L ω (start X ω + width X)) := by
  rw [(endpoint_values s).1,(endpoint_values s).2.1]
  rfl

lemma edges (s : Size X L ω r) : X/2 ≤ Y X L ω (start X ω) ∧
    Y X L ω (start X ω + width X) ≤ 2*X := by
  rw [(endpoint_values s).1,(endpoint_values s).2.1]
  constructor <;> linarith [s.xp]

lemma win_scan (s : Size X L ω r) (hs : Slow X L ω) (y : ℝ) (hy : y ∈ domain X ω) :
    1/4 ≤ W X ω y ↔ X ≤ Y X L ω y ∧ Y X L ω y ≤ (1+1/4)*X := by
  have hp := width_pos s.xp
  have hm := Y_strict s.xp hs
  have ha : start X ω + width X/4 ∈ domain X ω := ⟨by linarith,by linarith⟩
  have hb : start X ω + 3*width X/4 ∈ domain X ω := ⟨by linarith,by linarith⟩
  have hl := hm.le_iff_le ha hy
  have hu := hm.le_iff_le hy hb
  rw [(endpoint_values s).2.2.1] at hl
  rw [(endpoint_values s).2.2.2] at hu
  rw [W,win_cross,hl,hu,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma inv_spec (xp : 0 < X) (L ω : ℝ) (x : ℝ)
    (h : x ∈ Icc (Y X L ω (start X ω)) (Y X L ω (start X ω + width X))) :
    invY X L ω x ∈ domain X ω ∧ Y X L ω (invY X L ω x) = x := by
  have he : ∃ y ∈ domain X ω, Y X L ω y = x :=
    intermediate_value_Icc (le_add_of_nonneg_right (width_pos xp).le)
      (Y_cont X L ω).continuousOn h
  exact ⟨Function.invFunOn_mem he,Function.invFunOn_eq he⟩

lemma inv_scan (s : Size X L ω r) {x : ℝ} (h : x ∈ scan X) :
    invY X L ω x ∈ domain X ω ∧ Y X L ω (invY X L ω x) = x := by
  rw [scan_eq s] at h
  exact inv_spec s.xp _ _ _ h

lemma core_bounds (xp : 0 < X) (hk : k ∈ core X) : X ≤ (k:ℝ) ∧ (k:ℝ) ≤ (1+1/4)*X :=
  ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1),
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))⟩

lemma core_scan (xp : 0 < X) (hk : k ∈ core X) : (k:ℝ) ∈ scan X := by
  obtain ⟨hl,hu⟩ := core_bounds xp hk
  exact ⟨by linarith,by linarith⟩

lemma scan_box (xp : 0 < X) (hk : (k:ℝ) ∈ scan X) : X/2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*X :=
  ⟨by linarith [hk.1],by linarith [hk.2]⟩

lemma scan_at (xp : 0 < X) (hk : (k:ℝ) ∈ scan X) (ω : ℝ) :
    atT X ω (k/X) ∈ domain X ω := by
  rw [domain,at_end,start,mem_Icc]
  have hl : 7/8 ≤ (k:ℝ)/X := (le_div_iff₀ xp).mpr hk.1
  have hu : (k:ℝ)/X ≤ 11/8 := (div_le_iff₀ xp).mpr hk.2
  unfold atT
  constructor <;> gcongr

lemma inv_exact (s : Size X L ω r) (hs : Slow X L ω) (hk : (k:ℝ) ∈ scan X)
    (hc : Clear (1/L) (ω*log (k/X))) :
    invY X L ω k = atT X ω (k/X) := by
  obtain ⟨hl,hu⟩ := scan_box s.xp hk
  apply (Y_strict s.xp hs).injOn (inv_scan s hk).1 (scan_at s.xp hk ω)
  rw [(inv_scan s hk).2,Y_at s (in_box s.xp hl hu) hc,div_mul_cancel₀ _ s.xp.ne']

end
end Winding
