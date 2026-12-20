import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.GeometryBase

/-!
Choosing one common prime window for all exits of a source. The same
choice sends the entire outward arm to the next band and the entire
inward arm to the band around the origin.
-/

namespace Drift.Geom
open Finset

private theorem bin {D W k : ℤ} (hw : 0 < W) (hd : -k*W ≤ D ∧ D ≤ k*W) :
    ∃ s : ℤ, -k ≤ s ∧ s ≤ k ∧ 0 ≤ D - s*W ∧ D - s*W < W := by
  have hl := (Int.le_ediv_iff_mul_le hw).mpr hd.1
  have hr : D / W ≤ k := (Int.ediv_le_iff_le_mul hw).mpr (by omega)
  have h := Int.ediv_mul_add_emod D W
  have hlo := Int.emod_nonneg D hw.ne'
  have hup := Int.emod_lt_of_pos D hw
  exact ⟨D/W, hl, hr, by omega, by omega⟩

private theorem shifted {W j : ℕ} {s q : ℤ}
    (hs : s ∈ Icc (-10 : ℤ) 10) (hq : -3 ≤ q) (hq' : q ≤ 3) :
    (2:ℤ)^j*s*W-q*W ∈ shifts W j := by
  refine mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨-q, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  rw [Int.neg_mul, sub_eq_add_neg]

theorem place {W L : ℕ} (X : ℤ) {C : ℕ → ℤ} (hw : 100 ≤ W)
    (hc : ∀ j < L, 2*C j ≤ C (j+1) ∧ C (j+1) ≤ 2*C j+1) : Place W L X C := by
  intro i hi y hy
  have hw' : 0 < (W:ℤ) := by omega
  cases i with
  | zero =>
    rw [band] at hy
    unfold near at hy
    obtain ⟨s, hsl, hsr, hdl, hdr⟩ := bin (D := y-X) (k := 10) hw' (by omega)
    refine ⟨0, ?_, ?_⟩
    · refine mem_biUnion.mpr ⟨0, mem_Icc.mpr (by decide), mem_image.mpr
        ⟨0, mem_Icc.mpr (by decide), ?_⟩⟩
      simp
    intro p hp hp'
    simp only [Nat.zero_sub, add_zero] at hp hp'
    simp only [ite_true]
    constructor
    · intro u hu hu'
      rw [band]
      refine ⟨s, mem_Icc.mpr ⟨hsl,hsr⟩, .inl ?_⟩
      simp only [near, pow_zero, one_mul]
      omega
    · intro u hu hu'
      rw [band]
      refine ⟨-s, mem_Icc.mpr ⟨by omega,by omega⟩, .inr ?_⟩
      simp only [near, pow_zero, one_mul, Int.neg_mul]
      omega
  | succ j =>
    rw [band] at hy
    obtain ⟨s,hs,hdir⟩ := hy
    have hc' := hc j (by omega)
    have twice : (2:ℤ)^(j+1)*s*W = 2*(2^j*s*W) := by rw [pow_succ]; ring
    simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ite_false]
    rcases hdir with hr | hl
    · unfold near at hr
      obtain ⟨q,hql,hqr,hdl,hdr⟩ := bin (D := y-(X+(C j+2^j*s*W))) (k := 3) hw' (by omega)
      refine ⟨_, shifted hs hql hqr, ?_⟩
      intro p hp hp'
      left
      constructor
      · intro u hu hu'
        rw [band]
        refine ⟨s, hs, .inl ?_⟩
        unfold near
        rw [twice]
        omega
      · intro u hu hu'
        rw [band]
        unfold near
        omega
    · unfold near at hl
      obtain ⟨q,hql,hqr,hdl,hdr⟩ := bin (D := X-(C j+2^j*s*W)-y) (k := 3) hw' (by omega)
      refine ⟨_, shifted hs hql hqr, ?_⟩
      intro p hp hp'
      right
      constructor
      · intro u hu hu'
        rw [band]
        refine ⟨s, hs, .inr ?_⟩
        unfold near
        rw [twice]
        omega
      · intro u hu hu'
        rw [band]
        unfold near
        omega

theorem placement {t : ℕ} {X : ℤ} {C : ℕ → ℤ} (h : Scale t X C) :
    Place (2^(t^2)) (64*t^2) X C :=
  place X h.width h.step

end Drift.Geom
