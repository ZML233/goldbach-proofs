import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Placement

namespace Drift.Geom

open Finset

theorem natural_place {t y : ℕ} {X : ℤ} {C : ℕ → ℤ} {S : Finset ℕ} {level : ℕ → ℕ}
    (h : Scale t X C) (hy : Source y) (hi : level y < 64*t^2) (hyX : X ≤ 2*(y:ℤ))
    (hband : band (2^(t^2)) X C (level y) y)
    (hs : ∀ (i x : ℕ), i < 64*t^2 → Source x → band (2^(t^2)) X C i x → x ∈ S ∧ level x = i) :
    let W := 2^(t^2)
    let L := 64*t^2
    ∃ a : ℕ, (GoodWindow t a ∧ a + W + 20 ≤ y) ∧
      ∀ p ∈ Ioc a (a + W), p.Prime → p % 105 = Local.residue y →
        (if level y = 0 then
          Land S level L 1 (R y p) ∧ Land S level L 1 (Lft y p)
        else
          (Land S level L (level y + 1) (R y p) ∧ Land S level L 0 (Lft y p)) ∨
          (Land S level L (level y + 1) (Lft y p) ∧ Land S level L 0 (R y p))) := by
  let W : ℕ := 2^(t^2)
  let j := level y-1
  have hj : j ≤ 64*t^2 := (Nat.sub_le _ _).trans hi.le
  obtain ⟨d,hd,hplace⟩ := placement h (level y) hi y hband
  let a := (C j + d).toNat
  have hw : GoodWindow t a := h.windows j hj d hd
  have hbounds : 2 < C j + d ∧ a+W+20 ≤ y := by
    have h1 := h.floor j hj
    have h2 := h.small j hj d hd
    have hp := le_abs_self d
    have hn := neg_le_abs d
    have h3 := h.ceiling j hj
    have h4 := h.bottom
    have h5 := h.zone
    have h6 : 100 ≤ (2:ℤ)^(t^2) := by exact_mod_cast h.width
    have h7 : (W:ℤ) = (2:ℤ)^(t^2) := by simp [W]
    unfold a
    omega
  refine ⟨a, ⟨hw,hbounds.2⟩, ?_⟩
  intro p hp hp' hr
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  change p ≤ a + W at hu
  have hm : p+20 ≤ y := by omega
  have h2 : 2 < p := by unfold a at hl; omega
  have hstep := hplace p
    (show C j + d < p by unfold a at hl; omega)
    (show (p:ℤ) ≤ C j + d + (W:ℤ) by unfold a at hu; omega)
  have ho := hy.1
  have hp2 := hp'.eq_two_or_odd
  have right (i : ℕ)
      (hh : ∀ u : ℤ, 2 ≤ u → u ≤ 20 → band W X C i (y+p-11+u)) :
      Land S level (64*t^2) i (R y p) := by
    intro x hx hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2,_,h3⟩ := Local.limits_right hu
    apply hs _ _ hi ⟨by omega, Local.right_unit hy.2 hr hm hu⟩
    rw [show ((y+p-11+u:ℕ):ℤ) = (y:ℤ)+p-11+u by omega]
    exact hh u (by omega) (by omega)
  have left (i : ℕ)
      (hh : ∀ u : ℤ, 2 ≤ u → u ≤ 20 → band W X C i ((y:ℤ)-p-11+u)) :
      Land S level (64*t^2) i (Lft y p) := by
    intro x hx hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2,_,h3⟩ := Local.limits_left hu
    apply hs _ _ hi ⟨by omega, Local.left_unit hy.2 hr hm hu⟩
    rw [show ((y-p-11+u:ℕ):ℤ) = (y:ℤ)-p-11+u by omega]
    exact hh u (by omega) (by omega)
  by_cases hz : level y = 0
  · simp only [ite_eq_left hz] at hstep ⊢
    exact ⟨right _ hstep.1, left _ hstep.2⟩
  · simp only [ite_eq_right hz] at hstep ⊢
    exact hstep.imp (And.imp (right _) (left _)) (And.imp (left _) (right _))

end Drift.Geom
