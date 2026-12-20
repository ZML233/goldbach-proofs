import Conjectures.Erdos.P114.M3741
import Conjectures.Erdos.P114.M0713
import Conjectures.Erdos.P114.M2583
noncomputable section
open Polynomial Metric Set
open scoped ENNReal
namespace EHP.Certificates
private theorem CircularArcCell.findWith (pairBound : ℚ → ℚ) (n : ℕ) {A L K gap a b : ℚ}
    (cs : List CircularArcCell) (hc : CircularArcCell.coversWith pairBound n A L K gap b a cs = true)
    {δ : ℝ} (ha : (a:ℝ)≤δ) (hb : δ≤(b:ℝ)) :
    ∃ (lo : ℚ) (c : CircularArcCell), c.validWith pairBound n A L K gap lo ∧ (lo:ℝ)≤δ ∧ δ≤(c.upper:ℝ) := by
  induction cs generalizing a with
  | nil => simp [CircularArcCell.coversWith] at hc
  | cons c cs ih =>
    simp only [CircularArcCell.coversWith,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    by_cases h : δ≤(c.upper:ℝ)
    · exact ⟨a,c,hc.1,ha,h⟩
    · rcases hc.2 with hlast | hrest
      · exact False.elim (h (hb.trans (Rat.cast_le.mpr hlast)))
      · exact ih hrest (le_of_not_ge h)
theorem CircularArcCell.lower_of_cover_with (pairBound : ℚ → ℚ) (n : ℕ) (hn : 0<n) {A L K gap a b : ℚ}
    (cs : List CircularArcCell) (hc : CircularArcCell.coversWith pairBound n A L K gap b a cs = true)
    (hL : 0≤(L:ℝ)) {δ : ℝ} (ha : (a:ℝ)≤δ) (hb : δ≤(b:ℝ)) (m : ℝ)
    (hfactor : ∀ C : ℚ, 0≤(C:ℝ) → (C:ℝ)^2+δ^2≤1 → 0≤(pairBound C:ℝ) ∧ (pairBound C:ℝ)≤m) :
    0<δ ∧ δ≤6/7 ∧ ∃ C r s : ℝ, 0≤C ∧ C^2+δ^2≤1 ∧ 0<r ∧ r<1 ∧
      0<s ∧ s≤1 ∧ 2-2*C≤4*r^2 ∧ 2*r^3≤s^3 ∧
      (gap:ℝ) ≤ (L:ℝ)*δ^(n:ℝ)⁻¹*m +
        (157/25)*(A:ℝ)*(circleCoefficient n:ℝ)^2*
        (max 0 ((circleCoefficient n:ℝ)*C-(K:ℝ)*s))^2 := by
  obtain ⟨lo,c,hc',hlo,hhi⟩ := CircularArcCell.findWith pairBound n cs hc ha hb
  obtain ⟨hl,_,hh,ht,htpow,hC,hcs,hr,hs1,hch,hcost⟩ := hc'
  have hδ := lt_of_lt_of_le (Rat.cast_pos.mpr hl : (0:ℝ)<lo) hlo
  have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
  have hcs' := (Rat.cast_le (K:=ℝ)).mpr hcs
  have hs1' := (Rat.cast_le (K:=ℝ)).mpr hs1
  have hch' := (Rat.cast_le (K:=ℝ)).mpr hch
  have hcost' := (Rat.cast_le (K:=ℝ)).mpr hcost
  push_cast at hh' hcs' hs1' hch'
  push_cast [Rat.cast_max] at hcost'
  have hgeo : (c.center:ℝ)^2+δ^2≤1 := by
    linarith only [hcs',pow_le_pow_left₀ hδ.le hhi 2]
  have hr' : 0<(c.radius:ℝ) := Rat.cast_pos.mpr hr
  refine ⟨hδ,hhi.trans hh',c.center,c.radius,(63/50)*(c.radius:ℝ),
    Rat.cast_nonneg.mpr hC,hgeo,hr',by linarith only [hs1'],by positivity,hs1',hch',?_,?_⟩
  · linarith only [pow_nonneg hr'.le 3]
  have hp : (c.root:ℝ)^n≤(lo:ℝ) := by exact_mod_cast htpow
  have hroot := Real.rpow_le_rpow (pow_nonneg (Rat.cast_nonneg.mpr ht : (0:ℝ)≤c.root) n)
    (hp.trans hlo) (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n))
  rw [Real.pow_rpow_inv_natCast (Rat.cast_nonneg.mpr ht) hn.ne'] at hroot
  obtain ⟨hpair₀,hpair⟩ := hfactor c.center (Rat.cast_nonneg.mpr hC) hgeo
  have hline := mul_le_mul (mul_le_mul_of_nonneg_left hroot hL) hpair hpair₀
    (mul_nonneg hL (Real.rpow_nonneg hδ.le _))
  exact hcost'.trans (add_le_add hline le_rfl)
theorem CircularArcCell.lower_of_cover (n : ℕ) (hn : 0<n) {A L K gap a b : ℚ}
    (cs : List CircularArcCell) (hc : CircularArcCell.covers n A L K gap b a cs = true)
    (hL : 0≤(L:ℝ)) {δ : ℝ} (ha : (a:ℝ)≤δ) (hb : δ≤(b:ℝ)) :
    0<δ ∧ δ≤6/7 ∧ ∃ C r s : ℝ, 0≤C ∧ C^2+δ^2≤1 ∧ 0<r ∧ r<1 ∧
      0<s ∧ s≤1 ∧ 2-2*C≤4*r^2 ∧ 2*r^3≤s^3 ∧
      (gap:ℝ) ≤ (L:ℝ)*δ^(n:ℝ)⁻¹*chordMeanFactor n δ +
        (157/25)*(A:ℝ)*(circleCoefficient n:ℝ)^2*
        (max 0 ((circleCoefficient n:ℝ)*C-(K:ℝ)*s))^2 := by
  apply CircularArcCell.lower_of_cover_with (fun C => 1+(C/n)^2) n hn cs hc hL ha hb
  intro C hC hgeo
  push_cast
  refine ⟨by positivity,?_⟩
  have hm := mul_le_mul_of_nonneg_left
    (show (C:ℝ)^2 ≤ 1-δ^2 by linarith only [hgeo]) (sq_nonneg (n:ℝ)⁻¹)
  dsimp only [chordMeanFactor]
  rw [div_eq_mul_inv,mul_pow]
  linarith only [hm]
end EHP.Certificates
namespace EHP
open Certificates
theorem not_maximizing_of_circular_arc_cost (n J : ℕ) (hn : 2≤n)
    {A L K gap : ℚ} (hk : (n=6 ∧ (K:ℝ)=27/100) ∨ (n=7 ∧ (K:ℝ)=9/25))
    (T : ℝ) (hT : 0<T) (hA : 0≤(A:ℝ)) (hL : 0≤(L:ℝ))
    (he : mobiusUniversalBound n/(2*Real.pi)-1≤T)
    (hw : (A:ℝ)*(circleCoefficient n:ℝ)^2≤selectedCircleWeight n J T)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+(gap:ℝ))
    (hline : CollinearLineBound n (L:ℝ))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (m : ℝ) (hm₀ : 0≤m) (hpair : PairMeanLowerAt n (diam (criticalValues p)) m)
    (harc : let δ := diam (criticalValues p)/2
            0<δ ∧ δ≤6/7 ∧ ∃ C r s : ℝ, 0≤C ∧ C^2+δ^2≤1 ∧ 0<r ∧ r<1 ∧
              0<s ∧ s≤1 ∧ 2-2*C≤4*r^2 ∧ 2*r^3≤s^3 ∧
              (gap:ℝ)≤(L:ℝ)*δ^(n:ℝ)⁻¹*m +
                (157/25)*(A:ℝ)*(circleCoefficient n:ℝ)^2*
                (max 0 ((circleCoefficient n:ℝ)*C-(K:ℝ)*s))^2) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=n → length q≤length p) := by
  intro hmax
  let δ := diam (criticalValues p)/2
  obtain ⟨hδ,hδ₁,C,r,s,hC,hCδ,hr,hr1,hs,hs1,hch,hcube,hcost⟩ :=
    harc
  have hv := critical_values_on_unit_circle_of_maximal n hn p hp hd hmax
  have hu (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖=1 := hv _ ⟨ζ,hζ,rfl⟩
  obtain ⟨u,hu₁,hproj⟩ := critical_circle_arc_projection p (by omega) hu δ rfl hδ hδ₁ C hC hCδ
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega)
    (fun ζ hζ => (hu ζ hζ).le)
  have hg (t : ℂ) (ht : t∈ball 0 1) := (hgp t ht).1
  obtain ⟨H,hH0,_,hHa,hHp⟩ := exists_exterior_jacobian_square_root p (by omega) g hg0 hga hg
  have hH (t : ℂ) (ht : t∈ball 0 1) := (hHp t ht).1
  have hamp := circular_arc_nth_coefficient_lower n K hk p hp hd hc hu u hu₁ C r s
    hr hr1 hs hs1 hch hcube hproj g H hg0 hga hg hH0 hHa hH
  rw [←circleCoefficient_cast] at hamp
  let y := ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖
  let v := max 0 ((circleCoefficient n:ℝ)*C-(K:ℝ)*s)
  have hlow : v≤y := max_le (norm_nonneg _) hamp
  have hpi : (157/25:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_d2]
  have hcoeff : (157/25)*(A:ℝ)*(circleCoefficient n:ℝ)^2*v^2 ≤
      2*Real.pi*selectedCircleWeight n J T*y^2 := by
    rw [mul_assoc (157/25:ℝ) (A:ℝ)]
    exact mul_le_mul (mul_le_mul hpi hw (mul_nonneg hA (sq_nonneg _)) Real.two_pi_pos.le)
      (pow_le_pow_left₀ (le_max_left _ _) hlow 2) (sq_nonneg _)
      (mul_nonneg Real.two_pi_pos.le (selectedCircleWeight_nonneg n J hT.le))
  have hlen : (length p).toReal ≤ 2*Real.pi*(1+T) := by
    have h := (div_le_iff₀ Real.two_pi_pos).mp
      (show mobiusUniversalBound n/(2*Real.pi) ≤ 1+T by linarith only [he])
    exact (universal_length_comparison n (by omega) p hp hd).1.trans (by linarith only [h])
  have hupp := collinear_selected_circle_mass_of_pair_bound n hn J L hL hline p hp hd hc hmax
    (by linarith only [hδ]) m hm₀ hpair g H hg0 hga hg hH0 hHa hH T hT hlen
  have hmod := ENNReal.toReal_mono (length_lt_top p (by omega)).ne
    (hmax (model n) (monic_X_pow_sub_C 1 (by omega : n≠0)) (natDegree_X_pow_sub_C (1:ℂ)))
  change (gap:ℝ)≤(L:ℝ)*δ^(n:ℝ)⁻¹*m +
    (157/25)*(A:ℝ)*(circleCoefficient n:ℝ)^2*v^2 at hcost
  change (length p).toReal+2*Real.pi*selectedCircleWeight n J T*y^2+
    (L:ℝ)*δ^(n:ℝ)⁻¹*m ≤ _ at hupp
  linarith only [hmod,hgap,hcost,hcoeff,hupp]
theorem not_maximizing_of_circular_arc_cover (n J : ℕ) (hn : 2≤n)
    {A L K gap a b : ℚ} (hk : (n=6 ∧ (K:ℝ)=27/100) ∨ (n=7 ∧ (K:ℝ)=9/25))
    (cs : List CircularArcCell) (hcover : CircularArcCell.covers n A L K gap b a cs = true)
    (T : ℝ) (hT : 0<T) (hA : 0≤(A:ℝ)) (hL : 0≤(L:ℝ))
    (he : mobiusUniversalBound n/(2*Real.pi)-1≤T)
    (hw : (A:ℝ)*(circleCoefficient n:ℝ)^2≤selectedCircleWeight n J T)
    (hgap : mobiusUniversalBound n < (length (model n)).toReal+(gap:ℝ))
    (hline : CollinearLineBound n (L:ℝ))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hlo : (a:ℝ)≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤(b:ℝ)) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=n → length q≤length p) := by
  let δ := diam (criticalValues p)/2
  have harc := CircularArcCell.lower_of_cover n (by omega) cs hcover hL hlo hhi
  have h₁ := one_le_chordMeanFactor n harc.1.le (harc.2.1.trans (by norm_num : (6:ℝ)/7 ≤ 1))
  exact not_maximizing_of_circular_arc_cost n J hn hk T hT hA hL he hw hgap hline p hp hd hc
    (chordMeanFactor n δ) (zero_le_one.trans h₁) (pairMeanLowerAt_first n _) harc
end EHP
