import Mathlib.Data.Finset.Sort
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor048
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor005
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor034

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.GoodBandSelectionGraph =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionGraph with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph

open Finset Filter Real
open scoped Topology
noncomputable section

def selectedGraph (X L W : ℝ) (h l : ℕ) (b : ℤ) (s : Finset ℕ) : Data where
  X := X
  L := L
  W := W
  J := s.card
  h := h
  l := l
  b := b
  bands i := centeredPrimeBand L W 1 (s.orderEmbOfFin rfl i)
  Q := paddingPrimes L 100 1

private theorem edge_lower {W L : ℝ} (hw : 0 ≤ W) (hL : 0 < L) (i : ℕ) :
    L^(199/200 : ℝ) ≤ primeBandEdge L W i := by
  rw [rpow_def_of_pos hL,primeBandEdge,exp_le_exp]
  linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hw) (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]

set_option maxRecDepth 4096 in
theorem selectedGraph_admissible (hθ : ModFiveThetaInput) {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, 25 ≤ bandCount L W ∧
      ∀ (A X : ℝ) (h l : ℕ) (b : ℤ) (s : Finset ℕ), exp (L^A) ≤ X →
      1 ≤ h → (h:ℝ) ≤ L^(1/100 : ℝ) → 1 ≤ l → (l:ℝ) ≤ L^(1/100 : ℝ) →
      s ⊆ range (bandCount L W) → s.card = bandCount L W / 2 →
      (selectedGraph X L W h l b s).Admissible A := by
  have hw : 0 < W := by linarith only [hW]
  have ht := (tendsto_log_atTop.atTop_div_const (show 0 < 1200*W by positivity)).eventually_ge_atTop 25
  have hlarge := (isLittleO_log_rpow_atTop (r:=199/200) (by norm_num)).bound
    (show (0:ℝ)<1/200 by norm_num)
  filter_upwards [ht,centeredPrimeBand_mass hθ hW,hlarge,eventually_gt_atTop (1:ℝ)]
    with L ht hmass hlarge hL
  have hm : 25 ≤ bandCount L W := Nat.le_floor ht
  refine ⟨hm,?_⟩
  intro A X h l b s hX hh hh' hl hl' hS hcard
  let I := s.orderEmbOfFin (k:=s.card) rfl
  let G := selectedGraph X L W h l b s
  have hLp := zero_lt_one.trans hL
  have hsm : L^(1/100 : ℝ) ≤ L := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL.le (show (1/100:ℝ) ≤ 1 by norm_num)
  have hidx (i : Fin s.card) := mem_range.mp (hS (s.orderEmbOfFin_mem rfl i))
  have hfloor : (s.card:ℝ) ≤ log L/(1200*W) := by
    apply le_trans (Nat.cast_le.mpr (hcard ▸ Nat.div_le_self _ _))
    exact Nat.floor_le (div_nonneg (log_nonneg hL.le) (by positivity))
  have hY (i : Fin s.card) (p : ℕ) (hp : p ∈ G.bands i) :
      p.Prime ∧ p % 5=1 ∧ L^(199/200 : ℝ) ≤ log p ∧ log p ≤ primeBandEdge L W (I i+1) ∧ log p ≤ L := by
    obtain ⟨hp',hm,hlo,hhi,_⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp hp'
    exact ⟨hpp,hm,(edge_lower hw.le hLp _).trans hlo,hhi.le,
      (log_le_iff_le_exp (by exact_mod_cast hpp.pos)).mpr hpe⟩
  have hq (p : ℕ) (hp : p ∈ G.Q ∪ G.P) : p.Prime ∧ L < (p:ℝ) := by
    rcases mem_union.mp hp with hq | hp
    · obtain ⟨hr,hg,_,_⟩ := mem_filter.mp hq
      have hpow : L ≤ L^(100:ℕ) := by
        simpa only [pow_one] using pow_le_pow_right₀ hL.le (show 1 ≤ (100:ℕ) by decide)
      exact ⟨(mem_primesTo.mp hr).1,hpow.trans_lt hg⟩
    · obtain ⟨i,_,hpi⟩ := mem_biUnion.mp hp
      have hi := hY i p hpi
      have hv := rpow_pos_of_pos hLp (199/200:ℝ)
      simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL.le),abs_of_pos hv] at hlarge
      exact ⟨hi.1,(log_lt_log_iff hLp (by exact_mod_cast hi.1.pos)).mp
        (by linarith only [hlarge,hi.2.2.1,hv])⟩
  refine ⟨hL.le,hX,hh,hh',hl,(hl'.trans hsm).trans (by change L ≤ exp L; linarith only [add_one_le_exp L]),?_,?_,?_,
    ?_,hfloor,?_,fun i => primeBandEdge L W (I i+1),?_,hY⟩
  · change paddingPrimes L 100 1 = _
    apply filter_congr
    intro p hp
    simp [selectedGraph,(Nat.prime_of_mem_primesLE hp).not_dvd_one]
  · intro p hp
    obtain ⟨hpp,hpl⟩ := hq p hp
    apply hpp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hpp.dvd_mul.mp hd with hlp | hhp
    · exact (not_le_of_gt (hl'.trans_lt (hsm.trans_lt hpl))) (by exact_mod_cast Nat.le_of_dvd hl hlp)
    · exact (not_le_of_gt (hh'.trans_lt (hsm.trans_lt hpl))) (by exact_mod_cast Nat.le_of_dvd hh hhp)
  · intro i j hij
    have hn : I i ≠ I j := I.injective.ne hij
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact centeredPrimeBand_disjoint hw.le _ hh
    · exact (centeredPrimeBand_disjoint hw.le _ hh).symm
  · change 1 ≤ s.card
    omega
  · intro i
    exact hmass _ (hidx i)
  · change (∑ i, (fun j : s => primeBandEdge L W (j.val+1)) (s.orderIsoOfFin rfl i)) < _
    have he := (s.orderIsoOfFin (k:=s.card) rfl).toEquiv.sum_comp (fun j : s => primeBandEdge L W (j.val+1))
    exact he.trans_lt ((sum_coe_sort s (fun j : ℕ => primeBandEdge L W (j+1))).trans_lt
      (selected_primeBandEdge_sum hL.le hW s hS))

end
end AllScalesEPSElliott.Stage2Graph

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.TiltedEffectiveMassSupply =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassSupply with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph

open Filter Finset Real
open scoped Topology

noncomputable section

private theorem selected_prod (s : Finset ℕ) (F : ℕ → ℝ) :
    (∏ i : Fin s.card, F (s.orderEmbOfFin rfl i)) = ∏ i ∈ s, F i :=
  ((s.orderIsoOfFin rfl).toEquiv.prod_comp (fun j : s => F j.val)).trans (prod_coe_sort s F)

theorem exists_selected_graph_mass (hθ : ModFiveThetaInput) {W : ℝ} (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (A X : ℝ) (h l : ℕ) (b : ℤ) (f g : ℕ → ℂ),
      1 ≤ A → exp (L^A) ≤ X → 1 ≤ h → (h:ℝ) ≤ L^(1/100 : ℝ) →
      1 ≤ l → (l:ℝ) ≤ L^(1/100 : ℝ) →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      let lam := 1/(200000*W)
      max (amplitudeDefect f X) (amplitudeDefect g X) ≤ lam*log L →
      ∃ s ⊆ range (bandCount L W), s.card = ⌊log L/(2400*W)⌋₊ ∧
        let G := selectedGraph X L W h l b s
        G.Admissible A ∧ 0 < L^(-11*lam)*(G.S*G.V)/2 ∧
          L^(-11*lam)*(G.S*G.V)/2 ≤ G.fullDivisibilityMass f g := by
  filter_upwards [selectedGraph_admissible hθ hW,Data.fullDivisibilityMass_retained hθ,
    centeredPrimeBand_mass hθ hW,eventually_ge_atTop (1:ℝ)] with L hgraph hret hmass hL
  intro A X h l b f g hA hX hh hh' hl hl' hf hg lam hsmall
  have heX : exp L ≤ X := (exp_le_exp.mpr (by simpa using rpow_le_rpow_of_exponent_le hL hA)).trans hX
  obtain ⟨_,s,hs,hcard,hgood⟩ := actual_good_band_selection hW hgraph.1 heX f g hf hg hsmall
  let G := selectedGraph X L W h l b s
  let P := centeredPrimeBand L W 1
  let r := fun p => ‖f p * g p‖
  have ha : G.Admissible A := hgraph.2 A X h l b s hX hh hh' hl hl' hs hcard
  refine ⟨s,hs,hcard.trans (selected_band_count L W),ha,?_⟩
  have hps (i : ℕ) : P i ⊆ primesTo X := by
    intro p hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp (mem_filter.mp hp).1
    exact mem_primesTo.mpr ⟨hpp,hpe.trans heX⟩
  have hqs : G.Q ⊆ primesTo X := by
    intro p hp
    obtain ⟨hpp,hpe⟩ := mem_primesTo.mp (mem_filter.mp hp).1
    exact mem_primesTo.mpr ⟨hpp,hpe.trans heX⟩
  have hpos (p : ℕ) (hp : p ∈ primesTo X) := (mem_primesTo.mp hp).1.pos
  have hr₁ (p : ℕ) (hp : p ∈ primesTo X) : ‖f p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hf.2.1 p (hpos _ hp)⟩
  have hr₂ (p : ℕ) (hp : p ∈ primesTo X) : ‖g p‖ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,hg.2.1 p (hpos _ hp)⟩
  have hρ (p : ℕ) (hp : p ∈ primesTo X) : r p ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨norm_nonneg _,?_⟩
    rw [show r p = ‖f p‖*‖g p‖ from norm_mul ..]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr₂ _ hp).2).trans (hr₁ _ hp).2
  have hd : (s : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact centeredPrimeBand_disjoint (by linarith only [hW]) _ hh
    · exact (centeredPrimeBand_disjoint (by linarith only [hW]) _ hh).symm
  have hbound (t : Finset ℕ) (B : ℕ → Finset ℕ) (ht : ∀ i ∈ t, B i ⊆ primesTo X)
      (hd : (t : Set ℕ).PairwiseDisjoint B) :
      ∑ i ∈ t, bandDefect (B i) r ≤ 2*lam*log L := by
    have H := sum_bandDefect_le t B _ ht hd _ _ hr₁ hr₂
    change _ ≤ amplitudeDefect f X + amplitudeDefect g X at H
    apply le_trans _ (show amplitudeDefect f X + amplitudeDefect g X ≤ 2*lam*log L by
      linarith only [(max_le_iff.mp hsmall).1,(max_le_iff.mp hsmall).2])
    simpa only [r,norm_mul] using H
  have hS := hbound s P (fun i _ => hps i) hd
  have hQ : bandDefect G.Q r ≤ 2*lam*log L := by
    simpa only [sum_singleton] using hbound {0} (fun _ => G.Q) (fun _ _ => hqs)
      (by simp : ((({0}:Finset ℕ):Set ℕ)).PairwiseDisjoint (fun _ => G.Q))
  have hw : 0 < W := by linarith only [hW]
  have hratio := effective_product_lower s P G.Q r hW hL (show 0 ≤ lam by dsimp [lam]; positivity)
    (fun i hi => (hmass _ (mem_range.mp (hs hi))).1)
    (fun i hi => ⟨sum_nonneg (fun p hp =>
      div_nonneg (sub_nonneg.mpr (hρ p (hps i hp)).2) (Nat.cast_nonneg p)), hgood i hi⟩)
    (fun p hp => hpos p (hqs hp)) (fun p hp => hρ p (hqs hp)) hS hQ
  have hV : G.V = ∏ i ∈ s, primeMass (P i) := selected_prod s (fun i => primeMass (P i))
  have hVe : (∏ i, effectiveBandMass (G.bands i) r) = ∏ i ∈ s, effectiveBandMass (P i) r :=
    selected_prod s (fun i => effectiveBandMass (P i) r)
  have hret' := hret G rfl ha f g hf hg
  change effectivePaddingMass G.Q r * _ / 2 ≤ G.fullDivisibilityMass f g at hret'
  rw [hVe] at hret'
  change 0 < L^(-11*lam)*(paddingMass G.Q*G.V)/2 ∧
    L^(-11*lam)*(paddingMass G.Q*G.V)/2 ≤ G.fullDivisibilityMass f g
  rw [hV]
  exact ⟨div_pos hratio.1 (by norm_num), (div_le_div_of_nonneg_right hratio.2 (by norm_num)).trans hret'⟩

end
end AllScalesEPSElliott.Stage2Graph
