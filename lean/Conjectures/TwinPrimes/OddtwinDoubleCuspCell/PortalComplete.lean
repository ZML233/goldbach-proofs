import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.LongLift
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalMean
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalCover
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram09

/-! The longer Gram estimate is only needed where the former right loss
exceeds the dispersion margin. This implication keeps it as a visible input. -/
open scoped Classical Polynomial
open Polynomial Finset Filter
open FruitG1.Dispersion FruitG1.Average FruitG1.Collapse
open Conjectures.Goldbach.DswProp26Analytic
noncomputable section
namespace FruitG1.Long
variable {F : Type} [Field F] [Fintype F] {ψ : AddChar F ℂ} {a b l e r : ℝ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9100 in
def Input (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ (ψ : AddChar F ℂ), ψ ≠ 1 → ∀ η : ℝ, 0 < η →
    ∀ᶠ n : ℕ in atTop, LeftGain.LeftBound ψ n (η*n)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9100 in
theorem amplitude_of_left (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (hh : Input F)
    (hg : b < l) (ht : e ≤ 19/40) (hr : 1-a-l < r)
    (hw : 3 < 2*a+5*l) : AmplitudeBound ψ r a b l e := by
  let η := min (min (1/10000000) ((l-b)/40000))
    (min ((r-(1-a-l))/10002) ((2*a+5*l-3)/10002))
  have hη : 0 < η := by
    unfold η
    simp only [lt_min_iff]
    exact ⟨⟨by norm_num,by linarith⟩,by linarith,by linarith⟩
  have hmins : η ≤ min (min (1/10000000) ((l-b)/40000))
      (min ((r-(1-a-l))/10002) ((2*a+5*l-3)/10002)) := le_rfl
  simp only [le_min_iff] at hmins
  obtain ⟨⟨he,hg'⟩,hr',hw'⟩ := hmins
  refine ⟨η,hη,?_⟩
  filter_upwards [Cusp.estimates ho hψ η hη,eventually_budget F hη,hh ψ hψ η hη]
    with n hest hd hlong
  intro u v hu hu' hv z Y H c W T h s
  obtain ⟨B,bud⟩ := hd
  obtain ⟨hv,hv'⟩ := hv
  have hg₀ : u+40000*η ≤ v := by linarith only [hu',hv,hg']
  have hl₀ : 1-u-v+10001*η ≤ r := by linarith only [hu,hv,hr']
  have hw₀ : 3+10000*η ≤ 2*u+5*v := by linarith only [hu,hv,hw']
  rcases le_total (5*u*n+7*(z:ℝ)+10000*(η*n)) ((n:ℝ)+7*v*n) with hcross|htop
  · exact Wide.amplitude_small hψ s
      (Wide.window_of_cell s bud.unit he hg₀ (hv'.le.trans ht) hl₀ hw₀ hcross)
      bud hest.1 hest.2
  exact Long.amplitude_small hψ s
    (Long.of_cell s bud.unit he hg₀ (hv'.le.trans ht) hl₀ hw₀ htop)
    bud hlong hest.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9100 in
theorem far_of_left (h₂ : (2:F)≠0) (ho : Odd (Fintype.card F)) (hh : Input F) : Cartier.Far F := by
  intro l e a b c d ha hab hs hle he hw hc hd
  let r := 1-(a+l)/2-b
  have hr : 0 < r := by unfold r; linarith
  have hrg : 1-a-l < r := by unfold r; linarith
  have hbl : b < l := by linarith
  obtain ⟨ψ,hψ⟩ := exists_nontrivial_addChar (F := F) (ringChar F)
  have hA := amplitude_of_left ho hψ hh hbl he hrg (by linarith only [hw])
  have hR := mean_ready hψ (by linarith) he (wave_ready hr (by linarith) hrg hA)

  exact PortalMean.rectangle F h₂ ha hab hbl.le hle he hr
    (by unfold r;linarith) (by unfold r;linarith) hc hd hR

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9100 in
theorem complete : Cartier.Goal := by
  intro F _ _ h₂
  have hne : ringChar F ≠ 2 := by
    intro h
    exact h₂ (by simpa [h] using CharP.cast_eq_zero F (ringChar F))
  have ho : Odd (Fintype.card F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hne)
  have hp : 0 < (ringChar F:ℝ) := by exact_mod_cast (CharP.char_is_prime F (ringChar F)).pos
  have hclose : Cartier.Close F (ringChar F) := by
    intro l e a b c d ha hal _ _ he hb hm _ _
    exact Cartier.close F ho (by linarith) hal hb he hm c d
  have hh : Input F := fun _ hψ _ hη => LeftGain.left_bound hψ hη
  intro a b l e c d ha hl hab hle hb he hm hc hd
  exact Cartier.cover hp (far_of_left h₂ ho hh) hclose ha hl hab hle hb he hm hc hd

end FruitG1.Long
end
