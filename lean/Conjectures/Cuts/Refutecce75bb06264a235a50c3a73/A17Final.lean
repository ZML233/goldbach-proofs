import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Event
import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Sums
import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Power
import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Wave
import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Cuts

section SourceJoin
open MeasureTheory Filter Finset
open scoped Classical
namespace V17
lemma band_event_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ∀ c : ℝ, 1/1000 ≤ (law K).real (bandEvent K ε c) := by
  filter_upwards [band_harmonics_eventually he he',band_parameters_eventually he he']
    with K harm hh
  obtain ⟨hd,⟨hl,hu⟩,hsl,hsu⟩ := harm
  intro c
  change 1/1000 ≤ (law K).real {y | y.2 ∈ twoBand K ε c}
  rw [twoBand_law]
  have hB : 0 < B K ε := by linarith [hh.2.2.1]
  exact le_trans (by norm_num : (1:ℝ)/1000 ≤ 1/64)
    (twoBand_prob hB hd ⟨by linarith only [hl],by linarith only [hu]⟩
      ⟨by linarith only [hsl],by linarith only [hsu]⟩ c)

lemma localGoal_join {G : ℂ → ℂ} {K : ℕ} {ε : ℝ}
    (p : ParamBounds K ε) (hd : ∀ S : Set (X K), MeasurableSet S →
      (law K).real (draw K ε ⁻¹' S) ≤ Real.exp K * (μ K).real S)
    (hb : cellScale K * (10 / R K ε + Real.sqrt (noiseRate K) + loss K ε * P K) ≤
      1/100000 * (1/1000) / 2)
    (hp : ∀ c, 1/1000 ≤ (law K).real (bandEvent K ε c))
    (hc : ∀ b, inZone K b → CountGoal G K ε b)
    (hn : ∀ j, inner K j → ∀ r ∈ grid (P K), central K ε r → NearGoal G K ε j r)
    (hw : ∀ j, inner K j → ∀ r ∈ grid (P K), central K ε r → WaveGoal G K ε j r) :
    LocalGoal G ε (1/2000) K := by
  refine ⟨p.M_pos,p.M_sq,p.h_ge,?_,p.scale,law_prob K,measurable_draw K ε,hd,?_⟩
  · rintro ⟨i,k⟩ hik
    simp only [pairs, mem_product,mem_range] at hik
    exact p.u_bounds i k hik.1 hik.2
  intro hf j hj
  have hcounts (r) (hr : r ∈ grid (P K)) : CountGoal G K ε (loc K j r) :=
    hc _ (p.geo_grid hj hr).2.1
  obtain ⟨good,hm,hsub,hp',hgood⟩ :=
    exists_good_window p hcounts (hn j hj) (hp _) hb
  refine ⟨good,hm,hp',?_⟩
  intro y hy
  obtain ⟨J,S,h1,hJ,hnear,hloss⟩ := hgood y hy
  let s := (hf (draw K ε y)).toFinset
  have hs : covers G K (draw K ε y) s := fun z => by simp [s]
  exact post_large p p.geo_lam.1 p.geo_lam.2 (fun _ hl => p.geo_pair hl)
    hs (hsub hy) S J h1 (fun r hr => hJ r hr s hs) hnear (hw j hj) hloss

set_option maxHeartbeats 1000000 in
lemma join_eventually {G : ℂ → ℂ} (hG : LG G) {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2)
    (hm : ∀ᶠ K in atTop, MidGoal K (ε/100))
    (hl : ∀ᶠ K in atTop, ∀ j r, central K ε r → LowGoal K ε j r)
    (hh : ∀ᶠ K in atTop, ∀ b, HighGoal K ε b)
    (hd : ∀ᶠ K in atTop, ∀ b, NoiseGoal K ε b)
    (hwhole : ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, ∀ b, inZone K b → WholeGoal G K ε C b)
    (hw : ∀ᶠ K in atTop, ∀ j, inner K j → ∀ r ∈ grid (P K), central K ε r → WaveGoal G K ε j r) :
    ∀ᶠ K in atTop, LocalGoal G ε (1/2000) K := by
  obtain ⟨C,hC,hf⟩ := hwhole
  filter_upwards [eventually_params he he', law_draw_le ε, cell_budget_eventually he he',
    band_event_eventually he he', countGoal_eventually hG ε C hC, hf,
    nearGoal_eventually hG he, sumGoal_eventually he he', mid_pureSum_eventually he he',
    hm, hl, hh, hd, hw] with K p hden hbudget hband hcount hfull hnear hsum h4 hmid hlo hhi hnoise hwave
  refine localGoal_join p hden hbudget hband (fun b hz => hcount b hz (hfull b hz)) ?_ hwave
  intro j hj r hr hcentral
  exact hnear j r (p.geo_grid hj hr).2.1 (hsum j r (hlo j r hcentral)
    (hhi _) (hnoise _) (h4 hmid _))
end V17
end SourceJoin

section SourceConclusion
open MeasureTheory Filter Finset
open scoped Classical
namespace V17

theorem localProof : LocalProof := by
  intro G hG ε he he'
  refine ⟨1 / 2000, by norm_num, ?_⟩
  exact join_eventually hG he he'
    (mid_eventually (by positivity) (by linarith))
    (lowGoal_eventually he he') (highGoal_eventually he) (noiseGoal_eventually he)
    (wholeGoal_eventually hG ε) (eventually_waveGoal G hG he he')

end V17
end SourceConclusion
