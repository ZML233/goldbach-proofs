import Conjectures.Goldbach.RoughRealPrimeExcessInVariableRowIntervals.Sift

noncomputable section
open Finset Filter
open scoped Classical
namespace PEx

private lemma calc_upper {L x s c K ε δ y b w t : ℝ} (hL:0 < L) (hx:0<x)
    (hc:0<c) (hs:c ≤ s) (hd:0<δ) (hk:2*δ*(K+1)=ε) (hb:L*b/x≤K)
    (hy:y ≤ w+t) (ht:L*t ≤ c*(δ*x/L)) (hw:L/s*w ≤ (4+δ+δ)*b + δ*x/L) :
    y - 4*s*b/L ≤ ε * (s*x/L^2) := by
  have hs' := hc.trans_le hs
  have hb' : b ≤ K*x/L := by
    apply (le_div_iff₀ hL).2
    rw [mul_comm b]
    exact (div_le_iff₀ hx).mp hb
  have ht' : L/s*t ≤ δ*x/L := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hs',mul_comm (δ*x/L)]
    exact ht.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  have hmain : L/s*y ≤ 4*b+ε*x/L := by
    calc
      _ ≤ L/s*(w+t) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ ≤ (4+δ+δ)*b + δ*x/L + δ*x/L := by rw [mul_add]; exact add_le_add hw ht'
      _ = 4*b + 2*δ*b + 2*δ*x/L := by ring
      _ ≤ 4*b + 2*δ*(K*x/L) + 2*δ*x/L := add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hb' (by positivity)) _) _
      _ = _ := by rw [←hk];ring
  rw [sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ (show 0 < L/s by positivity)
  exact hmain.trans_eq (by field_simp;ring)

def B (N:ℕ) (l h:ℕ→ℕ) (d:ℕ) : ℝ := ((I N l h d).card:ℝ)
def Y (N:ℕ) (l h:ℕ→ℕ) (d:ℕ) : ℝ :=
  (((I N l h d).filter (fun q => (N-d*q).Prime)).card:ℝ)

theorem upper {a ε K:ℝ} (ha:0<a) (ha':a<1/4) (he:0<ε) (hK:0<K) :
    ∀ᶠ N:ℕ in atTop, 4≤N → Even N → ∀ z:ℝ, (N:ℝ)^a ≤ z →
    Real.log N*(∑ d ∈ D N z, ((Q N d).card:ℝ))/(N:ℝ) ≤ K →
    ∀ l h:ℕ → ℕ, (∑ d ∈ D N z, max 0 (Y N l h d - 4*RR.S N*B N l h d/Real.log N)) ≤
      ε * (RR.S N * (N:ℝ)/Real.log N^2) := by
  let δ := ε/(2*(K+1))
  have hd : 0<δ := by unfold δ; positivity
  let g := 1/(4+δ)
  have hg : 0<g := by unfold g; positivity
  have hg' : g<1/4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨c,hc,hc'⟩ := RR.series_min
  obtain ⟨M,hM⟩ := RR.ends hc hd
  obtain ⟨P,hP⟩ := sift ha ha' hg hg' hd
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop P] with N hN hp
  intro hn heven z hz hb l h
  have hs := hc.trans_le (hc' N)
  have hx : 0<(N:ℝ) := by positivity
  have hl : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  let F := (D N z).filter fun d => 4*RR.S N*B N l h d/Real.log N < Y N l h d
  have hf : F ⊆ D N z := filter_subset _ _
  have hne : ∀ d∈F, (Q N d).Nonempty := by
    intro d hfd
    have hv := (mem_filter.mp hfd).2
    by_contra hq
    simp [B,Y,I,not_nonempty_iff_eq_empty.mp hq] at hv
  have hw := hP N hp hn heven z hz l h F hf hne
  rw [show 1/g = 4+δ by unfold g;rw [one_div,one_div,inv_inv]] at hw
  have hy : (∑ d∈F,Y N l h d) ≤ (∑ d∈F,∑ q∈core N l h d,RR.H g N (N-d*q)) +
      ∑ d∈F,((edge N l h d).card:ℝ) := by
    rw [←sum_add_distrib]
    exact sum_le_sum fun d _ => hits hn heven hg hg' (hM N hN).1
  have ht := (mul_le_mul_of_nonneg_left (end_le (l:=l) (h:=h) hf) hl.le).trans
    ((hM N hN).2 (range N) fun _ h => mem_range.mp h)
  have hb' : Real.log N*(∑ d∈F,B N l h d)/(N:ℝ) ≤ K := by
    apply le_trans _ hb
    apply div_le_div_of_nonneg_right _ hx.le
    apply mul_le_mul_of_nonneg_left _ hl.le
    refine le_trans (b := ∑ d∈F, ((Q N d).card:ℝ)) (sum_le_sum fun d _ => ?_) ?_
    · exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    · exact sum_le_sum_of_subset_of_nonneg hf (by intros; positivity)
  have step := calc_upper hl hx hc (hc' N) hd (show 2*δ*(K+1)=ε by unfold δ;field_simp)
    hb' hy ht hw
  convert step using 1
  rw [mul_sum,Finset.sum_div,←sum_sub_distrib]
  unfold F
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  split
  next hh => exact max_eq_right (sub_nonneg.mpr hh.le)
  next hh => exact max_eq_left (sub_nonpos.mpr (le_of_not_gt hh))
