import Conjectures.Erdos.P114.M0698
import Conjectures.Erdos.P114.M0617
import Conjectures.Erdos.P114.M0289
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP.Certificates.DescentRadiusBand
theorem bound_labeled (b : DescentRadiusBand) {m : ℕ} (hm : 3≤m) (hm' : m≤17)
    (ξ : Fin m → ℂ) (hc : ∑ j, ξ j=0) (i : Fin m) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A))
    (lo : ℚ) (hlo : (lo:ℝ)*A ≤ ‖ξ i‖) (hhi : ‖ξ i‖ ≤ (b.upper:ℝ)*A)
    (hup : 0≤b.upper) (hb : 0≤b.share) (hb' : b.share<1) (hs : 0<b.remaining)
    (hnum : 1≤(m:ℚ)*(b.share/(1+((m-1:ℕ):ℚ)*b.share))*lo+(1-b.share)*b.remaining)
    (j : ℕ) (hj : j≤m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖≤(b.coefficient m j lo:ℝ)*A^j := by
  cases m with
  | zero => omega
  | succ t =>
    have hu := PeeledRoots.bounds_for_degree (t+1) (by omega) hm' ξ A hA hc hU j hj
    have halloc : 1≤((t:ℚ)+1)*(b.share/(1+(t:ℚ)*b.share))*lo+(1-b.share)*b.remaining := by
      simpa only [Nat.cast_succ,Nat.add_sub_cancel] using hnum
    have ht := peeled_translation_bound (by omega : 0<t) ξ hc i A hA hU
      (PeeledRoots.peeledRow t) (PeeledRoots.bounds_for_degree t (by omega) (by omega))
      lo b.upper b.share b.remaining hlo hhi hup hb hb' hs halloc j hj
    have hmarked := marked_root_coefficient_mean (by omega : 0<t) ξ i A hA
      (peeled_total_radius ξ A hA hc hU) lo b.upper hlo hhi j hj
    simp only [coefficient,Nat.add_sub_cancel,Rat.cast_min,min_mul_of_nonneg _ _ (pow_pos hA j).le]
    exact le_min (le_min hu ht) hmarked
end EHP.Certificates.DescentRadiusBand
end
end
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP.Certificates.DescentRadiusBand
private theorem root_fraction (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ)
    (lo : ℚ) (j : ℕ) (R A c : ℝ) (hlo : 0<(lo:ℝ)) (hs : 0<(b.scale:ℝ))
    (hA : (b.scale:ℝ)≤A) (hR : (lo:ℝ)*A≤R) (hc : 0≤c)
    (hnew : c≤(b.coefficient m j lo:ℝ)*A^j)
    (hprevious : j<old.size → c≤(descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ))
    :
    c/R^j ≤ (b.rootTerm n m old lo j:ℝ) := by
  have ha := hs.trans_le hA
  have hr := (mul_pos hlo ha).trans_le hR
  have hc' : 0≤(b.coefficient m j lo:ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (hc.trans hnew)) (mul_neg_of_neg_of_pos h (pow_pos ha j))
  have hfresh : c/R^j≤(b.coefficient m j lo:ℝ)/(lo:ℝ)^j := by
    calc
      _ ≤ ((b.coefficient m j lo:ℝ)*A^j)/R^j :=
        div_le_div_of_nonneg_right hnew (pow_pos hr j).le
      _ ≤ ((b.coefficient m j lo:ℝ)*A^j)/((lo:ℝ)*A)^j :=
        div_le_div_of_nonneg_left (mul_nonneg hc' (pow_pos ha _).le)
          (pow_pos (mul_pos hlo ha) j) (pow_le_pow_left₀ (mul_pos hlo ha).le hR j)
      _ = _ := by rw [mul_pow]; field_simp
  unfold rootTerm
  split_ifs with hjold
  · rw [Rat.cast_min]
    refine le_min (by push_cast; exact hfresh) ?_
    have hp := hprevious hjold
    have hd : (lo:ℝ)*(b.scale:ℝ) ≤ R :=
      (mul_le_mul_of_nonneg_left hA hlo.le).trans hR
    push_cast
    exact (div_le_div_of_nonneg_right hp (pow_pos hr j).le).trans
      (div_le_div_of_nonneg_left (hc.trans hp) (pow_pos (mul_pos hlo hs) j)
        (pow_le_pow_left₀ (mul_pos hlo hs).le hd j))
  · push_cast
    exact hfresh
theorem bound_scale (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ)
    (lo line sample gain : ℚ) (hl : 0<(line:ℝ)) (he : 0≤(sample:ℝ))
    (hs : 0<(b.scale:ℝ)) (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree=m) (z : ℂ) (hz : G.eval z=0) (A : ℝ) (ha : 0<A)
    (hlo : (lo:ℝ)*A≤‖z‖) (hhi : ‖z‖≤(b.upper:ℝ)*A)
    (hbudget : (913/500:ℝ)*(gain:ℝ)*A≤(line:ℝ)+(sample:ℝ)*‖z‖)
    (hnew : ∀ j, 0<j → j≤m → ‖G.coeff (m-j)‖≤(b.coefficient m j lo:ℝ)*A^j)
    (hprev : ∀ j, 0<j → j≤m → j<old.size →
      ‖G.coeff (m-j)‖≤(descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ))
    (hchoice : line+sample*b.upper*b.scale≤(913/500:ℚ)*gain*b.scale ∨
      (0<lo ∧ (∑ i ∈ range m, b.rootTerm n m old lo (m-i))<1)) :
    A≤(b.scale:ℝ) := by
  by_contra! hlarge
  rcases hchoice with hb | ⟨hpos,hr⟩
  · have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    have hdiff : 0<(913/500:ℝ)*(gain:ℝ)-(sample:ℝ)*(b.upper:ℝ) := by
      by_contra! hno
      linarith only [h,hl,mul_nonpos_of_nonpos_of_nonneg hno hs.le]
    have hup := mul_le_mul_of_nonneg_left hhi he
    linarith only [h,hbudget,hup,mul_pos (sub_pos.mpr hlarge) hdiff]
  · have hpos' := (Rat.cast_pos (K:=ℝ)).mpr hpos
    have hR := (mul_pos hpos' ha).trans_le hlo
    have hlower := root_normalized_coefficient_sum G hG m hd z (norm_pos_iff.mp hR) hz
    have hupper := Finset.sum_le_sum (s:=range m) (fun i hmem =>
      root_fraction b n m old lo (m-i) ‖z‖ A ‖G.coeff i‖ hpos' hs hlarge.le hlo
        (norm_nonneg _) (by
          have hi := mem_range.mp hmem
          simpa only [Nat.sub_sub_self hi.le] using hnew (m-i) (by omega) (by omega))
        (by
          intro hk
          have hi := mem_range.mp hmem
          simpa only [Nat.sub_sub_self hi.le] using hprev (m-i) (by omega) (by omega) hk))
    have hstrict := (Rat.cast_lt (K:=ℝ)).mpr hr
    push_cast at hstrict
    exact (not_lt_of_ge (hlower.trans hupper)) hstrict
end EHP.Certificates.DescentRadiusBand
end
end
