import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Iso
import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Shift
import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Symmetry

noncomputable section
open Finset MeasureTheory HingeSpace Filter
open scoped Classical ENNReal Topology
namespace QMark

lemma bzero {d t : ℝ} (hd : 0 < d) (ht : d ≤ t) : b d t = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul ht (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg _) (hd.le.trans ht)

def segment (f : ℝ → ℝ) (d : ℝ) (k : ℕ) (q : ℝ × (Fin k → ℝ)) : ℝ :=
  ((k+2 : ℕ) : ℝ) * marked f d (k+1) 0 (Fin.cons q.1 q.2)

lemma segMeas {f : ℝ → ℝ} (hf : ContinuousOn f D) (d : ℝ) (k : ℕ) :
    Measurable (segment f d k) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have he : Measurable (fun q : ℝ × (Fin k → ℝ) => (Fin.cons q.1 q.2 : Fin (k+1) → ℝ)) := by
    have hc : (fun q : ℝ × (Fin k → ℝ) => (Fin.cons q.1 q.2 : Fin (k+1) → ℝ)) = e.symm := by
      funext q
      exact (Fin.insertNth_zero' q.1 q.2).symm
    rw [hc]
    exact e.symm.measurable
  exact measurable_const.mul ((mkMeas hf _ _ _).comp he)

lemma segOff {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∉ Set.Ioc 0 d) (y : Fin k → ℝ) : segment f d k (t,y) = 0 := by
  simp only [segment, marked, mass,consUp, Fin.cons_zero]
  split_ifs with hp
  · have ht0 := hp 0
    rw [Fin.cons_zero] at ht0
    rw [bzero hd (le_of_not_gt (fun h => ht ⟨ht0,h.le⟩))]
    simp
  · simp

lemma segOn {f : ℝ → ℝ} (hf : ContinuousOn f D) (d : ℝ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (y : Fin k → ℝ) :
    segment f d k (t,y) = (b d t / t) * Sq (delta f t) (1-t) k y := by
  let x := up k (1-t) y
  have hx : (∀ i, 0 < (Fin.cons t x : Fin (k+2) → ℝ) i) ↔ ∀ i, 0 < x i := by
    simp [Fin.forall_fin_succ,ht]
  simp only [segment, marked, mass,consUp,Fin.cons_zero,Sq]
  rw [if_congr hx rfl rfl]
  split_ifs with hp
  · rw [diffU hf _ x hp ht (totalUp _ y), Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Nat.factorial_succ (k+1),Nat.cast_mul]
    have hn : ((k+2:ℕ) : ℝ) ≠ 0 := by positivity
    unfold x
    field_simp
  · simp

lemma isoSq {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 u)) :
    (∀ k, Integrable (Sq f u k)) ∧
    HasSum (fun k => ∫ y, Sq f u k y) (∫ v in Set.Icc 0 u, (f v)^2) := by
  simpa only [Sq, sq] using isometry hu hf hf

def part (f : ℝ → ℝ) (d : ℝ) (k : ℕ) (t : ℝ) :=
  ∫⁻ y, ENNReal.ofReal (segment f d k (t,y))

lemma partSum {f : ℝ → ℝ} (hf : ContinuousOn f D) {d : ℝ} (hd1 : d ≤ 1/25)
    (t : ℝ) (ht : t ∈ Set.Ioc 0 d) :
    ∑' k, part f d k t = ENNReal.ofReal (R f d t) := by
  have hu : 0 < 1-t := by linarith [ht.2]
  obtain ⟨hi,hs⟩ := isoSq hu (cdelta hf ht.1.le)
  have hex : (∫ v in Set.Icc 0 (1-t), (delta f t v)^2) = K f t := by
    unfold K delta
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  rw [hex] at hs
  have hsum := hs.mul_left (b d t / t)
  rw [show (b d t / t) * K f t = R f d t by unfold R; ring] at hsum
  have hn (k : ℕ) (y : Fin k → ℝ) : 0 ≤ (b d t / t) * Sq (delta f t) (1-t) k y :=
    mul_nonneg (div_nonneg (le_max_right _ _) ht.1.le) (massNN (fun _ => sq_nonneg _) y)
  have eq (k : ℕ) : part f d k t =
      ENNReal.ofReal ((b d t / t) * ∫ y, Sq (delta f t) (1-t) k y) := by
    unfold part
    simp_rw [segOn hf d k ht.1]
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((hi k).const_mul _) (Eventually.of_forall (hn k))]
  simp_rw [eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ hsum.summable, hsum.tsum_eq]
  intro k
  rw [← integral_const_mul]
  exact integral_nonneg (hn _)

end QMark
