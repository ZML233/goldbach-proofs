import Conjectures.Erdos.P114.M0102
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff
noncomputable section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
theorem real_simple_root_sign_change (p : ℝ[X]) (r : ℝ)
    (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, r - ε < a ∧ a < r ∧ r < b ∧ b < r + ε ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot (p := p) (a := r)).mpr hr
  have hqr : q.eval r ≠ 0 := by
    have he : p.derivative.eval r = q.eval r := by
      rw [hq]
      simp
    rwa [he] at hd
  have hcont : ContinuousAt (fun x : ℝ => q.eval x * q.eval r) r :=
    q.continuous.continuousAt.mul continuousAt_const
  have hnear : ∀ᶠ x in 𝓝 r, 0 < q.eval x * q.eval r :=
    hcont.eventually (Ioi_mem_nhds (by nlinarith [sq_pos_of_ne_zero hqr]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let η := min δ ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ := by have := min_le_left δ ε; dsimp [η]; linarith
  have hηε : η < ε := by have := min_le_right δ ε; dsimp [η]; linarith
  have ha : 0 < q.eval (r - η) * q.eval r := hball (by
    rw [mem_ball, Real.dist_eq]
    have he : r - η - r = -η := by ring
    simpa only [he, abs_neg, abs_of_pos hη] using hηδ)
  have hb : 0 < q.eval (r + η) * q.eval r := hball (by
    simpa only [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη] using hηδ)
  have hab : 0 < q.eval (r - η) * q.eval (r + η) := by
    rcases lt_or_gt_of_ne hqr with hs | hs
    · have ha' : q.eval (r - η) < 0 := by nlinarith
      have hb' : q.eval (r + η) < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg ha' hb'
    · have ha' : 0 < q.eval (r - η) := by nlinarith
      have hb' : 0 < q.eval (r + η) := by nlinarith
      exact mul_pos ha' hb'
  refine ⟨r - η, r + η, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have he : p.eval (r - η) * p.eval (r + η) =
      -(η ^ 2 * (q.eval (r - η) * q.eval (r + η))) := by
    rw [hq]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [he]
  exact neg_neg_of_pos (mul_pos (sq_pos_of_pos hη) hab)
theorem eventually_exists_real_root_near
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (r : ℝ) (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (U : Set ℝ) (hU : U ∈ 𝓝 r) :
    ∀ᶠ k in atTop, (P k) ≠ 0 ∧ ∃ x ∈ U, (P k).eval x = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨a, b, ha, har, hrb, hb', hsign⟩ := real_simple_root_sign_change p r hr hd ε hε
  have hab : a ≤ b := le_of_lt (har.trans hrb)
  have hca := tendsto_real_eval_of_coeff_tendsto P p d hP hp hc (fun _ => a) a tendsto_const_nhds
  have hcb := tendsto_real_eval_of_coeff_tendsto P p d hP hp hc (fun _ => b) b tendsto_const_nhds
  have hneg : ∀ᶠ k in atTop, (P k).eval a * (P k).eval b < 0 :=
    (hca.mul hcb).eventually (Iio_mem_nhds hsign)
  filter_upwards [hneg] with k hk
  have hpk : P k ≠ 0 := by intro he; simp [he] at hk
  have hx : ∃ x ∈ Icc a b, (P k).eval x = 0 := by
    rcases mul_neg_iff.mp hk with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
    · exact intermediate_value_Icc' hab (P k).continuous.continuousOn ⟨hright.le, hleft.le⟩
    · exact intermediate_value_Icc hab (P k).continuous.continuousOn ⟨hleft.le, hright.le⟩
  obtain ⟨x, hx, hz⟩ := hx
  refine ⟨hpk, x, hb ?_, hz⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]
theorem eventually_real_root_count_in_open_le
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (S : Finset ℝ) (hs : ∀ r ∈ S, p.eval r = 0 ∧ p.derivative.eval r ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hSU : (S : Set ℝ) ⊆ U) :
    ∀ᶠ k in atTop, S.card ≤ ((P k).roots.toFinset.filter (fun x => x ∈ U)).card := by
  classical
  rcases S.eq_empty_or_nonempty with he | ⟨r₀, hr₀⟩
  · simp only [he, Finset.card_empty]
    exact Eventually.of_forall (fun _ => Nat.zero_le _)
  obtain ⟨V, hV, hdis⟩ := (Finset.finite_toSet S).t2_separation
  have H : ∀ᶠ k in atTop, ∀ r ∈ S, (P k) ≠ 0 ∧
      ∃ x ∈ V r ∩ U, (P k).eval x = 0 := by
    apply (eventually_all_finset S).mpr
    intro r hr
    apply eventually_exists_real_root_near P p d hP hp hc r (hs r hr).1 (hs r hr).2
    exact inter_mem ((hV r).2.mem_nhds (hV r).1) (hU.mem_nhds (hSU hr))
  filter_upwards [H] with k hk
  have hpk := (hk r₀ hr₀).1
  choose f hf hz using (fun r : S => (hk r r.property).2)
  let T := (P k).roots.toFinset.filter (fun x => x ∈ U)
  let g : S → T := fun r => ⟨f r, Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_roots hpk).mpr (hz r)), (hf r).2⟩⟩
  have hgi : Function.Injective g := by
    intro r s he
    apply Subtype.ext
    by_contra hne
    have hfs : f r = f s := congrArg Subtype.val he
    have hd := hdis r.property s.property hne
    exact Set.disjoint_left.mp hd (hf r).1 (by rw [hfs]; exact (hf s).1)
  have Hcard := Fintype.card_le_of_injective g hgi
  simpa only [Fintype.card_coe] using Hcard
end EHP
