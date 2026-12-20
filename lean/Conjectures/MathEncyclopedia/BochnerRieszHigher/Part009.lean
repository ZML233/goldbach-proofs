import Mathlib
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section WrapFile1084
open Set Filter
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_of_local {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i _ ↦ (hg i).contDiffAt)
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_of_local_on {K : Set E} (hK : IsClosed K)
    (q : ℕ) (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ q g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ q g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i hi ↦
      (hg i).contDiffAt ((hU i).mem_nhds (hρ i hi)))
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1084

noncomputable section WrapFile1087
open Set Filter Metric
open scoped Topology ContDiff Manifold
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_compact_one_on_compact {C : Set E} (hC : IsCompact C) :
    ∃ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀x, 0 ≤ ρ x) ∧ ∀x ∈ C, ρ x = 1 := by
  obtain ⟨R,hR,hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball,dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨ρ,hρ1,hρ0,hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,E)) hC.isClosed hsub (n := (⊤ : ℕ∞))
  refine ⟨ρ,?_,?_,fun x ↦ (hρ x).1,fun x hx ↦ hρ1.self_of_nhdsSet x hx⟩
  · exact contMDiff_iff_contDiff.mp ρ.contMDiff
  · exact HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hρ0

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1087

noncomputable section WrapFile1568
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_of_boundary_and_interior_bound
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} {f : X → Y} {height : X → ℝ}
    {a b κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hheight_nonneg : ∀ x ∈ K, 0 ≤ height x)
    (hbound : ∀ x ∈ K, ‖f x‖ ≤ V)
    (hboundary : ∀ x ∈ K, ∀ y ∈ K,
      ‖f x - f y‖ ≤ A * (height x + dist x y) ^ a + C * dist x y ^ a)
    (hinterior : ∀ x ∈ K, ∀ y ∈ K, 0 < height x →
      dist x y ≤ κ * height x / 2 →
      ‖f x - f y‖ ≤ B * (dist x y / height x) ^ b) :
    let γ := min a b / 2
    let q := min 1 ((κ / 2) ^ 2)
    let D := A * 2 ^ a + C + B + 2 * V / q ^ γ + 1
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ := by
  let γ := min a b / 2
  let q := min 1 ((κ / 2) ^ 2)
  have hγ : 0 < γ := half_pos (lt_min ha hb)
  have hq : 0 < q := lt_min zero_lt_one (sq_pos_of_pos (half_pos hκ))
  have hqpow : 0 < q ^ γ := Real.rpow_pos_of_pos hq _
  let D := A * 2 ^ a + C + B + 2 * V / q ^ γ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hterm : 0 ≤ 2 * V / q ^ γ := by positivity
  have htermA : 0 ≤ A * 2 ^ a := by positivity
  change ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self]
    positivity
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let d := dist x y
  have hd' : 0 < d := hd
  by_cases hsmall : d < q
  · have hd1 : d ≤ 1 := hsmall.le.trans (min_le_left _ _)
    have hdκ : d ≤ (κ / 2) ^ 2 := hsmall.le.trans (min_le_right _ _)
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
    have hs2 : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd'.le
    have hs1 : Real.sqrt d ≤ 1 := by nlinarith
    have hds : d ≤ Real.sqrt d := by nlinarith
    have hsκ : Real.sqrt d ≤ κ / 2 := by nlinarith
    have hpowa : d ^ (a / 2) ≤ d ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 hγ.le
        (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hpowb : d ^ (b / 2) ≤ d ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 hγ.le
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    have hsa : (Real.sqrt d) ^ a = d ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd'.le]
      congr 1
      ring
    have hsb : (Real.sqrt d) ^ b = d ^ (b / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd'.le]
      congr 1
      ring
    by_cases hheight : height x ≤ Real.sqrt d
    · have hbase : height x + d ≤ 2 * Real.sqrt d := by linarith
      have hpow : (height x + d) ^ a ≤ (2 * Real.sqrt d) ^ a := by
        exact Real.rpow_le_rpow (add_nonneg (hheight_nonneg x hx) hd'.le) hbase ha.le
      have hpa : d ^ a ≤ d ^ (a / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' hd'.le hd1 (half_pos ha).le (by linarith)
      have hrough := hboundary x hx y hy
      have ht : ‖f x - f y‖ ≤ (A * 2 ^ a + C) * d ^ (a / 2) := by
        calc
          ‖f x - f y‖ ≤ A * (height x + d) ^ a + C * d ^ a := hrough
          _ ≤ A * (2 * Real.sqrt d) ^ a + C * d ^ (a / 2) := add_le_add (mul_le_mul_of_nonneg_left hpow hA) (mul_le_mul_of_nonneg_left hpa hC)
          _ = (A * 2 ^ a + C) * d ^ (a / 2) := by
            rw [Real.mul_rpow (by norm_num) hs.le, hsa]
            ring
      calc
        ‖f x - f y‖ ≤ (A * 2 ^ a + C) * d ^ (a / 2) := ht
        _ ≤ (A * 2 ^ a + C) * d ^ γ := mul_le_mul_of_nonneg_left hpowa (by positivity)
        _ ≤ D * d ^ γ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
          dsimp [D]
          linarith
    · have hh : Real.sqrt d < height x := lt_of_not_ge hheight
      have hhpos : 0 < height x := hs.trans hh
      have hclose : d ≤ κ * height x / 2 := by nlinarith
      have hratio : d / height x ≤ Real.sqrt d := by
        apply (div_le_iff₀ hhpos).2
        nlinarith
      have hpow := Real.rpow_le_rpow (div_pos hd' hhpos).le hratio hb.le
      rw [hsb] at hpow
      calc
        ‖f x - f y‖ ≤ B * (d / height x) ^ b := hinterior x hx y hy hhpos hclose
        _ ≤ B * d ^ (b / 2) := mul_le_mul_of_nonneg_left hpow hB
        _ ≤ B * d ^ γ := mul_le_mul_of_nonneg_left hpowb hB
        _ ≤ D * d ^ γ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
          dsimp [D]
          linarith
  · have hlarge : q ≤ d := le_of_not_gt hsmall
    have hpow : q ^ γ ≤ d ^ γ := Real.rpow_le_rpow hq.le hlarge hγ.le
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2 * V := by linarith [hbound x hx, hbound y hy]
      _ = (2 * V / q ^ γ) * q ^ γ := by field_simp
      _ ≤ (2 * V / q ^ γ) * d ^ γ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ D * d ^ γ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
        dsimp [D]
        linarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1568

noncomputable section WrapFile1569
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_holder_constant_of_boundary_projection
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {K : Set X} {height : X → ℝ} {proj : X → X}
    {a b c κ A B C V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hheight : ∀ x ∈ K, 0 ≤ height x ∧ height x ≤ 1)
    (hheight_lip : ∀ x ∈ K, ∀ y ∈ K, height y ≤ height x + dist x y)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) :
    ∃ γ D : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D ∧ ∀ f : X → Y,
      (∀ x ∈ K, ‖f x‖ ≤ V) →
      (∀ x ∈ K, ‖f x - f (proj x)‖ ≤ A * height x ^ a) →
      (∀ x ∈ K, ∀ y ∈ K, ‖f (proj x) - f (proj y)‖ ≤ C * dist x y ^ c) →
      (∀ x ∈ K, ∀ y ∈ K, 0 < height x → dist x y ≤ κ * height x / 2 →
        ‖f x - f y‖ ≤ B * (dist x y / height x) ^ b) →
      ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ D * dist x y ^ γ := by
  let a₀ := min a c
  let γ := min a₀ b / 2
  let q := min 1 ((κ / 2) ^ 2)
  let D := (2 * A) * 2 ^ a₀ + C + B + 2 * V / q ^ γ + 1
  have ha₀ : 0 < a₀ := lt_min ha hc
  have hγ : 0 < γ := half_pos (lt_min ha₀ hb)
  have hγ1 : γ < 1 := by
    have ht : min a₀ b ≤ b := min_le_right _ _
    dsimp [γ]
    linarith
  have hq : 0 < q := lt_min zero_lt_one (sq_pos_of_pos (half_pos hκ))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro f hbound happ htrace hint
  apply holder_of_boundary_and_interior_bound ha₀ hb hκ (by positivity) hB hC hV
    (fun x hx => (hheight x hx).1) hbound _ hint
  intro x hx y hy
  have hd : 0 ≤ dist x y := dist_nonneg
  have hd1 := hdiam x hx y hy
  have hp (z : X) (hz : z ∈ K) : height z ^ a ≤ height z ^ a₀ :=
    Real.rpow_le_rpow_of_exponent_ge' (hheight z hz).1 (hheight z hz).2 ha₀.le (min_le_left _ _)
  have hxpow : height x ^ a₀ ≤ (height x + dist x y) ^ a₀ :=
    Real.rpow_le_rpow (hheight x hx).1 (by linarith) ha₀.le
  have hypow : height y ^ a₀ ≤ (height x + dist x y) ^ a₀ :=
    Real.rpow_le_rpow (hheight y hy).1 (hheight_lip x hx y hy) ha₀.le
  have hd_pow : dist x y ^ c ≤ dist x y ^ a₀ :=
    Real.rpow_le_rpow_of_exponent_ge' hd hd1 ha₀.le (min_le_right _ _)
  have hleft := (happ x hx).trans (mul_le_mul_of_nonneg_left ((hp x hx).trans hxpow) hA)
  have hright := (happ y hy).trans (mul_le_mul_of_nonneg_left ((hp y hy).trans hypow) hA)
  have hmiddle := (htrace x hx y hy).trans (mul_le_mul_of_nonneg_left hd_pow hC)
  have htri : ‖f x - f y‖ ≤ ‖f x - f (proj x)‖ +
      ‖f (proj x) - f (proj y)‖ + ‖f (proj y) - f y‖ := by
    have he : f x - f y = (f x - f (proj x)) +
        (f (proj x) - f (proj y)) + (f (proj y) - f y) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev (f (proj y)) (f y)] at htri
  linarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1569

noncomputable section WrapFile1575
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_family_holder_of_local
    {X V P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V]
    {K : Set X} (hK : IsCompact K) (F : P → X → V)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ p x, x ∈ K → ‖F p x‖ ≤ M)
    (hlocal : ∀ x ∈ K, ∃ r a C : ℝ,
      0 < r ∧ 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r → ∀ z, z ∈ K → dist z x ≤ r →
        ‖F p y - F p z‖ ≤ C * dist y z ^ a) :
    ∃ a C : ℝ, 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → ∀ z, z ∈ K → ‖F p y - F p z‖ ≤ C * dist y z ^ a := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, by simp⟩
  choose r a C hr ha ha1 hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let α := min (1 / 2 : ℝ) (t.inf' htn a)
  let δ := min (1 : ℝ) (t.inf' htn (fun i => r i / 2))
  let C₀ := t.sup' htn C
  have hα : 0 < α := lt_min (by norm_num) ((Finset.lt_inf'_iff htn).2 (fun i _ => ha i))
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i)))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hterm : 0 ≤ 2 * M / δ ^ α := div_nonneg (by positivity) hδα.le
  refine ⟨α, C₀ + 2 * M / δ ^ α + 1, hα, hα1, by positivity, ?_⟩
  intro p y hy z hz
  have hdist : 0 ≤ dist y z := dist_nonneg
  by_cases hclose : dist y z < δ
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hδi : δ ≤ r i / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    have hzi : dist z (i : X) ≤ r i := by
      have ht' := dist_triangle z y (i : X)
      rw [dist_comm z y] at ht'
      linarith
    have hh := hloc i p y hy (by linarith) z hz hzi
    have hαi : α ≤ a i := (min_le_right _ _).trans (Finset.inf'_le _ hi)
    have hd1 : dist y z ≤ 1 := hclose.le.trans (min_le_left _ _)
    have hp : dist y z ^ a i ≤ dist y z ^ α := by
      exact Real.rpow_le_rpow_of_exponent_ge' hdist hd1 hα.le hαi
    calc
      ‖F p y - F p z‖ ≤ C i * dist y z ^ a i := hh
      _ ≤ C₀ * dist y z ^ α := mul_le_mul (Finset.le_sup' C hi) hp
        (Real.rpow_nonneg hdist _) hC₀.le
      _ ≤ (C₀ + 2 * M / δ ^ α + 1) * dist y z ^ α := by
        gcongr
        linarith
  · have hfar : δ ≤ dist y z := le_of_not_gt hclose
    have hp : δ ^ α ≤ dist y z ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
    calc
      ‖F p y - F p z‖ ≤ ‖F p y‖ + ‖F p z‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hbound p y hy, hbound p z hz]
      _ = (2 * M / δ ^ α) * δ ^ α := by field_simp
      _ ≤ (2 * M / δ ^ α) * dist y z ^ α := mul_le_mul_of_nonneg_left hp hterm
      _ ≤ (C₀ + 2 * M / δ ^ α + 1) * dist y z ^ α := by
        gcongr
        linarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1575

noncomputable section WrapFile0971
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace OAI.Analysis.Normed.Operator.ClosedSubspace

universe u

variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def postcompIsometry (e : F →ₗᵢ[ℝ] G) :
    (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G) where
  toLinearMap := (ContinuousLinearMap.compL ℝ E F G e.toContinuousLinearMap).toLinearMap
  norm_map' L := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
      intro x
      simpa using L.le_opNorm x
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      simpa using (e.toContinuousLinearMap.comp L).le_opNorm x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem postcompIsometry_apply (e : F →ₗᵢ[ℝ] G) (L : E →L[ℝ] F) :
    postcompIsometry e L = e.toContinuousLinearMap.comp L := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_of_isometry (e : F →ₗᵢ[ℝ] G) {f : E → F}
    {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) (e.toContinuousLinearMap.comp L) x) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto] at h ⊢
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← map_sub, LinearIsometry.norm_map] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_hasFDerivAt_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {D : E →L[ℝ] G} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) D x) :
    ∃ L : E →L[ℝ] F, HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = D := by
  have hclosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hmem (v : E) : D v ∈ e.toLinearMap.range := by
    apply hclosed.mem_of_tendsto (h.lim v tendsto_norm_atTop_atTop)
    exact Filter.Eventually.of_forall fun t : ℝ ↦
      ⟨t • (f (x + t⁻¹ • v) - f x), by simp⟩
  let L : E →L[ℝ] F := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.codRestrict e.toLinearMap.range hmem)
  have heq : e.toContinuousLinearMap.comp L = D := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := e.equivRange.apply_symm_apply ⟨D v, hmem v⟩
    exact congrArg Subtype.val hv
  exact ⟨L, hasFDerivAt_of_isometry e (heq.symm ▸ h), heq⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_nat_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} (n : ℕ)
    (h : ContDiff ℝ n (fun x ↦ e (f x))) : ContDiff ℝ n f := by
  induction n generalizing F G with
  | zero =>
    exact contDiff_zero.mpr (e.isometry.isEmbedding.continuous_iff.mpr h.continuous)
  | succ n ih =>
    obtain ⟨D, hD, hd⟩ := contDiff_succ_iff_hasFDerivAt.mp h
    choose L hL heq using fun x ↦ exists_hasFDerivAt_of_isometry e (hd x)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨L, ?_, hL⟩
    apply ih (postcompIsometry e)
    simpa only [postcompIsometry_apply, heq] using hD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_infty_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F}
    (h : ContDiff ℝ ∞ (fun x ↦ e (f x))) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty] at h ⊢
  exact fun n ↦ contDiff_nat_of_isometry e n (h n)

end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end WrapFile0971

noncomputable section WrapFile1782
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Operator.ClosedSubspace

universe u
variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_nat_of_isometry
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {S : Set E} (hS : IsOpen S) (n : ℕ)
    (h : ContDiffOn ℝ n (fun x => e (f x)) S) : ContDiffOn ℝ n f S := by
  induction n generalizing F G with
  | zero =>
      change ContDiffOn ℝ 0 f S
      rw [contDiffOn_zero,continuousOn_iff_continuous_domRestrict]
      apply e.isometry.isEmbedding.continuous_iff.mpr
      exact continuousOn_iff_continuous_domRestrict.mp h.continuousOn
  | succ n ih =>
      have hd x (hx : x ∈ S) : ∃ L : E →L[ℝ] F,
          HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = fderiv ℝ (fun y => e (f y)) x :=
        exists_hasFDerivAt_of_isometry e
          (((h x hx).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      classical
      let L (x : E) : E →L[ℝ] F := if hx : x ∈ S then (hd x hx).choose else 0
      have hL x (hx : x ∈ S) : HasFDerivAt f (L x) x ∧
          e.toContinuousLinearMap.comp (L x) = fderiv ℝ (fun y => e (f y)) x := by
        simpa only [L,dite_eq_left hx] using (hd x hx).choose_spec
      have hD : ContDiffOn ℝ n (fderiv ℝ (fun y => e (f y))) S :=
        h.fderiv_of_isOpen hS (by simp)
      have hLC : ContDiffOn ℝ n L S := ih (postcompIsometry e) (hD.congr
        (fun x hx => (hL x hx).2))
      rw [show (↑(n+1) : ℕ∞ω) = (n : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn]
      exact ⟨by simp, L,hLC,fun x hx => (hL x hx).1.hasFDerivWithinAt⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_infty_of_isometry
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {S : Set E} (hS : IsOpen S)
    (h : ContDiffOn ℝ ∞ (fun x => e (f x)) S) : ContDiffOn ℝ ∞ f S := by
  rw [contDiffOn_infty] at h ⊢
  exact fun n => contDiffOn_nat_of_isometry e hS n (h n)

end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end WrapFile1782

noncomputable section WrapFile0739
namespace OAI.Analysis.PDE.Concentration

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_convex_image_uniform_chain
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : Type*} [PseudoMetricSpace F] {K : Set P} (hK : IsCompact K)
    (hc : Convex ℝ K) {φ : P → F} (hφ : ContinuousOn φ K)
    {s : ℝ} (hs : 0 < s) : ∃ N : ℕ, 0 < N ∧
      ∀ p ∈ K, ∀ q ∈ K, ∃ γ : ℕ → F,
        γ 0 = φ p ∧ γ N = φ q ∧ (∀ k ≤ N, γ k ∈ φ '' K) ∧
        (∀ k < N, dist (γ (k + 1)) (γ k) ≤ s) := by
  obtain ⟨δ, hδ, hδmap⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hφ) s hs
  obtain ⟨M, hM, hMb⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  have hNr : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 2 * M / δ).trans hN
  have hNn : 0 < N := by exact_mod_cast hNr
  refine ⟨N, hNn, ?_⟩
  intro p hp q hq
  let v : ℕ → P := fun k => AffineMap.lineMap p q ((k : ℝ) / N)
  refine ⟨fun k => φ (v k), ?_, ?_, ?_, ?_⟩
  · simp [v]
  · simp [v, hNn.ne']
  · intro k hk
    refine ⟨v k, ?_, rfl⟩
    apply hc.lineMap_mem hp hq
    constructor
    · positivity
    · exact (div_le_one hNr).mpr (by exact_mod_cast hk)
  · intro k hk
    have hv (j : ℕ) (hj : j ≤ N) : v j ∈ K := by
      apply hc.lineMap_mem hp hq
      exact ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hj)⟩
    apply le_of_lt (hδmap _ (hv _ (Nat.succ_le_of_lt hk)) _ (hv _ hk.le) ?_)
    have hpq : dist p q ≤ 2 * M := by
      have hd := norm_sub_le p q
      rw [dist_eq_norm]
      linarith [hMb p hp, hMb q hq]
    have he : dist (((k + 1 : ℕ) : ℝ) / N) ((k : ℝ) / N) = 1 / N := by
      rw [Real.dist_eq]
      have ha : (((k + 1 : ℕ) : ℝ) / N) - ((k : ℝ) / N) = 1 / N := by
        push_cast
        ring
      rw [ha, abs_of_pos (by positivity)]
    change dist (AffineMap.lineMap p q _) (AffineMap.lineMap p q _) < δ
    rw [dist_lineMap_lineMap, he]
    calc
      1 / (N : ℝ) * dist p q ≤ 1 / (N : ℝ) * (2 * M) :=
        mul_le_mul_of_nonneg_left hpq (by positivity)
      _ < δ := by
        have h := (div_lt_iff₀ hδ).mp hN
        rw [div_mul_eq_mul_div, one_mul]
        apply (div_lt_iff₀ hNr).mpr
        nlinarith

end OAI.Analysis.PDE.Concentration
end WrapFile0739

noncomputable section WrapFile0552
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def awayZeroBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℂ) where
  rIn := a / 4
  rOut := a / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def awayZeroCutoff (a : ℝ) (ha : 0 < a) (z : ℂ) : ℝ := 1 - awayZeroBump a ha z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_awayZeroCutoff (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (awayZeroCutoff a ha) :=
  contDiff_const.sub (awayZeroBump a ha).contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem awayZeroCutoff_nonneg (a : ℝ) (ha : 0 < a) (z : ℂ) :
    0 ≤ awayZeroCutoff a ha z := sub_nonneg.mpr (awayZeroBump a ha).le_one

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem awayZeroCutoff_eq_zero_near (a : ℝ) (ha : 0 < a) :
    awayZeroCutoff a ha =ᶠ[𝓝 (0 : ℂ)] 0 := by
  filter_upwards [(awayZeroBump a ha).eventuallyEq_one] with z hz
  simp only [awayZeroCutoff, hz, Pi.one_apply, sub_self, Pi.zero_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem awayZeroCutoff_eq_one_near (a : ℝ) (ha : 0 < a) {z : ℂ} (hz : a ≤ ‖z‖) :
    awayZeroCutoff a ha =ᶠ[𝓝 z] 1 := by
  have hnorm : a / 2 < ‖z‖ := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hnorm)] with w hw
  have hb : awayZeroBump a ha w = 0 := (awayZeroBump a ha).zero_of_le_dist
    (by simpa only [dist_zero_right, awayZeroBump] using hw.le)
  simp only [awayZeroCutoff, hb, sub_zero, Pi.one_apply]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def awayZeroExtension (a : ℝ) (ha : 0 < a) (Y : E → ℂ) (f : E → F) : E → F :=
  fun x => awayZeroCutoff a ha (Y x) • f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_awayZeroExtension (a : ℝ) (ha : 0 < a) {Y : E → ℂ}
    (hY : ContDiff ℝ ∞ Y) {f : E → F}
    (hf : ∀ x, Y x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (awayZeroExtension a ha Y f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Y x = 0
  · apply (show ContDiffAt ℝ ∞ (fun _ : E => (0 : F)) x from contDiffAt_const).congr_of_eventuallyEq
    have hzero : Tendsto Y (𝓝 x) (𝓝 0) := by
      simpa only [ContinuousAt, hx] using (hY.continuous.continuousAt : ContinuousAt Y x)
    filter_upwards [(awayZeroCutoff_eq_zero_near a ha).comp_tendsto hzero] with y hy
    change awayZeroCutoff a ha (Y y) = 0 at hy
    simp only [awayZeroExtension, hy, zero_smul]
  · exact ((contDiff_awayZeroCutoff a ha).comp hY).contDiffAt.smul (hf x hx)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem awayZeroExtension_eq_near (a : ℝ) (ha : 0 < a) {Y : E → ℂ}
    (hY : Continuous Y) (f : E → F) {x : E} (hx : a ≤ ‖Y x‖) :
    awayZeroExtension a ha Y f =ᶠ[𝓝 x] f := by
  filter_upwards [(awayZeroCutoff_eq_one_near a ha hx).comp_tendsto hY.continuousAt] with y hy
  change awayZeroCutoff a ha (Y y) = 1 at hy
  simp only [awayZeroExtension, hy, one_smul]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem awayZeroExtension_periodic (a : ℝ) (ha : 0 < a) {Y : E → ℂ} {f : E → F} (p : E)
    (hY : ∀ x, Y (x + p) = Y x) (hf : ∀ x, f (x + p) = f x) (x : E) :
    awayZeroExtension a ha Y f (x + p) = awayZeroExtension a ha Y f x := by
  simp only [awayZeroExtension, hY, hf]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0552

noncomputable section WrapFile1606
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_family_fixed_holder_of_local
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r →
        ‖F p y‖ ≤ C * N p ∧
        ∀ z, z ∈ K → dist z x ≤ r →
          ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1, zero_lt_one, by simp, by simp⟩
  choose r C hr hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let δ := t.inf' htn (fun i => r i / 2)
  let C₀ := t.sup' htn C
  have hδ : 0 < δ := (Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hnorm : ∀ p y, y ∈ K → ‖F p y‖ ≤ C₀ * N p := by
    intro p y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    exact (hloc i p y hy (by linarith [hr i])).1.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C hi) (hN p))
  let D := C₀ + 2 * C₀ / δ ^ α + 1
  have hterm : 0 ≤ 2 * C₀ / δ ^ α := by positivity
  have hCD : C₀ ≤ D := by dsimp [D]; linarith
  have hDD : 2 * C₀ / δ ^ α ≤ D := by dsimp [D]; linarith
  refine ⟨D, by dsimp [D]; positivity, ?_, ?_⟩
  · intro p x hx
    exact (hnorm p x hx).trans (mul_le_mul_of_nonneg_right hCD (hN p))
  · intro p x hx y hy
    by_cases hclose : dist x y < δ
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      have hδi : δ ≤ r i / 2 := Finset.inf'_le _ hi
      have hxi' : dist x (i : X) < r i / 2 := hxi
      have hyi : dist y (i : X) ≤ r i := by
        have ht' := dist_triangle y x (i : X)
        rw [dist_comm y x] at ht'
        linarith
      have hh := (hloc i p x hx (by linarith)).2 y hy hyi
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((Finset.le_sup' C hi).trans hCD) (hN p))
          (Real.rpow_nonneg dist_nonneg _))
    · have hfar : δ ≤ dist x y := le_of_not_gt hclose
      have hp : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
      calc
        ‖F p x - F p y‖ ≤ ‖F p x‖ + ‖F p y‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ * N p := by linarith [hnorm p x hx, hnorm p y hy]
        _ = (2 * C₀ / δ ^ α) * N p * δ ^ α := by field_simp
        _ ≤ (2 * C₀ / δ ^ α) * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg hterm (hN p))
        _ ≤ D * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (hN p))
            (Real.rpow_nonneg dist_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_family_fixed_holder_of_open_local
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ (U : Set X) (C : ℝ),
      IsOpen U ∧ x ∈ U ∧ 0 < C ∧
      (∀ p y, y ∈ K ∩ U → ‖F p y‖ ≤ C * N p) ∧
      (∀ p y, y ∈ K ∩ U → ∀ z, z ∈ K ∩ U →
        ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  apply compact_family_fixed_holder_of_local hK F N hN hα
  intro x hx
  obtain ⟨U, C, hU, hxU, hC, hn, hh⟩ := hlocal x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨r/2, C, half_pos hr, hC, ?_⟩
  intro p y hy hyd
  have hyU : y ∈ U := hrU (show y ∈ ball x r by change dist y x < r; linarith)
  refine ⟨hn p y ⟨hy, hyU⟩, ?_⟩
  intro z hz hzd
  exact hh p y ⟨hy, hyU⟩ z ⟨hz, hrU (show z ∈ ball x r by change dist z x < r; linarith)⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1606

noncomputable section WrapFile0735
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Filter

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complex_annulus_integral {f : ℂ → ℝ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, f z) =
      ∫ r in a..b, r * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
  classical
  let A : Set ℂ := {z | ‖z‖ ∈ Icc a b}
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b}
  let g : ℝ × ℝ → ℝ := fun p => p.1 * f (Complex.polarCoord.symm p)
  have hAm : MeasurableSet A := measurableSet_Icc.preimage continuous_norm.measurable
  have hTm : MeasurableSet T := measurableSet_Icc.preimage measurable_fst
  have hg : Continuous g := by
    apply continuous_fst.mul
    apply hf.comp
    change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hpull : (fun p : ℝ × ℝ => p.1 • A.indicator f (Complex.polarCoord.symm p)) =ᵐ[
      volume.restrict polarCoord.target] T.indicator g := by
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    have hpos : 0 < p.1 := hp.1
    have he : Complex.polarCoord.symm p ∈ A ↔ p ∈ T := by
      simp only [A, T, Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hpos]
    by_cases hpt : p ∈ T
    · simp only [indicator_of_mem hpt, indicator_of_mem (he.mpr hpt), smul_eq_mul, g]
    · simp only [indicator_of_notMem hpt, indicator_of_notMem (mt he.mp hpt), smul_zero]
  have hset : polarCoord.target ∩ T = Icc a b ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    change ((0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi) ∧ p.1 ∈ Icc a b) ↔
      p.1 ∈ Icc a b ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨ha.trans_le h.1.1, h.2⟩, h.1⟩
  have hgi : IntegrableOn g (Icc a b ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono_right Ioo_subset_Icc_self)
  calc
    _ = ∫ z, A.indicator f z := (integral_indicator hAm).symm
    _ = ∫ p in polarCoord.target, p.1 • A.indicator f (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in polarCoord.target, T.indicator g p := integral_congr_ae hpull
    _ = ∫ p in Icc a b ×ˢ Ioo (-Real.pi) Real.pi, g p := by
      rw [setIntegral_indicator hTm, hset]
    _ = ∫ r in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi, g (r, θ) := setIntegral_prod g hgi
    _ = ∫ r in a..b, r * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      apply intervalIntegral.integral_congr
      intro r _
      change (∫ θ in Ioo (-Real.pi) Real.pi, r * f (Complex.polarCoord.symm (r, θ))) = _
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

end OAI.Analysis.PDE.Concentration
end WrapFile0735

noncomputable section WrapFile1609
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_refined_ball_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ s : X → ℝ, (∀ x, 0 < s x) ∧ ∃ t : Finset X,
      ∀ x, ∃ c ∈ t, ∀ y, dist y x ≤ s x → dist y c ≤ r c := by
  classical
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover
    (fun x => ball x (r x / 2)) (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_ball_self (half_pos (hr x))⟩)
  have hcover : ∀ x : X, ∃ c, c ∈ t ∧ dist x c < r c / 2 := by
    intro x
    obtain ⟨c, hc⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hct, hxc⟩ := mem_iUnion.mp hc
    exact ⟨c, hct, mem_ball.mp hxc⟩
  choose c hc hxc using hcover
  refine ⟨fun x => r (c x) / 2, fun x => half_pos (hr (c x)), t, ?_⟩
  intro x
  refine ⟨c x, hc x, ?_⟩
  intro y hy
  exact (dist_triangle y x (c x)).trans (by linarith [hxc x])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def JetBoundOnBall {X F₀ F₁ F₂ : Type*} [MetricSpace X]
    [NormedAddCommGroup F₀] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₀ : X → F₀) (f₁ : X → F₁) (f₂ : X → F₂) (α : ℝ) (x : X) (r M : ℝ) : Prop :=
  ∀ y, dist y x ≤ r → ‖f₀ y‖ ≤ M ∧ ‖f₁ y‖ ≤ M ∧ ‖f₂ y‖ ≤ M ∧
    ∀ z, dist z x ≤ r → ‖f₂ y-f₂ z‖ ≤ M * dist y z ^ α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_pointwise_jet_constants
    {X F₀ F₁ F₂ I : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F₀] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₀ : I → X → F₀) (f₁ : I → X → F₁) (f₂ : I → X → F₂)
    (α : ℝ) (H N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : X, ∃ r > 0, ∀ ε > 0, ∃ D > 0, ∀ i,
      JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x r (ε * H i + D * N i)) :
    ∃ r : X → ℝ, (∀ x, 0 < r x) ∧ ∀ ε > 0, ∃ D > 0, ∀ i x,
      JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x (r x) (ε * H i + D * N i) := by
  classical
  choose r hr hloc using hlocal
  obtain ⟨s, hs, t, ht⟩ := compact_refined_ball_cover r hr
  refine ⟨s, hs, ?_⟩
  intro ε hε
  choose D hD hbound using (fun x => hloc x ε hε)
  let B := 1 + ∑ x ∈ t, D x
  have hsum : 0 ≤ ∑ x ∈ t, D x := Finset.sum_nonneg (fun x _ => (hD x).le)
  have hB : 0 < B := by dsimp only [B]; linarith
  refine ⟨B, hB, ?_⟩
  intro i x
  obtain ⟨c, hct, hc⟩ := ht x
  have hcB : D c ≤ B := by
    have hd := Finset.single_le_sum (fun z (_ : z ∈ t) => (hD z).le) hct
    dsimp only [B]
    linarith
  have hbudget : ε * H i + D c * N i ≤ ε * H i + B * N i := add_le_add le_rfl (mul_le_mul_of_nonneg_right hcB (hN i))
  intro y hy
  obtain ⟨h₀, h₁, h₂, hh⟩ := hbound c i y (hc y hy)
  refine ⟨h₀.trans hbudget, h₁.trans hbudget, h₂.trans hbudget, ?_⟩
  intro z hz
  exact (hh z (hc z hz)).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1609

noncomputable section WrapFile0703
namespace OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def gaussianDensity (T s : ℝ) : ℝ :=
  Real.exp (-(T ^ 2) / (2 * s)) / Real.sqrt (2 * Real.pi * s)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianDensity_lower_bound {T s L : ℝ}
    (hT₀ : 1 ≤ T) (hT₁ : T ≤ 2) (hs₀ : 1 ≤ s) (hs₁ : s ≤ L ^ 2)
    (hL : 1 ≤ L) :
    Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L) ≤ gaussianDensity T s := by
  have hs : 0 < s := by linarith
  have hLp : 0 < L := by linarith
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hden : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr (mul_pos hπ hs)
  have hdenL : 0 < Real.sqrt (2 * Real.pi) * L :=
    mul_pos (Real.sqrt_pos.mpr hπ) hLp
  have hT : T ^ 2 ≤ 4 := by nlinarith
  have harg : -2 ≤ -(T ^ 2) / (2 * s) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * s)).mpr
    nlinarith
  have hsqrt : Real.sqrt (2 * Real.pi * s) ≤ Real.sqrt (2 * Real.pi) * L := by
    calc
      Real.sqrt (2 * Real.pi * s) ≤ Real.sqrt (2 * Real.pi * L ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs₁ hπ.le)
      _ = Real.sqrt (2 * Real.pi) * L := by
        rw [Real.sqrt_mul hπ.le, Real.sqrt_sq hLp.le]
  unfold gaussianDensity
  calc
    Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L) ≤
        Real.exp (-(T ^ 2) / (2 * s)) / (Real.sqrt (2 * Real.pi) * L) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) hdenL.le
    _ ≤ Real.exp (-(T ^ 2) / (2 * s)) / Real.sqrt (2 * Real.pi * s) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hsqrt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianDensity_lower_constant_pos :
    0 < Real.exp (-2) / Real.sqrt (2 * Real.pi) := by positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussian_mixture_lower_bound {ν : MeasureTheory.Measure ℝ} {T L : ℝ}
    (hT₀ : 1 ≤ T) (hT₁ : T ≤ 2) (hL : 1 ≤ L)
    (hν : ∀ᵐ s ∂ν, s ∈ Set.Icc 1 (L ^ 2)) :
    ENNReal.ofReal (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) * ν Set.univ ≤
      ∫⁻ s, ENNReal.ofReal (gaussianDensity T s) ∂ν := by
  calc
    _ = ∫⁻ _s, ENNReal.ofReal (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) ∂ν := by
      rw [MeasureTheory.lintegral_const]
    _ ≤ _ := MeasureTheory.lintegral_mono_ae (hν.mono fun s hs =>
      ENNReal.ofReal_le_ofReal (gaussianDensity_lower_bound hT₀ hT₁ hs.1 hs.2 hL))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem concentration_logarithmic_exponent {n : ℝ} (hn : 1 < n) :
    (n + 4 + (2 * n + 4) * (n + 1) / (n - 1)) / (2 * n / (n - 1)) =
      3 * (n + 3) / 2 := by
  have hn₀ : n ≠ 0 := by linarith
  have hd : n - 1 ≠ 0 := by linarith
  field_simp
  ring

end OAI.Analysis.PDE.Concentration
end WrapFile0703

noncomputable section WrapFile0704
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_gaussianDensity : Measurable (fun q : ℝ × ℝ => gaussianDensity q.1 q.2) := by
  unfold gaussianDensity
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianDensity_eq_gaussianPDFReal {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    gaussianDensity T s = gaussianPDFReal 0 s.toNNReal T := by
  simp only [gaussianDensity, gaussianPDFReal, Real.coe_toNNReal s hs, sub_zero]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def gaussianExitMixture (ν : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun T => ∫⁻ s, ENNReal.ofReal (gaussianDensity T s) ∂ν)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianExitMixture_apply {ν : Measure ℝ} [SFinite ν]
    (hν : ∀ᵐ s ∂ν, 0 < s) {E : Set ℝ} (hE : MeasurableSet E) :
    gaussianExitMixture ν E = ∫⁻ s, gaussianReal 0 s.toNNReal E ∂ν := by
  rw [gaussianExitMixture, withDensity_apply _ hE]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr_ae
    filter_upwards [hν] with s hs
    rw [gaussianReal_apply _ (by exact ne_of_gt (Real.toNNReal_pos.mpr hs))]
    apply lintegral_congr
    intro T
    rw [gaussianDensity_eq_gaussianPDFReal hs.le]
    rfl
  · exact (measurable_gaussianDensity.ennreal_ofReal).aemeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianExitMixture_mass {ν : Measure ℝ} [SFinite ν]
    (hν : ∀ᵐ s ∂ν, 0 < s) : gaussianExitMixture ν Set.univ = ν Set.univ := by
  rw [gaussianExitMixture_apply hν MeasurableSet.univ]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianExitMixture_dominates {ν : Measure ℝ} {L : ℝ}
    (hL : 1 ≤ L) (hν : ∀ᵐ s ∂ν, s ∈ Set.Icc 1 (L ^ 2)) :
    (ENNReal.ofReal (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) * ν Set.univ) •
      volume.restrict (Set.Icc (1 : ℝ) 2) ≤ gaussianExitMixture ν := by
  rw [gaussianExitMixture, ← withDensity_const, ← withDensity_indicator measurableSet_Icc]
  apply withDensity_mono
  apply Filter.Eventually.of_forall
  intro T
  by_cases hT : T ∈ Set.Icc (1 : ℝ) 2
  · rw [Set.indicator_of_mem hT]
    exact gaussian_mixture_lower_bound hT.1 hT.2 hL hν
  · rw [Set.indicator_of_notMem hT]
    exact bot_le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianExitMixture_dominates_cubic {ν : Measure ℝ} {L c : ℝ}
    (hL : 1 ≤ L)
    (hν : ∀ᵐ s ∂ν, s ∈ Set.Icc 1 (L ^ 2))
    (hmass : ENNReal.ofReal (c / L ^ 2) ≤ ν Set.univ) :
    ENNReal.ofReal ((Real.exp (-2) / Real.sqrt (2 * Real.pi) * c) / L ^ 3) •
      volume.restrict (Set.Icc (1 : ℝ) 2) ≤ gaussianExitMixture ν := by
  apply le_trans ?_ (gaussianExitMixture_dominates hL hν)
  suffices hcoef : ENNReal.ofReal ((Real.exp (-2) / Real.sqrt (2 * Real.pi) * c) / L ^ 3) ≤
      ENNReal.ofReal (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) * ν Set.univ by
    gcongr
  have he : ((Real.exp (-2) / Real.sqrt (2 * Real.pi) * c) / L ^ 3) =
      (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) * (c / L ^ 2) := by
    field_simp
  rw [he, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl hmass

end OAI.Analysis.PDE.Concentration
end WrapFile0704

noncomputable section WrapFile0132
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_trigIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K)
    {φ ψ : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (ψ t) t) (hψ : Measurable ψ)
    (hφbound : ∀ t, |φ t| ≤ 1) (hψbound : ∀ t, |ψ t| ≤ 1) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * φ (a y + t * b y) ∂μ)
      (∫ y, w y * b y * ψ (a y + x * b y) ∂μ) x := by
  have hφm : Measurable φ := (show Continuous φ from
    (show Differentiable ℝ φ from fun t => (hφ t).differentiableAt).continuous).measurable
  have hm (t : ℝ) : Measurable (fun y => a y + t * b y) := ha.add (hb.const_mul t)
  have hi (t : ℝ) : Integrable (fun y => w y * φ (a y + t * b y)) μ := by
    apply hw.norm.mono' (hw.aestronglyMeasurable.mul ((hφm.comp (hm t)).aestronglyMeasurable))
    filter_upwards [] with y
    change |w y * φ (a y + t * b y)| ≤ |w y|
    rw [abs_mul]
    nlinarith [abs_nonneg (w y), hφbound (a y + t * b y)]
  have hd (t : ℝ) (y : X) : HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * b y * ψ (a y + t * b y)) t := by
    have H := ((hφ (a y + t * b y)).comp t
      (((hasDerivAt_id t).mul_const (b y)).const_add (a y))).const_mul (w y)
    change HasDerivAt (fun s => w y * φ (a y + s * b y))
      (w y * (ψ (a y + t * b y) * (1 * b y))) t at H
    convert H using 1 ; ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t y => w y * φ (a y + t * b y))
    (F' := fun t y => w y * b y * ψ (a y + t * b y))
    (s := Set.univ) (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi x)
    ((hw.aestronglyMeasurable.mul hb.aestronglyMeasurable).mul
      (hψ.comp (hm x)).aestronglyMeasurable)
    (bound := fun y => |w y| * K) ?_ (hw.abs.mul_const K)
    (Eventually.of_forall fun y t _ => hd t y)
  · exact H.2
  · filter_upwards [hK] with y hy
    intro t ht
    simp only [Real.norm_eq_abs, abs_mul]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans hy
    calc
      |w y| * |b y| * |ψ (a y + t * b y)| ≤ |w y| * K * 1 := by
        gcongr
        exact hψbound _
      _ = _ := mul_one _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cosineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.cos (a y + t * b y) ∂μ)
      (∫ y, -(w y * b y * Real.sin (a y + x * b y)) ∂μ) x := by
  convert hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_cos
    Real.measurable_sin.neg Real.abs_cos_le_one
    (fun t => by simpa only [abs_neg] using Real.abs_sin_le_one t) x using 1
  congr 1
  funext y
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_sineIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w a b : X → ℝ} (hw : Integrable w μ) (ha : Measurable a) (hb : Measurable b)
    {K : ℝ} (hK : ∀ᵐ y ∂μ, |b y| ≤ K) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, w y * Real.sin (a y + t * b y) ∂μ)
      (∫ y, w y * b y * Real.cos (a y + x * b y) ∂μ) x :=
  hasDerivAt_trigIntegral hw ha hb hK Real.hasDerivAt_sin
    Real.measurable_cos Real.abs_sin_le_one Real.abs_cos_le_one x

end OAI.Analysis.Fourier.Radial
end
end WrapFile0132

noncomputable section WrapFile0134
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radialTransverseCurve (r t : ℝ) : ℝ := Real.sqrt (r ^ 2 + t ^ 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialTransverseCurve_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < radialTransverseCurve r t := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialTransverseCurve_zero {r : ℝ} (hr : 0 < r) :
    radialTransverseCurve r 0 = r := by
  simp only [radialTransverseCurve, sq, zero_mul, add_zero, Real.sqrt_mul_self hr.le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_radialTransverseCurve {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (radialTransverseCurve r) (t / radialTransverseCurve r t) t := by
  have H := (((hasDerivAt_id t).pow 2).const_add (r ^ 2)).sqrt
    (by nlinarith [sq_nonneg t] : r ^ 2 + t ^ 2 ≠ 0)
  unfold radialTransverseCurve
  convert H using 1
  · rfl
  · change t / Real.sqrt (r ^ 2 + t ^ 2) =
      (2 : ℝ) * t ^ (2 - 1 : ℕ) * 1 / (2 * Real.sqrt (r ^ 2 + t ^ 2))
    norm_num
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_radialTransverseSlope {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t / radialTransverseCurve r t) (1 / r) 0 := by
  have H := (hasDerivAt_id (0 : ℝ)).div (hasDerivAt_radialTransverseCurve hr 0)
    (radialTransverseCurve_pos hr 0).ne'
  change HasDerivAt (fun t => t / radialTransverseCurve r t)
    ((1 * radialTransverseCurve r 0 - 0 * (0 / radialTransverseCurve r 0)) /
      radialTransverseCurve r 0 ^ 2) 0 at H
  convert H using 1
  rw [radialTransverseCurve_zero hr]
  field_simp
  ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_radialTransverseSecond {r h : ℝ} {g : ℝ → ℝ}
    (hr : 0 < r) (hg : HasDerivAt g h r) :
    HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
      (g r / r) 0 := by
  have hq : HasDerivAt (radialTransverseCurve r) 0 0 := by
    simpa only [zero_div] using hasDerivAt_radialTransverseCurve hr 0
  have hgq : HasDerivAt (fun t => g (radialTransverseCurve r t)) 0 0 := by
    have hg' : HasDerivAt g h (radialTransverseCurve r 0) := by
      simpa only [radialTransverseCurve_zero hr] using hg
    have H := hg'.comp 0 hq
    simpa only [radialTransverseCurve_zero hr, mul_zero, Function.comp_def] using H
  have H := hgq.mul (hasDerivAt_radialTransverseSlope hr)
  change HasDerivAt (fun t => g (radialTransverseCurve r t) * (t / radialTransverseCurve r t))
    (0 * (0 / radialTransverseCurve r 0) + g (radialTransverseCurve r 0) * (1 / r)) 0 at H
  simpa only [zero_mul, add_zero, zero_div, radialTransverseCurve_zero hr,
    zero_add, mul_one_div] using H

end OAI.Analysis.Fourier.Radial
end
end WrapFile0134

noncomputable section WrapFile0188
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def positivePower (p x : ℝ) : ℝ := (max x 0) ^ p

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_positivePower {p : ℝ} (hp : 0 ≤ p) : Continuous (positivePower p) := by
  exact (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_positivePower_of_ne {p x : ℝ} (hp : 1 < p) (hx : x ≠ 0) :
    HasDerivAt (positivePower p) (p * positivePower (p - 1) x) x := by
  rcases lt_or_gt_of_ne hx with hn | hn
  · have H : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (p * positivePower (p - 1) x) x := by
      simpa only [positivePower, max_eq_right hn.le, Real.zero_rpow (by linarith : p - 1 ≠ 0),
        mul_zero] using hasDerivAt_const x (0 : ℝ)
    apply H.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp only [positivePower, max_eq_right (le_of_lt hy), Real.zero_rpow (by linarith : p ≠ 0)]
  · have H : HasDerivAt (fun y : ℝ => y ^ p) (p * positivePower (p - 1) x) x := by
      simpa only [positivePower, max_eq_left hn.le] using
        (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx))
    apply H.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hn] with y hy
    simp only [positivePower, max_eq_left (le_of_lt hy)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_positivePower {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (positivePower p) (p * positivePower (p - 1) x) x := by
  by_cases hx : x = 0
  · subst x
    apply hasDerivAt_of_hasDerivAt_of_ne (fun y hy => hasDerivAt_positivePower_of_ne hp hy)
    · exact (continuous_positivePower (by linarith)).continuousAt
    · exact (continuous_const.mul (continuous_positivePower (by linarith))).continuousAt
  · exact hasDerivAt_positivePower_of_ne hp hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_positivePower {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (positivePower p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_positivePower hp x).differentiableAt, ?_⟩
  have hd : deriv (positivePower p) = fun x => p * positivePower (p - 1) x :=
    funext (fun x => (hasDerivAt_positivePower hp x).deriv)
  rw [hd]
  exact continuous_const.mul (continuous_positivePower (by linarith))

end OAI.Analysis.Fourier.Radial
end
end WrapFile0188

noncomputable section WrapFile0137
open Set Filter
open scoped Topology

noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def oscillatorEnergy (u v : ℝ → ℝ) (t : ℝ) : ℝ := u t ^ 2 + v t ^ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def outgoingCosine (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * Real.cos t - v t * Real.sin t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def outgoingSine (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t * Real.sin t + v t * Real.cos t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_oscillatorEnergy {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (oscillatorEnergy u v) (2 * κ / t ^ 2 * u t * v t) t := by
  unfold oscillatorEnergy
  convert (hu.pow 2).add (hv.pow 2) using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oscillatorEnergy_deriv_bound (κ t U V : ℝ) :
    |2 * κ / t ^ 2 * U * V| ≤ |κ| / t ^ 2 * (U ^ 2 + V ^ 2) := by
  have h : |2 * U * V| ≤ U ^ 2 + V ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (U - V), sq_nonneg (U + V)]
  calc
    _ = |κ| / t ^ 2 * |2 * U * V| := by
      rw [show 2 * κ / t ^ 2 * U * V = (κ / t ^ 2) * (2 * U * V) by ring,
        abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_outgoingCosine {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (outgoingCosine u v) (-κ / t ^ 2 * u t * Real.sin t) t := by
  unfold outgoingCosine
  convert (hu.mul (Real.hasDerivAt_cos t)).sub (hv.mul (Real.hasDerivAt_sin t)) using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_outgoingSine {u v : ℝ → ℝ} {κ t : ℝ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    HasDerivAt (outgoingSine u v) (κ / t ^ 2 * u t * Real.cos t) t := by
  unfold outgoingSine
  convert (hu.mul (Real.hasDerivAt_sin t)).add (hv.mul (Real.hasDerivAt_cos t)) using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outgoing_energy (u v : ℝ → ℝ) (t : ℝ) :
    outgoingCosine u v t ^ 2 + outgoingSine u v t ^ 2 = oscillatorEnergy u v t := by
  have h := Real.sin_sq_add_cos_sq t
  dsimp [outgoingCosine, outgoingSine, oscillatorEnergy]
  nlinarith [sq_nonneg (u t), sq_nonneg (v t)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outgoing_reconstruct (u v : ℝ → ℝ) (t : ℝ) :
    u t = outgoingCosine u v t * Real.cos t + outgoingSine u v t * Real.sin t ∧
    v t = -outgoingCosine u v t * Real.sin t + outgoingSine u v t * Real.cos t := by
  have h := Real.sin_sq_add_cos_sq t
  have hU := congrArg (fun z => u t * z) h
  have hV := congrArg (fun z => v t * z) h
  dsimp [outgoingCosine, outgoingSine]
  constructor <;> nlinarith [hU, hV]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_exp_inv_mul {F : ℝ → ℝ} {d t : ℝ}
    (hF : HasDerivAt F d t) (ht : t ≠ 0) (c : ℝ) :
    HasDerivAt (fun r => Real.exp (c / r) * F r)
      (Real.exp (c / t) * (d - c / t ^ 2 * F t)) t := by
  have hq := (hasDerivAt_const t c).div (hasDerivAt_id t) ht
  change HasDerivAt (fun r : ℝ => c / r) ((0 * t - c * 1) / t ^ 2) t at hq
  have H := hq.exp.mul hF
  change HasDerivAt (fun r => Real.exp (c / r) * F r)
    ((Real.exp (c / t) * ((0 * t - c * 1) / t ^ 2)) * F t + Real.exp (c / t) * d) t at H
  convert H using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseSquare_energy_bounds {F d : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ t, 1 ≤ t → HasDerivAt F (d t) t)
    (hpos : ∀ t, 1 ≤ t → 0 ≤ F t)
    (hd : ∀ t, 1 ≤ t → |d t| ≤ c / t ^ 2 * F t) :
    ∀ r, 1 ≤ r → Real.exp (-c) * F 1 ≤ F r ∧ F r ≤ Real.exp c * F 1 := by
  let P := fun r => Real.exp (c / r) * F r
  let Q := fun r => Real.exp (-c / r) * F r
  have hP (r : ℝ) (hr : 1 ≤ r) :=
    hasDerivAt_exp_inv_mul (hF r hr) (by linarith : r ≠ 0) c
  have hQ (r : ℝ) (hr : 1 ≤ r) :=
    hasDerivAt_exp_inv_mul (hF r hr) (by linarith : r ≠ 0) (-c)
  have hpm : AntitoneOn P (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun r hr => (hP r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (hP r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hP r hr.le).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((le_abs_self _).trans (hd r hr.le)))
  have hqm : MonotoneOn Q (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun r hr => (hQ r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ici] at hr
      exact (hQ r hr.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hQ r hr.le).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have H := (neg_le_abs (d r)).trans (hd r hr.le)
      simp only [neg_div, neg_mul, sub_neg_eq_add]
      linarith
  intro r hr
  have hrp : 0 < r := by linarith
  have HP : P r ≤ Real.exp c * F 1 := by simpa [P] using hpm (by simp) hr hr
  have HQ : Real.exp (-c) * F 1 ≤ Q r := by simpa [Q] using hqm (by simp) hr hr
  constructor
  · apply HQ.trans
    have he : Real.exp (-c / r) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hrp.le)
    dsimp [Q]
    nlinarith [hpos r hr]
  · apply le_trans _ HP
    have he : 1 ≤ Real.exp (c / r) := Real.one_le_exp_iff.mpr (div_nonneg hc hrp.le)
    dsimp [P]
    nlinarith [hpos r hr]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oscillatorEnergy_bounds {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    ∀ r, 1 ≤ r →
      Real.exp (-|κ|) * oscillatorEnergy u v 1 ≤ oscillatorEnergy u v r ∧
      oscillatorEnergy u v r ≤ Real.exp |κ| * oscillatorEnergy u v 1 := by
  apply inverseSquare_energy_bounds (abs_nonneg κ)
  · intro t ht
    exact hasDerivAt_oscillatorEnergy (hu t ht) (hv t ht)
  · intro t ht
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro t ht
    exact oscillatorEnergy_deriv_bound κ t (u t) (v t)

end OAI.Analysis.Fourier.Radial
end
end WrapFile0137

noncomputable section WrapFile0138
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_inverseSquare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C / t ^ 2) (Ioi r) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hr).const_mul C
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hr.trans ht
  rw [Real.rpow_neg ht0.le, Real.rpow_two]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_inverseSquare {r : ℝ} (hr : 0 < r) (C : ℝ) :
    (∫ t in Ioi r, C / t ^ 2) = C / r := by
  have hd : ∀ t ∈ Ici r, HasDerivAt (fun s : ℝ => -C / s) (C / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hr.trans_le ht).ne'
    have H := (hasDerivAt_const t (-C)).div (hasDerivAt_id t) ht0
    change HasDerivAt (fun s : ℝ => -C / s) ((0 * t - -C * 1) / t ^ 2) t at H
    convert H using 1 ; ring
  have ht : Tendsto (fun t : ℝ => -C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_inverseSquare hr C) ht
  simpa only [zero_sub, neg_div, neg_neg] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseSquare_derivative_limit {F d : ℝ → ℝ} {C : ℝ}
    (_ : 0 ≤ C) (hdc : ContinuousOn d (Ici 1))
    (hd : ∀ t, 1 ≤ t → HasDerivAt F (d t) t)
    (hb : ∀ t, 1 ≤ t → |d t| ≤ C / t ^ 2) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) ∧ ∀ r, 1 ≤ r → |F r - L| ≤ C / r := by
  have hi : IntegrableOn d (Ioi 1) := by
    apply (integrable_inverseSquare (by norm_num : (0 : ℝ) < 1) C).mono'
      ((hdc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hb t ht.le
  have hlim : Tendsto F atTop (𝓝 (limUnder atTop F)) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => hd t ht.le) hi
  refine ⟨limUnder atTop F, hlim, ?_⟩
  intro r hr
  have hir : IntegrableOn d (Ioi r) := hi.mono_set (Ioi_subset_Ioi hr)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t ∈ Ici r) => hd t (hr.trans ht)) hir hlim
  calc
    |F r - limUnder atTop F| = |∫ t in Ioi r, d t| := by rw [he, abs_sub_comm]
    _ ≤ ∫ t in Ioi r, |d t| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ioi r)) d
    _ ≤ ∫ t in Ioi r, C / t ^ 2 := by
      apply integral_mono_ae hir.abs (integrable_inverseSquare (by linarith) C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hb t (hr.trans ht.le)
    _ = C / r := integral_inverseSquare (by linarith) C

end OAI.Analysis.Fourier.Radial
end
end WrapFile0138

noncomputable section WrapFile0139
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oscillator_uniform_bound {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, 1 ≤ t → |u t| ≤ B ∧ |v t| ≤ B := by
  let M := Real.exp |κ| * oscillatorEnergy u v 1
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (by
    exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨M + 1, by linarith, ?_⟩
  intro t ht
  have H : u t ^ 2 + v t ^ 2 ≤ M := (oscillatorEnergy_bounds hu hv t ht).2
  constructor
  · nlinarith [sq_nonneg (v t), sq_nonneg M, sq_abs (u t), abs_nonneg (u t)]
  · nlinarith [sq_nonneg (u t), sq_nonneg M, sq_abs (v t), abs_nonneg (v t)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_inverseSquare_trig_mul_le {κ t U B h : ℝ}
    (hU : |U| ≤ B) (hh : |h| ≤ 1) :
    |κ / t ^ 2 * U * h| ≤ |κ| * B / t ^ 2 := by
  have hB : 0 ≤ B := (abs_nonneg U).trans hU
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ (|κ| / t ^ 2) * B * 1 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem two_trig_errors_le {a b c s D : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ D)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) : |a * c + b * s| ≤ 2 * D := by
  have hD : 0 ≤ D := (abs_nonneg a).trans ha
  calc
    _ ≤ |a * c| + |b * s| := abs_add_le _ _
    _ = |a| * |c| + |b| * |s| := by rw [abs_mul, abs_mul]
    _ ≤ D * 1 + D * 1 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem oscillator_asymptotic {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t, 1 ≤ t → HasDerivAt v ((κ / t ^ 2 - 1) * u t) t)
    (hne : 0 < oscillatorEnergy u v 1) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |u r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |v r - (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  obtain ⟨K, hK, hbound⟩ := oscillator_uniform_bound hu hv
  let D := |κ| * K
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) hK.le
  have huc : ContinuousOn u (Ici 1) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hdiv : ContinuousOn (fun t : ℝ => κ / t ^ 2) (Ici 1) :=
    continuousOn_const.div (continuousOn_id.pow 2) (by
      intro t ht
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one ht)))
  have hca : ContinuousOn (fun t : ℝ => -κ / t ^ 2 * u t * Real.sin t) (Ici 1) := by
    have H := ((hdiv.neg).mul huc).mul Real.continuous_sin.continuousOn
    change ContinuousOn (fun t : ℝ => -(κ / t ^ 2) * u t * Real.sin t) (Ici 1) at H
    simpa only [neg_div] using H
  have hcb : ContinuousOn (fun t : ℝ => κ / t ^ 2 * u t * Real.cos t) (Ici 1) :=
    (hdiv.mul huc).mul Real.continuous_cos.continuousOn
  obtain ⟨A, hA, hAe⟩ := inverseSquare_derivative_limit hD hca
    (fun t ht => hasDerivAt_outgoingCosine (hu t ht) (hv t ht)) (by
      intro t ht
      simpa only [abs_neg] using abs_inverseSquare_trig_mul_le (κ := -κ)
        (hbound t ht).1 (Real.abs_sin_le_one t))
  obtain ⟨B, hB, hBe⟩ := inverseSquare_derivative_limit hD hcb
    (fun t ht => hasDerivAt_outgoingSine (hu t ht) (hv t ht)) (by
      intro t ht
      exact abs_inverseSquare_trig_mul_le (hbound t ht).1 (Real.abs_cos_le_one t))
  have hn : Real.exp (-|κ|) * oscillatorEnergy u v 1 ≤ A ^ 2 + B ^ 2 := by
    apply ge_of_tendsto ((hA.pow 2).add (hB.pow 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [outgoing_energy]
    exact (oscillatorEnergy_bounds hu hv t ht).1
  refine ⟨A, B, 2 * D, by positivity, (mul_pos (Real.exp_pos _) hne).trans_le hn, ?_⟩
  intro r hr
  obtain ⟨hur, hvr⟩ := outgoing_reconstruct u v r
  constructor
  · have he : u r - (A * Real.cos r + B * Real.sin r) =
        (outgoingCosine u v r - A) * Real.cos r + (outgoingSine u v r - B) * Real.sin r := by
      rw [hur]
      ring
    rw [he]
    simpa only [mul_div_assoc] using two_trig_errors_le (hAe r hr) (hBe r hr)
      (Real.abs_cos_le_one r) (Real.abs_sin_le_one r)
  · have he : v r - (-A * Real.sin r + B * Real.cos r) =
        (outgoingCosine u v r - A) * (-Real.sin r) + (outgoingSine u v r - B) * Real.cos r := by
      rw [hvr]
      ring
    rw [he]
    simpa only [mul_div_assoc] using two_trig_errors_le (hAe r hr) (hBe r hr)
      (by simpa only [abs_neg] using Real.abs_sin_le_one r) (Real.abs_cos_le_one r)

end OAI.Analysis.Fourier.Radial
end
end WrapFile0139

noncomputable section WrapFile0140
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def besselNormalize (m : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := t ^ m * f t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def besselNormalizeDeriv (m : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ m * g t + m * t ^ (m - 1) * f t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_besselNormalize {m t : ℝ} {f g : ℝ → ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (g t) t) :
    HasDerivAt (besselNormalize m f) (besselNormalizeDeriv m f g t) t := by
  have hp : HasDerivAt (fun r : ℝ => r ^ m) (m * t ^ (m - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := m) (Or.inl ht.ne')
  unfold besselNormalize besselNormalizeDeriv
  convert hp.mul hf using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_besselNormalizeDeriv {m t : ℝ} {f g : ℝ → ℝ}
    (ht : 0 < t) (hf : HasDerivAt f (g t) t)
    (hg : HasDerivAt g (-2 * m / t * g t - f t) t) :
    HasDerivAt (besselNormalizeDeriv m f g)
      ((m * (m - 1) / t ^ 2 - 1) * besselNormalize m f t) t := by
  have hp (a : ℝ) : HasDerivAt (fun r : ℝ => r ^ a) (a * t ^ (a - 1)) t := by
    simpa using (hasDerivAt_id t).rpow_const (p := a) (Or.inl ht.ne')
  have H := ((hp m).mul hg).add (((hp (m - 1)).mul hf).const_mul m)
  have h1 : t ^ (m - 1) = t ^ m / t := by rw [Real.rpow_sub ht, Real.rpow_one]
  have h2 : t ^ (m - 1 - 1) = t ^ m / t ^ 2 := by
    rw [show m - 1 - 1 = m - 2 by ring, Real.rpow_sub ht, Real.rpow_two]
  unfold besselNormalize besselNormalizeDeriv
  convert H using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · rw [h1, h2]
    field_simp
    ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bessel_normalized_asymptotic {m : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ t, 1 ≤ t → HasDerivAt f (g t) t)
    (hg : ∀ t, 1 ≤ t → HasDerivAt g (-2 * m / t * g t - f t) t)
    (hne : f 1 ≠ 0 ∨ g 1 ≠ 0) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ m * f r - (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ m * g r + m * r ^ (m - 1) * f r -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply oscillator_asymptotic
    (fun t ht => hasDerivAt_besselNormalize (by linarith) (hf t ht))
    (fun t ht => hasDerivAt_besselNormalizeDeriv (by linarith) (hf t ht) (hg t ht))
  simp only [oscillatorEnergy, besselNormalize, besselNormalizeDeriv, Real.one_rpow, one_mul]
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · by_cases h0 : f 1 = 0
    · simp only [h0, mul_zero, add_zero, zero_pow two_ne_zero, zero_add]
      exact sq_pos_of_ne_zero h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)

end OAI.Analysis.Fourier.Radial
end
end WrapFile0140

noncomputable section WrapFile1775
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {X Y W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coe_partial_fderiv_of_slice
    (L : Y →L[ℝ] W) (Q : ℝ × X → Y) (F : X → W) (M : X →L[ℝ] W) (x : X)
    (hQ : DifferentiableAt ℝ Q (0,x)) (hF : HasFDerivAt F M x)
    (he : ∀ y, L (Q (0,y)) = F y) :
    L.comp ((fderiv ℝ Q (0,x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) = M := by
  have hi : HasFDerivAt (fun y : X => ((0:ℝ),y)) (ContinuousLinearMap.inr ℝ ℝ X) x := by
    change HasFDerivAt (fun y : X => ((0:ℝ),y))
      ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id x)
  have hs := hQ.hasFDerivAt.comp x hi
  have hl := L.hasFDerivAt.comp x hs
  have hfun : (fun y : X => L (Q (0,y))) = F := funext he
  change HasFDerivAt (fun y : X => L (Q (0,y))) _ x at hl
  rw [hfun] at hl
  exact hl.unique hF

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_affine_map_sub
    (L : X →L[ℝ] Y) (F : Y → W) (a : Y) (c : W) (x : X)
    (hF : DifferentiableAt ℝ F (a+L x)) :
    HasFDerivAt (fun y => F (a+L y)-c) ((fderiv ℝ F (a+L x)).comp L) x :=
  (hF.hasFDerivAt.comp x (L.hasFDerivAt.const_add a)).sub_const c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_affine_factorization
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (M : Z →L[ℝ] Y) (L : X →L[ℝ] Y) (pin : X →L[ℝ] Z)
    (F : Y → W) (a : Y) (c : W) (x : X) (g : Z)
    (hML : M.comp pin = L) (hbase : a+L x=M g)
    (hF : DifferentiableAt ℝ F (M g)) :
    HasFDerivAt (fun y => F (a+L y)-c) ((fderiv ℝ (F ∘ M) g).comp pin) x := by
  have hm : HasFDerivAt (F ∘ M) ((fderiv ℝ F (M g)).comp M) g :=
    hF.hasFDerivAt.comp g M.hasFDerivAt
  rw [hm.fderiv,ContinuousLinearMap.comp_assoc,hML]
  have ha : DifferentiableAt ℝ F (a+L x) := by rw [hbase]; exact hF
  have hh := hasFDerivAt_affine_map_sub L F a c x ha
  simpa only [hbase] using hh

end OAI.Analysis.PDE.Schauder
end
end WrapFile1775

noncomputable section WrapFile1790
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_affine_factorization
    (M : Z →L[ℝ] Y) (L : X →L[ℝ] Y) (pin : X →L[ℝ] Z)
    (F : Y → W) (G : Z → W) (a : Y) (x : X) (g : Z)
    (hML : M.comp pin = L) (hbase : a+L x = M g)
    (hG : fderiv ℝ G g = (fderiv ℝ F (M g)).comp M) :
    (fderiv ℝ F (a+L x)).comp L = (fderiv ℝ G g).comp pin := by
  rw [hbase,hG,ContinuousLinearMap.comp_assoc,hML]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1790

noncomputable section WrapFile1930
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearization_comp_eq_of_eq
    {F₁ F₂ : Z →L[ℝ] W} {M : Y →L[ℝ] Z} {P : X →L[ℝ] Y}
    {L : X →L[ℝ] Z} {G : Y →L[ℝ] W}
    (hF : F₁ = F₂) (hL : M.comp P = L) (hG : G = F₂.comp M) :
    F₁.comp L = G.comp P := by
  rw [hF, ← hL, hG, ContinuousLinearMap.comp_assoc]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1930

noncomputable section WrapFile1932
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {Z X Y W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coe_parameter_partial_fderiv_of_slice
    (L : Y →L[ℝ] W) (Q : Z × X → Y) (F : X → W) (M : X →L[ℝ] W)
    (z : Z) (x : X)
    (hQ : DifferentiableAt ℝ Q (z,x)) (hF : HasFDerivAt F M x)
    (he : ∀ y, L (Q (z,y)) = F y) :
    L.comp ((fderiv ℝ Q (z,x)).comp (ContinuousLinearMap.inr ℝ Z X)) = M := by
  have hi : HasFDerivAt (fun y : X => (z,y)) (ContinuousLinearMap.inr ℝ Z X) x := by
    change HasFDerivAt (fun y : X => (z,y))
      ((0 : X →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ X)) x
    simpa only [id_eq] using (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  have hs := hQ.hasFDerivAt.comp x hi
  have hl := L.hasFDerivAt.comp x hs
  have hfun : (fun y : X => L (Q (z,y))) = F := funext he
  change HasFDerivAt (fun y : X => L (Q (z,y))) _ x at hl
  rw [hfun] at hl
  exact hl.unique hF

end OAI.Analysis.PDE.Schauder
end
end WrapFile1932

noncomputable section WrapFile0165
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_cos_sin_combination_le (A B r : ℝ) :
    |A * Real.cos r + B * Real.sin r| ≤ |A| + |B| := by
  calc
    _ ≤ |A * Real.cos r| + |B * Real.sin r| := abs_add_le _ _
    _ = |A| * |Real.cos r| + |B| * |Real.sin r| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := by
      gcongr
      · exact Real.abs_cos_le_one r
      · exact Real.abs_sin_le_one r
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_asymptotic_bound {r m F A B C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (h : |r ^ m * F - (A * Real.cos r + B * Real.sin r)| ≤ C / r) :
    |r ^ m * F| ≤ C + |A| + |B| := by
  have hCr : C / r ≤ C := (div_le_self hC hr)
  calc
    _ = |(r ^ m * F - (A * Real.cos r + B * Real.sin r)) +
        (A * Real.cos r + B * Real.sin r)| := by congr 1; ring
    _ ≤ |r ^ m * F - (A * Real.cos r + B * Real.sin r)| +
        |A * Real.cos r + B * Real.sin r| := abs_add_le _ _
    _ ≤ C + (|A| + |B|) := add_le_add (h.trans hCr) (abs_cos_sin_combination_le A B r)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem decay_from_normalized_bound {m M D : ℝ} (hm : 0 ≤ m)
    (hM : 0 ≤ M) (hD : 0 ≤ D) {r F : ℝ} (hr : 0 ≤ r)
    (hsmall : |F| ≤ M) (hlarge : 1 ≤ r → |r ^ m * F| ≤ D) :
    |F| ≤ ((M + D + 1) * (2 : ℝ) ^ m) * (1 + r) ^ (-m) := by
  have hp : 0 < (1 + r) ^ m := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + r), ← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  by_cases h : 1 ≤ r
  · have hrp : 0 < r := by linarith
    have hb : (1 + r) ^ m ≤ (2 : ℝ) ^ m * r ^ m := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hm
    have hn : |F| * r ^ m ≤ D := by
      simpa only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hrp m), mul_comm]
        using hlarge h
    calc
      |F| * (1 + r) ^ m ≤ |F| * ((2 : ℝ) ^ m * r ^ m) := by gcongr
      _ = (|F| * r ^ m) * (2 : ℝ) ^ m := by ring
      _ ≤ D * (2 : ℝ) ^ m := by gcongr
      _ ≤ (M + D + 1) * (2 : ℝ) ^ m := by gcongr; linarith
  · have hb : (1 + r) ^ m ≤ (2 : ℝ) ^ m :=
      Real.rpow_le_rpow (by linarith) (by linarith) hm
    calc
      |F| * (1 + r) ^ m ≤ M * (2 : ℝ) ^ m := mul_le_mul hsmall hb
        (Real.rpow_nonneg (by linarith) _) hM
      _ ≤ (M + D + 1) * (2 : ℝ) ^ m := by gcongr; linarith

end OAI.Analysis.Fourier.Radial
end
end WrapFile0165

noncomputable section WrapFile0267
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularGridBump (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_angularGridBump : ContDiff ℝ ∞ angularGridBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularGridBump_nonneg (x : ℝ) : 0 ≤ angularGridBump x := by
  exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularGridBump_le_one (x : ℝ) : angularGridBump x ≤ 1 := by
  have := Real.smoothTransition.le_one (x + 1)
  have := Real.smoothTransition.nonneg x
  dsimp [angularGridBump]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularGridBump_eq_zero {x : ℝ} (hx : x ≤ -1 ∨ 1 ≤ x) :
    angularGridBump x = 0 := by
  rcases hx with hx | hx
  · simp only [angularGridBump,
      Real.smoothTransition.zero_of_nonpos (show x + 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith), sub_self]
  · simp only [angularGridBump,
      Real.smoothTransition.one_of_one_le (show 1 ≤ x + 1 by linarith),
      Real.smoothTransition.one_of_one_le hx, sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularGridBump_ne_zero {x : ℝ} (hx : angularGridBump x ≠ 0) :
    |x| < 1 := by
  by_contra hn
  have hn := le_of_not_gt hn
  exact hx (angularGridBump_eq_zero (by
    rcases le_abs.mp hn with h | h
    · exact Or.inr h
    · exact Or.inl (by linarith)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_angularGridBump_range (N : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range N, angularGridBump (x - j) =
      Real.smoothTransition (x + 1) - Real.smoothTransition (x - N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, angularGridBump]
    have he : x - (↑(N + 1) : ℝ) + 1 = x - N := by push_cast; ring
    rw [he]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_angularGridBump_fin (M : ℕ) {x : ℝ} (hx : |x| ≤ M) :
    ∑ j : Fin (2 * M + 1), angularGridBump (x - ((j : ℕ) - (M : ℝ))) = 1 := by
  have he (j : ℕ) : x - (j - (M : ℝ)) = (x + M) - j := by ring
  simp_rw [he]
  rw [← Finset.sum_range (fun j : ℕ => angularGridBump (x + M - j)),
    sum_angularGridBump_range]
  have hlo : 1 ≤ x + M + 1 := by have := (abs_le.mp hx).1; linarith
  have hhi : x + M - (↑(2 * M + 1) : ℝ) + 1 ≤ 0 := by
    have := (abs_le.mp hx).2
    push_cast
    linarith
  rw [Real.smoothTransition.one_of_one_le hlo, Real.smoothTransition.zero_of_nonpos hhi]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularGridProduct {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, angularGridBump (x i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_angularGridProduct (d : ℕ) :
    ContDiff ℝ ∞ (angularGridProduct (d := d)) := by
  apply contDiff_prod
  intro i _
  exact contDiff_angularGridBump.comp (contDiff_apply ℝ (fun _ => ℝ) i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularGridProduct_nonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ angularGridProduct x := Finset.prod_nonneg (fun _ _ => angularGridBump_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularGridProduct_ne_zero {d : ℕ} {x : Fin d → ℝ}
    (hx : angularGridProduct x ≠ 0) (i : Fin d) : |x i| < 1 := by
  apply angularGridBump_ne_zero
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_angularGridProduct (d M : ℕ) {x : Fin d → ℝ}
    (hx : ∀ i, |x i| ≤ M) :
    ∑ k : Fin d → Fin (2 * M + 1),
      angularGridProduct (fun i => x i - ((k i : ℕ) - (M : ℝ))) = 1 := by
  unfold angularGridProduct
  dsimp only
  rw [← Fintype.prod_sum (fun i (j : Fin (2 * M + 1)) =>
    angularGridBump (x i - ((j : ℕ) - (M : ℝ))))]
  simp_rw [sum_angularGridBump_fin M (hx _)]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_angularGridProduct_subset (d : ℕ) :
    tsupport (angularGridProduct (d := d)) ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor <;> intro i
  · exact (abs_lt.mp (angularGridProduct_ne_zero hx i)).1.le
  · exact (abs_lt.mp (angularGridProduct_ne_zero hx i)).2.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_angularGridProduct (d : ℕ) :
    HasCompactSupport (angularGridProduct (d := d)) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_angularGridProduct_subset d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularGridSize (R γ : ℝ) : ℕ := ⌈R / γ⌉₊

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularGridCenter {d : ℕ} (R γ : ℝ)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) : ℝ :=
  γ * ((k i : ℕ) - (angularGridSize R γ : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularGrid_card_bound (d : ℕ) {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (Fintype.card (Fin d → Fin (2 * angularGridSize R γ + 1)) : ℝ) ≤
      ((2 * R + 3) / γ) ^ d := by
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hb : (2 * angularGridSize R γ + 1 : ℝ) ≤ (2 * R + 3) / γ := by
    apply (le_div_iff₀ hγ).mpr
    have hm := (mul_le_mul_of_nonneg_right hM hγ.le)
    rw [add_mul, div_mul_cancel₀ _ hγ.ne'] at hm
    nlinarith
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) hb d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularGridCenter_bound {d : ℕ} {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
    |angularGridCenter R γ k i| ≤ R + 1 := by
  have hk : (k i : ℕ) ≤ 2 * angularGridSize R γ := Nat.le_of_lt_succ (k i).isLt
  have hk' : ((k i : ℕ) : ℝ) ≤ 2 * (angularGridSize R γ : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ ((k i : ℕ) : ℝ) := by positivity
  have hd : |((k i : ℕ) : ℝ) - angularGridSize R γ| ≤ angularGridSize R γ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hm := mul_le_mul_of_nonneg_left hM hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at hm
  dsimp [angularGridCenter]
  rw [abs_mul, abs_of_pos hγ]
  exact (mul_le_mul_of_nonneg_left hd hγ.le).trans (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_scaled_angularGridProduct {d : ℕ} {R γ : ℝ} (hγ : 0 < γ)
    {x : Fin d → ℝ} (hx : ∀ i, |x i| ≤ R) :
    ∑ k : Fin d → Fin (2 * angularGridSize R γ + 1),
      angularGridProduct (fun i => (x i - angularGridCenter R γ k i) / γ) = 1 := by
  have he (k : Fin d → Fin (2 * angularGridSize R γ + 1)) (i : Fin d) :
      (x i - angularGridCenter R γ k i) / γ =
        x i / γ - ((k i : ℕ) - (angularGridSize R γ : ℝ)) := by
    dsimp [angularGridCenter]
    field_simp
  simp_rw [he]
  apply sum_angularGridProduct
  intro i
  rw [abs_div, abs_of_pos hγ]
  exact (div_le_div_of_nonneg_right (hx i) hγ.le).trans (Nat.le_ceil _)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0267

noncomputable section WrapFile1954
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_extension_of_local_on {K : Set E} (hK : IsClosed K)
    (u : E → F)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → F, ContDiff ℝ ∞ g ∧ ∀x ∈ K, g x = u x := by
  classical
  choose U hU hxU g hg heq using (fun x : K ↦ hl x x.property)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ,E)) hK U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  refine ⟨fun x ↦ ∑ᶠi : K, ρ i x • g i x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ρ.contDiffAt_finsum (fun i hi ↦
      (hg i).contDiffAt ((hU i).mem_nhds (hρ i hi)))
  · intro x hx
    calc
      (∑ᶠi : K, ρ i x • g i x) = ∑ᶠi : K, ρ i x • u x := by
        apply finsum_congr
        intro i
        by_cases hi : ρ i x = 0
        · simp [hi]
        · rw [heq i x ⟨hx,hρ i (subset_tsupport _ hi)⟩]
      _ = (∑i ∈ ρ.finsupport x, ρ i x) • u x := by
        rw [← ρ.sum_finsupport_smul_eq_finsum x (fun _ _ ↦ u x), Finset.sum_smul]
      _ = u x := by rw [ρ.sum_finsupport x hx,one_smul]

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1954

noncomputable section WrapFile0244
noncomputable section
open scoped ContDiff

namespace OAI.Analysis.Fourier.BesselPotential

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem temperate_fderiv {f : E → F} (hf : f.HasTemperateGrowth) :
    (fderiv ℝ f).HasTemperateGrowth := by
  refine ⟨(contDiff_infty_iff_fderiv.mp hf.1).2, fun n => ?_⟩
  obtain ⟨k,C,hC⟩ := hf.2 (n+1)
  refine ⟨k,C,fun x => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hC x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem temperate_rpow_of_half_lt {f : E → ℝ} (hf : f.HasTemperateGrowth)
    (hpos : ∀ x, 1/2 < f x) (r : ℝ) :
    (fun x => (f x) ^ r).HasTemperateGrowth := by
  let t : Set ℝ := {y | 1/2 < y}
  have ht : Set.range f ⊆ t := by
    rintro _ ⟨x,rfl⟩
    exact hpos x
  have hdiff : ContDiffOn ℝ ∞ (fun x : ℝ => x^r) t :=
    contDiffOn_fun_id.rpow_const_of_ne fun x hx => (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx).ne'
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' (1/2 : ℝ)).uniqueDiffOn
  apply Function.HasTemperateGrowth.comp' ht hunique hdiff _ hf
  intro N
  obtain ⟨k,hk⟩ := exists_nat_ge (max r ((N-r)*Real.log 2/Real.log (3/2)))
  have hk₁ : r ≤ k := le_sup_left.trans hk
  have hk₂ : Real.log 2 * (N-r) ≤ Real.log (3/2) * k := by
    have := le_sup_right.trans hk
    field_simp at this
    grind
  refine ⟨k,∑ k ∈ Finset.range (N+1), ‖Polynomial.eval r (descPochhammer ℝ k)‖,
    by positivity, ?_⟩
  intro n hn x hx
  have hdx : ContDiffAt ℝ n (fun x : ℝ => x^r) x :=
    Real.contDiffAt_rpow_const (Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx).ne')
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hunique hdx hx, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul]
  gcongr 1
  · exact Finset.single_le_sum (f := fun k => ‖Polynomial.eval r (descPochhammer ℝ k)‖)
      (fun _ _ => by positivity)
      (show n ∈ Finset.range (N+1) by grind)
  have hx' : 1/2 < x := hx
  have hx'' : 0 < x := lt_of_lt_of_le (by norm_num) hx'.le
  simp only [Real.norm_eq_abs]
  apply (Real.abs_rpow_le_abs_rpow _ _).trans
  by_cases! h : 0 ≤ r-n
  · have hle : r-n ≤ k := by simpa using hk₁.trans (by simp)
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by simp) h).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) hle)
  have h : 0 < n-r := by grind
  calc
    _ = x^(-(n-r)) := by
      rw [neg_sub]
      congr
      simpa using hx''.le
    _ ≤ (2:ℝ)^(n-r) := by
      simp only [one_div,Set.mem_ofPred_eq,t] at hx
      rw [Real.rpow_neg_eq_inv_rpow]
      gcongr
      exact ((inv_lt_comm₀ hx'' (by norm_num)).mpr hx).le
    _ = Real.exp (Real.log 2 * (n-r)) := by
      rw [Real.rpow_def_of_pos]
      norm_num
    _ ≤ Real.exp (Real.log (3/2) * k) := by
      gcongr 1
      apply le_trans _ hk₂
      gcongr
    _ ≤ (3/2)^k := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos]
      norm_num
    _ ≤ _ := by
      gcongr
      grind

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem temperate_log_of_one_le {f : E → ℝ} (hf : f.HasTemperateGrowth)
    (hpos : ∀ x, 1 ≤ f x) :
    (fun x => Real.log (f x)).HasTemperateGrowth := by
  have hne (x : E) : f x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hpos x))
  have hinv : (fun x => (f x)⁻¹).HasTemperateGrowth := by
    simpa only [Real.rpow_neg_one] using
      temperate_rpow_of_half_lt hf (fun x => lt_of_lt_of_le (by norm_num) (hpos x)) (-1)
  have hd : fderiv ℝ (fun x => Real.log (f x)) =
      fun x => (f x)⁻¹ • fderiv ℝ f x := by
    funext x
    exact ((hf.1.differentiable (by simp) x).hasFDerivAt.log (hne x)).fderiv
  have hdtemp : (fderiv ℝ (fun x => Real.log (f x))).HasTemperateGrowth := by
    rw [hd]
    exact hinv.smul (temperate_fderiv hf)
  obtain ⟨k,C,hC⟩ := hf.2 0
  apply Function.HasTemperateGrowth.of_fderiv hdtemp
    (fun x => (hf.1.differentiable (by simp) x).log (hne x)) (k := k) (C := C)
  intro x
  have hx : 0 ≤ f x := (zero_le_one.trans (hpos x))
  calc
    ‖Real.log (f x)‖ = Real.log (f x) := Real.norm_of_nonneg (Real.log_nonneg (hpos x))
    _ ≤ f x := Real.log_le_self hx
    _ ≤ C * (1+‖x‖)^k := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_of_nonneg hx] using hC x

end OAI.Analysis.Fourier.BesselPotential
end
end WrapFile0244
