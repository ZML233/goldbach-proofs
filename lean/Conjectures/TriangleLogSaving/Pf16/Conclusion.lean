import Conjectures.TriangleLogSaving.Pf16.Setup
import Conjectures.TriangleLogSaving.Pf16.Delsarte
import Conjectures.TriangleLogSaving.Pf16.SmallDistance
import Conjectures.TriangleLogSaving.Pf16.Cover
import Conjectures.TriangleLogSaving.Pf16.Separation
import Conjectures.TriangleLogSaving.Pf16.Counting

-- Rich16
noncomputable section
namespace Six
open Filter
open scoped Classical
open PF (E window ip)

private lemma rich_diag {X n : ℕ} (hn : n ∈ E X) (T : Finset ℕ)
    (α β γ : ℕ → ℝ) :
    γ n * row T α β n =
      ∑ x ∈ window X, if x < n then β (n-x) * (α x * vec T γ (n-x) x) else 0 := by
  have hn' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
  unfold row
  rw [Finset.mul_sum]
  calc
    _ = ∑ x ∈ Finset.range n,
        if x < n then β (n-x) * (α x * vec T γ (n-x) x) else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hl := Finset.mem_range.mp hx
      rw [ite_eq_left hl, vec, Nat.add_sub_of_le hl.le]
      by_cases hd : domain x (n-x)
      · rw [ite_eq_left hd, ite_eq_left hd]
        ring
      · simp [hd]
    _ = _ := by
      refine Finset.sum_subset (Finset.range_mono hn'.le) ?_
      intro x _ hx
      exact ite_eq_right (fun h => hx (Finset.mem_range.mpr h))

private lemma rich_shift (X x : ℕ) (T : Finset ℕ) (α β γ : ℕ → ℝ)
    (hs : ∀ n, n ∉ E X → γ n = 0) :
    (∑ n ∈ E X, if x < n then β (n-x) * (α x * vec T γ (n-x) x) else 0) =
      ∑ y ∈ window X, β y * (α x * vec T γ y x) := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ y ∈ (window X).filter (fun y => x+y ∈ E X ∧ 0 < y),
        β y * (α x * vec T γ y x) := by
      refine Finset.sum_bij' (fun n _ => n-x) (fun y _ => x+y) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨he,hx⟩ := Finset.mem_filter.mp hn
        have hu := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rwa [Nat.add_sub_of_le hx.le], by omega⟩
      · intro y hy
        obtain ⟨_,he,hpos⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨he, by omega⟩
      · intro n hn
        exact Nat.add_sub_of_le (Finset.mem_filter.mp hn).2.le
      · intro y _
        exact Nat.add_sub_cancel_left _ _
      · intro n _
        rfl
    _ = _ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro y hy h
      by_cases he : x+y ∈ E X
      · have hz : y = 0 := Nat.eq_zero_of_not_pos
          (fun hp => h (Finset.mem_filter.mpr ⟨hy,he,hp⟩))
        simp [hz, vec, domain]
      · simp [vec, hs _ he]

private lemma rich_sum (X : ℕ) (T : Finset ℕ) (α β γ : ℕ → ℝ)
    (hs : ∀ n, n ∉ E X → γ n = 0) :
    (∑ n ∈ E X, γ n * row T α β n) =
      ∑ y ∈ window X, β y * ip (window X) α (vec T γ y) := by
  calc
    _ = ∑ n ∈ E X, ∑ x ∈ window X,
        if x < n then β (n-x) * (α x * vec T γ (n-x) x) else 0 :=
      Finset.sum_congr rfl (fun _ hn => rich_diag hn T α β γ)
    _ = ∑ x ∈ window X, ∑ y ∈ window X, β y * (α x * vec T γ y x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => rich_shift X x T α β γ hs
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [ip, Finset.mul_sum]

private lemma rich_ip_le (X : ℕ) (T : Finset ℕ) (γ α : ℕ → ℝ)
    (hγ : ∀ n, |γ n| ≤ 1) (hα : ∀ x, |α x| ≤ 1) (y : ℕ) :
    |ip (window X) α (vec T γ y)| ≤ 2*(X:ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ window X, (1:ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h : |vec T γ y x| ≤ 1 := by
        unfold vec
        split
        · simpa [abs_mul, signT] using hγ (x+y)
        · norm_num
      rw [abs_mul]
      exact (mul_le_mul (hα x) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp [window]

private lemma rich_card {X : ℕ} {L : ℝ} (hl : 3 ≤ L)
    (f : ℕ → ℝ) (hf : ∀ y, f y ≤ 2*(X:ℝ))
    (hs : (X:ℝ)^2/L^12 < ∑ y ∈ window X, f y) :
    (X:ℝ)/L^14 ≤ ((window X).filter (fun y => 2*(X:ℝ)/L^14 ≤ f y)).card := by
  have hpos : 0 < L := by linarith
  let Y := (window X).filter (fun y => 2*(X:ℝ)/L^14 ≤ f y)
  have hsub : Y ⊆ window X := Finset.filter_subset _ _
  have hc : ((window X \ Y).card:ℝ) ≤ 2*(X:ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset (s := window X) (t := Y))).trans
      (Finset.card_range _).le
  by_contra! hbad
  have hy : (Y.card:ℝ) ≤ X/L^14 := hbad.le
  apply hs.not_ge
  rw [← Finset.sum_sdiff hsub]
  calc
    _ ≤ (∑ _y ∈ window X \ Y, 2*(X:ℝ)/L^14) + ∑ _y ∈ Y, 2*(X:ℝ) := by
      refine add_le_add (Finset.sum_le_sum fun y h => ?_) (Finset.sum_le_sum fun y _ => hf y)
      obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp h
      exact le_of_not_ge (fun he => hn (Finset.mem_filter.mpr ⟨hw,he⟩))
    _ ≤ 2*(X:ℝ)*(2*(X:ℝ)/L^14) + (X/L^14)*(2*(X:ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
        (mul_le_mul_of_nonneg_right hy (by positivity))
    _ = 6*((X:ℝ)^2/L^14) := by ring
    _ ≤ L^2*((X:ℝ)^2/L^14) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (X:ℝ)^2/L^12 := by field_simp

theorem rich_of_sum :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ T : Finset ℕ, ∀ α β : ℕ → ℝ,
    (∀ x, |α x| ≤ 1) → (∀ y, |β y| ≤ 1) →
    (X:ℝ)^2/(Real.log X)^12 < (∑ n ∈ PF.E X, |row T α β n|) →
    ∃ (γ : ℕ → ℝ) (Y : Finset ℕ), (∀ n, |γ n| ≤ 1) ∧
      (∀ n, 2*X ≤ n → γ n = 0) ∧ Rich X T γ α Y := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 3), eventually_gt_atTop 0] with X hl hx
  intro T α β hα hβ hs
  let γ (n : ℕ) : ℝ := if n ∈ E X then
    (if 0 ≤ row T α β n then 1 else -1) else 0
  have hγ (n : ℕ) : |γ n| ≤ 1 := by unfold γ; split_ifs <;> norm_num
  have hsup (n : ℕ) (hn : n ∉ E X) : γ n = 0 := ite_eq_right hn
  have htail (n : ℕ) (hn : 2*X ≤ n) : γ n = 0 :=
    hsup n fun h => hn.not_gt (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
  let f (y : ℕ) := |ip (window X) α (vec T γ y)|
  have hsum : (X:ℝ)^2/(Real.log X)^12 < ∑ y ∈ window X, f y := by
    apply lt_of_lt_of_le hs
    calc
      _ = ∑ n ∈ E X, γ n * row T α β n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        unfold γ
        rw [ite_eq_left hn]
        split
        next h => rw [abs_of_nonneg h, one_mul]
        next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
      _ = _ := rich_sum X T α β γ hsup
      _ ≤ ∑ y ∈ window X, f y := by
        refine Finset.sum_le_sum fun y _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hβ y)
  refine ⟨γ, (window X).filter (fun y => 2*(X:ℝ)/(Real.log X)^14 ≤ f y),
    hγ, htail, Finset.filter_subset _ _, rich_card hl f (rich_ip_le X T γ α hγ hα) hsum, ?_⟩
  intro y hy
  have hpos : 0 < 2*(X:ℝ) := by positivity
  rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos, one_div, inv_mul_eq_div]
  exact (Finset.mem_filter.mp hy).2

end Six
end

-- Finish16
namespace Six
open Filter
open scoped Classical

private theorem cover_middle16 (X : ℕ) (T Y : Finset ℕ) (γ : ℕ → ℝ)
    (hy : Y ⊆ PF.window X) : ((many X T γ Y).card:ℝ) ≤
      (closePairs X T).card + ((middle X T γ).card:ℝ) := by
  suffices many X T γ Y ⊆ closePairs X T ∪ middle X T γ by
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  rintro ⟨y,z⟩ h
  obtain ⟨hh,h₂⟩ := Finset.mem_filter.mp h
  obtain ⟨hy',hz'⟩ := Finset.mem_product.mp hh
  have h' : (y,z) ∈ PF.window X ×ˢ PF.window X := Finset.mem_product.mpr (show y ∈ PF.window X ∧ z ∈ PF.window X from
    ⟨hy hy',hy hz'⟩)
  rcases lt_or_ge (diff T y z).card (minSize X) with hs|hs
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h',hs⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h',h₂⟩,hs⟩)

theorem combined (hh : HeavyBound)
    (hc : ∀ᶠ X : ℕ in Filter.atTop, ∀ T : Finset ℕ, primes X T → size X T →
      ((closePairs X T).card:ℝ) ≤ (X:ℝ)^2 / big X)
    (hm : ∀ᶠ X : ℕ in Filter.atTop, ∀ T : Finset ℕ, primes X T → size X T →
      ∀ γ : ℕ → ℝ, (∀ n, |γ n| ≤ 1) → (∀ n, 2*X ≤ n → γ n = 0) →
      ((middle X T γ).card:ℝ) ≤ (X:ℝ)^2 / big X)
    (hr : ∀ᶠ X : ℕ in Filter.atTop, ∀ T : Finset ℕ, ∀ α β : ℕ → ℝ,
      (∀ x, |α x| ≤ 1) → (∀ y, |β y| ≤ 1) →
      (X:ℝ)^2/(Real.log X)^12 < (∑ n ∈ PF.E X, |row T α β n|) →
      ∃ (γ : ℕ → ℝ) (Y : Finset ℕ), (∀ n, |γ n| ≤ 1) ∧
        (∀ n, 2*X ≤ n → γ n = 0) ∧ Rich X T γ α Y) : bilinear := by
  unfold HeavyBound at hh
  filter_upwards [hh,hc,hm,hr,eventually_gt_atTop 0] with X he hclose hmid hrich hx
  intro T hp ht α β hα hβ
  by_contra! hn
  obtain ⟨γ,Y,hγ,hzero,hY⟩ := hrich T α β hα hβ hn
  have hup := (cover_middle16 X T Y γ hY.1).trans (add_le_add (hclose T hp ht)
    (hmid T hp ht γ hγ hzero))
  have h := (he T hp ht γ α hγ hα Y hY).trans hup
  rw [mul_div_assoc] at h
  have hpos : (0:ℝ) < (X:ℝ)^2 / big X := by unfold big; positivity
  linarith only [h,hpos]

end Six

-- Full16
namespace Six

theorem complete16 : Goal16 :=
  end16 (rows_of_bilinear (combined heavy_bound close_bound
    (middle_bound far_bound) rich_of_sum))

end Six
