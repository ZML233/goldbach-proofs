import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Hyperbola

/-
Adapted under Apache-2.0 from xilin3 (Xilin3), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean
Commit 3f6f61a26a5a8a6e840963ca676be046ffff9290.
-/
/- Group the second variable by its gcd with the height, preserving
the original parity sign and product cutoff in every group. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

variable {H h g n X T : ℕ} {ρ σ : ℝ} {J : Finset ℕ} {α β : ℕ → ℝ}

lemma gcd_partition (H : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Ioo 0 H, f r =
    ∑ g ∈ H.divisors, ∑ n ∈ (Ioo 0 (H/g)).filter (fun n => n.Coprime (H/g)), f (g*n) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => p.1*p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨g,n⟩ hm
    obtain ⟨hg,hn⟩ := mem_sigma.mp hm
    obtain ⟨hn0,hlt⟩ := mem_Ioo.mp (mem_filter.mp hn).1
    have hg0 := Nat.pos_of_mem_divisors hg
    exact mem_Ioo.mpr ⟨Nat.mul_pos hg0 hn0,(Nat.mul_lt_mul_of_pos_left hlt hg0).trans_eq
      (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg))⟩
  · rintro ⟨g,n⟩ hm ⟨g',n'⟩ hm' he
    have heq (g n : ℕ) (hg : g ∈ H.divisors) (hc : n.Coprime (H/g)) :
        (g*n).gcd H = g := by
      nth_rw 1 [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)]
      rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
    obtain ⟨hg,hn⟩ := mem_sigma.mp hm
    obtain ⟨hg',hn'⟩ := mem_sigma.mp hm'
    change g*n = g'*n' at he
    have h1 := heq g n hg (mem_filter.mp hn).2
    rw [he,heq g' n' hg' (mem_filter.mp hn').2] at h1
    subst g'
    have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hg) he
    subst n'
    rfl
  · intro r hr
    obtain ⟨hr0,hrH⟩ := mem_Ioo.mp hr
    let g := r.gcd H
    have hg : g ∣ H := Nat.gcd_dvd_right _ _
    have hd : g ∣ r := Nat.gcd_dvd_left _ _
    have hp : 0 < g := Nat.gcd_pos_of_pos_left _ hr0
    have ha := Nat.mul_div_cancel' hd
    have hb := Nat.mul_div_cancel' hg
    have hl : r/g < H/g := Nat.lt_of_mul_lt_mul_left (by rw [ha,hb]; exact hrH)
    exact ⟨⟨g,r/g⟩,mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hg,by omega⟩,
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr0 hd) hp,hl⟩,
      Nat.coprime_div_gcd_div_gcd hp⟩⟩,ha⟩

abbrev quotCut (X g : ℕ) := (X-1)/g

lemma quotCut_lt (hH : 0 < H) (hx : X ≤ H) (he : g*h = H) :
    quotCut X g < h := by
  have hp : 0 < g := Nat.pos_of_dvd_of_pos (show g ∣ H from ⟨h,he.symm⟩) hH
  rw [quotCut,Nat.div_lt_iff_lt_mul hp,mul_comm,he]
  omega

def quotCoeff (h g : ℕ) (β : ℕ → ℝ) (n : ℕ) := if n.Coprime h then β (g*n) else 0

lemma quotCoeff_le (h g : ℕ) {x : ℝ} (hb : ∀ n, |β n| ≤ x) (n) :
    |quotCoeff h g β n| ≤ x := by
  unfold quotCoeff
  split
  · exact hb _
  · rw [abs_zero]; exact (abs_nonneg _).trans (hb 0)

lemma quotCoeff_unit (h g : ℕ) (β : ℕ → ℝ) (n) (hne : quotCoeff h g β n ≠ 0) : n.Coprime h := by
  by_contra ha
  exact hne (ite_eq_right ha)

lemma reindex_inner (hx : X ≤ H) (he : g*h = H) (hg : 0 < g) (hn : 0 < n)
    (α β : ℕ → ℝ) (T : ℕ) (J : Finset ℕ) (ρ : ℝ) (b : Bool) :
    ∑ m ∈ (Ioo 0 H).filter (fun m => g*n*m < X ∧ patBlock ρ H J (H-g*n*m)),
      β (g*n) * far T α m * parity b (H-g*n*m) =
    ∑ m ∈ Ioc T (quotCut X g / n), α m * β (g*n) * marked ρ H J b g (h-m*n) := by
  have hiff (m) (hm : 0 < m) : g*n*m < X ↔ m ≤ quotCut X g / n := by
    rw [quotCut,Nat.le_div_iff_mul_le hn,Nat.le_div_iff_mul_le hg,
      show m*n*g = g*n*m by ring]
    have hp := Nat.mul_pos (Nat.mul_pos hg hn) hm
    omega
  have hsub : Ioc T (quotCut X g / n) ⊆ Ioo 0 H := by
    intro m hm
    obtain ⟨hm0,hm1⟩ := mem_Ioc.mp hm
    have hmp := lt_of_le_of_lt (Nat.zero_le _) hm0
    have hlt := (hiff m hmp).mpr hm1
    exact mem_Ioo.mpr ⟨hmp,(Nat.le_mul_of_pos_left m (Nat.mul_pos hg hn)).trans_lt
      (hlt.trans_le hx)⟩
  rw [sum_filter]
  symm
  refine sum_subset_zero_on_sdiff hsub ?_ ?_
  · intro m hm
    obtain ⟨hm,hnot⟩ := mem_sdiff.mp hm
    split
    · rename_i h
      have hu : m ≤ T := le_of_not_gt fun ht =>
        hnot (mem_Ioc.mpr ⟨ht,(hiff m (mem_Ioo.mp hm).1).mp h.1⟩)
      rw [far,ite_eq_right (not_lt.mpr hu),mul_zero,zero_mul]
    · rfl
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    have hlt := (hiff m ((Nat.zero_le _).trans_lt h1)).mpr h2
    have hsub : g * (h-m*n) = H-g*n*m := by
      rw [Nat.mul_sub_left_distrib,he,show g*(m*n) = g*n*m by ring]
    simp only [marked,mask,hsub,hlt,true_and,far,ite_eq_left h1]
    split <;> ring

lemma reindex_partSum (hH : 0 < H) (hx : X ≤ H) (α β : ℕ → ℝ) (T : ℕ)
    (J : Finset ℕ) (ρ : ℝ) (b : Bool) :
    partSum H X ρ J (conv (far T α) β) (parity b) =
    ∑ g ∈ H.divisors, ∑ n ∈ Ioc 0 (H/g), ∑ m ∈ Ioc T (quotCut X g / n),
      α m * quotCoeff (H/g) g β n * marked ρ H J b g (H/g-m*n) := by
  unfold partSum
  rw [conv_comm,sum_conv_filter hx _ _ (fun n => parity b (H-n)),gcd_partition]
  refine sum_congr rfl fun g hg => ?_
  have hp := Nat.pos_of_mem_divisors hg
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hy := quotCut_lt hH hx he
  have hs : (Ioo 0 (H/g)).filter (fun n => n.Coprime (H/g)) ⊆ Ioc 0 (H/g) :=
    fun _ hn => mem_Ioc.mpr ⟨(mem_Ioo.mp (mem_filter.mp hn).1).1,
      (mem_Ioo.mp (mem_filter.mp hn).1).2.le⟩
  refine sum_subset_zero_on_sdiff hs ?_ ?_
  · intro n hn
    obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
    obtain ⟨hn0,hle⟩ := mem_Ioc.mp hn
    rcases hle.eq_or_lt with h|h
    · subst n
      rw [Nat.div_eq_of_lt hy,Ioc_eq_empty_of_le (Nat.zero_le _),sum_empty]
    · have hc : ¬ n.Coprime (H/g) := fun hcop => hn' (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hn0,h⟩,hcop⟩)
      have hzero : quotCoeff (H/g) g β n = 0 := ite_eq_right hc
      simp [hzero]
  · intro n hn
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    have heq : quotCoeff (H/g) g β n = β (g*n) := ite_eq_left hc
    simp only [heq]
    exact reindex_inner hx he hp (mem_Ioo.mp hn).1 α β T J ρ b

end ReflectedWindow

/- Aggregate the estimates at height H/g. The large-gcd terms use the
reciprocal square-root bound over all divisors, without assuming they
are squarefree. -/
namespace ReflectedWindow

open Filter
variable {H h g T X K : ℕ} {ρ σ E A : ℝ} {β : ℕ → ℝ}

lemma gcd_tail (P : ℝ) (hp : 0 ≤ P) :
    ∀ᶠ H : ℕ in atTop,
      ∑ g ∈ H.divisors.filter (fun g => gcdLimit H < g), ((H/g : ℕ) : ℝ) ≤ saved H P := by
  filter_upwards [eventually_ge_atTop 16, logN_large 4,
    exp_large (1/2) P (by norm_num) hp,
    log_pow_sep (show (1:ℝ)/2 < 3/5 by norm_num) 35 zero_lt_one] with H hH h4 he hsep
  let L := logN H
  have hl : 0 < L := by linarith
  have hl1 : 1 ≤ L := by linarith
  let y := Real.sqrt L
  have hy : 1 ≤ y := by
    unfold y
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hl1 (by norm_num)
  have h2 : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h3 : 35*y ≤ L ^ ((3:ℝ)/5) := by
    unfold y
    rw [Real.sqrt_eq_rpow]
    rwa [one_mul] at hsep
  have h4 : 2 * (L ^ P * Real.exp (16*y))^2 ≤ Real.exp (L ^ ((3:ℝ)/5)) := by
    have h5 : L ^ P ≤ Real.exp y := by unfold y; rwa [Real.sqrt_eq_rpow]
    have h6 : (0:ℝ) ≤ L ^ P * Real.exp (16*y) := by positivity
    refine (mul_le_mul h2 (pow_le_pow_left₀ h6
      (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le) _) (sq_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlow : (2 : ℝ) ≤ Real.exp (L ^ ((3:ℝ)/5)) :=
    h2.trans (Real.exp_le_exp.mpr (by linarith))
  have hG : 1 ≤ gcdLimit H := Nat.le_floor (by push_cast; linarith)
  have h7 : L ^ P * Real.exp (16*y) ≤ Real.sqrt (gcdLimit H : ℝ) := by
    refine Real.le_sqrt (by positivity) (by positivity) |>.mpr ?_
    have hh := Nat.lt_floor_add_one (Real.exp (L ^ ((3:ℝ)/5)))
    unfold gcdLimit
    linarith
  refine (ChowlaLiouvilleTop.sum_gcd_tail_liouville_bound H _ hH hG).trans ?_
  have hgp : 0 < Real.sqrt (gcdLimit H : ℝ) := Real.sqrt_pos.mpr (by positivity)
  change (H : ℝ) / Real.sqrt (gcdLimit H : ℝ) * Real.exp (16*y) ≤ H / L ^ P
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hgp (Real.rpow_pos_of_pos hl P)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg H))

lemma sum_quotients (hH : 16 ≤ H) (s : Finset ℕ) (hs : s ⊆ H.divisors) :
    ∑ g ∈ s, ((H/g : ℕ) : ℝ) ≤ (H : ℝ) * (64 * logN H) := by
  calc
    _ ≤ ∑ g ∈ H.divisors, ((H/g : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ g ∈ H.divisors, (H : ℝ) * (1 / (g : ℝ)) := by
      exact sum_le_sum fun g _ => by rw [mul_one_div]; exact Nat.cast_div_le
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ChowlaLiouvilleTop.sum_all_divisors_inv_le H hH)
        (Nat.cast_nonneg _)

lemma sum_by_gcd (hH : 16 ≤ H) (E A : ℝ) (f : ℕ → ℝ)
    (ht : ∑ g ∈ H.divisors.filter (fun g => gcdLimit H < g), ((H/g : ℕ) : ℝ) ≤
      saved H (A+(E+1)))
    (hgood : ∀ g ∈ H.divisors, g ≤ gcdLimit H → |f g| ≤ 42 * reduced H (H/g) (A+1))
    (hbad : ∀ g ∈ H.divisors, |f g| ≤ logN H ^ E * ((H/g : ℕ) : ℝ) * (1+logN H)) :
    |∑ g ∈ H.divisors, f g| ≤ 2690 * saved H A := by
  let L := logN H
  have h4 : 4 ≤ H := by omega
  have hl := logN_pos h4
  have hl1 : 1 ≤ L := (one_lt_log_of_four_le h4).le
  let S := H.divisors.filter (fun g => gcdLimit H < g)
  let T := H.divisors.filter (fun g => ¬ gcdLimit H < g)
  have ht₁ : ∑ g ∈ S, |f g| ≤ 2 * saved H A := by
    calc
      _ ≤ ∑ g ∈ S, L ^ E * ((H/g : ℕ) : ℝ) * (1+L) :=
        sum_le_sum fun g hg => hbad g (mem_filter.mp hg).1
      _ = L ^ E * (∑ g ∈ S, ((H/g : ℕ) : ℝ)) * (1+L) := by rw [mul_sum,sum_mul]
      _ ≤ L ^ E * saved H (A+(E+1)) * (2*L) := by
        have hx := saved_nonneg h4 (A+(E+1))
        apply mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) (by linarith)
          (by positivity) (by positivity)
      _ = 2 * (L ^ (E+1) * saved H (A+(E+1))) := by
        rw [Real.rpow_add hl E 1,Real.rpow_one]; ring
      _ = _ := by rw [scale_save h4]
  have ht₂ : ∑ g ∈ T, |f g| ≤ 2688 * saved H A := by
    calc
      _ ≤ ∑ g ∈ T, 42 * reduced H (H/g) (A+1) := by
        refine sum_le_sum fun g hg => ?_
        exact hgood g (mem_filter.mp hg).1 (le_of_not_gt (mem_filter.mp hg).2)
      _ = 42 * ((∑ g ∈ T, ((H/g : ℕ) : ℝ)) / L^(A+1)) := by
        unfold reduced
        rw [← mul_sum,← sum_div]
      _ ≤ 42 * ((H : ℝ) * (64*L) / L^(A+1)) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sum_quotients hH T (filter_subset _ _))
            (Real.rpow_pos_of_pos hl _).le) (by norm_num)
      _ = 2688 * (logN H * saved H (A+1)) := by unfold saved L; ring
      _ = _ := by
        have hs := scale_save h4 A 1
        rw [Real.rpow_one] at hs
        rw [hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not H.divisors (fun g => gcdLimit H < g)]
  exact (add_le_add ht₁ ht₂).trans_eq (by ring)

lemma gcd_small (hσ : 0 < σ) :
    ∀ᶠ H : ℕ in atTop, ∀ g ≤ gcdLimit H, ∀ n ≤ truncAt H σ,
      ((g*n : ℕ) : ℝ) ≤ (H : ℝ)^σ := by
  filter_upwards [eventually_ge_atTop 4,exp_power_le (show (3:ℝ)/5 < 1 by norm_num) 1
    (show 0 < σ/2 by positivity)] with H hH h
  intro g hg n hn
  have h0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  rw [one_mul] at h
  have h1 := ((Nat.cast_le (α := ℝ) |>.mpr hg).trans (Nat.floor_le (Real.exp_pos _).le)).trans h
  have h2 := (Nat.cast_le (α := ℝ) |>.mpr hn).trans (Nat.floor_le (by positivity))
  rw [Nat.cast_mul]
  exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq
    (by rw [← Real.rpow_add h0,add_halves])

lemma drop_low (h0 : ∀ n ≤ T, β n = 0) (h Y : ℕ) (α F : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 h, ∑ m ∈ Ioc T (Y/n), α m * β n * F (h-m*n)) =
      hypSum h Y T α β F := by
  symm
  refine sum_subset (Ioc_subset_Ioc (Nat.zero_le _) le_rfl) fun n hn hn' => ?_
  have ht : n ≤ T := le_of_not_gt fun h => hn' (mem_Ioc.mpr ⟨h,(mem_Ioc.mp hn).2⟩)
  simp [h0 n ht]

def Strong (H K : ℕ) (ρ σ E A : ℝ) : Prop :=
  ∀ X ≤ H, ∀ J ∈ patterns ρ H K, ∀ (b : Bool) (β : ℕ → ℝ),
    (∀ n, |β n| ≤ logN H ^ E) → (∀ n : ℕ, (n : ℝ) ≤ (H : ℝ)^σ → β n = 0) →
      |partSum H X ρ J (conv (far (truncAt H σ) (roughMu (thin ρ H))) β) (parity b)| ≤
        2690 * saved H A

set_option maxHeartbeats 700000 in
lemma strong_bound (hGRH : GoldbachQuasiRh.q7f (1/2)) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hE : 0 ≤ E) (hA : 0 < A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, Strong H K ρ σ E A := by
  obtain ⟨K,hK,h⟩ := local_rough hGRH hσ hσ1 hρ hρ1 hE (show 0 < A+1 by linarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop 16,gcd_tail (A+(E+1)) (by linarith),gcd_small hσ]
    with H hb hH ht hg
  intro X hx J hj b β hβ hβ0
  have hp : 0 < H := by omega
  rw [reindex_partSum hp hx]
  refine sum_by_gcd hH E A _ ht ?_ ?_
  · intro g hgd hG
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hgd)
    have h0 (n) (hn : n ≤ truncAt H σ) : quotCoeff (H/g) g β n = 0 := by
      simp [quotCoeff,hβ0 _ (hg g hG n hn)]
    rw [drop_low h0]
    exact hb _ g he hG J hj b _ (quotCoeff_le _ _ hβ) (quotCoeff_unit _ _ _) _
      (quotCut_lt hp hx he)
  · intro g hgd
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hgd)
    let T := truncAt H σ
    let B := quotCoeff (H/g) g β
    let f := marked ρ H J b g
    let z := thin ρ H
    let Y := quotCut X g
    have hsub : |∑ n ∈ Ioc 0 (H/g), ∑ m ∈ Ioc T (Y/n), roughMu z m * B n * f (H/g-m*n)| ≤
        logN H ^ E * ((H/g : ℕ) : ℝ) * (1+logN H) := by
      have hl := logN_pos (by omega : 4 ≤ H)
      have hy := quotCut_lt hp hx he
      have hβ' := quotCoeff_le (H/g) g hβ
      let a := far T (roughMu z)
      have ha (m) : |a m| ≤ 1 := by
        unfold a far
        split
        · exact roughMu_abs _ _
        · simp
      have hh := hyp_size (by omega : 4 ≤ H) (Nat.div_le_self _ _) hy ha hβ'
        (marked_bound ρ H J b g) 0
      refine le_trans (le_of_eq ?_) hh
      apply congrArg abs
      refine sum_congr rfl fun n _ => ?_
      refine sum_subset_zero_on_sdiff (Ioc_subset_Ioc (Nat.zero_le _) le_rfl) ?_ ?_
      · intro m hm
        obtain ⟨hm,hm'⟩ := mem_sdiff.mp hm
        have he' : ¬T < m := fun h => hm' (mem_Ioc.mpr ⟨h,(mem_Ioc.mp hm).2⟩)
        simp [a,far,he']
      · intro m hm
        have htm := (mem_Ioc.mp hm).1
        simp only [a,far,ite_eq_left htm]
        rfl
    exact hsub

end ReflectedWindow
