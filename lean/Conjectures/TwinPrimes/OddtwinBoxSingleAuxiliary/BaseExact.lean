import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseDefs

namespace BoxBase
open OddCarrier Polynomial Finset
open OddGoldbach OddGoldbach.Critical DswCartierPellet DswLeastPrime
open UniqueFactorizationMonoid (normalizedFactors squarefree_iff_nodup_normalizedFactors)
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

-- 沿用 DswLeastPrimeSignedBand.Setup 的两次求和重排，保留每个除式的权重。
theorem Z_real_eq_sum_marks (W : Poly → ℝ) {u U : ℝ} {y n : ℕ} {h G : Poly} (hn : 0 < n) (hU : U < 1 / 2)
    (hG : G ∈ monics n) (hsq : Squarefree G) (hr : OddGoldbach.rough y G) (hcop : IsCoprime G h) :
    BoxBase.Z_real W u U n G =
      ∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
        W D * OddGoldbach.μ (G /ₘ D) := by
  obtain ⟨hGm, hGd⟩ := mem_monics.mp hG
  set T := (dswUpto n).filter fun D =>
    D ∣ G ∧ u * (n : ℝ) ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ U * (n : ℝ)
  have hmaps : ∀ D ∈ T, D.natDegree ∈ degRange u U n := by
    intro D hD
    obtain ⟨hDup, _, hlo, hhi⟩ := mem_filter.mp hD
    obtain ⟨_, hDdeg⟩ := mem_dswUpto_iff.mp hDup
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hlo, hhi⟩
  have hfib : ∀ u' ∈ degRange u U n,
      T.filter (fun D => D.natDegree = u') = (Slice.marks y u' h).filter (· ∣ G) := by
    intro u' hu'
    obtain ⟨hu'r, hlo, hhi⟩ := mem_filter.mp hu'
    ext D
    simp only [T, Slice.marks, Pattern.Degree.mem_modelSet, mem_filter, mem_dswUpto_iff]
    constructor
    · rintro ⟨⟨⟨hDm, _⟩, hDdvd, _, _⟩, hDdeg⟩
      have hDr : OddGoldbach.rough y D := fun P hP hPD => hr P hP (hPD.trans hDdvd)
      have hDsq : Squarefree D := Squarefree.squarefree_of_dvd hDdvd hsq
      have hDnodup : (normalizedFactors D).Nodup :=
        (squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp hDsq
      have hDcop : IsCoprime D h := hcop.of_isCoprime_of_dvd_left hDdvd
      exact ⟨⟨⟨hDm, hDdeg, hDr, hDnodup⟩, hDcop⟩, hDdvd⟩
    · rintro ⟨⟨⟨hDm, hDdeg, _, _⟩, _⟩, hDdvd⟩
      have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp hu'r)
      exact ⟨⟨⟨hDm, by omega⟩, hDdvd, by rwa [hDdeg], by rwa [hDdeg]⟩, hDdeg⟩
  unfold BoxBase.Z_real
  change ∑ D ∈ T, _ = _
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun u' hu' => ?_
  rw [hfib u' hu']
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hDmark, hDdvd⟩ := mem_filter.mp hD
  have hDm : D.Monic := (Slice.marks_monic hDmark).1
  rw [div_eq_divByMonic_of_dvd hDm hDdvd]
  obtain ⟨Y, hGY⟩ := hDdvd
  have hdiv : G /ₘ D = Y := by rw [hGY, mul_divByMonic_cancel_left Y hDm]
  rw [hdiv]
  have hYm : Y.Monic := hDm.of_mul_monic_left (hGY ▸ hGm)
  have hsqY : Squarefree Y := Squarefree.squarefree_of_dvd ⟨D, by rw [mul_comm, ← hGY]⟩ hsq
  have hnodupY : (normalizedFactors Y).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hYm.ne_zero).mp hsqY
  unfold OddGoldbach.μ
  rw [ite_eq_left hnodupY]

theorem exact_cell_eq_target (W : Poly → ℝ) {d u U : ℝ} {y n : ℕ} {a : 𝓚} {h : Poly}
    (hn : 0 < n) (hd0 : 0 < d) (hd1 : d < 1) (hU : U < 1 / 2)
    (ha : a ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (f : Multiset ℕ → ℝ) :
    BoxBase.targetRealSum W d u U y n a h f =
      ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n,
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * (W D * OddGoldbach.μ Y) else 0 := by
  have hrhs_fib :
      ∀ v ∈ primeDegRange d y n, ∀ u' ∈ degRange u U n,
        (∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * (W D * OddGoldbach.μ Y) else 0) =
        ∑ F ∈ monics n,
          let G := dswG a h F
          if dswRough y (F * G) then
            (∑ E ∈ (Slice.outer v h).filter (· ∣ F), shareW d n f v (F /ₘ E)) *
            (∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), W D * OddGoldbach.μ (G /ₘ D))
          else 0 := by
    intro v hv u' hu'
    have hvn : v ≤ n := le_of_lt (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu').1)
    have hstep1 :
        ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
          (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * (W D * OddGoldbach.μ Y) else 0) =
          ∑ F ∈ monics n,
            if E ∣ F ∧ D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
            then shareW d n f v (F /ₘ E) * (W D * OddGoldbach.μ (dswG a h F /ₘ D)) else 0 := by
      intro E hE D hD
      have hEm : monicAt v E := Slice.outer_monic hE
      have hDm : monicAt u' D := Slice.marks_monic hD
      have hinner : ∀ X ∈ monics (n - v),
          (∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * (W D * OddGoldbach.μ Y) else 0) =
          if D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
          then shareW d n f v X * (W D * OddGoldbach.μ (dswG a h (E * X) /ₘ D)) else 0 := by
        intro X hX
        have hEX : E * X ∈ monics n := by
          rw [mem_monics] at hX ⊢
          have hm := monicAt_mul hEm hX
          rwa [Nat.add_sub_of_le hvn] at hm
        have hG : dswG a h (E * X) ∈ monics n := G_mem_monics hh_top hEX
        by_cases hcond : D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
        · rw [ite_eq_left hcond]
          obtain ⟨⟨Y₀, hGY₀⟩, hrEXG⟩ := hcond
          have hY₀m : Y₀ ∈ monics (n - u') := by
            rw [mem_monics] at hG ⊢
            have hmY : Y₀.Monic := hDm.1.of_mul_monic_left (hGY₀ ▸ hG.1)
            have hdeg := hG.2
            rw [hGY₀, natDegree_mul hDm.1.ne_zero hmY.ne_zero, hDm.2] at hdeg
            exact ⟨hmY, by omega⟩
          have hdivY : dswG a h (E * X) /ₘ D = Y₀ := by
            rw [hGY₀, mul_divByMonic_cancel_left Y₀ hDm.1]
          rw [sum_eq_single_of_mem Y₀ hY₀m]
          · rw [hdivY, ite_eq_left ⟨hGY₀, hGY₀ ▸ hrEXG⟩]
          · intro Y _ hne
            exact ite_eq_right fun hc => hne (mul_left_cancel₀ hDm.1.ne_zero (hc.1.symm.trans hGY₀))
        · rw [ite_eq_right hcond]
          refine sum_eq_zero fun Y _ => ite_eq_right fun hc => hcond ?_
          have hGeq : dswG a h (E * X) = D * Y := hc.1
          exact ⟨⟨Y, hGeq⟩, hGeq.symm ▸ hc.2⟩
      rw [sum_congr rfl hinner]
      let g : Poly → Poly := fun X => E * X
      have hginj : Function.Injective g := fun X₁ X₂ he => mul_left_cancel₀ hEm.1.ne_zero he
      have hgmaps : (monics (n - v)).image g = (monics n).filter (E ∣ ·) := by
        ext F
        simp only [mem_image, mem_filter, g]
        constructor
        · rintro ⟨X, hX, rfl⟩
          have hEX : E * X ∈ monics n := by
            rw [mem_monics] at hX ⊢
            have hm := monicAt_mul hEm hX
            rwa [Nat.add_sub_of_le hvn] at hm
          exact ⟨hEX, dvd_mul_right E X⟩
        · rintro ⟨hF, ⟨X, rfl⟩⟩
          have hXm : X ∈ monics (n - v) := by
            rw [mem_monics] at hF ⊢
            have hmX : X.Monic := hEm.1.of_mul_monic_left hF.1
            have hdeg := hF.2
            rw [natDegree_mul hEm.1.ne_zero hmX.ne_zero, hEm.2] at hdeg
            exact ⟨hmX, by omega⟩
          exact ⟨X, hXm, rfl⟩
      have hsum_img :
          (∑ X ∈ monics (n - v),
            if D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
            then shareW d n f v X * (W D * OddGoldbach.μ (dswG a h (E * X) /ₘ D)) else 0) =
          ∑ F ∈ (monics n).filter (E ∣ ·),
            if D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
            then shareW d n f v (F /ₘ E) * (W D * OddGoldbach.μ (dswG a h F /ₘ D)) else 0 := by
        rw [← hgmaps, sum_image (fun X₁ _ X₂ _ he => hginj he)]
        refine sum_congr rfl fun X _ => ?_
        simp only [g, mul_divByMonic_cancel_left X hEm.1]
      rw [hsum_img, sum_filter]
      refine sum_congr rfl fun F _ => ?_
      by_cases hEF : E ∣ F <;> simp [hEF]
    have hsum1 :
        (∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * (W D * OddGoldbach.μ Y) else 0) =
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h, ∑ F ∈ monics n,
          if E ∣ F ∧ D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
          then shareW d n f v (F /ₘ E) * (W D * OddGoldbach.μ (dswG a h F /ₘ D)) else 0 :=
      sum_congr rfl fun E hE => sum_congr rfl fun D hD => hstep1 E hE D hD
    rw [hsum1]
    simp_rw [sum_comm (s := Slice.marks y u' h) (t := monics n)]
    rw [sum_comm (s := Slice.outer v h) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      simp_rw [mul_sum, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      by_cases hEF : E ∣ F
      · rw [ite_eq_left hEF]
        refine sum_congr rfl fun D _ => ?_
        by_cases hDG : D ∣ dswG a h F <;> simp [hr, hEF, hDG]
      · rw [ite_eq_right hEF]
        exact sum_eq_zero fun D _ => ite_eq_right fun hc => hEF hc.1
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun E _ => sum_eq_zero fun D _ => ite_eq_right fun hc => hr hc.2.2
  have houter :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n,
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * (W D * OddGoldbach.μ Y) else 0) =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if dswRough y (F * G) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
            W D * OddGoldbach.μ (G /ₘ D))
        else 0 := by
    rw [sum_congr rfl fun v hv => sum_congr rfl fun u' hu' => hrhs_fib v hv u' hu']
    simp_rw [sum_comm (s := degRange u U n) (t := monics n)]
    rw [sum_comm (s := primeDegRange d y n) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun v _ => sum_eq_zero fun u' _ => ite_eq_right hr
  rw [houter]
  unfold BoxBase.targetRealSum
  refine sum_congr rfl fun F hF => ?_
  by_cases hr : dswRough y (F * dswG a h F)
  · rw [ite_eq_left hr]
    obtain ⟨hsqFG, hroughFG⟩ := (dswRough_iff y (F * dswG a h F)).mp hr
    obtain ⟨hcopFh, hcopGh, _, hsqF, hsqG⟩ := coprime_of_squarefree_mul_affine ha hsqFG
    have hroughF : OddGoldbach.rough y F :=
      fun P hP hPF => hroughFG P hP (dvd_mul_of_dvd_left hPF _)
    have hroughG : OddGoldbach.rough y (dswG a h F) :=
      fun P hP hPG => hroughFG P hP (dvd_mul_of_dvd_right hPG _)
    have hG : dswG a h F ∈ monics n := G_mem_monics hh_top hF
    have hZ := BoxBase.Z_real_eq_sum_marks (u := u) W hn hU hG hsqG hroughG hcopGh
    have hfiltE : ∀ v, (Slice.outer v h).filter (· ∣ F) = (primes v).filter (· ∣ F) := by
      intro v
      ext E
      simp only [Slice.outer, mem_filter]
      exact ⟨fun ⟨⟨hE, _⟩, hd⟩ => ⟨hE, hd⟩,
        fun ⟨hE, hd⟩ => ⟨⟨hE, hcopFh.of_isCoprime_of_dvd_left hd⟩, hd⟩⟩
    simp_rw [hfiltE]
    rw [pluck_sum_eq hd0 hd1 hF hsqF hroughF f, ← hZ]
    by_cases hex : ∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ)
    · rw [ite_eq_left ⟨hr, hex⟩, ite_eq_left hex]
    · rw [ite_eq_right (fun hc => hex hc.2), ite_eq_right hex, zero_mul]
  · rw [ite_eq_right (fun hc => hr hc.1), ite_eq_right hr]

end BoxBase
