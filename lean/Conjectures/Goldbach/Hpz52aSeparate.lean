import Mathlib
import ResearchSupport.Defs

private theorem dotCompress (J T : Finset ℕ) (v : ℕ → (↥J → ℝ)) (w : ℕ → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) :
    ∃ U ⊆ T, U.card ≤ J.card ∧ ∃ k : ℕ → ℝ,
      (∀ i ∈ U, 0 ≤ k i) ∧ (∑ i ∈ U, k i) ≤ ∑ i ∈ T, w i ∧
      (∑ i ∈ U, k i • v i) = ∑ i ∈ T, w i • v i := by
  classical
  induction T using Finset.strongInduction generalizing w with
  | H T ih =>
    by_cases h : T.card ≤ J.card
    · exact ⟨T, Finset.Subset.rfl, h, w, hw, le_rfl, rfl⟩
    have hn : ¬ LinearIndepOn ℝ v T := by
      intro hli
      have hc := hli.fintype_card_le_finrank
      change Fintype.card ↥T ≤ Module.finrank ℝ (↥J → ℝ) at hc
      rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_coe] at hc
      exact h hc
    rw [linearIndepOn_finset_iff] at hn
    push Not at hn
    obtain ⟨g, hg, i, hi, hgi⟩ := hn
    have hrel : ∃ g : ℕ → ℝ, (∑ i ∈ T, g i • v i) = 0 ∧
        0 ≤ ∑ i ∈ T, g i ∧ ∃ i ∈ T, g i ≠ 0 := by
      by_cases hs : 0 ≤ ∑ i ∈ T, g i
      · exact ⟨g,hg,hs,i,hi,hgi⟩
      · refine ⟨fun i => -g i, ?_, ?_, i,hi,neg_ne_zero.mpr hgi⟩
        · simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
        · rw [Finset.sum_neg_distrib]
          linarith
    obtain ⟨g,hg,hgs,i,hi,hgi⟩ := hrel
    have hpos : ∃ i ∈ T, 0 < g i := by
      by_contra! hh
      have hlt : ∑ i ∈ T, g i < ∑ i ∈ T, (0 : ℝ) :=
        Finset.sum_lt_sum hh ⟨i,hi,lt_of_le_of_ne (hh i hi) hgi⟩
      simp at hlt
      linarith
    let P := T.filter (fun i => 0 < g i)
    obtain ⟨m, hm, hmin⟩ : ∃ m ∈ P, ∀ i ∈ P, w m/g m ≤ w i/g i := by
      apply Finset.exists_min_image P (fun i => w i / g i)
      obtain ⟨i,hi,hgi⟩ := hpos
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,hgi⟩⟩
    have hmT := (Finset.mem_filter.mp hm).1
    have hmg := (Finset.mem_filter.mp hm).2
    let a := w m/g m
    have ha : 0 ≤ a := div_nonneg (hw m hmT) hmg.le
    let u : ℕ → ℝ := fun i => w i-a*g i
    have hum : u m = 0 := by
      dsimp [u,a]
      field_simp
      ring
    have hu (i : ℕ) (hi : i ∈ T) : 0 ≤ u i := by
      dsimp [u]
      by_cases hp : 0 < g i
      · exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (hmin i (Finset.mem_filter.mpr ⟨hi,hp⟩)))
      · have hh := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hp)
        linarith [hw i hi]
    have hus : ∑ i ∈ T.erase m, u i ≤ ∑ i ∈ T, w i := by
      rw [Finset.sum_erase _ (by exact hum)]
      simp only [u, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [mul_nonneg ha hgs]
    have huv : (∑ i ∈ T.erase m, u i • v i) = ∑ i ∈ T, w i • v i := by
      rw [Finset.sum_erase _ (by rw [hum,zero_smul])]
      simp only [u, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hg, smul_zero, sub_zero]
    obtain ⟨U,hUT,hU,k,hk,hks,hkv⟩ :=
      ih (T.erase m) (Finset.erase_ssubset hmT) u (fun i hi => hu i (Finset.mem_of_mem_erase hi))
    exact ⟨U,hUT.trans (Finset.erase_subset _ _),hU,k,hk,hks.trans hus,hkv.trans huv⟩

private theorem denseToSparse (S J : Finset ℕ) (c z : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (B : ℝ)
    (hc : ∀ i ∈ S, 0 < c i)
    (hd : ∃ b : ℕ → ℝ, (∑ i ∈ S, c i * |b i|) ≤ B ∧
      ∀ j ∈ J, (∑ i ∈ S, b i * M i j) = z j) :
    ∃ T ⊆ S, T.card ≤ J.card ∧ ∃ b : ℕ → ℝ,
      (∑ i ∈ T, c i * |b i|) ≤ B ∧
      ∀ j ∈ J, (∑ i ∈ T, b i * M i j) = z j := by
  classical
  obtain ⟨b,hb,hz⟩ := hd
  let s : ℕ → ℝ := fun i => if 0 ≤ b i then 1 else -1
  let v : ℕ → (↥J → ℝ) := fun i j => s i / c i * M i j
  let w : ℕ → ℝ := fun i => c i * |b i|
  have hw (i : ℕ) (hi : i ∈ S) : 0 ≤ w i := mul_nonneg (hc i hi).le (abs_nonneg _)
  have hs (i : ℕ) : |s i| = 1 := by
    dsimp [s]
    split <;> norm_num
  have hsb (i : ℕ) : |b i| * s i = b i := by
    dsimp [s]
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_nonpos (le_of_not_ge h)]
  obtain ⟨T,hTS,hT,k,hk,hks,hkv⟩ := dotCompress J S v w hw
  let b' : ℕ → ℝ := fun i => k i * s i / c i
  have hcost (i : ℕ) (hi : i ∈ T) : c i * |b' i| = k i := by
    dsimp [b']
    rw [abs_div, abs_mul, abs_of_nonneg (hk i hi), hs, abs_of_pos (hc i (hTS hi))]
    have hc0 := ne_of_gt (hc i (hTS hi))
    field_simp [hc0]
  have h1 : ∑ i ∈ T, c i * |b' i| = ∑ i ∈ T, k i :=
    Finset.sum_congr rfl hcost
  refine ⟨T,hTS,hT,b',?_,?_⟩
  · rw [h1]
    exact hks.trans hb
  · intro j hj
    have he := congrFun hkv ⟨j,hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    calc
      ∑ i ∈ T, b' i * M i j = ∑ i ∈ T, k i * v i ⟨j,hj⟩ := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [b',v]
        ring
      _ = ∑ i ∈ S, w i * v i ⟨j,hj⟩ := he
      _ = ∑ i ∈ S, b i * M i j := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [w,v]
        calc
          _ = (|b i| * s i) * M i j := by
            field_simp [ne_of_gt (hc i hi)]
          _ = _ := by rw [hsb i]
      _ = z j := hz j hj

private theorem sepDense (S J : Finset ℕ) (c z : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ i ∈ S, 0 < c i)
    (hn : ¬ ∃ b : ℕ → ℝ, (∑ i ∈ S, c i * |b i|) ≤ B ∧
      ∀ j ∈ J, (∑ i ∈ S, b i * M i j) = z j) :
    ∃ y : ℕ → ℝ, (∀ i ∈ S, |∑ j ∈ J, y j * M i j| ≤ c i) ∧
      B < ∑ j ∈ J, y j * z j := by
  classical
  let X := (↑J : Type) → ℝ
  let row : ℕ → X := fun i j => M i j
  let target : X := fun j => z j
  let F : Set X := {x | ∃ b : ℕ → ℝ, (∑ i ∈ S, c i * |b i|) ≤ B ∧
      ∀ j : ↑J, (∑ i ∈ S, b i * M i j) = x j}
  have hF : Convex ℝ F := by
    intro x hx y hy α β hα hβ hsum
    obtain ⟨bx,hbx,hx⟩ := hx
    obtain ⟨byy,hby,hy⟩ := hy
    refine ⟨fun i => α*bx i + β*byy i,?_,?_⟩
    · calc
        (∑ i ∈ S, c i * |α*bx i + β*byy i|) ≤
            ∑ i ∈ S, (α*(c i * |bx i|) + β*(c i * |byy i|)) := by
          apply Finset.sum_le_sum
          intro i hi
          calc
            _ ≤ c i * (|α*bx i| + |β*byy i|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (hc i hi).le
            _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg hα,abs_of_nonneg hβ]; ring
        _ = α*(∑ i ∈ S, c i * |bx i|) + β*(∑ i ∈ S, c i * |byy i|) := by
          rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
        _ ≤ α*B + β*B := add_le_add (mul_le_mul_of_nonneg_left hbx hα) (mul_le_mul_of_nonneg_left hby hβ)
        _ = B := by rw [← add_mul,hsum,one_mul]
    · intro j
      change (∑ i ∈ S, (α*bx i+β*byy i)*M i j) = α*x j + β*y j
      rw [← hx j, ← hy j, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
  have hzero : (0 : X) ∈ F := by
    refine ⟨fun _ => 0,?_,?_⟩
    · simpa using hB
    · intro j
      change (∑ i ∈ S, (0:ℝ) * M i j) = 0
      simp
  have hver (i : ℕ) (hi : i ∈ S) (a : ℝ) (ha : c i * |a| ≤ B) : a • row i ∈ F := by
    refine ⟨fun k => if k=i then a else 0, ?_, ?_⟩
    · simpa [apply_ite, hi, mul_ite] using ha
    · intro j
      change (∑ k ∈ S, (if k=i then a else 0)*M k j) = a*M i j
      simp [ite_mul,hi]
  let K : Set X := {0} ∪ (Set.range (fun i : ↑S => (B/c i) • row i) ∪ Set.range (fun i : ↑S => (-(B/c i)) • row i))
  have hfin : K.Finite := (Set.finite_singleton _).union ((Set.finite_range _).union (Set.finite_range _))
  have hK : K ⊆ F := by
    intro x hx
    rcases hx with hx | hx
    · have heq : x = 0 := hx
      simpa [heq] using hzero
    · rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · apply hver i i.property
        rw [abs_of_nonneg (div_nonneg hB (hc i i.property).le)]
        field_simp [(hc i i.property).ne'] <;> rfl
      · apply hver i i.property
        rw [abs_neg,abs_of_nonneg (div_nonneg hB (hc i i.property).le)]
        field_simp [(hc i i.property).ne'] <;> rfl
  have hnot : target ∉ F := by
    rintro ⟨b,hcost,hout⟩
    exact hn ⟨b,hcost,fun j hj => hout ⟨j,hj⟩⟩
  have hout : target ∉ convexHull ℝ K := fun h => hnot (convexHull_min hK hF h)
  obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ K) (hfin.isClosed_convexHull ℝ) hout
  have ht0 : 0 < t := by
    simpa using hf 0 (subset_convexHull ℝ K (Or.inl rfl))
  have hft : 0 < f target := ht0.trans ht
  have hbnd (i : ℕ) (hi : i ∈ S) : (B/c i) * |f (row i)| < t := by
    have h1 := hf ((B/c i) • row i) (subset_convexHull ℝ K (Or.inr (Or.inl ⟨⟨i,hi⟩,rfl⟩)))
    have h2 := hf ((-(B/c i)) • row i) (subset_convexHull ℝ K (Or.inr (Or.inr ⟨⟨i,hi⟩,rfl⟩)))
    simp only [map_smul,smul_eq_mul,neg_mul] at h1 h2
    by_cases hpos : 0 ≤ f (row i)
    · rwa [abs_of_nonneg hpos]
    · rw [abs_of_nonpos (le_of_not_ge hpos),mul_neg]
      exact h2
  let C := 1+∑ i ∈ S, |f (row i)|/c i
  have hC : 0 < C := by
    have hh : 0 ≤ ∑ i ∈ S, |f (row i)|/c i :=
      Finset.sum_nonneg (fun i hi => div_nonneg (abs_nonneg _) (hc i hi).le)
    dsimp [C]
    linarith
  let scale := if B=0 then C else t/B
  have hl : 0 < scale := by
    dsimp [scale]
    split
    · exact hC
    · exact div_pos ht0 (lt_of_le_of_ne hB (Ne.symm ‹B ≠ 0›))
  have hrows (i : ℕ) (hi : i ∈ S) : |f (row i)|/scale ≤ c i := by
    rw [div_le_iff₀ hl]
    by_cases hzeroB : B=0
    · rw [show scale=C by simp [scale,hzeroB]]
      have hiC : |f (row i)|/c i ≤ C := by
        have hh := Finset.single_le_sum (f := fun i => |f (row i)|/c i)
          (fun j hj => div_nonneg (abs_nonneg _) (hc j hj).le) hi
        dsimp [C]
        linarith
      exact (div_le_iff₀ (hc i hi)).mp hiC |>.trans_eq (mul_comm C (c i))
    · rw [show scale=t/B by simp [scale,hzeroB]]
      have hbpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hzeroB)
      have hh := hbnd i hi
      rw [div_mul_eq_mul_div] at hh
      have hmul := (div_lt_iff₀ (hc i hi)).mp hh
      apply le_of_lt
      rw [← mul_div_assoc,lt_div_iff₀ hbpos]
      nlinarith
  have htar : B < f target/scale := by
    rw [lt_div_iff₀ hl]
    by_cases hzeroB : B=0
    · simpa [hzeroB] using hft
    · have hbpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hzeroB)
      rw [show scale=t/B by simp [scale,hzeroB], mul_div_cancel₀ _ hzeroB]
      exact ht
  let y : ℕ → ℝ := fun j => if hj : j∈J then f (Pi.single (⟨j,hj⟩ : ↑J) 1)/scale else 0
  have hlin (x : X) : (∑ j : ↑J, f (Pi.single j 1) * x j) = f x := by
    have hvec : (∑ j : ↑J, x j • Pi.single j (1:ℝ)) = x := by
      ext j
      simp [Pi.single_apply]
    calc
      _ = f (∑ j : ↑J, x j • Pi.single j (1:ℝ)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = f x := by rw [hvec]
  have hlin' (g : ℕ → ℝ) : (∑ j ∈ J, y j * g j) = f (fun j : ↑J => g j)/scale := by
    rw [← Finset.sum_attach J]
    change (∑ j : ↑J, y j * g j) = _
    have hy (j : ↑J) : y j = f (Pi.single j 1)/scale := by simp [y,j.property]
    simp only [hy, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hlin]
  refine ⟨y,?_,?_⟩
  · intro i hi
    rw [hlin',abs_div,abs_of_pos hl]
    exact hrows i hi
  · rw [hlin']
    exact htar


theorem Conjectures.Goldbach.Hpz52aSeparate : by
  classical
  exact
    ∀ (S J : Finset ℕ) (c z : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (B : ℝ),
      0 ≤ B → (∀ i ∈ S, 0 < c i) →
      (¬ ∃ T ⊆ S, T.card ≤ J.card ∧ ∃ b : ℕ → ℝ,
        (∑ i ∈ T, c i * |b i|) ≤ B ∧
        ∀ j ∈ J, (∑ i ∈ T, b i * M i j) = z j) →
      ∃ y : ℕ → ℝ, (∀ i ∈ S, |∑ j ∈ J, y j * M i j| ≤ c i) ∧
        B < ∑ j ∈ J, y j * z j := by
  classical
  intro S J c z M B hB hc hn
  apply sepDense S J c z M B hB hc
  intro hd
  exact hn (denseToSparse S J c z M B hc hd)
