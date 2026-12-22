import Mathlib

theorem Conjectures.Bsd.ClosureProfileRoundingThinning : (by classical exact (∀ {ι : Type*} [Fintype ι] {b : ι → ℝ} {w : ℝ},
          Finset.univ.sum (fun i : ι => max (b i) 0) < w → ∀ i, b i ≤ w) ∧
        (∀ {ι : Type*} [Fintype ι] {b : ι → ℝ} {z : ℝ}, 0 < z →
          z ≤ Finset.univ.sum (fun i : ι => max (b i) 0) →
          ∃ c : ι → ℝ, (∀ i, c i ≤ b i) ∧
            Finset.univ.sum (fun i : ι => max (c i) 0) = z) ∧
        (∀ {ι : Type*} [Fintype ι] (l : Filter ℕ) (hl : Filter.NeBot l)
          {usize : ℝ → ℕ → ℕ} {dsq : ℕ → ℕ} {b : ι → ℝ} {w : ℝ},
          (∀ x : ℝ, Filter.Tendsto (fun D : ℕ => (usize x D : ℝ) / (dsq D : ℝ)) l (nhds (max x 0))) →
          Filter.Tendsto (fun D : ℕ => (dsq D : ℝ)) l Filter.atTop →
          (∀ D : ℕ, 0 < dsq D) →
          Finset.univ.sum (fun i : ι => max (b i) 0) < w →
          ∀ᶠ D in l, Finset.univ.sum (fun i : ι => usize (b i) D) < usize w D)) := by
  constructor
  · intro ι _ b w hsum i
    have hmem : max (b i) 0 ≤ Finset.univ.sum (fun j : ι => max (b j) 0) :=
      Finset.single_le_sum (f := fun j : ι => max (b j) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i)
    linarith [le_max_left (b i) 0]
  constructor
  · intro ι _ b z hz hle
    set S : ℝ := Finset.univ.sum (fun i : ι => max (b i) 0) with hS
    have hSpos : 0 < S := lt_of_lt_of_le hz hle
    have hratio0 : 0 ≤ z / S := div_nonneg (le_of_lt hz) (le_of_lt hSpos)
    have hratio1 : z / S ≤ 1 := (div_le_one hSpos).mpr hle
    refine ⟨fun i => if 0 ≤ b i then (z / S) * b i else b i, ?_, ?_⟩
    · intro i
      by_cases hbi : 0 ≤ b i
      · have h := mul_le_mul_of_nonneg_right hratio1 hbi
        simp only [hbi, if_true] at h ⊢
        simpa using h
      · simp only [hbi, if_false]
        exact le_rfl
    · have hterm : ∀ i : ι, max (if 0 ≤ b i then (z / S) * b i else b i) 0 = (z / S) * max (b i) 0 := by
        intro i
        by_cases hbi : 0 ≤ b i
        · have h1 : 0 ≤ (z / S) * b i := mul_nonneg hratio0 hbi
          simp only [hbi, if_true, max_eq_left h1, max_eq_left hbi]
        · have hneg : b i < 0 := lt_of_not_ge hbi
          simp only [hbi, if_false, max_eq_right (le_of_lt hneg), mul_zero]
      calc
        Finset.univ.sum (fun i : ι => max (if 0 ≤ b i then (z / S) * b i else b i) 0)
            = Finset.univ.sum (fun i : ι => (z / S) * max (b i) 0) := Finset.sum_congr rfl (fun i _ => hterm i)
        _ = (z / S) * Finset.univ.sum (fun i : ι => max (b i) 0) := by rw [Finset.mul_sum]
        _ = (z / S) * S := by rw [hS]
        _ = z := div_mul_cancel₀ z hSpos.ne'
  · intro ι _ l hl usize dsq b w htol htop hpos hsum
    set S : ℝ := Finset.univ.sum (fun i : ι => max (b i) 0) with hS
    have hSnonneg : 0 ≤ S := Finset.sum_nonneg (fun i _ => le_max_right _ _)
    have hwpos : 0 < w := lt_of_le_of_lt hSnonneg hsum
    set δ : ℝ := (w - S) / 2 with hδ
    have hδpos : 0 < δ := by positivity
    have hsumlim : Filter.Tendsto (fun D : ℕ => Finset.univ.sum (fun i : ι => (usize (b i) D : ℝ) / (dsq D : ℝ))) l (nhds S) := by
      have h := tendsto_multiset_sum (s := (Finset.univ : Finset ι).val) (f := fun i : ι => fun D : ℕ => (usize (b i) D : ℝ) / (dsq D : ℝ)) (a := fun i : ι => max (b i) 0) (x := l) (fun i _ => htol (b i))
      have h' : Filter.Tendsto (fun D : ℕ => Finset.univ.sum (fun i : ι => (usize (b i) D : ℝ) / (dsq D : ℝ))) l (nhds (Finset.univ.sum (fun i : ι => max (b i) 0))) := h
      simpa only [hS] using h'
    have hsum_lim : Filter.Tendsto (fun D : ℕ => (Finset.univ.sum (fun i : ι => (usize (b i) D : ℝ))) / (dsq D : ℝ)) l (nhds S) := by
      have hfun : (fun D : ℕ => (Finset.univ.sum (fun i : ι => (usize (b i) D : ℝ))) / (dsq D : ℝ))
          = fun D : ℕ => Finset.univ.sum (fun i : ι => (usize (b i) D : ℝ) / (dsq D : ℝ)) := by
        funext D
        rw [Finset.sum_div]
      rw [hfun]
      exact hsumlim
    have hev1 : ∀ᶠ D in l, (Finset.univ.sum (fun i : ι => (usize (b i) D : ℝ))) / (dsq D : ℝ) < w - δ :=
      hsum_lim.eventually (Iio_mem_nhds (by linarith : S < w - δ))
    have htw : Filter.Tendsto (fun D : ℕ => (usize w D : ℝ) / (dsq D : ℝ)) l (nhds w) := by
      have h := htol w
      rwa [max_eq_left (le_of_lt hwpos)] at h
    have hev2 : ∀ᶠ D in l, w - δ < (usize w D : ℝ) / (dsq D : ℝ) :=
      htw.eventually (Ioi_mem_nhds (by linarith : w - δ < w))
    refine (hev1.and hev2).mono ?_
    rintro D ⟨h1, h2⟩
    have hd : (0 : ℝ) < (dsq D : ℝ) := by exact_mod_cast hpos D
    have hlt : (Finset.univ.sum (fun i : ι => (usize (b i) D : ℝ))) < (usize w D : ℝ) :=
      (div_lt_div_iff_of_pos_right hd).mp (lt_trans h1 h2)
    have hcast : ((Finset.univ.sum (fun i : ι => usize (b i) D) : ℕ) : ℝ) < (usize w D : ℝ) := by
      rw [Nat.cast_sum]
      exact hlt
    exact_mod_cast hcast
