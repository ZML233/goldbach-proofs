import Conjectures.LonelyRunner.TopHalfBlockGapAndFullPeriodGcd.Defs

namespace LRTop

theorem unitSafe {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (IH : ∀ M, 2 ≤ M → M ≤ n → Prim M) (w : Fin k → ℕ)
    (hw : StrictMono w) (hp : ∀ i, 0 < w i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / ((k : ℝ) + 1) ≤ rho ((w i : ℝ) * t) := by
  classical
  let d := Finset.univ.gcd w
  let v := fun i => w i / d
  have hd : 0 < d := Nat.pos_of_ne_zero <| Finset.gcd_ne_zero_iff.mpr
    ⟨⟨0, hk⟩, Finset.mem_univ _, (hp _).ne'⟩
  have mulv (i) : d * v i = w i := Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have vpos (i) : 0 < v i := by
    have := hp i
    rw [← mulv i] at this
    exact Nat.pos_of_mul_pos_left this
  have vmono : StrictMono v := by
    intro i j h
    exact lt_of_mul_lt_mul_left (by simpa only [mulv] using hw h : d * v i < d * v j) (Nat.zero_le d)
  have prim : Finset.univ.gcd v = 1 := by
    have e := Finset.gcd_mul_left (s := Finset.univ) (f := v) (a := d)
    simp only [mulv, normalize_eq] at e
    apply Nat.eq_of_mul_eq_mul_left hd
    simpa only [mul_one] using e.symm
  obtain ⟨t, ht, good⟩ := IH (k + 1) (by omega) (by omega) v vmono vpos prim
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨t / d, div_pos ht hdR, fun i => ?_⟩
  have e : (w i : ℝ) * (t / d) = (v i : ℝ) * t := by
    rw [← mulv i, Nat.cast_mul]; field_simp <;> ring
  rw [e]
  simpa only [Nat.cast_add, Nat.cast_one] using good i

private theorem rho_shift (x y : ℝ) : rho x - |y-x| ≤ rho y := by
  have h := round_le x (round y)
  have g := abs_sub_le x y ((round y : ℤ) : ℝ)
  rw [abs_sub_round_eq_min] at h
  rw [abs_sub_round_eq_min, abs_sub_comm x y] at g
  unfold rho
  linarith

theorem bottomInterval {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (IH : ∀ M, 2 ≤ M → M ≤ n → Prim M) (w : Fin n → ℕ)
    (hw : StrictMono w) (hp : ∀ i, 0 < w i) (kp : Fin n) (hkp : kp.val + 1 = k) :
    ∃ a b : ℝ, 0 < a ∧
      b - a = 2 * ((n : ℝ) - k) / (((k : ℝ) + 1) * ((n : ℝ) + 1) * (w kp : ℝ)) ∧
      ∀ t ∈ Set.Icc a b, ∀ i : Fin n, i.val < k → 1 / ((n : ℝ) + 1) ≤ rho ((w i : ℝ) * t) := by
  let inc := Fin.castLE hkn.le
  obtain ⟨s, hs, good⟩ := unitSafe hk hkn IH (w ∘ inc)
    (hw.comp (Fin.strictMono_castLE hkn.le)) (fun i => hp _)
  let c := s + 1
  let d := (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) / w kp
  have hK : 0 < (k : ℝ) + 1 := by positivity
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hW : 0 < (w kp : ℝ) := by exact_mod_cast hp kp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hknR : (k : ℝ) < n := by exact_mod_cast hkn
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (by gcongr)) hW.le
  have hW1 : (1 : ℝ) ≤ w kp := by exact_mod_cast hp kp
  have dW : d * w kp = 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := div_mul_cancel₀ _ hW.ne'
  have hd1 : d < 1 := by
    have h1 : 1 / ((k : ℝ) + 1) < 1 := (div_lt_one hK).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hW1 hd, one_div_pos.mpr hN]
  refine ⟨c-d, c+d, by dsimp [c]; linarith, ?_, ?_⟩
  · dsimp [d]; field_simp <;> ring
  · intro t ht i hik
    have hwi : (w i : ℝ) ≤ w kp := by
      exact_mod_cast hw.monotone (show i ≤ kp from Fin.le_iff_val_le_val.mpr (by omega))
    have hpow : (0 : ℝ) ≤ w i := by positivity
    have center : 1 / ((k : ℝ) + 1) ≤ rho ((w i : ℝ) * c) := by
      have e : (w i : ℝ) * c = (w i : ℝ) * s + (w i : ℤ) := by simp [c, mul_add]
      rw [e]
      simpa [rho, inc, Function.comp_def] using good ⟨i.val,hik⟩
    have near : |t-c| ≤ d := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := rho_shift ((w i : ℝ) * c) ((w i : ℝ) * t)
    rw [← mul_sub, abs_mul, abs_of_nonneg hpow] at h
    have hbound := mul_le_mul hwi near (abs_nonneg (t-c)) (le_trans hpow hwi)
    nlinarith

end LRTop
