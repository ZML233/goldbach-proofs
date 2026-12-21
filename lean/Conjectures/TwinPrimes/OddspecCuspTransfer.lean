import Conjectures.TwinPrimes.OddspecCenteredPlancherel
import Conjectures.TwinPrimes.OddspecCuspFourier

private theorem restoreMean {ι : Type} [Fintype ι] (w : ι → ℂ) (N : ℝ)
    (hN : 0 < N) (hc : (Fintype.card ι : ℝ) = N) :
    N * (∑ z, ‖w z - (∑ x, w x) / (N : ℂ)‖ ^ 2) + ‖∑ z, w z‖ ^ 2 =
      N * ∑ z, ‖w z‖ ^ 2 := by
  let m := (∑ x, w x) / (N : ℂ)
  have hs : ∑ x, w x = N • m := by
    rw [Complex.real_smul]
    unfold m
    rw [mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]
  have hv : (∑ z, ‖w z - m‖ ^ 2) = (∑ z, ‖w z‖ ^ 2) - N * ‖m‖ ^ 2 := by
    simp_rw [norm_sub_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      hs, real_inner_smul_self_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    ring
  change N * (∑ z, ‖w z - m‖ ^ 2) + ‖∑ z, w z‖ ^ 2 = _
  rw [hv, hs, norm_smul, Real.norm_of_nonneg hN.le]
  ring

theorem Conjectures.TwinPrimes.OddspecCuspTransfer : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let U : Polynomial F → Polynomial F → Polynomial F → Polynomial F → ℂ := fun c H m l =>
        ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV _ x * mkV _ y - H then resChar c (m * mkV _ x + l * mkV _ y) else 0
      let dig := fun (k : ℕ) (c a : Polynomial F) (t : Fin k) =>
        ((Polynomial.X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree-1)
      let T := fun (Q H : Polynomial F) (d i j : ℕ) (f : (Fin j → F) → ℂ) (v : Fin i → F) =>
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
          ∑ a : Fin d → F, ∑ e : Fin d → F,
            if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
            then f (dig j (mkM d c) (mkV d e)) else 0
(∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            let y := T (mkM r Q) H d i j f
            let mean := (∑ v, y v) / (q : ℂ)^i
            (∑ v, ‖y v - mean‖^2) ≤
              C * q ^ (2 * (d : ℝ) - (i : ℝ) - (j : ℝ) +
                ((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ) + 2 * ε * (d : ℝ)) *
                  ∑ l : Fin j → F, ‖f l‖ ^ 2) →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              ‖∑ l : Fin j → F,
                (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  U (mkM d c) H (mkV i m) (mkV j l)) * f l‖ ^ 2) ≤
            C * q ^ (2 * ((d : ℝ) +
              (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
              ∑ l : Fin j → F, ‖f l‖ ^ 2)) := by
  classical
  intro F _ _ ψ ho hp q mkV mkM resChar U dig T hyp ε he
  obtain ⟨C, hC, B⟩ := hyp ε he
  refine ⟨C, hC, ?_⟩
  intro r d i j Q H hh hc hr hi hd f
  let ft := fun (k : ℕ) (w : (Fin k → F) → ℂ) (x : Fin k → F) =>
    ∑ z : Fin k → F, ψ (∑ t, z t * x t) * w z
  have hq : 0 < q := by unfold q; positivity
  have center (k : ℕ) (w : (Fin k → F) → ℂ) :
      (∑ m ∈ (Finset.univ : Finset (Fin k → F)).filter (fun m => mkV k m ≠ 0),
        ‖ft k w m‖ ^ 2) =
      q^k * ∑ z, ‖w z - (∑ x, w x) / (q : ℂ)^k‖ ^ 2 :=
    Conjectures.TwinPrimes.OddspecCenteredPlancherel F ψ ho hp k w
  have hset : (Finset.univ : Finset (Fin j → F)).filter (fun m => mkV j m ≠ 0) =
      Finset.univ.erase 0 := by
    ext m
    have hv : mkV j m = 0 ↔ m = 0 := by
      constructor
      · intro h
        funext t
        have ht := congrArg (fun P : Polynomial F => P.coeff t.val) h
        simpa [mkV, Polynomial.finsetSum_coeff, Fin.val_inj] using ht
      · rintro rfl
        simp [mkV]
    simp [hv]
  have full : (∑ z, ‖ft j f z‖ ^ 2) = q^j * ∑ z, ‖f z‖ ^ 2 := by
    have h0 : ft j f 0 = ∑ z, f z := by simp [ft]
    have hh' := restoreMean f (q^j) (pow_pos hq _) (by simp [q])
    rw [Complex.ofReal_pow] at hh'
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), ← hset, center, h0]
    exact hh'
  let y := T (mkM r Q) H d i j (ft j f)
  have four (m : Fin i → F) : ft i y m =
      ∑ l : Fin j → F,
        (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
          U (mkM d c) H (mkV i m) (mkV j l)) * f l :=
    Conjectures.TwinPrimes.OddspecCuspFourier F ψ ho hp (mkM r Q) H d i j m f
  simp_rw [← four]
  rw [center]
  have ht := B r d i j Q H hh hc hr hi hd (ft j f)
  dsimp only at ht
  rw [full] at ht
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg hq.le i)).trans_eq ?_
  rw [← Real.rpow_natCast q i, ← Real.rpow_natCast q j]
  let E : ℝ := 2 * (d : ℝ) - i - j + ((i-r : ℕ) : ℝ) + ((j-r : ℕ) : ℝ) + 2 * ε * d
  have eqn : 2 * ((d : ℝ) + (((i-r : ℕ) : ℝ) + ((j-r : ℕ) : ℝ))/2 + ε * d) =
      (i : ℝ) + E + j := by unfold E; ring
  rw [eqn, Real.rpow_add hq ((i : ℝ) + E) (j : ℝ), Real.rpow_add hq (i : ℝ) E]
  unfold E
  ring
