import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private theorem runnerDist (N D n a k : ℕ)
    (hN : 0 < N) (hD : 0 < D) (hND : D ≤ k*N)
    (hl : k ≤ (n*a) % D) (hr : k ≤ D - (n*a) % D) :
    (1 : ℝ) / (N:ℝ) ≤ min (Int.fract ((n:ℝ) * ((a:ℝ)/(D:ℝ))))
      (1-Int.fract ((n:ℝ) * ((a:ℝ)/(D:ℝ)))) := by
  have hNr : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hDr : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD
  have hw := Nat.mod_lt (n*a) hD
  have e : (n:ℝ) * ((a:ℝ)/(D:ℝ)) = ((n*a:ℕ):ℝ)/(D:ℝ) := by
    push_cast
    rw [mul_div_assoc]
  rw [e, Int.fract_div_natCast_eq_div_natCast_mod, le_min_iff]
  have ha : (1:ℝ) / (N:ℝ) ≤ (k:ℝ) / (D:ℝ) := by
    apply (div_le_div_iff₀ hNr hDr).mpr
    rw [one_mul]
    exact_mod_cast hND
  constructor
  · exact ha.trans (div_le_div_of_nonneg_right (by exact_mod_cast hl) hDr.le)
  · have h : (k:ℝ) ≤ (D:ℝ) - ((n*a) % D:ℕ) := by
      rw [← Nat.cast_sub hw.le]
      exact_mod_cast hr
    calc
      (1:ℝ) / (N:ℝ) ≤ (k:ℝ) / (D:ℝ) := ha
      _ ≤ ((D:ℝ) - ((n*a) % D:ℕ)) / (D:ℝ) := div_le_div_of_nonneg_right h hDr.le
      _ = 1 - (((n*a) % D:ℕ):ℝ) / (D:ℝ) := by rw [sub_div, div_self (ne_of_gt hDr)]

private theorem runnerResidue (D b n : ℕ) (hD : 2 ≤ D) (hbD : b < D)
    (hc : b.Coprime D) (hn : n % D ≠ 0) (hn₁ : n % D ≠ b)
    (hn₂ : n % D ≠ D-b) :
    let v := ZMod.unitOfCoprime b hc
    let a := ((↑(v⁻¹) : ZMod D)).val
    2 ≤ n*a % D ∧ 2 ≤ D-n*a % D := by
  dsimp only
  have hD0 : 0 < D := by omega
  letI : NeZero D := ⟨by omega⟩
  letI : Fact (1 < D) := ⟨by omega⟩
  let u := ZMod.unitOfCoprime b hc
  let a := ((↑(u⁻¹) : ZMod D)).val
  change 2 ≤ n*a % D ∧ 2 ≤ D-n*a % D
  let r := n*a % D
  have rlt : r < D := Nat.mod_lt _ hD0
  have hu : (↑u : ZMod D) = (b:ZMod D) := ZMod.coe_unitOfCoprime b hc
  have ha : (a:ZMod D) = (↑(u⁻¹) : ZMod D) := ZMod.natCast_zmod_val _
  have he : (r:ZMod D) * (u:ZMod D) = (n:ZMod D) := by
    have hr : (r:ZMod D) = ((n*a:ℕ):ZMod D) := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
      simp [r]
    rw [hr, Nat.cast_mul, ha, mul_assoc]
    simp
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_mul] at he
    exact hn (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n D).1 he.symm))
  have hr1 : r ≠ 1 := by
    intro h
    rw [h, Nat.cast_one, one_mul, hu] at he
    exact hn₁ (((ZMod.natCast_eq_natCast_iff' n b D).mp he.symm).trans (Nat.mod_eq_of_lt hbD))
  have hrD : r ≠ D-1 := by
    intro h
    rw [h, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one, ZMod.natCast_self, zero_sub,
      neg_one_mul, hu] at he
    have hDb : ((D-b:ℕ):ZMod D) = -(b:ZMod D) := by
      rw [Nat.cast_sub hbD.le, ZMod.natCast_self, zero_sub]
    rw [← hDb] at he
    have hb0 : 0 < b := by
      by_contra! hb
      have : b = 0 := by omega
      subst b
      simp [Nat.Coprime] at hc
      omega
    exact hn₂ (((ZMod.natCast_eq_natCast_iff' n (D-b) D).mp he.symm).trans
      (Nat.mod_eq_of_lt (by omega)))
  omega

theorem Conjectures.LonelyRunner.PrimeBlockPrimitiveAndShortDenominators : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∀ (N p : ℕ), 20 ≤ N → p.Prime → N ^ 2 < p →
    ∀ v : Fin (N - 1) → ℕ, Function.Injective v → (∀ i, 0 < v i) →
    (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5 →
    let g : ℕ := Finset.univ.gcd v
    let v' : Fin (N - 1) → ℕ := fun i => v i / g
    (0 < g ∧ ¬ p ∣ g ∧ Function.Injective v' ∧ (∀ i, 0 < v' i) ∧ Finset.univ.gcd v' = 1 ∧
      (∀ i, (p ∣ v' i ↔ p ∣ v i)) ∧
      (Finset.univ.filter (fun i => p ∣ v' i)).card = 2 * N / 5 ∧
      ((∃ t' : ℝ, 0 < t' ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v' i : ℝ) * t')) →
        ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t))) ∧
    (∀ D : ℕ, 2 ≤ D → D ≤ 2 * N → (∀ i, v i % D ≠ 0) →
      (D ≤ N ∨ ∃ b : ℕ, 0 < b ∧ b < D ∧ Nat.Coprime b D ∧
        ∀ i, v i % D ≠ b ∧ v i % D ≠ D - b) →
      ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t))) := by
  classical
  dsimp only
  intro N p hN hp _ v hv hpos hcount
  let g := Finset.univ.gcd v
  let w : Fin (N-1) → ℕ := fun i => v i / g
  have hN0 : 0 < N := by omega
  let i0 : Fin (N-1) := ⟨0, by omega⟩
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro he
    exact (ne_of_gt (hpos i0)) ((Finset.gcd_eq_zero_iff.mp he) i0 (Finset.mem_univ _))
  have hmul (i : Fin (N-1)) : w i * g = v i :=
    Nat.div_mul_cancel (Finset.gcd_dvd (Finset.mem_univ i))
  have hpg : ¬ p ∣ g := by
    intro hd
    have ha (i : Fin (N-1)) : p ∣ v i := hd.trans (Finset.gcd_dvd (Finset.mem_univ i))
    simp only [ha, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hcount
    omega
  have hpw (i : Fin (N-1)) : p ∣ w i ↔ p ∣ v i := by
    rw [← hmul i, hp.dvd_mul]
    simp [hpg]
  refine ⟨⟨hg, hpg, ?_, ?_, ?_, hpw, ?_, ?_⟩, ?_⟩
  · intro i j he
    change w i = w j at he
    apply hv
    rw [← hmul i, ← hmul j, he]
  · intro i
    apply Nat.pos_of_ne_zero
    intro hw
    change w i = 0 at hw
    have h := hmul i
    rw [hw, zero_mul] at h
    exact ne_of_gt (hpos i) h.symm
  · exact Finset.gcd_div_eq_one (Finset.mem_univ i0) (ne_of_gt (hpos i0))
  · change (Finset.univ.filter (fun i => p ∣ w i)).card = 2 * N / 5
    simpa only [hpw] using hcount
  · rintro ⟨t, ht, ho⟩
    have hgr : (0:ℝ) < (g:ℝ) := by exact_mod_cast hg
    refine ⟨t / (g:ℝ), div_pos ht hgr, ?_⟩
    intro i
    have he : (v i:ℝ) * (t/(g:ℝ)) = (w i:ℝ)*t := by
      rw [← hmul i, Nat.cast_mul]
      field_simp
    simpa only [he] using ho i
  · intro D hD hD2 hr hcases
    have hD0 : 0 < D := by omega
    have hDr : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD0
    rcases hcases with hDN | ⟨b, _, hbD, hc, hb⟩
    · refine ⟨1/(D:ℝ), one_div_pos.mpr hDr, ?_⟩
      intro i
      exact runnerDist N D (v i) 1 1 hN0 hD0 (by omega)
        (by simp only [mul_one]; have hi := hr i; omega)
        (by have := Nat.mod_lt (v i) hD0; simp only [mul_one]; omega)
    · let u := ZMod.unitOfCoprime b hc
      let a := ((↑(u⁻¹) : ZMod D)).val
      letI : NeZero D := ⟨by omega⟩
      have ha : 0 < a := by
        apply Nat.pos_of_ne_zero
        intro hh
        have e : (↑(u⁻¹) : ZMod D) = 0 := by
          rw [← ZMod.natCast_zmod_val (↑(u⁻¹) : ZMod D)]
          change (a:ZMod D) = 0
          simp [hh]
        have h : (1:ZMod D) = 0 := by
          calc
            (1:ZMod D) = (u:ZMod D) * (↑(u⁻¹) : ZMod D) := by simp
            _ = 0 := by rw [e, mul_zero]
        have k := congrArg ZMod.val h
        rw [ZMod.val_one'', ZMod.val_zero] at k
        · omega
        · omega
      refine ⟨(a:ℝ)/(D:ℝ), div_pos (by exact_mod_cast ha) hDr, ?_⟩
      intro i
      have h := runnerResidue D b (v i) hD hbD hc (hr i) (hb i).1 (hb i).2
      exact runnerDist N D (v i) a 2 hN0 hD0 hD2 h.1 h.2
