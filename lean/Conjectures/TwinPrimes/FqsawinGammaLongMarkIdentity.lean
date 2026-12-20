import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem Conjectures.TwinPrimes.FqsawinGammaLongMarkIdentity : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (n m d : ℕ)
      (g a : Polynomial F),
      g.Monic → g.natDegree = m → m ≤ d → d ≤ n → IsCoprime a g →
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let gamma : ℕ → Polynomial F → ℝ := fun k Y =>
        ∑ C : Fin (n - k) → F, if mkM (n - k) C ∣ Y then (mu (mkM (n - k) C) : ℝ) else 0
      let phi : ℕ := ((Finset.univ : Finset (Fin m → F)).filter
        (fun r => IsCoprime (mkV m r) g)).card
      (∑ Y : Fin n → F, if g ∣ mkM n Y - a then gamma d (mkM n Y) else 0) =
      (∑ Y : Fin n → F, if IsCoprime (mkM n Y) g then gamma d (mkM n Y) else 0) / (phi : ℝ)) := by
  classical
  intro F _ _ n m d g a hg hdeg hmd hdn hag
  dsimp only
  set mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
    ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  set mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
    Polynomial.X ^ k + mkV k c
  set mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
  set gamma : ℕ → Polynomial F → ℝ := fun k Y =>
    ∑ C : Fin (n - k) → F, if mkM (n - k) C ∣ Y then (mu (mkM (n - k) C) : ℝ) else 0
  set R_cop : Finset (Fin m → F) :=
    (Finset.univ : Finset (Fin m → F)).filter (fun r => IsCoprime (mkV m r) g)
  set phi : ℕ := R_cop.card
  have hmkV_coeff : ∀ (k : ℕ) (c : Fin k → F) (j : ℕ),
      (mkV k c).coeff j = if h : j < k then c ⟨j, h⟩ else 0 := by
    intro k c j
    have hcsum : ∀ (s : Finset (Fin k)) (f : Fin k → Polynomial F),
        (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
      intro s f
      refine Finset.induction_on s (by simp) ?_
      intro x s hx ih
      rw [Finset.sum_insert hx, Polynomial.coeff_add, ih, Finset.sum_insert hx]
    change (∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j = _
    rw [hcsum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < k
    · rw [dite_eq_left hj]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hi
        have hne : j ≠ (i : ℕ) := by
          intro h
          apply hi
          exact Fin.ext h.symm
        simp [hne]
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : j ≠ (i : ℕ) := by omega
      simp [hne]
  have hmkV_deg_lt : ∀ (k : ℕ) (c : Fin k → F), (mkV k c).degree < (k : WithBot ℕ) := by
    intro k c
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [hmkV_coeff, dite_eq_right (by omega)]
  have hmkV_inj : ∀ (k : ℕ) (r₁ r₂ : Fin k → F), mkV k r₁ = mkV k r₂ → r₁ = r₂ := by
    intro k r₁ r₂ h
    funext i
    have hc := congrArg (fun p : Polynomial F => p.coeff (i : ℕ)) h
    simpa [hmkV_coeff, i.isLt] using hc
  have hmkV_surj : ∀ (k : ℕ) (p : Polynomial F), p.degree < (k : WithBot ℕ) →
      ∃ r : Fin k → F, mkV k r = p := by
    intro k p hp
    refine ⟨fun i => p.coeff (i : ℕ), ?_⟩
    ext j
    rw [hmkV_coeff]
    by_cases hj : j < k
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]
      exact (Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hj)))).symm
  have hmkM_coeff : ∀ (k : ℕ) (c : Fin k → F) (j : ℕ),
      (mkM k c).coeff j = if j = k then 1 else if h : j < k then c ⟨j, h⟩ else 0 := by
    intro k c j
    simp only [mkM, Polynomial.coeff_add, Polynomial.coeff_X_pow, hmkV_coeff]
    by_cases heq : j = k
    · subst heq
      simp
    · simp [heq]
  have hmkM_monic : ∀ (k : ℕ) (c : Fin k → F), (mkM k c).Monic := by
    intro k c
    exact (Polynomial.monic_X_pow k).add_of_left
      (by simpa [Polynomial.degree_X_pow] using hmkV_deg_lt k c)
  have hmkM_natDegree : ∀ (k : ℕ) (c : Fin k → F), (mkM k c).natDegree = k := by
    intro k c
    have hlt : (mkV k c).degree < (Polynomial.X ^ k : Polynomial F).degree := by
      simpa [Polynomial.degree_X_pow] using hmkV_deg_lt k c
    change (Polynomial.X ^ k + mkV k c).natDegree = k
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
  have hmkM_inj : ∀ (k : ℕ) (c₁ c₂ : Fin k → F), mkM k c₁ = mkM k c₂ → c₁ = c₂ := by
    intro k c₁ c₂ h
    exact hmkV_inj k c₁ c₂ (add_left_cancel h)
  have hmkM_surj : ∀ (k : ℕ) (p : Polynomial F), p.Monic → p.natDegree = k →
      ∃ c : Fin k → F, mkM k c = p := by
    intro k p hpm hpd
    have hsub_lt : (p - Polynomial.X ^ k).degree < (k : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      by_cases heq : j = k
      · rw [heq, ite_eq_left rfl]
        have hlc : p.coeff k = 1 := by
          rw [← hpd]
          exact hpm.leadingCoeff
        rw [hlc, sub_self]
      · rw [ite_eq_right heq, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    obtain ⟨c, hc⟩ := hmkV_surj k (p - Polynomial.X ^ k) hsub_lt
    refine ⟨c, ?_⟩
    simp only [mkM, hc, add_sub_cancel]
  have hg_deg : g.degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
  have hmod_lt : ∀ p : Polynomial F, (p %ₘ g).degree < (m : WithBot ℕ) := by
    intro p
    rw [← hg_deg]
    exact Polynomial.degree_modByMonic_lt p hg
  have hdvd_mod_iff : ∀ p q : Polynomial F, g ∣ p - q ↔ p %ₘ g = q %ₘ g := by
    intro p q
    have hp := Polynomial.modByMonic_add_div p g
    have hq := Polynomial.modByMonic_add_div q g
    constructor
    · rintro ⟨t, ht⟩
      have hdvd_rem : g ∣ p %ₘ g - q %ₘ g := by
        refine ⟨t - (p /ₘ g - q /ₘ g), ?_⟩
        linear_combination ht + hp - hq
      have hlt : (p %ₘ g - q %ₘ g).degree < g.degree := by
        have h1 : (p %ₘ g).degree < g.degree := Polynomial.degree_modByMonic_lt p hg
        have h2 : (q %ₘ g).degree < g.degree := Polynomial.degree_modByMonic_lt q hg
        exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt h1 h2)
      have hz : p %ₘ g - q %ₘ g = 0 := by
        by_contra hne
        have hle := Polynomial.degree_le_of_dvd hdvd_rem hne
        exact not_le_of_gt hlt hle
      exact sub_eq_zero.mp hz
    · intro heq
      refine ⟨p /ₘ g - q /ₘ g, ?_⟩
      linear_combination -hp + hq + heq
  have hmkV_mod_eq : ∀ r : Fin m → F, (mkV m r) %ₘ g = mkV m r := by
    intro r
    exact (Polynomial.modByMonic_eq_self_iff hg).mpr (by rw [hg_deg]; exact hmkV_deg_lt m r)
  have hmkV_sub_dvd_iff : ∀ r₁ r₂ : Fin m → F, (g ∣ mkV m r₁ - mkV m r₂) ↔ r₁ = r₂ := by
    intro r₁ r₂
    rw [hdvd_mod_iff, hmkV_mod_eq, hmkV_mod_eq]
    exact ⟨hmkV_inj m r₁ r₂, fun h => by rw [h]⟩
  have hcop_mod_iff : ∀ p : Polynomial F, IsCoprime p g ↔ IsCoprime (p %ₘ g) g := by
    intro p
    have hdiv : p %ₘ g + g * (p /ₘ g) = p := Polynomial.modByMonic_add_div p g
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨u, v + u * (p /ₘ g), ?_⟩
      linear_combination huv + u * hdiv
    · rintro ⟨u, v, huv⟩
      refine ⟨u, v - u * (p /ₘ g), ?_⟩
      linear_combination huv - u * hdiv
  have hcop_congr : ∀ p q : Polynomial F, g ∣ p - q → (IsCoprime p g ↔ IsCoprime q g) := by
    intro p q hdvd
    rw [hcop_mod_iff p, hcop_mod_iff q, (hdvd_mod_iff p q).mp hdvd]
  have hphi_pos : 0 < phi := by
    obtain ⟨ra, hra⟩ := hmkV_surj m (a %ₘ g) (hmod_lt a)
    have hmem : ra ∈ R_cop := by
      simp only [R_cop, Finset.mem_filter, Finset.mem_univ, true_and, hra]
      exact (hcop_mod_iff a).mp hag
    exact Finset.card_pos.mpr ⟨ra, hmem⟩
  have hphi_ne : (phi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  have hmkM_split : ∀ (J : Fin d → F),
      let high : Fin (d - m) → F := fun i => J ⟨i.val + m, by omega⟩
      let low : Fin m → F := fun i => J ⟨i.val, by omega⟩
      mkM d J = Polynomial.X ^ m * mkM (d - m) high + mkV m low := by
    intro J
    dsimp only
    ext j
    rw [hmkM_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', hmkV_coeff]
    by_cases hjm : j < m
    · have hnot : ¬ (m ≤ j) := by omega
      have hne : j ≠ d := by omega
      have hjd : j < d := by omega
      simp [hjm, hnot, hne, hjd]
    · have hge : m ≤ j := by omega
      rw [ite_eq_left hge, hmkM_coeff, dite_eq_right hjm, add_zero]
      by_cases hjd : j = d
      · have hsub : j - m = d - m := by omega
        simp [hjd]
      · have hsub_ne : j - m ≠ d - m := by omega
        by_cases hjlt : j < d
        · have hsub_lt : j - m < d - m := by omega
          have hidx : (⟨j - m + m, by omega⟩ : Fin d) = ⟨j, hjlt⟩ := Fin.ext (by dsimp only; omega)
          simp [hjd, hsub_ne, hjlt, hsub_lt, hidx]
        · have hsub_nlt : ¬ (j - m < d - m) := by omega
          simp [hjd, hsub_ne, hjlt, hsub_nlt]
  have hclass_monic : ∀ (t : Polynomial F),
      ((Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ mkM d J - t)).card =
        Fintype.card F ^ (d - m) := by
    intro t
    have hcard_rhs : (Finset.univ : Finset (Fin (d - m) → F)).card = Fintype.card F ^ (d - m) := by
      simp [Fintype.card_pi]
    rw [← hcard_rhs]
    refine Finset.card_bij
      (fun (J : Fin d → F) _ => (fun i : Fin (d - m) => J ⟨i.val + m, by omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro J₁ hJ₁ J₂ hJ₂ hhigh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
      have hs1 := hmkM_split J₁
      have hs2 := hmkM_split J₂
      dsimp only at hs1 hs2
      have hlow_eq :
          (fun i : Fin m => J₁ ⟨i.val, by omega⟩) =
            (fun i : Fin m => J₂ ⟨i.val, by omega⟩) := by
        refine (hmkV_sub_dvd_iff _ _).mp ?_
        have hdiff_high :
            (fun i : Fin (d - m) => J₁ ⟨i.val + m, by omega⟩) =
              (fun i : Fin (d - m) => J₂ ⟨i.val + m, by omega⟩) := hhigh
        have hsub :
            mkV m (fun i : Fin m => J₁ ⟨i.val, by omega⟩) -
              mkV m (fun i : Fin m => J₂ ⟨i.val, by omega⟩) =
              (mkM d J₁ - t) - (mkM d J₂ - t) := by
          rw [hs1, hs2, hdiff_high]
          ring
        rw [hsub]
        exact dvd_sub hJ₁ hJ₂
      funext i
      by_cases hi : i.val < m
      · have := congrFun hlow_eq ⟨i.val, hi⟩
        simpa using this
      · have := congrFun hhigh ⟨i.val - m, by omega⟩
        have hidx : (⟨i.val - m + m, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
        simpa [hidx] using this
    · intro high _
      set rem : Polynomial F := (t - Polynomial.X ^ m * mkM (d - m) high) %ₘ g
      obtain ⟨low, hlow⟩ := hmkV_surj m rem (hmod_lt _)
      let J : Fin d → F := fun i =>
        if h : i.val < m then low ⟨i.val, h⟩ else high ⟨i.val - m, by omega⟩
      refine ⟨J, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hs := hmkM_split J
        dsimp only at hs
        have hJ_high : (fun i : Fin (d - m) => J ⟨i.val + m, by omega⟩) = high := by
          funext i
          have hn : ¬ (i.val + m < m) := by omega
          simp only [J, dite_eq_right hn]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have hJ_low : (fun i : Fin m => J ⟨i.val, by omega⟩) = low := by
          funext i
          simp only [J, dite_eq_left i.isLt]
        rw [hJ_high, hJ_low, hlow] at hs
        rw [hs]
        have heq :
            Polynomial.X ^ m * mkM (d - m) high + rem - t =
              -(t - Polynomial.X ^ m * mkM (d - m) high - rem) := by ring
        rw [heq, dvd_neg]
        refine (Polynomial.modByMonic_eq_zero_iff_dvd hg).mp ?_
        have hrem_div := Polynomial.modByMonic_add_div (t - Polynomial.X ^ m * mkM (d - m) high) g
        change rem + g * ((t - Polynomial.X ^ m * mkM (d - m) high) /ₘ g) = _ at hrem_div
        have hdvd_target : g ∣ t - Polynomial.X ^ m * mkM (d - m) high - rem := by
          refine ⟨(t - Polynomial.X ^ m * mkM (d - m) high) /ₘ g, ?_⟩
          linear_combination -hrem_div
        exact (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr hdvd_target
      · funext i
        have hn : ¬ (i.val + m < m) := by omega
        simp only [J, dite_eq_right hn]
        congr 1; exact Fin.ext (by dsimp only; omega)
  have hclass_cop : ∀ (c b : Polynomial F), IsCoprime c g →
      ((Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ c * mkM d J - b)).card =
        Fintype.card F ^ (d - m) := by
    intro c b hcg
    obtain ⟨u, v, huv⟩ := hcg
    have heq_set :
        (Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ c * mkM d J - b) =
          (Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ mkM d J - u * b) := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨u * k + v * mkM d J, ?_⟩
        linear_combination u * hk - mkM d J * huv
      · rintro ⟨k, hk⟩
        refine ⟨c * k - v * b, ?_⟩
        linear_combination c * hk + b * huv
    rw [heq_set]
    exact hclass_monic (u * b)
  have hdiv_count : ∀ (C : Fin (n - d) → F) (P : Polynomial F → Prop),
      (∑ Y : Fin n → F, if mkM (n - d) C ∣ mkM n Y ∧ P (mkM n Y) then (1 : ℝ) else 0) =
        ∑ J : Fin d → F, if P (mkM (n - d) C * mkM d J) then (1 : ℝ) else 0 := by
    intro C P
    set c : Polynomial F := mkM (n - d) C
    have hc_monic : c.Monic := hmkM_monic (n - d) C
    have hc_deg : c.natDegree = n - d := hmkM_natDegree (n - d) C
    have hcard_eq :
        ((Finset.univ : Finset (Fin n → F)).filter (fun Y => c ∣ mkM n Y ∧ P (mkM n Y))).card =
          ((Finset.univ : Finset (Fin d → F)).filter (fun J => P (c * mkM d J))).card := by
      symm
      have hexY : ∀ J : Fin d → F, ∃ Y : Fin n → F, mkM n Y = c * mkM d J := by
        intro J
        have hm : (c * mkM d J).Monic := hc_monic.mul (hmkM_monic d J)
        have hd' : (c * mkM d J).natDegree = n := by
          rw [Polynomial.natDegree_mul hc_monic.ne_zero (hmkM_monic d J).ne_zero,
            hc_deg, hmkM_natDegree d J]
          omega
        exact hmkM_surj n (c * mkM d J) hm hd'
      let toY : (Fin d → F) → (Fin n → F) := fun J => Classical.choose (hexY J)
      have htoY : ∀ J : Fin d → F, mkM n (toY J) = c * mkM d J :=
        fun J => Classical.choose_spec (hexY J)
      refine Finset.card_bij (fun J _ => toY J) ?_ ?_ ?_
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
        rw [htoY J]
        exact ⟨⟨mkM d J, rfl⟩, hJ⟩
      · intro J₁ _ J₂ _ h
        have hmul : c * mkM d J₁ = c * mkM d J₂ := by
          rw [← htoY J₁, ← htoY J₂, h]
        exact hmkM_inj d J₁ J₂ (mul_left_cancel₀ hc_monic.ne_zero hmul)
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
        obtain ⟨⟨q, hq⟩, hPY⟩ := hY
        have hq_ne : q ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hq
          exact (hmkM_monic n Y).ne_zero hq
        have hq_monic : q.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hq
          rw [(hmkM_monic n Y).leadingCoeff, Polynomial.leadingCoeff_mul,
            hc_monic.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hq_deg : q.natDegree = d := by
          have hnd := congrArg Polynomial.natDegree hq
          rw [hmkM_natDegree n Y, Polynomial.natDegree_mul hc_monic.ne_zero hq_ne, hc_deg] at hnd
          omega
        obtain ⟨J, hJ⟩ := hmkM_surj d q hq_monic hq_deg
        have hmul : mkM n Y = c * mkM d J := by rw [hq, hJ]
        refine ⟨J, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [← hmul]
        · exact hmkM_inj n (toY J) Y (by rw [htoY J, hmul])
    have hlhs :
        (∑ Y : Fin n → F, if c ∣ mkM n Y ∧ P (mkM n Y) then (1 : ℝ) else 0) =
          (((Finset.univ : Finset (Fin n → F)).filter
            (fun Y => c ∣ mkM n Y ∧ P (mkM n Y))).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs :
        (∑ J : Fin d → F, if P (c * mkM d J) then (1 : ℝ) else 0) =
          (((Finset.univ : Finset (Fin d → F)).filter
            (fun J => P (c * mkM d J))).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hlhs, hrhs, hcard_eq]
  have hswap : ∀ (P : Polynomial F → Prop),
      (∑ Y : Fin n → F, if P (mkM n Y) then gamma d (mkM n Y) else 0) =
        ∑ C : Fin (n - d) → F, (mu (mkM (n - d) C) : ℝ) *
          (∑ J : Fin d → F, if P (mkM (n - d) C * mkM d J) then (1 : ℝ) else 0) := by
    intro P
    calc
      (∑ Y : Fin n → F, if P (mkM n Y) then gamma d (mkM n Y) else 0)
          = ∑ Y : Fin n → F, ∑ C : Fin (n - d) → F,
              if mkM (n - d) C ∣ mkM n Y ∧ P (mkM n Y) then (mu (mkM (n - d) C) : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun Y _ => ?_
            by_cases hP : P (mkM n Y)
            · simp [gamma, hP]
            · simp [hP]
      _ = ∑ C : Fin (n - d) → F, ∑ Y : Fin n → F,
            if mkM (n - d) C ∣ mkM n Y ∧ P (mkM n Y) then (mu (mkM (n - d) C) : ℝ) else 0 :=
            Finset.sum_comm
      _ = ∑ C : Fin (n - d) → F, (mu (mkM (n - d) C) : ℝ) *
            (∑ Y : Fin n → F, if mkM (n - d) C ∣ mkM n Y ∧ P (mkM n Y) then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun C _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Y _ => by split_ifs <;> ring
      _ = ∑ C : Fin (n - d) → F, (mu (mkM (n - d) C) : ℝ) *
            (∑ J : Fin d → F, if P (mkM (n - d) C * mkM d J) then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun C _ => by rw [hdiv_count C P]
  have hpointwise : ∀ C : Fin (n - d) → F,
      (∑ J : Fin d → F, if g ∣ mkM (n - d) C * mkM d J - a then (1 : ℝ) else 0) =
        (∑ J : Fin d → F, if IsCoprime (mkM (n - d) C * mkM d J) g then (1 : ℝ) else 0) / (phi : ℝ) := by
    intro C
    set c : Polynomial F := mkM (n - d) C
    have hlhs :
        (∑ J : Fin d → F, if g ∣ c * mkM d J - a then (1 : ℝ) else 0) =
          (((Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ c * mkM d J - a)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs :
        (∑ J : Fin d → F, if IsCoprime (c * mkM d J) g then (1 : ℝ) else 0) =
          (((Finset.univ : Finset (Fin d → F)).filter (fun J => IsCoprime (c * mkM d J) g)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hlhs, hrhs]
    by_cases hcg : IsCoprime c g
    · have h1 :
          ((Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ c * mkM d J - a)).card =
            Fintype.card F ^ (d - m) := hclass_cop c a hcg
      have hbi :
          (Finset.univ : Finset (Fin d → F)).filter (fun J => IsCoprime (c * mkM d J) g) =
            R_cop.biUnion (fun r =>
              (Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ c * mkM d J - mkV m r)) := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, R_cop]
        constructor
        · intro hcop
          obtain ⟨r, hr⟩ := hmkV_surj m ((c * mkM d J) %ₘ g) (hmod_lt _)
          have hdvd : g ∣ c * mkM d J - mkV m r := by
            rw [hdvd_mod_iff, hmkV_mod_eq, hr]
          have hrcop : IsCoprime (mkV m r) g := (hcop_congr _ _ hdvd).mp hcop
          exact ⟨r, hrcop, hdvd⟩
        · rintro ⟨r, hrcop, hdvd⟩
          exact (hcop_congr _ _ hdvd).mpr hrcop
      have hdisj : Set.PairwiseDisjoint (R_cop : Set (Fin m → F))
          (fun r => (Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ c * mkM d J - mkV m r)) := by
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro J hJ₁ hJ₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
        have hdvd : g ∣ mkV m r₁ - mkV m r₂ := by
          have : mkV m r₁ - mkV m r₂ = (c * mkM d J - mkV m r₂) - (c * mkM d J - mkV m r₁) := by ring
          rw [this]
          exact dvd_sub hJ₂ hJ₁
        exact hne ((hmkV_sub_dvd_iff r₁ r₂).mp hdvd)
      have h2 :
          ((Finset.univ : Finset (Fin d → F)).filter (fun J => IsCoprime (c * mkM d J) g)).card =
            phi * Fintype.card F ^ (d - m) := by
        rw [hbi, Finset.card_biUnion hdisj]
        calc
          (∑ r ∈ R_cop, ((Finset.univ : Finset (Fin d → F)).filter
              (fun J => g ∣ c * mkM d J - mkV m r)).card)
              = ∑ _r ∈ R_cop, Fintype.card F ^ (d - m) := by
                refine Finset.sum_congr rfl fun r _ => hclass_cop c (mkV m r) hcg
          _ = phi * Fintype.card F ^ (d - m) := by
                rw [Finset.sum_const, smul_eq_mul]
      rw [h1, h2, Nat.cast_mul]
      field_simp [hphi_ne]
    · have h1 :
          (Finset.univ : Finset (Fin d → F)).filter (fun J => g ∣ c * mkM d J - a) = ∅ := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hdvd
        have hcop_prod : IsCoprime (c * mkM d J) g := (hcop_congr _ _ hdvd).mpr hag
        exact hcg hcop_prod.of_mul_left_left
      have h2 :
          (Finset.univ : Finset (Fin d → F)).filter (fun J => IsCoprime (c * mkM d J) g) = ∅ := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hcop_prod
        exact hcg hcop_prod.of_mul_left_left
      rw [h1, h2]
      simp
  rw [hswap (fun Y => g ∣ Y - a), hswap (fun Y => IsCoprime Y g)]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [hpointwise C]
  ring
