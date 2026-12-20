import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma coprime_v_sq_add_mul {u v c : ℕ} (huv : Nat.Coprime u v) :
    Nat.Coprime v (u ^ 2 + c * v ^ 2) := by
  have h1 : Nat.Coprime v (u ^ 2) := huv.symm.pow_right 2
  rw [Nat.coprime_iff_gcd_eq_one] at h1 ⊢
  apply Nat.dvd_one.mp
  rw [← h1]
  refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
  have hd1 : Nat.gcd v (u ^ 2 + c * v ^ 2) ∣ v := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd v (u ^ 2 + c * v ^ 2) ∣ u ^ 2 + c * v ^ 2 := Nat.gcd_dvd_right _ _
  have hd3 : Nat.gcd v (u ^ 2 + c * v ^ 2) ∣ c * v ^ 2 :=
    dvd_mul_of_dvd_right (dvd_pow hd1 (by decide)) c
  exact (Nat.dvd_add_left hd3).mp hd2

private lemma R_card_le_gcd (a b c d : ℕ) (hd : 0 < d) :
    ((Finset.range d).filter fun r => d ∣ (r ^ 2 + c) ∧ d ∣ (a * r + b)).card ≤ Nat.gcd a d := by
  classical
  set R := (Finset.range d).filter fun r => d ∣ (r ^ 2 + c) ∧ d ∣ (a * r + b)
  set q := Nat.gcd a d
  have hq_pos : 0 < q := Nat.gcd_pos_of_pos_right a hd
  have hq_dvd_a : q ∣ a := Nat.gcd_dvd_left a d
  have hq_dvd_d : q ∣ d := Nat.gcd_dvd_right a d
  set a' := a / q
  set d' := d / q
  have ha_eq : a = q * a' := (Nat.mul_div_cancel' hq_dvd_a).symm
  have hd_eq : d = q * d' := (Nat.mul_div_cancel' hq_dvd_d).symm
  have hd'_pos : 0 < d' := by
    by_contra h0
    have h0' : d' = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at hd_eq
    omega
  have hcop : Nat.Coprime a' d' := Nat.coprime_div_gcd_div_gcd hq_pos
  have hsub : R.image (fun r => r / d') ⊆ Finset.range q := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
    have hrlt : r < q * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrlt))
  have hinj : Set.InjOn (fun r => r / d') (R : Set ℕ) := by
    intro r1 hr1 r2 hr2 hdiv
    have h1 : d ∣ a * r1 + b := (Finset.mem_filter.mp hr1).2.2
    have h2 : d ∣ a * r2 + b := (Finset.mem_filter.mp hr2).2.2
    have hmod_eq : ∀ x y : ℕ, y ≤ x → d ∣ a * x + b → d ∣ a * y + b → x % d' = y % d' := by
      intro x y hyx hdx hdy
      have hsub_eq : a * x + b - (a * y + b) = a * (x - y) := by
        rw [Nat.mul_sub_left_distrib]
        have : a * y ≤ a * x := Nat.mul_le_mul_left a hyx
        omega
      have hd_sub : d ∣ a * (x - y) := by
        rw [← hsub_eq]
        exact Nat.dvd_sub hdx hdy
      rw [hd_eq, ha_eq, mul_assoc] at hd_sub
      have hd'_sub : d' ∣ a' * (x - y) := (mul_dvd_mul_iff_left (ne_of_gt hq_pos)).mp hd_sub
      have hd'_xy : d' ∣ x - y := hcop.symm.dvd_of_dvd_mul_left hd'_sub
      obtain ⟨k, hk⟩ := hd'_xy
      have hx_eq : x = y + d' * k := by omega
      rw [hx_eq, Nat.add_mul_mod_self_left]
    have hmod : r1 % d' = r2 % d' := by
      rcases le_total r2 r1 with h21 | h12
      · exact hmod_eq r1 r2 h21 h1 h2
      · exact (hmod_eq r2 r1 h12 h2 h1).symm
    have hdm1 := Nat.div_add_mod r1 d'
    have hdm2 := Nat.div_add_mod r2 d'
    dsimp only at hdiv
    rw [← hdm1, ← hdm2, hdiv, hmod]
  calc
    R.card = (R.image (fun r => r / d')).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range q).card := Finset.card_le_card hsub
    _ = q := Finset.card_range q

private lemma unique_x_of_cong {a b c d r g1 u1 v1 g2 u2 v2 : ℕ}
    (hc0 : 0 < c) (hu1 : 0 < u1) (hv1 : 0 < v1) (huv1 : Nat.Coprime u1 v1)
    (hu2 : 0 < u2) (hv2 : 0 < v2) (huv2 : Nat.Coprime u2 v2)
    (hd1 : d = u1 ^ 2 + c * v1 ^ 2) (hd2 : d = u2 ^ 2 + c * v2 ^ 2)
    (hgd1 : g1 * d = a * u1 + b * v1) (hgd2 : g2 * d = a * u2 + b * v2)
    (hvr1 : (d : ℤ) ∣ (v1 : ℤ) * (r : ℤ) - (u1 : ℤ))
    (hvr2 : (d : ℤ) ∣ (v2 : ℤ) * (r : ℤ) - (u2 : ℤ)) :
    g1 * u1 = g2 * u2 := by
  have hd_dvd_det : (d : ℤ) ∣ (u2 : ℤ) * v1 - (u1 : ℤ) * v2 := by
    obtain ⟨k1, hk1⟩ := hvr1
    obtain ⟨k2, hk2⟩ := hvr2
    refine ⟨(v2 : ℤ) * k1 - (v1 : ℤ) * k2, ?_⟩
    calc
      (u2 : ℤ) * v1 - (u1 : ℤ) * v2
        = (v2 : ℤ) * ((v1 : ℤ) * r - u1) - (v1 : ℤ) * ((v2 : ℤ) * r - u2) := by ring
      _ = (v2 : ℤ) * ((d : ℤ) * k1) - (v1 : ℤ) * ((d : ℤ) * k2) := by rw [hk1, hk2]
      _ = (d : ℤ) * ((v2 : ℤ) * k1 - (v1 : ℤ) * k2) := by ring
  obtain ⟨k, hk⟩ := hd_dvd_det
  have hbf : (d : ℤ) ^ 2 = ((u1 : ℤ) * u2 + c * v1 * v2) ^ 2 +
      (c : ℤ) * ((u2 : ℤ) * v1 - u1 * v2) ^ 2 := by
    have h1 : (d : ℤ) = (u1 : ℤ) ^ 2 + c * (v1 : ℤ) ^ 2 := by exact_mod_cast hd1
    have h2 : (d : ℤ) = (u2 : ℤ) ^ 2 + c * (v2 : ℤ) ^ 2 := by exact_mod_cast hd2
    calc
      (d : ℤ) ^ 2 = ((u1 : ℤ) ^ 2 + c * (v1 : ℤ) ^ 2) * ((u2 : ℤ) ^ 2 + c * (v2 : ℤ) ^ 2) := by
          rw [sq, ← h1, ← h2]
      _ = ((u1 : ℤ) * u2 + c * v1 * v2) ^ 2 + (c : ℤ) * ((u2 : ℤ) * v1 - u1 * v2) ^ 2 := by ring
  have hpos1 : (0 : ℤ) < (u1 : ℤ) * u2 + c * v1 * v2 := by
    have h1 : (0 : ℤ) < (u1 : ℤ) := by exact_mod_cast hu1
    have h2 : (0 : ℤ) < (u2 : ℤ) := by exact_mod_cast hu2
    have h3 : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc0
    have h4 : (0 : ℤ) < (v1 : ℤ) := by exact_mod_cast hv1
    have h5 : (0 : ℤ) < (v2 : ℤ) := by exact_mod_cast hv2
    have ha : (0 : ℤ) < (u1 : ℤ) * u2 := mul_pos h1 h2
    have hb : (0 : ℤ) < (c : ℤ) * v1 * v2 := mul_pos (mul_pos h3 h4) h5
    linarith
  have hci1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc0
  have hk0 : k = 0 := by
    by_contra hkne
    have hk2 : (1 : ℤ) ≤ k ^ 2 := by
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have h1 : (1 : ℤ) ≤ -k := by omega
        calc
          (1 : ℤ) = 1 * 1 := by ring
          _ ≤ (-k) * (-k) := mul_le_mul h1 h1 (by decide) (by omega)
          _ = k ^ 2 := by ring
      · have h1 : (1 : ℤ) ≤ k := by omega
        calc
          (1 : ℤ) = 1 * 1 := by ring
          _ ≤ k * k := mul_le_mul h1 h1 (by decide) (by omega)
          _ = k ^ 2 := by ring
    have hsq1 : (0 : ℤ) < ((u1 : ℤ) * u2 + c * v1 * v2) ^ 2 := by
      rw [sq]; exact mul_pos hpos1 hpos1
    rw [hk] at hbf
    have hterm2 : (d : ℤ) ^ 2 ≤ (c : ℤ) * ((d : ℤ) * k) ^ 2 := by
      have hd2_nn : (0 : ℤ) ≤ (d : ℤ) ^ 2 := sq_nonneg (d : ℤ)
      have h1 : (d : ℤ) ^ 2 ≤ (d : ℤ) ^ 2 * k ^ 2 := by
        calc
          (d : ℤ) ^ 2 = (d : ℤ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (d : ℤ) ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_left hk2 hd2_nn
      have h2 : (d : ℤ) ^ 2 * k ^ 2 ≤ (c : ℤ) * ((d : ℤ) ^ 2 * k ^ 2) := by
        calc
          (d : ℤ) ^ 2 * k ^ 2 = 1 * ((d : ℤ) ^ 2 * k ^ 2) := (one_mul _).symm
          _ ≤ (c : ℤ) * ((d : ℤ) ^ 2 * k ^ 2) :=
              mul_le_mul_of_nonneg_right hci1 (mul_nonneg hd2_nn (sq_nonneg k))
      have h3 : ((d : ℤ) * k) ^ 2 = (d : ℤ) ^ 2 * k ^ 2 := by ring
      rw [h3]
      exact le_trans h1 h2
    linarith only [hbf, hsq1, hterm2]
  have hdet0 : u2 * v1 = u1 * v2 := by
    rw [hk0, mul_zero] at hk
    have : (u2 : ℤ) * v1 = (u1 : ℤ) * v2 := by linarith
    exact_mod_cast this
  have hu12 : u1 ∣ u2 := huv1.dvd_of_dvd_mul_right (by rw [hdet0]; exact dvd_mul_right u1 v2)
  have hu21 : u2 ∣ u1 := huv2.dvd_of_dvd_mul_right (by rw [← hdet0]; exact dvd_mul_right u2 v1)
  have hueq : u1 = u2 := Nat.dvd_antisymm hu12 hu21
  have hveq : v1 = v2 := by
    rw [hueq] at hdet0
    exact Nat.eq_of_mul_eq_mul_left hu2 hdet0
  have hd_pos : 0 < d := by
    have : 0 < u2 ^ 2 := Nat.pow_pos hu2
    omega
  have hgeq : g1 = g2 := by
    have hmul : g1 * d = g2 * d := by rw [hgd1, hgd2, hueq, hveq]
    exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
  rw [hgeq, hueq]

theorem Conjectures.Goldbach.Hpz72aCapacity : (by
  classical
  exact
    ∀ (m G : ℕ) (a b c : Fin m → ℕ) (X : Finset ℕ),
      2 ≤ G → (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i) →
      (∀ x ∈ X, 0 < x ∧ ∃ (i : Fin m) (y : ℕ), 0 < y ∧ G ≤ Nat.gcd x y ∧
        x^2+c i*y^2 = a i*x+b i*y) →
      let H := fun i => c i*(a i)^2+(b i)^2
      let D := fun i => (H i).divisors.filter fun d => c i*G^2*d ≤ H i
      let R := fun i d => (Finset.range d).filter fun r =>
        d ∣ (r^2+c i) ∧ d ∣ (a i*r+b i)
      X.card ≤ ∑ i, ∑ d ∈ D i, min (Nat.gcd (a i) d) (R i d).card) := by
  classical
  intro m G a b c X hG habc hX H D R
  have hex : ∀ x ∈ X, ∃ (i : Fin m) (d r : ℕ),
      d ∈ D i ∧ r ∈ R i d ∧
      ∃ (g u v : ℕ), 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
        x = g * u ∧ d = u ^ 2 + c i * v ^ 2 ∧ g * d = a i * u + b i * v ∧
        (d : ℤ) ∣ (v : ℤ) * (r : ℤ) - (u : ℤ) := by
    intro x hx
    obtain ⟨hx0, i, y, hy0, hgG, heq⟩ := hX x hx
    set g := Nat.gcd x y
    have hg0 : 0 < g := by omega
    have hgx : g ∣ x := Nat.gcd_dvd_left x y
    have hgy : g ∣ y := Nat.gcd_dvd_right x y
    set u := x / g
    set v := y / g
    have hxu : x = g * u := (Nat.mul_div_cancel' hgx).symm
    have hyv : y = g * v := (Nat.mul_div_cancel' hgy).symm
    have hu0 : 0 < u := by
      by_contra h0; have h0' : u = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at hxu; omega
    have hv0 : 0 < v := by
      by_contra h0; have h0' : v = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at hyv; omega
    have huv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg0
    set d := u ^ 2 + c i * v ^ 2
    have hd0 : 0 < d := by
      have : 0 < u ^ 2 := Nat.pow_pos hu0
      dsimp only [d]; omega
    have hgd : g * d = a i * u + b i * v := by
      have hmul : g * (g * d) = g * (a i * u + b i * v) := by
        calc
          g * (g * d) = (g * u) ^ 2 + c i * (g * v) ^ 2 := by dsimp only [d]; ring
          _ = x ^ 2 + c i * y ^ 2 := by rw [← hxu, ← hyv]
          _ = a i * x + b i * y := heq
          _ = a i * (g * u) + b i * (g * v) := by rw [hxu, hyv]
          _ = g * (a i * u + b i * v) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg0 hmul
    have hvd : Nat.Coprime v d := coprime_v_sq_add_mul huv
    have hv2d : Nat.Coprime (v ^ 2) d := hvd.pow_left 2
    have hd_dvd_H : d ∣ H i := by
      have hid : ((v : ℤ) ^ 2) * (H i : ℤ) =
          (d : ℤ) * ((a i : ℤ) ^ 2 - ((a i : ℤ) * u - b i * v) * g) := by
        have hd_z : (d : ℤ) = (u : ℤ) ^ 2 + c i * (v : ℤ) ^ 2 := by exact_mod_cast rfl
        have hgd_z : (g : ℤ) * d = a i * u + b i * v := by exact_mod_cast hgd
        have hH_z : (H i : ℤ) = c i * (a i : ℤ) ^ 2 + (b i : ℤ) ^ 2 := by exact_mod_cast rfl
        rw [hH_z]
        calc
          (v : ℤ) ^ 2 * (c i * (a i : ℤ) ^ 2 + (b i : ℤ) ^ 2)
            = (a i : ℤ) ^ 2 * ((u : ℤ) ^ 2 + c i * (v : ℤ) ^ 2) -
                ((a i : ℤ) * u - b i * v) * ((a i : ℤ) * u + b i * v) := by ring
          _ = (a i : ℤ) ^ 2 * d - ((a i : ℤ) * u - b i * v) * ((g : ℤ) * d) := by rw [← hd_z, ← hgd_z]
          _ = (d : ℤ) * ((a i : ℤ) ^ 2 - ((a i : ℤ) * u - b i * v) * g) := by ring
      have hdvd_z : (d : ℤ) ∣ ((v ^ 2 * H i : ℕ) : ℤ) := by
        refine ⟨(a i : ℤ) ^ 2 - ((a i : ℤ) * u - b i * v) * g, ?_⟩
        push_cast
        exact hid
      have hdvd_n : d ∣ v ^ 2 * H i := Int.ofNat_dvd.mp hdvd_z
      exact hv2d.symm.dvd_of_dvd_mul_left hdvd_n
    have hH_pos : 0 < H i := by
      have hb0 : 0 < b i := (habc i).2.1
      have : 0 < (b i) ^ 2 := Nat.pow_pos hb0
      dsimp only [H]; omega
    have hbound : c i * G ^ 2 * d ≤ H i := by
      have hbf : (d : ℤ) * (H i : ℤ) =
          (c i : ℤ) * ((a i : ℤ) * u + b i * v) ^ 2 + ((b i : ℤ) * u - c i * a i * v) ^ 2 := by
        have hd_z : (d : ℤ) = (u : ℤ) ^ 2 + c i * (v : ℤ) ^ 2 := by exact_mod_cast rfl
        have hH_z : (H i : ℤ) = c i * (a i : ℤ) ^ 2 + (b i : ℤ) ^ 2 := by exact_mod_cast rfl
        rw [hd_z, hH_z]; ring
      have hgd_z : (g : ℤ) * d = a i * u + b i * v := by exact_mod_cast hgd
      have hge_z : (d : ℤ) * ((c i : ℤ) * (g : ℤ) ^ 2 * d) ≤ (d : ℤ) * (H i : ℤ) := by
        rw [hbf, ← hgd_z]
        have hsq : (0 : ℤ) ≤ ((b i : ℤ) * u - c i * a i * v) ^ 2 := sq_nonneg _
        linarith
      have hd_z_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd0
      have hge_g_z : (c i : ℤ) * (g : ℤ) ^ 2 * d ≤ (H i : ℤ) := by nlinarith
      have hge_g : c i * g ^ 2 * d ≤ H i := by exact_mod_cast hge_g_z
      have hG2 : G ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left hgG 2
      have hmul : c i * G ^ 2 * d ≤ c i * g ^ 2 * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_left (c i) hG2)
      exact le_trans hmul hge_g
    have hd_mem : d ∈ D i :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_H, ne_of_gt hH_pos⟩, hbound⟩
    have hbez : (Nat.gcd v d : ℤ) = (v : ℤ) * Nat.gcdA v d + (d : ℤ) * Nat.gcdB v d :=
      Nat.gcd_eq_gcd_ab v d
    rw [hvd.gcd_eq_one, Nat.cast_one] at hbez
    set rz : ℤ := ((u : ℤ) * Nat.gcdA v d) % (d : ℤ)
    have hd_z_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd0
    have hrz0 : 0 ≤ rz := Int.emod_nonneg _ (ne_of_gt hd_z_pos)
    have hrz_lt : rz < (d : ℤ) := Int.emod_lt_of_pos _ hd_z_pos
    set r : ℕ := rz.toNat
    have hr_cast : (r : ℤ) = rz := Int.toNat_of_nonneg hrz0
    have hr_lt : r < d := by
      have : (r : ℤ) < (d : ℤ) := by rw [hr_cast]; exact hrz_lt
      exact_mod_cast this
    have hvr_u : (d : ℤ) ∣ (v : ℤ) * (r : ℤ) - (u : ℤ) := by
      have hmod := Int.emod_add_mul_ediv ((u : ℤ) * Nat.gcdA v d) (d : ℤ)
      set qz := ((u : ℤ) * Nat.gcdA v d) / (d : ℤ)
      have hrz_eq : (r : ℤ) = (u : ℤ) * Nat.gcdA v d - (d : ℤ) * qz := by
        rw [hr_cast]; dsimp only [rz, qz]; linarith
      refine ⟨-(u : ℤ) * Nat.gcdB v d - (v : ℤ) * qz, ?_⟩
      rw [hrz_eq]
      have hvu : (v : ℤ) * ((u : ℤ) * Nat.gcdA v d) - (u : ℤ) = -(d : ℤ) * (u : ℤ) * Nat.gcdB v d := by
        have h1 : (v : ℤ) * Nat.gcdA v d - 1 = -(d : ℤ) * Nat.gcdB v d := by linarith
        calc
          (v : ℤ) * ((u : ℤ) * Nat.gcdA v d) - (u : ℤ) = (u : ℤ) * ((v : ℤ) * Nat.gcdA v d - 1) := by ring
          _ = (u : ℤ) * (-(d : ℤ) * Nat.gcdB v d) := by rw [h1]
          _ = -(d : ℤ) * (u : ℤ) * Nat.gcdB v d := by ring
      linarith
    have hd_dvd_r2c : d ∣ r ^ 2 + c i := by
      obtain ⟨k1, hk1⟩ := hvr_u
      have hd_z : (d : ℤ) = (u : ℤ) ^ 2 + c i * (v : ℤ) ^ 2 := by exact_mod_cast rfl
      have hmul_z : ((v ^ 2 * (r ^ 2 + c i) : ℕ) : ℤ) =
          (d : ℤ) * (k1 * ((v : ℤ) * r + u) + 1) := by
        push_cast
        calc
          (v : ℤ) ^ 2 * ((r : ℤ) ^ 2 + c i)
            = ((v : ℤ) * r - u) * ((v : ℤ) * r + u) + ((u : ℤ) ^ 2 + c i * (v : ℤ) ^ 2) := by ring
          _ = ((d : ℤ) * k1) * ((v : ℤ) * r + u) + (d : ℤ) := by rw [hk1, ← hd_z]
          _ = (d : ℤ) * (k1 * ((v : ℤ) * r + u) + 1) := by ring
      have hdvd_n : d ∣ v ^ 2 * (r ^ 2 + c i) :=
        Int.ofNat_dvd.mp ⟨k1 * ((v : ℤ) * r + u) + 1, hmul_z⟩
      exact hv2d.symm.dvd_of_dvd_mul_left hdvd_n
    have hd_dvd_arb : d ∣ a i * r + b i := by
      obtain ⟨k1, hk1⟩ := hvr_u
      have hgd_z : (g : ℤ) * d = a i * u + b i * v := by exact_mod_cast hgd
      have hmul_z : ((v * (a i * r + b i) : ℕ) : ℤ) =
          (d : ℤ) * ((a i : ℤ) * k1 + g) := by
        push_cast
        calc
          (v : ℤ) * ((a i : ℤ) * r + b i)
            = (a i : ℤ) * ((v : ℤ) * r - u) + ((a i : ℤ) * u + b i * v) := by ring
          _ = (a i : ℤ) * ((d : ℤ) * k1) + (g : ℤ) * d := by rw [hk1, ← hgd_z]
          _ = (d : ℤ) * ((a i : ℤ) * k1 + g) := by ring
      have hdvd_n : d ∣ v * (a i * r + b i) := Int.ofNat_dvd.mp ⟨(a i : ℤ) * k1 + g, hmul_z⟩
      exact hvd.symm.dvd_of_dvd_mul_left hdvd_n
    have hr_mem : r ∈ R i d := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hd_dvd_r2c, hd_dvd_arb⟩
    exact ⟨i, d, r, hd_mem, hr_mem, g, u, v, hu0, hv0, huv, hxu, rfl, hgd, hvr_u⟩
  by_cases hXne : X.Nonempty
  · have hm_pos : 0 < m := by
      obtain ⟨x0, hx0⟩ := hXne
      exact (hex x0 hx0).choose.pos
    let ψ : ℕ → Fin m × ℕ × ℕ := fun x =>
      if hx : x ∈ X then
        let i := (hex x hx).choose
        let d := (hex x hx).choose_spec.choose
        let r := (hex x hx).choose_spec.choose_spec.choose
        (i, d, r)
      else (⟨0, hm_pos⟩, 0, 0)
    have hψ_spec : ∀ x (hx : x ∈ X),
        let w := ψ x
        w.2.1 ∈ D w.1 ∧ w.2.2 ∈ R w.1 w.2.1 ∧
        ∃ (g u v : ℕ), 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
          x = g * u ∧ w.2.1 = u ^ 2 + c w.1 * v ^ 2 ∧ g * w.2.1 = a w.1 * u + b w.1 * v ∧
          (w.2.1 : ℤ) ∣ (v : ℤ) * (w.2.2 : ℤ) - (u : ℤ) := by
      intro x hx
      simp only [ψ, hx, ↓reduceDIte]
      exact (hex x hx).choose_spec.choose_spec.choose_spec
    have hψ_inj : Set.InjOn ψ (X : Set ℕ) := by
      intro x1 hx1 x2 hx2 heq
      obtain ⟨_, _, g1, u1, v1, hu1, hv1, huv1, hx1_eq, hd1_eq, hgd1, hvr1⟩ := hψ_spec x1 hx1
      obtain ⟨_, _, g2, u2, v2, hu2, hv2, huv2, hx2_eq, hd2_eq, hgd2, hvr2⟩ := hψ_spec x2 hx2
      rw [heq] at hd1_eq hgd1 hvr1
      rw [hx1_eq, hx2_eq]
      exact unique_x_of_cong (habc (ψ x2).1).2.2 hu1 hv1 huv1 hu2 hv2 huv2
        hd1_eq hd2_eq hgd1 hgd2 hvr1 hvr2
    set T := (Finset.univ : Finset (Fin m)).biUnion fun i =>
      (D i).biUnion fun d => (R i d).image fun r => (i, d, r)
    have hψ_sub : X.image ψ ⊆ T := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      have hs := hψ_spec x hx
      refine Finset.mem_biUnion.mpr ⟨(ψ x).1, Finset.mem_univ _, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(ψ x).2.1, hs.1, ?_⟩
      exact Finset.mem_image.mpr ⟨(ψ x).2.2, hs.2.1, rfl⟩
    have hTcard : T.card ≤ ∑ i, ∑ d ∈ D i, (R i d).card := by
      calc
        T.card ≤ ∑ i : Fin m, ((D i).biUnion fun d => (R i d).image fun r => (i, d, r)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ i : Fin m, ∑ d ∈ D i, ((R i d).image fun r => (i, d, r)).card :=
          Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
        _ ≤ ∑ i : Fin m, ∑ d ∈ D i, (R i d).card :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => Finset.card_image_le
    have hmin : (∑ i, ∑ d ∈ D i, (R i d).card) =
        ∑ i, ∑ d ∈ D i, min (Nat.gcd (a i) d) (R i d).card := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hle := R_card_le_gcd (a i) (b i) (c i) d hd_pos
      exact (min_eq_right hle).symm
    calc
      X.card = (X.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
      _ ≤ T.card := Finset.card_le_card hψ_sub
      _ ≤ ∑ i, ∑ d ∈ D i, (R i d).card := hTcard
      _ = ∑ i, ∑ d ∈ D i, min (Nat.gcd (a i) d) (R i d).card := hmin
  · rw [Finset.not_nonempty_iff_eq_empty.mp hXne, Finset.card_empty]
    exact Nat.zero_le _
