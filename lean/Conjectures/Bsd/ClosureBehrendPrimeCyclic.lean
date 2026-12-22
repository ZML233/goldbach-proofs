import Mathlib

namespace BsdBehrendAux

private lemma map_lt {n B : ℕ} {x : Fin n → ℕ} (hx : ∀ i, x i < B) :
    Behrend.map B x < B ^ n := by
  induction n with
  | zero =>
    rw [Behrend.map_zero, pow_zero]
    exact zero_lt_one
  | succ n ih =>
    rw [Behrend.map_succ', pow_succ]
    have h0 : x 0 < B := hx 0
    have h1 : Behrend.map B (x ∘ Fin.succ) + 1 ≤ B ^ n := ih (fun i => hx i.succ)
    calc x 0 + Behrend.map B (x ∘ Fin.succ) * B
        < B + Behrend.map B (x ∘ Fin.succ) * B := Nat.add_lt_add_right h0 _
      _ = (Behrend.map B (x ∘ Fin.succ) + 1) * B := by ring
      _ ≤ B ^ n * B := Nat.mul_le_mul_right B h1

private lemma sphere_rigid {n d k a b : ℕ} {x y z : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n d k) (hy : y ∈ Behrend.sphere n d k)
    (hz : z ∈ Behrend.sphere n d k) (ha : 0 < a) (hb : 0 < b)
    (hlin : ∀ i, a * x i + b * y i = (a + b) * z i) : x = y := by
  have hx2 : ∑ i : Fin n, (x i : ℤ) ^ 2 = (k : ℤ) := by
    exact_mod_cast (Finset.mem_filter.mp hx).2
  have hy2 : ∑ i : Fin n, (y i : ℤ) ^ 2 = (k : ℤ) := by
    exact_mod_cast (Finset.mem_filter.mp hy).2
  have hz2 : ∑ i : Fin n, (z i : ℤ) ^ 2 = (k : ℤ) := by
    exact_mod_cast (Finset.mem_filter.mp hz).2
  have hsum : ∑ i : Fin n, ((a : ℤ) * (b : ℤ)) * ((x i : ℤ) - (y i : ℤ)) ^ 2 = 0 := by
    have hterm : ∀ i : Fin n,
        ((a : ℤ) * (b : ℤ)) * ((x i : ℤ) - (y i : ℤ)) ^ 2 =
        ((a : ℤ) + (b : ℤ)) * ((a : ℤ) * (x i : ℤ) ^ 2 + (b : ℤ) * (y i : ℤ) ^ 2) -
        ((a : ℤ) + (b : ℤ)) ^ 2 * (z i : ℤ) ^ 2 := by
      intro i
      have hi : (a : ℤ) * (x i : ℤ) + (b : ℤ) * (y i : ℤ) = ((a : ℤ) + (b : ℤ)) * (z i : ℤ) := by
        exact_mod_cast hlin i
      have hsq : ((a : ℤ) * (x i : ℤ) + (b : ℤ) * (y i : ℤ)) ^ 2 =
          ((a : ℤ) + (b : ℤ)) ^ 2 * (z i : ℤ) ^ 2 := by
        rw [hi]; ring
      linarith [show ((a : ℤ) * (b : ℤ)) * ((x i : ℤ) - (y i : ℤ)) ^ 2 =
          ((a : ℤ) + (b : ℤ)) * ((a : ℤ) * (x i : ℤ) ^ 2 + (b : ℤ) * (y i : ℤ) ^ 2) -
          ((a : ℤ) * (x i : ℤ) + (b : ℤ) * (y i : ℤ)) ^ 2 by ring]
    calc ∑ i : Fin n, ((a : ℤ) * (b : ℤ)) * ((x i : ℤ) - (y i : ℤ)) ^ 2
        = ∑ i : Fin n, (((a : ℤ) + (b : ℤ)) * ((a : ℤ) * (x i : ℤ) ^ 2 + (b : ℤ) * (y i : ℤ) ^ 2) -
            ((a : ℤ) + (b : ℤ)) ^ 2 * (z i : ℤ) ^ 2) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = ((a : ℤ) + (b : ℤ)) * ((a : ℤ) * ∑ i, (x i : ℤ) ^ 2 + (b : ℤ) * ∑ i, (y i : ℤ) ^ 2) -
            ((a : ℤ) + (b : ℤ)) ^ 2 * ∑ i, (z i : ℤ) ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 0 := by rw [hx2, hy2, hz2]; ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hsum
  ext i
  have hi0 := hzero i (Finset.mem_univ i)
  have hab : ((a : ℤ) * (b : ℤ)) ≠ 0 := by positivity
  have hsq0 : ((x i : ℤ) - (y i : ℤ)) ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left hab
  have hsub0 : (x i : ℤ) - (y i : ℤ) = 0 := sq_eq_zero_iff.mp hsq0
  omega

private lemma map_linear {n B a b : ℕ} (x y : Fin n → ℕ) :
    Behrend.map B (fun i => a * x i + b * y i) = a * Behrend.map B x + b * Behrend.map B y := by
  simp only [Behrend.map_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private lemma map_const_mul {n B c : ℕ} (z : Fin n → ℕ) :
    Behrend.map B (fun i => c * z i) = c * Behrend.map B z := by
  simp only [Behrend.map_apply, Finset.mul_sum, mul_assoc]

private lemma behrend_aux {n d p : ℕ} (hp : (8 * d) ^ n ≤ p) :
    ∃ s : Finset (ZMod p),
      (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
        (a : ZMod p) * x + b * y = (a + b) * z → x = y) ∧
      ((d ^ n : ℕ) : ℝ) / ((n * d ^ 2 : ℕ) : ℝ) ≤ (s.card : ℝ) := by
  obtain ⟨k, hk⟩ := Behrend.exists_large_sphere n d
  let B := 8 * d
  let T := Behrend.sphere n d k
  let f : (Fin n → ℕ) → ZMod p := fun x => (Behrend.map B x : ZMod p)
  have hf_inj : Set.InjOn f T := by
    intro x hx y hy hxy
    have hxB : ∀ i, x i < B := fun i =>
      lt_of_lt_of_le (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i) (by omega)
    have hyB : ∀ i, y i < B := fun i =>
      lt_of_lt_of_le (Behrend.mem_box.mp (Behrend.sphere_subset_box hy) i) (by omega)
    have hxlt : Behrend.map B x < p := lt_of_lt_of_le (map_lt hxB) hp
    have hylt : Behrend.map B y < p := lt_of_lt_of_le (map_lt hyB) hp
    have hval : Behrend.map B x = Behrend.map B y := by
      have hv : ((Behrend.map B x : ZMod p)).val = ((Behrend.map B y : ZMod p)).val :=
        congrArg ZMod.val hxy
      rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at hv
    exact Behrend.map_injOn hxB hyB hval
  refine ⟨T.image f, ?_, ?_⟩
  · intro x' hx' y' hy' z' hz' a b ha hb hab heq
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
    let u : Fin n → ℕ := fun i => a * x i + b * y i
    let w : Fin n → ℕ := fun i => (a + b) * z i
    have hxd : ∀ i, x i < d := Behrend.mem_box.mp (Behrend.sphere_subset_box hx)
    have hyd : ∀ i, y i < d := Behrend.mem_box.mp (Behrend.sphere_subset_box hy)
    have hzd : ∀ i, z i < d := Behrend.mem_box.mp (Behrend.sphere_subset_box hz)
    have huB : ∀ i, u i < B := by
      intro i
      have h1 : a * x i < a * d := Nat.mul_lt_mul_of_pos_left (hxd i) ha
      have h2 : b * y i < b * d := Nat.mul_lt_mul_of_pos_left (hyd i) hb
      have h3 : a * d + b * d = (a + b) * d := by ring
      have h4 : (a + b) * d ≤ 8 * d := Nat.mul_le_mul_right d hab
      dsimp only [u, B]
      omega
    have hwB : ∀ i, w i < B := by
      intro i
      have h1 : (a + b) * z i < (a + b) * d := Nat.mul_lt_mul_of_pos_left (hzd i) (by omega)
      have h2 : (a + b) * d ≤ 8 * d := Nat.mul_le_mul_right d hab
      dsimp only [w, B]
      omega
    have hult : Behrend.map B u < p := lt_of_lt_of_le (map_lt huB) hp
    have hwlt : Behrend.map B w < p := lt_of_lt_of_le (map_lt hwB) hp
    have hzmod : (Behrend.map B u : ZMod p) = (Behrend.map B w : ZMod p) := by
      rw [map_linear, map_const_mul]
      push_cast
      exact heq
    have hmap_eq : Behrend.map B u = Behrend.map B w := by
      have hv := congrArg ZMod.val hzmod
      rwa [ZMod.val_natCast_of_lt hult, ZMod.val_natCast_of_lt hwlt] at hv
    have huw : u = w := Behrend.map_injOn huB hwB hmap_eq
    have hxy : x = y := sphere_rigid hx hy hz ha hb (fun i => congrFun huw i)
    rw [hxy]
  · rw [Finset.card_image_of_injOn hf_inj]
    exact hk

end BsdBehrendAux

theorem Conjectures.Bsd.ClosureBehrendPrimeCyclic : (by classical exact ∀ (A K : ℕ), Filter.Eventually (fun X : ℝ => ∃ (p : ℕ) (s : Finset (ZMod p)) (L : ℝ), Nat.Prime p ∧ X ^ A < (p : ℝ) ∧ (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 → (a : ZMod p) * x + b * y = (a + b) * z → x = y) ∧ 0 ≤ L ∧ L ^ K ≤ X ∧ (p : ℝ) ^ 2 ≤ (s.offDiag.card : ℝ) * L) Filter.atTop) := by
  classical
  intro A K
  let r : ℕ := 5 * K + 1
  have hr_pos : 0 < r := by omega
  let n : ℕ := r * (A + 3)
  have hn_ge3 : 3 ≤ n := by
    have : 1 * 3 ≤ r * (A + 3) := Nat.mul_le_mul hr_pos (by omega)
    simpa [n] using this
  let M0 : ℝ := max 2 (128 * (64 : ℝ) ^ n * (n : ℝ) ^ 2)
  have hM0_ge2 : 2 ≤ M0 := le_max_left _ _
  have hM0_pos : 0 < M0 := by linarith
  refine Filter.eventually_atTop.mpr ⟨M0 ^ r, fun X hX => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos hM0_pos r) hX
  let y : ℝ := X ^ ((r : ℝ)⁻¹)
  have hy_ge_M0 : M0 ≤ y := by
    have h1 : M0 = (M0 ^ r) ^ ((r : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast M0 r, ← Real.rpow_mul hM0_pos.le]
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      simp [hr0]
    rw [h1]
    exact Real.rpow_le_rpow (pow_nonneg hM0_pos.le r) hX (by positivity)
  have hy_ge2 : 2 ≤ y := le_trans hM0_ge2 hy_ge_M0
  have hy_pos : 0 < y := by linarith
  have hy_pow_r : y ^ r = X := by
    rw [← Real.rpow_natCast y r]
    dsimp only [y]
    rw [← Real.rpow_mul hX_pos.le]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    simp [hr0]
  let d : ℕ := ⌈y⌉₊
  have hy_le_d : y ≤ (d : ℝ) := Nat.le_ceil y
  have hd_le_2y : (d : ℝ) ≤ 2 * y := by
    have hlt : (d : ℝ) < y + 1 := Nat.ceil_lt_add_one hy_pos.le
    linarith
  have hd_ge2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ (d : ℝ) := le_trans hy_ge2 hy_le_d
    exact_mod_cast this
  let N : ℕ := (8 * d) ^ n
  have hN_ne : N ≠ 0 := pow_ne_zero n (by omega)
  obtain ⟨p, hp_prime, hN_lt_p, hp_le_2N⟩ := Nat.exists_prime_lt_and_le_two_mul N hN_ne
  obtain ⟨s, hs_avoid, hs_card⟩ := BsdBehrendAux.behrend_aux hN_lt_p.le
  refine ⟨p, s, y ^ 5, hp_prime, ?_, hs_avoid, by positivity, ?_, ?_⟩
  · have h1 : X ^ A = y ^ (r * A) := by
      rw [← hy_pow_r, pow_mul]
    have h2 : y ^ (r * A) ≤ y ^ n := by
      have hle : r * A ≤ n := Nat.mul_le_mul_left r (by omega)
      exact pow_le_pow_right₀ (by linarith) hle
    have h3 : y ^ n ≤ (d : ℝ) ^ n := pow_le_pow_left₀ hy_pos.le hy_le_d n
    have h4 : (d : ℝ) ^ n ≤ (N : ℝ) := by
      have hnat : d ^ n ≤ (8 * d) ^ n := Nat.pow_le_pow_left (by omega) n
      exact_mod_cast hnat
    have h5 : (N : ℝ) < (p : ℝ) := by exact_mod_cast hN_lt_p
    linarith
  · calc (y ^ 5) ^ K = y ^ (5 * K) := by rw [← pow_mul]
      _ ≤ y ^ r := pow_le_pow_right₀ (by linarith) (by omega)
      _ = X := hy_pow_r
  · have hdn_pos : (0 : ℝ) < (d : ℝ) ^ n := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hs_ge : (d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2) ≤ (s.card : ℝ) := by
      simpa [Nat.cast_pow, Nat.cast_mul] using hs_card
    have hs_ge2 : 2 ≤ (s.card : ℝ) := by
      have h64 : (1 : ℝ) ≤ (64 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hy_ge_2n : 2 * (n : ℝ) ≤ y := by
        have hM := le_trans (le_max_right 2 (128 * (64 : ℝ) ^ n * (n : ℝ) ^ 2)) hy_ge_M0
        nlinarith
      have hdn_ge : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ n :=
        pow_le_pow_right₀ (by linarith) hn_ge3
      have hdiv : 2 ≤ (d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact le_trans hdiv hs_ge
    have hoff_eq : (s.offDiag.card : ℝ) = (s.card : ℝ) * ((s.card : ℝ) - 1) := by
      have hnat : s.offDiag.card = s.card * s.card - s.card := s.offDiag_card
      have hle : s.card ≤ s.card * s.card := Nat.le_mul_self s.card
      rw [hnat, Nat.cast_sub hle, Nat.cast_mul]
      ring
    have hoff_ge : (s.card : ℝ) ^ 2 / 2 ≤ (s.offDiag.card : ℝ) := by
      rw [hoff_eq]
      nlinarith
    have hoff_ge2 : ((d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2)) ^ 2 / 2 ≤ (s.offDiag.card : ℝ) := by
      have hsq : ((d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2)) ^ 2 ≤ (s.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hs_ge 2
      linarith
    have hp_ub : (p : ℝ) ≤ 2 * (8 : ℝ) ^ n * (d : ℝ) ^ n := by
      have hp_cast : (p : ℝ) ≤ (2 * (8 * d) ^ n : ℕ) := by exact_mod_cast hp_le_2N
      simpa [Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc] using hp_cast
    have hp2_ub : (p : ℝ) ^ 2 ≤ 4 * (64 : ℝ) ^ n * (d : ℝ) ^ (2 * n) := by
      have h1 : (p : ℝ) ^ 2 ≤ (2 * (8 : ℝ) ^ n * (d : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp_ub 2
      have h2 : (2 * (8 : ℝ) ^ n * (d : ℝ) ^ n) ^ 2 = 4 * (64 : ℝ) ^ n * (d : ℝ) ^ (2 * n) := by
        have h8 : ((8 : ℝ) ^ n) ^ 2 = (64 : ℝ) ^ n := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hd2 : ((d : ℝ) ^ n) ^ 2 = (d : ℝ) ^ (2 * n) := by
          rw [← pow_mul, mul_comm]
        calc (2 * (8 : ℝ) ^ n * (d : ℝ) ^ n) ^ 2
            = 4 * ((8 : ℝ) ^ n) ^ 2 * ((d : ℝ) ^ n) ^ 2 := by ring
          _ = 4 * (64 : ℝ) ^ n * (d : ℝ) ^ (2 * n) := by rw [h8, hd2]
      linarith
    have hd4_le : (d : ℝ) ^ 4 ≤ 16 * y ^ 4 := by
      have h := pow_le_pow_left₀ hd_pos.le hd_le_2y 4
      linarith [show (2 * y) ^ 4 = 16 * y ^ 4 by ring]
    have hy_big : 128 * (64 : ℝ) ^ n * (n : ℝ) ^ 2 ≤ y :=
      le_trans (le_max_right _ _) hy_ge_M0
    have hy5_ge : 8 * (64 : ℝ) ^ n * (n : ℝ) ^ 2 * (d : ℝ) ^ 4 ≤ y ^ 5 := by
      have h1 : 128 * (64 : ℝ) ^ n * (n : ℝ) ^ 2 * y ^ 4 ≤ y * y ^ 4 :=
        mul_le_mul_of_nonneg_right hy_big (by positivity)
      have h2 : 8 * (64 : ℝ) ^ n * (n : ℝ) ^ 2 * (d : ℝ) ^ 4 ≤
          8 * (64 : ℝ) ^ n * (n : ℝ) ^ 2 * (16 * y ^ 4) :=
        mul_le_mul_of_nonneg_left hd4_le (by positivity)
      linarith [show y * y ^ 4 = y ^ 5 by ring,
        show 8 * (64 : ℝ) ^ n * (n : ℝ) ^ 2 * (16 * y ^ 4) =
          128 * (64 : ℝ) ^ n * (n : ℝ) ^ 2 * y ^ 4 by ring]
    have hkey : 4 * (64 : ℝ) ^ n * (d : ℝ) ^ (2 * n) ≤
        ((d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2)) ^ 2 / 2 * y ^ 5 := by
      have hden : 0 < 2 * ((n : ℝ) ^ 2 * (d : ℝ) ^ 4) := by positivity
      have hlhs : ((d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2)) ^ 2 / 2 * y ^ 5 =
          ((d : ℝ) ^ (2 * n) * y ^ 5) / (2 * ((n : ℝ) ^ 2 * (d : ℝ) ^ 4)) := by
        have hd2n : ((d : ℝ) ^ n) ^ 2 = (d : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
        rw [div_pow, hd2n, mul_pow, show ((d : ℝ) ^ 2) ^ 2 = (d : ℝ) ^ 4 by ring]
        ring
      rw [hlhs, le_div_iff₀ hden]
      have hm : (d : ℝ) ^ (2 * n) * (8 * (64 : ℝ) ^ n * (n : ℝ) ^ 2 * (d : ℝ) ^ 4) ≤
          (d : ℝ) ^ (2 * n) * y ^ 5 :=
        mul_le_mul_of_nonneg_left hy5_ge (by positivity)
      linarith
    have hfinal : ((d : ℝ) ^ n / ((n : ℝ) * (d : ℝ) ^ 2)) ^ 2 / 2 * y ^ 5 ≤
        (s.offDiag.card : ℝ) * y ^ 5 :=
      mul_le_mul_of_nonneg_right hoff_ge2 (by positivity)
    linarith
