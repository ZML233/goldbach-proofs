import Mathlib
import Main
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A120Affine
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.B03Sites
import Conjectures.Erdos.SmoothTriplesCofactorEulerProduct

open Finset Filter
open scoped BigOperators Topology
noncomputable section

namespace SelbergWeight06

def N (X : ℝ) := ⌊X⌋₊ - 1
def Z (X : ℝ) := ⌊Real.rpow X (1 / 50 : ℝ)⌋₊
def μ : ℕ → ℝ := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ)
def G_at (z : ℕ) : ℝ :=
  (Finset.Icc 1 z).sum (fun n => (μ n)^2 / (n.totient : ℝ))
def G (X : ℝ) : ℝ :=
  (Finset.Icc 1 (Z X)).sum (fun n => (μ n)^2 / (n.totient : ℝ))
def lamS (X : ℝ) := fun d : ℕ => (d : ℝ) * (Finset.Icc 1 (Z X / d)).sum
  (fun j => μ j * μ (j * d) / (G X * ((j * d).totient : ℝ)))
def V (X : ℝ) := fun a : ℕ => ((Finset.Icc 1 (Z X)).sum
  (fun d => if d ∣ a then lamS X d else 0))^2
def rows (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (N X)).filter (fun a : ℕ => X^999 < (a : ℝ)^1000)
def H (X : ℝ) (a : ℕ) : ℕ := N X / a
open scoped Classical in
def goodRows (X δ : ℝ) := (rows X).filter
  (fun a => ∀ p : ℕ, p.Prime → p ∣ a → X ^ δ < (p : ℝ))
open scoped Classical in
def badRows (X δ : ℝ) := (rows X).filter
  (fun a => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ (p : ℝ) ≤ X ^ δ)

def w (d : ℕ) : ℝ := μ d ^ 2 / (d.totient : ℝ)

lemma w_nonneg (d : ℕ) : 0 ≤ w d := by unfold w; positivity
lemma V_nonneg (X : ℝ) (a : ℕ) : 0 ≤ V X a := sq_nonneg _
lemma G_nonneg (X : ℝ) : 0 ≤ G X := sum_nonneg fun d _ => w_nonneg d

lemma mu_zero {d : ℕ} (h : ¬ Squarefree d) : μ d = 0 := by
  simp [μ, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

lemma mu_sq {d : ℕ} (h : Squarefree d) : μ d ^ 2 = 1 := by
  unfold μ
  exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree h

lemma mu_abs {d : ℕ} (h : Squarefree d) : |μ d| = 1 := by
  unfold μ
  exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree h

lemma mu_mul {a b : ℕ} (h : a.Coprime b) : μ (a*b) = μ a * μ b := by
  unfold μ
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul]

lemma w_eq {d : ℕ} (h : Squarefree d) : w d = 1 / (d.totient : ℝ) := by
  rw [w, mu_sq h]

lemma w_zero {d : ℕ} (h : ¬ Squarefree d) : w d = 0 := by
  simp [w, mu_zero h]

lemma w_mul {a b : ℕ} (h : a.Coprime b) : w (a*b) = w a * w b := by
  rw [w, w, w, mu_mul h, Nat.totient_mul h, Nat.cast_mul, mul_pow, div_mul_div_comm]

lemma w_le_one (d : ℕ) : w d ≤ 1 := by
  by_cases hd : Squarefree d
  · have ht := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)
    rw [w_eq hd]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show (1 : ℝ) ≤ d.totient by exact_mod_cast ht) |>.trans (by norm_num)
  · rw [w_zero hd]; norm_num

lemma sum_w_divisors {d : ℕ} (hd : Squarefree d) :
    (∑ m ∈ d.divisors, w m) = (d : ℝ) * w d := by
  calc
    _ = ∑ m ∈ d.divisors, ((d / m).totient : ℝ) * w d := by
      refine sum_congr rfl fun m hm => ?_
      have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hm)
      have hs : Squarefree (d / m * m) := he.symm ▸ hd
      have hc := Nat.coprime_of_squarefree_mul hs
      have ht : 0 < ((d / m).totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.of_mul_left.ne_zero))
      have ew : w d = w (d / m) * w m := by rw [← w_mul hc, he]
      rw [ew, w_eq hs.of_mul_left, ← mul_assoc, mul_one_div, div_self ht.ne', one_mul]
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_div_divisors d Nat.totient, Nat.sum_totient]

lemma one_le_G (X : ℝ) (hz : 1 ≤ Z X) : 1 ≤ G X := by
  have h := single_le_sum (f := w) (fun d _ => w_nonneg d)
    (show 1 ∈ Icc 1 (Z X) from mem_Icc.mpr ⟨le_rfl, hz⟩)
  simpa only [w, μ, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow,
    Nat.totient_one, Nat.cast_one, div_one, G] using h

lemma G_pos (X : ℝ) (hz : 1 ≤ Z X) : 0 < G X := lt_of_lt_of_le zero_lt_one (one_le_G X hz)

lemma Z_ge_one {X : ℝ} (hX : 1 ≤ X) : 1 ≤ Z X :=
  Nat.floor_pos.mpr (Real.one_le_rpow hX (by norm_num))

lemma sum_multiples {d : ℕ} (hd : 0 < d) (z : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Icc 1 (z/d), f (j*d)) =
      ∑ m ∈ Icc 1 z with d ∣ m, f m := by
  refine sum_bij (fun j _ => j*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos a hd, (Nat.le_div_iff_mul_le hd).mp b⟩,
      dvd_mul_left _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hd h
  · intro m hm
    obtain ⟨hi,h⟩ := mem_filter.mp hm
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    exact ⟨m/d, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a h) hd,
      Nat.div_le_div_right b⟩, Nat.div_mul_cancel h⟩

lemma sum_Icc_ones (n : ℕ) : (∑ _i ∈ Icc 1 n, (1 : ℝ)) = n := by
  simp [Nat.card_Icc]

lemma count_multiples {d : ℕ} (hd : 0 < d) (t : ℕ) :
    (∑ a ∈ Icc 1 t, if d ∣ a then (1 : ℝ) else 0) = ↑(t/d) := by
  rw [← sum_filter, ← sum_multiples hd t (fun _ => 1), sum_Icc_ones]

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
lemma rad_sf (n : ℕ) : Squarefree (rad n) := Nat.squarefree_prod_primeFactors n
lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

lemma rad_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : rad a ∣ rad b :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hb.ne')

def fiber (z k : ℕ) := (Icc 1 z).filter (fun m => rad m = k)
def reciprocals (s : Finset ℕ) := ∑ m ∈ s, (m : ℝ)⁻¹

lemma fiber_bound (z k : ℕ) : reciprocals (fiber z k) ≤ w k := by
  induction z using Nat.strong_induction_on generalizing k with
  | ind z ih =>
    by_cases hn : (fiber z k).Nonempty
    · obtain ⟨m,hm⟩ := hn
      obtain ⟨hm,hk⟩ := mem_filter.mp hm
      have hm0 : 0 < m := (mem_Icc.mp hm).1
      have hz : 0 < z := hm0.trans_le (mem_Icc.mp hm).2
      have hsf : Squarefree k := hk ▸ rad_sf m
      have hkp := Nat.pos_of_ne_zero hsf.ne_zero
      by_cases he : k = 1
      · subst he
        have hs : fiber z 1 ⊆ {1} := by
          intro a ha
          obtain ⟨ha,hr⟩ := mem_filter.mp ha
          have ha0 : 0 < a := (mem_Icc.mp ha).1
          rw [mem_singleton]
          by_contra hne
          obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
          have hmem := hp.mem_primeFactors hd ha0.ne'
          have hp1 : p ∣ rad a := Finset.dvd_prod_of_mem (fun x : ℕ => x) hmem
          rw [hr] at hp1
          exact hp.ne_one (Nat.eq_one_of_dvd_one hp1)
        refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => inv_nonneg.mpr
          (Nat.cast_nonneg (α := ℝ) i))).trans ?_
        simp [w_eq squarefree_one]
      have hkt : 1 < k := by omega
      let s := (Icc 1 (z/k)).filter (fun j => rad j ∣ k)
      have hsub : fiber z k ⊆ s.image (fun j => j*k) := by
        intro a ha
        obtain ⟨ha,hr⟩ := mem_filter.mp ha
        obtain ⟨hp,hb⟩ := mem_Icc.mp ha
        have hd : k ∣ a := hr ▸ rad_dvd a
        have hr' := rad_mono (Nat.div_dvd_of_dvd hd) hp
        rw [hr] at hr'
        exact mem_image.mpr ⟨a/k, mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hp hd) hkp, Nat.div_le_div_right hb⟩, hr'⟩,
          Nat.div_mul_cancel hd⟩
      have hh : reciprocals s ≤ (k : ℝ) * w k := by
        rw [← sum_w_divisors hsf]
        unfold reciprocals
        rw [← sum_fiberwise_of_maps_to (g := rad) (t := k.divisors)
          (fun a ha => Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2,hkp.ne'⟩)]
        refine sum_le_sum fun b _ => le_trans ?_ (ih (z/k) (Nat.div_lt_self hz hkt) b)
        exact sum_le_sum_of_subset_of_nonneg
          (fun a ha => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,
            (mem_filter.mp ha).2⟩) (fun a _ _ => by positivity)
      unfold reciprocals
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)).trans ?_
      rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hkp h)]
      simp_rw [Nat.cast_mul, mul_inv]
      rw [← sum_mul]
      have hk0 : 0 < (k : ℝ) := by exact_mod_cast hkp
      calc
        _ ≤ ((k : ℝ) * w k) * (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by field_simp
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simpa [reciprocals] using w_nonneg k

theorem G_lower (X : ℝ) (_hX : 1 ≤ X) : Real.log ((Z X : ℝ) + 1) ≤ G X := by
  have hh := log_add_one_le_harmonic (Z X)
  simp only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum,
    Rat.cast_inv, Rat.cast_natCast] at hh
  refine hh.trans ?_
  have hmap : ∀ a ∈ Icc 1 (Z X), rad a ∈ Icc 1 (Z X) := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (rad_sf a).ne_zero,
      (Nat.le_of_dvd ha (rad_dvd a)).trans hb⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  exact sum_le_sum fun k _ => fiber_bound (Z X) k


lemma lam_zero (X : ℝ) {d : ℕ} (hd : ¬ Squarefree d) : lamS X d = 0 := by
  unfold lamS
  suffices h : ∀ j : ℕ, μ (j*d) = 0 by simp [h]
  exact fun j => mu_zero fun he => hd he.of_mul_right

lemma lam_budget (X : ℝ) {d : ℕ} (hd : Squarefree d) :
    (∑ j ∈ Icc 1 (Z X / d) with j.Coprime d, w j) * ((d : ℝ) * w d) ≤ G X := by
  classical
  let s := (Icc 1 (Z X / d)).filter (fun j => j.Coprime d)
  let f : ℕ × ℕ → ℕ := fun a => a.1 * a.2
  have hd0 := Nat.pos_of_ne_zero hd.ne_zero
  have hi : Set.InjOn f ↑(s ×ˢ d.divisors) := by
    rintro ⟨j,m⟩ ha ⟨i,n⟩ hb he
    obtain ⟨hj,hm⟩ := mem_product.mp ha
    obtain ⟨hi,hn⟩ := mem_product.mp hb
    change j*m = i*n at he
    have hmn := congrArg (fun a => Nat.gcd a d) he
    rw [Nat.gcd_mul_of_coprime_of_dvd (mem_filter.mp hj).2 (Nat.dvd_of_mem_divisors hm),
      Nat.gcd_mul_of_coprime_of_dvd (mem_filter.mp hi).2 (Nat.dvd_of_mem_divisors hn)] at hmn
    change m = n at hmn
    subst n
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors hm) he) rfl
  have hsub : (s ×ˢ d.divisors).image f ⊆ Icc 1 (Z X) := by
    intro a ha
    obtain ⟨⟨j,m⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hj,hm⟩ := mem_product.mp h
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp (mem_filter.mp hj).1
    exact mem_Icc.mpr ⟨Nat.mul_pos hj1 (Nat.pos_of_mem_divisors hm),
      (Nat.mul_le_mul_left j (Nat.le_of_dvd hd0 (Nat.dvd_of_mem_divisors hm))).trans
        ((Nat.le_div_iff_mul_le hd0).mp hj2)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun i _ _ => w_nonneg i))
  rw [sum_image hi, sum_product, ← sum_w_divisors hd, sum_mul]
  refine le_of_eq (sum_congr rfl fun j hj => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun m hm =>
    (w_mul ((mem_filter.mp hj).2.coprime_dvd_right (Nat.dvd_of_mem_divisors hm))).symm

theorem abs_lamS_le_one (X : ℝ) (d : ℕ) : |lamS X d| ≤ 1 := by
  by_cases hd : Squarefree d
  · by_cases hz : 1 ≤ Z X
    · have hg := G_pos X hz
      let s := (Icc 1 (Z X / d)).filter (fun j => j.Coprime d)
      have he : lamS X d = μ d * ((∑ j ∈ s, w j) * ((d : ℝ) * w d)) / G X := by
        unfold lamS
        rw [mul_sum]
        symm
        unfold s
        rw [sum_filter, sum_mul, mul_sum, sum_div]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j.Coprime d
        · rw [if_pos hj, w_eq hd]
          simp only [w, mu_mul hj, Nat.totient_mul hj, Nat.cast_mul, div_eq_mul_inv, mul_inv]
          ring
        · have hz' : ¬ Squarefree (j*d) := fun h => hj (Nat.coprime_of_squarefree_mul h)
          simp [hj, mu_zero hz']
      have h0 : 0 ≤ (∑ j ∈ s, w j) * ((d : ℝ) * w d) :=
        mul_nonneg (sum_nonneg fun j _ => w_nonneg j) (mul_nonneg (by positivity) (w_nonneg d))
      rw [he, abs_div, abs_mul, mu_abs hd, abs_of_nonneg h0, one_mul, abs_of_pos hg,
        div_le_iff₀ hg, one_mul]
      exact lam_budget X hd
    · have he : Z X = 0 := by omega
      simp [lamS, he]
  · simp [lam_zero X hd]

lemma filter_divisors {n z : ℕ} (hn : 0 < n) (hz : n ≤ z) :
    (Icc 1 z).filter (fun d => d ∣ n) = n.divisors := by
  ext d
  rw [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2,hn.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,
    (Nat.le_of_dvd hn h.1).trans hz⟩,h.1⟩⟩

lemma sum_mu (n : ℕ) : (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  unfold μ
  rw [← Int.cast_sum, h]
  split <;> norm_num

lemma inner_mu {m k z : ℕ} (hm : 0 < m) (hmz : m ≤ z) (hk : 0 < k) :
    (∑ d ∈ Icc 1 z, if k ∣ d ∧ d ∣ m then μ (m/d) else 0) =
      if m = k then 1 else 0 := by
  by_cases h : k ∣ m
  · have hkq : 0 < m/k := Nat.div_pos (Nat.le_of_dvd hm h) hk
    have hq : m/k = 1 ↔ m = k := by
      constructor
      · intro he
        simpa [he] using (Nat.div_mul_cancel h).symm
      · rintro rfl
        exact Nat.div_self hk
    have hite : (if m = k then (1 : ℝ) else 0) = if m / k = 1 then 1 else 0 := by
      simp only [hq]
    rw [hite, ← sum_filter, ← sum_mu, ← Nat.sum_div_divisors (m/k) μ]
    symm
    refine sum_bij (fun j _ => j*k) ?_ ?_ ?_ ?_
    · intro j hj
      have hd : j * k ∣ m := by
        rw [mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd h).mp (Nat.dvd_of_mem_divisors hj)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hj) hk,
        (Nat.le_of_dvd hm hd).trans hmz⟩,dvd_mul_left _ _,hd⟩
    · intro a _ b _ he
      exact Nat.eq_of_mul_eq_mul_right hk he
    · intro d hd
      obtain ⟨_,hk',hd'⟩ := mem_filter.mp hd
      refine ⟨d/k,Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h).mpr ?_,hkq.ne'⟩,
        Nat.div_mul_cancel hk'⟩
      rwa [mul_comm, Nat.div_mul_cancel hk']
    · intro j _
      rw [Nat.div_div_eq_div_mul, mul_comm k j]
  · have hne : m ≠ k := by rintro rfl; exact h dvd_rfl
    rw [show (if m = k then (1 : ℝ) else 0) = 0 by simp [hne]]
    refine sum_eq_zero fun d _ => ?_
    have hf : ¬ (k ∣ d ∧ d ∣ m) := fun he => h (he.1.trans he.2)
    simp [hf]

def Y (X : ℝ) (m : ℕ) := μ m / (G X * (m.totient : ℝ))

def transform (X : ℝ) (u : ℕ → ℕ) (k : ℕ) :=
  ∑ d ∈ Icc 1 (Z X), if k ∣ u d then lamS X d / (u d : ℝ) else 0

lemma lam_div (X : ℝ) {d : ℕ} (hd : 0 < d) :
    lamS X d / (d : ℝ) =
      ∑ m ∈ Icc 1 (Z X), if d ∣ m then μ (m/d) * Y X m else 0 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [lamS, mul_div_cancel_left₀ _ hd', ← sum_filter,
    ← sum_multiples hd (Z X) (fun m => μ (m/d) * Y X m)]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.mul_div_cancel _ hd, Y, mul_div_assoc]

lemma transform_id (X : ℝ) {k : ℕ} (hk : 0 < k) :
    transform X id k = if k ≤ Z X then Y X k else 0 := by
  unfold transform
  calc
    _ = ∑ d ∈ Icc 1 (Z X), ∑ m ∈ Icc 1 (Z X),
        (if k ∣ d ∧ d ∣ m then μ (m/d) else 0) * Y X m := by
      refine sum_congr rfl fun d hd => ?_
      simp only [id_eq, lam_div X (mem_Icc.mp hd).1]
      by_cases h : k ∣ d <;> simp [h, ite_mul]
    _ = ∑ m ∈ Icc 1 (Z X), if m = k then Y X m else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨a,b⟩ := mem_Icc.mp hm
      rw [← sum_mul, inner_mu a b hk]
      split <;> simp
    _ = _ := by simp [mem_Icc, show 1 ≤ k from hk]

lemma diag_Y (X : ℝ) (k : ℕ) :
    (k.totient : ℝ) * Y X k ^ 2 = w k / G X ^ 2 := by
  by_cases ht : (k.totient : ℝ) = 0
  · simp [Y,w,ht]
  by_cases hg : G X = 0
  · simp [Y,w,hg]
  unfold Y w
  field_simp


lemma floor_close (t : ℕ) {d : ℕ} (hd : 0 < d) :
    |(↑(t/d) : ℝ) - (t : ℝ) / d| ≤ 1 := by
  have h : (t : ℝ) / d < ↑(t/d) + (1 : ℝ) := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hd), add_mul, one_mul]
    exact_mod_cast (show t < t / d * d + d from Nat.lt_div_mul_add hd)
  rw [abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
  linarith

lemma pair_bound (X : ℝ) (t d e : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∑ n ∈ Icc 1 t, (if a ∣ n then lamS X d else 0) *
        (if b ∣ n then lamS X e else 0)) ≤
    (t : ℝ) * ((a.gcd b : ℝ) * (lamS X d / (a : ℝ)) * (lamS X e / (b : ℝ))) + 1 := by
  let c := a.lcm b
  have hc : 0 < c := Nat.lcm_pos ha hb
  have hi : ∀ n : ℕ, (if a ∣ n then lamS X d else 0) * (if b ∣ n then lamS X e else 0) =
      (if c ∣ n then (1 : ℝ) else 0) * (lamS X d * lamS X e) := by
    intro n
    by_cases h : a ∣ n <;> by_cases k : b ∣ n <;> simp [c,Nat.lcm_dvd_iff,h,k]
  simp_rw [hi]
  rw [← sum_mul, count_multiples hc]
  have he : (t : ℝ) * ((a.gcd b : ℝ) * (lamS X d / (a : ℝ)) * (lamS X e / (b : ℝ))) =
      (t : ℝ) / c * (lamS X d * lamS X e) := by
    have hg : (a.gcd b : ℝ) * (c : ℝ) = (a : ℝ)*b := by
      exact_mod_cast Nat.gcd_mul_lcm a b
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
    field_simp
    linear_combination (t : ℝ) * lamS X d * lamS X e * hg
  rw [he]
  have herr : |((↑(t/c) : ℝ) - (t : ℝ)/c) * (lamS X d * lamS X e)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_one₀ (floor_close t hc) (by positivity)
      (mul_le_one₀ (abs_lamS_le_one X d) (abs_nonneg _) (abs_lamS_le_one X e))
  linarith [(le_abs_self _).trans herr]

def diagonal (X : ℝ) (u : ℕ → ℕ) :=
  ∑ k ∈ Icc 1 (Z X), (k.totient : ℝ) * (transform X u k)^2

lemma triple_swap (s t : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ s, ∑ d ∈ t, ∑ e ∈ t, f a d e) =
      ∑ d ∈ t, ∑ e ∈ t, ∑ a ∈ s, f a d e := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma diagonal_eq (X : ℝ) (u : ℕ → ℕ)
    (hu : ∀ d ∈ Icc 1 (Z X), u d ∈ Icc 1 (Z X)) :
    diagonal X u =
    ∑ d ∈ Icc 1 (Z X), ∑ e ∈ Icc 1 (Z X),
      ((u d).gcd (u e) : ℝ) * (lamS X d / (u d : ℝ)) * (lamS X e / (u e : ℝ)) := by
  unfold diagonal transform
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [triple_swap]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e _ => ?_
  obtain ⟨ha,hb⟩ := mem_Icc.mp (hu d hd)
  have hp := Nat.gcd_pos_of_pos_left (u e) ha
  have hz := (Nat.gcd_le_left (u e) ha).trans hb
  calc
    _ = ∑ k ∈ Icc 1 (Z X),
        (if k ∣ (u d).gcd (u e) then (k.totient : ℝ) else 0) *
          (lamS X d / (u d : ℝ)) * (lamS X e / (u e : ℝ)) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ∣ u d <;> by_cases h' : k ∣ u e <;>
        simp [Nat.dvd_gcd_iff,h,h',mul_assoc]
    _ = _ := by
      rw [← sum_mul, ← sum_mul, ← sum_filter, filter_divisors hp hz, ← Nat.cast_sum,
        Nat.sum_totient]

set_option maxHeartbeats 800000 in
lemma quad_bound (X : ℝ) (t : ℕ) (u : ℕ → ℕ)
    (hu : ∀ d ∈ Icc 1 (Z X), u d ∈ Icc 1 (Z X)) :
    (∑ a ∈ Icc 1 t, (∑ d ∈ Icc 1 (Z X), if u d ∣ a then lamS X d else 0)^2) ≤
      (t : ℝ) * diagonal X u + (Z X : ℝ)^2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [triple_swap, diagonal_eq X u hu]
  calc
    _ ≤ ∑ d ∈ Icc 1 (Z X), ∑ e ∈ Icc 1 (Z X),
        ((t : ℝ) * (((u d).gcd (u e) : ℝ) * (lamS X d / (u d : ℝ)) *
          (lamS X e / (u e : ℝ))) + 1) := by
      exact sum_le_sum fun d hd => sum_le_sum fun e he =>
        pair_bound X t d e (mem_Icc.mp (hu d hd)).1 (mem_Icc.mp (hu e he)).1
    _ = _ := by
      simp_rw [sum_add_distrib, ← mul_sum]
      simp [Nat.card_Icc, sq]

lemma diagonal_id (X : ℝ) : diagonal X id = 1 / G X := by
  calc
    _ = ∑ k ∈ Icc 1 (Z X), w k / G X ^ 2 := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨a,b⟩ := mem_Icc.mp hk
      simp only [transform_id X a, b, ↓reduceIte, diag_Y]
    _ = _ := by
      rw [← sum_div]
      change G X / G X ^ 2 = _
      by_cases h : G X = 0
      · simp [h]
      field_simp

theorem selberg_quad_sum (X : ℝ) (t : ℕ) :
    (∑ a ∈ Finset.Icc 1 t, V X a) ≤ (t : ℝ) / G X + (Z X : ℝ)^2 := by
  have h := quad_bound X t id fun _ hd => hd
  rw [diagonal_id, mul_one_div] at h
  exact h

def drop (p d : ℕ) := if p ∣ d then d / p else d

lemma drop_mem {p d z : ℕ} (hp : p.Prime) (hd : d ∈ Icc 1 z) :
    drop p d ∈ Icc 1 z := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hd
  unfold drop
  split
  next h => exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha h) hp.pos,
    (Nat.div_le_self d p).trans hb⟩
  next => exact mem_Icc.mpr ⟨ha,hb⟩

lemma drop_dvd {p : ℕ} (hp : p.Prime) (d n : ℕ) :
    drop p d ∣ n ↔ d ∣ n*p := by
  by_cases h : p ∣ d
  · simp only [drop,h,↓reduceIte]
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨r, by rw [mul_right_comm, Nat.div_mul_cancel h]⟩
    · intro hdiv
      have hh : d/p*p ∣ n*p := by rwa [Nat.div_mul_cancel h]
      exact Nat.dvd_of_mul_dvd_mul_right hp.pos hh
  · simp only [drop,h,↓reduceIte]
    exact (hp.coprime_iff_not_dvd.mpr h).symm.dvd_mul_right.symm

lemma drop_transform_zero (X : ℝ) {p k : ℕ} (hp : p.Prime) (hk : p ∣ k) :
    transform X (drop p) k = 0 := by
  refine sum_eq_zero fun d _ => ?_
  split
  next hd =>
    have h := hk.trans hd
    have hs : ¬ Squarefree d := by
      intro hs
      unfold drop at h
      split at h
      next hpd =>
        have hc := Nat.coprime_of_squarefree_mul
          (show Squarefree (d/p*p) by rwa [Nat.div_mul_cancel hpd])
        exact (hp.coprime_iff_not_dvd.mp hc.symm) h
      next hpd => exact hpd h
    rw [lam_zero X hs, zero_div]
  next => rfl

lemma drop_transform (X : ℝ) {p k : ℕ} (hp : p.Prime) (hk : ¬p ∣ k) :
    transform X (drop p) k = transform X id k + ((p : ℝ) - 1) * transform X id (k*p) := by
  have hc := hp.coprime_iff_not_dvd.mpr hk
  unfold transform
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  simp only [id_eq]
  by_cases h : p ∣ d
  · have hc' : k*p ∣ d ↔ k ∣ d := by
      exact ⟨fun he => dvd_trans (dvd_mul_right _ _) he,
        fun he => hc.symm.mul_dvd_of_dvd_of_dvd he h⟩
    have ha : k ∣ d/p ↔ k ∣ d := by
      rw [Nat.dvd_div_iff_mul_dvd h, mul_comm p k, hc']
    simp only [drop,h,↓reduceIte,ha,hc']
    split
    next =>
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hv : (↑(d/p) : ℝ) = (d : ℝ) / p := Nat.cast_div h hp'
      rw [hv, div_div_eq_mul_div]
      ring
    next => ring
  · have h' : ¬ k*p ∣ d := fun e => h (dvd_trans (dvd_mul_left _ _) e)
    simp [drop,h,h']

lemma Y_cancel (X : ℝ) {p k : ℕ} (hp : p.Prime) (hk : ¬p ∣ k) :
    Y X k + ((p : ℝ) - 1) * Y X (k*p) = 0 := by
  have hc := (hp.coprime_iff_not_dvd.mpr hk).symm
  have hμ : μ p = -1 := by simp [μ, ArithmeticFunction.moebius_apply_prime hp]
  have he : (p : ℝ) - 1 ≠ 0 := by
    have : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  unfold Y
  rw [mu_mul hc, hμ, Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  have h1 : ((p : ℝ) - 1) * (μ k * -1 / (G X * ((k.totient : ℝ) * ((p : ℝ) - 1)))) =
      -(μ k / (G X * (k.totient : ℝ))) := by
    rw [← mul_assoc (G X), ← div_div, mul_div_cancel₀ _ he]
    ring
  rw [h1, add_neg_cancel]


lemma gap_eq (z l : ℕ) :
    G_at z - G_at (z/l) = ∑ k ∈ Icc 1 z, if k ≤ z/l then 0 else w k := by
  have he : (Icc 1 z).filter (fun k => k ≤ z/l) = Icc 1 (z/l) := by
    ext k
    simp only [mem_filter, mem_Icc]
    have := Nat.div_le_self z l
    omega
  change (∑ k ∈ Icc 1 z, w k) - (∑ k ∈ Icc 1 (z/l), w k) = _
  rw [← he, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  split <;> simp

lemma diagonal_drop (X : ℝ) {p : ℕ} (hp : p.Prime) :
    diagonal X (drop p) ≤ (G X - G_at (Z X / p)) / G X ^ 2 := by
  change _ ≤ (G_at (Z X) - G_at (Z X / p)) / G X ^ 2
  rw [gap_eq, sum_div]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨ha,hb⟩ := mem_Icc.mp hk
  by_cases h : p ∣ k
  · rw [drop_transform_zero X hp h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact div_nonneg (by split; exact le_rfl; exact w_nonneg _) (sq_nonneg _)
  rw [drop_transform X hp h, transform_id X ha, transform_id X (Nat.mul_pos ha hp.pos)]
  by_cases hh : k ≤ Z X / p
  · have hh' := (Nat.le_div_iff_mul_le hp.pos).mp hh
    simp [hh,hh',hb,Y_cancel X hp h]
  · have hh' := mt (Nat.le_div_iff_mul_le hp.pos).mpr hh
    simp [hh,hh',hb,diag_Y]

theorem selberg_mult_prime (X : ℝ) (t l : ℕ) (hl : l.Prime) (_hlZ : l ≤ Z X) :
    (∑ a ∈ (Finset.Icc 1 t).filter (fun a => l ∣ a), V X a) ≤
      ((t : ℝ) / l) * ((G X - G_at (Z X / l)) / (G X)^2) + (Z X : ℝ)^2 := by
  rw [← sum_multiples hl.pos t (V X)]
  have h := quad_bound X (t/l) (drop l) fun _ hd => drop_mem hl hd
  simp_rw [drop_dvd hl] at h
  refine h.trans (add_le_add ?_ le_rfl)
  have ha : 0 ≤ diagonal X (drop l) := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul Nat.cast_div_le (diagonal_drop X hl) ha (by positivity)

def maj (n : ℕ) := ∑ d ∈ n.divisors, w d

lemma maj_nonneg (n : ℕ) : 0 ≤ maj n := sum_nonneg fun d _ => w_nonneg d

lemma w_maj {n : ℕ} (hn : 0 < n) : w n ≤ maj n * (n : ℝ)⁻¹ := by
  by_cases h : Squarefree n
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    unfold maj
    rw [sum_w_divisors h, mul_right_comm, mul_inv_cancel₀ hn', one_mul]
  · rw [w_zero h]
    exact mul_nonneg (maj_nonneg n) (by positivity)

lemma divisor_swap (z : ℕ) (f g : ℕ → ℝ) :
    (∑ n ∈ Icc 1 z, (∑ d ∈ n.divisors, f d) * g n) =
      ∑ d ∈ Icc 1 z, f d * ∑ j ∈ Icc 1 (z/d), g (j*d) := by
  calc
    _ = ∑ n ∈ Icc 1 z, ∑ d ∈ Icc 1 z, f d * (if d ∣ n then g n else 0) := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨a,b⟩ := mem_Icc.mp hn
      rw [← filter_divisors a b, sum_mul, sum_filter]
      exact sum_congr rfl fun d _ => by split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_sum, ← sum_filter, sum_multiples (mem_Icc.mp hd).1 z g]

def B₂ : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^2
lemma B₂_nonneg : 0 ≤ B₂ := tsum_nonneg fun i => by positivity
lemma invsq_le (z : ℕ) : (∑ n ∈ Icc 1 z, 1 / (n : ℝ)^2) ≤ B₂ :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum _
    (fun _ _ => by positivity)

lemma w_budget (z : ℕ) : (∑ d ∈ Icc 1 z, w d * (d : ℝ)⁻¹) ≤ B₂ ^ 2 := by
  calc
    _ ≤ ∑ d ∈ Icc 1 z, maj d * (1 / (d : ℝ)^2) := by
      refine sum_le_sum fun d hd => ?_
      have h := mul_le_mul_of_nonneg_right (w_maj (mem_Icc.mp hd).1)
        (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) d))
      simpa only [one_div, sq, mul_inv, mul_assoc] using h
    _ = ∑ d ∈ Icc 1 z, w d * ∑ j ∈ Icc 1 (z/d), 1 / ((↑(j*d) : ℝ)^2) :=
      divisor_swap z w (fun n => 1 / (n : ℝ)^2)
    _ ≤ ∑ d ∈ Icc 1 z, (1 / (d : ℝ)^2) * B₂ := by
      refine sum_le_sum fun d _ => ?_
      rw [show (∑ j ∈ Icc 1 (z/d), 1 / ((↑(j*d) : ℝ)^2)) =
        (1 / (d : ℝ)^2) * ∑ j ∈ Icc 1 (z/d), 1 / (j : ℝ)^2 by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [Nat.cast_mul, mul_pow, mul_comm ((j : ℝ)^2), div_mul_div_comm, one_mul]]
      refine le_trans (mul_le_of_le_one_left (by positivity) (w_le_one d)) ?_
      exact mul_le_mul_of_nonneg_left (invsq_le _) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul, sq B₂]
      exact mul_le_mul_of_nonneg_right (invsq_le z) B₂_nonneg

def harms (t : ℕ) := ∑ j ∈ Icc 1 t, (j : ℝ)⁻¹

lemma harms_upper (t : ℕ) : harms t ≤ 1 + Real.log (t : ℝ) := by
  simpa only [harms, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log t

lemma harms_lower (t : ℕ) : Real.log ((t : ℝ)+1) ≤ harms t := by
  simpa only [harms, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic t

lemma harms_diff (t : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    harms t - harms (t/l) ≤ 1 + Real.log (l : ℝ) := by
  have hl0 : 0 < l := by omega
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  by_cases ht : t = 0
  · simpa [ht] using (show (0 : ℝ) ≤ 1 + Real.log l by linarith [Real.log_nonneg hl'])
  have he : (t : ℝ) ≤ (↑(t/l) + (1 : ℝ)) * l := by
    rw [add_mul,one_mul]
    exact_mod_cast (show t < t / l * l + l from Nat.lt_div_mul_add hl0).le
  have hlog := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  linarith [harms_upper t, harms_lower (t/l)]

lemma maj_sum (z : ℕ) :
    (∑ n ∈ Icc 1 z, maj n * (n : ℝ)⁻¹) =
      ∑ d ∈ Icc 1 z, w d * (d : ℝ)⁻¹ * harms (z/d) := by
  unfold maj
  rw [divisor_swap z w (fun n => (n : ℝ)⁻¹)]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [Nat.cast_mul, mul_inv]
  rw [← sum_mul, harms]
  ring

def C_G : ℝ := B₂ ^ 2 * (1 + 1 / Real.log 2)
lemma C_G_nonneg : 0 ≤ C_G := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold C_G
  positivity

theorem G_diff_le (X : ℝ) (l : ℕ) (hl : 2 ≤ l) :
    G X - G_at (Z X / l) ≤ C_G * Real.log (2 * (l : ℝ)) := by
  let z := Z X
  have hsub : Icc 1 (z/l) ⊆ Icc 1 z := Icc_subset_Icc le_rfl (Nat.div_le_self z l)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hl'
  change (∑ n ∈ Icc 1 z, w n) - (∑ n ∈ Icc 1 (z/l), w n) ≤ _
  calc
    _ ≤ (∑ n ∈ Icc 1 z, maj n * (n : ℝ)⁻¹) -
          (∑ n ∈ Icc 1 (z/l), maj n * (n : ℝ)⁻¹) := by
      rw [← sum_sdiff_eq_sub hsub, ← sum_sdiff_eq_sub hsub]
      exact sum_le_sum fun _ hn => w_maj (mem_Icc.mp (mem_sdiff.mp hn).1).1
    _ ≤ ∑ d ∈ Icc 1 z, w d * (d : ℝ)⁻¹ * (1 + Real.log (l : ℝ)) := by
      rw [maj_sum, maj_sum]
      have ee : (∑ d ∈ Icc 1 (z/l), w d * (d : ℝ)⁻¹ * harms (z/l/d)) =
          ∑ d ∈ Icc 1 z, w d * (d : ℝ)⁻¹ * harms (z/l/d) := by
        refine sum_subset hsub fun d hd hn => ?_
        have hlt : z/l < d := by have := (mem_Icc.mp hd).1; simp [mem_Icc,this] at hn; omega
        simp [Nat.div_eq_of_lt hlt, harms]
      rw [ee, ← sum_sub_distrib]
      refine sum_le_sum fun d _ => ?_
      rw [← mul_sub, show z/l/d = z/d/l by rw [Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul,mul_comm l d]]
      exact mul_le_mul_of_nonneg_left (harms_diff _ hl)
        (mul_nonneg (w_nonneg d) (by positivity))
    _ ≤ B₂ ^ 2 * (1 + Real.log (l : ℝ)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (w_budget z) (by positivity)
    _ ≤ _ := by
      rw [C_G, mul_assoc, Real.log_mul (by norm_num) (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [add_mul, one_mul, mul_add, one_div_mul_cancel ht.ne']
      linarith [mul_nonneg (one_div_nonneg.mpr ht.le) hlog]


lemma N_le {X : ℝ} (hX : 0 ≤ X) : (N X : ℝ) ≤ X := by
  exact (Nat.cast_le.mpr (Nat.sub_le ⌊X⌋₊ 1)).trans (Nat.floor_le hX)

lemma G_log {X : ℝ} (hX : 1 ≤ X) : Real.log X / 50 ≤ G X := by
  have hp : 0 < X := by linarith
  have hh : X ^ (1/50 : ℝ) < (Z X : ℝ) + 1 := Nat.lt_floor_add_one _
  have h := Real.log_le_log (Real.rpow_pos_of_pos hp _) hh.le
  rw [Real.log_rpow hp] at h
  linarith [G_lower X hX]

lemma G_tendsto : Tendsto G atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_atTop.1 Real.tendsto_log_atTop) (50*b)] with X hX he
  linarith [G_log hX]

def Q (X : ℝ) := ⌊X ^ (1/1000 : ℝ)⌋₊

set_option maxRecDepth 8192 in
lemma H_le_Q {X : ℝ} (hX : 1 ≤ X) {a : ℕ} (ha : a ∈ rows X) :
    H X a ≤ Q X := by
  rw [rows, mem_filter] at ha
  obtain ⟨hi, hr⟩ := ha
  have hx : 0 < X := zero_lt_one.trans_le hX
  have h0 : 0 < a := (mem_Icc.mp hi).1
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr h0
  have hpow : X ^ (999 / 1000 : ℝ) ≤ (a : ℝ) := by
    by_contra! hh
    have he := pow_le_pow_left₀ ha'.le hh.le 1000
    rw [← Real.rpow_mul_natCast hx.le, show (999/1000 : ℝ) * (↑(1000 : ℕ) : ℝ) =
      (↑(999 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at he
    exact hr.not_ge he
  apply Nat.le_floor
  refine (Nat.cast_div_le (m := N X) (n := a)).trans ((div_le_iff₀ ha').mpr ?_)
  calc
    _ ≤ X := N_le hx.le
    _ = X ^ (1/1000 : ℝ) * X ^ (999/1000 : ℝ) := by
      rw [← Real.rpow_add hx, show (1/1000 : ℝ) + 999/1000 = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx.le _)

lemma harms_Q {X : ℝ} (hX : 1 ≤ X) :
    harms (Q X) ≤ 1 + Real.log X / 1000 := by
  have hx : 0 < X := by linarith
  have hq : 0 < Q X := Nat.floor_pos.mpr (Real.one_le_rpow hX (by norm_num))
  have he : (Q X : ℝ) ≤ X ^ (1/1000 : ℝ) := Nat.floor_le (by positivity)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hq) he
  rw [Real.log_rpow hx] at hl
  linarith [harms_upper (Q X)]

lemma H_expand {X : ℝ} (hX : 1 ≤ X) {s : Finset ℕ} (hs : s ⊆ rows X) :
    (∑ a ∈ s, V X a * (H X a : ℝ)) =
      ∑ q ∈ Icc 1 (Q X), ∑ a ∈ s with a ≤ N X / q, V X a := by
  calc
    _ = ∑ a ∈ s, ∑ q ∈ Icc 1 (Q X), if q ≤ H X a then V X a else 0 := by
      refine sum_congr rfl fun a ha => ?_
      have hf : (Icc 1 (Q X)).filter (fun q => q ≤ H X a) = Icc 1 (H X a) := by
        ext q
        simp only [mem_filter, mem_Icc]
        have := H_le_Q hX (hs ha)
        omega
      rw [← sum_filter, hf]
      simp [Nat.card_Icc,mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [sum_filter]
      refine sum_congr rfl fun a ha => ?_
      have ha' : 0 < a := (mem_Icc.mp (mem_filter.mp (hs ha)).1).1
      have hq' : 0 < q := (mem_Icc.mp hq).1
      simp only [H, Nat.le_div_iff_mul_le ha', Nat.le_div_iff_mul_le hq', mul_comm q a]

lemma mass_bound {X A B : ℝ} (hX : 1 ≤ X) {s : Finset ℕ} (hs : s ⊆ rows X)
    (hA : 0 ≤ A)
    (h : ∀ t : ℕ, (∑ a ∈ s with a ≤ t, V X a) ≤ (t : ℝ) * A + B) :
    (∑ a ∈ s, V X a * (H X a : ℝ)) / X ≤
      (1 + Real.log X / 1000) * A + B * (Q X : ℝ) / X := by
  have hx : 0 < X := by linarith
  rw [H_expand hX hs]
  calc
    _ ≤ (∑ q ∈ Icc 1 (Q X), (X * A * (q : ℝ)⁻¹ + B)) / X := by
      apply div_le_div_of_nonneg_right _ hx.le
      refine sum_le_sum fun q _ => (h (N X/q)).trans (add_le_add ?_ le_rfl)
      have he : (↑(N X/q) : ℝ) ≤ X / q :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (N_le hx.le) (by positivity))
      refine (mul_le_mul_of_nonneg_right he hA).trans_eq ?_
      rw [div_eq_mul_inv,mul_right_comm]
    _ = harms (Q X) * A + B * (Q X : ℝ) / X := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, harms, add_div]
      congr 1
      · field_simp
      · ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (harms_Q hX) hA) le_rfl

lemma rows_cut {X : ℝ} (t : ℕ) :
    (∑ a ∈ rows X with a ≤ t, V X a) ≤ (t : ℝ) * (G X)⁻¹ + (Z X : ℝ)^2 := by
  rw [← div_eq_mul_inv]
  refine le_trans ?_ (selberg_quad_sum X t)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => V_nonneg X a)
  intro a ha
  obtain ⟨ha,ht⟩ := mem_filter.mp ha
  exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,ht⟩

def err (X : ℝ) := X ^ (-(9/10 : ℝ))
lemma err_zero : Tendsto err atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num : 0 < (9/10 : ℝ))

lemma error_bound {X : ℝ} (hX : 1 ≤ X) :
    X ^ (1/100 : ℝ) * (Z X : ℝ)^2 * (Q X : ℝ) / X ≤ err X := by
  have hx : 0 < X := by linarith
  have hz : (Z X : ℝ) ≤ X ^ (1/50 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hq : (Q X : ℝ) ≤ X ^ (1/1000 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx.le _)
  calc
    _ ≤ X ^ (1/100 : ℝ) * (X ^ (1/50 : ℝ))^2 * X ^ (1/1000 : ℝ) / X := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        ← Real.rpow_sub_one hx.ne']
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)

lemma error_small {X : ℝ} (hX : 1 ≤ X) :
    (Z X : ℝ)^2 * (Q X : ℝ) / X ≤ err X := by
  refine le_trans ?_ (error_bound hX)
  have hx : 0 < X := by linarith
  have h := Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 1/100)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (sq_nonneg _) h) (by positivity)) hx.le

theorem row_mass_limsup : ∀ ε > (0 : ℝ), ∀ᶠ X : ℝ in Filter.atTop,
    (∑ a ∈ rows X, V X a * (H X a : ℝ)) / X ≤ 1 / 20 + ε := by
  intro ε hε
  have he : Tendsto (fun X => (G X)⁻¹ + err X) atTop (𝓝 0) := by
    simpa only [zero_add, Pi.inv_apply] using G_tendsto.inv_tendsto_atTop.add err_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ), he.eventually (gt_mem_nhds hε)] with X hX ht
  have hg := G_pos X (Z_ge_one hX)
  have hu := mass_bound hX (Subset.refl (rows X)) (inv_nonneg.mpr hg.le) (rows_cut (X := X))
  have hv : Real.log X / 1000 * (G X)⁻¹ ≤ 1 / 20 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hg]
    linarith [G_log hX]
  change (G X)⁻¹ + err X < ε at ht
  rw [add_mul,one_mul] at hu
  linarith [error_small hX]

lemma row_count_bound {X : ℝ} (hX : 1 ≤ X) :
    (∑ a ∈ rows X, V X a) / X ≤ (G X)⁻¹ + err X := by
  have hx : 0 < X := by linarith
  have hg := G_pos X (Z_ge_one hX)
  have hq : 1 ≤ Q X := Nat.floor_pos.mpr (Real.one_le_rpow hX (by norm_num))
  have hq' : (1 : ℝ) ≤ Q X := by exact_mod_cast hq
  have hs : rows X ⊆ Icc 1 (N X) := filter_subset _ _
  have hb := (sum_le_sum_of_subset_of_nonneg (f := V X) hs
    (fun a _ _ => V_nonneg X a)).trans (selberg_quad_sum X (N X))
  refine (div_le_div_of_nonneg_right hb hx.le).trans ?_
  rw [add_div]
  refine add_le_add ?_ (le_trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (sq_nonneg _) hq') hx.le) (error_small hX))
  rw [div_le_iff₀ hx, div_eq_mul_inv, mul_comm (G X)⁻¹]
  exact mul_le_mul_of_nonneg_right (N_le hx.le) (by positivity)

theorem row_count_tendsto_zero :
    Filter.Tendsto (fun X => (∑ a ∈ rows X, V X a) / X) Filter.atTop (nhds 0) := by
  have he : Tendsto (fun X => (G X)⁻¹ + err X) atTop (𝓝 0) := by
    simpa only [zero_add, Pi.inv_apply] using G_tendsto.inv_tendsto_atTop.add err_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    exact div_nonneg (sum_nonneg fun a _ => V_nonneg X a) hX
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact row_count_bound hX

theorem row_count_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (∑ a ∈ rows X, V X a) / X ≤ ε := by
  filter_upwards [row_count_tendsto_zero.eventually (gt_mem_nhds hε)] with X h
  exact le_of_lt h


def primesTo (y : ℕ) := (Icc 1 y).filter Nat.Prime

lemma mangoldt_floor (y : ℕ) :
    (∑ d ∈ Icc 1 y, ArithmeticFunction.vonMangoldt d * (↑(y/d) : ℝ)) ≤
      (y : ℝ) * Real.log y := by
  have he := divisor_swap y (fun d => ArithmeticFunction.vonMangoldt d) (fun _ => 1)
  simp only [sum_Icc_ones, mul_one, ArithmeticFunction.vonMangoldt_sum] at he
  rw [← he]
  calc
    _ ≤ ∑ _n ∈ Icc 1 y, Real.log y := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨a,b⟩ := mem_Icc.mp hn
      exact Real.log_le_log (Nat.cast_pos.mpr a) (Nat.cast_le.mpr b)
    _ = _ := by simp [Nat.card_Icc]

lemma prime_log_bound {y : ℕ} (hy : 0 < y) :
    (∑ p ∈ primesTo y, Real.log (2 * (p : ℝ)) / p) ≤ 4 * Real.log y := by
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  apply le_of_mul_le_mul_left _ hy'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primesTo y, 4 * (ArithmeticFunction.vonMangoldt p * (↑(y/p) : ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hi,hprime⟩ := mem_filter.mp hp
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hq : 1 ≤ y/p := Nat.div_pos b a
      have hq' : (1 : ℝ) ≤ ↑(y/p) := by exact_mod_cast hq
      have he := (neg_le_abs _).trans (floor_close y a)
      have hr : (y : ℝ)/p ≤ 2 * (↑(y/p) : ℝ) := by linarith
      have hl : Real.log (2 * (p : ℝ)) ≤ 2 * Real.log p := by
        rw [Real.log_mul (by norm_num) hp0.ne']
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
      calc
        _ = Real.log (2 * (p : ℝ)) * ((y : ℝ)/p) := by ring
        _ ≤ (2 * Real.log p) * (2 * (↑(y/p) : ℝ)) :=
          mul_le_mul hl hr (by positivity) (mul_nonneg (by norm_num)
            (Real.log_nonneg (by linarith)))
        _ = _ := by ring
    _ ≤ (y : ℝ) * (4 * Real.log y) := by
      rw [← mul_sum, mul_left_comm (y : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans ?_ (mangoldt_floor y)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun d _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

lemma bad_cover {X δ : ℝ} (t : ℕ) :
    (∑ a ∈ badRows X δ with a ≤ t, V X a) ≤
      ∑ p ∈ primesTo ⌊X ^ δ⌋₊, ∑ a ∈ Icc 1 t with p ∣ a, V X a := by
  classical
  let s := (badRows X δ).filter (fun a => a ≤ t)
  let P := primesTo ⌊X ^ δ⌋₊
  calc
    _ ≤ ∑ a ∈ s, ∑ p ∈ P, if p ∣ a then V X a else 0 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨p,hp,hd,hl⟩ := (mem_filter.mp (mem_filter.mp ha).1).2
      have hm : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor hl⟩,hp⟩
      have hnn : ∀ q ∈ P, 0 ≤ (if q ∣ a then V X a else 0) := by
        intro q _
        split
        · exact V_nonneg _ _
        · exact le_rfl
      simpa only [hd, ↓reduceIte] using single_le_sum hnn hm
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => V_nonneg _ _)
      intro a ha
      obtain ⟨hs,hd⟩ := mem_filter.mp ha
      obtain ⟨hb,ht⟩ := mem_filter.mp hs
      have hr := (mem_filter.mp hb).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hr).1).1,ht⟩,hd⟩

def badA (X δ : ℝ) := 4 * C_G * (δ * Real.log X) / G X ^ 2
def badB (X : ℝ) := X ^ (1/100 : ℝ) * (Z X : ℝ)^2

lemma bad_cut {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hδ' : δ < 1/100) (t : ℕ) :
    (∑ a ∈ badRows X δ with a ≤ t, V X a) ≤ (t : ℝ) * badA X δ + badB X := by
  let y := ⌊X ^ δ⌋₊
  have hx : 0 < X := by linarith
  have hy : 0 < y := Nat.floor_pos.mpr (Real.one_le_rpow hX hδ.le)
  have hy' : (y : ℝ) ≤ X ^ δ := Nat.floor_le (by positivity)
  have hyz : y ≤ Z X := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hy) hy'
  rw [Real.log_rpow hx] at hlog
  have hc := C_G_nonneg
  refine (bad_cover t).trans ?_
  calc
    _ ≤ ∑ p ∈ primesTo y,
        (((t : ℝ) * C_G / G X ^ 2) * (Real.log (2 * (p : ℝ)) / p) + (Z X : ℝ)^2) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      have hb := selberg_mult_prime X t p hp ((mem_Icc.mp hi).2.trans hyz)
      refine hb.trans (add_le_add ?_ le_rfl)
      calc
        _ ≤ ((t : ℝ) / p) * ((C_G * Real.log (2 * (p : ℝ))) / G X ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (G_diff_le X p hp.two_le) (sq_nonneg _)) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      refine add_le_add ?_ ?_
      · have hl := (prime_log_bound hy).trans (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 4))
        refine (mul_le_mul_of_nonneg_left hl
          (show 0 ≤ (t : ℝ) * C_G / G X ^ 2 by positivity)).trans_eq ?_
        unfold badA
        ring
      · have hcard : (primesTo y).card ≤ y := by
          simpa [Nat.card_Icc] using (card_le_card (show primesTo y ⊆ Icc 1 y from filter_subset _ _))
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans
          (hy'.trans (Real.rpow_le_rpow_of_exponent_le hX hδ'.le))) (sq_nonneg _)

lemma bad_main {X δ : ℝ} (hX : 1 ≤ X) (hl : 1 ≤ Real.log X) (hδ : 0 < δ) :
    (1 + Real.log X / 1000) * badA X δ ≤ 20000 * C_G * δ := by
  have hc := C_G_nonneg
  have hg := G_pos X (Z_ge_one hX)
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have he : Real.log X ≤ 50 * G X := by linarith [G_log hX]
  unfold badA
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < G X ^ 2)]
  calc
    _ ≤ (100 * G X) * (4 * C_G * (δ * (50 * G X))) := by
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hδ.le) (by positivity)
    _ = _ := by ring

theorem bad_rows_limsup : ∃ C_bad > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∀ᶠ X : ℝ in Filter.atTop,
      (∑ a ∈ badRows X δ, V X a * (H X a : ℝ)) / X ≤ C_bad * δ := by
  classical
  have hc := C_G_nonneg
  refine ⟨20000 * C_G + 1, by positivity, ?_⟩
  intro δ hδ hδ'
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_atTop.1 Real.tendsto_log_atTop) 1, err_zero.eventually (gt_mem_nhds hδ)]
    with X hX hl herr
  have hs : badRows X δ ⊆ rows X := filter_subset _ _
  have hlog := Real.log_nonneg hX
  have ha : 0 ≤ badA X δ := by unfold badA; positivity
  have h := mass_bound hX hs ha (bad_cut hX hδ hδ')
  have he : badB X * (Q X : ℝ) / X ≤ err X := error_bound hX
  change err X < δ at herr
  linarith [bad_main hX hl hδ]


lemma list_filter_sub {l r : List ℕ} (hs : l.Sublist r) (P : ℕ → Bool)
    (h : ∀ p ∈ l, P p = true) : l.Sublist (r.filter P) := by
  induction hs with
  | slnil => exact .slnil
  | cons p _ ih =>
    cases he : P p with
    | false => simpa [he] using ih h
    | true => simpa [he] using (ih h).cons p
  | cons_cons p _ ih =>
    have hp := h p (by simp)
    have hh := ih (fun a ha => h a (by simp [ha]))
    simpa [hp] using hh.cons_cons p

def largeFactors (y : ℝ) (n : ℕ) : List ℕ :=
  n.primeFactorsList.filter (fun p : ℕ => decide (y < (p : ℝ)))

lemma list_lower {y : ℝ} (hy : 0 ≤ y) (l : List ℕ)
    (h : ∀ p ∈ l, y < (p : ℝ)) : y ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
    exact mul_le_mul (h p (by simp)).le (ih (fun a ha => h a (by simp [ha])))
      (by positivity) (by positivity)

lemma largeFactors_bound {X δ : ℝ} (hX : 1 < X) (hδ : 0 < δ)
    {n : ℕ} (hn : n ∈ Icc 1 (N X)) :
    (largeFactors (X ^ δ) n).length ≤ ⌈1 / δ⌉₊ := by
  let l := largeFactors (X ^ δ) n
  have hs : l.Sublist n.primeFactorsList := List.filter_sublist
  have hx : 0 < X := by linarith
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  have hdiv := hs.prod_dvd_prod
  rw [Nat.prod_primeFactorsList (show n ≠ 0 by omega)] at hdiv
  have hl : (l.prod : ℝ) ≤ X :=
    (Nat.cast_le.mpr ((Nat.le_of_dvd ha hdiv).trans hb)).trans (N_le hx.le)
  have he := (list_lower (show 0 ≤ X ^ δ by positivity) l
    (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)).trans hl
  rw [← Real.rpow_mul_natCast hx.le] at he
  have he' : δ * (l.length : ℝ) ≤ 1 := (Real.rpow_le_rpow_left_iff hX).mp
    (by rw [Real.rpow_one]; exact he)
  have he'' : (l.length : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by rwa [mul_comm])
  exact Nat.cast_le.mp (he''.trans (Nat.le_ceil (1 / δ)))

def listProducts (l : List ℕ) : Finset ℕ := (l.sublists.map List.prod).toFinset

lemma products_card (l : List ℕ) : (listProducts l).card ≤ 2 ^ l.length := by
  unfold listProducts
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, List.length_sublists]

lemma supported_card {X δ : ℝ} (hX : 1 < X) (hδ : 0 < δ)
    {n : ℕ} (hn : n ∈ Icc 1 (N X)) (s : Finset ℕ)
    (hs : ∀ a ∈ s, a ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ a → X ^ δ < (p : ℝ)) :
    s.card ≤ 2 ^ ⌈1 / δ⌉₊ := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  let l := largeFactors (X ^ δ) n
  have hsub : s ⊆ listProducts l := by
    intro a ha
    obtain ⟨hd,hh⟩ := hs a ha
    have ha0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)
    have hlist : a.primeFactorsList.Sublist l := by
      refine list_filter_sub (Nat.primeFactorsList_sublist_of_dvd hd hn0) _ ?_
      intro p hp
      exact decide_eq_true (hh p (Nat.prime_of_mem_primeFactorsList hp)
        (Nat.dvd_of_mem_primeFactorsList hp))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a.primeFactorsList,
      List.mem_sublists.mpr hlist, Nat.prod_primeFactorsList ha0.ne'⟩)
  exact (card_le_card hsub).trans ((products_card l).trans
    (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (largeFactors_bound hX hδ hn)))

lemma good_V {X δ : ℝ} (hX : 1 < X) (hδ : 0 < δ)
    {a : ℕ} (ha : a ∈ goodRows X δ) : V X a ≤ ((2 : ℝ) ^ ⌈1 / δ⌉₊)^2 := by
  classical
  obtain ⟨hr,hh⟩ := mem_filter.mp ha
  have hi := (mem_filter.mp hr).1
  let s := (Icc 1 (Z X)).filter (fun d => d ∣ a)
  have hcard := supported_card hX hδ hi s (by
    intro d hd
    have hdiv := (mem_filter.mp hd).2
    exact ⟨hdiv,fun p hp hpd => hh p hp (hpd.trans hdiv)⟩)
  unfold V
  rw [← sum_filter, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  calc
    _ ≤ ∑ d ∈ s, |lamS X d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ s, (1 : ℝ) := sum_le_sum fun d _ => abs_lamS_le_one X d
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard

theorem good_load_bound (δ : ℝ) (hδ : 0 < δ) (X : ℝ) (hX : 1 < X) (n : ℕ)
    (hn : n ∈ Finset.Icc 1 (N X)) :
    (∑ a ∈ goodRows X δ, if a ∣ n then V X a else 0) ≤ (8 : ℝ) ^ (⌈1 / δ⌉₊ + 1) := by
  classical
  let s := (goodRows X δ).filter (fun a => a ∣ n)
  let k := ⌈1 / δ⌉₊
  have hcard : s.card ≤ 2 ^ k := supported_card hX hδ hn s (by
    intro a ha
    obtain ⟨h,hd⟩ := mem_filter.mp ha
    exact ⟨hd,(mem_filter.mp h).2⟩)
  rw [← sum_filter]
  calc
    _ ≤ ∑ _a ∈ s, ((2 : ℝ)^k)^2 :=
      sum_le_sum fun a ha => good_V hX hδ (mem_filter.mp ha).1
    _ ≤ (2 : ℝ)^k * ((2 : ℝ)^k)^2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = (8 : ℝ)^k := by
      rw [sq, ← mul_pow, ← mul_pow]
      norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)

end SelbergWeight06

end

open Finset Filter
open scoped BigOperators Topology Classical
noncomputable section

namespace BandA120_06
open ShiftAffine

def N (X : ℝ) : ℕ := ⌊X⌋₊ - 1

def inPrimeBand (X : ℝ) (m : ℕ) : Prop :=
  ∃ p ∈ m.divisors, p.Prime ∧ X < (p : ℝ)^2 ∧ (p : ℝ)^1000 ≤ X^501

def A (X : ℝ) (n : ℕ) : ℝ :=
  if inPrimeBand X (n - 1) ∧ inPrimeBand X (n + 1) then 1 else 0

def rows (X : ℝ) : Finset ℕ :=
  (Icc 1 (N X)).filter (fun a : ℕ => X^999 < (a : ℝ)^1000)

def θ : ℝ := Real.log (501 / 500 : ℝ)

lemma A_01 (X : ℝ) (n : ℕ) : A X n = 0 ∨ A X n = 1 := by
  unfold A
  split <;> simp

lemma theta_bounds : 0 ≤ θ ∧ θ ≤ 1 := by
  unfold θ
  exact ⟨Real.log_nonneg (by norm_num),
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 501/500)).trans (by norm_num)⟩

def bandObs (X : ℝ) : Observation where
  test u _ := if inPrimeBand X u then 1 else 0
  bound u _ _ := by split <;> simp

def oneObs : Observation where
  test _ _ := 1
  bound _ _ _ := by simp

lemma band_rough_iff (X : ℝ) {m : ℕ} (hm : 0 < m) :
    inPrimeBand X (rough (Real.sqrt X) m) ↔ inPrimeBand X m := by
  let y := Real.sqrt X
  have hr := (parts_pos y hm).2
  constructor
  · rintro ⟨p,hp,hpr,hlo,hhi⟩
    have hdiv : rough y m ∣ m :=
      ⟨smooth y m, by rw [mul_comm, parts_mul y hm]⟩
    exact ⟨p, Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.mem_divisors.mp hp).1 hdiv,hm.ne'⟩,hpr,hlo,hhi⟩
  · rintro ⟨p,hp,hpr,hlo,hhi⟩
    have hgt : y < (p:ℝ) := by
      exact (Real.sqrt_lt' (by exact_mod_cast hpr.pos)).mpr hlo
    have he := (Nat.factorization_le_iff_dvd hpr.ne_zero hm.ne').mpr
      (Nat.mem_divisors.mp hp).1
    refine ⟨p, Nat.mem_divisors.mpr ⟨?_,hr.ne'⟩, hpr,hlo,hhi⟩
    apply (Nat.factorization_le_iff_dvd hpr.ne_zero hr.ne').mp
    intro q
    rw [factor_rough]
    by_cases hq : q = p
    · subst q
      simp only [not_le.mpr hgt, ↓reduceIte]
      exact he p
    · simp [hpr.factorization, hq, Ne.symm hq]

lemma band_value (X : ℝ) {m : ℕ} (hm : 0 < m) :
    (bandObs X).value (Real.sqrt X) m =
      if inPrimeBand X m then (1:ℂ) else 0 := by
  simp [Observation.value, positivePart, bandObs, hm.ne', band_rough_iff X hm]

lemma one_value (z : ℝ) {m : ℕ} (hm : 0 < m) : oneObs.value z m = 1 := by
  simp [Observation.value, positivePart, oneObs, hm.ne']

lemma value_bound (P : Observation) (z : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖P.value z m‖ ≤ 1 := by
  have hr := (parts_pos z hm).2
  simp only [Observation.value, positivePart, hm.ne', ↓reduceIte]
  exact P.bound _ hr _

/-- Exact count, including the empty interval. -/
lemma multiples (H d : ℕ) (hd : 0 < d) (c : ℝ) :
    (∑ q ∈ Icc 1 H, if d ∣ q then c else 0) = ↑(H / d) * c := by
  rw [← Finset.sum_filter]
  have hh : (∑ _q ∈ Icc 1 (H/d), c) = ↑(H / d) * c := by
    simp [Nat.card_Icc]
  rw [← hh]
  symm
  refine Finset.sum_bij (fun q _ => d*q) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hq₁, by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hq₂⟩, dvd_mul_right d q⟩
  · intro q _ r _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hn',q,rfl⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn'
    refine ⟨q,mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr ?_⟩,rfl⟩
    · by_contra! h
      have hz : q = 0 := by omega
      simp [hz] at hl
    · rwa [mul_comm]
  · intro q hq
    rfl

def topBand (X : ℝ) : ℝ := X ^ (501/1000:ℝ)
def upPrimes (x : ℝ) := (range (⌊x⌋₊ + 1)).filter Nat.Prime
def bandSet (X : ℝ) := upPrimes (topBand X) \ upPrimes (Real.sqrt X)
def recip (x : ℝ) := ∑ p ∈ upPrimes x, (1:ℝ) / p
def bandSum (X : ℝ) := ∑ p ∈ bandSet X, (1:ℝ) / p

lemma mem_up {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ upPrimes x ↔ (p:ℝ) ≤ x ∧ p.Prime := by
  simp only [upPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hx]

lemma top_pow {X : ℝ} (hx : 0 ≤ X) : topBand X ^ 1000 = X ^ 501 := by
  unfold topBand
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma mem_band {X : ℝ} (hx : 0 ≤ X) (p : ℕ) :
    p ∈ bandSet X ↔ p.Prime ∧ X < (p:ℝ)^2 ∧ (p:ℝ)^1000 ≤ X^501 := by
  have hu : 0 ≤ topBand X := Real.rpow_nonneg hx _
  have hb : (p:ℝ) ≤ topBand X ↔ (p:ℝ)^1000 ≤ X^501 := by
    rw [← top_pow hx]
    exact (pow_le_pow_iff_left₀ (by positivity) hu (by norm_num : (1000:ℕ) ≠ 0)).symm
  simp only [bandSet, Finset.mem_sdiff, mem_up hu, mem_up (Real.sqrt_nonneg _), hb]
  by_cases h : p.Prime
  · rw [← Real.sqrt_lt' (show (0:ℝ) < p by exact_mod_cast h.pos)]
    simp [h, and_comm]
  · simp [h]

lemma unique_prime {X : ℝ} (hx : 0 ≤ X) {m p q : ℕ} (hm : 0 < m) (hu : (m:ℝ) ≤ X)
    (hp : p ∈ bandSet X) (hq : q ∈ bandSet X) (hd : p ∣ m) (he : q ∣ m) : p = q := by
  obtain ⟨hpp,hp',_⟩ := (mem_band hx p).mp hp
  obtain ⟨hqq,hq',_⟩ := (mem_band hx q).mp hq
  by_contra hn
  have hc := (Nat.coprime_primes hpp hqq).mpr hn
  have hm' := Nat.le_of_dvd hm (hc.mul_dvd_of_dvd_of_dvd hd he)
  have hle : (p:ℝ) * q ≤ X := le_trans (by exact_mod_cast hm') hu
  rcases le_total (p:ℝ) (q:ℝ) with h|h
  · have hsq : (p:ℝ)^2 ≤ (p:ℝ) * q := by
      rw [sq]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg p)
    linarith
  · have hsq : (q:ℝ)^2 ≤ (p:ℝ) * q := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg q)
    linarith

lemma expand_band {X : ℝ} (hx : 0 ≤ X) {m : ℕ} (hm : 0 < m) (hu : (m:ℝ) ≤ X) :
    (if inPrimeBand X m then (1:ℝ) else 0) =
      ∑ p ∈ bandSet X, if p ∣ m then (1:ℝ) else 0 := by
  split_ifs with h
  · obtain ⟨p,hp,hq⟩ := h
    have hp' := (mem_band hx p).mpr hq
    have hd := (Nat.mem_divisors.mp hp).1
    rw [Finset.sum_eq_single_of_mem p hp']
    · simp only [hd, ↓reduceIte]
    · intro q hq' hne
      have hn : ¬ q ∣ m := fun he => hne (unique_prime hx hm hu hq' hp' he hd)
      simp only [hn, ↓reduceIte]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hn : ¬ p ∣ m := fun hd => h
      ⟨p, Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩, (mem_band hx p).mp hp⟩
    simp only [hn, ↓reduceIte]

lemma exact_count {X Y : ℝ} (hy : 0 ≤ Y) (hyx : Y ≤ X) :
    (∑ m ∈ Icc 1 ⌊Y⌋₊, if inPrimeBand X m then (1:ℝ) else 0) =
      ∑ p ∈ bandSet X, (⌊Y / (p:ℝ)⌋₊ : ℝ) := by
  have hx := hy.trans hyx
  calc
    _ = ∑ m ∈ Icc 1 ⌊Y⌋₊, ∑ p ∈ bandSet X, if p ∣ m then (1:ℝ) else 0 := by
      refine sum_congr rfl fun m hm => expand_band hx (mem_Icc.mp hm).1 ?_
      exact ((Nat.le_floor_iff hy).mp (mem_Icc.mp hm).2).trans hyx
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [multiples _ _ ((mem_band hx p).mp hp).1.pos, mul_one, Nat.floor_div_natCast]


lemma band_card {X : ℝ} (hx : 0 ≤ X) : ((bandSet X).card : ℝ) ≤ topBand X := by
  have hu : 0 ≤ topBand X := Real.rpow_nonneg hx _
  have sub : bandSet X ⊆ Icc 1 ⌊topBand X⌋₊ := by
    intro p hp
    have hp' := (mem_up hu p).mp (mem_sdiff.mp hp).1
    exact mem_Icc.mpr ⟨hp'.2.pos,(Nat.le_floor_iff hu).mpr hp'.1⟩
  have hc : (bandSet X).card ≤ ⌊topBand X⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card sub
  exact (Nat.le_floor_iff hu).mp hc

lemma bandSum_sub {X : ℝ} (hx : 1 ≤ X) :
    bandSum X = recip (topBand X) - recip (Real.sqrt X) := by
  have h : Real.sqrt X ≤ topBand X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/2:ℝ) ≤ 501/1000)
  have sub : upPrimes (Real.sqrt X) ⊆ upPrimes (topBand X) := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := (mem_up (Real.sqrt_nonneg X) _).mp hp
    exact (mem_up ((Real.sqrt_nonneg X).trans h) _).mpr ⟨hp₁.trans h,hp₂⟩
  exact Finset.sum_sdiff_eq_sub sub

lemma log_diff {X : ℝ} (hx : 1 < X) :
    Real.log (Real.log (topBand X)) - Real.log (Real.log (Real.sqrt X)) = θ := by
  have hp : 0 < X := by linarith
  have hl := Real.log_pos hx
  rw [topBand, Real.sqrt_eq_rpow, Real.log_rpow hp, Real.log_rpow hp,
    ← Real.log_div (by positivity) (by positivity)]
  unfold θ
  congr 1
  field_simp
  <;> ring

theorem bandSum_limit : Tendsto bandSum atTop (𝓝 θ) := by
  obtain ⟨M,C,hC,h⟩ := SmoothTriplesMertens.mertens_reciprocal_sum
  have h₁ : Tendsto topBand atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0:ℝ) < 501/1000)
  have h₂ : Tendsto Real.sqrt atTop atTop := by
    simpa only [← Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2))
  have hlim : Tendsto (fun X => C / Real.log (topBand X) + C / Real.log (Real.sqrt X))
      atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_def] using
      (((Real.tendsto_log_atTop.comp h₁).const_div_atTop C).add
       ((Real.tendsto_log_atTop.comp h₂).const_div_atTop C))
  apply TripleDensity.transfer (g := fun _ => θ) tendsto_const_nhds hlim
  filter_upwards [eventually_gt_atTop (1:ℝ), h₁.eventually (eventually_ge_atTop 2),
    h₂.eventually (eventually_ge_atTop 2)] with X hx hu hl
  have hi (x : ℝ) (he : 2 ≤ x) :
      |recip x - (Real.log (Real.log x) + M)| ≤ C / Real.log x := h x he
  rw [bandSum_sub hx.le, ← log_diff hx,
    show recip (topBand X) - recip (Real.sqrt X) -
       (Real.log (Real.log (topBand X)) - Real.log (Real.log (Real.sqrt X))) =
      (recip (topBand X) - (Real.log (Real.log (topBand X)) + M)) -
      (recip (Real.sqrt X) - (Real.log (Real.log (Real.sqrt X)) + M)) by ring]
  exact (abs_sub _ _).trans (add_le_add (hi _ hu) (hi _ hl))

lemma mean_formula (P : Observation) (hP : ∀ d b, P.test d b = P.test d false)
    (Y z : ℝ) (_hy : 0 < Y) :
    P.mean Y z = (∑ m ∈ Icc 1 ⌊Y⌋₊, P.value z m) / (Y:ℂ) := by
  rw [Observation.mean, TripleDensity.initial]
  have hsum : (∑ n ∈ Ioc 0 ⌊Y⌋₊, ∑ b : Bool, P.test (rough z n) b) =
      ((2 : ℕ) : ℂ) * ∑ n ∈ Ioc 0 ⌊Y⌋₊, P.value z n := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
    rw [Fintype.sum_bool, Observation.value, positivePart, if_neg hn0,
      hP (rough z n) true, hP (rough z n) (signBit n)]
    push_cast
    ring
  rw [hsum, mul_div_mul_left _ _ (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)]

def bandAverage (X Y : ℝ) : ℝ :=
  (∑ p ∈ bandSet X, (⌊Y / (p:ℝ)⌋₊ : ℝ)) / Y

lemma mean_eq {X Y : ℝ} (hy : 0 < Y) (hyx : Y ≤ X) :
    (bandObs X).mean Y (Real.sqrt X) = (bandAverage X Y : ℂ) := by
  rw [mean_formula _ (fun _ _ => rfl) _ _ hy, bandAverage, ← exact_count hy.le hyx,
    Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [band_value X (mem_Icc.mp hm).1]
  split <;> simp

lemma mean_one {Y : ℝ} (hy : 0 < Y) (z : ℝ) :
    oneObs.mean Y z = ((↑⌊Y⌋₊ / Y : ℝ) : ℂ) := by
  rw [mean_formula _ (fun _ _ => rfl) _ _ hy]
  have h : (∑ m ∈ Icc 1 ⌊Y⌋₊, oneObs.value z m) = ∑ _m ∈ Icc 1 ⌊Y⌋₊, (1:ℂ) :=
    sum_congr rfl fun m hm => one_value z (mem_Icc.mp hm).1
  rw [h]
  simp [Nat.card_Icc]

lemma average_error {X Y : ℝ} (hy : 0 < Y) (hyx : Y ≤ X) :
    |bandAverage X Y - bandSum X| ≤ topBand X / Y := by
  rw [bandAverage, div_sub' hy.ne', abs_div, abs_of_pos hy]
  apply (div_le_div_iff_of_pos_right hy).mpr
  unfold bandSum
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ bandSet X, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have h₁ := Nat.floor_le (show 0 ≤ Y / (p:ℝ) by positivity)
      have h₂ := Nat.lt_floor_add_one (Y / (p:ℝ))
      rw [mul_one_div, abs_le]
      constructor <;> linarith
    _ = ((bandSet X).card:ℝ) := by simp
    _ ≤ _ := band_card (hy.le.trans hyx)

lemma power_ratio {a : ℝ} (ha : a < 1) :
    Tendsto (fun X : ℝ => X^a / X) atTop (𝓝 0) := by
  apply (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  rw [neg_sub, Real.rpow_sub hx, Real.rpow_one]

lemma uniform_band {η : ℝ} (hη : 0 < η) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, η*X ≤ Y → Y ≤ X →
      ‖(bandObs X).mean Y (Real.sqrt X) - (θ:ℂ)‖ ≤ ε := by
  have ht : Tendsto (fun X => topBand X / X) atTop (𝓝 0) :=
    power_ratio (by norm_num : (501/1000:ℝ) < 1)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ht.eventually (gt_mem_nhds (show 0 < ε/2*η by positivity)),
    (Metric.tendsto_nhds.mp bandSum_limit) (ε/2) (by positivity)] with X hx h₁ h₂
  intro Y hY hYX
  have hy := lt_of_lt_of_le (mul_pos hη hx) hY
  rw [mean_eq hy hYX, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [Real.dist_eq] at h₂
  have h₃ : topBand X / Y ≤ ε/2 := by
    rw [div_le_iff₀ hy]
    exact ((div_lt_iff₀ hx).mp h₁).le.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hY (by positivity))
  exact (show |bandAverage X Y - θ| ≤ |bandAverage X Y - bandSum X| + |bandSum X - θ| by
    simpa only [Real.dist_eq] using dist_triangle (bandAverage X Y) (bandSum X) θ).trans
    ((add_le_add ((average_error hy hYX).trans h₃) h₂.le).trans (by linarith))

theorem band_marginal {η : ℝ} (hη : 0 < η) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, η*X ≤ Y → Y ≤ X →
      ‖(bandObs X).mean Y (X^(1/2:ℝ)) - (Real.log (501/500:ℝ) : ℂ)‖ ≤ ε := by
  simpa only [← Real.sqrt_eq_rpow, θ] using uniform_band hη he

lemma uniform_one {η : ℝ} (hη : 0 < η) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, η*X ≤ Y → ∀ z : ℝ,
      ‖oneObs.mean Y z - 1‖ ≤ ε := by
  have ht : Tendsto (fun X : ℝ => η*X) atTop atTop := tendsto_id.const_mul_atTop hη
  filter_upwards [ht.eventually (eventually_gt_atTop (1/ε))] with X hx
  intro Y hY z
  have hl := hx.trans_le hY
  have hy : 0 < Y := by exact lt_trans (by positivity : 0 < 1/ε) hl
  have hh := (div_lt_iff₀ he).mp hl
  rw [mean_one hy, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, div_sub' hy.ne', abs_div, abs_of_pos hy, div_le_iff₀ hy, abs_le]
  have hf := Nat.floor_le hy.le
  have hg := Nat.lt_floor_add_one Y
  constructor <;> nlinarith

lemma square_close {p q : ℂ} {r : ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (he : ‖p - q‖ ≤ r) : ‖p^2 - q^2‖ ≤ 2*r := by
  rw [sq_sub_sq, norm_mul]
  have hsum : ‖p + q‖ ≤ 2 := by linarith [norm_add_le p q]
  exact mul_le_mul hsum he (norm_nonneg _) (by norm_num)

lemma norm_theta : ‖(θ:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg theta_bounds.1]
  exact theta_bounds.2

lemma norm_theta_sq : ‖((θ^2:ℝ):ℂ)‖ ≤ 1 := by
  rw [Complex.ofReal_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) norm_theta

lemma endpoints {η : ℝ} (hη : 0 < η) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, η*X ≤ Y → Y ≤ X →
      ‖((bandObs X).mean Y (Real.sqrt X))^2 -
        ((θ^2:ℝ):ℂ) * (oneObs.mean Y (Real.sqrt X))^2‖ ≤ ε := by
  have he' : 0 < ε/4 := by positivity
  filter_upwards [uniform_band hη he', uniform_one hη he'] with X hp hu
  intro Y hY hYX
  let z := Real.sqrt X
  have h₁ := square_close ((bandObs X).mean_bound (X := Y) (y := z)) norm_theta (hp Y hY hYX)
  have h₂ := square_close (oneObs.mean_bound (X := Y) (y := z)) (show ‖(1:ℂ)‖ ≤ 1 by simp) (hu Y hY z)
  rw [one_pow] at h₂
  have h₃ : ‖((θ^2:ℝ):ℂ) - ((θ^2:ℝ):ℂ) * (oneObs.mean Y z)^2‖ ≤ 2*(ε/4) := by
    rw [show ((θ^2:ℝ):ℂ) - ((θ^2:ℝ):ℂ) * (oneObs.mean Y z)^2 =
        ((θ^2:ℝ):ℂ) * (1 - (oneObs.mean Y z)^2) by ring, norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) norm_theta_sq).trans h₂
  have ht (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  refine (ht _ ((θ^2:ℝ):ℂ) _).trans ?_
  rw [← Complex.ofReal_pow] at h₁
  exact (add_le_add h₁ h₃).trans (by linarith)


-- Three-site estimate adapted from the supplied PrimitiveRowTransfer draft.
def threeSites (P M : Observation) (i : Fin 3) : Observation :=
  if i = 1 then M else P

def cuts (z t : ℝ) (i : Fin 3) : ℝ := if i = 1 then t else z

def tested (z t : ℝ) (P M : Observation) (w : ℕ → ℂ) (I : Finset ℕ) : ℂ :=
  joint TripleDensity.slopes TripleDensity.shifts
    (fun i => (threeSites P M i).value (cuts z t i)) w I

lemma means (P M : Observation) (X z t : ℝ) :
    (∏ i : Fin 3, (threeSites P M i).mean X (cuts z t i)) =
      M.mean X t * (P.mean X z)^2 := by
  rw [Fin.prod_univ_three]
  norm_num [threeSites, cuts]
  <;> ring

lemma combine {J K w m p u b : ℂ} {ε : ℝ}
    (hw : ‖w‖ ≤ 1) (hm : ‖m‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hp : ‖p^2 - b * u^2‖ ≤ ε)
    (hj : ‖J - w * (m * p^2)‖ ≤ ε) (hk : ‖K - w * (m * u^2)‖ ≤ ε) :
    ‖J - b*K‖ ≤ 3*ε := by
  have hw' : ‖w*m‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hw (norm_nonneg _) hm
  have h1 : ‖b*(K - w * (m * u^2))‖ ≤ ε := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hk
  have h2 : ‖(w*m)*(p^2-b*u^2)‖ ≤ ε := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans hp
  have h3 : J-b*K =
      ((J-w*(m*p^2)) - b*(K-w*(m*u^2))) + (w*m)*(p^2-b*u^2) := by ring
  rw [h3]
  calc
    _ ≤ ‖(J-w*(m*p^2)) - b*(K-w*(m*u^2))‖ + ‖(w*m)*(p^2-b*u^2)‖ :=
      norm_add_le _ _
    _ ≤ (ε+ε)+ε :=
      by exact add_le_add ((norm_sub_le _ _).trans (add_le_add hj h1)) h2
    _ = _ := by ring

theorem affineCancellation (d : ℕ) (hd : 0 < d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ X z t : ℝ, Y ≤ X → Y ≤ t → Real.exp ((Real.log X)^(1/2:ℝ)) ≤ z →
      z ≤ X → t ≤ X →
    ∀ (P U M : Observation) (b : ℂ), ‖b‖ ≤ 1 →
      ‖(P.mean X z)^2 - b * (U.mean X z)^2‖ ≤ ε →
    ∀ w : ℕ → ℂ, Weight d w → (∀ n, ‖w n‖ ≤ 1) →
    ∀ I : Finset ℕ, IntervalPoints X (2*X) I →
      ‖tested z t P M w I / (X:ℂ) -
        b * (tested z t U M w I / (X:ℂ))‖ ≤ 3*ε := by
  have law := ShiftAffine.separate_observations
    LFunction_ne_zero_of_half_lt_re TripleDensity.affine_forms hd
    (show (0:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num) he
  filter_upwards [law, eventually_ge_atTop (1:ℝ)] with Y hY hy
  intro X z t hX ht hz hzx htx P U M b hb hp w hw hn I hI
  have hpos : 0 < X := by linarith
  have hc : ∀ i : Fin 3, i ≠ 1 → Real.exp ((Real.log X)^(1/2:ℝ)) ≤ cuts z t i := by
    intro i hi
    simpa [cuts, hi] using hz
  have hu : ∀ i : Fin 3, cuts z t i ≤ X := by
    intro i
    unfold cuts
    split <;> assumption
  have hbase : Y ≤ cuts z t 1 := by simpa [cuts] using ht
  have hratio : ((2*X-X:ℝ):ℂ)/(X:ℂ) = 1 := by
    have hx : (X:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [show 2*X-X=X by ring, div_self hx]
  have hJ (D : Observation) :
      ‖tested z t D M w I/(X:ℂ) - cycle d w * (M.mean X t * (D.mean X z)^2)‖ ≤ ε := by
    have h := hY (1 : Fin 3) X hX (cuts z t) hbase hc hu (threeSites D M)
      w hw X (2*X) le_rfl (by linarith) le_rfl I hI
    rw [hratio, one_mul, means] at h
    exact h
  exact combine (cycle_norm hd hn) (M.mean_bound (X := X) (y := t)) hb hp (hJ P) (hJ U)


end BandA120_06

namespace FinalSieve06

/-- A one-dimensional count and its centered version on a fixed row. -/
def S (f : ℕ → ℝ) (H d : ℕ) :=
  ∑ q ∈ Icc 1 H, if d ∣ q then f q else 0

def E (f : ℕ → ℝ) (H d : ℕ) (b : ℝ) :=
  ∑ q ∈ Icc 1 H, if d ∣ q then f q - b else 0

lemma E_eq (f : ℕ → ℝ) (H d : ℕ) (hd : 0 < d) (b : ℝ) :
    E f H d b = S f H d - ↑(H / d) * b := by
  rw [← BandA120_06.multiples H d hd b, S, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  split <;> simp

lemma S_bounds {f : ℕ → ℝ} (hf : ∀ n, f n = 0 ∨ f n = 1) (H d : ℕ) :
    0 ≤ S f H d ∧ S f H d ≤ (H:ℝ) := by
  unfold S
  constructor
  · refine sum_nonneg fun q hq => ?_
    rcases hf q with h|h <;> simp [h] <;> split <;> norm_num
  · calc
      _ ≤ ∑ _q ∈ Icc 1 H, (1:ℝ) := by
        refine sum_le_sum fun q hq => ?_
        rcases hf q with h|h <;> simp [h] <;> split <;> norm_num
      _ = _ := by simp [Nat.card_Icc]

lemma floor_error (H d : ℕ) :
    |(↑(H / d) : ℝ) - (H:ℝ) / d| ≤ 1 := by
  have e : ⌊(H:ℝ) / d⌋₊ = H / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [← e, abs_le]
  have h₁ := Nat.floor_le (show 0 ≤ (H:ℝ)/d by positivity)
  have h₂ := Nat.lt_floor_add_one ((H:ℝ)/d)
  constructor <;> linarith

lemma row_estimate (f : ℕ → ℝ) (hf : ∀ n, f n = 0 ∨ f n = 1)
    (H d : ℕ) (hd : 0 < d) (b : ℝ) :
    |S f H d ^ 2 / (H:ℝ) - b^2 / (d:ℝ)^2 * H| ≤
      (1 + |b|) * (|E f H d b| + |b|) := by
  by_cases hz : H = 0
  · subst H
    simp only [Nat.cast_zero,div_zero,mul_zero,sub_zero,abs_zero]
    positivity
  have hH : (0:ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  let u := b * ((H:ℝ)/d)
  have hu : |u| ≤ |b| * H := by
    rw [show u = b * ((H:ℝ)/d) from rfl, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ H/d)]
    exact mul_le_mul_of_nonneg_left (div_le_self hH.le hd₁) (abs_nonneg _)
  have h₁ : |S f H d - u| ≤ |E f H d b| + |b| := by
    have eq : S f H d - u = E f H d b + b * ((↑(H / d):ℝ) - (H:ℝ)/d) := by
      rw [E_eq f H d hd]
      unfold u
      ring
    rw [eq]
    apply (abs_add_le _ _).trans
    apply add_le_add le_rfl
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (floor_error H d)
  obtain ⟨hs₀,hs₁⟩ := S_bounds hf H d
  have h₂ : |S f H d + u| ≤ (1+|b|)*H := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hs₀, add_mul, one_mul]
    exact add_le_add hs₁ hu
  have eq : S f H d ^ 2 / (H:ℝ) - b^2 / (d:ℝ)^2 * H =
      (S f H d ^ 2 - u^2) / H := by
    unfold u
    rw [div_sub' hH.ne']
    congr 1
    ring
  rw [eq, abs_div, abs_of_pos hH, div_le_iff₀ hH, sq_sub_sq, abs_mul]
  exact (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)).trans (by
    apply le_of_eq
    ring)

variable (rows : ℝ → Finset ℕ) (V A : ℝ → ℕ → ℝ) (H : ℝ → ℕ → ℕ) (b : ℝ)

def mass (X : ℝ) := (∑ a ∈ rows X, V X a * (H X a : ℝ)) / X

def rowFun (X : ℝ) (a q : ℕ) := A X (a*q)

def rowError (d : ℕ) (X : ℝ) :=
  (∑ a ∈ rows X, V X a * |E (rowFun A X a) (H X a) d b|) / X

def squareMass (d : ℕ) (X : ℝ) :=
  (∑ a ∈ rows X, V X a * S (rowFun A X a) (H X a) d ^ 2 / (H X a : ℝ)) / X

lemma square_estimate (hV : ∀ X a, 0 ≤ V X a) (hA : ∀ X n, A X n = 0 ∨ A X n = 1)
    {d : ℕ} (hd : 0 < d) {X : ℝ} (hx : 0 < X) :
    |squareMass rows V A H d X - b^2 / (d:ℝ)^2 * mass rows V H X| ≤
      (1+|b|) * (rowError rows V A H b d X + |b| * ((∑ a ∈ rows X, V X a) / X)) := by
  unfold squareMass mass rowError
  rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hx, ← mul_div_assoc,
    ← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hx]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun a ha => ?_
  have hr := row_estimate (rowFun A X a) (fun q => hA X (a*q)) (H X a) d hd b
  have hv := hV X a
  rw [mul_div_assoc, show b^2 / (d:ℝ)^2 * (V X a * (H X a:ℝ)) =
        V X a * (b^2 / (d:ℝ)^2 * H X a) by ring, ← mul_sub, abs_mul, abs_of_nonneg hv]
  exact (mul_le_mul_of_nonneg_left hr hv).trans (by apply le_of_eq; ring)

lemma square_limit (hV : ∀ X a, 0 ≤ V X a) (hA : ∀ X n, A X n = 0 ∨ A X n = 1)
    (hsmall : Tendsto (fun X => (∑ a ∈ rows X, V X a) / X) atTop (𝓝 0))
    (d : ℕ) (hd : 0 < d) (hE : Tendsto (rowError rows V A H b d) atTop (𝓝 0)) :
    Tendsto (fun X => squareMass rows V A H d X -
      b^2 / (d:ℝ)^2 * mass rows V H X) atTop (𝓝 0) := by
  have ht : Tendsto (fun X => (1+|b|) *
      (rowError rows V A H b d X + |b| * ((∑ a ∈ rows X, V X a) / X))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((hE.add (hsmall.const_mul |b|)).const_mul (1+|b|))
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq,sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun X => abs_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  exact square_estimate rows V A H b hV hA hd hx

/-- At a node of inclusion-exclusion, d is the product of primes selected so far.
The remaining primes Q must not divide both coordinates. -/
def admissible (Q : Finset Nat.Primes) (d q r : ℕ) : Prop :=
  d ∣ q ∧ d ∣ r ∧ ∀ p ∈ Q, ¬ ((p:ℕ) ∣ q ∧ (p:ℕ) ∣ r)

def pairs (Q : Finset Nat.Primes) (d : ℕ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 h, ∑ r ∈ Icc 1 h,
    if admissible Q d q r then f q * f r else 0

def primitive (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ q ∈ Icc 3 h, ∑ r ∈ (Icc 3 h).filter (fun r => r ≠ q ∧ Nat.Coprime q r),
    f q * f r

lemma pairs_empty (d : ℕ) (f : ℕ → ℝ) (h : ℕ) :
    pairs ∅ d f h = S f h d ^ 2 := by
  rw [pairs,S,pow_two,Finset.sum_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun r hr => ?_
  by_cases hdq : d ∣ q <;> by_cases hdr : d ∣ r <;> simp [admissible,hdq,hdr]

lemma dvd_both {d p : ℕ} (hc : d.Coprime p) (q : ℕ) :
    d*p ∣ q ↔ d ∣ q ∧ p ∣ q := by
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_right d p) h, dvd_trans (dvd_mul_left p d) h⟩
  · rintro ⟨hd,hp⟩
    exact hc.mul_dvd_of_dvd_of_dvd hd hp

lemma pairs_insert (Q : Finset Nat.Primes) (p : Nat.Primes) (d : ℕ)
    (hc : d.Coprime (p:ℕ)) (f : ℕ → ℝ) (h : ℕ) :
    pairs (insert p Q) d f h = pairs Q d f h - pairs Q (d * (p : ℕ)) f h := by
  unfold pairs
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hu : admissible (insert p Q) d q r ↔
      admissible Q d q r ∧ ¬ ((p : ℕ) ∣ q ∧ (p : ℕ) ∣ r) := by
    simp only [admissible, Finset.forall_mem_insert]
    tauto
  have hv : admissible Q (d * (p : ℕ)) q r ↔
      admissible Q d q r ∧ ((p : ℕ) ∣ q ∧ (p : ℕ) ∣ r) := by
    simp only [admissible, dvd_both hc]
    tauto
  simp only [hu,hv]
  by_cases ha : admissible Q d q r <;>
    by_cases hb : (p : ℕ) ∣ q ∧ (p : ℕ) ∣ r <;> simp [ha,hb]

lemma relax (Q : Finset Nat.Primes) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (h : ℕ) :
    primitive f h ≤ pairs Q 1 f h := by
  have hi : Icc 3 h ⊆ Icc 1 h := by
    intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    exact mem_Icc.mpr ⟨by omega, hu⟩
  let g (q r : ℕ) := if admissible Q 1 q r then f q * f r else 0
  have hg (q r : ℕ) : 0 ≤ g q r := by
    unfold g
    split
    · exact mul_nonneg (hf _) (hf _)
    · exact le_rfl
  unfold primitive pairs
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => ∑ r ∈ Icc 1 h, g q r)
    hi (fun q _ _ => sum_nonneg fun r _ => hg q r))
  refine sum_le_sum fun q hq => ?_
  let T := (Icc 3 h).filter (fun r => r ≠ q ∧ Nat.Coprime q r)
  have ht : T ⊆ Icc 1 h := (filter_subset _ _).trans hi
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := g q)
    ht (fun r _ _ => hg q r))
  apply le_of_eq
  refine sum_congr rfl fun r hr => ?_
  have hc := (mem_filter.mp hr).2.2
  have ha : admissible Q 1 q r := by
    refine ⟨one_dvd _,one_dvd _,?_⟩
    rintro p _ ⟨hp,hp'⟩
    have hv := Nat.dvd_gcd hp hp'
    rw [hc.gcd_eq_one] at hv
    exact p.property.ne_one (Nat.eq_one_of_dvd_one hv)
  simp only [g, ha, ↓reduceIte]


def euler (Q : Finset Nat.Primes) : ℝ :=
  ∏ p ∈ Q, (1 - ((((p : ℕ) : ℝ)^2)⁻¹))

lemma euler_pos (Q : Finset Nat.Primes) : 0 < euler Q := by
  apply Finset.prod_pos
  intro p hp
  have h₁ : (1:ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
  have h₂ : (1:ℝ) < ((p : ℕ):ℝ)^2 := by nlinarith
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h₂)

theorem euler_limit : Tendsto euler atTop (𝓝 (6/Real.pi^2)) := by
  have hZ : Tendsto (fun Q : Finset Nat.Primes =>
      ∏ p ∈ Q, (1 - ((p : ℕ):ℂ) ^ (-(2:ℂ)))⁻¹) atTop
      (𝓝 ((Real.pi:ℂ)^2 / 6)) := by
    rw [← riemannZeta_two]
    exact riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hC : Tendsto (fun Q => (euler Q:ℂ)) atTop (𝓝 ((6/Real.pi^2:ℝ):ℂ)) := by
    have hi := hZ.inv₀ (by exact div_ne_zero (pow_ne_zero 2 hπ) (by norm_num))
    have ht : (((Real.pi:ℂ)^2) / 6)⁻¹ = ((6/Real.pi^2:ℝ):ℂ) := by
      rw [inv_div]
      push_cast
      <;> rfl
    rw [ht] at hi
    refine hi.congr' (Eventually.of_forall fun Q => ?_)
    dsimp only
    rw [Finset.prod_inv_distrib, inv_inv]
    unfold euler
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Complex.cpow_neg, Complex.cpow_ofNat, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hC

def sieved (Q : Finset Nat.Primes) (d : ℕ) (X : ℝ) :=
  (∑ a ∈ rows X, V X a * pairs Q d (rowFun A X a) (H X a) / (H X a : ℝ)) / X

def coefficient (Q : Finset Nat.Primes) (d : ℕ) := b^2 / (d:ℝ)^2 * euler Q

lemma sieved_insert (Q : Finset Nat.Primes) (p : Nat.Primes) (d : ℕ)
    (hc : d.Coprime (p : ℕ)) (X : ℝ) :
    sieved rows V A H (insert p Q) d X =
      sieved rows V A H Q d X - sieved rows V A H Q (d * (p : ℕ)) X := by
  unfold sieved
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [pairs_insert Q p d hc, mul_sub, sub_div]

lemma coefficient_insert (Q : Finset Nat.Primes) (p : Nat.Primes) (hp : p ∉ Q) (d : ℕ) :
    coefficient b (insert p Q) d = coefficient b Q d - coefficient b Q (d * (p : ℕ)) := by
  unfold coefficient euler
  rw [prod_insert hp, Nat.cast_mul, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The subtraction is performed before applying any one-sided mass estimate. -/
theorem finite_sieve_limit
    (hV : ∀ X a, 0 ≤ V X a) (hA : ∀ X n, A X n = 0 ∨ A X n = 1)
    (hsmall : Tendsto (fun X => (∑ a ∈ rows X, V X a) / X) atTop (𝓝 0))
    (hE : ∀ d : ℕ, 0 < d → Tendsto (rowError rows V A H b d) atTop (𝓝 0))
    (Q : Finset Nat.Primes) (d : ℕ) (hd : 0 < d)
    (hc : ∀ p ∈ Q, d.Coprime (p : ℕ)) :
    Tendsto (fun X => sieved rows V A H Q d X -
      coefficient b Q d * mass rows V H X) atTop (𝓝 0) := by
  induction Q using Finset.induction_on generalizing d with
  | empty =>
      simpa only [sieved, pairs_empty, squareMass, coefficient, euler, prod_empty, mul_one] using
        square_limit rows V A H b hV hA hsmall d hd (hE d hd)
  | @insert p Q hp ih =>
      have hdp : d.Coprime (p : ℕ) := hc p (mem_insert_self p Q)
      have hcQ (q : Nat.Primes) (hq : q ∈ Q) : d.Coprime (q : ℕ) :=
        hc q (mem_insert_of_mem hq)
      have hcQ' (q : Nat.Primes) (hq : q ∈ Q) : (d * (p : ℕ)).Coprime (q : ℕ) := by
        have hn : (p : ℕ) ≠ (q : ℕ) := fun he => hp ((Subtype.ext he : p = q).symm ▸ hq)
        exact Nat.Coprime.mul_left (hcQ q hq) ((Nat.coprime_primes p.property q.property).mpr hn)
      have ht := (ih d hd hcQ).sub (ih (d * (p : ℕ)) (Nat.mul_pos hd p.property.pos) hcQ')
      rw [sub_zero] at ht
      refine ht.congr' (Eventually.of_forall fun X => ?_)
      dsimp only
      have hs := sieved_insert rows V A H Q p d hdp X
      have hc' := coefficient_insert b Q p hp d
      have hc'' : coefficient b (insert p Q) d * mass rows V H X =
          (coefficient b Q d - coefficient b Q (d * (p : ℕ))) * mass rows V H X :=
        congrArg (· * mass rows V H X) hc'
      linarith

def target (X : ℝ) :=
  (∑ a ∈ rows X, V X a * (1 / (H X a : ℝ)) *
    primitive (rowFun A X a) (H X a)) / X

lemma target_le (hV : ∀ X a, 0 ≤ V X a) (hA : ∀ X n, A X n = 0 ∨ A X n = 1)
    (Q : Finset Nat.Primes) {X : ℝ} (hx : 0 < X) :
    target rows V A H X ≤ sieved rows V A H Q 1 X := by
  unfold target sieved
  apply div_le_div_of_nonneg_right _ hx.le
  refine sum_le_sum fun a ha => ?_
  have hf (q : ℕ) : 0 ≤ rowFun A X a q := by
    unfold rowFun
    rcases hA X (a*q) with h|h <;> rw [h] <;> norm_num
  have hv := hV X a
  refine (mul_le_mul_of_nonneg_left (relax Q _ hf (H X a))
    (mul_nonneg hv (by positivity : (0:ℝ) ≤ 1 / (H X a : ℝ)))).trans ?_
  apply le_of_eq
  ring

theorem final_primitive_limsup
    (hV_nonneg : ∀ X a, 0 ≤ V X a)
    (hA_01 : ∀ X n, A X n = 0 ∨ A X n = 1)
    (hM_upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      (∑ a ∈ rows X, V X a * (H X a : ℝ)) / X ≤ 1 / 20 + ε)
    (hV_small : Tendsto (fun X => (∑ a ∈ rows X, V X a) / X) atTop (𝓝 0))
    (hEd : ∀ d : ℕ, 1 ≤ d → Tendsto (fun X =>
      (∑ a ∈ rows X, V X a * |∑ q ∈ Icc 1 (H X a),
        if d ∣ q then A X (a*q) - b else 0|) / X) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      (∑ a ∈ rows X, V X a * (1 / (H X a : ℝ)) *
        ∑ q ∈ Icc 3 (H X a),
          ∑ r ∈ (Icc 3 (H X a)).filter (fun r => r ≠ q ∧ Nat.Coprime q r),
            A X (a*q) * A X (a*r)) / X ≤
        b^2 * (1/20) * (6/Real.pi^2) + ε := by
  intro ε he
  have hlim := euler_limit.const_mul (b^2 * (1/20))
  obtain ⟨Q,hQ⟩ := (hlim.eventually (gt_mem_nhds (show
    b^2 * (1/20) * (6/Real.pi^2) < b^2 * (1/20) * (6/Real.pi^2) + ε/2 by linarith))).exists
  let c := coefficient b Q 1
  have hc : c = b^2 * euler Q := by simp [c, coefficient]
  have hc₀ : 0 ≤ c := by rw [hc]; exact mul_nonneg (sq_nonneg _) (euler_pos _).le
  have hmain : c * (1/20) < b^2 * (1/20) * (6/Real.pi^2) + ε/2 := by
    rw [hc,mul_right_comm]
    exact hQ
  let r := ε / (4*(c+1))
  have hr : 0 < r := by unfold r; positivity
  have hs : (c+1)*r = ε/4 := by
    unfold r
    have h : 0 < c+1 := by positivity
    field_simp
    <;> ring
  have ht : Tendsto (fun X => sieved rows V A H Q 1 X - c * mass rows V H X)
      atTop (𝓝 0) :=
    finite_sieve_limit rows V A H b hV_nonneg hA_01 hV_small hEd Q 1
      (by norm_num) (by intro p hp; exact Nat.coprime_one_left _)
  filter_upwards [eventually_gt_atTop (0:ℝ), hM_upper r hr,
    ht.eventually (gt_mem_nhds hr)] with X hx hm hu
  change mass rows V H X ≤ 1/20 + r at hm
  change sieved rows V A H Q 1 X - c * mass rows V H X < r at hu
  refine (target_le rows V A H hV_nonneg hA_01 Q hx).trans ?_
  linarith [mul_le_mul_of_nonneg_left hm hc₀]

/-- Same normalisation and diagonal convention as in the frozen statement. -/
lemma frozen_rewrite (X : ℝ) :
    X⁻¹ * (∑ a ∈ rows X, (V X a / (H X a:ℝ)) *
      ∑ q ∈ Icc 3 (H X a), ∑ r ∈ Icc 3 (H X a),
        if q ≠ r ∧ q.Coprime r then A X (a*q) * A X (a*r) else 0) =
      target rows V A H X := by
  rw [target, div_eq_inv_mul _ X]
  unfold primitive
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [mul_one_div]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  rw [Finset.sum_filter]
  refine sum_congr rfl fun r hr => ?_
  unfold rowFun
  by_cases he : q = r
  · subst r
    simp
  · simp [he, Ne.symm he]

end FinalSieve06


namespace BandA120_06
open ShiftAffine

def w_d (d n : ℕ) : ℂ := if d ∣ n then 1 else 0

lemma weight_d (d : ℕ) : Weight d (w_d d) := by
  have heq : w_d d = fun n => if n % d = 0 then 1 else 0 := by
    funext n; simp [w_d, Nat.dvd_iff_mod_eq_zero]
  rw [heq]
  exact residue_weight d 0

lemma w_bound (d n : ℕ) : ‖w_d d n‖ ≤ 1 := by
  unfold w_d
  split <;> simp

/-- The public forms have arguments k, k-1, k-2. Shift the residue as well. -/
def shifted (d k : ℕ) : ℂ := if k % d = 1 % d then 1 else 0

lemma shifted_weight (d : ℕ) : Weight d (shifted d) := residue_weight d (1 % d)

lemma shifted_bound (d k : ℕ) : ‖shifted d k‖ ≤ 1 := by
  unfold shifted
  split <;> simp

lemma shifted_eq (d : ℕ) {k : ℕ} (hk : 1 ≤ k) : shifted d k = w_d d (k-1) := by
  have h : k ≡ 1 [MOD d] ↔ d ∣ k-1 := by
    rw [Nat.ModEq.comm]
    exact Nat.modEq_iff_dvd' hk
  unfold shifted w_d
  change (if k ≡ 1 [MOD d] then (1:ℂ) else 0) = _
  simp only [h]

def summand (X t : ℝ) (M : Observation) (d n : ℕ) :=
  if d ∣ n then (M.value t n).re * (A X n - θ^2) else 0

lemma summand_bound (X t : ℝ) (M : Observation) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    |summand X t M d n| ≤ 1 := by
  have h₁ := (Complex.abs_re_le_norm _).trans (value_bound M t hn)
  have hθ := pow_le_one₀ (n := 2) theta_bounds.1 theta_bounds.2
  unfold summand
  split
  · rw [abs_mul]
    apply mul_le_one₀ h₁ (abs_nonneg _)
    rcases A_01 X n with h|h <;> rw [h, abs_le] <;> constructor <;>
      linarith [sq_nonneg θ]
  · simp

lemma tested_sum (z t : ℝ) (P M : Observation) (w : ℕ → ℂ) (I : Finset ℕ) :
    tested z t P M w I =
      ∑ k ∈ I, w k * (P.value z k * M.value t (k-1) * P.value z (k-2)) := by
  unfold tested joint
  refine sum_congr rfl fun k hk => ?_
  simp only [Fin.prod_univ_three, TripleDensity.affine_value]
  norm_num [threeSites, cuts]
  <;> ring

lemma block_identity (X t : ℝ) (M : Observation) (d : ℕ) (I : Finset ℕ)
    (hI : ∀ k ∈ I, 3 ≤ k) :
    (tested (Real.sqrt X) t (bandObs X) M (shifted d) I -
      ((θ^2:ℝ):ℂ) * tested (Real.sqrt X) t oneObs M (shifted d) I).re =
        ∑ k ∈ I, summand X t M d (k-1) := by
  rw [tested_sum, tested_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.re_sum]
  refine sum_congr rfl fun k hk => ?_
  have h := hI k hk
  have hk₀ : 0 < k := by omega
  have hk₂ : 0 < k-2 := by omega
  rw [band_value X hk₀, band_value X hk₂, one_value _ hk₀, one_value _ hk₂,
    shifted_eq d hk₀]
  unfold summand A w_d
  rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega]
  by_cases hd : d ∣ k-1 <;> by_cases hl : inPrimeBand X (k-2) <;>
    by_cases hr : inPrimeBand X k <;>
      simp only [hd, hl, hr, ↓reduceIte, and_self, true_and, false_and, and_false,
        mul_one, mul_zero, one_mul, zero_mul, sub_zero, zero_sub,
        Complex.sub_re, Complex.neg_re, Complex.zero_re, Complex.re_ofReal_mul] <;> ring

lemma to_block (X Y t : ℝ) (M : Observation) (d : ℕ) (I : Finset ℕ)
    (hY : 0 < Y) (hI : ∀ k ∈ I, 3 ≤ k) (e : ℝ)
    (h : ‖tested (Real.sqrt X) t (bandObs X) M (shifted d) I / (Y:ℂ) -
      ((θ^2:ℝ):ℂ) * (tested (Real.sqrt X) t oneObs M (shifted d) I / (Y:ℂ))‖ ≤ e) :
    |∑ k ∈ I, summand X t M d (k-1)| ≤ e * Y := by
  rw [← mul_div_assoc, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hY, div_le_iff₀ hY] at h
  rw [← block_identity X t M d I hI]
  exact (Complex.abs_re_le_norm _).trans h

lemma cutoff_exp {X Y : ℝ} (hx : 0 < X) (hl : 4 ≤ Real.log X)
    (hy : 0 < Y) (hyx : Y ≤ X) :
    Real.exp ((Real.log Y)^(1/2:ℝ)) ≤ Real.sqrt X := by
  have hp := Real.sqrt_pos.2 hx
  rw [← Real.sqrt_eq_rpow, ← Real.exp_log hp, Real.exp_le_exp, Real.log_sqrt hx.le]
  apply (Real.sqrt_le_left (by linarith : 0 ≤ Real.log X / 2)).mpr
  have h := Real.log_le_log hy hyx
  nlinarith [sq_nonneg (Real.log X - 4)]

lemma blocks {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    {η : ℝ} (hη : 0 < η) {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, η*X ≤ Y → Y ≤ X → ∀ M : Observation,
      |∑ k ∈ Ico ⌈Y⌉₊ ⌈2*Y⌉₊, summand X (X^δ) M d (k-1)| ≤ (3*e)*Y := by
  obtain ⟨B,hB⟩ := (affineCancellation d hd e he).exists
  have hu : Tendsto (fun X : ℝ => η*X) atTop atTop := tendsto_id.const_mul_atTop hη
  have hz : Tendsto (fun X : ℝ => Real.sqrt X / X) atTop (𝓝 0) := by
    simpa only [← Real.sqrt_eq_rpow] using power_ratio (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [eventually_ge_atTop (1:ℝ), hu.eventually (eventually_ge_atTop (max B 3)),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop B),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4), hz.eventually (gt_mem_nhds hη),
    endpoints hη he] with X hx hl ht hlog hs hp
  intro Y hY hYX M
  have hxp : 0 < X := by linarith
  have hby := (le_max_left B (3:ℝ)).trans (hl.trans hY)
  have hy := (le_max_right B (3:ℝ)).trans (hl.trans hY)
  have hyp : 0 < Y := by linarith
  have hzY : Real.sqrt X ≤ Y := ((div_lt_iff₀ hxp).mp hs).le.trans hY
  have htY : X^δ ≤ Y := by
    refine le_trans ?_ hzY
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hI (k : ℕ) (hk : k ∈ Ico ⌈Y⌉₊ ⌈2*Y⌉₊) : 3 ≤ k := by
    have hkr : (3:ℝ) ≤ k := hy.trans (Nat.le_of_ceil_le (mem_Ico.mp hk).1)
    exact_mod_cast hkr
  exact to_block X Y (X^δ) M d _ hyp hI _ (hB Y (Real.sqrt X) (X^δ) hby ht
    (cutoff_exp hxp hlog hyp hYX) hzY htY (bandObs X) oneObs M _ norm_theta_sq
    (hp Y hY hYX) (shifted d) (shifted_weight d) (shifted_bound d) _ (geometric_points Y (2*Y)))


/-- Halve the *actual* right endpoint. The initial segment of length at most 2ηX+1
contains every input for which the left neighbour could vanish. -/
lemma dyadic_prefix (f : ℕ → ℝ) (hf : ∀ k : ℕ, 2 ≤ k → |f k| ≤ 1)
    {X η c : ℝ} (hη : 3 ≤ η*X) (hc : 0 ≤ c)
    (hb : ∀ Y : ℝ, η*X ≤ Y → Y ≤ X →
      |∑ k ∈ Ico ⌈Y⌉₊ ⌈2*Y⌉₊, f k| ≤ c*Y)
    (T : ℝ) (ht : 0 ≤ T) (hu : T ≤ 2*X) :
    |∑ k ∈ Ico 2 ⌈T⌉₊, f k| ≤ 2*(η*X) + 1 + c*T := by
  suffices aux : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ 2*X → ⌈t⌉₊ = n →
      |∑ k ∈ Ico 2 n, f k| ≤ 2*(η*X) + 1 + c*t from aux _ T ht hu rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht₀ ht₁ hn
    by_cases h : η*X ≤ t/2
    · have ht₂ : 3 ≤ t/2 := hη.trans h
      have h₂ : 2 ≤ ⌈t/2⌉₊ := by
        have h' := Nat.le_ceil (t/2)
        have hm : (2:ℝ) ≤ (⌈t/2⌉₊ : ℝ) := by linarith
        exact_mod_cast hm
      have hn' : ⌈t/2⌉₊ < n := by
        rw [← hn]
        have h' : (⌈t/2⌉₊:ℝ) < (⌈t⌉₊:ℝ) :=
          lt_of_lt_of_le ((Nat.ceil_lt_add_one (by linarith : 0 ≤ t/2)).trans
            (by linarith : t/2 + 1 < t)) (Nat.le_ceil t)
        exact_mod_cast h'
      have hsmall := ih ⌈t/2⌉₊ hn' (t/2) (by linarith) (by linarith) rfl
      have hbig := hb (t/2) h (by linarith)
      rw [show 2*(t/2) = t by ring, hn] at hbig
      rw [← Finset.sum_Ico_consecutive f h₂ hn'.le]
      exact (abs_add_le _ _).trans ((add_le_add hsmall hbig).trans (by linarith))
    · have hn' : (n:ℝ) < t + 1 := by rw [← hn]; exact Nat.ceil_lt_add_one ht₀
      calc
        _ ≤ ∑ k ∈ Ico 2 n, |f k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Ico 2 n, (1:ℝ) :=
          sum_le_sum fun k hk => hf k (mem_Ico.mp hk).1
        _ = ((n-2:ℕ):ℝ) := by simp
        _ ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 2
        _ ≤ _ := by linarith [mul_nonneg hc ht₀]

lemma shift_prefix (f : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ Icc 1 m, f n) = ∑ k ∈ Ico 2 (m+2), f (k-1) := by
  refine sum_bij (fun n _ => n+1) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi j hj he
    omega
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    exact ⟨k-1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro n hn
    simp

theorem dyadic_cancel (M : ℝ → Observation) (d : ℕ) (hd : 1 ≤ d)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/100) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      |∑ n ∈ Icc 1 (N X), if d ∣ n then
        ((M X).value (X^δ) n).re * (A X n - θ^2) else 0| / X ≤ ε := by
  intro ε he
  let η := ε/8
  let e := ε/12
  have hη : 0 < η := by unfold η; positivity
  have he' : 0 < e := by unfold e; positivity
  have ht : Tendsto (fun X : ℝ => η*X) atTop atTop := tendsto_id.const_mul_atTop hη
  filter_upwards [eventually_ge_atTop (2:ℝ), ht.eventually (eventually_ge_atTop 3),
    blocks hd hδ hδ' hη he'] with X hx hmin hb
  have hxp : 0 < X := by linarith
  let K : ℕ := N X + 2
  have hK : (K:ℝ) ≤ 2*X := by
    have hN : (N X:ℝ) ≤ X :=
      (Nat.le_floor_iff hxp.le).mp (Nat.sub_le ⌊X⌋₊ 1)
    unfold K
    push_cast
    linarith
  let f (n : ℕ) := summand X (X^δ) (M X) d n
  have hbound (k : ℕ) (hk : 2 ≤ k) : |f (k-1)| ≤ 1 :=
    summand_bound X (X^δ) (M X) d (by omega)
  have hh := dyadic_prefix (fun k => f (k-1)) hbound hmin
    (show 0 ≤ 3*e by positivity) (fun Y hY hu => hb Y hY hu (M X))
    (K:ℝ) (by positivity) hK
  rw [Nat.ceil_natCast] at hh
  change |∑ n ∈ Icc 1 (N X), f n| / X ≤ ε
  rw [div_le_iff₀ hxp, shift_prefix]
  refine hh.trans ?_
  have hlast := mul_le_mul_of_nonneg_left hK (show 0 ≤ 3*e by positivity)
  dsimp only [e, η] at hlast hmin ⊢
  linarith

end BandA120_06
end

open scoped Classical
noncomputable section

namespace PrimitiveRowTransfer
open ShiftAffine

def row (N d a : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Icc 1 (N / a), if d ∣ q then F (a * q) else 0

def pol (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma pol_mul (x : ℝ) : pol x * x = |x| := by
  unfold pol
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

lemma abs_pol (x : ℝ) : |pol x| = 1 := by
  unfold pol
  split <;> simp

lemma row_eq (N d a : ℕ) (F : ℕ → ℝ) (ha : 0 < a) (hc : d.Coprime a) :
    row N d a F =
      ∑ n ∈ Icc 1 N, if a ∣ n then (if d ∣ n then F n else 0) else 0 := by
  classical
  unfold row
  rw [← Finset.sum_filter (p := fun n => a ∣ n)]
  refine Finset.sum_bij (fun q _ => a*q) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq1,hq2⟩ := Finset.mem_Icc.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos ha hq1, by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le ha).mp hq2⟩, dvd_mul_right a q⟩
  · intro q _ r _ e
    exact Nat.eq_of_mul_eq_mul_left ha e
  · intro n hn
    obtain ⟨hI,hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨q,rfl⟩ := hdiv
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hI
    refine ⟨q, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le ha).mpr ?_⟩, rfl⟩
    · by_contra! h
      have hz : q = 0 := by omega
      simp [hz] at hl
    · simpa only [mul_comm] using hr
  · intro q hq
    simp only [hc.dvd_mul_left]

def supportedAbove (y : ℝ) (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → y < (p : ℝ)

lemma rough_pos (y : ℝ) {n : ℕ} (hn : 0 < n) : 0 < rough y n :=
  (ShiftAffine.parts_pos y hn).2

lemma dvd_rough {a n : ℕ} {y : ℝ} (ha : 0 < a) (hn : 0 < n)
    (hs : supportedAbove y a) : a ∣ rough y n ↔ a ∣ n := by
  constructor
  · intro h
    exact dvd_trans h ⟨smooth y n, by rw [mul_comm (rough y n), parts_mul y hn]⟩
  · intro h
    have hx := (Nat.factorization_le_iff_dvd ha.ne' hn.ne').mpr h
    apply (Nat.factorization_le_iff_dvd ha.ne' (rough_pos y hn).ne').mp
    intro p
    rw [factor_rough]
    split_ifs with hp
    · by_cases hpr : p.Prime
      · have hnd : ¬ p ∣ a := fun hv => (not_lt_of_ge hp) (hs p hpr hv)
        simp [Nat.factorization_eq_zero_of_not_dvd hnd]
      · simp [Nat.factorization_eq_zero_of_not_prime a hpr]
    · exact hx p

lemma coprime_of_supported {a d : ℕ} {y : ℝ} (hd : 0 < d) (hdy : (d:ℝ) ≤ y)
    (hs : supportedAbove y a) : d.Coprime a := by
  by_contra h
  obtain ⟨p,hp,hpd,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hle : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd hd hpd
  exact (not_lt_of_ge (hle.trans hdy)) (hs p hp hpa)

def signedSum (S : Finset ℕ) (V : ℕ → ℝ) (N d : ℕ) (F : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ a ∈ S, if a ∣ u then V a * pol (row N d a F) else 0

def load (S : Finset ℕ) (V : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ S, if a ∣ n then V a else 0

lemma signed_bound (S : Finset ℕ) (V : ℕ → ℝ) (N d : ℕ) (F : ℕ → ℝ)
    (hV : ∀ a ∈ S, 0 ≤ V a) (u : ℕ) :
    |signedSum S V N d F u| ≤ load S V u := by
  unfold signedSum load
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro a ha
  by_cases h : a ∣ u
  · simp [h, abs_mul, abs_pol, abs_of_nonneg (hV a ha)]
  · simp [h]

lemma load_rough (S : Finset ℕ) (V : ℕ → ℝ) (y : ℝ)
    (hs : ∀ a ∈ S, 0 < a ∧ supportedAbove y a) {n : ℕ} (hn : 0 < n) :
    load S V (rough y n) = load S V n := by
  unfold load
  refine Finset.sum_congr rfl ?_
  intro a ha
  simp only [dvd_rough (hs a ha).1 hn (hs a ha).2]

lemma collapse (S : Finset ℕ) (V : ℕ → ℝ) (N d : ℕ) (F : ℕ → ℝ)
    (y : ℝ) (hd : 0 < d) (hdy : (d:ℝ) ≤ y)
    (hs : ∀ a ∈ S, 0 < a ∧ supportedAbove y a) :
    (∑ a ∈ S, V a * |row N d a F|) =
      ∑ n ∈ Icc 1 N, signedSum S V N d F (rough y n) *
        (if d ∣ n then F n else 0) := by
  classical
  unfold signedSum
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Icc 1 N) (t := S)]
  refine Finset.sum_congr rfl ?_
  intro a ha
  obtain ⟨ha0,hsa⟩ := hs a ha
  have hc := coprime_of_supported hd hdy hsa
  calc
    V a * |row N d a F| =
        (V a * pol (row N d a F)) * row N d a F := by rw [mul_assoc, pol_mul]
    _ = (V a * pol (row N d a F)) *
        (∑ n ∈ Icc 1 N, if a ∣ n then (if d ∣ n then F n else 0) else 0) :=
      congrArg (fun z => V a * pol (row N d a F) * z) (row_eq N d a F ha0 hc)
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
      simp only [dvd_rough ha0 hn0 hsa]
      by_cases h : a ∣ n <;> simp [h]

def clip (C x : ℝ) : ℝ := if |x| ≤ C then x / C else 0

lemma clip_bound {C : ℝ} (hC : 0 < C) (x : ℝ) : |clip C x| ≤ 1 := by
  unfold clip
  split_ifs with hx
  · rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
    exact hx
  · simp

def signedObservation (S : Finset ℕ) (V : ℕ → ℝ) (N d : ℕ) (F : ℕ → ℝ)
    (C : ℝ) (hC : 0 < C) : Observation where
  test u _ := (clip C (signedSum S V N d F u) : ℂ)
  bound u _ _ := by simpa using clip_bound hC (signedSum S V N d F u)

theorem transfer (S : Finset ℕ) (V : ℕ → ℝ) (N d : ℕ) (F : ℕ → ℝ)
    (y C : ℝ) (hC : 0 < C) (hd : 0 < d) (hdy : (d:ℝ) ≤ y)
    (hs : ∀ a ∈ S, 0 < a ∧ supportedAbove y a) (hV : ∀ a ∈ S, 0 ≤ V a)
    (hload : ∀ n ∈ Icc 1 N, load S V n ≤ C) :
    (∑ a ∈ S, V a * |row N d a F|) =
      C * ∑ n ∈ Icc 1 N, clip C (signedSum S V N d F (rough y n)) *
        (if d ∣ n then F n else 0) := by
  rw [collapse S V N d F y hd hdy hs, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  have hle := signed_bound S V N d F hV (rough y n)
  rw [load_rough S V y hs hn0] at hle
  simp only [clip, hle.trans (hload n hn), ↓reduceIte]
  rw [← mul_assoc, mul_comm C, div_mul_cancel₀ _ hC.ne']

end PrimitiveRowTransfer

namespace P06Bridge
open ShiftAffine PrimitiveRowTransfer SelbergWeight06
open BandA120_06 (A θ)

lemma good_spec {δ X : ℝ} {a : ℕ} (ha : a ∈ goodRows X δ) :
    0 < a ∧ supportedAbove (X^δ) a := by
  obtain ⟨har,hs⟩ := mem_filter.mp ha
  exact ⟨(mem_Icc.mp (mem_filter.mp har).1).1, hs⟩

def cap (δ : ℝ) : ℝ := (8:ℝ)^(⌈1/δ⌉₊ + 1)

lemma cap_pos (δ : ℝ) : 0 < cap δ := by unfold cap; positivity

def F (X : ℝ) (n : ℕ) := A X n - θ^2

lemma F_bound (X : ℝ) (n : ℕ) : |F X n| ≤ 1 := by
  have ht := BandA120_06.theta_bounds
  have hs : θ^2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  rw [F, abs_le]
  rcases BandA120_06.A_01 X n with h | h <;> rw [h] <;> constructor <;>
    linarith [sq_nonneg θ]

def payload (δ X : ℝ) (d : ℕ) (u : ℕ) : ℝ :=
  clip (cap δ) (signedSum (goodRows X δ) (V X) (N X) d (F X) u)

def mid (δ X : ℝ) (d : ℕ) : Observation :=
  signedObservation (goodRows X δ) (V X) (N X) d (F X) (cap δ) (cap_pos δ)

lemma mid_eval (δ X : ℝ) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    (mid δ X d).value (X^δ) n = (payload δ X d (rough (X^δ) n) : ℂ) := by
  simp [mid, Observation.value, positivePart, signedObservation, payload, hn.ne']

def column (δ X : ℝ) (d m : ℕ) : ℝ :=
  payload δ X d (rough (X^δ) m) * (if d ∣ m then F X m else 0)

lemma good_transfer {δ X : ℝ} (hx : 1 < X) (hδ : 0 < δ) {d : ℕ} (hd : 0 < d)
    (hdx : (d:ℝ) ≤ X^δ) :
    (∑ a ∈ goodRows X δ, V X a * |row (N X) d a (F X)|) =
      cap δ * ∑ m ∈ Icc 1 (N X), column δ X d m :=
  PrimitiveRowTransfer.transfer _ _ _ _ _ _ _ (cap_pos δ) hd hdx
    (fun _ ha => good_spec ha) (fun a _ => V_nonneg X a) (good_load_bound δ hδ X hx)

end P06Bridge

namespace P06Bridge
open PrimitiveRowTransfer SelbergWeight06
open BandA120_06 (A θ)

/-- With the signed observation the column sum is the A120 discrepancy. -/
lemma column_sum (δ X : ℝ) (d : ℕ) :
    (∑ m ∈ Icc 1 (N X), column δ X d m) =
      ∑ m ∈ Icc 1 (N X), if d ∣ m then
        ((mid δ X d).value (X^δ) m).re * (A X m - θ^2) else 0 := by
  refine sum_congr rfl fun m hm => ?_
  rw [mid_eval δ X d (show 0 < m from (mem_Icc.mp hm).1), Complex.ofReal_re]
  by_cases h : d ∣ m <;> simp [column, F, h]

lemma good_error {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop,
      (∑ a ∈ goodRows X δ, V X a * |row (N X) d a (F X)|) / X ≤ η := by
  have hc := cap_pos δ
  have hl := BandA120_06.dyadic_cancel (fun X => mid δ X d) d hd δ hδ hδ'
    (η / cap δ) (div_pos hη hc)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (d:ℝ)), hl] with X hx hdX h
  have hx₀ : 0 < X := by linarith
  rw [good_transfer hx hδ hd hdX, mul_div_assoc, mul_comm (cap δ), ← le_div_iff₀ hc]
  refine (div_le_div_of_nonneg_right (le_abs_self _) hx₀.le).trans ?_
  rw [column_sum]
  exact h

lemma row_bound (d a : ℕ) (X : ℝ) : |row (N X) d a (F X)| ≤ (H X a : ℝ) := by
  unfold row
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 (N X / a), (1:ℝ) := by
      refine sum_le_sum fun q hq => ?_
      split
      · exact F_bound X (a*q)
      · norm_num
    _ = _ := by simp [Nat.card_Icc, H]

lemma split_error (d : ℕ) (X δ : ℝ) :
    (∑ a ∈ rows X, V X a * |row (N X) d a (F X)|) ≤
      (∑ a ∈ goodRows X δ, V X a * |row (N X) d a (F X)|) +
      (∑ a ∈ badRows X δ, V X a * (H X a:ℝ)) := by
  rw [goodRows, badRows, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  by_cases h : ∀ p : ℕ, p.Prime → p ∣ a → X ^ δ < (p : ℝ)
  · simp only [if_pos h]
    apply le_add_of_nonneg_right
    split
    · exact mul_nonneg (V_nonneg X a) (Nat.cast_nonneg _)
    · exact le_rfl
  · have hb : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ (p:ℝ) ≤ X ^ δ := by
      push Not at h
      exact h
    simp only [if_neg h, if_pos hb, zero_add]
    exact mul_le_mul_of_nonneg_left (row_bound d a X) (V_nonneg X a)

theorem row_limit (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun X => (∑ a ∈ rows X, V X a * |row (N X) d a (F X)|) / X) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbad⟩ := bad_rows_limsup
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let δ := min (1/200:ℝ) ((ε/4) / C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) hC)
  have hδ' : δ < 1/100 := (min_le_left _ _).trans_lt (by norm_num)
  have he' : C * δ ≤ ε/4 := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact min_le_right _ _
  filter_upwards [eventually_gt_atTop (0:ℝ), hbad δ hδ hδ',
    good_error hd hδ hδ' (ε/4) (by positivity)] with X hx hb hg
  have hn : 0 ≤ (∑ a ∈ rows X, V X a * |row (N X) d a (F X)|) / X :=
    div_nonneg (sum_nonneg fun a _ => mul_nonneg (V_nonneg X a) (abs_nonneg _)) hx.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (split_error d X δ) hx.le) ?_
  rw [add_div]
  exact (add_le_add hg (hb.trans he')).trans_lt (by linarith)

def moment (X : ℝ) : ℝ :=
  X⁻¹ * (∑ a ∈ rows X, (V X a / (H X a:ℝ)) *
    ∑ q ∈ Icc 3 (H X a), ∑ r ∈ Icc 3 (H X a),
      if q ≠ r ∧ q.Coprime r then A X (a*q) * A X (a*r) else 0)

theorem moment_bound (ε : ℝ) (he : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      moment X ≤ (θ^2)^2 * (1/20) * (6 / Real.pi^2) + ε := by
  have ht : ∀ᶠ X : ℝ in atTop, FinalSieve06.target rows V A H X ≤
      (θ^2)^2 * (1/20) * (6 / Real.pi^2) + ε :=
    FinalSieve06.final_primitive_limsup rows V A H (θ^2) V_nonneg BandA120_06.A_01
      row_mass_limsup row_count_tendsto_zero row_limit ε he
  obtain ⟨x,hx⟩ := eventually_atTop.1 ht
  refine ⟨max 2 x, le_max_left _ _, fun X hX => ?_⟩
  rw [moment, FinalSieve06.frozen_rewrite rows V A H X]
  exact hx X ((le_max_right _ _).trans hX)

end P06Bridge

end

theorem Conjectures.Erdos.SmoothTriplesPrimitiveSelbergSecondMoment : (
by
  classical
  exact
    let b := (Real.log (501 / 500 : ℝ))^2
    let L : ℝ := 1 / 20
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      let N := ⌊X⌋₊ - 1
      let Z := ⌊Real.rpow X (1 / 50 : ℝ)⌋₊
      let μ : ℕ → ℝ := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ)
      let G := (Finset.Icc 1 Z).sum (fun n => (μ n)^2 / (n.totient : ℝ))
      let lamS := fun d : ℕ => (d : ℝ) * (Finset.Icc 1 (Z / d)).sum
        (fun j => μ j * μ (j * d) / (G * ((j * d).totient : ℝ)))
      let V := fun a : ℕ => ((Finset.Icc 1 Z).sum
        (fun d => if d ∣ a then lamS d else 0))^2
      let inPrimeBand : ℕ → Prop := fun m =>
        ∃ p ∈ m.divisors, p.Prime ∧ X < (p : ℝ)^2 ∧ (p : ℝ)^1000 ≤ X^501
      let A : ℕ → ℝ := fun n =>
        if inPrimeBand (n - 1) ∧ inPrimeBand (n + 1) then 1 else 0
      let rows : Finset ℕ := (Finset.Icc 1 N).filter (fun a : ℕ => X^999 < (a : ℝ)^1000)
      X⁻¹ * rows.sum (fun a : ℕ =>
        let H : ℕ := N / a
        (V a / (H : ℝ)) * (Finset.Icc 3 H).sum (fun q : ℕ =>
          (Finset.Icc 3 H).sum (fun r : ℕ =>
            if q ≠ r ∧ q.Coprime r then A (a * q) * A (a * r) else 0)))
        ≤ b^2 * L * (6 / Real.pi^2) + ε
) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨X₀, hX₀, hbound⟩ := P06Bridge.moment_bound ε hε
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  refine le_trans (le_of_eq ?_) (hbound X hX)
  unfold P06Bridge.moment
  refine congrArg (X⁻¹ * ·) ?_
  refine Finset.sum_congr ?_ fun a _ => ?_
  · exact Finset.filter_congr_decidable _ _ _
  · refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg (· / (SelbergWeight06.H X a : ℝ)) ?_
      refine congrArg (· ^ 2) ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      exact congrArg₂ (· * ·)
        (ite_congr rfl (fun _ => rfl) (fun _ => rfl))
        (ite_congr rfl (fun _ => rfl) (fun _ => rfl))
