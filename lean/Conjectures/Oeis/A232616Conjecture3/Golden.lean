import Conjectures.Oeis.A232616Conjecture3.Bounds
import Conjectures.Goldbach.Anon16Fermat5p13.BGolden

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_3, The Formal Conjectures Authors.
-- The Euclidean algorithm and reduction of unit exponents are based on
-- Anon16Fermat5p13.BGolden and Anon16Fermat5p11, Parts 019 and 038.
-- We treat fifth powers. After conjugating there are two quintics, both
-- strictly increasing in the first variable for a fixed positive second
-- variable. A few rational approximations suffice to isolate each zero.

namespace PowerPlus.Golden

private def F : Bool → ℤ → ℤ → ℤ
  | false, a, b => a^5 + 10*a^3*b^2 + 10*a^2*b^3 + 10*a*b^4 + 3*b^5
  | true, a, b => 2*a^5 - 5*a^4*b + 10*a^3*b^2 + 5*a*b^4 + b^5

private lemma scale (k : Bool) (a b t : ℤ) :
    F k (t*a) (t*b) = t^5 * F k a b := by
  cases k <;> simp only [F] <;> ring

-- Write the divided differences as sums of squares in a+c, c-a and b.
set_option maxHeartbeats 600000 in
private lemma gap (k : Bool) (a c b : ℤ) (h : a < c) :
    F k a b + 5*b^4 ≤ F k c b := by
  let u := c+a
  let v := c-a
  have hv : 1 ≤ v := by omega
  have hb : 0 ≤ (v-1) * b^4 := by
    have : 0 ≤ v-1 := by omega
    positivity
  cases k
  · have hh : 0 ≤ v * (5*u^4 + 10*u^2*v^2 + v^4 + 40*v^2*b^2 +
        40*u^2*b^2 + 80*b^2*(u+b)^2) := by positivity
    simp only [F]
    unfold u v at hh
    unfold v at hb
    linarith only [hh,hb]
  · have hh : 0 ≤ v * (10*u^2*(u-2*b)^2 + 80*u^2*b^2 +
        10*v^2*(u-2*b)^2 + 10*u^2*v^2 + 2*v^4) := by positivity
    simp only [F]
    unfold u v at hh
    unfold v at hb
    linarith only [hh,hb]

private lemma avoid {k : Bool} {a b : ℤ} (hb : 2 ≤ b) (hf : |F k a b| = 2)
    (r s L H : ℤ)
    (hc : 0 < s ∧ s ≤ L^4 ∧ 2 < |F k r s| ∧ |F k r s| * H ≤ 2*s^4 ∧
      Nat.Coprime s.natAbs r.natAbs)
    (hl : L ≤ b) (hh : b ≤ H) (hL : 0 ≤ L) : False := by
  obtain ⟨hs,hsL,hf2,hH,hcop⟩ := hc
  have hs4 : s ≤ b^4 := hsL.trans (pow_le_pow_left₀ hL hl _)
  have hfr : |F k r s| * b ≤ 2*s^4 :=
    (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans hH
  have hsa : s*a ≠ b*r := by
    intro he
    have hd : s ∣ b :=
      (Int.isCoprime_iff_nat_coprime.mpr hcop).dvd_of_dvd_mul_right ⟨a,he.symm⟩
    obtain ⟨d,hd⟩ := hd
    have ha : a = d*r := mul_left_cancel₀ hs.ne' (by rw [he,hd,mul_assoc])
    have hpos : 0 < d := pos_of_mul_pos_right (by omega : 0 < s*d) hs.le
    rw [ha,hd,mul_comm s d,scale,abs_mul,abs_of_pos (pow_pos hpos _)] at hf
    have hg : 1 ≤ d^5 := by
      have : 0 < d^5 := by positivity
      omega
    nlinarith only [hf,hg,hf2]
  have h1 : |F k (s*a) (s*b)| ≤ 2*s^4*b^4 := by
    rw [scale,abs_mul,abs_of_pos (pow_pos hs _),hf]
    linarith only [mul_le_mul_of_nonneg_left hs4 (show 0 ≤ s^4 by positivity)]
  have h2 : |F k (b*r) (s*b)| ≤ 2*s^4*b^4 := by
    rw [mul_comm s b, scale,abs_mul,abs_of_pos (by positivity : 0 < b^5)]
    linarith only [mul_le_mul_of_nonneg_right hfr (show 0 ≤ b^4 by positivity)]
  have hp : 0 < s^4*b^4 := by positivity
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  obtain ⟨h2l,h2u⟩ := abs_le.mp h2
  rcases lt_or_gt_of_ne hsa with h | h
  · linarith only [gap k _ _ (s*b) h,hp,h1l,h2u]
  · linarith only [gap k _ _ (s*b) h,hp,h2l,h1u]

private lemma no_big {k : Bool} {a b : ℤ} (hb : 2 ≤ b) (hf : |F k a b| = 2)
    (hu : b ≤ 8388608) : False := by
  cases k
  · by_cases h : b ≤ 7
    · exact avoid hb hf (-2) 5 2 7 (by decide) hb h (by decide)
    by_cases h' : b ≤ 707
    · exact avoid hb hf (-108) 275 8 707 (by decide) (by omega) h' (by decide)
    exact avoid hb hf (-6049760) 15404423 708 8388608 (by decide) (by omega) hu (by decide)
  · by_cases h : b ≤ 12
    · exact avoid hb hf (-3) 16 2 12 (by decide) hb h (by decide)
    by_cases h' : b ≤ 2851
    · exact avoid hb hf (-50) 269 13 2851 (by decide) (by omega) h' (by decide)
    exact avoid hb hf (-1078861) 5804259 2852 8388608 (by decide) (by omega) hu (by decide)

private lemma positive {k : Bool} {a b : ℤ} (hb : 0 ≤ b)
    (hf : |F k a b| = 2) (hl : 1 < (a*a+a*b-b*b).natAbs)
    (hu : (a*a+a*b-b*b).natAbs < 2^46) : False := by
  rw [Int.abs_eq_natAbs] at hf
  have hff : -2 ≤ F k a b ∧ F k a b ≤ 2 := by omega
  by_cases h0 : b = 0
  · subst b
    have hd : a^5 ∣ F k a 0 := by
      cases k <;> norm_num [F]
    have h := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
    rw [Int.natAbs_pow] at h
    have hg : 2 ≤ a.natAbs := by
      by_contra! h'
      have hlb : -1 ≤ a := by omega
      have hub : a ≤ 1 := by omega
      interval_cases a <;> norm_num at hl
    have := Nat.pow_le_pow_left hg 5
    omega
  by_cases h1 : b = 1
  · subst b
    rcases lt_trichotomy a 0 with h|h|h
    · rcases eq_or_lt_of_le (by omega : a ≤ -1) with h'|h'
      · subst a; cases k <;> norm_num [F] at hf
      · have hh := gap k _ _ 1 h'
        cases k <;> norm_num [F] at hh hff <;> omega
    · subst a; cases k <;> norm_num [F] at hf
    · have hh := gap k _ _ 1 h
      cases k <;> norm_num [F] at hh hff <;> omega
  have hb2 : 2 ≤ b := by omega
  have hp : 3 ≤ b^5 := by
    have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hb2 5
    norm_num at this
    omega
  have hneg : a < 0 := by
    have hz : 3 ≤ F k 0 b := by cases k <;> simp [F] <;> linarith
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [← h] at hf; omega
    · have := gap k _ _ b h
      have : 0 ≤ b^4 := by positivity
      omega
  have hlo : -b < a := by
    have hz : F k (-b) b ≤ -3 := by cases k <;> simp only [F] <;> linarith
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [h] at hf; omega
    · have := gap k _ _ b h
      have : 0 ≤ b^4 := by positivity
      omega
  have hl' : b*b ≤ -(a*a+a*b-b*b) := by
    linarith only [mul_nonpos_of_nonpos_of_nonneg hneg.le (show 0 ≤ a+b by omega)]
  have hh : b ≤ 8388608 := by
    have : b*b < 2^46 := by omega
    nlinarith
  exact no_big hb2 (by rwa [Int.abs_eq_natAbs]) hh

private lemma no_quintic {k : Bool} (a b : ℤ) (hf : F k a b = 2)
    (hl : 1 < (a*a+a*b-b*b).natAbs) (hu : (a*a+a*b-b*b).natAbs < 2^46) : False := by
  by_cases hb : 0 ≤ b
  · exact positive (k := k) hb (by rw [hf]; decide) hl hu
  · have h : F k (-a) (-b) = -2 := by simpa [hf] using scale k a b (-1)
    have hn : -a * -a + -a * -b - -b * -b = a*a+a*b-b*b := by ring
    exact positive (k := k) (a := -a) (b := -b) (by omega) (by rw [h]; decide)
      (by rwa [hn]) (by rwa [hn])

open QuadraticAlgebra
private abbrev G := QuadraticAlgebra ℤ 1 1
private abbrev p : G := QuadraticAlgebra.omega

private def Good (x : G) : Prop := ∃ (a : Fin 5) (z : G), x * p^a.val = z^5

private theorem pinv : p * (p-1) = 1 := by
  ext <;> simp [p]

private theorem down {x : G} (h : Good (x*p)) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases hlt : a.val < 4
  · refine ⟨⟨a.val+1,by omega⟩,z,?_⟩
    change x*p^(a.val+1) = z^5
    rw [pow_succ', ← mul_assoc, he]
  · have ha : a.val = 4 := by omega
    rw [ha,mul_assoc,←pow_succ'] at he
    refine ⟨0,z*(p-1),?_⟩
    change x*p^0 = (z*(p-1))^5
    rw [mul_pow, ← he, mul_assoc, ← mul_pow, pinv, one_pow, pow_zero]

private theorem up {x : G} (h : Good (x*(p-1))) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases ha : a.val = 0
  · rw [ha,pow_zero,mul_one] at he
    refine ⟨4,z*p,?_⟩
    change x*p^4 = (z*p)^5
    rw [mul_pow, ← he, pow_succ' p 4, ← mul_assoc, mul_assoc x (p-1) p,
        mul_comm (p-1) p, pinv, mul_one]
  · refine ⟨⟨a.val-1,by omega⟩,z,?_⟩
    change x*p^(a.val-1) = z^5
    rw [← he, show p^a.val = p*p^(a.val-1) by rw [←pow_succ', Nat.sub_add_cancel (by omega)]]
    rw [←mul_assoc, mul_assoc x (p-1) p, mul_comm (p-1) p, pinv, mul_one]

private theorem smaller {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1) :
    (a+b).natAbs < a.natAbs ∨ (b-a).natAbs < b.natAbs := by
  by_contra! hn
  have hlo : -1 ≤ a*a+a*b-b*b := by omega
  have hhi : a*a+a*b-b*b ≤ 1 := by omega
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb
  · have h : a ≤ 2*b := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a-b ≤ 0 by omega) (show a+b ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show a+2 ≤ 0 by omega) (show b ≤ 0 by omega)]
  · have h : 2*(-a) ≤ b := by omega
    nlinarith [mul_nonneg (show 0 ≤ b+a by omega) (show 0 ≤ b-a by omega),
      mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (show 0 ≤ b-2 by omega)]
  · have h : b ≤ -2*a := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show b+a ≤ 0 by omega) (show b-a ≤ 0 by omega),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) (show b+2 ≤ 0 by omega)]
  · have h : 2*b ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ a+b by omega),
      mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ b by omega)]

private theorem good_unit (x : G) (hx : IsUnit x) : Good x := by
  have hp : IsUnit p := isUnit_iff_exists_inv.mpr ⟨_,pinv⟩
  have hi : IsUnit (p-1) := isUnit_iff_exists_inv.mpr ⟨p, mul_comm p _ ▸ pinv⟩
  induction x using WellFounded.induction
    (measure (fun y : G => y.re.natAbs + y.im.natAbs)).wf with
  | h x ih =>
    obtain ⟨a,b⟩ := x
    have h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1 := by
      simpa only [norm_def, one_mul] using
        Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hx)
    by_cases hb : b = 0
    · subst b
      simp only [mul_zero, add_zero, sub_zero] at h
      have ha : IsUnit a := isUnit_of_mul_isUnit_left (Int.isUnit_iff.mpr h)
      rcases Int.isUnit_iff.mp ha with e|e
      · subst a
        exact ⟨0, 1, by change (1:G)*p^0 = (1:G)^5; simp⟩
      · subst a
        exact ⟨0, -1, by change (-1:G)*p^0 = (-1:G)^5; ring⟩
    by_cases ha : a = 0
    · subst a
      simp only [zero_mul, zero_add, zero_sub] at h
      have hu : IsUnit b := isUnit_of_mul_isUnit_left
        (Int.isUnit_iff.mpr (show b*b=1 ∨ b*b= -1 by omega))
      rcases Int.isUnit_iff.mp hu with e|e
      · subst b
        exact ⟨4, p, by change p*p^4 = p^5; ring⟩
      · subst b
        exact ⟨4, -p, by change (-p)*p^4 = (-p)^5; ring⟩
    rcases smaller ha hb h with hs|hs
    · apply down
      apply ih _ _ (hx.mul hp)
      change ((⟨a,b⟩:G)*p).re.natAbs + ((⟨a,b⟩:G)*p).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega
    · apply up
      apply ih _ _ (hx.mul hi)
      change ((⟨a,b⟩:G)*(p-1)).re.natAbs +
        ((⟨a,b⟩:G)*(p-1)).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega

theorem fifth_unit (x : QuadraticAlgebra ℤ 1 1) (hx : IsUnit x) :
    ∃ (a : Fin 5) (z : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = z^5 :=
  good_unit x hx

theorem extract_bezout {R : Type*} [CommRing R] [IsDomain R] {x y b : R}
    (hc : IsCoprime x y) (he : x*y=b^5)
    (hb : ∃ d : R, d ∣ x ∧ d ∣ b ∧ ∃ m n : R, d = m*x+n*b) :
    ∃ d : R, ∃ u : R, IsUnit u ∧ d^5*u = x := by
  obtain ⟨d,hx,hb,m,n,hd⟩ := hb
  have h1 : d^5 ∣ x := by
    have hp : IsCoprime (d^5) y :=
      (hc.of_isCoprime_of_dvd_left hx).pow_left
    apply hp.dvd_of_dvd_mul_right
    rw [he]
    exact pow_dvd_pow_of_dvd hb 5
  have h2 : x ∣ d^5 := by
    have hm : x ∣ d - n*b := by rw [hd,add_sub_cancel_right]; exact dvd_mul_left _ _
    have hn : x ∣ (n*b)^5 := by rw [mul_pow, ← he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left hn).mp (hm.trans (sub_dvd_pow_sub_pow d (n*b) 5))
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h1 h2
  exact ⟨d,u,u.isUnit,hu⟩

theorem twist
    (x : QuadraticAlgebra ℤ 1 1) (hc : IsCoprime x (star x))
    (b : ℤ) (hb : x.norm = b^5) :
    ∃ (a : Fin 5) (β : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = β^5 := by
  have he : x * star x = (algebraMap ℤ (QuadraticAlgebra ℤ 1 1) b)^5 := by
    rw [← algebraMap_norm_eq_mul_star, hb, map_pow]
  obtain ⟨d,u,hu,hdu⟩ := extract_bezout hc he (F513Golden.bezout _ _)
  obtain ⟨a,z,hz⟩ := fifth_unit u hu
  exact ⟨a,d*z,by rw [←hdu,mul_assoc,hz,mul_pow]⟩



-- Coordinates for a fifth power in the golden basis.
private lemma coords (a b : ℤ) :
    ((⟨a,b⟩:G)^5).re = F false a b ∧
    ((⟨a,b⟩:G)^5).im = 5*(a^4*b + 2*a^3*b^2 + 4*a^2*b^3 + 3*a*b^4 + b^5) := by
  simp only [F,pow_succ,pow_zero,one_mul,re_mul,im_mul]
  constructor <;> ring

private lemma finish (r : Fin 5) (a b : ℤ) (hl : 1 < (a*a+a*b-b*b).natAbs)
    (hu : (a*a+a*b-b*b).natAbs < 2^46)
    (he : ((p-1)^r.val * (⟨a,b⟩:G)^5).im = 2) : False := by
  obtain ⟨hr,hi⟩ := coords a b
  have rot : (b*b+b*(-a)-(-a)*(-a)).natAbs = (a*a+a*b-b*b).natAbs := by
    rw [show b*b+b*(-a)-(-a)*(-a) = -(a*a+a*b-b*b) by ring,Int.natAbs_neg]
  fin_cases r
  · change ((p-1)^0 * (⟨a,b⟩:G)^5).im = 2 at he
    rw [show (p-1)^0 = (⟨1,0⟩:G) by decide,im_mul,hr,hi] at he
    simp only [one_mul,zero_mul,add_zero] at he
    omega
  · change ((p-1)^1 * (⟨a,b⟩:G)^5).im = 2 at he
    rw [show (p-1)^1 = (⟨-1,1⟩:G) by decide,im_mul,hr,hi] at he
    refine no_quintic (k := false) a b ?_ hl hu
    simp only [F] at he ⊢
    linarith only [he]
  · change ((p-1)^2 * (⟨a,b⟩:G)^5).im = 2 at he
    rw [show (p-1)^2 = (⟨2,-1⟩:G) by decide,im_mul,hr,hi] at he
    refine no_quintic (k := true) b (-a) ?_ (by rwa [rot]) (by rwa [rot])
    simp only [F] at he ⊢
    linarith only [he]
  · change ((p-1)^3 * (⟨a,b⟩:G)^5).im = 2 at he
    rw [show (p-1)^3 = (⟨-3,2⟩:G) by decide,im_mul,hr,hi] at he
    refine no_quintic (k := true) a b ?_ hl hu
    simp only [F] at he ⊢
    linarith only [he]
  · change ((p-1)^4 * (⟨a,b⟩:G)^5).im = 2 at he
    rw [show (p-1)^4 = (⟨5,-3⟩:G) by decide,im_mul,hr,hi] at he
    refine no_quintic (k := false) b (-a) ?_ (by rwa [rot]) (by rwa [rot])
    simp only [F] at he ⊢
    linarith only [he]

theorem no_five {x y : ℕ} (hx : 1 < x) (hu : x < 2^46) (he : x^5+5 = y^2) : False := by
  have hc := (sqfree_gap hx (by decide) (by decide) (by decide +kernel) he).1
  have h2 : ¬ 2 ∣ x^5 := by
    intro h
    obtain ⟨k,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow h
    have ht : 8 ∣ (2*k)^5 := by rw [mul_pow]; exact dvd_mul_of_dvd_left (by decide) _
    have h8 : y^2 % 8 = 5 := by omega
    rw [Nat.pow_mod] at h8
    exact (by decide : ∀ i : Fin 8, i.val^2 % 8 ≠ 5) ⟨_,Nat.mod_lt y (by decide)⟩ h8
  have h20 : Nat.Coprime (x^5) 20 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right 2).mul_right hc
  have hZ : IsCoprime ((x:ℤ)^5) (20:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_pow,Int.natAbs_natCast]
    exact h20
  let z : G := ⟨(y:ℤ)-1,2⟩
  have hn : z.norm = (x:ℤ)^5 := by
    have he' : (x:ℤ)^5 + 5 = (y:ℤ)^2 := by exact_mod_cast he
    simp only [z,norm_def]
    linarith only [he']
  have hp : z*star z = algebraMap ℤ G ((x:ℤ)^5) := by
    rw [← algebraMap_norm_eq_mul_star,hn]
  have hd : (z-star z)^2 = algebraMap ℤ G 20 := by
    ext <;> simp [z,sq]
  have hcop : IsCoprime z (star z) := by
    have h := hZ.map (algebraMap ℤ G)
    rw [← hp, ← hd] at h
    obtain ⟨u,v,h⟩ := h
    refine ⟨u*star z+v*(z-star z),-v*(z-star z),?_⟩
    linear_combination h
  obtain ⟨r,w,hw⟩ := twist z hcop x hn
  have hz : (p-1)^r.val*w^5 = z := by
    rw [← hw,mul_comm, mul_assoc]
    change z*(p^r.val*(p-1)^r.val) = z
    rw [← mul_pow,pinv,one_pow,mul_one]
  have hN := congrArg (fun t : G => t.norm) hz
  have hpN : (p-1).norm = -1 := by decide
  simp only [map_mul,map_pow,hpN,hn] at hN
  have hN' := congrArg Int.natAbs hN
  simp only [Int.natAbs_mul,Int.natAbs_pow, Int.natAbs_neg,Int.natAbs_one,
    one_pow,one_mul,Int.natAbs_natCast] at hN'
  have heq : w.norm.natAbs = x := Nat.pow_left_injective (by decide : 5 ≠ 0) hN'
  obtain ⟨a,b⟩ := w
  simp only [norm_def,one_mul] at heq
  exact finish r a b (by rwa [heq]) (by rwa [heq]) (by rw [hz])

end PowerPlus.Golden
