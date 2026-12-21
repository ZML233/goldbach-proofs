import Conjectures.Erdos.Oai14Emw.CertBase
import Conjectures.Erdos.Oai14OrderTriple

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

noncomputable section

def mark {K : Type} [Field K] (n : ℕ) (i t : K) (j : Bool) : K :=
  i * ((n : K) + ε j * t) / 2

def pace (j : Bool) : ℝ := if j then 0.29349 else 0.10754

def pay (p : ℕ) (m : ℝ) (j : Bool) : ℝ :=
  4 * rateD j + (m-2) * pace j - (if p = 3 then 7/78 else 0)

def income (n b : ℕ) (p : Nat.Primes) : ℝ :=
  0.17311 * (n.factorization p.val : ℝ) + 0.026 * (b.factorization p.val : ℝ)
    - (if p.val = 2 then 2/13 else 0) - (if p.val = 3 then 7/78 else 0)

end

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

theorem markGood {n : ℕ} (hn : 2 < n) {i x y w : Qbar}
    (hi : i^2 = -1) (hx : x^2 = (n : Qbar) + 2) (hy : y^2 = (n : Qbar) - 2)
    (hw : hex.Root w) (j : Bool) :
    mark n i (x*y) j ≠ 0 ∧
    ∀ u : Qbar, u^3 = mark n i (x*y) j →
      Nonrational w u ∧ Quadratic.Found (Quadratic.slope w u) := by
  let z := ε j * y
  have hz : z^2 = (n : Qbar) - 2 := by
    unfold z
    rw [mul_pow, show (ε j : Qbar)^2 = 1 by cases j <;> norm_num [ε], one_mul, hy]
  have hprod : (x+z)*(x-z) = 4 := by
    rw [← sq_sub_sq, hx, hz]
    ring
  have hiv : i ≠ 0 := by
    intro he
    rw [he] at hi
    norm_num at hi
  have hsum : x+z ≠ 0 :=
    (mul_ne_zero_iff.mp (hprod ▸ (show (4 : Qbar) ≠ 0 by norm_num) :
      (x+z)*(x-z) ≠ 0)).1
  have hrel : mark n i (x*y) j * (x-z) = i*(x+z) := by
    have he : mark n i (x*y) j = i*((n : Qbar) + x*z)/2 := by
      unfold mark z
      ring
    rw [he]
    linear_combination (i*z/2)*hx - (i*x/2)*hz
  have hm : mark n i (x*y) j ≠ 0 :=
    (mul_ne_zero_iff.mp (hrel.symm ▸ mul_ne_zero hiv hsum :
      mark n i (x*y) j * (x-z) ≠ 0)).1
  refine ⟨hm, ?_⟩
  intro u hu
  have hn' : 2 < (n : ℤ) := by exact_mod_cast hn
  have hxy : ((n : ℤ)+2)^2 ≠ ((n : ℤ)-2)^2 := by
    intro h
    linarith only [h, hn']
  have hx4 : x^4 = (Int.cast (((n : ℤ)+2)^2) : Qbar) := by
    rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, hx]
    norm_cast
  have hz4 : z^4 = (Int.cast (((n : ℤ)-2)^2) : Qbar) := by
    rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, hz]
    norm_cast
  exact Quadratic.fourth_mark hw hxy hx4 hz4 hi (by rw [hu, hrel]) (hu ▸ hm)

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private lemma archMarkNorm {n : ℕ} (hn : (2 : ℝ) ≤ n) {i t : ℂ}
    (hi : i^2 = -1) (ht : t^2 = (n : ℂ)^2 - 4) (j : Bool) :
    ‖mark n i t j‖ ≤ n := by
  have hi' : ‖i‖ = 1 := by
    have h : ‖i‖^2 = 1 := by rw [← norm_pow, hi, norm_neg, norm_one]
    nlinarith only [h, norm_nonneg i]
  have ht' : ‖t‖ ≤ (n : ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg n)
    have he : (n : ℂ)^2 - 4 = (((n : ℝ)^2 - 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [← norm_pow, ht, he, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith only [hn] : 0 ≤ (n : ℝ)^2 - 4)]
    linarith
  have he : ‖(ε j : ℂ)‖ = 1 := by cases j <;> simp [ε]
  rw [mark, norm_div, norm_mul, hi', one_mul, Complex.norm_ofNat]
  have h := norm_add_le (n : ℂ) (ε j * t)
  rw [Complex.norm_natCast, norm_mul, he, one_mul] at h
  linarith only [h, ht']

private lemma archMarkProd {n : ℕ} {i t : ℂ} (hi : i^2 = -1) (ht : t^2 = (n : ℂ)^2 - 4) :
    ‖mark n i t true‖ * ‖mark n i t false‖ = 1 := by
  have h : mark n i t true * mark n i t false = -1 := by
    calc
      _ = i^2 * ((n : ℂ)^2 - t^2) / 4 := by simp [mark, ε]; ring
      _ = -1 := by rw [hi, ht]; ring
  rw [← norm_mul, h, norm_neg, norm_one]

private lemma archEstimate {n a b : ℝ} (hn : 2^18 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hal : a ≤ n) (hbl : b ≤ n) (hab : a*b = 1) :
    log (a^(2/3:ℝ) + 1) / 2 + log (b^(2/3:ℝ) + 1) / 2 ≤ 2 * (log n / 6 + 1/2000) := by
  let u := a^(2/3:ℝ)
  let v := b^(2/3:ℝ)
  let N := n^(2/3:ℝ)
  have hn' : 0 < n := by linarith only [hn]
  have hu : 0 ≤ u := rpow_nonneg ha _
  have hv : 0 ≤ v := rpow_nonneg hb _
  have hN : 1500 ≤ N := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1500) (rpow_nonneg hn'.le _) (by decide : 3 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
    nlinarith only [hn]
  have h1 : 0 < N := by linarith only [hN]
  have hUV : u*v = 1 := by
    dsimp [u, v]
    rw [← mul_rpow ha hb, hab, Real.one_rpow]
  have hV : (u+1)*(v+1) ≤ N * (1+1/500) := by
    by_cases hlu : u ≤ 1
    · have hvn : v ≤ N := rpow_le_rpow hb hbl (by norm_num)
      linarith only [hUV, hlu, hvn, hN]
    · have hv1 : v ≤ 1 := by
        by_contra hv1
        nlinarith only [hUV, hlu, hv1]
      have hun : u ≤ N := rpow_le_rpow ha hal (by norm_num)
      linarith only [hUV, hv1, hun, hN]
  have hlog := Real.log_le_log (by positivity : 0 < (u+1)*(v+1)) hV
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h1.ne' (by norm_num),
      Real.log_rpow hn'] at hlog
  change log (u+1)/2 + log (v+1)/2 ≤ _
  linarith only [hlog, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+1/500)]

theorem archBound {n : ℕ} (hn : Big n) {i t : ℂ}
    (hi : i^2 = -1) (ht : t^2 = (n : ℂ)^2 - 4) :
    (∑ j : Bool, termInfinity (mark n i t j) 1) ≤ 2 * (log n / 6 + 1/2000) := by
  have hn' : (2 : ℝ)^18 ≤ n := by unfold Big at hn; exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ n := by linarith only [hn']
  rw [Fintype.sum_bool]
  simp only [termInfinity, norm_one, Real.one_rpow]
  exact archEstimate hn' (norm_nonneg _) (norm_nonneg _) (archMarkNorm hn2 hi ht true)
    (archMarkNorm hn2 hi ht false) (archMarkProd hi ht)

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private theorem twoOffer (s : ℝ) : Offer s 0 (-1) .D 2 (-(2/13)) := by
  apply Offer.fourthZero le_rfl
  intro δ hδ
  rw [atTwo_zero s 0 δ le_rfl]
  have h₁ : joint (1/2) 0 0 δ = min 0 (δ+1/2) := by
    unfold joint
    ring_nf
    simp
    rw [← min_assoc, min_eq_left zero_le_one]
  have h₂ : upper (1/4) 0 0 δ = min (1/4) (max (-δ) 0) := by
    unfold upper
    simp only [zero_mul, zero_add, zero_sub, zero_div, sub_zero]
    exact min_eq_left (le_trans (min_le_left _ _) (le_add_of_nonneg_right
      (le_min (by norm_num) (le_max_right _ _))))
  rw [h₁, h₂]
  rcases le_total δ (-(1/2)) with h | h
  · rw [min_eq_left (show (1:ℝ)/4 ≤ max (-δ) 0 from
        le_trans (by linarith only [h]) (le_max_left _ _))]
    have he : -(1/2 : ℝ) ≤ min 0 (δ+1/2) := le_min (by norm_num) (by linarith only [hδ])
    linarith only [he]
  · rw [min_eq_left (show 0 ≤ δ+1/2 by linarith only [h])]
    have he : (0:ℝ) ≤ min (1/4) (max (-δ) 0) := le_min (by norm_num) (le_max_right _ _)
    linarith only [he]

private theorem twoUnit {p : ℕ} [Fact p.Prime] {n x : PadicAlgCl p}
    (hn : VExact p n 0) (he : x^2 - n*x = -1) : VExact p x 0 := by
  simp only [VExact, neg_zero, Real.rpow_zero] at hn ⊢
  have h₁ := IsUltrametricDist.norm_add_le_max (n*x) (-1)
  rw [show n*x + -1 = x^2 by linear_combination -he, norm_pow, norm_mul, hn, one_mul,
    norm_neg, norm_one] at h₁
  have h₂ := IsUltrametricDist.norm_add_le_max (x^2) (-(n*x))
  rw [← sub_eq_add_neg, he, norm_neg, norm_one, norm_pow, norm_neg, norm_mul, hn, one_mul] at h₂
  have hle : ‖x‖ ≤ 1 := by
    by_contra! h
    rw [max_eq_left h.le] at h₁
    nlinarith only [h, h₁]
  exact le_antisymm hle (h₂.trans (max_le
    (by nlinarith only [norm_nonneg x, hle]) le_rfl))

private theorem twoUnramified {p : ℕ} [Fact p.Prime] (hp : p = 2) {n : ℕ}
    (ho : n % 2 = 1) {x : PadicAlgCl p} (he : x^2 - n*x = -1) : JExact x 0 0 := by
  have hn : VExact p (n : PadicAlgCl p) 0 := by
    have h := VExact.natCast (p := p) (n := n) (by omega)
    rwa [multiplicity_eq_zero_of_not_dvd (show ¬ p ∣ n by rw [hp]; omega), Nat.cast_zero] at h
  have hx := twoUnit hn he
  have hv : VExact p (2 : PadicAlgCl p) 1 := by simpa only [ite_eq_left hp] using VExact.two (p := p)
  have hcoef : VExact p ((n : ℂ_[p]) - 2 * x) 0 := by
    have h := hn.sub_of_lt (hv.mul hx).bound (show (0:ℝ) < 1+0 by norm_num)
    simpa only [PadicComplex.coe_eq, map_sub, map_mul, map_natCast, map_ofNat] using h.coe
  refine ⟨hx, ?_⟩
  intro j
  have hxx := j.proxy hx.bound
  have hsub := ((j.proxy_nat n).mul hxx).sub (hxx.mul hxx)
  rw [show (n : PadicAlgCl p)*x - x*x = 1 by linear_combination -he] at hsub
  have hu := (hsub.der_iff le_rfl).mp (by simpa using (JExact.one (p := p)).der j)
  have hprod : VBound p (((n : ℂ_[p]) - 2 * x) * j.D x) 0 := by
    simp only [mul_zero, add_zero, PadicComplex.coe_natCast] at hu
    convert hu using 1
    ring
  simpa only [mul_div_cancel_left₀ _ hcoef.ne, sub_zero] using hprod.div hcoef

private theorem twoMarkJet {p : ℕ} [Fact p.Prime] (hp : p = 2) {n : ℕ}
    (ho : n % 2 = 1) {i t : PadicAlgCl p} (hi : i^2 = -1)
    (ht : t^2 = (n : PadicAlgCl p)^2 - 4) (j : Bool) :
    JExact (mark n i t j) 0 (-1) := by
  have hu : JExact (i^2) 0 (0-0) := by rw [hi, sub_zero]; exact JExact.one.neg
  have hv : VExact p ((2:ℕ) : PadicAlgCl p) 1 := by
    simpa only [Nat.cast_ofNat, ite_eq_left hp] using VExact.two (p := p)
  have hix : JExact i 0 (-1) := by
    simpa using JExact.of_pow (d := 0) hu hv
  have he : (((n : PadicAlgCl p) + ε j * t) / 2)^2 -
      n * (((n : PadicAlgCl p) + ε j * t) / 2) = -1 := by
    cases j <;> simp only [ε, ite_true, Bool.false_eq_true, ite_false] <;>
      linear_combination ht/4
  have hh := hix.mul (twoUnramified hp ho he)
  rw [mark, mul_div_assoc]
  simpa using hh

theorem twoLocal {p : ℕ} [Fact p.Prime] (hp : p = 2) {n : ℕ} (ho : n % 2 = 1)
    {w i t : PadicAlgCl p} (hw : hex.Root w) (hi : i^2 = -1)
    (ht : t^2 = (n : PadicAlgCl p)^2 - 4) (j : Bool) :
    OrderTriple.Local .D w (mark n i t j) 1 (-(2/13)) := by
  have ha := twoMarkJet hp ho hi ht j
  apply local_zeros ha.val VExact.one
  intro u hu
  rw [div_one] at hu
  refine net_off (m := 0) (D := 1) (d := -1) hw ?_ ?_ ?_ ?_ ?_
  · rw [hu, zero_sub]
    exact ha
  · intro hp3
    omega
  · norm_num [vd, wild, Shape.n, hp]
  · norm_num [vd, wild, Shape.n, hp]
  · rw [hp]
    exact twoOffer

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private theorem jet_odd_root {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {m : ℕ} (hm : 0 < m) (hs : Strong m) {t : PadicAlgCl p} (ht : t^2 = m) :
    JBound t 0 0 := by
  by_cases hpm : p ∣ m
  · have hpr : p.Prime := Fact.out
    have hk : 2 ≤ m.factorization p :=
      (hpr.pow_dvd_iff_le_factorization hm.ne').mp (hs p hpr hpm)
    have hkr : (2 : ℝ) ≤ m.factorization p := by exact_mod_cast hk
    have hq : JExact (t^2) (m.factorization p) ((m.factorization p : ℝ)-1) := by
      rw [ht]
      simpa only [Int.cast_natCast] using int_jet (p := p) (X := (m : ℤ)) (m := m) rfl hm
    have htwo : VExact p ((2 : ℕ) : PadicAlgCl p) 0 := by
      simpa only [Nat.cast_ofNat] using two_unit hp
    have hrt := hq.of_pow htwo
    rw [Nat.cast_ofNat] at hrt
    exact hrt.bound.mono (by linarith only [hkr]) (by linarith only [hkr])
  · have hq : JExact (t^2) 0 0 := by
      rw [ht]
      simpa only [Int.cast_natCast] using int_unit (p := p) (X := (m : ℤ)) (m := m) rfl hm hpm
    exact (square_unit hq hp).bound

private theorem jet_odd_unit {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p}
    (hx : JBound x 0 0) (hy : JBound y 0 0) (he : x*y = -1) : JExact x 0 0 := by
  refine hx.exact ?_
  have ha := hx.val
  have hb := hy.val
  unfold VBound at ha hb
  unfold VExact
  simp only [neg_zero, Real.rpow_zero] at ha hb ⊢
  have hmul := congrArg norm he
  rw [norm_mul, norm_neg, norm_one] at hmul
  exact le_antisymm ha (hmul.symm.le.trans (mul_le_of_le_one_right (norm_nonneg _) hb))

theorem oddJet {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {n : ℕ} (hn : 2 < n)
    (hsm : Strong ((n-2)*(n+2))) {i t : PadicAlgCl p} (hi : i^2 = -1)
    (ht : t^2 = (n : PadicAlgCl p)^2 - 4) (j : Bool) :
    JExact (mark n i t j) 0 0 := by
  have hm : 0 < (n-2)*(n+2) := Nat.mul_pos (by omega) (by omega)
  have htj : JBound t 0 0 := by
    apply jet_odd_root hp hm hsm
    rw [ht, Nat.cast_mul, Nat.cast_sub hn.le, Nat.cast_add]
    push_cast
    ring
  have h2 : JExact (2 : PadicAlgCl p) 0 0 := by
    have hh := (JBound.natCast (p := p) 2)
    rw [Nat.cast_ofNat] at hh
    exact hh.exact (two_unit hp)
  have hu (k : Bool) : JBound (mark n i t k) 0 0 := by
    have hε : JBound (ε k*t) 0 0 := by
      cases k
      · simpa only [ε, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] using htj.neg
      · simpa only [ε, ↓reduceIte, one_mul] using htj
    have hj := (((i_jet hi hp).bound.mul ((JBound.natCast n).add hε)).div h2)
    simpa only [mark, zero_add, neg_zero, mul_zero, sub_zero, min_self] using hj
  refine jet_odd_unit (hu j) (hu (!j)) ?_
  cases j <;> simp only [mark, ε, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    linear_combination ((n : PadicAlgCl p)^2 - t^2) / 4 * hi + (1/4 : PadicAlgCl p) * ht
end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private lemma lc_factor {p : ℕ} [Fact p.Prime] {n : ℕ} {i t : PadicAlgCl p}
    (hi : i^2 = -1) (ht : t^2 = (n : PadicAlgCl p)^2 - 4) (j : Bool) :
    (mark n i t j)^2 - 1 = i * n * mark n i t j := by
  have he : (ε j : PadicAlgCl p)^2 = 1 := by cases j <;> norm_num [ε]
  unfold mark
  calc
    _ = i * n * (i * ((n : PadicAlgCl p) + ε j * t) / 2) +
        i^2 * ((ε j)^2 * t^2 - (n : PadicAlgCl p)^2) / 4 - 1 := by ring
    _ = _ := by rw [he, ht, hi]; ring

private lemma lc_sum {p : ℕ} [Fact p.Prime] {n : ℕ} {i t : PadicAlgCl p} :
    mark n i t true + mark n i t false = i * n := by
  change i * ((n : PadicAlgCl p) + 1*t) / 2 + i * (n + (-1)*t) / 2 = i * n
  ring

private lemma lc_exact {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {n : ℕ} (hn : 2 < n)
    {i : PadicAlgCl p} (hi : i^2 = -1) :
    JExact (i * (n : PadicAlgCl p)) (n.factorization p : ℝ) ((n.factorization p : ℝ) - 1) := by
  have hz : JExact (n : PadicAlgCl p) (n.factorization p : ℝ)
      ((n.factorization p : ℝ) - 1) := by
    rw [Nat.factorization_def n (Fact.out : Nat.Prime p)]
    exact JExact.natCast (by omega)
  have hI : JExact i 0 (0 - 1) := (i_jet hi hp).mono (by norm_num)
  simpa only [zero_add] using hI.mul_loss hz

theorem signedContact {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {n : ℕ} (hn : 2 < n)
    (hm : 2 ≤ n.factorization p) {i t : PadicAlgCl p} (hi : i^2 = -1)
    (ht : t^2 = (n : PadicAlgCl p)^2 - 4)
    (hj : ∀ j : Bool, JExact (mark n i t j) 0 0) :
    ∃ s : Bool, ∀ j : Bool, JBound (mark n i t j - ε (if j then s else !s))
      (n.factorization p : ℝ) ((n.factorization p : ℝ)-1) := by
  have hs := lc_exact hp hn hi
  have ha : JExact (mark n i t true) 0 (0 - 1) := (hj true).mono (by norm_num)
  have hm0 : (0 : ℝ) < (n.factorization p : ℝ) := by exact_mod_cast (show 0 < n.factorization p by omega)
  have hsq : JExact ((mark n i t true)^2 - 1) (n.factorization p : ℝ)
      ((n.factorization p : ℝ)-1) := by
    rw [lc_factor hi ht]
    simpa only [add_zero] using hs.mul_loss ha
  have h := hsq.peel_sq_one (two_unit hp) hm0 (by rw [sub_zero]; exact hm0.le)
  simp only [sub_zero] at h
  rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
  · refine ⟨true, ?_⟩
    intro j
    cases j
    · change JBound (mark n i t false - (-1)) _ _
      rw [show mark n i t false - (-1) = i * n - (mark n i t true - 1) by
        rw [← lc_sum (t := t)]; ring]
      exact hs.bound.sub h1.bound
    · exact h1.bound
  · refine ⟨false, ?_⟩
    intro j
    cases j
    · change JBound (mark n i t false - 1) _ _
      rw [show mark n i t false - 1 = i * n - (mark n i t true + 1) by
        rw [← lc_sum (t := t)]; ring]
      exact hs.bound.sub h2.bound
    · change JBound (mark n i t true - (-1)) _ _
      rw [sub_neg_eq_add]
      exact h2.bound

theorem quietLocal {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {n : ℕ} (hn : 2 < n)
    (hpn : ¬ p ∣ n) {w i t : PadicAlgCl p} (hw : hex.Root w) (hi : i^2 = -1)
    (ht : t^2 = (n : PadicAlgCl p)^2 - 4) (j : Bool) (hu : JExact (mark n i t j) 0 0) :
    OrderTriple.Local .D w (mark n i t j) 1 (-(if p = 3 then 7/78 else 0)) := by
  refine local_zeros hu.val VExact.one ?_
  intro u h
  rw [div_one] at h
  have hj : JExact (u^3) 0 0 := h.symm ▸ hu
  by_cases h3 : p = 3
  · have hs := (lc_exact hp hn hi).val
    rw [Nat.factorization_eq_zero_of_not_dvd hpn, Nat.cast_zero] at hs
    have ht' : VExact p ((u^3)^2 - (1 : PadicAlgCl p)^2) 0 := by
      rw [h, one_pow, lc_factor hi ht]
      simpa only [add_zero] using hs.mul hu.val
    have hh := (unit_add_sub hj JExact.one ht').2.val
    rw [ite_eq_left h3, ← neg_div]
    exact net_at_three .D h3 hw hj le_rfl hh
  · rw [ite_eq_right h3, neg_zero]
    exact net_unit .D h3 hw hj

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private lemma offer_step (j : Bool) :
    ∃ u : ℝ, 0 ≤ u ∧ 2*u ≤ 1 ∧ pace j ≤ gainD (fee j) u 1 1 := by
  cases j
  · exact ⟨0.34, by norm_num, by norm_num, le_trans (by norm_num [pace]) rowD1long.le⟩
  · exact ⟨0.50, by norm_num, by norm_num, le_trans (by norm_num [pace]) rowD1short.le⟩

private lemma offer_start (j : Bool) :
    ∃ w : ℝ, 0 ≤ w ∧ 2*w ≤ 2 ∧ 4 * rateD j ≤ gainD (fee j) w 2 1 := by
  cases j
  · exact ⟨0.58, by norm_num, by norm_num, le_trans (by norm_num [rateD]) rowD4long.le⟩
  · exact ⟨0.77, by norm_num, by norm_num, le_trans (by norm_num [rateD]) rowD4short.le⟩

private lemma offer_away (p : ℕ) (j : Bool) {m : ℝ} (hm : 2 ≤ m) :
    Offer (fee j) m (m-1) .D p (4 * rateD j + (m-2) * pace j) := by
  obtain ⟨w, hw, hw', hs⟩ := offer_start j
  obtain ⟨u, hu, hu', ht⟩ := offer_step j
  have hx := sub_nonneg.mpr hm
  refine Offer.isoD (add_nonneg hw (mul_nonneg hx hu)) ?_
  have h := gainD_inc (s := fee j) (d := 1) hw hw' hu hu' hx
  rw [show 2 + (m-2) = m by ring, show 1 + (m-2) = m-1 by ring] at h
  exact (add_le_add hs (mul_le_mul_of_nonneg_left ht hx)).trans h

private lemma offer_three (j : Bool) {m : ℝ} (hm : 2 ≤ m) :
    Offer (fee j) (contact3 j m) (der3 j m) .D 3
      (4 * rateD j + (m-2) * pace j - 7/78 - extra j) := by
  obtain ⟨u, hu, hu', ht⟩ := offer_step j
  have hx := sub_nonneg.mpr hm
  have c : contact3 j 2 + (m-2) = contact3 j m := by unfold contact3; ring
  have d : contact3 j 2 - 1 + (m-2) = der3 j m := by rw [der3_eq j hm, ← c]; ring
  refine Offer.three (add_nonneg le_rfl (mul_nonneg hx hu)) ?_ ?_
  · have h0 := contact3_nonneg j (b := 2) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hu' hx
    linarith only [h0, c, hh]
  · have h := atThree_inc (fee j) 0 (contact3 j 2) (contact3 j 2 - 1) hu hu' hx
    rw [c, d] at h
    refine le_trans ?_ h
    linarith only [three_D4 j, mul_le_mul_of_nonneg_left ht hx]

theorem offerLocal {p : ℕ} [Fact p.Prime] {m : ℝ} (hm : 2 ≤ m)
    {j : Bool} {w a : PadicAlgCl p} (hw : hex.Root w) (hu : VExact p a 0)
    (hc : JBound (a - ε j) m (m-1)) :
    OrderTriple.Local .D w a 1 (pay p m j) := by
  refine local_zeros hu VExact.one ?_
  intro z hz
  rw [div_one] at hz
  have h : JBound (z^3 - ε j) m (m-1) := by rw [hz]; exact hc
  by_cases hp : p = 3
  · have hs := active3 hp hw (by linarith only [hm]) (fun _ => hm) h (offer_three j hm)
    rw [sub_add_cancel] at hs
    simpa only [pay, ite_eq_left hp] using hs
  · have hs := active_large hp hw (by linarith only [hm]) h (offer_away p j hm)
    simpa only [pay, ite_eq_right hp, sub_zero] using hs

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

theorem incomeSum {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    HasPrimeSum (income n b)
      (0.17311 * log n + 0.026 * log b - 2/13 * log 2 - 7/78 * log 3) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hn' := (HasPrimeSum.factorization x.succ).const_mul 0.17311
  have hb' := (HasPrimeSum.factorization y.succ).const_mul 0.026
  have h₂ := HasPrimeSum.single Nat.prime_two (2/13)
  have h₃ := HasPrimeSum.single Nat.prime_three (7/78)
  simp only [Nat.cast_ofNat] at h₂ h₃
  exact (((hn'.add hb').sub h₂).sub h₃).congr (fun _ => rfl)

theorem closeHeight {n a b : ℕ} (hn : 2 < n) (ha : 0 < a) (hb : 0 < b)
    (he : n = a^2*b^3)
    (hu : Big n → primeSum (income n b) ≤ log n / 6 + 1/2000 + log 3/4 + phiD) :
    Apex n b := by
  have hn' : 0 < n := by omega
  have hbn : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hb' := log_nonneg hbn
  by_cases h : Big n
  · have hinc := hu h
    rw [(incomeSum hn' hb).eq] at hinc
    have hlog : log (n : ℝ) + 4 * log (b : ℝ) < 51 * log 2 := by
      linarith only [hinc, phiD_lt, hb', log_two_gt_d9, log_three_lt_d9]
    have hreal : (n : ℝ) * (b : ℝ)^4 < (2:ℝ)^51 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
      norm_num only [Nat.cast_ofNat]
      exact hlog
    unfold Apex
    exact_mod_cast hreal
  · have hsmall : n < 2^18 := Nat.lt_of_not_ge h
    have hpow : b^3 ≤ n := by
      rw [he]
      exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
    have hb6 : b < 2^6 := (Nat.pow_lt_pow_iff_left (n := 3) (by decide)).mp
      (hpow.trans_lt hsmall)
    unfold Apex
    exact (Nat.mul_le_mul hsmall.le (Nat.pow_le_pow_left hb6.le 4)).trans_lt (by decide)

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private theorem markMap {K : Type} [Field K] [CharZero K] (n : ℕ) (i t : Qbar)
    (j : Bool) (σ : Qbar →+* K) :
    σ (mark n i t j) = mark n (σ i) (σ t) j := by
  cases j <;> simp [mark, ε, map_ofNat]

theorem strong_mul {x y : ℕ} (hx : Strong x) (hy : Strong y) : Strong (x*y) := by
  intro p hpr hpd
  rcases hpr.dvd_mul.mp hpd with hi | hi
  · exact dvd_mul_of_dvd_left (hx _ hpr hi) _
  · exact dvd_mul_of_dvd_right (hy _ hpr hi) _

private theorem oddIncome {n b : ℕ} (hn : 2 < n) (hs : Strong n)
    (hprod : Strong ((n-2)*(n+2))) (p : Nat.Primes) (h2 : p.val ≠ 2)
    (hf : 3 * b.factorization p.val ≤ n.factorization p.val)
    {w i t : PadicAlgCl p.val} (hw : hex.Root w)
    (hi : i^2 = -1) (ht' : t^2 = (n : PadicAlgCl p.val)^2 - 4) :
    ∃ d : Bool → ℝ, (∀ j, OrderTriple.Local .D w (mark n i t j) 1 (d j)) ∧
      2 * income n b p ≤ ∑ j : Bool, d j := by
  have hj := oddJet h2 hn hprod hi ht'
  by_cases hpn : p.val ∣ n
  · have hm : 2 ≤ n.factorization p.val :=
      (p.property.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (hs _ p.property hpn)
    obtain ⟨s, hc⟩ := signedContact h2 hn hm hi ht' hj
    have hm' : (2 : ℝ) ≤ n.factorization p.val := by exact_mod_cast hm
    refine ⟨fun j => pay p.val (n.factorization p.val) (if j then s else !s),
      fun j => offerLocal hm' hw (hj j).val (hc j), ?_⟩
    have hl : (b.factorization p.val : ℝ) + 2 ≤ n.factorization p.val := by
      exact_mod_cast (show b.factorization p.val + 2 ≤ n.factorization p.val by omega)
    have hb' : 0 ≤ (b.factorization p.val : ℝ) := by positivity
    cases s <;> simp only [Fintype.sum_bool, income, pay, h2, rateD, pace,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
      linarith only [hl, hb']
  · refine ⟨fun _ => -(if p.val = 3 then 7/78 else 0),
      fun j => quietLocal h2 hn hpn hw hi ht' j (hj j), ?_⟩
    have hn0 := Nat.factorization_eq_zero_of_not_dvd hpn
    have hb0 : b.factorization p.val = 0 := by omega
    simp only [Fintype.sum_bool, income, hn0, hb0, h2, ite_false, Nat.cast_zero]
    linarith


private theorem markedComparison {n : ℕ} (hn : 2 < n) (hbig : Big n)
    (g : Nat.Primes → ℝ) (hfin : Function.HasFiniteSupport g)
    (paid : ∀ (p : Nat.Primes) (w i t : PadicAlgCl p.val),
      hex.Root w → i^2 = -1 → t^2 = (n : PadicAlgCl p.val)^2 - 4 →
      ∃ d : Bool → ℝ, (∀ j, OrderTriple.Local .D w (mark n i t j) 1 (d j)) ∧
        2 * g p ≤ ∑ j : Bool, d j) :
    primeSum g ≤ log n / 6 + 1/2000 + log 3/4 + phiD := by
  have cmp : Comparison .D :=
    Completion.Suffices.comparison (Realization.suffices_bound .D)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (by decide : 0 < 2)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((n : Qbar) + 2) (by decide : 0 < 2)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((n : Qbar) - 2) (by decide : 0 < 2)
  obtain ⟨w, hw⟩ := hex.exists_root Qbar
  have hxy : (x*y)^2 = (n : Qbar)^2 - 4 := by
    rw [mul_pow, hx, hy]
    ring
  have hmarks := markGood hn hi hx hy hw
  refine cmp w (mark n i (x*y)) (fun _ => 1) (log n / 6 + 1/2000) g hw
    (fun j => ⟨(hmarks j).1, one_ne_zero⟩) ?_ hfin ?_ ?_
  · intro j u hu
    rw [div_one] at hu
    exact (hmarks j).2 u hu
  · intro σ
    simp only [markMap, map_one, Fintype.card_bool, Nat.cast_ofNat]
    exact archBound hbig (by rw [← map_pow, hi, map_neg, map_one])
      (by rw [← map_pow, hxy, map_sub, map_pow, map_natCast, map_ofNat])
  · intro p σ
    simp only [markMap, map_one, Fintype.card_bool, Nat.cast_ofNat]
    exact paid p _ _ _ (hw.map σ) (by rw [← map_pow, hi, map_neg, map_one])
      (by rw [← map_pow, hxy, map_sub, map_pow, map_natCast, map_ofNat])

theorem height {n a b : ℕ} (hn : 2 < n) (ho : n % 2 = 1) (ht : Triple n)
    (ha : 0 < a) (hb : 0 < b) (he : n = a^2*b^3) : Apex n b := by
  refine closeHeight hn ha hb he ?_
  intro hbig
  refine markedComparison hn hbig _ (incomeSum (by omega : 0 < n) hb).fin ?_
  intro p w i t hw hi ht'
  have hf : n.factorization p.val = 2 * a.factorization p.val + 3 * b.factorization p.val := by
    rw [he, Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
  by_cases h2 : p.val = 2
  · refine ⟨fun _ => -(2/13), twoLocal h2 ho hw hi ht', ?_⟩
    have hpn : ¬p.val ∣ n := by rw [h2]; omega
    have hn0 := Nat.factorization_eq_zero_of_not_dvd hpn
    have hb0 : b.factorization p.val = 0 := by omega
    rw [Fintype.sum_bool, income, hn0, hb0, h2]
    norm_num
  exact oddIncome hn ht.2.1 (strong_mul ht.1 ht.2.2) p h2 (by omega) hw hi ht'

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

noncomputable def firstPay (m : ℕ) (j : Bool) : ℝ :=
  if m = 2 then 6/13 else
    4 * rateD j + (if j then 0.3065 else 0.3097) + ((m:ℝ)-3) * pace j

noncomputable def firstIncome (n : ℕ) (p : Nat.Primes) : ℝ :=
  0.17311 * (n.factorization p.val : ℝ)
    + (if p.val = 2 then 0.114 else 0) - (if p.val = 3 then 7/78 else 0)

def oneKeep (n : ℕ) : Bool :=
  let m := n*n - 1
  (n % 4 == 0) && rapid m wheel && rapid m large && side (n-1) && side (n+1) &&
    rapid (n+1) 96779

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private theorem tc_rad {p : ℕ} [Fact p.Prime] (hp : p = 2)
    {x r : PadicAlgCl p} {m : ℝ} (hm : 2 ≤ m)
    (hx : JExact x m (m-1)) (hr : r^2 - 1 = -(x * x)) :
    ∃ s : Bool, JBound (r - ε s) m (m-1) := by
  have h2 : VExact p (2 : PadicAlgCl p) 1 := by
    simpa only [ite_eq_left hp] using VExact.two (p := p)
  have hs : JExact (r^2 - 1) (m + m) (m + m - 1) := by
    rw [hr]
    exact (hx.mul_loss hx).neg
  have h := hs.peel_sq_one h2 (by linarith only [hm]) (by linarith only [hm])
  rcases h with ⟨h₁, _⟩ | ⟨h₂, _⟩
  · exact ⟨true, h₁.bound.mono (by linarith only [hm]) (by linarith only [hm])⟩
  · refine ⟨false, ?_⟩
    change JBound (r - (-1)) _ _
    rw [sub_neg_eq_add]
    exact h₂.bound.mono (by linarith only [hm]) (by linarith only [hm])

private theorem tc_align {p : ℕ} [Fact p.Prime] {m : ℝ} (hm : 0 < m)
    {a : PadicAlgCl p} {b : Bool} (hc : JBound (a - ε b) m (m-1)) :
    VExact p a 0 := by
  have hs : VExact p (ε b : PadicAlgCl p) 0 := by
    cases b
    · exact VExact.one.neg
    · exact VExact.one
  simpa only [add_sub_cancel] using hs.add_of_lt hc.val hm

theorem twoContact {p : ℕ} [Fact p.Prime] (hp : p = 2) {n : ℕ} (hn : 1 < n)
    (hm : 2 ≤ n.factorization p) {i t : PadicAlgCl p}
    (hi : i^2 = -1) (ht : t^2 = ((2*n : ℕ) : PadicAlgCl p)^2 - 4) :
    ∃ s : Bool, ∀ j : Bool,
      VExact p (mark (2*n) i t j) 0 ∧
      JBound (mark (2*n) i t j - ε (if j then s else !s))
        (n.factorization p : ℝ) ((n.factorization p : ℝ)-1) := by
  have hx : JExact (n : PadicAlgCl p) (n.factorization p : ℝ)
      ((n.factorization p : ℝ)-1) := by
    rw [Nat.factorization_def n (Fact.out : Nat.Prime p)]
    exact JExact.natCast (by omega)
  have hu : JExact (i^2) 0 (0-0) := by rw [hi, sub_zero]; exact JExact.one.neg
  have hv : VExact p ((2:ℕ) : PadicAlgCl p) 1 := by
    simpa only [Nat.cast_ofNat, ite_eq_left hp] using VExact.two (p := p)
  have hix : JExact i 0 (0-1) := by simpa using JExact.of_pow (d := 0) hu hv
  have hmx := hix.mul_loss hx
  rw [zero_add] at hmx
  have hr : (i*t/2)^2 - 1 = -((n : PadicAlgCl p)*n) := by
    rw [div_pow, mul_pow, hi, ht, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hm' : (2:ℝ) ≤ n.factorization p := by exact_mod_cast hm
  obtain ⟨s, hs⟩ := tc_rad hp hm' hx hr
  refine ⟨s, fun j => ?_⟩
  suffices hc : JBound (mark (2*n) i t j - ε (if j then s else !s))
      (n.factorization p : ℝ) ((n.factorization p : ℝ)-1) from
    ⟨tc_align (by linarith only [hm']) hc, hc⟩
  cases j
  · change JBound (mark (2*n) i t false - ε (!s)) _ _
    rw [show mark (2*n) i t false - ε (!s) = i*n - (i*t/2 - ε s) by
      cases s <;> simp [mark, ε] <;> ring]
    exact hmx.bound.sub hs
  · change JBound (mark (2*n) i t true - ε s) _ _
    rw [show mark (2*n) i t true - ε s = i*n + (i*t/2 - ε s) by
      simp only [mark, ε, ite_true, Nat.cast_mul, Nat.cast_ofNat]; ring]
    exact hmx.bound.add hs

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private lemma offer_one_step (j : Bool) :
    ∃ u : ℝ, 0 ≤ u ∧ 2*u ≤ 1 ∧ pace j ≤ gainD (fee j) u 1 1 := by
  cases j
  · exact ⟨0.34, by norm_num, by norm_num, le_trans (by norm_num [pace]) rowD1long.le⟩
  · exact ⟨0.50, by norm_num, by norm_num, le_trans (by norm_num [pace]) rowD1short.le⟩

private lemma offer_one_equal (s : ℝ) : Offer s 2 1 .D 2 (6 / 13) := by
  apply Offer.fourthZero (by norm_num)
  intro δ hδ
  rw [atTwo_zero _ _ _ (by norm_num)]
  have h₁ : joint (1/2) 0 2 δ = 1 := by
    unfold joint
    rw [min_eq_left (le_min (by linarith only [hδ])
      (le_min (by norm_num) (by linarith only [hδ])))]
    norm_num
  have h₂ : upper (1/4) 0 2 δ = 1/2 := by
    unfold upper
    rw [max_eq_right (by linarith only [hδ] : 0 - δ ≤ 0),
        max_eq_left (by linarith only [hδ] : 0 ≤ δ - 0),
        min_eq_left (by linarith only [hδ] : 1 / 4 ≤ δ - 0)]
    norm_num
  rw [h₁, h₂]
  norm_num

private lemma offer_one_start (j : Bool) :
    ∃ w : ℝ, 0 ≤ w ∧ 2*w ≤ 3 ∧
      4 * rateD j + (if j then 0.3065 else 0.3097) ≤ atTwo (fee j) w 3 1 := by
  cases j
  · exact ⟨1/2, by norm_num, by norm_num, two_D4_long.le⟩
  · exact ⟨7/8, by norm_num, by norm_num, two_D4_short.le⟩

private lemma offer_one_large (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    Offer (fee j) m ((m:ℝ)-2) .D 2 (firstPay m j) := by
  obtain ⟨w, hw, hw', hs⟩ := offer_one_start j
  obtain ⟨u, hu, hu', ht⟩ := offer_one_step j
  have hx : 0 ≤ (m:ℝ) - 3 := sub_nonneg.mpr (by exact_mod_cast hm)
  refine Offer.two (add_nonneg hw (mul_nonneg hx hu)) ?_ ?_
  · linarith only [hw', mul_le_mul_of_nonneg_left hu' hx]
  · have h := atTwo_inc (fee j) w 3 1 hu hu' hx
    rw [show 3 + ((m:ℝ)-3) = m by ring, show 1 + ((m:ℝ)-3) = m-2 by ring] at h
    rw [firstPay, ite_eq_right (show m ≠ 2 by omega)]
    exact (add_le_add hs (mul_le_mul_of_nonneg_left ht hx)).trans h

theorem twoPaid {p : ℕ} [Fact p.Prime] (hp : p = 2) {m : ℕ} (hm : 2 ≤ m)
    {j : Bool} {w a : PadicAlgCl p} (hw : hex.Root w) (hu : VExact p a 0)
    (hc : JBound (a - ε j) (m : ℝ) ((m:ℝ)-1)) :
    OrderTriple.Local .D w a 1 (firstPay m j) := by
  subst p
  refine local_zeros hu VExact.one ?_
  intro z hz
  rw [div_one] at hz
  have h : JBound (z^3 - ε j) (m : ℝ) ((m:ℝ)-1) := by rw [hz]; exact hc
  rcases eq_or_lt_of_le hm with h2 | h3
  · subst m
    refine active_large (by decide) hw (by norm_num) h ?_
    norm_num only [Nat.cast_ofNat, firstPay, ite_true, show (2:ℝ) - 1 = 1 by norm_num]
    exact offer_one_equal (fee j)
  · have h₁ : JBound (z^3 - ε j) (m : ℝ) ((m:ℝ)-2) :=
      ⟨h.val, fun J => (h.der J).mono (by linarith only)⟩
    have h₂ : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    exact net_active_two (by decide) hw h₁ h₂ (offer_one_large j h3)

end Emw

namespace Emw

open OrderTriple OAI.NumberTheory.Beal Cyclic Cyclic.Shape Real

private theorem firstSum (n : ℕ) : HasPrimeSum (firstIncome n)
    (0.17311 * log n + 0.114 * log 2 - 7/78 * log 3) := by
  have a := (HasPrimeSum.factorization n).const_mul 0.17311
  have b := HasPrimeSum.single Nat.prime_two 0.114
  have c := HasPrimeSum.single Nat.prime_three (7/78)
  simp only [Nat.cast_ofNat] at b c
  exact ((a.add b).sub c).congr fun _ => rfl

private theorem firstGain {m : ℕ} (hm : 2 ≤ m) (s : Bool) :
    2 * (0.17311 * (m:ℝ) + 0.114) ≤
    ∑ j : Bool, firstPay m (if j then s else !s) := by
  rcases eq_or_lt_of_le hm with h | h
  · subst m
    norm_num [Fintype.sum_bool, firstPay]
  have h3 : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  cases s <;> simp only [Fintype.sum_bool, firstPay, ite_eq_right h.ne', rateD, pace,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
    linarith only [h3]

private theorem firstStrong {n : ℕ} (h4 : 4 ∣ n) (hm : Strong n) : Strong (2*n) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with t | t
  · have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp t
    subst p
    exact dvd_mul_of_dvd_right h4 _
  · exact dvd_mul_of_dvd_right (hm _ hp t) _

private theorem firstProduct {n : ℕ} (hl : Strong (n-1)) (hr : Strong (n+1)) :
    Strong ((2*n-2)*(2*n+2)) := by
  have h4 : Strong 4 := by
    intro p hp hd
    have e : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd))
    subst p
    exact dvd_refl 4
  rw [show 2*n-2 = 2*(n-1) by omega, show 2*n+2 = 2*(n+1) by omega,
      show 2*(n-1)*(2*(n+1)) = 4*((n-1)*(n+1)) by ring]
  exact strong_mul h4 (strong_mul hl hr)

theorem firstHeight {n : ℕ} (hn : 1 < n) (h4 : 4 ∣ n)
    (hl : Strong (n-1)) (hm : Strong n) (hr : Strong (n+1)) : n < 2^35 := by
  by_contra! hlarge
  have hn' : 2 < 2*n := by omega
  have hbig : Big (2*n) := by unfold Big; omega
  have hmain : primeSum (firstIncome n) ≤ log (↑(2*n : ℕ)) / 6 + 1/2000 + log 3/4 + phiD := by
    refine markedComparison hn' hbig _ (firstSum n).fin ?_
    intro p w i t hw hi ht
    by_cases h2 : p.val = 2
    · have hp : 2 ≤ n.factorization p.val :=
        (p.property.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by rw [h2]; exact h4)
      obtain ⟨s, hs⟩ := twoContact h2 hn hp hi ht
      refine ⟨fun j => firstPay (n.factorization p.val) (if j then s else !s),
        fun j => twoPaid h2 hp hw (hs j).1 (hs j).2, ?_⟩
      rw [firstIncome, ite_eq_left h2, ite_eq_right (show p.val ≠ 3 by omega), sub_zero]
      exact firstGain hp s
    · have hEq : firstIncome n p = income (2*n) 1 p := by
        have hv : (2:ℕ).factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd
          ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).not.mpr h2)
        rw [firstIncome, income, Nat.factorization_mul (by decide) (by omega : n ≠ 0),
          Finsupp.add_apply, hv, zero_add, Nat.factorization_one, Finsupp.zero_apply,
          Nat.cast_zero, mul_zero, ite_eq_right h2, ite_eq_right h2, sub_zero]
      rw [hEq]
      exact oddIncome hn' (firstStrong h4 hm) (firstProduct hl hr) p h2 (by simp) hw hi ht
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 35 * log 2 ≤ log n := by
    have h := log_le_log (by positivity : (0:ℝ) < 2^35) (show (2:ℝ)^35 ≤ n by exact_mod_cast hlarge)
    rwa [log_pow, Nat.cast_ofNat] at h
  rw [(firstSum n).eq, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hnr.ne'] at hmain
  linarith only [hlog, hmain, phiD_lt, log_two_gt_d9, log_three_lt_d9]

end Emw

namespace Emw

def firstSweepA (b s : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
    let n := (s+j)^2*b^3
    (!oneKeep n || Nat.ble (2^35) n) && firstSweepA b s j

def firstSweepB (l s w : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => firstSweepA (l+j) s w && firstSweepB l s w j

def FirstRect (l u s t : ℕ) : Prop :=
  ∀ a b : ℕ, l ≤ b → b < u → s ≤ a → a < t → a^2*b^3 < 2^35 →
    oneKeep (a^2*b^3) = false

def FirstBand (l u : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → l ≤ b → b < u → a^2*b^3 < 2^35 →
    oneKeep (a^2*b^3) = false

private theorem firstSweepA_ok {b s w j : ℕ} (h : firstSweepA b s w = true) (hj : j < w)
    (hB : (s+j)^2*b^3 < 2^35) : oneKeep ((s+j)^2*b^3) = false := by
  induction w with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ w ih =>
    rw [firstSweepA] at h
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with he | hl
    · subst j
      exact h.1.resolve_right (fun hq => (not_le_of_gt hB) (Nat.le_of_ble_eq_true hq))
    · exact ih h.2 hl

private theorem firstSweepB_ok {l s w v j : ℕ} (h : firstSweepB l s w v = true) (hj : j < v) :
    firstSweepA (l+j) s w = true := by
  induction v with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ v ih =>
    rw [firstSweepB, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with he | hl
    · subst j
      exact h.1
    · exact ih h.2 hl

theorem firstTake (l u s t : ℕ) (h : firstSweepB l s (t-s) (u-l) = true) :
    FirstRect l u s t := by
  intro a b hl hu hs ht hB
  have r := firstSweepB_ok h (show b-l < u-l by omega)
  rw [Nat.add_sub_of_le hl] at r
  have q := firstSweepA_ok r (show a-s < t-s by omega)
  rw [Nat.add_sub_of_le hs] at q
  exact q hB

theorem firstAcross {l u s m t : ℕ} (x : FirstRect l u s m) (y : FirstRect l u m t) :
    FirstRect l u s t := by
  intro a b hl hu hs ht hB
  rcases Nat.lt_or_ge a m with h | h
  · exact x a b hl hu hs h hB
  · exact y a b hl hu h ht hB

theorem firstCap {l u t : ℕ} (x : FirstRect l u 1 t) (hc : 2^35 ≤ t^2*l^3) :
    FirstBand l u := by
  intro a b ha hl hu hB
  apply x a b hl hu ha _ hB
  by_contra! h
  exact (not_le_of_gt hB) (le_trans hc (by gcongr))

theorem firstAlong {l m u : ℕ} (x : FirstBand l m) (y : FirstBand m u) :
    FirstBand l u := by
  intro a b ha hl hu hB
  rcases Nat.lt_or_ge b m with h | h
  · exact x a b ha hl h hB
  · exact y a b ha h hu hB

end Emw
