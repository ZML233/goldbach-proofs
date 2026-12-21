import Mathlib


namespace SunFourier
open Finset
noncomputable section
def F (a t : ℕ) := a ^ 4 + (t * (a + 6 * t)) ^ 2
def rho (d n : ℕ) :=
  ((range d ×ˢ range d).filter (fun p => F p.1 p.2 % d = n % d)).card
def V (d : ℕ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ) (n : ℕ) :=
  ∑ x ∈ B, W x * ((if F x.1 x.2 % d = n % d then (1 : ℂ) else 0) -
    ((rho d n : ℂ) / ((d : ℂ) ^ 2)))
def e (d : ℕ) (k : ℤ) (n : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (n : ℂ) / (d : ℂ)))
def beta (d : ℕ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ) (k : ℤ) : ℂ :=
  ((d : ℂ)⁻¹) * ∑ n ∈ range d, V d B W n * e d k n

lemma period (d : ℕ) (k : ℤ) (n : ℕ) (hd : 1 ≤ d) : e d k (n % d) = e d k n := by
  have h : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let q : ℕ := n / d
  have he : (n % d : ℕ) + d * (n / d) = n := Nat.mod_add_div n d
  have hm : ((n % d : ℕ) : ℂ) + d * (q : ℂ) = n := by exact_mod_cast he
  unfold e
  conv_rhs =>
    rw [← hm]
  rw [show (-2:ℂ) * Real.pi * Complex.I *
    (k * (↑(n % d) + ↑d * ↑q) / ↑d) =
    -2 * Real.pi * Complex.I * (k * ↑(n % d) / ↑d) +
      ((-(k * q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp; ring]
  rw [Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma oneTerm (d : ℕ) (k : ℤ) (x : ℕ) (hd : 1 ≤ d) :
    (∑ n ∈ range d, (if x % d = n % d then (1:ℂ) else 0) * e d k n) = e d k x := by
  calc
    _ = ∑ n ∈ range d, if x % d = n then e d k n else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.mod_eq_of_lt (mem_range.mp hi),ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt _ hd)),period d k x hd]

def S (d : ℕ) (k : ℤ) : ℂ :=
  ∑ a ∈ range d, ∑ t ∈ range d, e d k (F a t)
lemma corr (d : ℕ) (k : ℤ) (hd : 1 ≤ d) :
    (∑ n ∈ range d, (rho d n : ℂ) / (d : ℂ)^2 * e d k n) = S d k / (d : ℂ)^2 := by
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  congr 1
  unfold rho
  simp_rw [← sum_boole, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_product]
  simp_rw [oneTerm d k _ hd]
  rfl

lemma transform (d : ℕ) (k : ℤ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ) (hd : 1 ≤ d) :
    beta d B W k = (d:ℂ)⁻¹ * ∑ x ∈ B, W x *
      (e d k (F x.1 x.2) - S d k / (d : ℂ)^2) := by
  unfold beta V
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _
  simp_rw [mul_assoc, ← Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,
    oneTerm d k _ hd,corr d k hd]

lemma rep (r m : ℕ) (f : ℕ → ℂ) (h : ∀ n, f (n % r) = f n) :
    (∑ x ∈ range (r*m), f x) = (m:ℂ) * ∑ x ∈ range r, f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    rw [← h (r*m+i),Nat.mul_add_mod, h i]

lemma dropE (r m : ℕ) (k : ℤ) (n : ℕ) (hm : 1 ≤ m) :
    e (r*m) (↑m*k) n = e r k n := by
  unfold e
  push_cast
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  congr 2
  rw [mul_comm (r:ℂ),mul_assoc,mul_div_mul_left _ _ h]


lemma modF {r a b x y : ℕ} (k : ℤ) (hr : 1 ≤ r)
    (ha : a ≡ x [MOD r]) (hb : b ≡ y [MOD r]) :
    e r k (F a b) = e r k (F x y) := by
  have hf : F a b ≡ F x y [MOD r] :=
    (ha.pow 4).add ((hb.mul (ha.add (hb.mul_left 6))).pow 2)
  rw [← period r k (F a b) hr,← period r k (F x y) hr,
    show F a b % r = F x y % r from hf]

lemma dropS (r m : ℕ) (k : ℤ) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    S (r*m) (↑m*k) = (m:ℂ)^2 * S r k := by
  unfold S
  simp_rw [dropE r m k _ hm]
  have ht (a : ℕ) :
      ∑ t ∈ range (r*m), e r k (F a t) = (m:ℂ) * ∑ t ∈ range r, e r k (F a t) := by
    apply rep
    intro i
    exact modF k hr (Nat.ModEq.refl a) (Nat.mod_mod i r)
  simp_rw [ht,← Finset.mul_sum]
  rw [pow_two, mul_assoc]
  congr 1
  apply rep
  intro i
  exact sum_congr rfl (fun t _ => modF k hr (Nat.mod_mod i r) (Nat.ModEq.refl t))

theorem drop (r m : ℕ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ) (k : ℤ)
    (hr : 1 ≤ r) (hm : 1 ≤ m) :
    beta (r * m) B W ((m : ℤ) * k) = ((m : ℂ)⁻¹) * beta r B W k := by
  rw [transform _ _ B W (Nat.mul_pos hr hm), transform _ _ B W hr]
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp_rw [dropE r m k _ hm, dropS r m k hr hm,Nat.cast_mul,mul_pow,
    mul_comm ((r:ℂ)^2) ((m:ℂ)^2),mul_div_mul_left _ _ (pow_ne_zero 2 h)]
  rw [mul_inv_rev,mul_assoc]

theorem zero (d : ℕ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ) (hd : 1 ≤ d) :
    beta d B W 0 = 0 := by
  have h : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have he (n : ℕ) : e d 0 n = 1 := by simp [e]
  have hs : S d 0 = (d:ℂ)^2 := by simp [S,he,pow_two]
  rw [transform _ _ B W hd]
  simp [he,hs,h]

end
end SunFourier

open Finset
namespace SunRad
noncomputable def step (ε : ℝ) (p e : ℕ) : ℝ :=
  if e = 0 then 1 else ((p:ℝ) * ((p:ℝ)^ε)^e)⁻¹

lemma nonneg (ε : ℝ) (p e : ℕ) : 0 ≤ step ε p e := by
  unfold step
  split <;> positivity

lemma support {n R : ℕ} (hn : 0 < n) (h : n ≤ R) :
    n.primeFactors ⊆ Icc 2 R := by
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd hn hd).trans h⟩

lemma product_rpow (s : Finset ℕ) (g : ℕ → ℕ) (ε : ℝ) :
    (∏ p ∈ s, ((p:ℝ)^ε)^(g p)) = ((∏ p ∈ s, p^(g p) : ℕ) : ℝ)^ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,ih,Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul_natCast (by positivity),mul_comm ε,Real.rpow_natCast_mul (by positivity)]

lemma term (ε : ℝ) {n R : ℕ} (hn : 0 < n) (h : n ≤ R) :
    (∏ p ∈ Icc 2 R, step ε p (n.factorization p)) =
      (((∏ p ∈ n.primeFactors,p : ℕ) : ℝ) * (n:ℝ)^ε)⁻¹ := by
  rw [← prod_subset (support hn h) (f:=fun p => step ε p (n.factorization p)) (by
    intro p hp ho
    have hz : n.factorization p = 0 := by
      rw [← Nat.support_factorization] at ho
      exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr ho)
    simp [step,hz])]
  calc
    _ = ∏ p ∈ n.primeFactors, ((p:ℝ)*((p:ℝ)^ε)^(n.factorization p))⁻¹ := by
      apply prod_congr rfl
      intro p hp
      rw [← Nat.support_factorization] at hp
      simp [step,Finsupp.mem_support_iff.mp hp]
    _ = _ := by
      rw [prod_inv_distrib, prod_mul_distrib,product_rpow _ (fun p => n.factorization p) ε,
        ← Nat.prod_primeFactors_pow_factorization hn.ne',Nat.cast_prod]

lemma expansion (ε : ℝ) (R : ℕ) :
    (∑ n ∈ Icc 1 R, (((∏ p ∈ n.primeFactors,p : ℕ) : ℝ) * (n:ℝ)^ε)⁻¹) ≤
      ∏ p ∈ Icc 2 R, ∑ j ∈ range (R+1), step ε p j := by
  classical
  let S := Icc 2 R
  let F (n : ℕ) (p : ℕ) (_ : p ∈ S) := n.factorization p
  have inj : Set.InjOn F (Icc 1 R : Finset ℕ) := by
    intro n hn m hm he
    obtain ⟨hn,hR⟩ := mem_Icc.mp hn
    obtain ⟨hm,hR'⟩ := mem_Icc.mp hm
    apply Nat.factorization_inj (show n ≠ 0 by omega) (show m ≠ 0 by omega)
    ext p
    by_cases hp : p ∈ S
    · exact congrFun (congrFun he p) hp
    have h1 := mt (fun h => support hn hR h) hp
    have h2 := mt (fun h => support hm hR' h) hp
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at h1 h2
    exact h1.trans h2.symm
  have sub : (Icc 1 R).image F ⊆ S.pi (fun _ => range (R+1)) := by
    intro f hf
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hf
    refine mem_pi.mpr fun p hp => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Nat.factorization_le_of_le_pow ((mem_Icc.mp hn).2.trans (Nat.lt_pow_self (mem_Icc.mp hp).1).le)
  rw [prod_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub (fun f _ _ =>
    prod_nonneg fun _ _ => nonneg _ _ _))
  rw [sum_image inj]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn,hR⟩ := mem_Icc.mp hn
  rw [← term ε hn hR]
  exact (prod_attach S (fun p => step ε p (n.factorization p))).symm

noncomputable def scale (ε : ℝ) := (1 - ((2 : ℝ)^ε)⁻¹)⁻¹

lemma scale_pos {ε : ℝ} (hε : 0 < ε) : 0 < scale ε := by
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)))

lemma factor {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 2 ≤ p) (R : ℕ) :
    (∑ j ∈ range (R+1), step ε p j) ≤
      Real.exp (scale ε * (1 / (p:ℝ) ^ (1+ε))) := by
  let a := ((2:ℝ)^ε)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hl : a < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pos : (0:ℝ) < p := by linarith
  have lt : ((p:ℝ)^ε)⁻¹ ≤ a :=
    inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp' hε.le)
  have upper : (∑ j ∈ range R, a^j) ≤ scale ε := by
    have h := (summable_geometric_of_lt_one ha hl).sum_le_tsum (range R)
      (fun i _ => pow_nonneg ha i)
    rw [tsum_geometric_of_lt_one ha hl] at h
    exact h
  rw [sum_range_succ']
  apply le_trans _ (Real.add_one_le_exp _)
  have h0 : step ε p 0 = 1 := by simp [step]
  rw [h0]
  apply add_le_add_left
  apply le_trans _ (mul_le_mul_of_nonneg_right upper (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  calc
    _ = ((p:ℝ)^ε)⁻¹ ^ j * (1 / (p:ℝ) ^ (1+ε)) := by
      simp only [step,Nat.succ_ne_zero,ite_false,Real.rpow_add pos,Real.rpow_one,
        pow_succ,mul_inv_rev,one_div,inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lt _) (by positivity)

lemma product_bound {ε : ℝ} (hε : 0 < ε) (R : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, ∑ j ∈ range (R+1), step ε p j) ≤
      Real.exp (scale ε * ∑ p ∈ s, 1 / (p:ℝ) ^ (1+ε)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, sum_insert hp, mul_add,Real.exp_add]
    exact mul_le_mul (factor hε (hs p (mem_insert_self _ _)) R)
      (ih (fun q hq => hs q (mem_insert_of_mem hq)))
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg _ _ _) (Real.exp_pos _).le

end SunRad

theorem sunRad : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      (∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ)) ≤ C * (R : ℝ) ^ ε := by
  intro ε hε
  let C := Real.exp (SunRad.scale ε * ∑' p : ℕ, 1 / (p:ℝ) ^ (1+ε))
  refine ⟨C,Real.exp_pos _,?_⟩
  intro R hR
  have hs : Summable (fun p : ℕ => 1 / (p:ℝ) ^ (1+ε)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have upper := hs.sum_le_tsum (Icc 2 R) (fun p _ => by positivity)
  have prodBound := (SunRad.product_bound hε R (Icc 2 R) (fun _ h => (mem_Icc.mp h).1)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left upper (SunRad.scale_pos hε).le))
  have hsum := (SunRad.expansion ε R).trans prodBound
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (show 0 ≤ (R:ℝ)^ε by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn,h⟩ := mem_Icc.mp hn
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hle : (n:ℝ)^ε ≤ (R:ℝ)^ε := Real.rpow_le_rpow hpos.le (by exact_mod_cast h) hε.le
  rw [one_div,mul_inv_rev,mul_comm ((n:ℝ)^ε)⁻¹,mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  exact (one_le_inv_mul₀ (by positivity)).mpr hle


theorem Conjectures.Oeis.Sun24TargetFourierDropAndRadical : (
by
  classical
  exact
    let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
    let rho : ℕ → ℕ → ℕ := fun d n =>
      ((Finset.range d ×ˢ Finset.range d).filter (fun p => F0 p.1 p.2 % d = n % d)).card
    let V : ℕ → Finset (ℕ × ℕ) → (ℕ × ℕ → ℂ) → ℕ → ℂ := fun d B W n =>
      ∑ x ∈ B, W x * ((if F0 x.1 x.2 % d = n % d then (1 : ℂ) else 0) -
        ((rho d n : ℂ) / ((d : ℂ) ^ 2)))
    let beta : ℕ → Finset (ℕ × ℕ) → (ℕ × ℕ → ℂ) → ℤ → ℂ := fun d B W k =>
      ((d : ℂ)⁻¹) * ∑ n ∈ Finset.range d,
        V d B W n * Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) * (n : ℂ) / (d : ℂ)))
    (∀ (r m : ℕ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ) (k' : ℤ),
      1 ≤ r → 1 ≤ m →
      beta (r * m) B W ((m : ℤ) * k') = ((m : ℂ)⁻¹) * beta r B W k') ∧
    (∀ (d : ℕ) (B : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℂ), 1 ≤ d → beta d B W 0 = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      (∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ)) ≤ C * (R : ℝ) ^ ε)
) :=
  by
  exact ⟨SunFourier.drop, SunFourier.zero,sunRad⟩
