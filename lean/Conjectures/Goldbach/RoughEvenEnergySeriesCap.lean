import Mathlib

namespace CotCap
noncomputable section
open Real Finset

def Q (k : ℕ) :=
  let δ : ℝ := 5/k
  √(32*(31/160)/(3*π*(k.factorial:ℝ)^2)*(π/(δ*sin (π*δ/2)))^k)

def L (x : ℝ) := 1-x^2/6+x^4/126

set_option maxHeartbeats 1000000 in
lemma lo {x : ℝ} (hx : 0 ≤ x) (h : x^2 ≤ 2) : x*L x ≤ sin x := by
  have incr (f : ℝ → ℝ) (hf : Differentiable ℝ f) (h0 : f 0 = 0)
      (hd : ∀ t, 0 ≤ t → 0 ≤ deriv f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
    rw [← h0]
    exact monotoneOn_of_deriv_nonneg (convex_Ici _) hf.continuous.continuousOn
      hf.differentiableOn (fun y hy => hd _ (interior_subset hy)) (Set.mem_Ici.mpr le_rfl) ht ht
  have a (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 1-t^2/2+t^4/24-cos t := by
    apply incr (fun x => 1-x^2/2+x^4/24-cos x) (by fun_prop) (by norm_num) _ ht
    intro y hy
    simp (disch := fun_prop)
    linarith [sin_ge_sub_cube hy]
  have b (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t-t^3/6+t^5/120-sin t := by
    apply incr (fun x => x-x^3/6+x^5/120-sin x) (by fun_prop) (by norm_num) _ ht
    intro y hy
    simp (disch := fun_prop)
    linarith [a y hy]
  have c (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cos t-(1-t^2/2+t^4/24-t^6/720) := by
    apply incr (fun x => cos x-(1-x^2/2+x^4/24-x^6/720)) (by fun_prop) (by norm_num) _ ht
    intro y hy
    simp (disch := fun_prop)
    linarith [b y hy]
  have d : 0 ≤ sin x-(x-x^3/6+x^5/120-x^7/5040) := by
    apply incr (fun x => sin x-(x-x^3/6+x^5/120-x^7/5040)) (by fun_prop) (by norm_num) _ hx
    intro y hy
    simp (disch := fun_prop)
    linarith [c y hy]
  unfold L
  linarith [mul_le_mul_of_nonneg_left h (pow_nonneg hx 5)]

lemma lp {x : ℝ} (h : x^2 ≤ 2) : 0 < L x := by
  unfold L
  linarith [sq_nonneg (x^2)]

lemma lm {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y^2 ≤ 2) : L y ≤ L x := by
  have e : x^2 ≤ y^2 := pow_le_pow_left₀ hx h _
  unfold L
  linarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 21-y^2-x^2 by linarith)]

def bound (k : ℕ) := 2*(k:ℝ)^2/(25*L (3.1416*(5/k)/2))
set_option maxHeartbeats 1000000 in
lemma bnd {m k : ℕ} (hk : 6 ≤ k) (he : k = 2*m) :
    Q k ≤ 0.8111 / k.factorial * (bound k)^m := by
  have H : 6 ≤ (k:ℝ) := by exact_mod_cast hk
  have k0 : 0 < (k:ℝ) := by linarith
  let x := π*(5/k)/2
  let y := 3.1416*(5/(k:ℝ))/2
  have hx : 0 < x := by unfold x; positivity
  have hxy : x ≤ y := by
    unfold x y
    gcongr
    linarith [pi_lt_d6]
  have hy : y^2 ≤ 2 := by
    have yl : y ≤ 1.31 := by unfold y; field_simp; linarith
    nlinarith
  have ha := lp hy
  have h1 := (mul_le_mul_of_nonneg_left (lm hx.le hxy hy) hx.le).trans (lo hx.le
    (le_trans (pow_le_pow_left₀ hx.le hxy 2) hy))
  have hs := (mul_pos hx ha).trans_le h1
  have ht : π/((5/k)*sin x) ≤ bound k := by
    change π/((5/k)*sin x) ≤ 2*(k:ℝ)^2/(25*L y)
    field_simp
    have ex : x * k * 2 = π * 5 := by unfold x; field_simp
    linarith only [congrArg (fun z => z*L y) ex, mul_le_mul_of_nonneg_left h1 k0.le]
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have hh : 32*(31/160)/(3*π*(k.factorial:ℝ)^2) ≤ (0.8111 / (k.factorial:ℝ))^2 := by
    field_simp
    linarith [pi_gt_d6]
  have hp : 0 ≤ bound k := (by positivity : 0 ≤ π/((5/k)*sin x)).trans ht
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← pow_mul, mul_comm m 2,← he]
  exact mul_le_mul hh (pow_le_pow_left₀ (by positivity) ht k) (by positivity) (by positivity)

lemma term0 : Q 6 ≤ 670258/10000000 :=
  (bnd (m := 3) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term1 : Q 8 ≤ 268935/10000000 :=
  (bnd (m := 4) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term2 : Q 10 ≤ 123891/10000000 :=
  (bnd (m := 5) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term3 : Q 12 ≤ 61149/10000000 :=
  (bnd (m := 6) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term4 : Q 14 ≤ 31432/10000000 :=
  (bnd (m := 7) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term5 : Q 16 ≤ 16590/10000000 :=
  (bnd (m := 8) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term6 : Q 18 ≤ 8920/10000000 :=
  (bnd (m := 9) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term7 : Q 20 ≤ 4861/10000000 :=
  (bnd (m := 10) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term8 : Q 22 ≤ 2677/10000000 :=
  (bnd (m := 11) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])

lemma term9 : Q 24 ≤ 1486/10000000 :=
  (bnd (m := 12) (by decide) (by decide)).trans (by norm_num [bound,L,Nat.factorial])
lemma first_ten : (∑ i ∈ range 10, Q (2*i+6)) ≤ (0.11902:ℝ) := by
  norm_num [sum_range_succ]
  linarith only [term0,term1,term2,term3,term4,term5,term6,term7,term8,term9]

def W (k : ℕ) := (0.8111:ℝ)/k.factorial * (0.286*k)^k

set_option maxHeartbeats 1000000 in
lemma tail_bnd {k m : ℕ} (hk : 26 ≤ k) (he : k = 2*m) : Q k ≤ W k := by
  have h : (26:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < (k:ℝ) := by linarith
  let x := 3.1416*(5/(k:ℝ))/2
  have hp : 0 ≤ x := by unfold x; positivity
  have hx : x ≤ 0.31 := by unfold x; field_simp; linarith
  have hsq : x^2 ≤ 2 := by nlinarith
  have he' := lm hp hx (by norm_num)
  norm_num [L] at he'
  have he'' : 0.983 ≤ L x := by unfold L; linarith
  have hb : bound k ≤ (0.286*k)^2 := by
    change 2*(k:ℝ)^2/(25*L x) ≤ _
    have := lp hsq
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he'' (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]
  have hp' : 0 ≤ bound k := by
    change 0 ≤ 2*(k:ℝ)^2/(25*L x)
    have := lp hsq
    positivity
  refine (bnd (by omega) he).trans ?_
  unfold W
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (pow_le_pow_left₀ hp' hb m).trans_eq (by rw [← pow_mul,← he])

lemma wsucc (k : ℕ) (hk : 1 ≤ k) : W (k+1) ≤ 0.78*W k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have he := (one_add_div_pow_le_exp (m := k)
    (show -(k:ℝ) ≤ (1:ℝ) by linarith)).trans exp_one_lt_d9.le
  have heq : (0.286:ℝ)*((k:ℝ)+1) = 0.286*k * (1+1/(k:ℝ)) := by field_simp
  have hi : (0.286:ℝ)*((1+1/(k:ℝ))^k) ≤ 0.78 := by linarith
  calc
    _ = W k * (0.286*((1+1/(k:ℝ))^k)) := by
      unfold W
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,heq,mul_pow]
      have hf : 0 < (k.factorial:ℝ) := by positivity
      field_simp
      <;> ring
    _ ≤ _ := by rw [mul_comm (0.78:ℝ)]; exact mul_le_mul_of_nonneg_left hi (by unfold W; positivity)

lemma upper (j : ℕ) : Q (2*(j+10)+6) ≤ 0.000091*(0.61:ℝ)^j := by
  have hw : W (2*j+26) ≤ 0.000091*(0.61:ℝ)^j := by
    induction j with
    | zero => norm_num [W,Nat.factorial]
    | succ j ih =>
      rw [show 2*(j+1)+26 = 2*j+26+1+1 by omega,pow_succ]
      have a := wsucc (2*j+26+1) (by omega)
      have b := wsucc (2*j+26) (by omega)
      linarith only [ih,a,b, show 0 ≤ (0.61:ℝ)^j by positivity]
  rw [show 2*(j+10)+6 = 2*j+26 by omega]
  exact (tail_bnd (m := j+13) (by omega) (by omega)).trans hw

lemma result : Summable (fun j : ℕ => Q (2*j+6)) ∧ (∑' j : ℕ, Q (2*j+6)) ≤ 0.1193 := by
  have hp (i : ℕ) : 0 ≤ Q (2*(i+10)+6) := Real.sqrt_nonneg _
  have sg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.61) (by norm_num)
  have st := Summable.of_nonneg_of_le hp upper (sg.mul_left (0.000091:ℝ))
  have sall : Summable (fun j : ℕ => Q (2*j+6)) := (summable_nat_add_iff 10).mp st
  refine ⟨sall,?_⟩
  have h := st.tsum_le_tsum upper (sg.mul_left (0.000091:ℝ))
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.61) (by norm_num)] at h
  rw [← sall.sum_add_tsum_nat_add 10]
  linarith only [first_ten,h]

end
end CotCap

theorem Conjectures.Goldbach.RoughEvenEnergySeriesCap : (by
  classical
  exact
    let Q := fun k : ℕ =>
      let δ : ℝ := 5/(k:ℝ)
      Real.sqrt (32*(31/160)/(3*Real.pi*(k.factorial:ℝ)^2) *
        (Real.pi/(δ * Real.sin (Real.pi*δ/2)))^k)
    Summable (fun j : ℕ => Q (2*j+6)) ∧ (∑' j : ℕ, Q (2*j+6)) ≤ 0.1193) := by
  exact CotCap.result
