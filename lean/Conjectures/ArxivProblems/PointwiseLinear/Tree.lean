import Conjectures.ArxivProblems.PointwiseLinear.LawTools

noncomputable section
open Filter
open scoped Classical
namespace Multi

/- Dyadic approximation and counting, adapted from Section 5 of
   Qiu, Hexagon 2612.03576v1, using one partition with two interior margins.
   Adapted from our independently verified three-factor tree. -/
namespace Dyadic

def block (p : Profile) (a j : ℕ) : Finset ℕ := Finset.Ico a (a+64*p.M*2^j)

def δ (m : ℕ) : ℝ := 1 / (((m:ℝ)+1)*((m:ℝ)+2))

def gain (p : Profile) (C : ℕ) (s : ℝ) : ℝ := ((s/(p.k:ℝ)/2)^C)^2 / 100

def BudgetAt (p : Profile) (C E b : ℕ) (K : ℕ → ℕ) (R Q γ : ℕ → ℝ) (m : ℕ) : Prop :=
  let β := 2*(p.k:ℝ) * Real.exp (-(R m))
  1 ≤ K m ∧
  2*(p.k:ℝ) ≤ gain p C (δ m) * δ m * (K m : ℝ) ∧
  2 ≤ R m ∧ 1 ≤ R m * (δ m/(p.k:ℝ)) ∧ R m ≤ R (m+1) ∧ β ≤ δ m ∧
  2 ≤ Q m ∧ (b:ℝ) ≤ Q m ∧
  (R m ^ C) ^ (4 ^ K m : ℕ) ≤ Q m ∧
  (R (m+1) ^ C) ^ (4 ^ K (m+1) : ℕ) ≤ Q m ∧
  0 ≤ γ m ∧ (Q m)^E * β ≤ (γ m)^p.E ∧
  (1 + (K m:ℝ) + (K (m+1):ℝ)) *
    ((Q m)^E * β + (Q m)^E * (γ m + Real.exp (-(Q m))) / δ m) ≤ δ m

def RoundData (p : Profile) (b J : ℕ) (ε : ℝ) (f : Tuple p) (K : ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ) (m : ℕ) : Prop :=
  (1 ≤ K m) ∧
  (∀ N ∈ Grid b J, (((Finset.range (64*p.M*2^J)).filter fun x =>
    Interior p x N ∧ δ m < |avg p f x N - G m x N|).card : ℝ) ≤
      2 * δ m * (64*p.M*2^J)) ∧
  (((Finset.range (64*p.M*2^J)).filter fun x =>
    ∃ N ∈ Grid b J, Interior p x N ∧ 4 * δ m < |G m x N - G (m+1) x N|).card : ℝ) ≤
      3 * δ m * (64*p.M*2^J) ∧
  (((Finset.range (64*p.M*2^J)).filter fun x =>
    HasJumps (fun N => N ∈ Grid b J ∧ Interior p x N) (ε/2) (K m) (G m x)).card : ℝ) ≤
      2 * δ m * (64*p.M*2^J)

end Dyadic

namespace Dyadic

/- Finite-direction version of the tree update in our three-factor proof.
   A tagged mixture adds two tests, and an independent product multiplies
   them, without increasing the number of directions. -/

theorem atom_mono {m : ℕ} {R S : ℝ} {f : ℤ → ℝ} (h : Atom m R f) (hrs : R ≤ S) :
    Atom m S f := by
  obtain ⟨hf, Γ, hΓ, A, P, a, ha, ht⟩ := h
  refine ⟨hf, Γ, hΓ.trans hrs, A, P, a, ha, ?_⟩
  intro ρ hρ z s hs
  exact (ht ρ hρ z s hs).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrs) hρ)

theorem structured_mono {m : ℕ} {R S : ℝ} {f : ℤ → ℝ} (h : Structured m R f) (hrs : R ≤ S) :
    Structured m S f := by
  obtain ⟨c, g, hc, hg, hfg⟩ := h
  exact ⟨c, g, hc.trans hrs, atom_mono hg hrs, hfg⟩

namespace BudgetOps

private lemma zero_atom (m : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 0 ≤ R) :
    Atom m R 0 := by
  refine ⟨by simp, ∅, by simpa, Unit, Law.pure (), 0, by simp, ?_⟩
  intro ρ hρ z s _
  have hzero : (∏ _q : Fin m, (0:ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0,hm⟩ : Fin m)) rfl
  simp only [Pi.zero_apply, hzero, Law.expect, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
  exact mul_nonneg (Real.exp_pos R).le hρ

variable {A B : Type}

private def mix (P : Law A) (Q : Law B) : Law (A ⊕ B) where
  ι := P.ι ⊕ Q.ι
  mass := Sum.elim (fun i => P.mass i / 2) (fun i => Q.mass i / 2)
  nonneg := by
    rintro (i|i)
    · exact div_nonneg (P.nonneg i) (by norm_num)
    · exact div_nonneg (Q.nonneg i) (by norm_num)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.sum_div, P.total, Q.total]
    norm_num
  out := Sum.elim (fun i => Sum.inl (P.out i)) (fun i => Sum.inr (Q.out i))

private lemma mix_expect (P : Law A) (Q : Law B) (f : A ⊕ B → ℝ) :
    (mix P Q).expect f =
      (P.expect (fun a => f (.inl a)) + Q.expect (fun b => f (.inr b))) / 2 := by
  change (∑ i : P.ι ⊕ Q.ι,
    Sum.elim (fun j => P.mass j / 2) (fun j => Q.mass j / 2) i *
      f (Sum.elim (fun j => Sum.inl (P.out j)) (fun j => Sum.inr (Q.out j)) i)) = _
  rw [Fintype.sum_sum_type]
  simp only [Law.expect, Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div,
    ← Finset.sum_div, add_div]

private lemma prod_expect (P : Law A) (Q : Law B) (f : A → ℝ) (g : B → ℝ) :
    (P.prod Q).expect (fun a => f a.1 * g a.2) = P.expect f * Q.expect g := by
  change (∑ i : P.ι × Q.ι, (P.mass i.1 * Q.mass i.2) *
    (f (P.out i.1) * g (Q.out i.2))) = _
  unfold Law.expect
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma factor_expect (P : Law A) (t : ℝ) (f : A → ℝ) :
    P.expect (fun a => t * f a) = t * P.expect f := by
  simp only [Law.expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private lemma bounded_expect (P : Law A) (f : A → ℝ) (h : ∀ a, |f a| ≤ 1) :
    |P.expect f| ≤ 1 := by
  unfold Law.expect
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := P.mass) fun i _ => ?_).trans P.total.le
  rw [abs_mul, abs_of_nonneg (P.nonneg i)]
  exact mul_le_of_le_one_right (P.nonneg i) (h _)

private lemma mul_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

private lemma phase_left {Γ Δ : Frequencies} {s : ℤ} {ρ : ℝ}
    (h : SmallPhase (Γ ∪ Δ) s ρ) : SmallPhase Γ s ρ :=
  fun χ hχ => h χ (Finset.mem_union_left _ hχ)

private lemma phase_right {Γ Δ : Frequencies} {s : ℤ} {ρ : ℝ}
    (h : SmallPhase (Γ ∪ Δ) s ρ) : SmallPhase Δ s ρ :=
  fun χ hχ => h χ (Finset.mem_union_right _ hχ)

private lemma freq_add {R S : ℝ} {Γ Δ : Frequencies}
    (hΓ : (Γ.card : ℝ) ≤ R) (hΔ : (Δ.card : ℝ) ≤ S) :
    ((Γ ∪ Δ).card : ℝ) ≤ R + S := by
  exact le_trans (by exact_mod_cast Finset.card_union_le Γ Δ) (add_le_add hΓ hΔ)

private lemma exp_bound {R S ρ : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S) (hρ : 0 ≤ ρ) :
    Real.exp R * ρ + Real.exp S * ρ ≤ Real.exp (R+S) * ρ := by
  have h₁ : 2 ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have h₂ : 2 ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  rw [← add_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hρ

private lemma scale_atom {m : ℕ} (hm : 1 ≤ m) {R : ℝ} {f : ℤ → ℝ} (hf : Atom m R f)
    {t : ℝ} (ht : |t| ≤ 1) : Atom m R (fun x => t * f x) := by
  obtain ⟨hf, Γ, hΓ, A, P, a, ha, he⟩ := hf
  let q₀ : Fin m := ⟨0,hm⟩
  refine ⟨fun x => mul_bound ht (hf x), Γ, hΓ, A, P,
    fun v q z s => (if q=q₀ then t else 1) * a v q z s, ?_, ?_⟩
  · intro v q z s
    exact mul_bound (by split; exact ht; exact abs_one.le) (ha v q z s)
  intro ρ hρ z s hs
  have hscale : (∏ q : Fin m, if q = q₀ then t else 1) = t :=
    Fintype.prod_ite_eq' q₀ (fun _ => t)
  simp only [Finset.prod_mul_distrib, hscale]
  rw [factor_expect, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (he ρ hρ z s hs)

end BudgetOps
open BudgetOps

theorem structured_zero (m : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 2 ≤ R) : Structured m R 0 := by
  exact ⟨1, 0, by rw [abs_one]; linarith, zero_atom m hm R (by linarith), by simp⟩

namespace BudgetOps

private lemma mean_atom {m : ℕ} {R S : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {f g : ℤ → ℝ} (hf : Atom m R f) (hg : Atom m S g) :
    Atom m (R+S) (fun x => (f x + g x) / 2) := by
  obtain ⟨hf, Γ, hΓ, A, P, a, ha, hp⟩ := hf
  obtain ⟨hg, Δ, hΔ, B, Q, d, hd, hq⟩ := hg
  refine ⟨fun x => ?_, Γ ∪ Δ, freq_add hΓ hΔ, A ⊕ B, mix P Q, Sum.elim a d, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (f x) (g x), hf x, hg x]
  · rintro (v|v)
    · exact ha v
    · exact hd v
  intro ρ hρ z s hs
  rw [mix_expect, ← sub_div, add_sub_add_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl := hp ρ hρ z s (fun q => phase_left (hs q))
  have hr := hq ρ hρ z s (fun q => phase_right (hs q))
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (abs_add_le _ _).trans ((add_le_add hl hr).trans
    ((exp_bound hR hS hρ).trans (by nlinarith [mul_nonneg (Real.exp_pos (R+S)).le hρ])))

private lemma mul_diff {x y a b : ℝ} (hx : |x| ≤ 1) (hb : |b| ≤ 1) :
    |x*y - a*b| ≤ |x-a| + |y-b| := by
  rw [show x*y - a*b = (x-a)*b + x*(y-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx

private lemma mul_atom {m : ℕ} {R S : ℝ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {f g : ℤ → ℝ} (hf : Atom m R f) (hg : Atom m S g) :
    Atom m (R+S) (fun x => f x * g x) := by
  obtain ⟨hf, Γ, hΓ, A, P, a, ha, hp⟩ := hf
  obtain ⟨hg, Δ, hΔ, B, Q, d, hd, hq⟩ := hg
  refine ⟨fun x => mul_bound (hf x) (hg x), Γ ∪ Δ, freq_add hΓ hΔ, A × B, P.prod Q,
    fun v q z s => a v.1 q z s * d v.2 q z s,
    fun _ _ _ _ => mul_bound (ha ..) (hd ..), ?_⟩
  intro ρ hρ z s hs
  let V := fun v => ∏ q, d v q z (Function.update s q 0)
  have hV : |Q.expect V| ≤ 1 := by
    refine bounded_expect Q V fun v => ?_
    unfold V
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun q _ => hd v q _ _)
  have hl := hp ρ hρ z s (fun q => phase_left (hs q))
  have hr := hq ρ hρ z s (fun q => phase_right (hs q))
  refine le_trans ?_ ((add_le_add hl hr).trans (exp_bound hR hS hρ))
  simp only [Finset.prod_mul_distrib]
  rw [prod_expect P Q (fun v => ∏ q, a v q z (Function.update s q 0)) V]
  exact mul_diff (hf _) hV

end BudgetOps

theorem structured_step (m : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 2 ≤ R) (g d : ℤ → ℝ)
    (hg : Structured m R g) (hd : Atom m R d) (s : ℝ) (hs : |s| ≤ 1) :
    Structured m (R^4) (fun x => g x + s*(1-g x^2)*d x) := by
  obtain ⟨c, f, hc, hf, hg⟩ := hg
  have hr : 1 ≤ R := by linarith
  have hp : (0 : ℝ) < R^2 := by positivity
  have h₂ : R ≤ R^2 := by nlinarith
  have hcs : c^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hA : |c/R^2| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact hc.trans h₂
  have hB : |s/R^2| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact hs.trans (hr.trans h₂)
  have hD : |-s*c^2/R^2| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg c)]
    exact (mul_le_of_le_one_left (sq_nonneg c) hs).trans hcs
  have hsq := mul_atom hr hr hf hf
  have hprod := mul_atom (show 1 ≤ R+R by linarith) hr hsq hd
  have hfirst := mean_atom hr hr (scale_atom hm hf hA) (scale_atom hm hd hB)
  have hsecond := mean_atom (by linarith : 1 ≤ R+R+R) hr
    (scale_atom hm hprod hD) (zero_atom m hm R (by linarith))
  have hlast := mean_atom (by linarith : 1 ≤ R+R) (by linarith : 1 ≤ R+R+R+R) hfirst hsecond
  have h₄ : 4*R^2 ≤ R^4 := by
    nlinarith [mul_nonneg (sq_nonneg R) (show 0 ≤ R^2 - 4 by nlinarith)]
  have h₆ : R+R+(R+R+R+R) ≤ R^4 := by nlinarith
  refine ⟨4*R^2, _, (by rw [abs_of_pos (by positivity : 0 < 4*R^2)]; exact h₄),
    atom_mono hlast h₆, ?_⟩
  intro x
  simp only [hg, Pi.zero_apply]
  field_simp
  ring

/- Allocate a fixed number of updates proportional to the reciprocal gain
   times the reciprocal error. Consecutive allocations grow at most by
   squaring. The remaining estimates use exponentials of polynomial scales. -/
namespace BudgetOps
open Real

private def width (m : ℕ) := (m+1)*(m+2)

private def steps (F : Profile) (C m : ℕ) := 100 * (2 * F.k * width m) ^ (2*C + 1)

private lemma width_pos (m : ℕ) : 1 ≤ width m := by
  unfold width
  exact Nat.mul_pos (by omega) (by omega)

private lemma width_mono (m : ℕ) : width m ≤ width (m+1) := by
  unfold width
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma width_next (m : ℕ) : width (m+1) ≤ 3*width m := by
  unfold width
  nlinarith

private lemma steps_ample (F : Profile) (C m : ℕ) :
    2*F.k*width m ≤ steps F C m := by
  have h : 2*F.k*width m ≤ (2*F.k*width m) ^ (2*C+1) :=
    Nat.le_self_pow (by omega) _
  unfold steps
  omega

private lemma steps_large (F : Profile) (C m : ℕ) : width m ≤ steps F C m := by
  have hk := F.hk
  exact (Nat.le_mul_of_pos_left (width m) (by omega : 0 < 2*F.k)).trans (steps_ample F C m)

private lemma steps_mono (F : Profile) (C m : ℕ) : steps F C m ≤ steps F C (m+1) := by
  unfold steps
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (width_mono m)) _)

private lemma steps_next (F : Profile) (C m : ℕ) : steps F C (m+1) ≤ steps F C m ^ 2 := by
  have hk := F.hk
  have h : 2*F.k*width (m+1) ≤ (2*F.k*width m)^2 := by
    calc
      _ ≤ 2*F.k*(3*width m) := Nat.mul_le_mul_left _ (width_next m)
      _ = 3*(2*F.k*width m) := by ring
      _ ≤ _ := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by nlinarith [width_pos m])
  unfold steps
  rw [mul_pow (100:ℕ) _ 2, ← pow_mul, Nat.mul_comm (2*C+1) 2, pow_mul]
  exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h _)

private lemma δ_width (m : ℕ) : δ m = 1 / (width m : ℝ) := by
  simp [δ, width]

private lemma gain_steps (F : Profile) (C m : ℕ) :
    gain F C (δ m) * δ m * (steps F C m : ℝ) = 2*(F.k:ℝ) := by
  have hp : 0 < (width m : ℝ) := by exact_mod_cast width_pos m
  have hk : 0 < (F.k:ℝ) := by exact_mod_cast (by have := F.hk; omega : 0 < F.k)
  have hd : (1 / (width m : ℝ) / F.k / 2) = (2 * F.k * (width m : ℝ))⁻¹ := by
    field_simp
  rw [gain, δ_width, hd, steps, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul]
  rw [← pow_mul, Nat.mul_comm C 2, inv_pow, pow_succ]
  norm_num
  field_simp

private def big (F : Profile) (C E b p m : ℕ) : ℝ :=
  1024 * ((steps F C m : ℝ) + E + C + b + p + 10)^2

private lemma big_above (F : Profile) (C E b p m : ℕ) :
    1024 * ((steps F C m : ℝ) + E + C + b + p + 10) ≤ big F C E b p m := by
  unfold big
  have hp : (1:ℝ) ≤ (steps F C m : ℝ) + E + C + b + p + 10 := by linarith [Nat.cast_nonneg (α := ℝ) (steps F C m)]
  gcongr
  nlinarith

private lemma big_mono (F : Profile) (C E b p m : ℕ) :
    big F C E b p m ≤ big F C E b p (m+1) := by
  unfold big
  gcongr
  exact steps_mono F C m

private lemma big_next (F : Profile) (C E b p m : ℕ) :
    big F C E b p (m+1) ≤ big F C E b p m ^ 2 := by
  let y := (steps F C m : ℝ) + E + C + b + p + 10
  have h : (steps F C (m+1) : ℝ) ≤ (steps F C m : ℝ) ^ 2 := by exact_mod_cast steps_next F C m
  have h₁ : (steps F C m : ℝ) ≤ y := by unfold y; linarith
  have h₂ : (E:ℝ) + C + b + p + 10 ≤ y := by unfold y; linarith [Nat.cast_nonneg (α := ℝ) (steps F C m)]
  have h₃ : 0 ≤ y := (Nat.cast_nonneg _).trans h₁
  have h₄ : (steps F C (m+1) : ℝ) + E + C + b + p + 10 ≤ 2*y^2 := by
    have hn : 1 ≤ y := by unfold y; linarith [Nat.cast_nonneg (α := ℝ) (steps F C m)]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2]
  calc
    _ ≤ 1024 * (2*y^2)^2 := by unfold big; gcongr
    _ ≤ (1024*y^2)^2 := by nlinarith [sq_nonneg (y^2)]

private lemma big_steps (F : Profile) (C E b p m : ℕ) :
    8 * (steps F C (m+1) : ℝ) ≤ big F C E b p m := by
  have h : (steps F C (m+1) : ℝ) ≤ (steps F C m : ℝ) ^ 2 := by exact_mod_cast steps_next F C m
  unfold big
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  gcongr <;> linarith

private lemma exp_cube {X : ℝ} (hp : 0 ≤ X) : (X/6)^3 ≤ exp (X/2) := by
  calc
    _ ≤ exp (X/6) ^ 3 := pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp (X/6)]) 3
    _ = _ := by rw [← exp_nat_mul]; congr 1; norm_num; ring

private lemma exp_sq (V : ℝ) (hV : 0 ≤ V) : V^2 ≤ exp V := by
  have h : V ≤ exp (V/2) := by
    have h' : (1+V/4)^2 ≤ exp (V/2) := by
      calc
        _ ≤ exp (V/4)^2 := pow_le_pow_left₀ (by positivity)
          (by linarith [add_one_le_exp (V/4)]) 2
        _ = _ := by rw [← exp_nat_mul]; congr 1; norm_num; ring
    nlinarith [sq_nonneg (1-V/4)]
  calc
    _ ≤ exp (V/2)^2 := pow_le_pow_left₀ hV h 2
    _ = _ := by rw [← exp_nat_mul]; congr 1; norm_num; ring

private lemma tree_cost {X Y : ℝ} {C K : ℕ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : Y ≤ X^2)
    (hC : 864*(C:ℝ) ≤ X) (hK : 8*(K:ℝ) ≤ X) :
    (exp (4*Y)^C) ^ (4^K : ℕ) ≤ exp (exp X) := by
  have h₁ : (C:ℝ) * (4*Y) ≤ exp (X/2) := by
    refine le_trans ?_ (exp_cube hX)
    nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg X),
      mul_le_mul_of_nonneg_left hXY (Nat.cast_nonneg (α := ℝ) C)]
  have h₂ : ((4^K : ℕ) : ℝ) ≤ exp (X/2) := by
    rw [Nat.cast_pow]
    norm_num
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4)
      (show (4:ℝ) ≤ exp 4 by linarith [add_one_le_exp 4]) K).trans ?_
    rw [← exp_nat_mul, exp_le_exp]
    linarith
  rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp]
  exact (mul_le_mul h₂ h₁ (by positivity) (exp_pos _).le).trans
    (by rw [← exp_add, add_halves])

private lemma conflict_cost (E P : ℕ) (V k : ℝ) (hk : 2*k ≤ V)
    (hV : 10 ≤ V) (he : (E:ℝ) ≤ V) (hp : (P:ℝ) ≤ V) :
    (exp V)^E * (2*k * exp (-(V^4))) ≤ exp (-(V^2)) ^ P := by
  have h₁ : 2*k ≤ exp (2*k) := by linarith [add_one_le_exp (2*k)]
  have h₂ : (E:ℝ)*V ≤ V^2 := by nlinarith
  have h₃ : (P:ℝ)*V^2 ≤ V^3 := by nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg V)]
  have h₄ : V^3+2*V^2 ≤ V^4 := by
    nlinarith [mul_nonneg (show 0 ≤ V^2-V-2 by nlinarith) (sq_nonneg V)]
  calc
    _ ≤ (exp V)^E * (exp (2*k) * exp (-(V^4))) := by gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
      linarith [show 2*k ≤ V^2 by nlinarith]

private lemma gamma_small (E : ℕ) (V : ℝ) (hp : 0 ≤ V) (hE : (E:ℝ)+5 ≤ V) :
    V^5 * ((exp V)^E * exp (-(V^2))) ≤ 1 := by
  have h : V ≤ exp V := by linarith [add_one_le_exp V]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp h 5) (by positivity :
    0 ≤ (exp V)^E * exp (-(V^2)))).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_one_iff]
  norm_num
  nlinarith

private lemma tail_cost {P E : ℕ} (hP : P ≠ 0) {V k h a b : ℝ}
    (hk₀ : 0 ≤ k) (hk : 2*k ≤ V)
    (hV : 10 ≤ V) (he : (E:ℝ)+5 ≤ V) (hp : (P:ℝ) ≤ V)
    (hh : 0 < h) (hhV : h ≤ V) (haV : a ≤ V) (hbV : b ≤ V) :
    let Q := exp V
    let γ := exp (-(V^2))
    let β := 2*k * exp (-(V^4))
    β ≤ 1/h ∧ Q^E * β ≤ γ^P ∧
      (1+a+b) * (Q^E * β + Q^E * (γ + exp (-Q)) / (1/h)) ≤ 1/h := by
  intro Q γ β
  have hv : 0 ≤ V := by linarith
  have hQ : 1 ≤ Q^E := one_le_pow₀ (one_le_exp_iff.mpr hv)
  have hcost : Q^E * β ≤ γ^P := conflict_cost E P V k hk hV (by linarith) hp
  have hγ : γ ≤ 1/h := by
    unfold γ
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hh (by nlinarith [add_one_le_exp (V^2)])
  have hβ : β ≤ γ :=
    (le_mul_of_one_le_left (by unfold β; positivity) hQ).trans
      (hcost.trans (pow_le_of_le_one (exp_pos _).le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg V))) hP))
  refine ⟨hβ.trans hγ, hcost, ?_⟩
  have ht : exp (-Q) ≤ γ := exp_le_exp.mpr (neg_le_neg (exp_sq V hv))
  have ha' : (1+V+V)*(1+2*V)*V ≤ V^5 := by
    calc
      _ ≤ (3*V)*(3*V)*V := by gcongr <;> linarith
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hv 3) (show 0 ≤ V^2-9 by nlinarith)]
  conv_lhs => rw [one_div, div_inv_eq_mul]
  apply (le_div_iff₀ hh).mpr
  calc
    _ ≤ (1+V+V) * (Q^E * γ + Q^E * (γ+γ)*V) * V := by
      have : 0 ≤ β := by unfold β; positivity
      have : 0 ≤ γ := (exp_pos _).le
      have : 0 ≤ Q := (exp_pos _).le
      gcongr
    _ = ((1+V+V)*(1+2*V)*V) * (Q^E * γ) := by ring
    _ ≤ V^5 * (Q^E * γ) :=
      mul_le_mul_of_nonneg_right ha' (by unfold Q γ; positivity)
    _ ≤ 1 := gamma_small E V hv he

end BudgetOps

open Real in
theorem budgets (p : Profile) (C E b : ℕ) (hC : 1 ≤ C) (hE : 1 ≤ E) :
    ∃ (K : ℕ → ℕ) (R Q γ : ℕ → ℝ), ∀ᶠ m in atTop, BudgetAt p C E b K R Q γ m := by
  let q : ℕ := p.E+p.k+p.M
  let X := big p C E b q
  let V := fun m => exp (X m)
  let R := fun m => exp (4 * X m)
  let Q := fun m => exp (V m)
  let γ := fun m => exp (-(V m ^ 2))
  refine ⟨steps p C, R, Q, γ, Filter.Eventually.of_forall fun m => ?_⟩
  have hk : 1 ≤ steps p C m := (width_pos m).trans (steps_large p C m)
  have hcc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have hee : (1:ℝ) ≤ E := by exact_mod_cast hE
  have hab : 1024 * ((steps p C m : ℝ)+E+C+b+q+10) ≤ X m := big_above p C E b q m
  have hx : 10 ≤ X m := by linarith
  have hc : 864*(C:ℝ) ≤ X m := by linarith
  have hPQ : (p.E:ℝ) ≤ q := by unfold q; push_cast; linarith
  have hKQ : (p.k:ℝ) ≤ q := by unfold q; push_cast; linarith
  have hp : (p.E:ℝ) ≤ X m := by linarith
  have hkq : 2*(p.k:ℝ) ≤ X m := by linarith
  have hb : (b:ℝ) ≤ X m := by linarith
  have he : (E:ℝ)+5 ≤ X m := by linarith
  have hx₀ : 0 ≤ X m := by linarith
  have hx₁ : X m ≤ X (m+1) := big_mono p C E b q m
  have hx₂ : X (m+1) ≤ X m ^ 2 := big_next p C E b q m
  have hv : X m ≤ V m := by unfold V; linarith [add_one_le_exp (X m)]
  have hq : V m ≤ Q m := by unfold Q; linarith [add_one_le_exp (V m)]
  have hw : 0 < (width m : ℝ) := by exact_mod_cast width_pos m
  have hws : (width m : ℝ) ≤ steps p C m := by exact_mod_cast steps_large p C m
  have hss : (steps p C m : ℝ) ≤ steps p C (m+1) := by exact_mod_cast steps_mono p C m
  have hs : 8*(steps p C (m+1) : ℝ) ≤ X m := big_steps p C E b q m
  have hs₁ : (steps p C (m+1) : ℝ) ≤ V m := by linarith
  have hs₀ := hss.trans hs₁
  have hr : R m = V m ^ 4 := by
    unfold R V
    rw [← exp_nat_mul]
    norm_num
  have hr₁ : 4*X m ≤ R m := by unfold R; linarith [add_one_le_exp (4*X m)]
  have hp₀ : p.E ≠ 0 := by unfold Profile.E; positivity
  have hkp : 0 < (p.k:ℝ) := by exact_mod_cast (by have := p.hk; omega : 0 < p.k)
  have hws' : 2*(p.k:ℝ)*width m ≤ steps p C m := by exact_mod_cast steps_ample p C m
  obtain ⟨hβ,hconf,hcost⟩ := tail_cost hp₀ hkp.le (hkq.trans hv) (hx.trans hv) (he.trans hv)
    (hp.trans hv) hw (hws.trans hs₀) hs₀ hs₁
  refine ⟨hk, (gain_steps p C m).ge, by linarith only [hr₁, hx], ?_, ?_, ?_, by linarith only [hx, hv, hq],
    hb.trans (hv.trans hq), ?_, ?_, (exp_pos _).le, ?_, ?_⟩
  · rw [δ_width, div_div, ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity : 0 < (width m : ℝ) * p.k)]
    linarith only [hr₁, hws', hss, hs, mul_pos hkp hw]
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx₁ (by norm_num : (0:ℝ) ≤ 4))
  · rw [hr, δ_width]
    exact hβ
  · exact tree_cost (K := steps p C m) hx₀ hx₀ (hx₁.trans hx₂) hc (by linarith only [hss, hs])
  · exact tree_cost hx₀ (hx₀.trans hx₁) hx₂ hc hs
  · rw [hr]
    exact hconf
  · rw [hr, δ_width]
    exact hcost

end Dyadic

namespace Dyadic

/- Adapted from our earlier three-factor selection proof, following
   Qiu, Hexagon 2612.03576v1, §5. With slopes of either sign, waiting
   points may be near either endpoint. We go back two levels to use
   just the outside quarters of each aligned block. -/
namespace FirstStop

private lemma cover {α ι : Type} (X : Finset α) (S : Finset ι) (V : ι → Finset α)
    (hsub : ∀ x ∈ X, ∃ i ∈ S, x ∈ V i) {c : ℝ} (hV : ∀ i ∈ S, ((V i).card : ℝ) ≤ c) :
    (X.card : ℝ) ≤ (S.card : ℝ) * c := by
  have h : X ⊆ S.biUnion V := fun x hx => Finset.mem_biUnion.mpr (hsub x hx)
  calc
    (X.card : ℝ) ≤ ((∑ i ∈ S, (V i).card : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card h).trans Finset.card_biUnion_le
    _ = ∑ i ∈ S, ((V i).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _i ∈ S, c := Finset.sum_le_sum hV
    _ = _ := by simp

private lemma split_card {α : Type} (X A B : Finset α)
    (hsub : ∀ x ∈ X, x ∈ A ∨ x ∈ B) :
    (X.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
  have h : X ⊆ A ∪ B := fun x hx => Finset.mem_union.mpr (hsub x hx)
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)

private def collect (A : Finset ℕ) (P : ℕ → Prop) := A.filter P

private lemma collected {A : Finset ℕ} {P : ℕ → Prop} {x : ℕ} :
    x ∈ collect A P ↔ x ∈ A ∧ P x := Finset.mem_filter

variable {p : Profile}

private def Density (p : Profile) (P : ℕ → Prop) (j : ℕ) (r : ℝ) : Prop :=
  ∀ z : ℕ, 64*p.M*2^j ∣ z →
    ((collect (block p z j) P).card : ℝ) ≤ r * (64*p.M*2^j)

private lemma Density.le {P : ℕ → Prop} {j : ℕ} {r s : ℝ} (hp : Density p P j r)
    (h : r ≤ s) : Density p P j s := by
  exact fun z hz => (hp z hz).trans (mul_le_mul_of_nonneg_right h (by positivity))

private lemma Density.mono {P Q : ℕ → Prop} {j : ℕ} {r : ℝ} (hp : Density p P j r)
    (h : ∀ x, Q x → P x) : Density p Q j r := by
  intro z hz
  have sub : collect (block p z j) Q ⊆ collect (block p z j) P := by
    intro x hx
    obtain ⟨hx, hq⟩ := collected.mp hx
    exact collected.mpr ⟨hx, h x hq⟩
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) (hp z hz)

private lemma Density.cover₂ {P Q U : ℕ → Prop} {j : ℕ} {r s : ℝ}
    (hp : Density p P j r) (hq : Density p Q j s)
    (h : ∀ x, U x → P x ∨ Q x) : Density p U j (r+s) := by
  intro z hz
  rw [add_mul]
  refine le_trans (split_card _ (collect (block p z j) P) (collect (block p z j) Q) ?_)
    (add_le_add (hp z hz) (hq z hz))
  intro x hx
  obtain ⟨hx, hu⟩ := collected.mp hx
  rcases h x hu with h'|h'
  · exact Or.inl (collected.mpr ⟨hx, h'⟩)
  · exact Or.inr (collected.mpr ⟨hx, h'⟩)

private lemma density_cover {ι : Type} (S : Finset ι) (P : ι → ℕ → Prop)
    {j : ℕ} {r : ℝ} (hp : ∀ i ∈ S, Density p (P i) j r) :
    Density p (fun x => ∃ i ∈ S, P i x) j ((S.card : ℝ) * r) := by
  intro z hz
  rw [mul_assoc]
  refine cover _ S (fun i => collect (block p z j) (P i)) ?_ (fun i hi => hp i hi z hz)
  intro x hx
  obtain ⟨hx, i, hi, hp'⟩ := collected.mp hx
  exact ⟨i, hi, collected.mpr ⟨hx, hp'⟩⟩

private lemma half_dvd {j z : ℕ} (hz : 64*p.M*2^(j+1) ∣ z) :
    64*p.M*2^j ∣ z ∧ 64*p.M*2^j ∣ z+64*p.M*2^j := by
  rw [pow_succ, ← mul_assoc] at hz
  have h := dvd_trans (dvd_mul_right (64*p.M*2^j) 2) hz
  exact ⟨h, dvd_add h (dvd_refl _)⟩

private lemma Density.up {P : ℕ → Prop} {j : ℕ} {r : ℝ} (hp : Density p P j r) :
    Density p P (j+1) r := by
  intro z hz
  obtain ⟨hl,hr⟩ := half_dvd hz
  calc
    _ ≤ ((collect (block p z j) P).card : ℝ) +
        ((collect (block p (z+64*p.M*2^j) j) P).card : ℝ) := by
      apply split_card
      intro x hx
      simp only [collected, block, Finset.mem_Ico, pow_succ, ← mul_assoc] at hx ⊢
      by_cases h : x < z+64*p.M*2^j
      · exact Or.inl ⟨⟨hx.1.1,h⟩,hx.2⟩
      · exact Or.inr ⟨⟨le_of_not_gt h, by omega⟩,hx.2⟩
    _ ≤ r * (64*p.M*2^j) + r * (64*p.M*2^j) := add_le_add (hp z hl) (hp _ hr)
    _ = _ := by rw [pow_succ]; ring

private lemma Density.lift {P : ℕ → Prop} {j k : ℕ} {r : ℝ} (hp : Density p P j r)
    (h : j ≤ k) : Density p P k r := by
  induction k, h using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => exact ih.up

private def Outside (p : Profile) (j x : ℕ) : Prop :=
  ¬(3*p.M*2^j ≤ x % (64*p.M*2^j) ∧ x % (64*p.M*2^j) < 61*p.M*2^j)

private lemma quarters {z j x : ℕ} (hz : 64*p.M*2^(j+2) ∣ z)
    (hx : x ∈ block p z (j+2)) (ho : Outside p (j+2) x) :
    x ∈ block p z j ∨ x ∈ block p (z+3*(64*p.M*2^j)) j := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hx
  have hxz : x % (64*p.M*2^(j+2)) = x-z := by
    calc
      _ = (x-z+z) % (64*p.M*2^(j+2)) := by rw [Nat.sub_add_cancel hl]
      _ = x-z := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hz, add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : x-z < 64*p.M*2^(j+2))]
  unfold Outside at ho
  rw [hxz] at ho
  have hw (c : ℕ) : c*p.M*2^(j+2) = c*(p.M*2^j)*4 := by rw [pow_add]; ring
  rw [hw, hw] at ho
  rw [hw] at hr
  simp only [block,Finset.mem_Ico, mul_assoc]
  omega

private lemma Density.edges {P : ℕ → Prop} {j : ℕ} {r : ℝ} (hp : Density p P j r) :
    Density p (fun x => P x ∧ Outside p (j+2) x) (j+2) (r/2) := by
  intro z hz
  let w := 64*p.M*2^j
  have hz0 : w ∣ z := (half_dvd (half_dvd hz).1).1
  have hz3 : w ∣ z+3*w := dvd_add hz0 (dvd_mul_left w 3)
  refine (split_card _ _ _ ?_).trans
    ((add_le_add (hp z hz0) (hp (z+3*w) hz3)).trans ?_)
  · intro x hx
    obtain ⟨hx,hp',ho⟩ := collected.mp hx
    rcases quarters hz hx ho with hl|hr
    · exact Or.inl (collected.mpr ⟨hl,hp'⟩)
    · exact Or.inr (collected.mpr ⟨hr,hp'⟩)
  · rw [pow_add]
    exact le_of_eq (by ring)


private def Level (S : Finset ℕ) (Y : ℕ → ℕ → Prop) (j x : ℕ) : Prop :=
  ∃ n ∈ S.filter (fun n => Nat.log 2 n = j), Y n x

private def Waiting (p : Profile) (S X : Finset ℕ) (Y : ℕ → ℕ → Prop) (N : ℕ → ℕ) (j x : ℕ) : Prop :=
  x ∈ X ∧ Nat.log 2 (N x) ≤ j ∧
    ∀ n ∈ S, N x ≤ n → Nat.log 2 n ≤ j → Interior p x n → Y n x

private lemma level_bound {S : Finset ℕ} {b : ℕ} (hS : Sparse b S)
    {Y : ℕ → ℕ → Prop} {β : ℝ} (hβ : 0 ≤ β)
    (hY : ∀ n ∈ S, Density p (Y n) (Nat.log 2 n) β) (j : ℕ) :
    Density p (Level S Y j) j (b * β) := by
  let A := S.filter fun n => Nat.log 2 n = j
  have he (n : ℕ) (hn : n ∈ A) : Density p (Y n) j β := by
    obtain ⟨hn',he⟩ := Finset.mem_filter.mp hn
    rw [← he]
    exact hY n hn'
  exact (density_cover A Y he).le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hS.2 j)) hβ)

private lemma waiting_bound {S X : Finset ℕ} {b : ℕ} (hS : Sparse b S)
    {Y : ℕ → ℕ → Prop} {β : ℝ} (hβ : 0 ≤ β)
    (hY : ∀ n ∈ S, Density p (Y n) (Nat.log 2 n) β) (N : ℕ → ℕ)
    (hN : ∀ x ∈ X, N x ∈ S ∧ Y (N x) x) (j : ℕ) :
    Density p (Waiting p S X Y N j) j (4*b*β) := by
  have here := level_bound hS hβ hY
  have hbn : 0 ≤ (b:ℝ)*β := by positivity
  have birth (x i : ℕ) (hx : x ∈ X) (hi : Nat.log 2 (N x) = i) : Level S Y i x :=
    ⟨N x,Finset.mem_filter.mpr ⟨(hN _ hx).1,hi⟩,(hN _ hx).2⟩
  have lower {x i k : ℕ} (hx : Waiting p S X Y N i x) (hk : k ≤ i)
      (hn : Nat.log 2 (N x) ≤ k) : Waiting p S X Y N k x :=
    ⟨hx.1,hn,fun n hm hnx hn' => hx.2.2 n hm hnx (hn'.trans hk)⟩
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ((here 0).le (s := 4*b*β) (by linarith)).mono ?_
    exact fun x hx => birth x 0 hx.1 (Nat.eq_zero_of_le_zero hx.2.1)
  | one =>
    refine ((here 0).up.cover₂ (U := Waiting p S X Y N 1) (here 1) ?_).le (by linarith)
    intro x hx
    have hn := hx.2.1
    by_cases he : Nat.log 2 (N x) = 0
    · exact Or.inl (birth _ _ hx.1 he)
    · exact Or.inr (birth _ _ hx.1 (by omega))
  | more j ih0 ih1 =>
    by_cases hex : ∃ n ∈ S, Nat.log 2 n = j+2
    · obtain ⟨n,hn,he⟩ := hex
      have recent := (here (j+1)).up.cover₂
        (U := fun x => Level S Y (j+1) x ∨ Level S Y (j+2) x) (here (j+2)) (fun _ h => h)
      refine (recent.cover₂ (U := Waiting p S X Y N (j+2)) ih0.edges ?_).le
        (le_of_eq (by ring))
      intro x hx
      by_cases hy : Level S Y (j+1) x ∨ Level S Y (j+2) x
      · exact Or.inl hy
      have hold : Nat.log 2 (N x) ≤ j := by
        have hnx := hx.2.1
        have hne : Nat.log 2 (N x) ≠ j+1 := fun h => hy (Or.inl (birth _ _ hx.1 h))
        have hne' : Nat.log 2 (N x) ≠ j+2 := fun h => hy (Or.inr (birth _ _ hx.1 h))
        omega
      refine Or.inr ⟨lower hx (by omega) hold, ?_⟩
      intro hint
      have hlt : N x ≤ n := by
        by_contra! h
        have hle := Nat.log_mono_right (b := 2) h.le
        omega
      have hmem : Interior p x n := by rwa [Interior, he]
      exact hy (Or.inr ⟨n,Finset.mem_filter.mpr ⟨hn,he⟩,hx.2.2 n hn hlt he.le hmem⟩)
    · refine ih1.up.mono ?_
      intro x hx
      have hnx := hx.2.1
      have hne : Nat.log 2 (N x) ≠ j+2 := fun h => hex ⟨N x,(hN x hx.1).1,h⟩
      exact lower hx (by omega) (by omega)


private def Good (p : Profile) (S : Finset ℕ) (Y : ℕ → ℕ → Prop) (N : ℕ → ℕ) (x m : ℕ) : Prop :=
  m ∈ S ∧ N x ≤ m ∧ Interior p x m ∧ ¬Y m x

private def First (p : Profile) (S : Finset ℕ) (Y : ℕ → ℕ → Prop) (N : ℕ → ℕ) (x m : ℕ) : Prop :=
  Good p S Y N x m ∧ ∀ n, Good p S Y N x n → m ≤ n

private lemma choose_first (S : Finset ℕ) (Y : ℕ → ℕ → Prop) (N : ℕ → ℕ) :
    ∃ M : ℕ → ℕ, ∀ x, (∃ m, Good p S Y N x m) → First p S Y N x (M x) := by
  classical
  refine ⟨fun x => if h : ∃ m, Good p S Y N x m then Nat.find h else 0, ?_⟩
  intro x h
  simp only [dite_eq_left h]
  exact ⟨Nat.find_spec h, fun _ hn => Nat.find_min' h hn⟩

private lemma earlier_wait {S X : Finset ℕ} {Y : ℕ → ℕ → Prop} {N M : ℕ → ℕ}
    {x y L : ℕ} (hx : x ∈ X) (hy : 0 < N y) (hfirst : First p S Y N x (M x))
    (hc : N y < 2^L * M x) (hfar : Nat.log 2 (N x) < Nat.log 2 (N y) - L) :
    Waiting p S X Y N (Nat.log 2 (N y) - L - 1) x := by
  refine ⟨hx, by omega, ?_⟩
  intro n hn hnx hlog hi
  by_contra h
  have hmin := hfirst.2 n ⟨hn,hnx,hi,h⟩
  have hle : L + (Nat.log 2 n).succ ≤ Nat.log 2 (N y) := by omega
  apply (not_lt_of_ge (Nat.pow_log_le_self 2 hy.ne'))
  calc
    N y < 2^L * M x := hc
    _ ≤ 2^L * n := Nat.mul_le_mul_left _ hmin
    _ < 2^L * 2^(Nat.log 2 n).succ :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
        (by positivity)
    _ = 2^(L + (Nat.log 2 n).succ) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hle

private lemma nearby_bound {S : Finset ℕ} {b : ℕ} (hS : Sparse b S)
    {Y : ℕ → ℕ → Prop} {β : ℝ} (hβ : 0 ≤ β)
    (hY : ∀ n ∈ S, Density p (Y n) (Nat.log 2 n) β) {j k : ℕ} (hj : k ≤ j) (L : ℕ) :
    Density p (fun x => ∃ i ∈ Finset.Icc (k-L) k, Level S Y i x) j
      (((L:ℝ)+1) * (b*β)) := by
  refine (density_cover (r := (b:ℝ)*β) (Finset.Icc (k-L) k) (Level S Y) ?_).le ?_
  · intro i hi
    exact (level_bound hS hβ hY i).lift ((Finset.mem_Icc.mp hi).2.trans hj)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (by rw [Nat.card_Icc]; omega :
      (Finset.Icc (k-L) k).card ≤ L+1)

private def Earlier (Z : Finset ℕ) (N M : ℕ → ℕ) (L y x : ℕ) : Prop :=
  x ∈ Z ∧ N x ≤ N y ∧ N y < 2^L * M x

private lemma earlier_bound {S X Z : Finset ℕ} {b j : ℕ} (hS : Sparse b S)
    {Y : ℕ → ℕ → Prop} {β : ℝ} (hβ : 0 ≤ β)
    (hY : ∀ n ∈ S, Density p (Y n) (Nat.log 2 n) β) {N M : ℕ → ℕ}
    (hN : ∀ x ∈ X, N x ∈ S ∧ Y (N x) x) (hsub : Z ⊆ X)
    (hf : ∀ x ∈ Z, First p S Y N x (M x)) {y : ℕ} (hy : y ∈ Z)
    (hj : Nat.log 2 (N y) ≤ j) (L : ℕ) :
    Density p (Earlier Z N M L y) j (b*((L:ℝ)+5)*β) := by
  let k := Nat.log 2 (N y)
  have h1 := (waiting_bound hS hβ hY N hN (k-L-1)).lift
    (show k-L-1 ≤ j from le_trans (by omega : k-L-1 ≤ k) hj)
  have h2 := nearby_bound hS hβ hY hj L
  refine (h1.cover₂ (U := Earlier Z N M L y) h2 ?_).le (le_of_eq (by ring))
  intro x hx
  obtain ⟨hx,hxy,hc⟩ := hx
  by_cases hn : Nat.log 2 (N x) < k-L
  · exact Or.inl (earlier_wait (hsub hx) (hS.1 _ (hN y (hsub hy)).1) (hf x hx) hc hn)
  · obtain ⟨hs,hy'⟩ := hN x (hsub hx)
    exact Or.inr ⟨Nat.log 2 (N x),
      Finset.mem_Icc.mpr ⟨le_of_not_gt hn,Nat.log_mono_right hxy⟩,
      N x,Finset.mem_filter.mpr ⟨hs,rfl⟩,hy'⟩

private lemma pair_bound (Z : Finset ℕ) (N M : ℕ → ℕ) (L : ℕ) {c : ℝ}
    (h : ∀ y ∈ Z, ((collect Z (Earlier Z N M L y)).card : ℝ) ≤ c) :
    (((Z ×ˢ Z).filter fun p => Conflict L N M p.1 p.2).card : ℝ) ≤
      (Z.card : ℝ) * (c+c) := by
  let A (y : ℕ) := collect Z (Earlier Z N M L y)
  let B (y : ℕ) := (A y).image (fun x => (x,y)) ∪ (A y).image (fun x => (y,x))
  refine cover _ Z B ?_ ?_
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hxy,hc⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    rcases le_total (N x) (N y) with hle|hle
    · exact ⟨y,hy,Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x,collected.mpr ⟨hx,hx,hle,hc.1⟩,rfl⟩)⟩
    · exact ⟨x,hx,Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨y,collected.mpr ⟨hy,hy,hle,hc.2⟩,rfl⟩)⟩
  · intro y hy
    have hcard : (B y).card ≤ (A y).card + (A y).card :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hr : ((B y).card : ℝ) ≤ ((A y).card : ℝ) + (A y).card := by
      exact_mod_cast hcard
    exact hr.trans (add_le_add (h y hy) (h y hy))

private lemma conflict_bound {S X Z : Finset ℕ} {b j z : ℕ} (hS : Sparse b S)
    {Y : ℕ → ℕ → Prop} {β : ℝ} (hβ : 0 ≤ β)
    (hY : ∀ n ∈ S, Density p (Y n) (Nat.log 2 n) β) {N M : ℕ → ℕ}
    (hN : ∀ x ∈ X, N x ∈ S ∧ Y (N x) x) (hsub : Z ⊆ X)
    (hf : ∀ x ∈ Z, First p S Y N x (M x)) (hz : 64*p.M*2^j ∣ z)
    (hZ : Z ⊆ block p z j) (hj : ∀ n ∈ S, Nat.log 2 n ≤ j) (L : ℕ) :
    (((Z ×ˢ Z).filter fun p => Conflict L N M p.1 p.2).card : ℝ) ≤
      2*b*((L:ℝ)+5)*β * ((64*p.M*2^j : ℕ) : ℝ)^2 := by
  have hcard : (Z.card : ℝ) ≤ 64*p.M*2^j := by
    have ht : Z.card ≤ 64*p.M*2^j := by simpa [block] using Finset.card_le_card hZ
    exact_mod_cast ht
  let c : ℝ := b*((L:ℝ)+5)*β * (64*p.M*2^j)
  have hc : 0 ≤ c := by unfold c; positivity
  have hpair (y : ℕ) (hy : y ∈ Z) : ((collect Z (Earlier Z N M L y)).card : ℝ) ≤ c := by
    have hlocal := earlier_bound hS hβ hY hN hsub hf hy (hj _ (hN y (hsub hy)).1) L
    have hinc : collect Z (Earlier Z N M L y) ⊆ collect (block p z j) (Earlier Z N M L y) :=
      fun x hx => collected.mpr ⟨hZ (collected.mp hx).1,(collected.mp hx).2⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hinc)) (hlocal z hz)
  refine (pair_bound Z N M L hpair).trans
    ((mul_le_mul_of_nonneg_right hcard (add_nonneg hc hc)).trans ?_)
  unfold c
  push_cast
  exact le_of_eq (by ring)

private lemma stop_count {S Z : Finset ℕ} {z j b L U : ℕ} {R A t β γ : ℝ}
    {N M : ℕ → ℕ} {f g : Tuple p} (hs : Stable p R A L f g S)
    (ht : 0 < t) (hg : 0 ≤ γ) (hp : 2*b*((L:ℝ)+5)*β ≤ γ^p.E)
    (hu : U ∈ S) (hu1 : U ≤ 64*p.M*2^j) (hu2 : 64*p.M*2^j ≤ 64*p.M*U)
    (hZ : Z ⊆ block p z j)
    (had : ∀ x ∈ Z, N x ∈ S ∧ M x ∈ S ∧ N x ≤ M x ∧ M x ≤ U)
    (hcf : (((Z ×ˢ Z).filter fun p => Conflict L N M p.1 p.2).card : ℝ) ≤
      2*b*((L:ℝ)+5)*β * ((64*p.M*2^j : ℕ) : ℝ)^2)
    (hlo : ∀ x ∈ Z,
      t ≤ |(avg p f x (N x)-avg p g x (N x))-(avg p f x (M x)-avg p g x (M x))|) :
    (Z.card : ℝ) ≤ (A*(γ+Real.exp (-R))/t)*(64*p.M*2^j) := by
  have h := hs U hu z (64*p.M*2^j) hu1 hu2 Z hZ N M had γ hg
    (hcf.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _)))
  have hsum := (Finset.sum_le_sum hlo).trans h
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  push_cast at hsum
  rw [div_mul_eq_mul_div]
  refine (le_div_iff₀ ht).mpr (hsum.trans (le_of_eq ?_))
  ring

private lemma single {S X : Finset ℕ} {b L U : ℕ} {R A t β γ : ℝ}
    {N : ℕ → ℕ} {Y : ℕ → ℕ → Prop} {f g : Tuple p} (hs : Stable p R A L f g S)
    (hS : Sparse b S) (hβ : 0 ≤ β) (ht : 0 < t) (hg : 0 ≤ γ)
    (hp : 2*b*((L:ℝ)+5)*β ≤ γ^p.E)
    (hY : ∀ n ∈ S, Density p (Y n) (Nat.log 2 n) β)
    (hN : ∀ x ∈ X, N x ∈ S ∧ Y (N x) x)
    (hc : ∀ x ∈ X, ∀ m, Good p S Y N x m →
      t ≤ |(avg p f x (N x)-avg p g x (N x))-(avg p f x m-avg p g x m)|)
    (hu : U ∈ S) (hm : ∀ n ∈ S, n ≤ U) :
    Density p (fun x => x ∈ X) (Nat.log 2 U) (4*b*β + A*(γ+Real.exp (-R))/t) := by
  let j := Nat.log 2 U
  have hj (n : ℕ) (hn : n ∈ S) : Nat.log 2 n ≤ j := Nat.log_mono_right (hm n hn)
  have hu1 : U ≤ 64*p.M*2^j := by
    have hlt : U < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) U
    rw [pow_succ, mul_comm] at hlt
    exact hlt.le.trans (Nat.mul_le_mul_right _ (by have h := p.hM; omega))
  have hu2 : 64*p.M*2^j ≤ 64*p.M*U :=
    Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (hS.1 _ hu).ne')
  obtain ⟨M, hM⟩ := choose_first (p := p) S Y N
  intro z hz
  let Z := collect (block p z j) fun x => x ∈ X ∧ ∃ m, Good p S Y N x m
  have hZ : Z ⊆ block p z j := fun _ h => (collected.mp h).1
  have hsub : Z ⊆ X := fun _ h => (collected.mp h).2.1
  have hf (x : ℕ) (hx : x ∈ Z) : First p S Y N x (M x) := hM _ (collected.mp hx).2.2
  have had (x : ℕ) (hx : x ∈ Z) : N x ∈ S ∧ M x ∈ S ∧ N x ≤ M x ∧ M x ≤ U :=
    ⟨(hN _ (hsub hx)).1, (hf x hx).1.1, (hf x hx).1.2.1, hm _ (hf x hx).1.1⟩
  have hcf := conflict_bound hS hβ hY hN hsub hf hz hZ hj L
  have hstop := stop_count hs ht hg hp hu hu1 hu2 hZ had hcf
    (fun x hx => hc x (hsub hx) (M x) (hf x hx).1)
  have hwait := waiting_bound hS hβ hY N hN j z hz
  rw [add_mul]
  refine (split_card _ _ _ ?_).trans (add_le_add hwait hstop)
  intro x hx
  obtain ⟨hblock,hx⟩ := collected.mp hx
  by_cases hex : ∃ m, Good p S Y N x m
  · exact Or.inr (collected.mpr ⟨hblock,hx,hex⟩)
  · refine Or.inl (collected.mpr ⟨hblock,hx,hj _ (hN x hx).1,?_⟩)
    intro m hm' hle _ hi
    by_contra hn
    exact hex ⟨m,hm',hle,hi,hn⟩

private lemma many {T X D : Finset ℕ} {Q : Finset (Finset ℕ)}
    {b L j : ℕ} {R A t β γ : ℝ}
    {N : ℕ → ℕ} {Y : ℕ → ℕ → Prop} {f g : Tuple p}
    (hT : Sparse b T) (hβ : 0 ≤ β) (ht : 0 < t) (hg : 0 ≤ γ) (hA : 0 ≤ A)
    (hp : 2*b*((L:ℝ)+5)*β ≤ γ^p.E)
    (hj : ∀ n ∈ T, Nat.log 2 n ≤ j)
    (hY : ∀ n ∈ T, Density p (Y n) (Nat.log 2 n) β)
    (hN : ∀ x ∈ X, N x ∈ T ∧ Y (N x) x ∧ ∀ m ∈ T, N x ≤ m → Interior p x m → ¬ Y m x →
      t ≤ |(avg p f x (N x)-avg p g x (N x))-(avg p f x m-avg p g x m)|)
    (hcover : ∀ n ∈ T, n ∈ D ∨ ∃ S ∈ Q, n ∈ S)
    (hseg : ∀ S ∈ Q, Segment T S ∧ Stable p R A L f g S) :
    Density p (fun x => x ∈ X) j
      (D.card*β + Q.card*(4*b*β + A*(γ+Real.exp (-R))/t)) := by
  have hdiscard : Density p (fun x => ∃ n ∈ D ∩ T, Y n x) j (D.card*β) := by
    have hy (n : ℕ) (hn : n ∈ D ∩ T) : Density p (Y n) j β :=
      (hY _ (Finset.mem_inter.mp hn).2).lift (hj _ (Finset.mem_inter.mp hn).2)
    exact (density_cover (D ∩ T) Y hy).le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card Finset.inter_subset_left)) hβ)
  let V (S : Finset ℕ) := X.filter fun x => N x ∈ S
  have hs (S : Finset ℕ) (hS : S ∈ Q) :
      Density p (fun x => x ∈ V S) j (4*b*β + A*(γ+Real.exp (-R))/t) := by
    obtain ⟨hST,hs⟩ := hseg S hS
    rcases S.eq_empty_or_nonempty with rfl|hne
    · intro z _
      simp [collect, V]
      positivity
    let U := S.max' hne
    have hu : U ∈ S := S.max'_mem hne
    have hsp : Sparse b S := by
      refine ⟨fun n hn => hT.1 _ (hST.1 hn), fun i => ?_⟩
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hST.1)).trans (hT.2 i)
    have hn (x : ℕ) (hx : x ∈ V S) : N x ∈ S ∧ Y (N x) x := by
      obtain ⟨hx,hxs⟩ := Finset.mem_filter.mp hx
      exact ⟨hxs,(hN _ hx).2.1⟩
    refine (single (U := U) hs hsp hβ ht hg hp (fun n hn => hY n (hST.1 hn)) hn
      ?_ hu (fun _ hn => Finset.le_max' _ _ hn)).lift (hj _ (hST.1 hu))
    intro x hx m hm
    exact (hN x (Finset.mem_filter.mp hx).1).2.2 m (hST.1 hm.1) hm.2.1 hm.2.2.1 hm.2.2.2
  refine hdiscard.cover₂ (density_cover Q (fun S x => x ∈ V S) hs) ?_
  intro x hx
  obtain ⟨hn,hy,_⟩ := hN x hx
  rcases hcover (N x) hn with hd|⟨S,hq,hns⟩
  · exact Or.inl ⟨N x, Finset.mem_inter.mpr ⟨hd,hn⟩,hy⟩
  · exact Or.inr ⟨S,hq,Finset.mem_filter.mpr ⟨hx,hns⟩⟩

private lemma power_budget {A R : ℝ} (hR : 2 ≤ R) {c : ℕ} (hc : 1 ≤ c)
    (ha : A = R^c) : R ≤ A ∧ 16*A^2 ≤ R^(2*c+4) := by
  subst A
  have hr : 1 ≤ R := by linarith
  refine ⟨?_, ?_⟩
  · simpa only [pow_one] using pow_le_pow_right₀ hr hc
  · rw [pow_add, Nat.mul_comm 2 c, pow_mul, mul_comm (16:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_trans (by norm_num : (16:ℝ) ≤ 2^4)
      (pow_le_pow_left₀ (by norm_num) hR 4)

private lemma pair_budget {A P : ℝ} (ha : 2 ≤ A) (hP : 16*A^2 ≤ P)
    {b L : ℕ} (hb : (b:ℝ) ≤ A) (hL : (L:ℝ) ≤ A) :
    2*b*((L:ℝ)+5) ≤ P := by
  calc
    _ ≤ 2*A*(A+5) := by gcongr
    _ ≤ 16*A^2 := by nlinarith
    _ ≤ _ := hP

private lemma density_budget {A P : ℝ} (ha : 2 ≤ A) (hP : 16*A^2 ≤ P)
    {b d q : ℕ} (hb : (b:ℝ) ≤ A) (hd : (d:ℝ) ≤ A) (hq : (q:ℝ) ≤ A)
    {β u t : ℝ} (ht : 0 < t) (hβ : 0 ≤ β) (hu : 0 ≤ u) :
    (d:ℝ)*β + (q:ℝ)*(4*b*β+A*u/t) ≤ P*β+P*u/t := by
  have ha0 : 0 ≤ A := by linarith
  calc
    _ ≤ A*β+A*(4*A*β+A*u/t) := by gcongr
    _ = (A + 4*A^2)*β+A^2*u/t := by ring
    _ ≤ _ := by
      have h1 : A + 4*A^2 ≤ P := by nlinarith
      have h2 : A^2 ≤ P := by nlinarith [sq_nonneg A]
      gcongr

end FirstStop

open FirstStop in
theorem selection (p : Profile) (h : StructuredMean p) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ b : ℕ, (b:ℝ) ≤ R →
    ∀ T : Finset ℕ, Sparse b T → ∀ f g : Tuple p,
      (∀ i, Structured p.m R (f i)) → (∀ i, Structured p.m R (g i)) →
    ∀ t β γ : ℝ, 0 < t → 0 ≤ β → 0 ≤ γ → R^C*β ≤ γ^p.E →
    ∀ a j : ℕ, 64*p.M*2^j ∣ a → (∀ n ∈ T, Nat.log 2 n ≤ j) →
    ∀ Y : ℕ → ℕ → Prop, (∀ n ∈ T, ∀ z : ℕ, 64*p.M*2^(Nat.log 2 n) ∣ z →
      (((block p z (Nat.log 2 n)).filter (Y n)).card : ℝ) ≤ β*(64*p.M*2^(Nat.log 2 n))) →
    ∀ X : Finset ℕ, X ⊆ block p a j → ∀ N : ℕ → ℕ,
      (∀ x ∈ X, N x ∈ T ∧ Y (N x) x ∧ ∀ n ∈ T, N x ≤ n → Interior p x n → ¬ Y n x →
        t ≤ |(avg p f x (N x)-avg p g x (N x))-(avg p f x n-avg p g x n)|) →
    (X.card : ℝ) ≤ (R^C*β+R^C*(γ+Real.exp (-R))/t)*(64*p.M*2^j) := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨2*c+4,by omega,?_⟩
  intro R hR b hb T hT f g hf hg t β γ ht hβ hγ hp a j ha hj Y hY X hX N hN
  obtain ⟨L,D,Q,_,hL,hD,hQ,hcov,hseg⟩ := hs R hR b hb T hT f g hf hg
  obtain ⟨hr,hp'⟩ := power_budget hR hc (rfl : R^c = R^c)
  have ha' := hR.trans hr
  have hconf := (mul_le_mul_of_nonneg_right
    (pair_budget ha' hp' (hb.trans hr) hL) hβ).trans hp
  have hlocal : ∀ n ∈ T, Density p (Y n) (Nat.log 2 n) β := hY
  have hX' := many hT hβ ht hγ (by linarith : 0 ≤ R^c) hconf hj hlocal hN hcov hseg
  have hd := density_budget ha' hp' (hb.trans hr) hD hQ ht hβ
    (show 0 ≤ γ + Real.exp (-R) by positivity)
  have hsub : X ⊆ collect (block p a j) (fun x => x ∈ X) :=
    fun _ hx => collected.mpr ⟨hX hx,hx⟩
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hX'.le hd a ha)

end Dyadic

namespace Dyadic

/- We use the stable segments of Qiu, Hexagon 2612.03576v1, Sections 4 and 5.
   To select jumps with few conflicts we assign points in batches ordered by
   the earliest available right endpoints. This generalizes our proof for
   slopes 1, 2 and 3 to an arbitrary profile. -/
namespace JumpAux
open Finset

private def Apart (P : Finset (ℕ × ℕ)) : Prop :=
  (P : Set (ℕ × ℕ)).Pairwise (fun p q => p.2 < q.1 ∨ q.2 < p.1)

private theorem apart_sub {P S : Finset (ℕ × ℕ)} (hp : Apart P) (hs : S ⊆ P) : Apart S :=
  Set.Pairwise.mono (show (S : Set (ℕ × ℕ)) ⊆ P from hs) hp

private theorem left_count {P : Finset (ℕ × ℕ)} (hp : Apart P)
    (he : ∀ p ∈ P, p.1 < p.2) {T : Finset ℕ} (ht : ∀ p ∈ P, p.1 ∈ T) :
    P.card ≤ T.card := by
  refine card_le_card_of_injOn Prod.fst (fun p h => ht p h) ?_
  intro p h q k eq
  by_contra hne
  have hd := hp h k hne
  have h1 := he p h
  have h2 := he q k
  omega

private theorem across {P : Finset (ℕ × ℕ)} (hp : Apart P) (M : ℕ)
    (he : ∀ p ∈ P, M ≤ p.2) :
    (P.filter fun p => p.1 < M).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro p h q k
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨k1,k2⟩ := mem_filter.mp k
  by_contra hne
  rcases hp h1 k1 hne with h' | h'
  · exact (he p h1).not_gt (h'.trans k2)
  exact (he q k1).not_gt (h'.trans h2)

private theorem window {b : ℕ} {T : Finset ℕ} (ht : Sparse b T) (L M : ℕ) :
    (T.filter fun n => M ≤ n ∧ n < 2 ^ L * M).card ≤ b * (L+1) := by
  let J := Icc (Nat.log 2 M) (Nat.log 2 M + L)
  let B := fun j => T.filter fun n => Nat.log 2 n = j
  have key : (T.filter fun n => M ≤ n ∧ n < 2 ^ L * M) ⊆ J.biUnion B := by
    intro n hn
    obtain ⟨h,h1,h2⟩ := mem_filter.mp hn
    have hlen : n < 2 ^ (L + (Nat.log 2 M).succ) := by
      rw [pow_add]
      exact h2.trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) M)
        (by positivity))
    have hj := Nat.log_lt_of_lt_pow (ht.1 n h).ne' hlen
    refine mem_biUnion.mpr ⟨Nat.log 2 n, mem_Icc.mpr ⟨Nat.log_mono_right h1, ?_⟩,
      mem_filter.mpr ⟨h,rfl⟩⟩
    omega
  apply (card_le_card key).trans
  apply (card_biUnion_le_card_mul J B b (fun a _ => ht.2 a)).trans
  have hj : J.card = L+1 := by unfold J; rw [Nat.card_Icc]; omega
  rw [hj, Nat.mul_comm]

private theorem clipped {P : Finset (ℕ × ℕ)} {T : Finset ℕ} {b : ℕ}
    (ht : Sparse b T) (L M : ℕ)
    (hp : Apart P) (he : ∀ p ∈ P, p.1 ∈ T ∧ p.1 < p.2 ∧ M ≤ p.2) :
    P.card ≤ (P.filter fun p => 2^L*M ≤ p.1).card + (1 + b*(L+1)) := by
  let A := P.filter (fun p => p.1 < M)
  let B := P.filter (fun p => M ≤ p.1 ∧ p.1 < 2^L*M)
  let C := P.filter (fun p => 2^L*M ≤ p.1)
  have hA : A.card ≤ 1 := across hp M (fun p h => (he p h).2.2)
  have hB : B.card ≤ b*(L+1) := by
    apply le_trans _ (window ht L M)
    refine left_count (apart_sub hp (filter_subset _ P))
      (fun p h => (he p (mem_filter.mp h).1).2.1) ?_
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(he p h).1, h'⟩
  have hsub : P ⊆ C ∪ (A ∪ B) := by
    intro p h
    simp only [A,B,C,mem_union,mem_filter,h,true_and]
    omega
  exact (card_le_card hsub).trans <| (card_union_le C _).trans <|
    Nat.add_le_add_left ((card_union_le A B).trans (Nat.add_le_add hA hB)) _

private theorem first_batch (c : ℕ → ℕ) (q : ℕ) (X : Finset ℕ) (h : q ≤ X.card) :
    ∃ Z ⊆ X, Z.card = q ∧ ∀ x ∈ Z, ∀ y ∈ X \ Z, c x ≤ c y := by
  induction q generalizing X with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ q ih =>
    obtain ⟨x,hx,hmin⟩ := X.exists_min_image c (card_pos.mp (by omega))
    obtain ⟨Y, hY, hc, hs⟩ := ih (X.erase x) (by rw [card_erase_of_mem hx]; omega)
    have he : x ∉ Y := fun h' => notMem_erase _ _ (hY h')
    refine ⟨insert x Y, insert_subset hx (hY.trans (erase_subset _ _)),
      (card_insert_of_notMem he).trans (congrArg Nat.succ hc), ?_⟩
    intro z hz y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    rw [mem_insert, not_or] at hn
    rcases mem_insert.mp hz with hzx | hz
    · rw [hzx]; exact hmin y hy
    exact hs z hz y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn.1,hy⟩,hn.2⟩)

private def clashes (L : ℕ) (X : Finset ℕ) (u : ℕ → ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ X).filter (fun p => Conflict L (fun x => (u x).1) (fun x => (u x).2) p.1 p.2)

private theorem join_batch (L : ℕ) (X Z : Finset ℕ) (hz : Z ⊆ X)
    (u g : ℕ → ℕ × ℕ) (hs : ∀ x ∈ Z, ∀ y ∈ X \ Z, 2^L * (u x).2 ≤ (g y).1)
    (hc : (clashes L (X \ Z) g).card ≤ Z.card * (X \ Z).card) :
    (clashes L X (fun i => if i ∈ Z then u i else g i)).card ≤ Z.card * X.card := by
  have sub : clashes L X (fun i => if i ∈ Z then u i else g i) ⊆
      (Z ×ˢ Z) ∪ clashes L (X \ Z) g := by
    rintro ⟨x,y⟩ h
    rw [clashes, mem_filter, mem_product] at h
    obtain ⟨⟨hx,hy⟩,hxy,hyx⟩ := h
    by_cases h₁ : x ∈ Z <;> by_cases h₂ : y ∈ Z
    · exact mem_union_left _ (mem_product.mpr ⟨h₁,h₂⟩)
    · simp only [ite_eq_left h₁, ite_eq_right h₂] at hxy
      exact ((hs x h₁ y (mem_sdiff.mpr ⟨hy,h₂⟩)).not_gt hxy).elim
    · simp only [ite_eq_left h₂, ite_eq_right h₁] at hyx
      exact ((hs y h₂ x (mem_sdiff.mpr ⟨hx,h₁⟩)).not_gt hyx).elim
    · simp only [ite_eq_right h₁, ite_eq_right h₂] at hxy hyx
      exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_sdiff.mpr ⟨hx,h₁⟩,mem_sdiff.mpr ⟨hy,h₂⟩⟩,hxy,hyx⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_product]
  apply (Nat.add_le_add_left hc _).trans
  rw [← Nat.mul_add, card_sdiff_of_subset hz,
    Nat.add_sub_of_le (card_le_card hz)]

/-- Split the points into at most r groups, with no conflicts between groups. -/
private theorem batch {T : Finset ℕ} {b : ℕ} (ht : Sparse b T)
    (L q r : ℕ) (hq : 0 < q) (X : Finset ℕ) (P : ℕ → Finset (ℕ × ℕ))
    (hx : X.card ≤ r*q)
    (hp : ∀ x ∈ X, r*(1+b*(L+1)) ≤ (P x).card ∧ Apart (P x) ∧
      ∀ p ∈ P x, p.1 ∈ T ∧ p.1 < p.2) :
    ∃ u : ℕ → ℕ × ℕ, (∀ x ∈ X, u x ∈ P x) ∧ (clashes L X u).card ≤ q*X.card := by
  induction r generalizing X P with
  | zero =>
    have he : X = ∅ := card_eq_zero.mp (by simpa using hx)
    exact ⟨fun _ => (0,0), by simp [he], by simp [he,clashes]⟩
  | succ r ih =>
    have first (x : ℕ) : ∃ p, x ∈ X → p ∈ P x ∧ ∀ s ∈ P x, p.2 ≤ s.2 := by
      by_cases hm : x ∈ X
      · have hpos := lt_of_lt_of_le (show 0 < (r+1)*(1+b*(L+1)) by positivity) (hp x hm).1
        obtain ⟨p,hp',he⟩ := (P x).exists_min_image Prod.snd (card_pos.mp hpos)
        exact ⟨p, fun _ => ⟨hp', he⟩⟩
      exact ⟨(0,0), fun h => (hm h).elim⟩
    choose u hu using first
    by_cases hs : X.card ≤ q
    · refine ⟨u, fun x h => (hu x h).1, ?_⟩
      apply (card_filter_le _ _).trans
      rw [card_product]
      exact Nat.mul_le_mul_right _ hs
    obtain ⟨Z,hZ,hc,hf⟩ := first_batch (fun i => (u i).2) q X (by omega)
    obtain ⟨w, hw, high⟩ := Z.exists_max_image (fun i => (u i).2) (card_pos.mp (by omega))
    let M := (u w).2
    let P' := fun x => (P x).filter (fun p => 2^L*M ≤ p.1)
    have hx' : (X \ Z).card ≤ r*q := by
      rw [card_sdiff_of_subset hZ, hc]
      rw [Nat.succ_mul] at hx
      omega
    have hp' (y : ℕ) (hy : y ∈ X \ Z) :
        r*(1+b*(L+1)) ≤ (P' y).card ∧ Apart (P' y) ∧
          ∀ p ∈ P' y, p.1 ∈ T ∧ p.1 < p.2 := by
      have hyX := (mem_sdiff.mp hy).1
      obtain ⟨hc',hd,he⟩ := hp y hyX
      have he' (p) (h : p ∈ P y) : p.1 ∈ T ∧ p.1 < p.2 ∧ M ≤ p.2 :=
        ⟨(he p h).1, (he p h).2, (hf w hw y hy).trans ((hu y hyX).2 p h)⟩
      refine ⟨?_, apart_sub hd (filter_subset _ _), fun p h => he p (mem_filter.mp h).1⟩
      have hclip := hc'.trans (clipped ht L M hd he')
      rw [Nat.succ_mul] at hclip
      exact Nat.le_of_add_le_add_right hclip
    obtain ⟨g,hg,hg'⟩ := ih (X \ Z) P' hx' hp'
    refine ⟨fun i => if i ∈ Z then u i else g i, ?_, ?_⟩
    · intro x h
      dsimp only
      split
      · exact (hu x h).1
      · rename_i hxZ
        exact (mem_filter.mp (hg x (mem_sdiff.mpr ⟨h,hxZ⟩))).1
    · rw [← hc] at hg' ⊢
      refine join_batch L X Z hZ u g ?_ hg'
      exact fun x h y k =>
        (Nat.mul_le_mul_left _ (high x h)).trans (mem_filter.mp (hg y k)).2

private theorem real_cost {l r a x : ℕ} {e : ℝ} (hr : 0 < r) (hrl : r ≤ l)
    (hr' : 2 ≤ e * r) (hx : x ≤ l) (ha : a ≤ (l/r + 1)*x) :
    (a:ℝ) ≤ e*(l:ℝ)^2 := by
  have hq : ((l/r+1 : ℕ) : ℝ) ≤ e*(l:ℝ) := by
    apply (mul_le_mul_iff_left₀ (show 0 < (r:ℝ) by positivity)).mp
    calc
      _ ≤ 2 * (l:ℝ) := by
        exact_mod_cast show (l/r + 1)*r ≤ 2*l by
          rw [Nat.add_mul, Nat.one_mul, two_mul]
          exact Nat.add_le_add (Nat.div_mul_le_self _ _) hrl
      _ ≤ (e*r)*l := mul_le_mul_of_nonneg_right hr' (by positivity)
      _ = _ := by ring
  calc
    (a:ℝ) ≤ ((l/r+1 : ℕ) : ℝ) * l := by
      exact_mod_cast ha.trans (Nat.mul_le_mul_left _ hx)
    _ ≤ e * l * l := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by ring

private theorem avg_zero (cfg : Profile) (x : ℕ) (N : ℕ) :
    avg cfg (0:Tuple cfg) x N = 0 := by
  have hk := cfg.hk
  let i : Fin cfg.k := ⟨0, by omega⟩
  unfold avg
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro n _
  exact Finset.prod_eq_zero (Finset.mem_univ i) rfl

private theorem stable_local {cfg : Profile} {b L r : ℕ} {T S : Finset ℕ} {R A γ t : ℝ} {f : Tuple cfg}
    (ht : Sparse b T) (hS : S ⊆ T) (hs : Stable cfg R A L f 0 S)
    (ha : 0 ≤ A) (hγ : 0 ≤ γ) (hr : 0 < r) (hr' : 2 ≤ γ^cfg.E * r)
    (U : ℕ) (hu : U ∈ S) (top : ∀ n ∈ S, n ≤ U)
    (a l : ℕ) (hl : U ≤ l) (hl' : l ≤ 64*cfg.M*U) :
    t * (((Ico a (a+l) : Finset ℕ).filter fun x : ℕ =>
      HasJumps (· ∈ S) t (r*(1+b*(L+1))) (avg cfg f x)).card : ℝ) ≤
      (l:ℝ)*A*(γ+Real.exp (-R)) := by
  let X := (Ico a (a+l) : Finset ℕ).filter fun x : ℕ =>
    HasJumps (· ∈ S) t (r*(1+b*(L+1))) (avg cfg f x)
  change t * (X.card:ℝ) ≤ _
  have hX : X ⊆ Ico a (a+l) := filter_subset _ _
  have hxl : X.card ≤ l := by
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using card_le_card hX
  have pick (x : ℕ) :
      ∃ P : Finset (ℕ × ℕ), x ∈ X →
        r*(1+b*(L+1)) ≤ P.card ∧ Apart P ∧ ∀ p ∈ P,
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ t < |avg cfg f x p.1 - avg cfg f x p.2| := by
    by_cases hx : x ∈ X
    · obtain ⟨P,hc,he,hp⟩ := (mem_filter.mp hx).2
      exact ⟨P, fun _ => ⟨hc,hp,he⟩⟩
    exact ⟨∅, fun h => (hx h).elim⟩
  choose P hp using pick
  rcases X.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h, card_empty, Nat.cast_zero, mul_zero]
    positivity
  have hrl : r ≤ l := by
    obtain ⟨hc,hd,he⟩ := hp x hx
    have hu' : (P x).card ≤ (range U).card := by
      refine left_count hd (fun p h => (he p h).2.2.1) ?_
      exact fun p h => mem_range.mpr ((he p h).2.2.1.trans_le (top _ (he p h).2.1))
    rw [card_range] at hu'
    exact (Nat.le_mul_of_pos_right r (show 0 < 1 + b*(L+1) by omega)).trans
      (hc.trans (hu'.trans hl))
  obtain ⟨u, hsel, hcount⟩ := batch ht L (l/r+1) r (Nat.succ_pos _) X P
    (hxl.trans (Nat.lt_mul_div_succ _ hr).le)
    (fun i hi => ⟨(hp i hi).1, (hp i hi).2.1, fun p h =>
      ⟨hS ((hp i hi).2.2 p h).1, ((hp i hi).2.2 p h).2.2.1⟩⟩)
  have good (i) (hi : i ∈ X) := (hp i hi).2.2 _ (hsel i hi)
  have estimate := hs U hu a l hl hl' X hX (fun i => (u i).1) (fun i => (u i).2)
    (fun i hi => ⟨(good i hi).1, (good i hi).2.1, (good i hi).2.2.1.le,
      top _ (good i hi).2.1⟩) γ hγ (real_cost hr hrl hr' hxl hcount)
  simp only [avg_zero, sub_zero] at estimate
  calc
    _ = ∑ _ ∈ X, t := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := (sum_le_sum (fun i hi => (good i hi).2.2.2.le)).trans estimate

private theorem next_block (cfg : Profile) (a j : ℕ) :
    block cfg a (j+1) = block cfg a j ∪ block cfg (a+64*cfg.M*2^j) j := by
  unfold block
  rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
  congr 1
  ring

private theorem stable_root {cfg : Profile} {b L r : ℕ} {T S : Finset ℕ} {R A γ t : ℝ} {f : Tuple cfg}
    (ht : Sparse b T) (hS : S ⊆ T) (hs : Stable cfg R A L f 0 S)
    (ha : 0 ≤ A) (hγ : 0 ≤ γ) (hr : 0 < r) (hr' : 2 ≤ γ^cfg.E * r)
    (ht' : 0 < t) (a j : ℕ) (reg : ∀ n ∈ T, Nat.log 2 n ≤ j) :
    t * (((block cfg a j).filter fun x : ℕ =>
      HasJumps (· ∈ S) t (r*(1+b*(L+1))) (avg cfg f x)).card : ℝ) ≤
      (64*cfg.M*2^j : ℝ)*A*(γ+Real.exp (-R)) := by
  rcases S.eq_empty_or_nonempty with he | hne
  · have empty : ∀ x : ℕ, ¬ HasJumps (· ∈ S) t (r*(1+b*(L+1))) (avg cfg f x) := by
      rintro x ⟨P,hc,hp,_⟩
      obtain ⟨p, h⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hc)
      exact notMem_empty _ (he ▸ (hp p h).1)
    simp only [empty, filter_false, card_empty, Nat.cast_zero, mul_zero]
    positivity
  let U := S.max' hne
  have hu : U ∈ S := S.max'_mem hne
  have top (n) (h : n ∈ S) : n ≤ U := le_max' S n h
  have hu0 := ht.1 _ (hS hu)
  have lower : U ≤ 64*cfg.M*2^(Nat.log 2 U) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) U
    rw [pow_succ, Nat.mul_comm] at h
    exact h.le.trans (Nat.mul_le_mul_right _ (by have := cfg.hM; omega))
  have upper := Nat.mul_le_mul_left (64*cfg.M) (Nat.pow_log_le_self 2 hu0.ne')
  have hj := reg U (hS hu)
  clear reg
  induction j, hj using Nat.le_induction generalizing a with
  | base =>
    have he := stable_local (t := t) ht hS hs ha hγ hr hr' U hu top a _ lower upper
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at he
    exact he
  | succ j _ ih =>
    rw [next_block, filter_union]
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_union_le _ _)) ht'.le)
    rw [Nat.cast_add, mul_add]
    apply (add_le_add (ih a) (ih (a + 64*cfg.M*2^j))).trans
    exact le_of_eq (by ring)

/-- Each segment can be charged for at most one jump leaving it to the right. -/
private theorem one_exit {P : Finset (ℕ × ℕ)} {D E : ℕ → Prop}
    {v : ℕ → ℝ} {t : ℝ} {V : ℕ} (hd : Apart P)
    (hp : ∀ p ∈ P, D p.1 ∧ D p.2 ∧ p.1 < p.2 ∧ t < |v p.1-v p.2|)
    (hseg : ∀ i j k, E i → E j → D k → i ≤ k → k ≤ j → E k)
    (hv : ¬ HasJumps E t V v) :
    (P.filter fun p => E p.1).card ≤ V := by
  let T := P.filter fun p => E p.1
  have hT : T ⊆ P := filter_subset _ _
  have short : (T.filter fun p => E p.2).card < V := by
    by_contra! h
    apply hv
    refine ⟨_,h,?_,apart_sub hd ((filter_subset _ T).trans hT)⟩
    intro p h'
    obtain ⟨h',he⟩ := mem_filter.mp h'
    exact ⟨(mem_filter.mp h').2,he,(hp _ (hT h')).2.2⟩
  have outside : (T.filter fun p => ¬ E p.2).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro p h q k
    obtain ⟨hp0,hep⟩ := mem_filter.mp h
    obtain ⟨hq0,heq⟩ := mem_filter.mp k
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp0
    obtain ⟨hq1,hq2⟩ := mem_filter.mp hq0
    by_contra hne
    rcases hd hp1 hq1 hne with hi | hi
    · exact hep (hseg _ _ _ hp2 hq2 (hp _ hp1).2.1 (hp _ hp1).2.2.1.le hi.le)
    exact heq (hseg _ _ _ hq2 hp2 (hp _ hq1).2.1 (hp _ hq1).2.2.1.le hi.le)
  have eq := card_filter_add_card_filter_not (s := T) (fun p => E p.2)
  change T.card ≤ V
  omega

private theorem jump_cover {P : Finset (ℕ × ℕ)} {D : ℕ → Prop}
    {v : ℕ → ℝ} {t : ℝ} (hd : Apart P)
    (hp : ∀ p ∈ P, D p.1 ∧ D p.2 ∧ p.1 < p.2 ∧ t < |v p.1-v p.2|)
    {α : Type} (A : Finset α) (B : Finset ℕ) (E : α → ℕ → Prop) (V : ℕ)
    (hc : ∀ n, D n → n ∈ B ∨ ∃ x ∈ A, E x n)
    (hs : ∀ x ∈ A, ∀ i j k, E x i → E x j → D k → i ≤ k → k ≤ j → E x k)
    (hv : ∀ x ∈ A, ¬ HasJumps (E x) t V v) :
    P.card ≤ B.card + A.card * V := by
  let U := P.filter (fun p => p.1 ∈ B)
  let T := fun x => P.filter fun p => E x p.1
  have hu : U.card ≤ B.card := left_count (apart_sub hd (filter_subset _ _))
    (fun p h => (hp _ (mem_filter.mp h).1).2.2.1) (fun p h => (mem_filter.mp h).2)
  have ht : (A.biUnion T).card ≤ A.card * V :=
    card_biUnion_le_card_mul _ _ _ (fun x hx => one_exit hd hp (hs x hx) (hv x hx))
  refine (card_le_card ?_).trans ((card_union_le U _).trans (Nat.add_le_add hu ht))
  intro p h
  rcases hc p.1 (hp p h).1 with hB | ⟨x,hx,hE⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨h,hB⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨h,hE⟩⟩)


private theorem count_union {α : Type} (X : Finset ℕ) (A : Finset α) (B : α → Finset ℕ)
    {t b : ℝ} (ht : 0 ≤ t) (hs : X ⊆ A.biUnion B)
    (hb : ∀ i ∈ A, t * ((B i).card : ℝ) ≤ b) :
    t * (X.card : ℝ) ≤ A.card * b := by
  have bound : (X.card:ℝ) ≤ ∑ i ∈ A, ((B i).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
  apply (mul_le_mul_of_nonneg_left bound ht).trans
  rw [mul_sum]
  apply (sum_le_sum hb).trans
  rw [sum_const, nsmul_eq_mul]

private theorem combine_segments {cfg : Profile} {t : ℝ} (ht : 0 < t)
    {R A : ℝ} (hA : 0 ≤ A) {L Dm r b : ℕ} (hr : 0 < r)
    (hr' : 2 ≤ Real.exp (-R)^cfg.E * r) (hl : L ≤ Dm)
    {T D : Finset ℕ} {Q : Finset (Finset ℕ)} (hD : D.card ≤ Dm) (hQ : Q.card ≤ Dm)
    (hs : Sparse b T) (hc : ∀ n ∈ T, n ∈ D ∨ ∃ S ∈ Q, n ∈ S)
    {f : Tuple cfg} (hq : ∀ S ∈ Q, Segment T S ∧ Stable cfg R A L f 0 S)
    (a j : ℕ) (hreg : ∀ n ∈ T, Nat.log 2 n ≤ j) :
    t * (((block cfg a j).filter fun x : ℕ =>
      HasJumps (· ∈ T) t (Dm + Dm*(r*(1+b*(Dm+1))) + 1) (avg cfg f x)).card : ℝ) ≤
      Q.card * ((64*cfg.M*2^j : ℝ)*A*(Real.exp (-R)+Real.exp (-R))) := by
  let V := r*(1+b*(L+1))
  let B := fun S : Finset ℕ =>
    (block cfg a j).filter fun x : ℕ => HasJumps (· ∈ S) t V (avg cfg f x)
  refine count_union _ Q B ht.le ?_ ?_
  · intro x hx
    obtain ⟨hi, P, hsize, hp, hd⟩ := mem_filter.mp hx
    by_contra h
    have hn (S : Finset ℕ) (hS : S ∈ Q) : ¬ HasJumps (· ∈ S) t V (avg cfg f x) :=
      fun he => h (mem_biUnion.mpr ⟨S,hS,mem_filter.mpr ⟨hi,he⟩⟩)
    have hk := jump_cover hd hp Q D (fun S => (· ∈ S)) V hc
      (fun S hS i k n h₁ h₂ h₃ => (hq S hS).1.2 i h₁ k h₂ n h₃) hn
    have hv : V ≤ r*(1+b*(Dm+1)) := by unfold V; gcongr
    have hbound := hk.trans (Nat.add_le_add hD (Nat.mul_le_mul hQ hv))
    omega
  intro S hS
  obtain ⟨hseg, he⟩ := hq S hS
  exact stable_root hs hseg.1 he hA (Real.exp_pos _).le hr hr' ht a j hreg

private theorem rate {R t ζ : ℝ} (C : ℕ) (ht : 0 < t) (hζ : 0 < ζ) :
    ∃ z : ℝ, R ≤ z ∧ 2*(z^(C+C) * Real.exp (-z)) ≤ ζ*t := by
  have he : 0 < ζ*t/2 := by positivity
  obtain ⟨z,hz,h⟩ := ((eventually_ge_atTop R).and
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (C+C)).eventually
      (gt_mem_nhds he))).exists
  exact ⟨z,hz,by linarith⟩

private theorem multiplier {x : ℝ} (hx : 0 < x) (d : ℕ) :
    ∃ r : ℕ, 0 < r ∧ 2 ≤ x^d * (r:ℝ) := by
  have he : 0 < x^d := pow_pos hx d
  obtain ⟨r,hr⟩ := exists_nat_gt (2 / x^d)
  have hr0 : 0 < r := by exact_mod_cast ((show 0 < 2/x^d by positivity).trans hr)
  exact ⟨r,hr0,by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hr).le⟩

end JumpAux
open JumpAux

theorem fixed_jump (p : Profile) (hm : StructuredMean p) (b : ℕ) (R : ℝ) (hR : 2 ≤ R) (hb : (b:ℝ) ≤ R)
    (t ζ : ℝ) (ht : 0 < t) (hζ : 0 < ζ) :
    ∃ V : ℕ, 0 < V ∧ ∀ a j : ℕ, ∀ T : Finset ℕ, Sparse b T →
    (∀ n ∈ T, Nat.log 2 n ≤ j) → ∀ f : Tuple p, (∀ i, Structured p.m R (f i)) →
      (((block p a j).filter fun x : ℕ => HasJumps (· ∈ T) t V (avg p f x)).card : ℝ) ≤
        ζ * (64*p.M*2^j) := by
  obtain ⟨C,_,hm⟩ := hm
  obtain ⟨z,hz,hε⟩ := rate (R := R) C ht hζ
  have hz' := hR.trans hz
  have hz0 : 0 < z := by linarith
  let Dm := ⌈z^C⌉₊
  obtain ⟨r,hr0,hr'⟩ := multiplier (Real.exp_pos (-z)) p.E
  refine ⟨Dm + Dm*(r*(1+b*(Dm+1))) + 1, Nat.succ_pos _, ?_⟩
  intro a j T hs hsize f hf
  obtain ⟨L,D,Q,_,hl,hD,hQ,hc,hq⟩ := hm z hz' b (hb.trans hz) T hs f 0
    (fun i => structured_mono (hf i) hz) (fun _ => structured_zero p.m p.hm z hz')
  have bound (m : ℕ) (h : (m:ℝ) ≤ z^C) : m ≤ Dm := Nat.cast_le.mp (h.trans (Nat.le_ceil _))
  have est := combine_segments (cfg := p) (R := z) ht (show 0 ≤ z^C by positivity) hr0 hr' (bound _ hl)
    (bound _ hD) (bound _ hQ) hs hc hq a j hsize
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    _ ≤ _ := est
    _ ≤ z^C * ((64*p.M*2^j : ℝ)*z^C*(Real.exp (-z)+Real.exp (-z))) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = 2*(z^(C+C) * Real.exp (-z)) * (64*p.M*2^j) := by rw [pow_add]; ring
    _ ≤ ζ*t*(64*p.M*2^j) := mul_le_mul_of_nonneg_right hε (by positivity)
    _ = _ := by ring

theorem rank_jump (D : ℕ → Prop) (t : ℝ) (K V : ℕ) (f : ℕ → ℝ) (n : ℕ → ℕ)
    (hb : ∀ N, D N → n N ≤ K)
    (hm : ∀ M N, D M → D N → M ≤ N → n N ≤ n M)
    (hj : ∀ k ≤ K, ¬ HasJumps (fun N => D N ∧ n N = k) t V f) :
    ¬ HasJumps D t ((K+1)*(V+1)) f := by
  rintro ⟨P,hc,hp,hd⟩
  have h : P.card ≤ (∅ : Finset ℕ).card + (Finset.range (K+1)).card * V := by
    refine jump_cover hd hp _ _ (fun k N => D N ∧ n N = k) _ ?_ ?_ ?_
    · exact fun N hN => Or.inr ⟨n N,Finset.mem_range.mpr (Nat.lt_succ_of_le (hb N hN)),hN,rfl⟩
    · intro k _ i j l hi hj' hl h₁ h₂
      exact ⟨hl,le_antisymm ((hm i l hi.1 hl h₁).trans_eq hi.2)
        (hj'.2.symm.trans_le (hm l j hl hj'.1 h₂))⟩
    exact fun k hk => hj k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [Finset.card_empty, zero_add, Finset.card_range] at h
  rw [Nat.mul_succ] at hc
  omega

namespace JumpAux
open Finset

private def remainder (n : ℕ) := 1 / ((n:ℝ)+1)

private theorem remainder_pos (m : ℕ) : 0 < remainder m := by
  unfold remainder
  positivity

private theorem split_remainder (m : ℕ) : δ m + remainder (m+1) = remainder m := by
  unfold δ remainder
  rw [Nat.cast_add, Nat.cast_one, show (m:ℝ)+1+1 = m+2 by ring]
  field_simp
  ring

private theorem remainder_dominates (m : ℕ) : δ m ≤ remainder m := by
  rw [← split_remainder m]
  exact le_add_of_nonneg_right (remainder_pos _).le

private theorem start_round {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (m₀ : ℕ) :
    ∃ m ≥ m₀, 5 * remainder m ≤ η ∧ 8 * remainder m ≤ ε/2 := by
  obtain ⟨m,h⟩ := exists_nat_gt (max (m₀:ℝ) (max (5 / η) (16 / ε)))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ hη, div_lt_iff₀ hε] at h
  refine ⟨m, Nat.le_of_lt (by exact_mod_cast h.1), ?_, ?_⟩
  · rw [remainder, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [h.2.1]
  rw [remainder, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [h.2.2]

private theorem end_round (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M ≥ m, 2 * δ M * B < 1 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (m:ℝ) (2*B))
  rw [max_lt_iff] at hM
  refine ⟨M, Nat.le_of_lt (by exact_mod_cast hM.1), ?_⟩
  have he : 2 * remainder M * B < 1 := by
    rw [remainder, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [hM.2]
  exact lt_of_le_of_lt (by gcongr; exact remainder_dominates M) he

private theorem bad_sum (X : ℕ → Finset ℕ) {m M : ℕ} (hm : m ≤ M)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ k ≥ m, ((X k).card : ℝ) ≤ 3 * δ k * B) :
    (((Ico m M).biUnion X).card : ℝ) ≤ 3 * remainder m * B := by
  have eq : ∑ k ∈ Ico m M, 3 * δ k * B =
      3 * remainder m * B - 3 * remainder M * B := by
    induction M, hm using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      rw [sum_Ico_succ_top h, ih, ← split_remainder k]
      ring
  calc
    _ ≤ ((∑ k ∈ Ico m M, (X k).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      exact (sum_le_sum (fun k h => hb k (mem_Ico.mp h).1)).trans
        (eq.trans_le (sub_le_self _ (mul_nonneg (by have := remainder_pos M; positivity) hB)))

private theorem accumulated (v : ℕ → ℝ) {m M : ℕ} (hm : m ≤ M)
    (hstep : ∀ k ∈ Ico m M, |v k - v (k+1)| ≤ 4 * δ k) :
    |v m - v M| ≤ 4 * remainder m - 4 * remainder M := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have he := ih (fun i hi => hstep i (mem_Ico.mpr
      ⟨(mem_Ico.mp hi).1, Nat.lt_succ_of_lt (mem_Ico.mp hi).2⟩))
    apply (abs_sub_le _ (v k) _).trans
    apply (add_le_add he (hstep k (mem_Ico.mpr ⟨h,Nat.lt_succ_self _⟩))).trans
    rw [← split_remainder k]
    exact le_of_eq (by ring)

private theorem move_jumps {D : ℕ → Prop} {ε : ℝ} {K : ℕ} {u v : ℕ → ℝ}
    (h : ∀ n, D n → |v n - u n| ≤ ε/4) (hj : HasJumps D ε K u) :
    HasJumps D (ε/2) K v := by
  obtain ⟨P,hc,hp,hd⟩ := hj
  refine ⟨P,hc,?_,hd⟩
  intro p he
  obtain ⟨ha,hb,hl,hq⟩ := hp p he
  refine ⟨ha,hb,hl,?_⟩
  have h1 := abs_sub_le (u p.1) (v p.1) (u p.2)
  have h2 := abs_sub_le (v p.1) (v p.2) (u p.2)
  rw [abs_sub_comm (u p.1) (v p.1)] at h1
  linarith only [h1, h2, hq, h p.1 ha, h p.2 hb]

end JumpAux

theorem close_tail (p : Profile) (b : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (m₀ : ℕ)
    (K : ℕ → ℕ) (h : ∀ (J : ℕ) (f : Tuple p), Bounded p f →
      ∃ G : ℕ → ℕ → ℕ → ℝ, ∀ m ≥ m₀, RoundData p b J ε f K G m) :
    ∃ H : ℕ, 0 < H ∧ ∀ (J : ℕ) (f : Tuple p), Bounded p f →
      (((Finset.range (64 * p.M * 2^J)).filter fun i =>
        HasJumps (fun N => N ∈ Grid b J ∧ Interior p i N) ε H (avg p f i)).card : ℝ) ≤
        η * (64 * p.M * 2^J) := by
  obtain ⟨m, hm, hmη, hmε⟩ := start_round hε hη m₀
  have hk : 0 < K m := by
    obtain ⟨_,hg⟩ := h 0 0 (by intro i x; simp)
    exact (hg m hm).1
  refine ⟨K m,hk,?_⟩
  intro J f hf
  obtain ⟨G,hG⟩ := h J f hf
  let B : ℝ := 64*p.M*2^J
  let I := Finset.range (64*p.M*2^J)
  let Y := I.filter fun x =>
    HasJumps (fun N => N ∈ Grid b J ∧ Interior p x N) (ε/2) (K m) (G m x)
  let X := fun k => I.filter fun x =>
    ∃ N ∈ Grid b J, Interior p x N ∧ 4 * δ k < |G k x N - G (k+1) x N|
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨M, hM, hsmall⟩ := end_round m hB
  have terminal (x : ℕ) (hx : x ∈ I) (N : ℕ) (hN : N ∈ Grid b J) (hi : Interior p x N) :
      |avg p f x N - G M x N| ≤ δ M := by
    by_contra! he
    have cnt := ((hG M (hm.trans hM)).2.1 N hN).trans_lt hsmall
    have bad : 1 ≤ (I.filter fun i =>
        Interior p i N ∧ δ M < |avg p f i N - G M i N|).card :=
      Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hi,he⟩⟩
    exact cnt.not_ge (by exact_mod_cast bad)
  have cover : (I.filter fun x =>
      HasJumps (fun N => N ∈ Grid b J ∧ Interior p x N) ε (K m) (avg p f x)) ⊆
      Y ∪ (Finset.Ico m M).biUnion X := by
    intro x hx
    obtain ⟨hx,hj⟩ := Finset.mem_filter.mp hx
    by_cases he : x ∈ (Finset.Ico m M).biUnion X
    · exact Finset.mem_union_right _ he
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,move_jumps ?_ hj⟩)
    rintro N ⟨hN,hi⟩
    have hstep (k) (hkm : k ∈ Finset.Ico m M) :
        |G k x N - G (k+1) x N| ≤ 4 * δ k := by
      by_contra! ht
      exact he (Finset.mem_biUnion.mpr ⟨k,hkm,Finset.mem_filter.mpr ⟨hx,N,hN,hi,ht⟩⟩)
    have hdiff := accumulated (fun k => G k x N) hM hstep
    have hlast := terminal x hx N hN hi
    rw [abs_sub_comm] at hlast
    apply (abs_sub_le _ (G M x N) _).trans
    linarith only [hdiff,hlast,hmε,remainder_dominates M,remainder_pos M]
  have hsum := bad_sum X hM hB (fun k hkm => (hG k (hm.trans hkm)).2.2.1)
  have hy : (Y.card:ℝ) ≤ 2 * δ m * B := (hG m hm).2.2.2
  apply le_trans (Nat.cast_le.mpr ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)))
  rw [Nat.cast_add]
  apply (add_le_add hy hsum).trans
  calc
    _ ≤ 2 * remainder m * B + 3 * remainder m * B := by gcongr; exact remainder_dominates m
    _ = 5 * remainder m * B := by ring
    _ ≤ η * B := mul_le_mul_of_nonneg_right hmη hB

end Dyadic

namespace Dyadic
open Finset
variable {prof : Profile}

/- The clipped boundary is avoided by multiplicative steps in 1 ± g.
The potential is the sum of the two corresponding log losses. -/
def pot (f g : ℝ) : ℝ :=
  2 * Real.log 2 - (1+f)*Real.log (1+g) - (1-f)*Real.log (1-g)

theorem pot_nonneg {f g : ℝ} (hf : |f| ≤ 1) (hg : |g| < 1) : 0 ≤ pot f g := by
  obtain ⟨hfl,hfu⟩ := abs_le.mp hf
  obtain ⟨hgl,hgu⟩ := abs_lt.mp hg
  have hp := Real.log_le_log (show 0 < 1+g by linarith) (show 1+g ≤ 2 by linarith)
  have hm := Real.log_le_log (show 0 < 1-g by linarith) (show 1-g ≤ 2 by linarith)
  unfold pot
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+f by linarith),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 1-f by linarith)]

theorem log_inc {t s : ℝ} (hs : s ≤ 1/16) (ht : |t| ≤ 2*s) :
    t - 8 * s^2 ≤ Real.log (1+t) := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hp : 0 < 1+t := by linarith
  have hq : t^2 ≤ 4*s^2 := by nlinarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  have h : t^2 / (1+t) ≤ 8*s^2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ 1+t by linarith) (sq_nonneg s)]
  have he : 1 - (1+t)⁻¹ = t - t^2 / (1+t) := by
    field_simp
    ring
  linarith

def updateVal (g d s : ℝ) : ℝ := g + s*(1-g^2)*d

theorem pot_step {f g d s : ℝ} (hf : |f| ≤ 1) (hg : |g| < 1) (hd : |d| ≤ 1)
    (hs : 0 ≤ s) (hu : s ≤ 1/16) :
    |updateVal g d s| < 1 ∧
    pot f (updateVal g d s) + 2*s*((f-g)*d) ≤ pot f g + 16*s^2 := by
  let p := s*(1-g)*d
  let q := -(s*(1+g)*d)
  obtain ⟨hl,hr⟩ := abs_lt.mp hg
  have hp : 0 < 1+g := by linarith
  have hq : 0 < 1-g := by linarith
  have up : |p| ≤ 2*s := by
    unfold p
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos hq]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ s*(1-g) by positivity)]
  have uq : |q| ≤ 2*s := by
    unfold q
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ s*(1+g) by positivity)]
  have sp : 0 < 1+p := by linarith [(abs_le.mp up).1]
  have sq : 0 < 1+q := by linarith [(abs_le.mp uq).1]
  have ep : 1 + updateVal g d s = (1+g)*(1+p) := by unfold updateVal p; ring
  have eq : 1 - updateVal g d s = (1-g)*(1+q) := by unfold updateVal q; ring
  constructor
  · rw [abs_lt]
    constructor <;> linarith [mul_pos hp sp, mul_pos hq sq]
  · unfold pot
    rw [ep, eq, Real.log_mul hp.ne' sp.ne', Real.log_mul hq.ne' sq.ne']
    have a := mul_le_mul_of_nonneg_left (log_inc hu up) (show 0 ≤ 1+f by linarith [(abs_le.mp hf).1])
    have b := mul_le_mul_of_nonneg_left (log_inc hu uq) (show 0 ≤ 1-f by linarith [(abs_le.mp hf).2])
    unfold p q at *
    linarith only [a,b]

theorem delta_pos (m : ℕ) : 0 < δ m := by unfold δ; positivity

theorem delta_le_one (m : ℕ) : δ m ≤ 1 := by
  unfold δ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem delta_anti (m : ℕ) : δ (m+1) ≤ δ m := by
  unfold δ
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem gain_pos (prof : Profile) (C m : ℕ) : 0 < gain prof C (δ m) := by
  have := delta_pos m
  have hk : 0 < prof.k := by have := prof.hk; omega
  unfold gain
  positivity

def cost (r : ℝ) (n : ℕ) : ℝ := r^(4^n : ℕ)

theorem cost_mono {r : ℝ} (hr : 2 ≤ r) {m n : ℕ} (h : m ≤ n) :
    cost r m ≤ cost r n :=
  pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by decide) h)

theorem cost_ge {r : ℝ} (hr : 2 ≤ r) (n : ℕ) : r ≤ cost r n := by
  simpa [cost] using cost_mono hr (Nat.zero_le n)

structure State (prof : Profile) (r : ℝ) where
  n : ℕ
  g : Tuple prof
  strict : ∀ i x, |g i x| < 1
  model : ∀ i, Structured prof.m (cost r n) (g i)

variable {r : ℝ}

def State.start (hr : 2 ≤ r) : State prof r where
  n := 0
  g := 0
  strict := by simp
  model := fun _ => structured_zero prof.m prof.hm _ (hr.trans (cost_ge hr 0))

theorem State.bdd (s : State prof r) : Bounded prof s.g := fun i x => (s.strict i x).le

def energy (f : Tuple prof) (s : State prof r) (x : ℕ) : ℝ :=
  ∑ i : Fin prof.k, pot (f i x) (s.g i x)

theorem energy_nonneg {f : Tuple prof} (hf : Bounded prof f) (s : State prof r) (x : ℕ) :
    0 ≤ energy f s x :=
  sum_nonneg fun i _ => pot_nonneg (hf i _) (s.strict i _)

theorem energy_start (f : Tuple prof) (hr : 2 ≤ r) (x : ℕ) :
    energy f (State.start (prof := prof) hr) x ≤ 2*(prof.k:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  calc
    energy f (State.start (prof := prof) hr) x ≤ ∑ _i : Fin prof.k, (2:ℝ) := by
      apply sum_le_sum
      intro i _
      simp only [pot, State.start, Pi.zero_apply, add_zero, sub_zero, Real.log_one,
        mul_zero]
      linarith
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

def mix (f g : Tuple prof) (i : Fin prof.k) : Tuple prof :=
  fun k z => if k = i then f k z - g k z else if k < i then g k z else f k z

theorem prod_telescoping {k : ℕ} (a b : Fin k → ℝ) :
    (∏ j, a j) - (∏ j, b j) =
      ∑ i : Fin k, ∏ j : Fin k, if j = i then a j - b j else if j < i then b j else a j := by
  let F (n : ℕ) (j : Fin k) := if j.val < n then b j else a j
  let P (n : ℕ) := ∏ j, F n j
  have h₀ : P 0 = ∏ j, a j := by simp [P,F]
  have hk : P k = ∏ j, b j := by simp [P,F]
  have hsum := Finset.sum_range_sub' P k
  rw [← Fin.sum_univ_eq_sum_range, h₀, hk] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro i _
  unfold P
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (F (i.val+1)) (mem_univ i),
    ← prod_erase_mul _ (fun j => if j = i then a j - b j else if j < i then b j else a j) (mem_univ i)]
  let H := fun j => if j = i then a j - b j else if j < i then b j else a j
  have ha : ∏ j ∈ univ.erase i, F i.val j = ∏ j ∈ univ.erase i, H j := by
    apply prod_congr rfl
    intro j hj
    simp only [H,F,(mem_erase.mp hj).1, ↓reduceIte]
    rfl
  have hb : ∏ j ∈ univ.erase i, F (i.val+1) j = ∏ j ∈ univ.erase i, H j := by
    apply prod_congr rfl
    intro j hj
    have hij := (mem_erase.mp hj).1
    have he : j.val < i.val+1 ↔ j < i := by omega
    simp only [H,F,hij,he, ↓reduceIte]
  rw [ha,hb,← mul_sub]
  have h₁ : F i.val i = a i := by simp [F]
  have h₂ : F (i.val+1) i = b i := by simp [F]
  rw [h₁,h₂]
  simp [H]

theorem mix_avg (f g : Tuple prof) (x : ℤ) (N : ℕ) :
    avg prof f x N - avg prof g x N =
    ∑ i : Fin prof.k, avg prof (mix f g i) x N := by
  unfold avg
  rw [← mul_sub, ← Finset.mul_sum, ← sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm (s := univ)]
  apply sum_congr rfl
  intro n _
  exact prod_telescoping (fun i => f i (x+prof.a i*n)) (fun i => g i (x+prof.a i*n))

def Good (f : Tuple prof) (s : State prof r) (R ε : ℝ) (j a : ℕ) : Prop :=
  ∀ N : ℕ, 2^j ≤ N → N < 2^(j+1) → ∀ i : Fin prof.k,
    (((block prof a j).filter fun x => a + 3*prof.M*2^j ≤ x ∧ x < a+61*prof.M*2^j ∧ ε/(prof.k : ℝ) < |avg prof (mix f s.g i) x N|).card : ℝ)
      ≤ Real.exp (-R) * (block prof a j).card

def DetectAt (prof : Profile) (C : ℕ) (R ε : ℝ) : Prop :=
  ∀ (j a N : ℕ), 2^j ≤ N → N < 2^(j+1) →
    ∀ (f : Tuple prof) (i : Fin prof.k),
      (∀ x, |f i x| ≤ 2) → (∀ k, k ≠ i → ∀ x, |f k x| ≤ 1) →
      Real.exp (-R) * (block prof a j).card ≤
        (((block prof a j).filter fun x => a + 3*prof.M*2^j ≤ x ∧ x < a+61*prof.M*2^j ∧ ε/(prof.k : ℝ) < |avg prof f x N|).card : ℝ) →
      ∃ D : ℤ → ℝ, Atom prof.m (R^C) D ∧
        (ε / (prof.k : ℝ) / 2)^C * (block prof a j).card ≤ ∑ x ∈ block prof a j, f i x * D x


theorem num_block (a j : ℕ) : (block prof a j).card = 64*prof.M*2^j := by
  simp [block]

theorem cast_block (a j : ℕ) : ((block prof a j).card : ℝ) = 64*prof.M*2^j := by
  rw [num_block]
  push_cast
  rfl

theorem block_pos (a j : ℕ) : 0 < ((block prof a j).card : ℝ) := by
  rw [cast_block]
  have hM : 0 < prof.M := prof.hM
  positivity

theorem one_update {C : ℕ} {R ε : ℝ} {f : Tuple prof}
    (hd : DetectAt prof C R ε) (hr : 2 ≤ R^C) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : Bounded prof f) (j a : ℕ) (s : State prof (R^C)) (hbad : ¬Good f s R ε j a) :
    ∃ t : State prof (R^C), t.n = s.n+1 ∧
      (∑ x ∈ block prof a j, energy f t x) + gain prof C ε * (block prof a j).card ≤
        ∑ x ∈ block prof a j, energy f s x := by
  let J := block prof a j
  have hk₀ : (1:ℝ) ≤ prof.k := by exact_mod_cast (show 1 ≤ prof.k by have := prof.hk; omega)
  have hk₁ : (0:ℝ) < prof.k := by linarith
  let e := (ε/(prof.k : ℝ)/2)^C
  let u := e/16
  have he₀ : 0 < e := by unfold e; positivity
  have he₁ : e ≤ 1 := pow_le_one₀ (by positivity) (by linarith [div_le_self he.le hk₀])
  have hu : 0 ≤ u := by unfold u; positivity
  have hu₁ : u ≤ 1/16 := by unfold u; linarith
  unfold Good at hbad
  push Not at hbad
  obtain ⟨N,hl,hh,i,hi⟩ := hbad
  have hb (z : ℤ) : |mix f s.g i i z| ≤ 2 := by
    simp only [mix, ↓reduceIte]
    exact (abs_sub _ _).trans (by linarith [hf i z, s.bdd i z])
  have ho (k : Fin prof.k) (hk : k ≠ i) (z : ℤ) : |mix f s.g i k z| ≤ 1 := by
    simp only [mix, hk, ↓reduceIte]
    split
    · exact s.bdd k z
    · exact hf k z
  obtain ⟨D,hD,hgain⟩ := hd j a N hl hh (mix f s.g i) i hb ho hi.le
  have hc : e * J.card ≤ ∑ x ∈ J, (f i x - s.g i x) * D x := by
    simpa only [mix, ↓reduceIte] using hgain
  let g' : Tuple prof := Function.update s.g i (fun z => updateVal (s.g i z) (D z) u)
  have hs (z : ℤ) := pot_step (hf i z) (s.strict i z) (hD.1 z) hu hu₁
  have hs' : ∀ k z, |g' k z| < 1 := by
    intro k z
    by_cases hk : k = i
    · subst k
      rw [show g' i = _ from Function.update_self ..]
      exact (hs z).1
    · rw [show g' k = _ from Function.update_of_ne hk ..]
      exact s.strict _ _
  have hest := cost_ge hr s.n
  have hcost : cost (R^C) (s.n+1) = cost (R^C) s.n ^ 4 := by
    unfold cost
    rw [pow_succ, pow_mul]
  have hmodel (k) : Structured prof.m (cost (R^C) (s.n+1)) (g' k) := by
    by_cases hk : k = i
    · subst k
      rw [show g' i = _ from Function.update_self .., hcost]
      exact structured_step prof.m prof.hm _ (hr.trans hest) _ D (s.model i) (atom_mono hD hest) u
        (by rw [abs_of_nonneg hu]; linarith)
    · rw [show g' k = _ from Function.update_of_ne hk ..]
      exact structured_mono (s.model k) (cost_mono hr (Nat.le_succ _))
  let t : State prof (R^C) := ⟨s.n+1,g',hs',hmodel⟩
  refine ⟨t,rfl,?_⟩
  have hp (x : ℕ) :
      energy f t x + 2*u*((f i x-s.g i x)*D x) ≤ energy f s x + 16*u^2 := by
    unfold energy
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun k => pot (f k x) (s.g k x)) (mem_univ i)]
    have heq : ∑ k ∈ univ.erase i, pot (f k x) (t.g k x) =
        ∑ k ∈ univ.erase i, pot (f k x) (s.g k x) := by
      refine sum_congr rfl fun k hk => ?_
      exact congrArg (pot (f k x)) (congrFun (Function.update_of_ne (mem_erase.mp hk).1
        (fun z => updateVal (s.g i z) (D z) u) s.g) x)
    have hei : t.g i x = updateVal (s.g i x) (D x) u := by
      change g' i x = _
      simp only [g', Function.update_self]
    rw [heq, hei]
    linarith only [(hs x).2]
  have hsum := sum_le_sum (s := J) fun x _ => hp x
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hmass := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*u by positivity)
  have hsc : gain prof C ε ≤ 2*u*e - 16*u^2 := by
    change e^2/100 ≤ _
    unfold u
    nlinarith
  have hsc' := mul_le_mul_of_nonneg_right hsc (block_pos (prof := prof) a j).le
  change (∑ x ∈ J, energy f t x) + gain prof C ε * J.card ≤ ∑ x ∈ J, energy f s x
  change gain prof C ε * J.card ≤ _ at hsc'
  linarith only [hsum,hmass,hsc']

def stock (f : Tuple prof) (s : State prof r) (c : ℝ) (x : ℕ) : ℝ :=
  energy f s x + c * s.n

theorem stock_sum (f : Tuple prof) (s : State prof r) (c : ℝ) (J : Finset ℕ) :
    (∑ x ∈ J, stock f s c x) = (∑ x ∈ J, energy f s x) + c * s.n * J.card := by
  simp only [stock, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

def Below (s t : State prof r) : Prop := s.n ≤ t.n ∧ (s.n = t.n → s = t)

theorem Below.refl (s : State prof r) : Below s s := ⟨le_rfl, fun _ => rfl⟩

theorem Below.trans {s t u : State prof r} (h : Below s t) (k : Below t u) : Below s u :=
  ⟨h.1.trans k.1, fun he => (h.2 (by have := h.1; have := k.1; omega)).trans
    (k.2 (by have := h.1; have := k.1; omega))⟩

theorem stop {C : ℕ} {R ε : ℝ} {f : Tuple prof}
    (hd : DetectAt prof C R ε) (hr : 2 ≤ R^C) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : Bounded prof f) (j a : ℕ) (s : State prof (R^C)) :
    ∃ t : State prof (R^C), Below s t ∧
      (∑ x ∈ block prof a j, stock f t (gain prof C ε) x) ≤
        (∑ x ∈ block prof a j, stock f s (gain prof C ε) x) ∧ Good f t R ε j a := by
  let W (t : State prof (R^C)) := ∑ x ∈ block prof a j, stock f t (gain prof C ε) x
  by_contra h
  have extend (k : ℕ) : ∃ t : State prof (R^C), k ≤ t.n ∧ Below s t ∧ W t ≤ W s := by
    induction k with
    | zero => exact ⟨s,Nat.zero_le _,Below.refl s,le_rfl⟩
    | succ k ih =>
      obtain ⟨t,hkt,hst,hw⟩ := ih
      have hn : ¬ Good f t R ε j a := fun hg => h ⟨t,hst,hw,hg⟩
      obtain ⟨u,hu,heq⟩ := one_update hd hr he he' hf j a t hn
      refine ⟨u,by omega,hst.trans ⟨by omega,by omega⟩,le_trans ?_ hw⟩
      unfold W
      rw [stock_sum, stock_sum, hu, Nat.cast_succ]
      linarith only [heq]
  have hp : 0 < gain prof C ε := by
    have hk : 0 < prof.k := by have := prof.hk; omega
    unfold gain
    positivity
  have hq := mul_pos hp (block_pos (prof := prof) a j)
  obtain ⟨k,hk⟩ := exists_nat_gt (W s / (gain prof C ε * (block prof a j).card))
  obtain ⟨t,hkt,_,hw⟩ := extend k
  have hkn := (div_lt_iff₀ hq).mp (hk.trans_le (Nat.cast_le.mpr hkt))
  have hn : 0 ≤ ∑ x ∈ block prof a j, energy f t x :=
    sum_nonneg fun _ _ => energy_nonneg hf _ _
  unfold W at hw hkn
  rw [stock_sum f t] at hw
  linarith only [hkn,hw,hn]

/- The canonical left endpoint permits the same recursion on all of ℕ.
Only the final energy estimate is restricted to the particular top block. -/
def baseAt (prof : Profile) (j x : ℕ) : ℕ := x / (64*prof.M*2^j) * (64*prof.M*2^j)

theorem base_eq {a j x : ℕ} (ha : 64*prof.M*2^j ∣ a) (hx : x ∈ block prof a j) :
    baseAt prof j x = a := by
  obtain ⟨u,rfl⟩ := ha
  rw [Nat.mul_comm (64*prof.M*2^j) u] at hx ⊢
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  unfold baseAt
  rw [Nat.div_eq_of_lt_le hl (by rw [Nat.succ_mul]; exact hr)]

theorem base_up (j x : ℕ) : baseAt prof (j+1) (baseAt prof j x) = baseAt prof (j+1) x := by
  have hM : 0 < prof.M := prof.hM
  unfold baseAt
  rw [show 64*prof.M*2^(j+1) = (64*prof.M*2^j)*2 by ring]
  rw [← Nat.div_div_eq_div_mul _ (64*prof.M*2^j) 2, ← Nat.div_div_eq_div_mul x (64*prof.M*2^j) 2,
    Nat.mul_div_cancel _ (by positivity)]

theorem base_mod {a j x : ℕ} (ha : 64*prof.M*2^j ∣ a) (hx : x ∈ block prof a j) :
    x = a + x % (64*prof.M*2^j) := by
  have h := Nat.div_add_mod x (64*prof.M*2^j)
  rw [Nat.mul_comm] at h
  change baseAt prof j x + x % (64*prof.M*2^j) = x at h
  rw [base_eq ha hx] at h
  exact h.symm

theorem block_zero (j : ℕ) : block prof 0 j = range (64*prof.M*2^j) := by
  ext
  simp [block]

theorem sc_succ (j : ℕ) : 64*prof.M*2^(j+1) = 64*prof.M*2^j + 64*prof.M*2^j := by ring

theorem subalign {a j : ℕ} (ha : 64*prof.M*2^(j+1) ∣ a) :
    64*prof.M*2^j ∣ a ∧ 64*prof.M*2^j ∣ a + 64*prof.M*2^j := by
  have h : 64*prof.M*2^j ∣ a := (show 64*prof.M*2^j ∣ 64*prof.M*2^(j+1) by rw [sc_succ]; exact dvd_add (dvd_refl _) (dvd_refl _)).trans ha
  exact ⟨h,dvd_add h (dvd_refl _)⟩

theorem split_sum (f : ℕ → ℝ) (a j : ℕ) :
    (∑ x ∈ block prof a (j+1), f x) = (∑ x ∈ block prof a j, f x) +
      ∑ x ∈ block prof (a+64*prof.M*2^j) j, f x := by
  unfold block
  rw [sc_succ, ← Nat.add_assoc, sum_Ico_consecutive f (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

theorem sum_levels {j J : ℕ} (hj : j ≤ J) {f g : ℕ → ℝ}
    (h : ∀ a, 64*prof.M*2^j ∣ a → (∑ x ∈ block prof a j, f x) ≤ ∑ x ∈ block prof a j, g x) :
    ∀ a, 64*prof.M*2^J ∣ a → (∑ x ∈ block prof a J, f x) ≤ ∑ x ∈ block prof a J, g x := by
  induction J, hj using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    intro a ha
    rw [split_sum, split_sum]
    exact add_le_add (ih _ (subalign ha).1) (ih _ (subalign ha).2)

structure Cover (prof : Profile) (f : Tuple prof) (C J : ℕ) (R ε : ℝ) where
  st : ℕ → ℕ → State prof (R^C)
  flat : ∀ j ≤ J, ∀ a, 64*prof.M*2^j ∣ a → ∀ x ∈ block prof a j, st j x = st j a
  good : ∀ j ≤ J, ∀ a, 64*prof.M*2^j ∣ a → Good f (st j a) R ε j a
  down : ∀ j ≤ J, ∀ x, Below (st (j+1) x) (st j x)
  mass : ∑ x ∈ range (64*prof.M*2^J), (gain prof C ε * (st 0 x).n) ≤ 2*(prof.k:ℝ) * (64*prof.M*2^J)

theorem cover_exists {C : ℕ} {R ε : ℝ} {f : Tuple prof}
    (hd : DetectAt prof C R ε) (hr : 2 ≤ R^C) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : Bounded prof f) (J : ℕ) : Nonempty (Cover prof f C J R ε) := by
  choose select hselect using stop hd hr he he' hf
  let recs : ℕ → ℕ → State prof (R^C) :=
    Nat.rec (fun _ => State.start (prof := prof) hr)
      (fun n out x => select (J-n) (baseAt prof (J-n) x) (out (baseAt prof (J-n) x)))
  let S (j : ℕ) := recs (J+1-j)
  have htop (x) : S (J+1) x = State.start (prof := prof) hr := by
    unfold S
    rw [Nat.sub_self]
    rfl
  have next (j : ℕ) (hj : j ≤ J) (x : ℕ) :
      S j x = select j (baseAt prof j x) (S (j+1) (baseAt prof j x)) := by
    unfold S
    rw [show J+1-j = (J+1-(j+1))+1 by omega]
    change select (J-(J+1-(j+1))) (baseAt prof (J-(J+1-(j+1))) x)
      (recs (J+1-(j+1)) (baseAt prof (J-(J+1-(j+1))) x)) = _
    rw [show J-(J+1-(j+1)) = j by omega]
  have flat (j : ℕ) (hj : j ≤ J) (a : ℕ) (ha : 64*prof.M*2^j ∣ a) (x : ℕ) (hx : x ∈ block prof a j) :
      S j x = S j a := by
    rw [next j hj x, next j hj a, base_eq ha hx]
    rw [show baseAt prof j a = a from Nat.div_mul_cancel ha]
  have upper (j : ℕ) (hj : j ≤ J) (x : ℕ) : S (j+1) (baseAt prof j x) = S (j+1) x := by
    rcases eq_or_lt_of_le hj with h|h
    · subst j
      rw [htop, htop]
    · rw [next (j+1) h (baseAt prof j x), next (j+1) h x, base_up]
  have loc (j : ℕ) (hj : j ≤ J) (a : ℕ) (ha : 64*prof.M*2^j ∣ a) :
      S j a = select j a (S (j+1) a) := by
    rw [next j hj a, show baseAt prof j a = a from Nat.div_mul_cancel ha]
  refine ⟨S,flat,?_,?_,?_⟩
  · intro j hj a ha
    rw [loc j hj a ha]
    exact (hselect _ _ _).2.2
  · intro j hj x
    rw [next j hj x, upper j hj x]
    exact (hselect _ _ _).1
  · let W (j x : ℕ) := stock f (S j x) (gain prof C ε) x
    let Z (j : ℕ) := ∑ x ∈ block prof 0 J, W j x
    have hs (j : ℕ) (hj : j ≤ J) : Z j ≤ Z (j+1) := by
      apply sum_levels hj (f := W j) (g := W (j+1)) _ 0 (dvd_zero _)
      intro a ha
      have ha' := (hselect j a (S (j+1) a)).2.1
      rw [← loc j hj a ha] at ha'
      refine le_trans (le_of_eq (sum_congr rfl (s₂ := block prof a j)
        (g := fun x => stock f (S j a) (gain prof C ε) x) ?_)) (ha'.trans ?_)
      · intro x hx
        unfold W
        rw [flat j hj a ha x hx]
      · apply le_of_eq
        refine sum_congr rfl fun x hx => ?_
        unfold W
        rw [← upper j hj x, base_eq ha hx]
    have hc (k : ℕ) (hk : k ≤ J+1) : Z 0 ≤ Z k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (by omega)).trans (hs k (by omega))
    rw [← block_zero]
    refine le_trans (b := Z 0) (sum_le_sum fun x _ => ?_) ((hc (J+1) le_rfl).trans ?_)
    · exact le_add_of_nonneg_left (energy_nonneg hf _ _)
    · calc
        Z (J+1) ≤ ∑ _x ∈ block prof 0 J, (2*(prof.k:ℝ)) := by
          apply sum_le_sum
          intro x _
          unfold W
          rw [htop, stock, show (State.start (prof := prof) hr).n = 0 from rfl, Nat.cast_zero, mul_zero, add_zero]
          exact energy_start f hr x
        _ = 2*(prof.k:ℝ) * (64*prof.M*2^J) := by rw [sum_const, nsmul_eq_mul, cast_block, mul_comm]


def num (s : Finset ℕ) (p : ℕ → Prop) : ℝ := ((s.filter p).card : ℝ)

theorem num_split (a j : ℕ) (p : ℕ → Prop) :
    num (block prof a (j+1)) p = num (block prof a j) p + num (block prof (a+64*prof.M*2^j) j) p := by
  unfold num
  simp only [← Finset.sum_boole]
  exact split_sum _ _ _

theorem num_mono {s : Finset ℕ} {p q : ℕ → Prop}
    (h : ∀ x ∈ s, p x → q x) : num s p ≤ num s q := by
  unfold num
  exact Nat.cast_le.mpr (card_le_card fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩)

theorem num_plus {s : Finset ℕ} {p q t : ℕ → Prop}
    (h : ∀ x ∈ s, t x → p x ∨ q x) : num s t ≤ num s p + num s q := by
  unfold num
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le (s.filter p) (s.filter q))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  simp only [mem_union, mem_filter]
  exact and_or_left.mp ⟨hx,h x hx hx'⟩

theorem num_cover {s : Finset ℕ} {p : ℕ → Prop} {K : ℕ} {q : ℕ → ℕ → Prop}
    {b : ℝ} (h : ∀ x ∈ s, p x → ∃ k ≤ K, q k x)
    (hb : ∀ k ≤ K, num s (q k) ≤ b) : num s p ≤ (K+1:ℝ)*b := by
  have hi : s.filter p ⊆ (range (K+1)).biUnion fun k => s.filter (q k) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨k,hk,hk'⟩ := h x hx hp
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,hk'⟩⟩
  calc
    num s p ≤ ∑ k ∈ range (K+1), num s (q k) := by
      unfold num
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hi).trans (card_biUnion_le))
    _ ≤ ∑ _k ∈ range (K+1), b := sum_le_sum fun k hk => hb k (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by simp

theorem num_eq (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    num s p = ((s.filter p).card : ℝ) := by
  unfold num
  congr 2
  ext
  simp

theorem num_local {a j : ℕ} {f : Tuple prof} {R ε : ℝ} {s : State prof r}
    (ha : 64*prof.M*2^j ∣ a) (hg : Good f s R ε j a)
    (N : ℕ) (hn : 0 < N) (hj : Nat.log 2 N = j) :
    num (block prof a j) (fun x => Interior prof x N ∧ ε < |avg prof f x N - avg prof s.g x N|) ≤
      (prof.k:ℝ) * Real.exp (-R) * (64*prof.M*2^j) := by
  have lo := Nat.pow_log_le_self 2 hn.ne'
  have hi := Nat.lt_pow_succ_log_self (show 1<2 by decide) N
  rw [hj] at lo hi
  let bad (i : Fin prof.k) (x : ℕ) :=
    a+3*prof.M*2^j ≤ x ∧ x < a+61*prof.M*2^j ∧
      ε/(prof.k:ℝ) < |avg prof (mix f s.g i) x N|
  have hb (i) : num (block prof a j) (bad i) ≤ Real.exp (-R)*(64*prof.M*2^j) := by
    simpa only [num,bad,cast_block] using hg N lo hi i
  let B := fun i => (block prof a j).filter (bad i)
  let P := fun x => Interior prof x N ∧ ε < |avg prof f x N - avg prof s.g x N|
  have hsub : (block prof a j).filter P ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨hx,ht,hw⟩ := mem_filter.mp hx
    unfold Interior at ht
    rw [hj] at ht
    have hx' := base_mod ha hx
    rw [mix_avg] at hw
    by_contra hbad
    have hh (i) : |avg prof (mix f s.g i) x N| ≤ ε/(prof.k : ℝ) := by
      apply le_of_not_gt
      intro hgt
      exact hbad (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,by unfold bad; exact ⟨by omega,by omega,hgt⟩⟩⟩)
    have hk : (prof.k : ℝ) ≠ 0 := by
      exact_mod_cast (show prof.k ≠ 0 by have := prof.hk; omega)
    apply not_lt_of_ge _ hw
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_sum fun i _ => hh i)
    rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hk]
  calc
    num (block prof a j) P ≤ ∑ i, num (block prof a j) (bad i) := by
      have h₁ : num (block prof a j) P = (((block prof a j).filter P).card:ℝ) := num_eq _ _
      have h₂ (i : Fin prof.k) : num (block prof a j) (bad i) = ((B i).card:ℝ) := num_eq _ _
      rw [h₁]
      simp_rw [h₂]
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _i : Fin prof.k, Real.exp (-R)*(64*prof.M*2^j) := sum_le_sum fun i _ => hb i
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem num_levels {j J : ℕ} (hj : j ≤ J) (P : ℕ → Prop) (ρ : ℝ)
    (h : ∀ a, 64*prof.M*2^j ∣ a → num (block prof a j) P ≤ ρ*(64*prof.M*2^j)) :
    ∀ a, 64*prof.M*2^J ∣ a → num (block prof a J) P ≤ ρ*(64*prof.M*2^J) := by
  induction J, hj using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    intro a ha
    rw [num_split]
    have h₁ := ih _ (subalign ha).1
    have h₂ := ih _ (subalign ha).2
    rw [pow_succ]
    linarith only [h₁,h₂]

theorem grid_scale (b j t : ℕ) (ht : t < b) :
    Nat.log 2 (2^j + t*2^j/b) = j := by
  have hd : t*2^j/b < 2^j := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact (Nat.mul_lt_mul_of_pos_right ht (show 0 < 2^j by positivity)).trans_eq (Nat.mul_comm _ _)
  apply Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right ..)
  rw [pow_succ]
  omega

theorem grid_bound {b J N : ℕ} (hn : N ∈ Grid b J) : Nat.log 2 N ≤ J := by
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hn
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hj'
  rw [grid_scale b j t (mem_range.mp ht)]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem grid_sparse (b J : ℕ) : Sparse b (Grid b J) := by
  constructor
  · intro n hn
    obtain ⟨j,_,hj'⟩ := mem_biUnion.mp hn
    obtain ⟨t,_,rfl⟩ := mem_image.mp hj'
    positivity
  · intro j
    have he : (Grid b J).filter (fun n => Nat.log 2 n = j) ⊆
        (range b).image (fun t => 2^j + t*2^j/b) := by
      intro n hn
      obtain ⟨hg,hlog⟩ := mem_filter.mp hn
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hg
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
      rw [grid_scale b k t (mem_range.mp ht)] at hlog
      subst k
      exact mem_image.mpr ⟨t,ht,rfl⟩
    exact (card_le_card he).trans (card_image_le.trans (card_range b).le)


theorem num_of_empty {s : Finset ℕ} {p : ℕ → Prop}
    (h : ∀ x ∈ s, ¬ p x) : num s p = 0 := by
  have he : s.filter p = ∅ := eq_empty_of_forall_notMem fun x hx =>
    h x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  unfold num
  rw [he, card_empty, Nat.cast_zero]

/- A fixed number of updates labels a consecutive piece of each path.
When a block's label is not the one charged, every possible witness
is already at one of the smaller scales. -/
def Active (n : ℕ → ℕ → ℕ) (k j x N : ℕ) : Prop :=
  Nat.log 2 N ≤ j ∧ n (Nat.log 2 N) x = k

theorem spread {J : ℕ} (n : ℕ → ℕ → ℕ)
    (hf : ∀ j ≤ J, ∀ a, 64*prof.M*2^j ∣ a → ∀ x ∈ block prof a j, n j x = n j a)
    (k : ℕ) (p : ℕ → (ℕ → Prop) → Prop)
    (hmono : ∀ x P Q, (∀ i, P i → Q i) → p x P → p x Q)
    (hpos : ∀ x P, p x P → ∃ i, P i)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpaid : ∀ j ≤ J, ∀ a, 64*prof.M*2^j ∣ a → n j a = k →
      num (block prof a j) (fun x => p x (Active n k j x)) ≤ ρ*(64*prof.M*2^j)) :
    num (range (64*prof.M*2^J)) (fun x => p x (Active n k J x)) ≤ ρ*(64*prof.M*2^J) := by
  suffices ∀ j ≤ J, ∀ a, 64*prof.M*2^j ∣ a →
      num (block prof a j) (fun x => p x (Active n k j x)) ≤ ρ*(64*prof.M*2^j) by
    rw [← block_zero]
    exact this J le_rfl 0 (dvd_zero _)
  intro j
  induction j with
  | zero =>
    intro hj a ha
    by_cases h : n 0 a = k
    · exact hpaid 0 hj a ha h
    · rw [num_of_empty (p := fun x => p x (Active n k 0 x)) (s := block prof a 0) ?_]
      · positivity
      · intro x hx hp
        obtain ⟨i,hi⟩ := hpos x _ hp
        exact h ((hf 0 hj a ha x hx).symm.trans ((Nat.eq_zero_of_le_zero hi.1) ▸ hi.2))
  | succ j ih =>
    intro hj a ha
    by_cases h : n (j+1) a = k
    · exact hpaid _ hj a ha h
    · apply le_trans (num_mono (q := fun x => p x (Active n k j x)) ?_)
      · rw [num_split, pow_succ]
        have h₁ := ih (by omega) _ (subalign ha).1
        have h₂ := ih (by omega) _ (subalign ha).2
        linarith only [h₁,h₂]
      · intro x hx hp
        refine hmono x _ _ ?_ hp
        intro N hn
        have hne : Nat.log 2 N ≠ j+1 := by
          intro hs
          exact h ((hf _ hj a ha x hx).symm.trans (hs ▸ hn.2))
        exact ⟨by have := hn.1; omega,hn.2⟩

section OnTree
variable {f : Tuple prof} {C J : ℕ} {R ε : ℝ} (c : Cover prof f C J R ε)

def Cover.val (x N : ℕ) : ℝ := avg prof (c.st (Nat.log 2 N) x).g x N

def Cover.rank (j x : ℕ) : ℕ := (c.st j x).n

def Cover.miss (N x : ℕ) : Prop := Interior prof x N ∧ ε < |avg prof f x N - c.val x N|

theorem Cover.chain {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) (x : ℕ) :
    Below (c.st j x) (c.st i x) := by
  induction j, hij using Nat.le_induction with
  | base => exact Below.refl _
  | succ j _ ih => exact (c.down j (by omega) x).trans (ih (by omega))

theorem Cover.same {x i j : ℕ} (hij : i ≤ j) (hj : j ≤ J)
    (he : c.rank j x = c.rank i x) : c.st i x = c.st j x :=
  ((c.chain hij hj x).2 he).symm

theorem Cover.anti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) (x : ℕ) :
    c.rank j x ≤ c.rank i x := (c.chain hij hj x).1

theorem Cover.rank_flat (j : ℕ) (hj : j ≤ J) (a : ℕ) (ha : 64*prof.M*2^j ∣ a)
    (x : ℕ) (hx : x ∈ block prof a j) : c.rank j x = c.rank j a :=
  congrArg State.n (c.flat j hj a ha x hx)

theorem Cover.model_at (hr : 2 ≤ R^C) {Q : ℝ} {K : ℕ} (hQ : cost (R^C) K ≤ Q)
    {j x : ℕ} (hk : c.rank j x ≤ K) :
    ∀ i, Structured prof.m Q ((c.st j x).g i) :=
  fun i => structured_mono ((c.st j x).model i) ((cost_mono hr hk).trans hQ)

theorem Cover.miss_local (N : ℕ) (hn : 0 < N) (hj : Nat.log 2 N ≤ J)
    (a : ℕ) (ha : 64*prof.M*2^(Nat.log 2 N) ∣ a) :
    num (block prof a (Nat.log 2 N)) (c.miss N) ≤ (prof.k:ℝ) * Real.exp (-R) * (64*prof.M*2^(Nat.log 2 N)) := by
  apply le_trans _ (num_local ha (c.good _ hj a ha) N hn rfl)
  apply num_mono
  intro x hx hn
  unfold miss at hn
  unfold val at hn
  rw [c.flat _ hj a ha x hx] at hn
  exact hn

theorem Cover.miss_all (N : ℕ) (hn : 0 < N) (hj : Nat.log 2 N ≤ J) :
    num (range (64*prof.M*2^J)) (c.miss N) ≤ (prof.k:ℝ) * Real.exp (-R) * (64*prof.M*2^J) := by
  rw [← block_zero]
  exact num_levels hj (c.miss N) _ (c.miss_local N hn hj) _ (dvd_zero _)

theorem Cover.excess (hε : 0 < ε) (K : ℕ) (hK : 1 ≤ K)
    (hb : 2*(prof.k:ℝ) ≤ gain prof C ε * ε * K) :
    num (range (64*prof.M*2^J)) (fun x => K < c.rank 0 x) ≤ ε * (64*prof.M*2^J) := by
  let I := range (64*prof.M*2^J)
  have hc : 0 < gain prof C ε := by
    have hk : 0 < prof.k := by have := prof.hk; omega
    unfold gain
    positivity
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hl : (gain prof C ε * K) * num I (fun x => K < c.rank 0 x) ≤
      ∑ x ∈ I, gain prof C ε * (c.st 0 x).n := by
    unfold num
    rw [← sum_boole, Finset.mul_sum]
    apply sum_le_sum
    intro x _
    split
    · next h =>
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) hc.le
    · rw [mul_zero]
      positivity
  apply le_of_mul_le_mul_left _ (mul_pos hc hk)
  refine (hl.trans c.mass).trans ?_
  have hv := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 64*prof.M*2^J by positivity)
  linarith only [hv]

end OnTree

def SelectAt (prof : Profile) (C : ℕ) : Prop :=
    ∀ R : ℝ, 2 ≤ R → ∀ b : ℕ, (b:ℝ) ≤ R →
    ∀ T : Finset ℕ, Sparse b T → ∀ f g : Tuple prof,
      (∀ i, Structured prof.m R (f i)) → (∀ i, Structured prof.m R (g i)) →
    ∀ t β γ : ℝ, 0 < t → 0 ≤ β → 0 ≤ γ → R^C*β ≤ γ^prof.E →
    ∀ a j : ℕ, 64*prof.M*2^j ∣ a → (∀ n ∈ T, Nat.log 2 n ≤ j) →
    ∀ Y : ℕ → ℕ → Prop, (∀ n ∈ T, ∀ z : ℕ, 64*prof.M*2^(Nat.log 2 n) ∣ z →
      (((block prof z (Nat.log 2 n)).filter (Y n)).card : ℝ) ≤ β*(64*prof.M*2^(Nat.log 2 n))) →
    ∀ X : Finset ℕ, X ⊆ block prof a j → ∀ N : ℕ → ℕ,
      (∀ x ∈ X, N x ∈ T ∧ Y (N x) x ∧ ∀ n ∈ T, N x ≤ n → Interior prof x n → ¬ Y n x →
        t ≤ |(avg prof f x (N x)-avg prof g x (N x))-(avg prof f x n-avg prof g x n)|) →
    (X.card : ℝ) ≤ (R^C*β+R^C*(γ+Real.exp (-R))/t)*(64*prof.M*2^j)

def FixedAt (prof : Profile) (b : ℕ) (R t ζ : ℝ) (V : ℕ) : Prop :=
    ∀ a j : ℕ, ∀ T : Finset ℕ, Sparse b T →
    (∀ n ∈ T, Nat.log 2 n ≤ j) → ∀ f : Tuple prof, (∀ i, Structured prof.m R (f i)) →
      (((block prof a j).filter fun x : ℕ => HasJumps (· ∈ T) t V (avg prof f x)).card : ℝ) ≤
        ζ * (64*prof.M*2^j)

theorem map_jumps {D E : ℕ → Prop} {t : ℝ} {V : ℕ} {f g : ℕ → ℝ}
    (h : HasJumps D t V f) (he : ∀ n, D n → E n ∧ f n = g n) : HasJumps E t V g := by
  obtain ⟨S,hs,hh,hp⟩ := h
  refine ⟨S,hs,?_,hp⟩
  intro p h
  obtain ⟨hl,hr,hlt,ho⟩ := hh p h
  obtain ⟨h₁,e₁⟩ := he _ hl
  obtain ⟨h₂,e₂⟩ := he _ hr
  exact ⟨h₁,h₂,hlt,by rw [← e₁,← e₂]; exact ho⟩

theorem exists_endpoint {D : ℕ → Prop} {t : ℝ} {V : ℕ} {f : ℕ → ℝ}
    (hv : 0 < V) (h : HasJumps D t V f) : ∃ n, D n := by
  obtain ⟨S,hs,hh,_⟩ := h
  obtain ⟨p,hp⟩ := card_pos.mp (hv.trans_le hs)
  exact ⟨_,(hh p hp).1⟩

theorem sparse_cut {b : ℕ} {T : Finset ℕ} (h : Sparse b T) (j : ℕ) :
    Sparse b (T.filter fun N => Nat.log 2 N ≤ j) := by
  refine ⟨fun n hn => h.1 n (mem_filter.mp hn).1, ?_⟩
  intro k
  apply le_trans _ (h.2 k)
  apply card_le_card
  intro n hn
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1.1,hn.2⟩

section FirstRound
variable {f : Tuple prof} {C J b V K : ℕ} {R ε Q t ζ : ℝ} (c : Cover prof f C J R ε)

theorem Cover.charged_jumps (hr : 2 ≤ R^C) (hQ : cost (R^C) K ≤ Q)
    (hζ : 0 < ζ) (hV : 0 < V) (hv : FixedAt prof b Q t ζ V) (k : ℕ) (hk : k ≤ K) :
    num (range (64*prof.M*2^J)) (fun x => HasJumps
      (fun N => N ∈ Grid b J ∧ Active c.rank k J x N) t V (c.val x)) ≤ ζ*(64*prof.M*2^J) := by
  refine spread c.rank c.rank_flat k
    (fun x D => HasJumps (fun N => N ∈ Grid b J ∧ D N) t V (c.val x)) ?_ ?_ hζ.le ?_
  · intro x P Q' hh hp
    exact map_jumps hp fun n hn => ⟨⟨hn.1,hh _ hn.2⟩,rfl⟩
  · intro x P hp
    obtain ⟨n,hn⟩ := exists_endpoint hV hp
    exact ⟨n,hn.2⟩
  · intro j hj a ha hka
    let T := (Grid b J).filter fun N => Nat.log 2 N ≤ j
    have hb : ∀ n ∈ T, Nat.log 2 n ≤ j := fun _ hn => (mem_filter.mp hn).2
    have hm := hv a j T (sparse_cut (grid_sparse b J) j) hb (c.st j a).g
      (c.model_at hr hQ (hka.trans_le hk))
    apply le_trans _ hm
    rw [num_eq]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,ho⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,map_jumps ho ?_⟩
    intro n hn
    obtain ⟨hn,hlog,hk'⟩ := hn
    have hxk : c.rank j x = c.rank (Nat.log 2 n) x :=
      (c.rank_flat j hj a ha x hx).trans (hka.trans hk'.symm)
    refine ⟨mem_filter.mpr ⟨hn,hlog⟩,?_⟩
    unfold val
    rw [c.same hlog hj hxk,c.flat _ hj a ha x hx]

theorem Cover.few_jumps (hr : 2 ≤ R^C) (hQ : cost (R^C) K ≤ Q) (hε : 0 < ε)
    (hK : 1 ≤ K) (hcost : 2*(prof.k:ℝ) ≤ gain prof C ε * ε * K)
    (hV : 0 < V) (hv : FixedAt prof b Q t (ε/(K+1:ℝ)) V) :
    num (range (64*prof.M*2^J)) (fun x =>
      HasJumps (fun N => N ∈ Grid b J ∧ Interior prof x N) t ((K+1)*(V+1)) (c.val x)) ≤
      2 * ε * (64*prof.M*2^J) := by
  let I := range (64*prof.M*2^J)
  let fail (k x : ℕ) := HasJumps
    (fun N => N ∈ Grid b J ∧ Active c.rank k J x N) t V (c.val x)
  let high (x : ℕ) := K < c.rank 0 x
  have hm : num I (fun x => ∃ k ≤ K, fail k x) ≤
      (K+1:ℝ) * (ε/(K+1:ℝ)*(64*prof.M*2^J)) :=
    num_cover (q := fail) (fun _ _ h => h)
      (fun k hk => c.charged_jumps hr hQ (by positivity) hV hv k hk)
  have hm' : num I (fun x => ∃ k ≤ K, fail k x) ≤ ε * (64*prof.M*2^J) := by
    apply hm.trans
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  have hc := add_le_add (c.excess hε K hK hcost) hm'
  apply le_trans (num_plus (p := high) (q := fun x => ∃ k ≤ K, fail k x) ?_)
  · exact hc.trans (by linarith)
  · intro x _ hj
    by_cases hh : K < c.rank 0 x
    · exact Or.inl hh
    right
    by_contra! hn
    apply rank_jump _ _ _ _ _ (fun N => c.rank (Nat.log 2 N) x) _ _ _ hj
    · intro N hN
      exact (c.anti (Nat.zero_le _) (grid_bound hN.1) x).trans (not_lt.mp hh)
    · intro M N _ hN hmn
      exact c.anti (Nat.log_mono_right hmn) (grid_bound hN.1) x
    · intro k hk hk'
      apply hn k hk
      apply map_jumps hk'
      intro N hN
      exact ⟨⟨hN.1.1,grid_bound hN.1.1,hN.2⟩,rfl⟩

end FirstRound
/- The sum of two update counts stays constant on a branch exactly
when each individual count stays constant. -/
section Compare
variable {f : Tuple prof} {C E J b K K' : ℕ} {R R' ε ε' Q γ : ℝ}
    (c : Cover prof f C J R ε) (c' : Cover prof f C J R' ε')

def joint (j x : ℕ) : ℕ := c.rank j x + c'.rank j x

def difference (x N : ℕ) : ℝ := c.val x N - c'.val x N

def jointMiss (N x : ℕ) : Prop := c.miss N x ∨ c'.miss N x

theorem joint_flat (j : ℕ) (hj : j ≤ J) (a : ℕ) (ha : 64*prof.M*2^j ∣ a)
    (x : ℕ) (hx : x ∈ block prof a j) : joint c c' j x = joint c c' j a := by
  unfold joint
  rw [c.rank_flat j hj a ha x hx,c'.rank_flat j hj a ha x hx]

theorem agree {k a j x N : ℕ} (hj : j ≤ J) (ha : 64*prof.M*2^j ∣ a)
    (ht : joint c c' j a = k) (hx : x ∈ block prof a j) (hn : Active (joint c c') k j x N)
    (M : ℕ) (hm : Nat.log 2 M ≤ j) (hl : N ≤ M) :
    avg prof (c.st j a).g x M - avg prof (c'.st j a).g x M = difference c c' x M := by
  have e := (joint_flat c c' j hj a ha x hx).trans (ht.trans hn.2.symm)
  have h₁ := c.anti hm hj x
  have h₂ := c'.anti hm hj x
  have h₃ := c.anti (Nat.log_mono_right hl) (hm.trans hj) x
  have h₄ := c'.anti (Nat.log_mono_right hl) (hm.trans hj) x
  unfold joint at e
  have e₁ := c.same (x := x) hm hj (by omega)
  have e₂ := c'.same (x := x) hm hj (by omega)
  unfold difference Cover.val
  rw [e₁,e₂,c.flat j hj a ha x hx,c'.flat j hj a ha x hx]

theorem quiet (he : ε' ≤ ε) {N x : ℕ} (hN : Interior prof x N) (hy : ¬ jointMiss c c' N x) :
    |difference c c' x N| ≤ 2*ε := by
  have h₁ : |avg prof f x N - c.val x N| ≤ ε :=
    le_of_not_gt (fun h => hy (Or.inl ⟨hN,h⟩))
  have h₂ : |avg prof f x N - c'.val x N| ≤ ε' :=
    le_of_not_gt (fun h => hy (Or.inr ⟨hN,h⟩))
  unfold difference
  have ht := abs_sub_le (c.val x N) (avg prof f x N) (c'.val x N)
  rw [abs_sub_comm (c.val x N) (avg prof f x N)] at ht
  linarith

theorem joint_local (hR : R ≤ R') (n : ℕ) (hn : 0 < n) (hj : Nat.log 2 n ≤ J)
    (a : ℕ) (ha : 64*prof.M*2^(Nat.log 2 n) ∣ a) :
    (((block prof a (Nat.log 2 n)).filter (jointMiss c c' n)).card : ℝ) ≤
      2*(prof.k:ℝ) * Real.exp (-R)*(64*prof.M*2^(Nat.log 2 n)) := by
  rw [← num_eq]
  have h := add_le_add (c.miss_local n hn hj a ha) (c'.miss_local n hn hj a ha)
  apply le_trans (num_plus (p := c.miss n) (q := c'.miss n) (fun _ _ h => h))
  refine h.trans ?_
  have hp := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hR))
    (show (0:ℝ) ≤ 64*prof.M*2^(Nat.log 2 n) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) prof.k)]

def alarm (b K K' : ℕ) (x : ℕ) (P : ℕ → Prop) : Prop :=
  c.rank 0 x ≤ K ∧ c'.rank 0 x ≤ K' ∧
    ∃ N ∈ Grid b J, P N ∧ Interior prof x N ∧ 4*ε < |difference c c' x N|

def price (prof : Profile) (E : ℕ) (Q R γ ε : ℝ) : ℝ :=
  Q^E * (2*(prof.k:ℝ) * Real.exp (-R)) + Q^E * (γ+Real.exp (-Q)) / ε

theorem alarm_at (hs : SelectAt prof E) (hr : 2 ≤ R^C) (hr' : 2 ≤ R'^C)
    (hR : R ≤ R') (he : 0 < ε) (he' : ε' ≤ ε)
    (hQ : 2 ≤ Q) (hb : (b:ℝ) ≤ Q) (hq : cost (R^C) K ≤ Q) (hq' : cost (R'^C) K' ≤ Q)
    (hg : 0 ≤ γ) (hprice : Q^E * (2*(prof.k:ℝ) * Real.exp (-R)) ≤ γ^prof.E)
    (k : ℕ) :
    num (range (64*prof.M*2^J)) (fun x => alarm c c' b K K' x (Active (joint c c') k J x)) ≤
      price prof E Q R γ ε * (64*prof.M*2^J) := by
  have hρ : 0 ≤ price prof E Q R γ ε := by unfold price; positivity
  refine spread (joint c c') (joint_flat c c') k (alarm c c' b K K') ?_ ?_ hρ ?_
  · rintro x P W h ⟨hn,hn',N,hN,hp,hi,ha⟩
    exact ⟨hn,hn',N,hN,h N hp,hi,ha⟩
  · rintro x P ⟨_,_,N,_,hN,_⟩
    exact ⟨N,hN⟩
  · intro j hj a ha hk
    let p := fun x => alarm c c' b K K' x (Active (joint c c') k j x)
    let T := (Grid b J).filter fun N => Nat.log 2 N ≤ j
    let X := (block prof a j).filter p
    let Y := jointMiss c c'
    have hxall (x : ℕ) (hx : x ∈ X) : p x := (mem_filter.mp hx).2
    by_cases hne : X.Nonempty
    · obtain ⟨x₀,h₀⟩ := hne
      have hx₀ := (mem_filter.mp h₀).1
      have hk₁ : c.rank j a ≤ K :=
        (c.rank_flat j hj a ha x₀ hx₀).symm.trans_le
          ((c.anti (Nat.zero_le _) hj x₀).trans (hxall x₀ h₀).1)
      have hk₂ : c'.rank j a ≤ K' :=
        (c'.rank_flat j hj a ha x₀ hx₀).symm.trans_le
          ((c'.anti (Nat.zero_le _) hj x₀).trans (hxall x₀ h₀).2.1)
      have hY : ∀ n ∈ T, ∀ z : ℕ, 64*prof.M*2^(Nat.log 2 n) ∣ z →
          (((block prof z (Nat.log 2 n)).filter (Y n)).card : ℝ) ≤ 2*(prof.k:ℝ)*Real.exp (-R)*(64*prof.M*2^(Nat.log 2 n)) := by
        intro n hn z hz
        have hv := (mem_filter.mp hn).1
        exact joint_local c c' hR n ((grid_sparse b J).1 n hv) (grid_bound hv) z hz
      have hw : ∀ x ∈ X, ∃ N ∈ Grid b J, Active (joint c c') k j x N ∧
          Interior prof x N ∧ 4 * ε < |difference c c' x N| :=
        fun x hx => (hxall x hx).2.2
      choose! N hN hN' using hw
      change (X.card : ℝ) ≤ _
      apply hs Q hQ b hb T (sparse_cut (grid_sparse b J) j)
        (c.st j a).g (c'.st j a).g (c.model_at hr hq hk₁) (c'.model_at hr' hq' hk₂)
        ε (2*(prof.k:ℝ)*Real.exp (-R)) γ he (by positivity) hg hprice a j ha
        (fun _ hn => (mem_filter.mp hn).2) Y hY X (filter_subset ..) N
      intro x hx
      have hx' := (mem_filter.mp hx).1
      obtain ⟨hn,hin,hbig⟩ := hN' x hx
      refine ⟨mem_filter.mpr ⟨hN x hx,hn.1⟩,?_,?_⟩
      · by_contra hsmall
        exact (not_lt.mpr ((quiet c c' he' hin hsmall).trans (by linarith))) hbig
      · intro m hm hnm hmi hy
        rw [agree c c' hj ha hk hx' hn (N x) hn.1 le_rfl,
          agree c c' hj ha hk hx' hn m (mem_filter.mp hm).2 hnm]
        have htri := abs_sub_abs_le_abs_sub (difference c c' x (N x)) (difference c c' x m)
        linarith only [htri,hbig,quiet c c' he' hmi hy,he]
    · change (X.card : ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
      positivity

theorem alarm_count (hs : SelectAt prof E) (hr : 2 ≤ R^C) (hr' : 2 ≤ R'^C)
    (hR : R ≤ R') (he : 0 < ε) (he' : 0 < ε') (he₂ : ε' ≤ ε)
    (hQ : 2 ≤ Q) (hb : (b:ℝ) ≤ Q) (hq : cost (R^C) K ≤ Q) (hq' : cost (R'^C) K' ≤ Q)
    (hg : 0 ≤ γ) (hprice : Q^E * (2*(prof.k:ℝ) * Real.exp (-R)) ≤ γ^prof.E)
    (hk : 1 ≤ K) (hk' : 1 ≤ K') (hcost : 2*(prof.k:ℝ) ≤ gain prof C ε * ε * K)
    (hcost' : 2*(prof.k:ℝ) ≤ gain prof C ε' * ε' * K')
    (hsize : (1 + (K:ℝ) + (K':ℝ)) * price prof E Q R γ ε ≤ ε) :
    num (range (64*prof.M*2^J)) (fun x => ∃ N ∈ Grid b J,
      Interior prof x N ∧ 4*ε < |difference c c' x N|) ≤ 3 * ε * (64*prof.M*2^J) := by
  let I := range (64*prof.M*2^J)
  let bad (x : ℕ) := K < c.rank 0 x ∨ K' < c'.rank 0 x
  have hhigh : num I bad ≤ ε*(64*prof.M*2^J) + ε'*(64*prof.M*2^J) :=
    (num_plus (p := fun x => K < c.rank 0 x) (q := fun x => K' < c'.rank 0 x)
      (fun _ _ h => h)).trans (add_le_add (c.excess he K hk hcost) (c'.excess he' K' hk' hcost'))
  let low (x : ℕ) := alarm c c' b K K' x (fun _ => True)
  have hlow : num I low ≤ ε*(64*prof.M*2^J) := by
    let fail k x := alarm c c' b K K' x (Active (joint c c') k J x)
    apply le_trans (num_cover (q := fail) (K := K+K')
      (b := price prof E Q R γ ε * (64*prof.M*2^J)) ?_ ?_)
    · push_cast
      have hm := mul_le_mul_of_nonneg_right hsize (show (0:ℝ) ≤ 64*prof.M*2^J by positivity)
      linarith only [hm]
    · rintro x _ ⟨h₁,h₂,N,hN,_,hi,ha⟩
      have hj := grid_bound hN
      have hki := (c.anti (Nat.zero_le _) hj x).trans h₁
      have hki' := (c'.anti (Nat.zero_le _) hj x).trans h₂
      exact ⟨joint c c' (Nat.log 2 N) x,Nat.add_le_add hki hki',
        h₁,h₂,N,hN,⟨hj,rfl⟩,hi,ha⟩
    · intro k _
      exact alarm_at c c' hs hr hr' hR he he₂ hQ hb hq hq' hg hprice k
  apply le_trans (num_plus (p := bad) (q := low) ?_)
  · apply le_trans (add_le_add hhigh hlow)
    have hm := mul_le_mul_of_nonneg_right he₂ (show (0:ℝ) ≤ 64*prof.M*2^J by positivity)
    linarith only [hm]
  · rintro x _ ⟨N,hN,hi,ha⟩
    by_cases h : bad x
    · exact Or.inl h
    · exact Or.inr ⟨le_of_not_gt (fun hk => h (Or.inl hk)),
        le_of_not_gt (fun hk => h (Or.inr hk)),N,hN,trivial,hi,ha⟩

end Compare

section Assemble
variable {C E b : ℕ} {K : ℕ → ℕ} {R Q γ : ℕ → ℝ}

theorem base_large {C : ℕ} {R : ℝ} (hC : 1 ≤ C) (hR : 2 ≤ R) : 2 ≤ R^C :=
  hR.trans ((show R^1 = R by rw [pow_one]).symm.trans_le
    (pow_le_pow_right₀ (by linarith) hC))

theorem obtain_cover (hC : 1 ≤ C)
    (hd : ∀ r s : ℝ, 2 ≤ r → 1 ≤ r * (s/(prof.k : ℝ)) → s/(prof.k : ℝ) ≤ 1 → DetectAt prof C r s)
    {f : Tuple prof} (hf : Bounded prof f) (J m : ℕ) (hb : BudgetAt prof C E b K R Q γ m) :
    Nonempty (Cover prof f C J (R m) (δ m)) := by
  obtain ⟨_,_,hR,hτ,_⟩ := hb
  have hk₀ : (1:ℝ) ≤ prof.k := by exact_mod_cast (show 1 ≤ prof.k by have := prof.hk; omega)
  exact cover_exists (hd _ _ hR hτ ((div_le_self (delta_pos m).le hk₀).trans (delta_le_one m)))
    (base_large hC hR) (delta_pos m) (delta_le_one m) hf J

theorem make_round {f : Tuple prof} {J : ℕ} {ε : ℝ} {V : ℕ → ℕ}
    (hC : 1 ≤ C) (hs : SelectAt prof E) (m : ℕ) (hb : BudgetAt prof C E b K R Q γ m)
    (hb' : BudgetAt prof C E b K R Q γ (m+1))
    (hV : 0 < V m) (hv : FixedAt prof b (Q m) (ε / 2) (δ m / (K m + 1 : ℝ)) (V m))
    (c : Cover prof f C J (R m) (δ m)) (c' : Cover prof f C J (R (m+1)) (δ (m+1)))
    (G : ℕ → ℕ → ℕ → ℝ) (hg : G m = c.val) (hg' : G (m+1) = c'.val) :
    RoundData prof b J ε f (fun n => (K n+1)*(V n+1)) G m := by
  obtain ⟨hk,hc,hR,_,hR',hβ,hQ,hbq,hq,hq',hγ,hβγ,hρ⟩ := hb
  obtain ⟨hk',hc',hr',_⟩ := hb'
  have hr := base_large hC hR
  unfold RoundData
  rw [hg,hg']
  refine ⟨Nat.succ_le_of_lt (by positivity),?_,?_,?_⟩
  · intro N hn
    rw [← num_eq]
    have hl := c.miss_all N ((grid_sparse b J).1 N hn) (grid_bound hn)
    apply hl.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [Real.exp_pos (-(R m)), delta_pos m]
  · rw [← num_eq]
    exact alarm_count c c' hs hr (base_large hC hr') hR' (delta_pos m)
      (delta_pos _) (delta_anti m) hQ hbq hq hq' hγ hβγ hk hk' hc hc' hρ
  · rw [← num_eq]
    exact c.few_jumps hr hq (delta_pos m) hk hc hV hv

theorem assemble (hC : 1 ≤ C)
    (hd : ∀ r s : ℝ, 2 ≤ r → 1 ≤ r * (s/(prof.k : ℝ)) → s/(prof.k : ℝ) ≤ 1 → DetectAt prof C r s)
    (hs : SelectAt prof E) (hm : StructuredMean prof)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hb : ∀ᶠ n in atTop, BudgetAt prof C E b K R Q γ n) :
    ∃ H : ℕ, 0 < H ∧ ∀ (J : ℕ) (f : Tuple prof), Bounded prof f →
      (((Finset.range (64 * prof.M * 2^J)).filter fun i =>
        HasJumps (fun N => N ∈ Grid b J ∧ Interior prof i N) ε H (avg prof f i)).card : ℝ) ≤
        η * (64 * prof.M * 2^J) := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.1 hb
  have hfix : ∀ m ≥ m₀, ∃ V : ℕ, 0 < V ∧ FixedAt prof b (Q m) (ε/2) (δ m / (K m+1:ℝ)) V := by
    intro m hm₀
    obtain ⟨_,_,_,_,_,_,hQ,hbq,_⟩ := h₀ m hm₀
    have hd₀ := delta_pos m
    exact fixed_jump prof hm b (Q m) hQ hbq _ _ (by positivity) (by positivity)
  choose! V hv hv' using hfix
  apply close_tail prof b ε η hε hη m₀ (fun n => (K n+1)*(V n+1))
  intro J f hf
  let c (m : ℕ) (h : m₀ ≤ m) : Cover prof f C J (R m) (δ m) :=
    Classical.choice (obtain_cover hC hd hf J m (h₀ m h))
  let G (m : ℕ) : ℕ → ℕ → ℝ := if h : m₀ ≤ m then (c m h).val else 0
  have hG (m : ℕ) (h : m₀ ≤ m) : G m = (c m h).val := by simp [G,h]
  refine ⟨G,?_⟩
  intro m h
  have h' := h.trans (Nat.le_succ _)
  exact make_round hC hs m (h₀ m h) (h₀ _ h') (hv m h) (hv' m h)
    (c m h) (c _ h') G (hG m h) (hG _ h')

end Assemble
end Dyadic

theorem finite_jump (p : Profile) (hd : LocalDetection p) (hm : StructuredMean p) :
    FiniteJump p := by
  intro ε η hε _ hη _
  obtain ⟨C,hC,hdet⟩ := hd
  obtain ⟨E,hE,hsel⟩ := Dyadic.selection p hm
  have hdet' : ∀ r s : ℝ, 2 ≤ r → 1 ≤ r * (s/(p.k : ℝ)) → s/(p.k : ℝ) ≤ 1 → Dyadic.DetectAt p C r s :=
    fun r s hr hh hs => hdet r (s/(p.k : ℝ)) hr hh hs
  obtain ⟨b,hb⟩ := exists_nat_gt (1/ε)
  have hb₀ : 0 < b := by exact_mod_cast (lt_trans (by positivity) hb : (0:ℝ) < b)
  have hb₁ := ((div_lt_iff₀ hε).mp hb).le
  obtain ⟨K,R,Q,γ,hparams⟩ := Dyadic.budgets p C E b hC hE
  obtain ⟨H,hH,hresult⟩ := Dyadic.assemble hC hdet' hsel hm ε η hε hη hparams
  exact ⟨b,H,hb₀,hb₁,hH,hresult⟩

end Multi
