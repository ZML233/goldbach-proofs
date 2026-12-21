import Conjectures.ArxivProblems.PointwiseThree.Common

noncomputable section
open Filter
open scoped Classical
namespace Triple

theorem Law.expect_const {α : Type} (P : Law α) (r : ℝ) :
    P.expect (fun _ => r) = r := by
  change (∑ i, P.mass i * r) = r
  rw [← Finset.sum_mul, P.total, one_mul]

namespace Law
variable {α β : Type}

theorem expect_zero (P : Law α) : P.expect (fun _ => 0) = 0 := by
  exact P.expect_const _

theorem expect_one (P : Law α) : P.expect (fun _ => 1) = 1 := by
  exact P.expect_const _

theorem expect_add (P : Law α) (f g : α → ℝ) :
    P.expect (fun x => f x + g x) = P.expect f + P.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (P : Law α) (f g : α → ℝ) :
    P.expect (fun x => f x - g x) = P.expect f - P.expect g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_neg (P : Law α) (f : α → ℝ) :
    P.expect (fun x => -f x) = -P.expect f := by
  simp only [expect, mul_neg, Finset.sum_neg_distrib]

theorem expect_mul (P : Law α) (f : α → ℝ) (r : ℝ) :
    P.expect (fun x => f x * r) = P.expect f * r := by
  simp only [expect, Finset.sum_mul, mul_assoc]

theorem mul_expect (P : Law α) (r : ℝ) (f : α → ℝ) :
    P.expect (fun x => r * f x) = r * P.expect f := by
  simp only [expect, Finset.mul_sum, mul_left_comm r]

theorem expect_sum (P : Law α) {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    P.expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_swap (P : Law α) (Q : Law β) (f : α → β → ℝ) :
    P.expect (fun x => Q.expect (f x)) = Q.expect (fun y => P.expect (fun x => f x y)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact mul_left_comm _ _ _

theorem expect_prod (P : Law α) (Q : Law β) (f : α × β → ℝ) :
    (P.prod Q).expect f = P.expect (fun x => Q.expect (fun y => f (x,y))) := by
  change (∑ i : P.ι × Q.ι, (P.mass i.1 * Q.mass i.2) * f (P.out i.1, Q.out i.2)) = _
  simp only [Fintype.sum_prod_type, expect, Finset.mul_sum, mul_assoc]

theorem expect_map (P : Law α) (u : α → β) (f : β → ℝ) :
    (P.map u).expect f = P.expect (fun x => f (u x)) := by
  rfl

theorem expect_congr (P : Law α) {f g : α → ℝ} (h : ∀ x ∈ P.support, f x = g x) :
    P.expect f = P.expect g := by
  unfold expect
  exact Finset.sum_congr rfl fun i _ => congrArg (P.mass i * ·) (h (P.out i) ⟨i, rfl⟩)

theorem expect_mono (P : Law α) {f g : α → ℝ} (h : ∀ x ∈ P.support, f x ≤ g x) :
    P.expect f ≤ P.expect g := by
  unfold expect
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h (P.out i) ⟨i, rfl⟩) (P.nonneg i)

theorem expect_le (P : Law α) {f : α → ℝ} {r : ℝ} (h : ∀ x ∈ P.support, f x ≤ r) :
    P.expect f ≤ r := by
  exact (P.expect_mono (g := fun _ => r) h).trans_eq (P.expect_const r)

theorem le_expect (P : Law α) {f : α → ℝ} {r : ℝ} (h : ∀ x ∈ P.support, r ≤ f x) :
    r ≤ P.expect f := by
  exact (P.expect_const r).symm.trans_le (P.expect_mono (f := fun _ => r) h)

theorem expect_nonneg (P : Law α) {f : α → ℝ} (h : ∀ x ∈ P.support, 0 ≤ f x) :
    0 ≤ P.expect f := by
  exact P.le_expect h

theorem abs_expect_le (P : Law α) (f : α → ℝ) :
    |P.expect f| ≤ P.expect (fun x => |f x|) := by
  unfold expect
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (P.nonneg i)]

theorem abs_expect_le_of_bound (P : Law α) {f : α → ℝ} {r : ℝ}
    (h : ∀ x ∈ P.support, |f x| ≤ r) : |P.expect f| ≤ r := by
  exact (P.abs_expect_le f).trans (P.expect_le h)

theorem cauchy (P : Law α) (f g : α → ℝ) :
    (P.expect (fun x => f x * g x))^2 ≤
      P.expect (fun x => (f x)^2) * P.expect (fun x => (g x)^2) := by
  unfold expect
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _))
    (fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _))
    (fun i _ => by dsimp; exact le_of_eq (by ring))

theorem sq_expect_le (P : Law α) (f : α → ℝ) :
    (P.expect f)^2 ≤ P.expect (fun x => (f x)^2) := by
  simpa only [mul_one, one_pow, expect_one] using P.cauchy f (fun _ => 1)

theorem support_nonempty (P : Law α) : P.support.Nonempty := by
  by_contra he
  have h : P.expect (fun _ => 1) ≤ 0 := P.expect_le fun x hx => (he ⟨x,hx⟩).elim
  rw [P.expect_one] at h
  exact one_pos.not_ge h

theorem exists_expect_le (P : Law α) (f : α → ℝ) :
    ∃ x ∈ P.support, P.expect f ≤ f x := by
  obtain ⟨_, i, rfl⟩ := P.support_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => f (P.out k))
    ⟨i, Finset.mem_univ _⟩
  refine ⟨P.out j, ⟨j, rfl⟩, P.expect_le ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hj k (Finset.mem_univ _)

theorem exists_le_expect (P : Law α) (f : α → ℝ) :
    ∃ x ∈ P.support, f x ≤ P.expect f := by
  obtain ⟨x,hx,h⟩ := P.exists_expect_le (fun x => -f x)
  rw [expect_neg, neg_le_neg_iff] at h
  exact ⟨x,hx,h⟩

theorem mem_support_map (P : Law α) (u : α → β) (y : β) :
    y ∈ (P.map u).support ↔ ∃ x ∈ P.support, u x = y := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨P.out i, ⟨i,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i,rfl⟩, rfl⟩
    exact ⟨i,rfl⟩

theorem mem_support_prod (P : Law α) (Q : Law β) (z : α × β) :
    z ∈ (P.prod Q).support ↔ z.1 ∈ P.support ∧ z.2 ∈ Q.support := by
  rcases z with ⟨x,y⟩
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    exact ⟨⟨i,congrArg Prod.fst h⟩,⟨j,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨i,h⟩,⟨j,k⟩⟩
    exact ⟨(i,j), Prod.ext h k⟩

theorem expect_uniform (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    (uniform s hs).expect f = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
  change (∑ i : s, (s.card : ℝ)⁻¹ * f i) = _
  rw [← Finset.mul_sum, Finset.sum_coe_sort]

theorem mem_support_uniform (s : Finset α) (hs : s.Nonempty) (x : α) :
    x ∈ (uniform s hs).support ↔ x ∈ s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact i.property
  · exact fun h => ⟨⟨x,h⟩,rfl⟩

theorem expect_pure (x : α) (f : α → ℝ) : (pure x).expect f = f x := by
  change (∑ _ : Unit, (1 : ℝ) * f x) = _
  simp

theorem mem_support_pure (x y : α) : y ∈ (pure x).support ↔ y = x := by
  constructor
  · rintro ⟨i,rfl⟩
    rfl
  · rintro rfl
    exact ⟨(),rfl⟩

theorem Close.refl (P : Law α) : P.Close P 0 := by
  intro f _
  simp

theorem Close.symm {P Q : Law α} {ε : ℝ} (h : P.Close Q ε) : Q.Close P ε := by
  intro f hf
  rw [abs_sub_comm]
  exact h f hf

theorem Close.trans {P Q R : Law α} {ε δ : ℝ} (h : P.Close Q ε) (h' : Q.Close R δ) :
    P.Close R (ε+δ) := by
  intro f hf
  exact (abs_sub_le _ (Q.expect f) _).trans (add_le_add (h f hf) (h' f hf))

theorem Close.mono {P Q : Law α} {ε δ : ℝ} (h : P.Close Q ε) (hle : ε ≤ δ) :
    P.Close Q δ := by
  exact fun f hf => (h f hf).trans hle

theorem Close.map {P Q : Law α} {ε : ℝ} (h : P.Close Q ε) (u : α → β) :
    (P.map u).Close (Q.map u) ε := by
  exact fun f hf => h (fun x => f (u x)) (fun x => hf _)

theorem Close.prod {P Q : Law α} {R S : Law β} {ε δ : ℝ}
    (h : P.Close Q ε) (h' : R.Close S δ) :
    (P.prod R).Close (Q.prod S) (ε+δ) := by
  intro f hf
  rw [expect_prod, expect_prod]
  refine (abs_sub_le _ (Q.expect (fun x => R.expect (fun y => f (x,y)))) _).trans
    (add_le_add (h _ fun x => R.abs_expect_le_of_bound (fun y _ => hf _)) ?_)
  rw [← expect_sub]
  exact Q.abs_expect_le_of_bound fun x _ => h' (fun y => f (x,y)) (fun y => hf _)

theorem expect_ofMass [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x = 1) (f : α → ℝ) :
    (ofMass w hw ht).expect f = ∑ x, w x * f x := by
  change (∑ x : {a : α // w a ≠ 0}, w x * f x) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => w x ≠ 0) (fun x => w x * f x)]
  have hz : ∑ x : {a : α // ¬ w a ≠ 0}, w x * f x = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [not_not.mp x.property, zero_mul]
  rw [hz, add_zero]

theorem mem_support_ofMass [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x = 1) (x : α) :
    x ∈ (ofMass w hw ht).support ↔ w x ≠ 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact i.property
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩

section Weights
variable [DecidableEq α]

theorem weight_nonneg (P : Law α) (x : α) : 0 ≤ P.weight x := by
  apply P.expect_nonneg
  intro y _
  split <;> simp

theorem mem_support_of_weight_ne_zero (P : Law α) {x : α} (h : P.weight x ≠ 0) :
    x ∈ P.support := by
  by_contra hn
  apply h
  unfold weight
  refine (P.expect_congr (g := fun _ => 0) ?_).trans P.expect_zero
  intro a ha
  rw [ite_eq_right (show a ≠ x from fun e => hn (e ▸ ha))]

theorem weight_uniform (s : Finset α) (hs : s.Nonempty) (x : α) :
    (uniform s hs).weight x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  rw [weight, expect_uniform]
  simp

theorem expect_eq_weight_sum [Fintype α] (P : Law α) (f : α → ℝ) :
    P.expect f = ∑ x, P.weight x * f x := by
  unfold weight expect
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x i =>
    P.mass i * (if P.out i = x then 1 else 0) * f x)]
  simp

theorem total_weight [Fintype α] (P : Law α) : ∑ x, P.weight x = 1 := by
  simpa only [mul_one, expect_one] using (P.expect_eq_weight_sum (fun _ => 1)).symm

theorem sum_eq_weight_sum_complex [Fintype α] (P : Law α) (f : α → ℂ) :
    (∑ i, (P.mass i : ℂ) * f (P.out i)) = ∑ x, (P.weight x : ℂ) * f x := by
  unfold weight expect
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  simp [apply_ite]

theorem weight_ofMass [Fintype α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x = 1) (x : α) : (ofMass w hw ht).weight x = w x := by
  rw [weight, expect_ofMass]
  simp

theorem Close_of_sum_abs_le [Fintype α] {P Q : Law α} {ε : ℝ}
    (h : ∑ x, |P.weight x - Q.weight x| ≤ ε) : P.Close Q ε := by
  intro f hf
  rw [expect_eq_weight_sum, expect_eq_weight_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum ?_) h)
  intro x _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

end Weights

section Shifts
variable [AddCommGroup α]

theorem expect_shift (P : Law α) (t : α) (f : α → ℝ) :
    (P.shift t).expect f = P.expect (fun x => f (x+t)) := by
  exact P.expect_map (fun x => x+t) f

theorem expect_conv (P Q : Law α) (f : α → ℝ) :
    (P.conv Q).expect f = P.expect (fun x => Q.expect (fun y => f (x+y))) := by
  rw [conv, expect_map, expect_prod]

theorem mem_support_shift (P : Law α) (t x : α) : x ∈ (P.shift t).support ↔ x-t ∈ P.support := by
  rw [shift, mem_support_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · exact fun h => ⟨x-t, h, sub_add_cancel _ _⟩

theorem mem_support_conv (P Q : Law α) (x : α) :
    x ∈ (P.conv Q).support ↔ ∃ y ∈ P.support, ∃ z ∈ Q.support, y+z=x := by
  rw [conv, mem_support_map]
  constructor
  · rintro ⟨⟨y,z⟩, h, he⟩
    exact ⟨y, (P.mem_support_prod Q _).mp h |>.1, z, (P.mem_support_prod Q _).mp h |>.2, he⟩
  · rintro ⟨y, hy, z, hz, he⟩
    exact ⟨(y,z), (P.mem_support_prod Q _).mpr ⟨hy,hz⟩, he⟩

theorem weight_shift [DecidableEq α] (P : Law α) (t x : α) :
    (P.map (fun y => y+t)).weight x = P.weight (x-t) := by
  rw [weight, expect_map, weight]
  refine P.expect_congr fun y _ => ?_
  simp only [eq_sub_iff_add_eq]

theorem weight_conv [Fintype α] [DecidableEq α] (P Q : Law α) (x : α) :
    (P.conv Q).weight x = ∑ y, P.weight y * Q.weight (x-y) := by
  rw [weight, expect_conv, P.expect_eq_weight_sum]
  refine Finset.sum_congr rfl fun y _ => congrArg (P.weight y * ·) ?_
  unfold weight
  exact Q.expect_congr fun z _ =>
    if_congr (by rw [eq_sub_iff_add_eq, add_comm z y]) rfl rfl

theorem weight_add [Fintype α] [DecidableEq α] (P Q : Law α) (x : α) :
    ((P.prod Q).map (fun z => z.1+z.2)).weight x = ∑ y, P.weight y * Q.weight (x-y) := by
  exact P.weight_conv Q x

theorem Close.shift {P Q : Law α} {ε : ℝ} (h : P.Close Q ε) (t : α) :
    (P.shift t).Close (Q.shift t) ε := by
  exact h.map (fun x => x+t)

theorem Close.conv_left {P Q : Law α} {ε : ℝ} (h : P.Close Q ε) (R : Law α) :
    (R.conv P).Close (R.conv Q) ε := by
  simpa only [zero_add, conv] using ((Close.refl R).prod h).map (fun p => p.1+p.2)

theorem Close.conv_right {P Q : Law α} {ε : ℝ} (h : P.Close Q ε) (R : Law α) :
    (P.conv R).Close (Q.conv R) ε := by
  simpa only [add_zero, conv] using (h.prod (Close.refl R)).map (fun p => p.1+p.2)

end Shifts

private lemma interval_cast (N : ℕ) (f : ℤ → ℝ) :
    (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), f x) = ∑ n ∈ Finset.Icc 1 N, f n := by
  refine Finset.sum_bij' (fun x _ => x.toNat) (fun n _ => (n : ℤ))
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Icc] at * <;>
    first | omega | (congr 1; omega)

private lemma interval_move (N : ℕ) (hN : 1 ≤ N) (f : ℤ → ℝ)
    (hf : ∀ n, |f n| ≤ 1) (k : ℕ) :
    |(∑ x ∈ Finset.Icc 1 N, f ((x:ℤ)+k)) - ∑ x ∈ Finset.Icc 1 N, f x| ≤ 2*(k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (∑ x ∈ Finset.Icc 1 N, f ((x:ℤ)+(k+1:ℕ))) -
        (∑ x ∈ Finset.Icc 1 N, f ((x:ℤ)+k)) =
        f (((N+1:ℕ):ℤ)+k) - f (((1:ℕ):ℤ)+k) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_Icc_sub hN (fun n => f ((n:ℤ)+k))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (x:ℤ)+(k+1:ℕ) = ((x+1:ℕ):ℤ)+k by omega]
    refine (abs_sub_le _ (∑ x ∈ Finset.Icc 1 N, f ((x:ℤ)+k)) _).trans ?_
    rw [he, Nat.cast_succ (R := ℝ) k]
    have h := (abs_sub _ _).trans (add_le_add (hf (((N+1:ℕ):ℤ)+k)) (hf (((1:ℕ):ℤ)+k)))
    linarith only [h, ih]

theorem uniform_Icc_shift (N : ℕ) (hs : (Finset.Icc (1:ℤ) (N:ℤ)).Nonempty) (v : ℤ) :
    ((uniform _ hs).shift v).Close (uniform _ hs) (2*|(v:ℝ)|/(N:ℝ)) := by
  intro f hf
  have hN : 1 ≤ N := by
    obtain ⟨x, hx⟩ := hs
    rw [Finset.mem_Icc] at hx
    omega
  have hb :
      |(∑ n ∈ Finset.Icc 1 N, f ((n:ℤ)+v)) - ∑ n ∈ Finset.Icc 1 N, f n| ≤
        2 * |(v:ℝ)| := by
    rcases Int.eq_nat_or_neg v with ⟨k, rfl | rfl⟩
    · simpa using interval_move N hN f hf k
    · have h := interval_move N hN (fun x => f (x + -(k:ℤ))) (fun _ => hf _) k
      rw [abs_sub_comm]
      simpa using h
  rw [expect_shift, expect_uniform, expect_uniform, interval_cast, interval_cast,
    Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def iid (ι : Type) [Fintype ι] [DecidableEq ι] (P : Law α) : Law (ι → α) := by
  refine ⟨ι → P.ι, fun x => ∏ i, P.mass (x i), ?_, ?_, fun x i => P.out (x i)⟩
  · exact fun x => Finset.prod_nonneg fun i _ => P.nonneg _
  · rw [← Fintype.prod_sum (fun _ : ι => P.mass)]
    simp [P.total]

theorem mem_support_iid (ι : Type) [Fintype ι] [DecidableEq ι] (P : Law α) (x : ι → α) :
    x ∈ (iid ι P).support ↔ ∀ i, x i ∈ P.support := by
  constructor
  · rintro ⟨s,rfl⟩ i
    exact ⟨s i,rfl⟩
  · intro h
    choose s hs using h
    exact ⟨s,funext hs⟩

theorem expect_update {ι : Type} [Fintype ι] [DecidableEq ι] (P : Law α) (j : ι)
    (f : (ι → α) → ℝ) : (iid ι P).expect f =
      (iid ι P).expect (fun x => P.expect (fun a => f (Function.update x j a))) := by
  let sw : ((ι → P.ι) × P.ι) → ((ι → P.ι) × P.ι) :=
    fun z => (Function.update z.1 j z.2, z.1 j)
  have hi : Function.Involutive sw := by
    rintro ⟨x,a⟩
    simp [sw, Function.update_idem, Function.update_eq_self]
  have hprod (x : ι → P.ι) (a : P.ι) :
      (∏ i, P.mass (x i)) * P.mass a =
        (∏ i, P.mass (Function.update x j a i)) * P.mass (x j) := by
    rw [← Finset.mul_prod_erase _ (fun i => P.mass (x i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => P.mass (Function.update x j a i)) (Finset.mem_univ j),
      Function.update_self, mul_right_comm, mul_right_comm (P.mass a)]
    have hm : (∏ i ∈ Finset.univ.erase j, P.mass (Function.update x j a i)) =
        ∏ i ∈ Finset.univ.erase j, P.mass (x i) := by
      exact Finset.prod_congr rfl fun i h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]
    rw [hm, mul_comm (P.mass a)]
  have ho (x : ι → P.ι) (a : P.ι) :
      (fun i => P.out (Function.update x j a i)) =
        Function.update (fun i => P.out (x i)) j (P.out a) := by
    funext i
    by_cases e : i = j
    · subst i
      simp
    · simp [Function.update_of_ne e]
  let R := (iid ι P).prod P
  have he : R.expect (fun z => f (Function.update z.1 j z.2)) =
      R.expect (fun z => f z.1) := by
    unfold expect
    refine Fintype.sum_equiv (Function.Involutive.toPerm sw hi) _ _ ?_
    rintro ⟨x,a⟩
    change ((∏ i, P.mass (x i)) * P.mass a) *
        f (Function.update (fun i => P.out (x i)) j (P.out a)) =
      ((∏ i, P.mass (Function.update x j a i)) * P.mass (x j)) *
        f (fun i => P.out (Function.update x j a i))
    rw [hprod, ho]
  unfold R at he
  rw [expect_prod, expect_prod] at he
  simpa only [expect_const] using he.symm

end Law

end Triple
