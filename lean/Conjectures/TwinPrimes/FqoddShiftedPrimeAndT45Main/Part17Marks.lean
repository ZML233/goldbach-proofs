import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part16SecondType
import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part14Chamber
import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part15Inversion
-- SPDX-License-Identifier: Apache-2.0

-- Marks
namespace ShiftFactor.Products
open Polynomial Finset Filter ExtractAux Vaughan UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k z : ℕ} {c κ : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

def large (κ : ℝ) (n : ℕ) (F : K[X]) :=
  ∀ P : K[X], P.Monic → Irreducible P → P ∣ F → κ*(n:ℝ) < (P.natDegree:ℝ)

def goal (κ : ℝ) (n k : ℕ) (F : K[X]) :=
  Squarefree F ∧ (normalizedFactors F).card = k ∧ large κ n F

def layer (K : Type) [Field K] [Fintype K] [DecidableEq K] (κ : ℝ) (n k : ℕ) :=
  (monics K n).filter (goal κ n k)

def short (n : ℕ) (P : K[X]) := primeP P ∧ 4*P.natDegree ≤ n

def marks (n : ℕ) (F : K[X]) := (divs F).filter (short n)

lemma mem_marks (hF : F ≠ 0) : P ∈ marks n F ↔ short n P ∧ P ∣ F := by
  rw [marks,mem_filter,mem_divs hF]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1.1,h.2⟩,h.1⟩⟩

omit [Fintype K] [DecidableEq K] in
lemma all_long (s : Multiset (K[X])) (h : ∀ P ∈ s, n < 4*P.natDegree) :
    s.card*(n+1) ≤ 4*(s.map natDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons P s ih =>
    have hp := h P (Multiset.mem_cons_self ..)
    have hs := ih (fun _ hx => h _ (Multiset.mem_cons_of_mem hx))
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons,add_mul,one_mul]
    omega

lemma many_factors (hf : F ∈ monics K n) (hk : 4 ≤ (normalizedFactors F).card) :
    0 < (marks n F).card := by
  obtain ⟨hm,hd⟩ := mem_monics.mp hf
  by_contra! hs
  have hh : ∀ P ∈ normalizedFactors F, n < 4*P.natDegree := by
    intro P hp
    obtain ⟨hi,hM,hP⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hp
    exact lt_of_not_ge fun h => hs.not_gt (card_pos.mpr ⟨P,
      (mem_marks hm.ne_zero).mpr ⟨⟨⟨hM,hi⟩,h⟩,hP⟩⟩)
  have he := (Nat.mul_le_mul_right (n+1) hk).trans (all_long _ hh)
  rw [sum_natDegree_normalizedFactors,hd] at he
  omega

end
end ShiftFactor.Products

-- MarkSplit
namespace ShiftFactor.Products
open Polynomial Finset Filter ExtractAux Vaughan UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k z : ℕ} {c κ : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma count_step (hp : short n P) (hb : B.Monic) (hn : ¬P ∣ B) :
    (marks n (P*B)).card = (marks n B).card+1 := by
  have he : marks n (P*B) = insert P (marks n B) := by
    ext D
    rw [mem_marks (mul_ne_zero hp.1.2.ne_zero hb.ne_zero),mem_insert,mem_marks hb.ne_zero]
    constructor
    · rintro ⟨hD,hd⟩
      rcases hD.1.2.prime.dvd_or_dvd hd with h|h
      · exact Or.inl (eq_of_prime_dvd hD.1.1 hp.1.1 hp.1.2 hD.1.2.not_isUnit h)
      exact Or.inr ⟨hD,h⟩
    rintro (rfl|⟨he,hd⟩)
    · exact ⟨hp,dvd_mul_right ..⟩
    exact ⟨he,dvd_mul_of_dvd_right hd _⟩
  rw [he,card_insert_of_notMem (by rw [mem_marks hb.ne_zero];exact fun h => hn h.2)]

omit [Fintype K] [DecidableEq K] in
lemma large_step (hp : primeP P) :
    large κ n (P*B) ↔ κ*(n:ℝ) < P.natDegree ∧ large κ n B := by
  constructor
  · exact fun h => ⟨h P hp.1 hp.2 (dvd_mul_right ..),
      fun D hm hi hd => h D hm hi (dvd_mul_of_dvd_right hd _)⟩
  rintro ⟨h1,h2⟩ D hm hi hd
  rcases hi.prime.dvd_or_dvd hd with h|h
  · rw [eq_of_prime_dvd hm hp.1 hp.2 hi.not_isUnit h]
    exact h1
  exact h2 D hm hi h

omit [Fintype K] in
lemma goal_step (hp : primeP P) (hb : B.Monic) :
    goal κ n (k+1) (P*B) ↔ ¬P ∣ B ∧ κ*(n:ℝ) < P.natDegree ∧ goal κ n k B := by
  have h : (normalizedFactors P).card = 1 := by rw [normalizedFactors_irreducible hp.2];simp
  have hc : Squarefree (P*B) ↔ ¬P ∣ B ∧ Squarefree B := by
    rw [squarefree_mul_iff,hp.2.isRelPrime_iff_not_dvd,and_iff_right hp.2.squarefree]
  rw [goal,hc,normalizedFactors_mul hp.2.ne_zero hb.ne_zero,Multiset.card_add,h,large_step hp,goal, add_comm 1,Nat.add_right_cancel_iff]
  tauto

def first (κ : ℝ) (n : ℕ) (P : K[X]) : ℝ :=
  if short n P ∧ κ*(n:ℝ) < P.natDegree then 1 else 0

def rest (κ : ℝ) (n k : ℕ) (B : K[X]) : ℝ :=
  if goal κ n k B then (((marks n B).card:ℝ)+1)⁻¹ else 0

omit [Fintype K] [DecidableEq K] in
lemma first_le (κ : ℝ) (n : ℕ) (P : K[X]) : |first κ n P| ≤ 1 := by
  unfold first
  split <;> norm_num

lemma rest_le (κ : ℝ) (n k : ℕ) (B : K[X]) : |rest κ n k B| ≤ 1 := by
  unfold rest
  split
  · rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  norm_num

end
end ShiftFactor.Products

-- Reweight
namespace ShiftFactor.Products
open Polynomial Finset Filter ExtractAux Vaughan UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k z : ℕ} {c κ : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

def share (κ : ℝ) (n k : ℕ) (φ : K[X] → ℝ) (F D : K[X]) :=
  if short n D ∧ goal κ n k F then ((marks n F).card:ℝ)⁻¹ * φ F else 0

lemma shares (hk : 4 ≤ k) (hF : F ∈ monics K n) (κ : ℝ) (φ : K[X] → ℝ) :
    (∑ P ∈ divs F, share κ n k φ F P) = if goal κ n k F then φ F else 0 := by
  by_cases h : goal κ n k F
  · have hn : 0 < ((marks n F).card:ℝ) :=
      Nat.cast_pos.mpr (many_factors hF (hk.trans h.2.1.ge))
    simp only [share,h,and_true,ite_true]
    rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc]
    exact (congrArg (· * φ F) (mul_inv_cancel₀ hn.ne')).trans (one_mul _)
  simp [share,h]

lemma paired (hb : B.Monic) (κ : ℝ) (n k : ℕ) (φ : K[X] → ℝ) (P : K[X]) :
    share κ n (k+1) φ (P*B) P =
      if P ∣ B then 0 else first κ n P * rest κ n k B * φ (P*B) := by
  by_cases hp : short n P
  · by_cases hd : P ∣ B
    · simp only [share,hp,goal_step hp.1 hb,hd,not_true_eq_false,false_and,and_false,
        ite_false,ite_true]
    rw [share,first,rest,goal_step hp.1 hb,count_step hp hb hd,Nat.cast_succ]
    by_cases hl : κ*(n:ℝ) < P.natDegree <;> by_cases hg : goal κ n k B <;>
      simp [hp,hd,hl,hg]
  simp [share,first,hp]

def contribution (κ : ℝ) (n k a : ℕ) (φ : K[X] → ℝ) :=
  ∑ P ∈ monics K a, ∑ B ∈ monics K (n-a),
    if P ∣ B then 0 else first κ n P * rest κ n k B * φ (P*B)

theorem split_layer (κ : ℝ) (n : ℕ) (hk : 4 ≤ k+1) (φ : K[X] → ℝ) :
    (∑ F ∈ layer K κ n (k+1), φ F) =
      ∑ a ∈ range (n+1), contribution κ n k a φ := by
  rw [layer,sum_filter]
  trans ∑ F ∈ monics K n, ∑ P ∈ divs F, share κ n (k+1) φ F P
  · exact sum_congr rfl fun _ hF => (shares hk hF κ φ).symm
  rw [divisor_shell]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ hB =>
    paired (mem_monics.mp hB).1 _ _ _ _ _

end
end ShiftFactor.Products

-- Overlap
namespace ShiftFactor.Products
open Polynomial Finset Filter ExtractAux Vaughan UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k z : ℕ} {c κ : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma repeated (κ : ℝ) (n k : ℕ) (ha : a ≤ j) (hu : ∀ F, |φ F| ≤ 1) :
    |∑ P ∈ monics K a, ∑ B ∈ monics K j with P ∣ B,
      first κ n P * rest κ n k B * φ (P*B)| ≤ (Fintype.card K:ℝ)^j := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _P ∈ monics K a, (Fintype.card K:ℝ)^(j-a) := by
      refine sum_le_sum fun P hP => (abs_sum_le_sum_abs _ _).trans ?_
      obtain ⟨hm,hd⟩ := mem_monics.mp hP
      have hh := count_multiple hm (hd.le.trans ha)
      rw [hd] at hh
      rw [←Nat.cast_pow,←hh]
      refine le_trans (sum_le_sum ?_) (le_of_eq (by simp : (∑ _ ∈ (monics K j).filter (P ∣ ·),
        (1:ℝ)) = _))
      intro B _
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (hu _)).trans
        ((mul_le_of_le_one_left (abs_nonneg _) (first_le ..)).trans (rest_le ..))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,monics_card,Nat.cast_pow,←pow_add,Nat.add_sub_of_le ha]

lemma unrestricted (κ : ℝ) (n k a : ℕ) (φ : K[X] → ℝ) :
    contribution κ n k a φ = pair a (n-a) (first κ n) (rest κ n k) φ -
      ∑ P ∈ monics K a, ∑ B ∈ monics K (n-a) with P ∣ B,
        first κ n P * rest κ n k B * φ (P*B) := by
  rw [contribution,pair,←sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_filter,←sum_sub_distrib]
  refine sum_congr rfl fun B _ => ?_
  split <;> simp

lemma weighted_pair (U : Finset (K[X])) (α β φ : K[X] → ℝ) (a j : ℕ) (hU : PrimeSet U) :
    pair a j α β (sift U φ) = ∑ M ∈ hard U a, ∑ F ∈ hard U j, α M * β F * φ (M*F) := by
  rw [←sift_pair,pair,pair]
  refine sum_congr rfl fun M _ => sum_congr rfl fun F _ => ?_
  by_cases hM : Rough U M <;> by_cases hF : Rough U F <;>
    simp [sift,rough_mul hU,hM,hF]

end
end ShiftFactor.Products

-- RowSquare
namespace ShiftFactor
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {X Y : Type*} {S : Finset X} {T : Finset Y}
  {L : X → Y → ℝ} {α : X → ℝ} {β : Y → ℝ} {B : ℝ}

lemma square_id (S : Finset X) (T : Finset Y) (L : X → Y → ℝ) (α : X → ℝ) :
    (∑ y ∈ T, (∑ x ∈ S, α x*L x y)^2) =
      ∑ x ∈ S, α x*(∑ z ∈ S, ∑ y ∈ T, α z*L x y*L z y) := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  ring

lemma row_square (ha : ∀ x ∈ S, |α x| ≤ 1) (hb : ∀ y ∈ T, |β y| ≤ 1)
    (h : ∀ x ∈ S, |∑ z ∈ S, ∑ y ∈ T, α z*L x y*L z y| ≤ B) :
    |∑ x ∈ S, ∑ y ∈ T, α x * β y * L x y|^2 ≤ (T.card:ℝ)*((S.card:ℝ)*B) := by
  rw [sq_abs]
  have he : (∑ x ∈ S, ∑ y ∈ T, α x * β y * L x y) =
      ∑ y ∈ T, β y*(∑ x ∈ S, α x*L x y) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul ?_ ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  · calc
      _ ≤ ∑ _y ∈ T, (1:ℝ) := by
        refine sum_le_sum fun y hy => ?_
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hb y hy) 2
      _ = _ := by simp
  rw [square_id,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun x hx => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha x hx)).trans (h x hx)

end
end ShiftFactor

-- RowPrice
namespace ShiftFactor
open Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q a n j : ℕ} {r : Regime p q} {X Y Z : ℝ}

lemma per_degree (hq : 0 < q) (hn : 0<n) (he : a+j=n)
    (h : X^2 ≤ (q:ℝ)^j*((q:ℝ)^a*((q:ℝ)^n/((n:ℝ)+1)^5))) :
    X ≤ volume q n/((n:ℝ)+1) := by
  have hv := vol_pos hq hn
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  rw [←mul_assoc,mul_comm ((q:ℝ)^j),←pow_add,he,←mul_div_assoc,←sq,volume,div_div,
    div_pow]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),←pow_succ,
    show (5:ℕ)=3+2 by decide,pow_add ((n:ℝ)+1) 3 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((le_add_of_nonneg_right zero_le_one) : (n:ℝ) ≤ (n:ℝ)+1) 3) (by positivity)

end
end ShiftFactor

-- RoughCS
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

namespace Chamber
variable (t : Chamber r c n)
include t

lemma corr_row (h0 : shape 0 n 0 s h) (he : a+j=n) (ha : c*n ≤ (a:ℝ))
    (hl : 4*a ≤ n) (hA : A ∈ monics K a) (hu : ∀ M, |α M| ≤ 1) (lam : Bool) :
    |∑ M ∈ hard (obstacle (shift s h) (r.zone n)) a,
      ∑ F ∈ hard (obstacle (shift s h) (r.zone n)) j,
        α M * r.hitSign n lam s h (A*F) * r.hitSign n lam s h (M*F)| ≤
      (Fintype.card K:ℝ)^n/((n:ℝ)+1)^5 := by
  let U := obstacle (shift s h) (r.zone n)
  let L := r.hitSign n lam s h
  let γ := fun F => L (A*F)
  have hγ : ∀ F, |γ F| ≤ 1 := fun _ => hit_le ..
  have hs {f : K[X] → ℝ} := t.clear (α:=f) h0.shift_degree.1 h0.shift_degree.2
  have h1 := t.reach_gap
  obtain ⟨hm,hd⟩ := mem_monics.mp hA
  rw [←sift_pair]
  exact t.control a j s h (sift U α) (sift U γ)
    ⟨h0,ha,t.min_size (by omega),he,by omega,sift_small hu _,sift_small hγ _,
      hs (sift_screen r n (shift s h) _),hs (sift_screen r n (shift s h) _),
      .inr (t.shifted _ _ _ _ h0 hm (by omega) (by omega) lam)⟩ lam

lemma unbalanced (h0 : shape 0 n 0 s h) (he : a+j=n) (ha : c*n ≤ (a:ℝ))
    (hl : 4*a ≤ n) (hu : ∀ M, |α M| ≤ 1) (hv : ∀ F, |β F| ≤ 1) (lam : Bool) :
    |∑ M ∈ hard (obstacle (shift s h) (r.zone n)) a,
      ∑ F ∈ hard (obstacle (shift s h) (r.zone n)) j, α M * β F * r.hitSign n lam s h (M*F)| ≤
      volume (Fintype.card K) n/((n:ℝ)+1) := by
  let U := obstacle (shift s h) (r.zone n)
  have hc (d : ℕ) : ((hard U d).card:ℝ) ≤ (Fintype.card K:ℝ)^d := by
    exact_mod_cast (card_filter_le (monics K d) (Rough U)).trans_eq (monics_card K d)
  refine per_degree Fintype.card_pos t.pos he ?_
  have hh := row_square (L:=fun M F => r.hitSign n lam s h (M*F))
    (S:=hard U a) (T:=hard U j) (fun M _ => hu M) (fun F _ => hv F)
    (fun _ hx => t.corr_row h0 he ha hl (mem_filter.mp hx).1 hu lam)
  exact hh.trans (mul_le_mul (hc j)
    (mul_le_mul_of_nonneg_right (hc a) (by positivity)) (by positivity) (by positivity))

end Chamber

end
end ShiftFactor

-- RoughBand
namespace ShiftFactor.Products
open Polynomial Finset Filter ExtractAux Vaughan UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k z : ℕ} {c κ : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma inactive (h : ¬(κ*(n:ℝ)<a ∧ 4*a ≤ n)) (k : ℕ) (φ : K[X] → ℝ) :
    contribution κ n k a φ = 0 := by
  refine sum_eq_zero fun P hP => ?_
  have hh : first κ n P = 0 := by
    refine ite_eq_right ?_
    intro he
    exact h (by rw [←(mem_monics.mp hP).2];exact ⟨he.2,he.1.2⟩)
  simp [hh]

lemma band (t : Chamber r c n) (h0 : shape 0 n 0 s h) (hc : c ≤ κ)
    (hz : (r.zone n:ℝ) ≤ κ*(n:ℝ)) (a k : ℕ) (lam : Bool) :
    |contribution κ n k a (weighted r n s h lam)| ≤
      volume (Fintype.card K) n/((n:ℝ)+1) + (Fintype.card K:ℝ)^n/(Fintype.card K:ℝ)^r.zone n := by
  by_cases hp : κ*(n:ℝ)<a ∧ 4*a ≤ n
  · have ha : c*(n:ℝ) ≤ a :=
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans hp.1.le
    have he : a+(n-a)=n := by omega
    rw [unrestricted]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [weighted,weighted_pair _ _ _ _ _ _ (obstacle_set _ _)]
      exact t.unbalanced h0 he ha hp.2 (first_le κ n) (rest_le κ n k) lam
    refine (repeated κ n k (by omega) (weighted_small r n s h lam)).trans ?_
    have hx : r.zone n ≤ a := by exact_mod_cast hz.trans hp.1.le
    rw [le_div_iff₀ (by positivity),←pow_add]
    exact pow_le_pow_right₀ r.rq1 (by omega)
  rw [inactive hp,abs_zero]
  exact add_nonneg (div_nonneg (vol_pos Fintype.card_pos t.pos).le (by positivity)) (by positivity)

theorem sift_layer (t : Chamber r c n) (h0 : shape 0 n 0 s h) (hc : c ≤ κ)
    (hz : (r.zone n:ℝ) ≤ κ*(n:ℝ)) (hk : 4 ≤ k+1) (lam : Bool) :
    |∑ F ∈ layer K κ n (k+1), weighted r n s h lam F| ≤ 2*volume (Fintype.card K) n := by
  rw [split_layer κ n hk]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ =>
    band t h0 hc hz a k lam).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ,mul_add,mul_div_cancel₀ _ (by positivity),
    two_mul]
  exact add_le_add le_rfl t.sparse_volume

end
end ShiftFactor.Products

-- ProductBound
namespace ShiftFactor.Products
open Polynomial Finset Filter ExtractAux Vaughan UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k z : ℕ} {c κ : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma layer_in (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hz : (z:ℝ) ≤ κ*(n:ℝ)) (k : ℕ) : layer K κ n k ⊆ hard (smallPrimes K z) n := by
  intro F hf
  obtain ⟨hm,_,_,hl⟩ := mem_filter.mp hf
  refine mem_filter.mpr ⟨hm,?_⟩
  intro P hp hd
  obtain ⟨⟨hm,hi⟩,he⟩ := mem_smallPrimes.mp hp
  exact (hl P hm hi hd).not_ge ((Nat.cast_le.mpr he).trans hz)

theorem rough_bound (t : Chamber r c n) (h0 : shape 0 n 0 s h) (hc : c ≤ κ)
    (hz : (r.zone n:ℝ) ≤ κ*(n:ℝ)) (hk : 4 ≤ k+1) (lam : Bool) :
    |∑ F ∈ layer K κ n (k+1), raw lam s h F| ≤
      r.missing n + 3*volume (Fintype.card K) n := by
  refine (t.recover_signs h0 (layer_in K hz _) lam).trans ?_
  exact (add_le_add (sift_layer t h0 hc hz hk lam) le_rfl).trans_eq (by ring)

lemma zone_short {q : ℕ} (r : Regime p q) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, (r.zone n:ℝ) ≤ κ*(n:ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1/κ)
  filter_upwards [r.grows.eventually (eventually_ge_atTop b)] with n h
  have he : 1 ≤ κ*(b:ℝ) := by rw [mul_comm];exact ((div_lt_iff₀ hκ).mp hb).le
  have hf : b * r.zone n ≤ n := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (h.trans (Nat.le_self_pow (by decide : (6:ℕ) ≠ 0) _))).trans
      WideStage.zone_le
  refine le_trans (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (r.zone n)) he) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf) hκ.le

theorem aggregate_bound (t : Chamber r c n) (h0 : shape 0 n 0 s h) (hc : c ≤ κ)
    (hz : (r.zone n:ℝ) ≤ κ*(n:ℝ)) (lam : Bool) :
    |∑ F ∈ primeLayer K n, raw lam s h F| +
      (|∑ F ∈ layer K κ n 4, raw lam s h F| + |∑ F ∈ layer K κ n 5, raw lam s h F|) ≤
      3*r.missing n + (11+12*(r.order n:ℝ)^12)*volume (Fintype.card K) n := by
  exact (add_le_add (t.prime_bound h0 lam) (add_le_add
    (rough_bound t h0 hc hz (k:=3) (by decide) lam)
    (rough_bound t h0 hc hz (k:=4) (by decide) lam))).trans_eq (by ring)

end
end ShiftFactor.Products

-- Normalize
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

def speed (ε : ℝ) (n : ℕ) := (n:ℝ)^(-(1:ℝ)/2+ε)

lemma speed_pos (ε : ℝ) (hn : 0 < n) : 0 < speed ε n := by unfold speed;positivity

lemma speed_zero (hn : 0 < n) : speed 0 n = (Real.sqrt (n:ℝ))⁻¹ := by
  rw [speed,add_zero,neg_div,Real.rpow_neg (by positivity),Real.sqrt_eq_rpow]

variable {ε δ : ℝ}
structure Late (r : Regime p (Fintype.card K)) (c ε : ℝ) (n : ℕ) : Prop extends Chamber r c n where
  tiny : (r.order n:ℝ)^12 ≤ (n:ℝ)^(ε/2)
  eps : p.ε ≤ ε/2

namespace Late
variable (t : Late r c ε n)
include t

lemma absorb {b : ℕ} (hb : b ≤ 12) (hd : δ ≤ ε/2) :
    (r.order n:ℝ)^b*speed δ n ≤ speed ε n := by
  have hu : (1:ℝ) ≤ r.order n := by exact_mod_cast t.one
  have hn : (1:ℝ) ≤ n := by exact_mod_cast t.pos
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hu hb).trans t.tiny)
    (speed_pos δ t.pos).le).trans ?_
  rw [speed,speed,←Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

lemma normalize_vol :
    (r.order n:ℝ)^12*volume (Fintype.card K) n ≤
      2*((primeLayer K n).card:ℝ)*speed ε n := by
  have hn := t.pos
  have hh : (Fintype.card K:ℝ)^n/n ≤ 2*((primeLayer K n).card:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr t.prime_count
  rw [volume,←div_div,div_eq_mul_inv _ (Real.sqrt _),←speed_zero hn,mul_left_comm]
  exact mul_le_mul hh (t.absorb le_rfl (p.epos.le.trans t.eps))
    (mul_nonneg (by positivity) (speed_pos _ hn).le) (by positivity)

lemma norm_zone :
    (Fintype.card K:ℝ)^n / ((r.zone n:ℝ)+1) ≤
      (2*((primeLayer K n).card:ℝ))*(r.order n:ℝ)^6 := by
  rw [div_le_iff₀ (by positivity),mul_assoc,mul_comm ((r.order n:ℝ)^6)]
  exact t.prime_count.trans (mul_le_mul_of_nonneg_left t.zone_power (by positivity))

lemma normalize_missing :
    r.missing n ≤ 4*(p.unit:ℝ)^2*((primeLayer K n).card:ℝ)*speed ε n := by
  rw [Regime.missing,mul_div_assoc]
  have hs := speed_pos p.ε t.pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.norm_zone
    (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (sq_nonneg _) hs.le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (t.absorb (by decide : 6≤12) t.eps)
    (by positivity : 0 ≤ 4*(p.unit:ℝ)^2*((primeLayer K n).card:ℝ)))
  exact le_of_eq (by ring)

end Late

end
end ShiftFactor

-- Combined
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

open Products

def Plan.finalConstant (p : Plan) := 12*(p.unit:ℝ)^2+46

variable {ε κ : ℝ}

lemma Late.normalized (t : Late r c ε n) :
    3*r.missing n + (11+12*(r.order n:ℝ)^12)*volume (Fintype.card K) n ≤
      p.finalConstant*((primeLayer K n).card:ℝ)*speed ε n := by
  have hu : (1:ℝ) ≤ r.order n := by exact_mod_cast t.one
  have hx : 1 ≤ (r.order n:ℝ)^12 := one_le_pow₀ hu
  have h₁ := mul_le_mul_of_nonneg_right hx
    (vol_pos (Fintype.card_pos (α:=K)) t.pos).le
  unfold Plan.finalConstant
  linarith only [h₁,t.normalize_missing,t.normalize_vol]

lemma Regime.late (r : Regime p (Fintype.card K))
    (hc : 0<c) (hc' : 100*c ≤ 1) (he : p.ε ≤ ε/2) :
    ∀ᶠ n : ℕ in atTop, Late r c ε n := by
  filter_upwards [r.chamber hc hc',r.tiny_poly (lt_of_lt_of_le p.epos he) 12] with n ht hu
  exact ⟨ht,hu,he⟩

lemma Late.conclusion (t : Late r c ε n) (h0 : shape 0 n 0 s h) (hc : c ≤ κ)
    (hz : (r.zone n:ℝ) ≤ κ*(n:ℝ)) (lam : Bool) :
    |∑ F ∈ primeLayer K n, raw lam s h F| / ((primeLayer K n).card:ℝ) ≤
      p.finalConstant*speed ε n ∧
    (|∑ F ∈ layer K κ n 4, raw lam s h F| + |∑ F ∈ layer K κ n 5, raw lam s h F|) ≤
      p.finalConstant*((primeLayer K n).card:ℝ)*speed ε n := by
  have hp := (aggregate_bound t.toChamber h0 hc hz lam).trans t.normalized
  refine ⟨?_,(le_add_of_nonneg_left (abs_nonneg _)).trans hp⟩
  rw [div_le_iff₀ t.prime_positive,mul_right_comm]
  exact (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hp

end
end ShiftFactor

-- Endpoint
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

theorem shifted_primes_and_products
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (κ ε : ℝ) (lam : Bool)
    (_hK : 3 ≤ ringChar K) (hκ : 0 < κ) (he : 0 < ε) :
    ∃ C₀ > (0:ℝ), ∃ n₀ : ℕ, ∀ (n : ℕ) (s : K) (h : K[X]), n₀ ≤ n → s ≠ 0 →
      ((s=1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (s ≠ 1 ∧ h.natDegree ≤ n ∧ h.coeff n=1-s)) →
      (|∑ F ∈ primeLayer K n, raw lam s h F| / ((primeLayer K n).card:ℝ) ≤
        C₀*speed ε n ∧
      (|∑ F ∈ Products.layer K κ n 4, raw lam s h F| +
       |∑ F ∈ Products.layer K κ n 5, raw lam s h F|) ≤
        C₀*((primeLayer K n).card:ℝ)*speed ε n) := by
  obtain ⟨p,hp⟩ := Plan.exists_plan (half_pos he)
  obtain ⟨r⟩ := Regime.exists_regime p (q:=Fintype.card K) Fintype.one_lt_card
  let c := min κ (1/100)
  have hc : 0 < c := lt_min hκ (by norm_num)
  have hc' : 100*c ≤ 1 := by linarith only [show c ≤ 1/100 from min_le_right ..]
  obtain ⟨n₀,ht⟩ := eventually_atTop.mp ((r.late hc hc' hp).and (Products.zone_short r hκ))
  refine ⟨p.finalConstant,by unfold Plan.finalConstant;positivity,n₀,?_⟩
  intro n s h hn hs hh
  have h0 : shape 0 n 0 s h := ⟨by simp,by simp,hs,hh⟩
  exact (ht n hn).1.conclusion h0 (min_le_left ..) (ht n hn).2 lam

end
end ShiftFactor
