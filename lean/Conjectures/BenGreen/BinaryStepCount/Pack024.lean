import Conjectures.BenGreen.BinaryStepCount.Pack010
import Conjectures.BenGreen.BinaryStepCount.Pack019

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/TernarySymmetry.lean
section
open scoped BigOperators
namespace Green17

theorem common_path_completion_exists (m other : Sym3) :
    ∃ yz : Triple Sym3 × Triple Sym3,
      path3 (fun l y z => secondPath l y z) (m,m,other) yz.1 yz.2 ∧
      path3 (fun l y z => secondPath l y z) (other,m,m) yz.1 yz.2 := by
  obtain ⟨y,z,h,h'⟩ := third_path_symmetric_support m other
  exact ⟨(y,z),h,h'⟩

 
noncomputable def commonPathCompletion (a m b : Sym3) : Triple Sym3 × Triple Sym3 :=
  Classical.choose (common_path_completion_exists m (if a = m then b else a))

theorem commonPathCompletion_swap (a m b : Sym3) (hm : m = a ∨ m = b) :
    commonPathCompletion a m b = commonPathCompletion b m a := by
  rcases hm with rfl | rfl
  · by_cases h : b = m
    · subst b; rfl
    · simp [commonPathCompletion, h]
  · by_cases h : a = m
    · subst a; rfl
    · simp [commonPathCompletion, h]

theorem commonPathCompletion_spec (a m b : Sym3) (hm : m = a ∨ m = b) :
    path3 (fun l y z => secondPath l y z) (a,m,b)
      (commonPathCompletion a m b).1 (commonPathCompletion a m b).2 := by
  by_cases h : a = m
  · subst m
    simpa [commonPathCompletion] using
      (Classical.choose_spec (common_path_completion_exists a b)).1
  · have hb : m = b := hm.resolve_left (Ne.symm h)
    subst m
    simpa [commonPathCompletion, h] using
      (Classical.choose_spec (common_path_completion_exists b a)).2

 
noncomputable def symmetricPathAverage
    (f : Sym3 → Sym3 → Sym3 → (Triple Sym3 × Triple Sym3) → ℂ) : ℂ :=
  (∑ a : Sym3, ∑ b : Sym3,
    (f a a b (commonPathCompletion a a b) + f a b b (commonPathCompletion a b b))) / 18

 
theorem symmetricPathAverage_swap
    (f : Sym3 → Sym3 → Sym3 → (Triple Sym3 × Triple Sym3) → ℂ) :
    symmetricPathAverage (fun a m b yz => f b m a yz) = symmetricPathAverage f := by
  classical
  unfold symmetricPathAverage
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  rw [commonPathCompletion_swap b b a (Or.inl rfl),
    commonPathCompletion_swap b a a (Or.inr rfl), add_comm]

 
theorem finite_sublaw_positive_domination {A : Type*} (s : Finset A)
    (w v : A → ℝ) (h0w : ∀ a ∈ s, 0 ≤ w a)
    (h0v : ∀ a ∈ s, 0 ≤ v a) (hs : ∀ a ∈ s, 0 < v a → 0 < w a) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/2 ∧ ∀ a ∈ s, α * v a ≤ w a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1/2, by norm_num, le_rfl, by simp⟩
  | @insert j s hj ih =>
    have mem (a : A) (ha : a ∈ s) : a ∈ insert j s := Finset.mem_insert_of_mem ha
    obtain ⟨α,hα,hα1,hαw⟩ := ih (fun a ha => h0w a (mem a ha))
      (fun a ha => h0v a (mem a ha)) (fun a ha => hs a (mem a ha))
    have hj' : j ∈ insert j s := Finset.mem_insert_self _ _
    by_cases hp : 0 < v j
    · let β := min α (w j / v j)
      refine ⟨β, lt_min hα (div_pos (hs j hj' hp) hp),
        (min_le_left _ _).trans hα1, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · subst a
        exact (le_div_iff₀ hp).mp (min_le_right _ _)
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (h0v _ (mem a h))).trans (hαw _ h)
    · refine ⟨α,hα,hα1,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · subst a
        have hz : v j = 0 := le_antisymm (le_of_not_gt hp) (h0v j hj')
        rw [hz, mul_zero]
        exact h0w j hj'
      · exact hαw _ h

 
theorem finite_sublaw_mixture {A : Type*} (s : Finset A)
    (w v : A → ℝ) (h0w : ∀ a ∈ s, 0 ≤ w a)
    (h0v : ∀ a ∈ s, 0 ≤ v a) (hs : ∀ a ∈ s, 0 < v a → 0 < w a)
    (hw : ∑ a ∈ s, w a = 1) (hv : ∑ a ∈ s, v a = 1) :
    ∃ (α : ℝ) (u : A → ℝ), 0 < α ∧ α < 1 ∧ (∀ a ∈ s, 0 ≤ u a) ∧
      (∑ a ∈ s, u a) = 1 ∧ ∀ a ∈ s, w a = α * v a + (1-α) * u a := by
  obtain ⟨α,hα,hαhalf,hd⟩ := finite_sublaw_positive_domination s w v h0w h0v hs
  have hα1 : α < 1 := hαhalf.trans_lt (by norm_num)
  have hpos := sub_pos.mpr hα1
  let u : A → ℝ := fun a => (w a - α * v a) / (1-α)
  refine ⟨α,u,hα,hα1,(fun a ha => div_nonneg (sub_nonneg.mpr (hd a ha)) hpos.le),?_,?_⟩
  · dsimp [u]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hv, mul_one]
    exact mul_inv_cancel₀ hpos.ne'
  · intro a _
    dsimp [u]
    rw [mul_div_cancel₀ _ hpos.ne']
    ring

 
noncomputable def symmetricPathMass (a m b : Sym3)
    (yz : Triple Sym3 × Triple Sym3) : ℝ :=
  if yz = commonPathCompletion a m b then
    ((if m = a then (1 : ℝ) else 0) + (if m = b then 1 else 0)) / 18 else 0

theorem symmetricPathMass_nonneg (a m b : Sym3) (yz : Triple Sym3 × Triple Sym3) :
    0 ≤ symmetricPathMass a m b yz := by
  unfold symmetricPathMass
  split
  · apply div_nonneg _ (by norm_num)
    apply add_nonneg <;> split <;> norm_num
  · exact le_rfl

theorem symmetricPathMass_support (a m b : Sym3) (yz : Triple Sym3 × Triple Sym3)
    (h : 0 < symmetricPathMass a m b yz) :
    path3 (fun l y z => secondPath l y z) (a,m,b) yz.1 yz.2 := by
  by_cases hy : yz = commonPathCompletion a m b
  · have hm : m = a ∨ m = b := by
      by_contra! hn
      simp [symmetricPathMass, hy, hn.1, hn.2] at h
    subst yz
    exact commonPathCompletion_spec a m b hm
  · exfalso
    simp [symmetricPathMass, hy] at h

theorem symmetricPathMass_swap (a m b : Sym3) (yz : Triple Sym3 × Triple Sym3) :
    symmetricPathMass a m b yz = symmetricPathMass b m a yz := by
  by_cases hm : m = a ∨ m = b
  · simp only [symmetricPathMass, commonPathCompletion_swap a m b hm]
    rw [add_comm (if m = a then (1 : ℝ) else 0)]
  · push Not at hm
    simp [symmetricPathMass, hm.1, hm.2]

theorem symmetricPathMass_sum_yz (a m b : Sym3) :
    (∑ yz : Triple Sym3 × Triple Sym3, symmetricPathMass a m b yz) =
      ((if m = a then (1 : ℝ) else 0) + (if m = b then 1 else 0)) / 18 := by
  classical
  rw [Finset.sum_eq_single (commonPathCompletion a m b)]
  · simp [symmetricPathMass]
  · intro yz _ h
    simp [symmetricPathMass, h]
  · simp

theorem symmetricPathMass_sum_middle (a b : Sym3) :
    (∑ m : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricPathMass a m b yz) = (1 : ℝ) / 9 := by
  classical
  have hunit (t : Sym3) : (∑ m : Sym3, if m = t then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  simp_rw [symmetricPathMass_sum_yz, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_add_distrib, hunit, hunit]
  norm_num

 
abbrev SymmetricPathAtom :=
  Sym3 × Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)

noncomputable def symmetricAtomMass (s : SymmetricPathAtom) : ℝ :=
  symmetricPathMass s.1 s.2.1 s.2.2.1 s.2.2.2

theorem symmetricAtomMass_total :
    (∑ s : SymmetricPathAtom, symmetricAtomMass s) = 1 := by
  classical
  calc
    _ = ∑ a : Sym3, ∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3,
          symmetricPathMass a m b yz := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro m _
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ a : Sym3, ∑ b : Sym3, (1 : ℝ) / 9 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact symmetricPathMass_sum_middle a b
    _ = _ := by norm_num [Finset.sum_const, Fintype.card_fin]

theorem actual_path_admits_symmetric_mixture
    (w : SymmetricPathAtom → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (hpos : ∀ a m b (yz : Triple Sym3 × Triple Sym3),
      path3 (fun l y z => secondPath l y z) (a,m,b) yz.1 yz.2 →
        0 < w (a,m,b,yz)) :
    ∃ (α : ℝ) (u : SymmetricPathAtom → ℝ), 0 < α ∧ α < 1 ∧ (∀ s, 0 ≤ u s) ∧
      (∑ s, u s) = 1 ∧ ∀ s, w s = α * symmetricAtomMass s + (1-α) * u s := by
  have hwpos (s : SymmetricPathAtom) (hs : 0 < symmetricAtomMass s) : 0 < w s := by
    rcases s with ⟨a,m,b,yz⟩
    exact hpos a m b yz (symmetricPathMass_support a m b yz hs)
  obtain ⟨α,u,hα,hα',hu,hu',hr⟩ :=
    finite_sublaw_mixture Finset.univ w symmetricAtomMass
      (fun s _ => hw0 s) (fun s _ => symmetricPathMass_nonneg _ _ _ _)
      (fun s _ => hwpos s) hw1 symmetricAtomMass_total
  exact ⟨α,u,hα,hα',fun s => hu s (Finset.mem_univ s),hu',fun s => hr s (Finset.mem_univ s)⟩

 
theorem third_path_law_mixture
    (w : Sym3 → Triple Sym3 → Triple Sym3 → ℝ)
    (p q : Triple Sym3 → ℝ)
    (hw0 : ∀ l x y, 0 ≤ w l x y)
    (hp : ∀ x, 0 < p x) (hq : ∀ y, 0 < q y)
    (hs : ∀ l x y, secondPath l x y → 0 < w l x y)
    (hw1 : ∑ s : SymmetricPathAtom,
      path3Mass w p q (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2 = 1) :
    ∃ (α : ℝ) (u : SymmetricPathAtom → ℝ), 0 < α ∧ α < 1 ∧ (∀ s, 0 ≤ u s) ∧
      (∑ s, u s) = 1 ∧ ∀ s,
        path3Mass w p q (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2 =
          α * symmetricAtomMass s + (1-α) * u s := by
  let W := fun (s : SymmetricPathAtom) =>
    path3Mass w p q (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2
  have hW (s : SymmetricPathAtom) : 0 ≤ W s := by
    unfold W path3Mass
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
      div_nonneg (mul_nonneg (mul_nonneg (hw0 _ _ _) (hw0 _ _ _)) (hw0 _ _ _))
        (mul_nonneg (hq y).le (hp x).le)
  refine actual_path_admits_symmetric_mixture W hW hw1 ?_
  intro a m b yz h
  obtain ⟨y',x',h1,h2,h3⟩ := h
  exact path3Mass_pos_of_support w p q hw0 hp hq (a,m,b) yz.1 yz.2
    ⟨y',x',hs _ _ _ h1,hs _ _ _ h2,hs _ _ _ h3⟩

end Green17
end

-- Green17/ProductMixture.lean
section
open scoped BigOperators
namespace Green17

 
theorem product_mixture_expansion {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w : A → ℝ) (α : ℝ) (hk : ∀ a, w a = α * v a + (1-α) * u a)
    (f : (I → A) → ℂ) :
    (∑ x : I → A, (∏ i, (w (x i) : ℂ)) * f x) =
      ∑ S ∈ (Finset.univ : Finset I).powerset, ∑ x : I → A,
        ((∏ i ∈ S, (α * v (x i) : ℝ)) : ℂ) *
          ((∏ i ∈ (Finset.univ : Finset I) \ S, ((1-α) * u (x i) : ℝ)) : ℂ) * f x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hprod :
      (∏ i : I, (w (x i) : ℂ)) =
        ∑ S ∈ (Finset.univ : Finset I).powerset,
          ((∏ i ∈ S, (α * v (x i) : ℝ)) : ℂ) *
            ((∏ i ∈ (Finset.univ : Finset I) \ S, ((1-α) * u (x i) : ℝ)) : ℂ) := by
    push_cast
    simp only [hk, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    exact Finset.prod_add (fun i : I => (α : ℂ) * (v (x i) : ℂ))
      (fun i : I => (1 - (α : ℂ)) * (u (x i) : ℂ)) (Finset.univ : Finset I)
  rw [hprod, Finset.sum_mul]

 
theorem weighted_test_correlation_square_le {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hg : ∀ a, ‖g a‖ ≤ 1) :
    ‖∑ a, (w a : ℂ) * (f a * g a)‖^2 ≤ ∑ a, w a * ‖f a‖^2 := by
  have h := norm_square_weighted_gram_le Finset.univ w f (fun a => star (g a)) (fun a _ => hw0 a)
  simp only [star_star, norm_star] at h
  have hg' : (∑ a, w a * ‖g a‖^2) ≤ 1 := by
    calc
      _ ≤ ∑ a, w a := Finset.sum_le_sum fun a _ => by
        have hh := pow_le_pow_left₀ (norm_nonneg _) (hg a) 2
        simpa using mul_le_mul_of_nonneg_left hh (hw0 a)
      _ = 1 := hw1
  have hf0 : 0 ≤ ∑ a, w a * ‖f a‖^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw0 a) (sq_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_left hg' hf0).trans_eq (mul_one _))

 
def symAtomSwap (s : SymmetricPathAtom) : SymmetricPathAtom :=
  (s.2.2.1,s.2.1,s.1,s.2.2.2)

theorem symAtomSwap_involutive : Function.Involutive symAtomSwap := by
  rintro ⟨a,m,b,yz⟩
  rfl

theorem symmetricAtomMass_swap (s : SymmetricPathAtom) :
    symmetricAtomMass (symAtomSwap s) = symmetricAtomMass s := by
  rcases s with ⟨a,m,b,yz⟩
  exact symmetricPathMass_swap b m a yz

 
def swapSymmetricWord {I : Type*} [DecidableEq I] (S : Finset I)
    (x : I → SymmetricPathAtom) (i : I) :=
  if i ∈ S then symAtomSwap (x i) else x i

theorem swapSymmetricWord_involutive {I : Type*} [DecidableEq I] (S : Finset I) :
    Function.Involutive (swapSymmetricWord S) := by
  intro x
  funext i
  by_cases hi : i ∈ S
  · simpa [swapSymmetricWord, hi] using symAtomSwap_involutive (x i)
  · simp [swapSymmetricWord, hi]

 
theorem symmetric_product_swap_invariant {I : Type*}
    [Fintype I] [DecidableEq I] (S : Finset I)
    (f : (I → SymmetricPathAtom) → ℂ) :
    (∑ x : I → SymmetricPathAtom,
      (∏ i, (symmetricAtomMass (x i) : ℂ)) * f (swapSymmetricWord S x)) =
        ∑ x : I → SymmetricPathAtom, (∏ i, (symmetricAtomMass (x i) : ℂ)) * f x := by
  let e : (I → SymmetricPathAtom) ≃ (I → SymmetricPathAtom) :=
    (swapSymmetricWord_involutive S).toPerm _
  apply Fintype.sum_equiv e
  intro x
  change (∏ i, (symmetricAtomMass (x i) : ℂ)) * f (swapSymmetricWord S x) =
    (∏ i, (symmetricAtomMass (swapSymmetricWord S x i) : ℂ)) * f (swapSymmetricWord S x)
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [swapSymmetricWord, hi, symmetricAtomMass_swap]

 
noncomputable def swapSymmetricAverage {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → SymmetricPathAtom) → ℂ) (x : I → SymmetricPathAtom) : ℂ :=
  (∑ S : Finset I, f (swapSymmetricWord S x)) / (Fintype.card (Finset I) : ℂ)

theorem symmetric_product_swap_correlation_eq {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → SymmetricPathAtom) → ℂ)
    (hg : ∀ S x, g (swapSymmetricWord S x) = g x) :
    (∑ x : I → SymmetricPathAtom, (∏ i, (symmetricAtomMass (x i) : ℂ)) * (f x * g x)) =
      ∑ x : I → SymmetricPathAtom,
        (∏ i, (symmetricAtomMass (x i) : ℂ)) * (swapSymmetricAverage f x * g x) := by
  classical
  let W : (I → SymmetricPathAtom) → ℂ := fun x => ∏ i, (symmetricAtomMass (x i) : ℂ)
  let N : ℂ := Fintype.card (Finset I)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  have he (S : Finset I) :
      (∑ x, W x * (f (swapSymmetricWord S x) * g x)) =
        ∑ x, W x * (f x * g x) := by
    simpa only [hg S] using
      symmetric_product_swap_invariant S (fun x => f x * g x)
  symm
  calc
    _ = (∑ x, ∑ S : Finset I, W x * (f (swapSymmetricWord S x) * g x)) / N := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      change W x * (((∑ S : Finset I, f (swapSymmetricWord S x)) / N) * g x) = _
      rw [div_eq_mul_inv]
      calc
        _ = ((∑ S : Finset I, f (swapSymmetricWord S x)) * (W x * g x)) * N⁻¹ := by ring
        _ = _ := by
          congr 1
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro S _
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [he]
      (simp [N, nsmul_eq_mul]; rfl)

 
theorem symmetric_product_swap_correlation_square_le {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → SymmetricPathAtom) → ℂ)
    (hg : ∀ S x, g (swapSymmetricWord S x) = g x) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ x : I → SymmetricPathAtom, (∏ i, (symmetricAtomMass (x i) : ℂ)) * (f x * g x)‖^2 ≤
      ∑ x : I → SymmetricPathAtom,
        (∏ i, symmetricAtomMass (x i)) * ‖swapSymmetricAverage f x‖^2 := by
  rw [symmetric_product_swap_correlation_eq f g hg]
  let W : (I → SymmetricPathAtom) → ℝ := fun x => ∏ i, symmetricAtomMass (x i)
  have h0 (x : I → SymmetricPathAtom) : 0 ≤ W x :=
    Finset.prod_nonneg fun i _ => symmetricPathMass_nonneg _ _ _ _
  have h1 : (∑ x, W x) = 1 := by
    dsimp [W]
    rw [← Fintype.prod_sum]
    simp [symmetricAtomMass_total]
  simpa only [W, Complex.ofReal_prod] using
    weighted_test_correlation_square_le W (swapSymmetricAverage f) g h0 h1 hg1

end Green17
end

-- Green17/OuterMarginal.lean
section
open scoped BigOperators
namespace Green17

abbrev OuterPair := Sym3 × Sym3
abbrev RetainedAtom := Sym3 × (Triple Sym3 × Triple Sym3)

 
def outerAtomEquiv : SymmetricPathAtom ≃ OuterPair × RetainedAtom where
  toFun := fun s => ((s.1,s.2.2.1),(s.2.1,s.2.2.2))
  invFun := fun s => (s.1.1,s.2.1,s.1.2,s.2.2)

def outerWordPair {I : Type*} (x : I → SymmetricPathAtom) : (I → Sym3) × (I → Sym3) :=
  (fun i => (x i).1, fun i => (x i).2.2.1)

theorem outer_pair_marginal (a b : Sym3) :
    (∑ r : RetainedAtom, symmetricAtomMass (outerAtomEquiv.symm ((a,b),r))) = (1 : ℝ)/9 := by
  rw [Fintype.sum_prod_type]
  exact symmetricPathMass_sum_middle a b

 
theorem outer_pair_word_marginal {I : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → Sym3) × (I → Sym3)) → ℝ) :
    (∑ x : I → SymmetricPathAtom, (∏ i, symmetricAtomMass (x i)) * f (outerWordPair x)) =
      ∑ p : (I → Sym3) × (I → Sym3), ((1 : ℝ)/9)^(Fintype.card I) * f p := by
  classical
  let e : (I → SymmetricPathAtom) ≃ (I → OuterPair) × (I → RetainedAtom) :=
    (Equiv.piCongrRight fun _ : I => outerAtomEquiv).trans
      (Equiv.arrowProdEquivProdArrow I (fun _ => OuterPair) (fun _ => RetainedAtom))
  have first :
      (∑ x : I → SymmetricPathAtom, (∏ i, symmetricAtomMass (x i)) * f (outerWordPair x)) =
        ∑ z : (I → OuterPair) × (I → RetainedAtom),
          (∏ i, symmetricAtomMass (outerAtomEquiv.symm (z.1 i,z.2 i))) *
            f (fun i => (z.1 i).1, fun i => (z.1 i).2) := by
    apply Fintype.sum_equiv e
    intro x
    rfl
  rw [first, Fintype.sum_prod_type]
  let e' := Equiv.arrowProdEquivProdArrow I (fun _ => Sym3) (fun _ => Sym3)
  apply Fintype.sum_equiv e'
  intro x
  change (∑ y : I → RetainedAtom, (∏ i, symmetricAtomMass (outerAtomEquiv.symm (x i,y i))) * f (e' x)) = _
  rw [← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun i r => symmetricAtomMass (outerAtomEquiv.symm (x i,r)))]
  simp_rw [show ∀ z : OuterPair,
    (∑ r : RetainedAtom, symmetricAtomMass (outerAtomEquiv.symm (z,r))) = (1 : ℝ)/9
    from fun z => outer_pair_marginal z.1 z.2]
  simp

 
theorem outerWordPair_swap {I : Type*} [DecidableEq I] (S : Finset I)
    (x : I → SymmetricPathAtom) :
    outerWordPair (swapSymmetricWord S x) = exchangePair S (outerWordPair x) := by
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;>
    simp [outerWordPair, swapSymmetricWord, symAtomSwap, exchangePair, exchange, hi]

theorem swapSymmetricAverage_outer {I : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → Sym3) × (I → Sym3)) → ℂ) (x : I → SymmetricPathAtom) :
    swapSymmetricAverage (fun y => f (outerWordPair y)) x =
      swapAverage f (outerWordPair x) := by
  unfold swapSymmetricAverage swapAverage
  simp [outerWordPair_swap]

 
theorem symmetric_restricted_swap_square_le {I : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → Sym3) × (I → Sym3)) → ℂ) (g : (I → SymmetricPathAtom) → ℂ)
    (hg : ∀ S x, g (swapSymmetricWord S x) = g x) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ x : I → SymmetricPathAtom,
      (∏ i, (symmetricAtomMass (x i) : ℂ)) * (f (outerWordPair x) * g x)‖^2 ≤
      ∑ p : (I → Sym3) × (I → Sym3),
        ((1 : ℝ)/9)^(Fintype.card I) * ‖swapAverage f p‖^2 := by
  have h := symmetric_product_swap_correlation_square_le (fun x => f (outerWordPair x)) g hg hg1
  simp_rw [swapSymmetricAverage_outer] at h
  rw [outer_pair_word_marginal (fun p => ‖swapAverage f p‖^2)] at h
  exact h

end Green17
end

-- Green17/RestrictionFourthAverage.lean
section
open scoped BigOperators
namespace Green17

 
theorem sum_fourth_le_sum_mul_sum_of_pointwise {J : Type*} (s : Finset J)
    (w a b c : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hw1 : ∑ j ∈ s, w j = 1)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j) (hc : ∀ j ∈ s, 0 ≤ c j)
    (h : ∀ j ∈ s, a j ^ 4 ≤ b j * c j) :
    (∑ j ∈ s, w j * a j) ^ 4 ≤
      (∑ j ∈ s, w j * b j) * (∑ j ∈ s, w j * c j) := by
  have hpoint (j) (hj : j ∈ s) : a j ^ 2 ≤ √(b j) * √(c j) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (hb j hj), Real.sq_sqrt (hc j hj)]
    convert h j hj using 1; ring
  have hm := sum_sq_le_sum_mul_sum_of_pointwise s w a (fun j => √(b j))
    (fun j => √(c j)) hw ha (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) hpoint
  have hsqrt (x : J → ℝ) (hx : ∀ j ∈ s, 0 ≤ x j) :
      (∑ j ∈ s, w j * √(x j)) ^ 2 ≤ ∑ j ∈ s, w j * x j := by
    have hx' := sum_sq_le_sum_mul_sum_of_pointwise s w (fun j => √(x j)) x (fun _ => 1)
      hw (fun _ _ => Real.sqrt_nonneg _) hx (fun _ _ => zero_le_one)
      (fun j hj => by rw [Real.sq_sqrt (hx j hj), mul_one])
    simpa only [mul_one, hw1] using hx'
  have hb' := hsqrt b hb
  have hc' := hsqrt c hc
  calc
    _ = ((∑ j ∈ s, w j * a j) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ j ∈ s, w j * √(b j)) * (∑ j ∈ s, w j * √(c j))) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hm 2
    _ = _ := by rw [mul_pow]
    _ ≤ _ := mul_le_mul hb' hc' (sq_nonneg _)
      (Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (hb j hj)))

 
theorem correlation_fourth_le_of_restricted_swaps {J : Type*} (s : Finset J)
    (q B C M : J → ℝ) (z : J → ℂ) (hq : ∀ j ∈ s, 0 ≤ q j) (hq1 : ∑ j ∈ s, q j = 1)
    (hB : ∀ j ∈ s, 0 ≤ B j) (hC : ∀ j ∈ s, 0 ≤ C j)
    (hlocal : ∀ j ∈ s, ‖z j‖ ^ 2 ≤ M j)
    (hmix : ∀ j ∈ s, M j ^ 2 ≤ B j * C j) :
    ‖∑ j ∈ s, (q j : ℂ) * z j‖ ^ 4 ≤
      (∑ j ∈ s, q j * B j) * (∑ j ∈ s, q j * C j) := by
  have hN : ‖∑ j ∈ s, (q j : ℂ) * z j‖ ≤ ∑ j ∈ s, q j * ‖z j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j hj => by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq j hj)]
  have hp (j) (hj : j ∈ s) : ‖z j‖ ^ 4 ≤ B j * C j := by
    calc
      _ = (‖z j‖ ^ 2) ^ 2 := by ring
      _ ≤ M j ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hlocal j hj) 2
      _ ≤ _ := hmix j hj
  exact (pow_le_pow_left₀ (norm_nonneg _) hN 4).trans
    (sum_fourth_le_sum_mul_sum_of_pointwise s q _ B C hq hq1
      (fun j _ => norm_nonneg _) hB hC hp)

end Green17
end

-- Green17/SymmetricSwapBound.lean
section
open scoped BigOperators
namespace Green17

noncomputable def symUniform {I : Type*} : I → Sym3 → ℝ := fun _ _ => 1 / 3

theorem symUniform_nonneg {I : Type*} (i : I) (a : Sym3) :
    0 ≤ symUniform i a := by norm_num [symUniform]

theorem wordSwapEnergy_symUniform_eq {I : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → Sym3) → ℂ) :
    wordSwapEnergy symUniform f g =
      ∑ p : (I → Sym3) × (I → Sym3),
        ((1 : ℝ)/9)^(Fintype.card I) *
          ‖swapAverage (fun q => f q.1 * g q.2) p‖^2 := by
  rw [wordSwapEnergy_eq_gram_sq]
  apply Finset.sum_congr rfl
  intro p _
  simp only [symUniform, Finset.prod_const, Finset.card_univ, ← mul_pow]
  norm_num

 
theorem symmetric_restricted_fourth_le {I : Type*} [Fintype I] [DecidableEq I]
    (f₁ f₃ : (I → Sym3) → ℂ) (g : (I → SymmetricPathAtom) → ℂ)
    (hg : ∀ S x, g (swapSymmetricWord S x) = g x) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ x : I → SymmetricPathAtom,
      (∏ i, (symmetricAtomMass (x i) : ℂ)) *
        ((f₁ (outerWordPair x).1 * f₃ (outerWordPair x).2) * g x)‖ ^ 4 ≤
      wordSwapEnergy symUniform f₁ f₁ * wordSwapEnergy symUniform f₃ f₃ := by
  have h := symmetric_restricted_swap_square_le
    (fun p => f₁ p.1 * f₃ p.2) g hg hg1
  rw [← wordSwapEnergy_symUniform_eq f₁ f₃] at h
  calc
    _ = (_ ^ 2) ^ 2 := by ring
    _ ≤ wordSwapEnergy symUniform f₁ f₃ ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h 2
    _ ≤ _ := wordSwapEnergy_mixed_sq_le symUniform _ _ symUniform_nonneg

end Green17
end
