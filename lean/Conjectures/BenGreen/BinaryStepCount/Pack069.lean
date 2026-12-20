import Conjectures.BenGreen.BinaryStepCount.Pack010
import Conjectures.BenGreen.BinaryStepCount.Pack024
import Conjectures.BenGreen.BinaryStepCount.Pack036
import Conjectures.BenGreen.BinaryStepCount.Pack040

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/TensorPathTransfer.lean
section
open scoped BigOperators
namespace Green17

noncomputable def productAtomMass {I L X Y : Type*} [Fintype I]
    (w : I → L → X → Y → ℝ) (l : I → L) (x : I → X) (y : I → Y) : ℝ :=
  ∏ i, w i (l i) (x i) (y i)

theorem productAtomMass_total {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y] (w : I → L → X → Y → ℝ)
    (hw : ∀ i, (∑ l, ∑ x, ∑ y, w i l x y) = 1) :
    (∑ l, ∑ x, ∑ y, productAtomMass w l x y) = 1 := by
  unfold productAtomMass
  simp_rw [show ∀ l : I → L, (∑ x : I → X, ∑ y : I → Y, ∏ i, w i (l i) (x i) (y i)) =
    ∏ i, ∑ x : X, ∑ y : Y, w i (l i) x y from fun l => sum_two_words_prod (fun i => w i (l i))]
  rw [← Fintype.prod_sum (fun i l => ∑ x : X, ∑ y : Y, w i l x y)]
  simp [hw]

theorem productAtomMass_left {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype Y] (w : I → L → X → Y → ℝ) (x : I → X) :
    leftMass (productAtomMass w) x = ∏ i, leftMass (w i) (x i) :=
  sum_two_words_prod (fun i l y => w i l (x i) y)

theorem productAtomMass_right {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] (w : I → L → X → Y → ℝ) (y : I → Y) :
    rightMass (productAtomMass w) y = ∏ i, rightMass (w i) (y i) :=
  sum_two_words_prod (fun i l x => w i l x (y i))

theorem canonicalPathMass_product {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w : I → L → X → Y → ℝ) (l : Triple (I → L)) (x : I → X) (y : I → Y) :
    canonicalPathMass (productAtomMass w) l x y =
      ∏ i, canonicalPathMass (w i) (l.1 i,l.2.1 i,l.2.2 i) (x i) (y i) := by
  unfold canonicalPathMass
  have hL : leftMass (productAtomMass w) = (fun x => ∏ i, leftMass (w i) (x i)) :=
    funext (productAtomMass_left w)
  have hR : rightMass (productAtomMass w) = (fun y => ∏ i, rightMass (w i) (y i)) :=
    funext (productAtomMass_right w)
  rw [hL, hR]
  exact path3Mass_tensor w (fun i => leftMass (w i)) (fun i => rightMass (w i)) l x y


def packTripleWords (I L : Type*) : Triple (I → L) ≃ (I → Triple L) where
  toFun x i := (x.1 i,x.2.1 i,x.2.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2.1,fun i => (x i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl


def pathWordTest {I L : Type*} (f : (I → L) → ℂ) (x : I → Triple L) : ℂ :=
  f (fun i => (x i).1) * star (f (fun i => (x i).2.1)) * f (fun i => (x i).2.2)

theorem pathWordTest_bounded {I L : Type*} (f : (I → L) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : I → Triple L) : ‖pathWordTest f x‖ ≤ 1 := by
  simp only [pathWordTest, norm_mul, norm_star]
  calc
    _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one)
      (hf _) (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

theorem productPath_correlation {I L X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [Fintype X] [Fintype Y]
    (w : I → L → X → Y → ℝ)
    (hw : ∀ i l x y, 0 ≤ w i l x y) (hw₁ : ∀ i, (∑ l, ∑ x, ∑ y, w i l x y) = 1)
    (f : (I → L) → ℂ) (g : (I → X) → ℂ) (h : (I → Y) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ∃ h' : (I → Y) → ℂ, (∀ y, ‖h' y‖ ≤ 1) ∧
      ‖∑ x, ∑ y, ∑ l, (productAtomMass w l x y : ℂ) * (f l * g x * h y)‖ ^ 4 ≤
        ‖∑ x, ∑ y, ∑ l, (productAtomMass (fun i => canonicalPathMass (w i)) l x y : ℂ) *
          (pathWordTest f l * g x * h' y)‖ := by
  obtain ⟨h',h'₀,H⟩ := canonical_three_edge_path_correlation (productAtomMass w)
    (fun l x y => Finset.prod_nonneg fun i _ => hw i (l i) (x i) (y i))
    (productAtomMass_total w hw₁) f (fun x => star (g x)) h hf
    (fun x => by simpa only [norm_star] using hg x) hh
  simp only [star_star] at H
  refine ⟨h',h'₀,H.trans_eq ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  let F (l : Triple (I → L)) :=
    (canonicalPathMass (productAtomMass w) l x y : ℂ) *
      (f l.1 * star (f l.2.1) * f l.2.2 * g x * h' y)
  calc
    _ = ∑ l : Triple (I → L), F l := by simp only [Fintype.sum_prod_type, Triple, F]
    _ = _ := by
      apply Fintype.sum_equiv (packTripleWords I L)
      intro l
      dsimp only [F]
      rw [canonicalPathMass_product]
      rfl

end Green17
end

-- Green17/MixtureRestrictions.lean
section
open scoped BigOperators
namespace Green17


noncomputable def mixtureMaskMass {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (m : Finset I) : ℝ :=
  α ^ m.card * (1-α) ^ ((Finset.univ : Finset I) \ m).card

theorem mixtureMaskMass_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (m : Finset I) :
    0 ≤ mixtureMaskMass α m :=
  mul_nonneg (pow_nonneg hα₀ _) (pow_nonneg (sub_nonneg.mpr hα₁) _)

theorem all_masks_eq_powerset {I : Type*} [Fintype I] [DecidableEq I] :
    (Finset.univ : Finset (Finset I)) = (Finset.univ : Finset I).powerset := by
  ext s
  simp

theorem mixtureMaskMass_total {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ) :
    (∑ m : Finset I, mixtureMaskMass α m) = 1 := by
  have h := Finset.prod_add (fun _ : I => α) (fun _ : I => 1-α) (Finset.univ : Finset I)
  have hα : α + (1-α) = 1 := by ring
  simp only [hα, Finset.prod_const_one, Finset.prod_const] at h
  rw [all_masks_eq_powerset]
  exact h.symm

theorem mixture_outsideWeight_eq {I A : Type*} [Fintype I] [DecidableEq I]
    (m : Finset I) (u : A → ℝ) (x : I → A) :
    (∏ i ∈ (Finset.univ : Finset I) \ m, u (x i)) =
      outsideWeight m (fun _ => u) (maskWords m x).2 := by
  exact Finset.prod_subtype _ (fun i => by simp) _


theorem product_mixture_restrict_exact {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w : A → ℝ) (α : ℝ) (hk : ∀ a, w a = α * v a + (1-α) * u a)
    (f : (I → A) → ℂ) :
    (∑ x : I → A, (∏ i, (w (x i) : ℂ)) * f x) =
      ∑ m : Finset I, (mixtureMaskMass α m : ℂ) *
        ∑ b : {i : I // i ∉ m} → A, (outsideWeight m (fun _ => u) b : ℂ) *
          ∑ a : ↥m → A, (maskWeight m (fun _ => v) a : ℂ) *
            f ((maskWords m).symm (a,b)) := by
  rw [product_mixture_expansion v u w α hk f, all_masks_eq_powerset]
  apply Finset.sum_congr rfl
  intro m _
  let e := (maskWords (S := A) m).trans (Equiv.prodComm _ _)
  have hm (x : I → A) :
      (∏ i ∈ m, v (x i)) = maskWeight m (fun _ => v) (maskWords m x).1 :=
    (Finset.prod_coe_sort m fun i => v (x i)).symm
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun ba : ({i : I // i ∉ m} → A) × (↥m → A) =>
    (mixtureMaskMass α m : ℂ) * ((outsideWeight m (fun _ => u) ba.1 : ℂ) *
      ((maskWeight m (fun _ => v) ba.2 : ℂ) * f ((maskWords m).symm (ba.2,ba.1)))))]
  apply Fintype.sum_equiv e
  intro x
  simp only [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.ofReal_prod, hm, mixture_outsideWeight_eq,
    mixtureMaskMass, Complex.ofReal_mul, Complex.ofReal_pow, e, Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.swap, Prod.mk.eta, Equiv.symm_apply_apply]
  ring


abbrev MixtureIndex (I A : Type*) [DecidableEq I] :=
  Σ m : Finset I, {i : I // i ∉ m} → A

noncomputable def mixtureIndexMass {I A : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (u : A → ℝ) (b : MixtureIndex I A) : ℝ :=
  mixtureMaskMass α b.1 * outsideWeight b.1 (fun _ => u) b.2

theorem mixtureIndexMass_nonneg {I A : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (u : A → ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hu : ∀ a, 0 ≤ u a)
    (b : MixtureIndex I A) : 0 ≤ mixtureIndexMass α u b :=
  mul_nonneg (mixtureMaskMass_nonneg α hα₀ hα₁ b.1)
    (Finset.prod_nonneg fun _ _ => hu _)

theorem mixtureIndexMass_total {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (α : ℝ) (u : A → ℝ) (hu : ∑ a, u a = 1) :
    (∑ b : MixtureIndex I A, mixtureIndexMass α u b) = 1 := by
  have hword (m : Finset I) :
      (∑ b : {i : I // i ∉ m} → A, outsideWeight m (fun _ => u) b) = 1 := by
    unfold outsideWeight
    rw [← Fintype.prod_sum]
    simp [hu]
  rw [Fintype.sum_sigma]
  simp only [mixtureIndexMass, ← Finset.mul_sum, hword, mul_one, mixtureMaskMass_total]

theorem product_mixture_restrict_sigma {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (v u w : A → ℝ) (α : ℝ) (hk : ∀ a, w a = α * v a + (1-α) * u a)
    (f : (I → A) → ℂ) :
    (∑ x : I → A, (∏ i, (w (x i) : ℂ)) * f x) =
      ∑ b : MixtureIndex I A, (mixtureIndexMass α u b : ℂ) *
        ∑ a : ↥b.1 → A, (maskWeight b.1 (fun _ => v) a : ℂ) *
          f ((maskWords b.1).symm (a,b.2)) := by
  rw [product_mixture_restrict_exact v u w α hk f, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [mixtureIndexMass, Complex.ofReal_mul, mul_assoc]


theorem ternary_mixture_correlation_fourth_le {I : Type*} [Fintype I] [DecidableEq I]
    (u w : SymmetricPathAtom → ℝ) (α : ℝ)
    (hk : ∀ a, w a = α * symmetricAtomMass a + (1-α) * u a)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hu : ∀ a, 0 ≤ u a) (hu₁ : ∑ a, u a = 1)
    (f : (I → SymmetricPathAtom) → ℂ)
    (f₁ f₃ : (b : MixtureIndex I SymmetricPathAtom) → (↥b.1 → Sym3) → ℂ)
    (g : (b : MixtureIndex I SymmetricPathAtom) → (↥b.1 → SymmetricPathAtom) → ℂ)
    (hg : ∀ b S x, g b (swapSymmetricWord S x) = g b x) (hg₁ : ∀ b x, ‖g b x‖ ≤ 1)
    (hf : ∀ b a, f ((maskWords b.1).symm (a,b.2)) =
      (f₁ b (outerWordPair a).1 * f₃ b (outerWordPair a).2) * g b a) :
    ‖∑ x : I → SymmetricPathAtom, (∏ i, (w (x i) : ℂ)) * f x‖ ^ 4 ≤
      (∑ b, mixtureIndexMass α u b * wordSwapEnergy symUniform (f₁ b) (f₁ b)) *
      (∑ b, mixtureIndexMass α u b * wordSwapEnergy symUniform (f₃ b) (f₃ b)) := by
  rw [product_mixture_restrict_sigma _ _ _ α hk f]
  let Q := mixtureIndexMass (I := I) α u
  let B (b : MixtureIndex I SymmetricPathAtom) := wordSwapEnergy symUniform (f₁ b) (f₁ b)
  let C (b : MixtureIndex I SymmetricPathAtom) := wordSwapEnergy symUniform (f₃ b) (f₃ b)
  let z (b : MixtureIndex I SymmetricPathAtom) :=
    ∑ a : ↥b.1 → SymmetricPathAtom, (maskWeight b.1 (fun _ => symmetricAtomMass) a : ℂ) *
      f ((maskWords b.1).symm (a,b.2))
  have hQ : ∀ b, 0 ≤ Q b := mixtureIndexMass_nonneg α u hα₀ hα₁ hu
  have hz (b) : ‖z b‖ ^ 4 ≤ B b * C b := by
    dsimp [z, B, C]
    simp_rw [hf, maskWeight, Complex.ofReal_prod]
    exact symmetric_restricted_fourth_le (f₁ b) (f₃ b) (g b) (hg b) (hg₁ b)
  have hn : ‖∑ b, (Q b : ℂ) * z b‖ ≤ ∑ b, Q b * ‖z b‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun b _ => by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hQ b)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 4).trans
    (sum_fourth_le_sum_mul_sum_of_pointwise Finset.univ Q (fun b => ‖z b‖) B C
      (fun b _ => hQ b) (mixtureIndexMass_total α u hu₁) (fun b _ => norm_nonneg _)
      (fun b _ => wordSwapEnergy_nonneg _ _ _ symUniform_nonneg)
      (fun b _ => wordSwapEnergy_nonneg _ _ _ symUniform_nonneg) (fun b _ => hz b))

end Green17
end

-- Green17/RestrictedRoles.lean
section
open scoped BigOperators
namespace Green17


def restrictRole {I A : Type*} [DecidableEq I]
    (b : MixtureIndex I SymmetricPathAtom) (role : SymmetricPathAtom → A)
    (f : (I → A) → ℂ) (a : ↥b.1 → A) : ℂ :=
  f (fun i => if hi : i ∈ b.1 then a ⟨i,hi⟩ else role (b.2 ⟨i,hi⟩))

theorem restrictRole_map {I A : Type*} [DecidableEq I]
    (b : MixtureIndex I SymmetricPathAtom) (role : SymmetricPathAtom → A)
    (f : (I → A) → ℂ) (a : ↥b.1 → SymmetricPathAtom) :
    restrictRole b role f (fun i => role (a i)) =
      f (fun i => role (((maskWords b.1).symm (a,b.2)) i)) := by
  unfold restrictRole
  congr 1
  funext i
  by_cases h : i ∈ b.1 <;> simp [maskWords, h]

def roleMiddle (a : SymmetricPathAtom) := a.2.1
def roleEndY (a : SymmetricPathAtom) := a.2.2.2.1
def roleEndZ (a : SymmetricPathAtom) := a.2.2.2.2

theorem invariant_role_word {I A : Type*} [DecidableEq I]
    (role : SymmetricPathAtom → A) (hrole : ∀ s, role (symAtomSwap s) = role s)
    (S : Finset I) (x : I → SymmetricPathAtom) :
    (fun i => role (swapSymmetricWord S x i)) = fun i => role (x i) := by
  funext i
  by_cases hi : i ∈ S <;> simp [swapSymmetricWord, hi, hrole]


theorem ternary_role_correlation_fourth_le {I : Type*} [Fintype I] [DecidableEq I]
    (u w : SymmetricPathAtom → ℝ) (α : ℝ)
    (hk : ∀ a, w a = α * symmetricAtomMass a + (1-α) * u a)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hu : ∀ a, 0 ≤ u a) (hu₁ : ∑ a, u a = 1)
    (f : (I → Sym3) → ℂ) (g h : (I → Triple Sym3) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ‖∑ x : I → SymmetricPathAtom, (∏ i, (w (x i) : ℂ)) *
      ((f (outerWordPair x).1 * f (outerWordPair x).2) *
        (star (f (fun i => roleMiddle (x i))) *
          g (fun i => roleEndY (x i)) * h (fun i => roleEndZ (x i))))‖ ^ 4 ≤
      (∑ b, mixtureIndexMass α u b * wordSwapEnergy symUniform
        (restrictRole b Prod.fst f) (restrictRole b Prod.fst f)) *
      (∑ b, mixtureIndexMass α u b * wordSwapEnergy symUniform
        (restrictRole b (fun s => s.2.2.1) f) (restrictRole b (fun s => s.2.2.1) f)) := by
  let f₁ (b : MixtureIndex I SymmetricPathAtom) := restrictRole b Prod.fst f
  let f₃ (b : MixtureIndex I SymmetricPathAtom) := restrictRole b (fun s => s.2.2.1) f
  let k (b : MixtureIndex I SymmetricPathAtom) (a : ↥b.1 → SymmetricPathAtom) :=
    star (restrictRole b roleMiddle f (fun i => roleMiddle (a i))) *
      restrictRole b roleEndY g (fun i => roleEndY (a i)) *
      restrictRole b roleEndZ h (fun i => roleEndZ (a i))
  refine ternary_mixture_correlation_fourth_le u w α hk hα₀ hα₁ hu hu₁ _ f₁ f₃ k ?_ ?_ ?_
  · intro b S x
    unfold k
    rw [invariant_role_word roleMiddle (fun _ => rfl), invariant_role_word roleEndY (fun _ => rfl),
      invariant_role_word roleEndZ (fun _ => rfl)]
  · intro b x
    simp only [k, norm_mul, norm_star, restrictRole]
    calc
      _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one)
        (hh _) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  · intro b a
    simp only [k, f₁, f₃, outerWordPair, restrictRole_map]

end Green17
end

-- Green17/TernaryPathMasses.lean
section
open scoped BigOperators
namespace Green17


noncomputable def ternaryBaseMass (y x z : Sym3) : ℝ :=
  if ternaryAtomSupport x y z then 1/6 else 0

theorem ternaryBaseMass_nonneg (y x z : Sym3) :
    0 ≤ ternaryBaseMass y x z := by
  unfold ternaryBaseMass
  split <;> norm_num

theorem ternaryBaseMass_pos (y x z : Sym3) :
    0 < ternaryBaseMass y x z ↔ ternaryAtomSupport x y z := by
  unfold ternaryBaseMass
  split <;> simp_all

theorem ternaryBaseMass_total : (∑ y : Sym3, ∑ x : Sym3, ∑ z : Sym3, ternaryBaseMass y x z) = 1 := by
  norm_num [Fin.sum_univ_succ, ternaryBaseMass, ternaryAtomSupport]


noncomputable def ternaryPathMassOne (z x : Sym3) (y : Triple Sym3) : ℝ :=
  canonicalPathMass ternaryBaseMass y x z


noncomputable def ternaryPathMassTwo (x : Sym3) (y z : Triple Sym3) : ℝ :=
  canonicalPathMass ternaryPathMassOne z x y


noncomputable def ternaryPathMassThree (s : SymmetricPathAtom) : ℝ :=
  canonicalPathMass ternaryPathMassTwo (s.1,s.2.1,s.2.2.1) s.2.2.2.1 s.2.2.2.2

theorem ternaryPathMassOne_nonneg (z x : Sym3) (y : Triple Sym3) :
    0 ≤ ternaryPathMassOne z x y :=
  canonicalPathMass_nonneg _ ternaryBaseMass_nonneg _ _ _

theorem ternaryPathMassTwo_nonneg (x : Sym3) (y z : Triple Sym3) :
    0 ≤ ternaryPathMassTwo x y z :=
  canonicalPathMass_nonneg _ ternaryPathMassOne_nonneg _ _ _

theorem ternaryPathMassThree_nonneg (s : SymmetricPathAtom) :
    0 ≤ ternaryPathMassThree s :=
  canonicalPathMass_nonneg _ ternaryPathMassTwo_nonneg _ _ _

theorem ternaryPathMassOne_pos (z x : Sym3) (y : Triple Sym3) :
    0 < ternaryPathMassOne z x y ↔ firstPath x y z := by
  unfold ternaryPathMassOne firstPath
  rw [canonicalPathMass_pos_iff _ ternaryBaseMass_nonneg]
  simp only [path3, ternaryBaseMass_pos]

theorem ternaryPathMassTwo_pos (x : Sym3) (y z : Triple Sym3) :
    0 < ternaryPathMassTwo x y z ↔ secondPath x y z := by
  unfold ternaryPathMassTwo secondPath
  rw [canonicalPathMass_pos_iff _ ternaryPathMassOne_nonneg]
  simp only [path3, ternaryPathMassOne_pos]

theorem ternaryPathMassThree_pos (a m b : Sym3) (yz : Triple Sym3 × Triple Sym3) :
    0 < ternaryPathMassThree (a,m,b,yz) ↔
      path3 secondPath (a,m,b) yz.1 yz.2 := by
  unfold ternaryPathMassThree
  rw [canonicalPathMass_pos_iff _ ternaryPathMassTwo_nonneg]
  simp only [path3, ternaryPathMassTwo_pos]

theorem ternaryPathMassOne_total :
    (∑ z : Sym3, ∑ x : Sym3, ∑ y : Triple Sym3, ternaryPathMassOne z x y) = 1 := by
  unfold ternaryPathMassOne
  rw [Finset.sum_comm]
  simp_rw [show ∀ x : Sym3, (∑ z : Sym3, ∑ y : Triple Sym3, canonicalPathMass ternaryBaseMass y x z) =
      ∑ y : Triple Sym3, ∑ z : Sym3, canonicalPathMass ternaryBaseMass y x z from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm, canonicalPathMass_total _ ternaryBaseMass_nonneg, ternaryBaseMass_total]

theorem ternaryPathMassTwo_total :
    (∑ x : Sym3, ∑ y : Triple Sym3, ∑ z : Triple Sym3, ternaryPathMassTwo x y z) = 1 := by
  unfold ternaryPathMassTwo
  simp_rw [show ∀ x : Sym3, (∑ y : Triple Sym3, ∑ z : Triple Sym3, canonicalPathMass ternaryPathMassOne z x y) =
      ∑ z : Triple Sym3, ∑ y : Triple Sym3, canonicalPathMass ternaryPathMassOne z x y from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm, canonicalPathMass_total _ ternaryPathMassOne_nonneg, ternaryPathMassOne_total]

theorem ternaryPathMassThree_total : (∑ s : SymmetricPathAtom, ternaryPathMassThree s) = 1 := by
  have hh := canonicalPathMass_total ternaryPathMassTwo ternaryPathMassTwo_nonneg
  rw [ternaryPathMassTwo_total] at hh
  simp only [Fintype.sum_prod_type, Triple] at hh
  simpa only [ternaryPathMassThree, SymmetricPathAtom, Fintype.sum_prod_type, Triple] using hh


theorem ternaryBaseMass_left_uniform (a : Sym3) : leftMass ternaryBaseMass a = 1/3 := by
  fin_cases a <;> norm_num [leftMass, Fin.sum_univ_succ, ternaryBaseMass, ternaryAtomSupport]

theorem ternaryPathMassOne_left_uniform (a : Sym3) : leftMass ternaryPathMassOne a = 1/3 := by
  calc
    _ = leftMass (canonicalPathMass ternaryBaseMass) a := by
      unfold leftMass ternaryPathMassOne
      exact Finset.sum_comm
    _ = _ := (leftMass_canonicalPathMass _ ternaryBaseMass_nonneg a).trans
      (ternaryBaseMass_left_uniform a)

theorem ternaryPathMassTwo_left_uniform (a : Sym3) :
    (∑ z : Triple Sym3, ∑ y : Triple Sym3, ternaryPathMassTwo a y z) = 1/3 :=
  (leftMass_canonicalPathMass _ ternaryPathMassOne_nonneg a).trans
    (ternaryPathMassOne_left_uniform a)


theorem ternaryPathMassThree_first_uniform (a : Sym3) :
    (∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, ternaryPathMassThree (a,m,b,yz)) = 1/3 := by
  let K := canonicalPathMass ternaryPathMassTwo
  calc
    _ = ∑ m : Sym3, ∑ b : Sym3, ∑ y : Triple Sym3, ∑ z : Triple Sym3, K (a,m,b) y z := by
      simp only [ternaryPathMassThree, Fintype.sum_prod_type, K]
    _ = ∑ m : Sym3, ∑ y : Triple Sym3, ∑ b : Sym3, ∑ z : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y : Triple Sym3, ∑ m : Sym3, ∑ b : Sym3, ∑ z : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_comm
    _ = ∑ y : Triple Sym3, ∑ z : Triple Sym3, ternaryPathMassTwo a y z :=
      Finset.sum_congr rfl fun y _ =>
        path3Mass_first_pair_marginal _ _ _ ternaryPathMassTwo_nonneg (fun _ => rfl) (fun _ => rfl) a y
    _ = _ := Finset.sum_comm.trans (ternaryPathMassTwo_left_uniform a)


theorem ternaryPathMassThree_last_uniform (b : Sym3) :
    (∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, ternaryPathMassThree (a,m,b,yz)) = 1/3 := by
  let K := canonicalPathMass ternaryPathMassTwo
  calc
    _ = ∑ m : Sym3, ∑ a : Sym3, ∑ y : Triple Sym3, ∑ z : Triple Sym3, K (a,m,b) y z := by
      simp only [ternaryPathMassThree, Fintype.sum_prod_type, K]
    _ = ∑ m : Sym3, ∑ a : Sym3, ∑ z : Triple Sym3, ∑ y : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m : Sym3, ∑ z : Triple Sym3, ∑ a : Sym3, ∑ y : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z : Triple Sym3, ∑ m : Sym3, ∑ a : Sym3, ∑ y : Triple Sym3, K (a,m,b) y z :=
      Finset.sum_comm
    _ = ∑ z : Triple Sym3, ∑ y : Triple Sym3, ternaryPathMassTwo b y z :=
      Finset.sum_congr rfl fun z _ =>
        path3Mass_last_pair_marginal _ _ _ ternaryPathMassTwo_nonneg (fun _ => rfl) (fun _ => rfl) b z
    _ = _ := ternaryPathMassTwo_left_uniform b

theorem symmetricAtomMass_first_uniform (a : Sym3) :
    (∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricAtomMass (a,m,b,yz)) = 1/3 := by
  rw [Finset.sum_comm]
  simp_rw [show ∀ b : Sym3,
    (∑ m : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricAtomMass (a,m,b,yz)) = (1:ℝ)/9
    from fun b => symmetricPathMass_sum_middle a b]
  norm_num [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

theorem symmetricAtomMass_last_uniform (b : Sym3) :
    (∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricAtomMass (a,m,b,yz)) = 1/3 := by
  rw [Finset.sum_comm]
  simp_rw [show ∀ a : Sym3,
    (∑ m : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, symmetricAtomMass (a,m,b,yz)) = (1:ℝ)/9
    from fun a => symmetricPathMass_sum_middle a b]
  norm_num [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

theorem residual_first_uniform (α : ℝ) (u : SymmetricPathAtom → ℝ) (hα : α < 1)
    (hk : ∀ s, ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (a : Sym3) :
    (∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz)) = 1/3 := by
  have h := ternaryPathMassThree_first_uniform a
  simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [symmetricAtomMass_first_uniform] at h
  have eq0 : (1-α) *
      ((∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz))-1/3) = 0 := by
    linarith [show (1-α) *
      ((∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz))-1/3) =
      α*(1/3) + (1-α)*(∑ m : Sym3, ∑ b : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz)) - 1/3
      by ring]
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hα.ne') eq0)

theorem residual_last_uniform (α : ℝ) (u : SymmetricPathAtom → ℝ) (hα : α < 1)
    (hk : ∀ s, ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (b : Sym3) :
    (∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz)) = 1/3 := by
  have h := ternaryPathMassThree_last_uniform b
  simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [symmetricAtomMass_last_uniform] at h
  have eq0 : (1-α) *
      ((∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz))-1/3) = 0 := by
    linarith [show (1-α) *
      ((∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz))-1/3) =
      α*(1/3) + (1-α)*(∑ m : Sym3, ∑ a : Sym3, ∑ yz : Triple Sym3 × Triple Sym3, u (a,m,b,yz)) - 1/3
      by ring]
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hα.ne') eq0)

end Green17
end

-- Green17/ProductMarginal.lean
section
open scoped BigOperators
namespace Green17


theorem product_word_role_marginal {I A B : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] [DecidableEq B]
    (w : I → A → ℝ) (role : A → B) (F : (I → B) → ℝ) :
    (∑ x : I → A, (∏ i, w i (x i)) * F (fun i => role (x i))) =
      ∑ y : I → B, (∏ i, ∑ a : A, if role a = y i then w i a else 0) * F y := by
  classical
  let g (i : I) (a : A) (b : B) := if role a = b then w i a else 0
  calc
    _ = ∑ x : I → A, ∑ y : I → B, (∏ i, g i (x i) (y i)) * F y := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      rw [Finset.sum_eq_single (fun i => role (x i))]
      · simp [g]
      · intro y _ hy
        obtain ⟨i,hi⟩ : ∃ i, role (x i) ≠ y i := by
          by_contra h
          push Not at h
          exact hy (funext fun i => (h i).symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (show g i (x i) (y i) = 0 by simp [g,hi]), zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim
    _ = ∑ y : I → B, ∑ x : I → A, (∏ i, g i (x i) (y i)) * F y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i a => g i a (y i))]

theorem residual_first_role_indicator (α : ℝ) (u : SymmetricPathAtom → ℝ) (hα : α < 1)
    (hk : ∀ s, ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (a : Sym3) :
    (∑ s : SymmetricPathAtom, if s.1 = a then u s else 0) = 1/3 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [ite_true, Fintype.sum_prod_type]
    simpa only [Fintype.sum_prod_type] using residual_first_uniform α u hα hk a
  · intro b _ hb
    simp [hb]
  · simp


def promoteLast : SymmetricPathAtom ≃
    Sym3 × (Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)) where
  toFun s := (s.2.2.1,s.2.1,s.1,s.2.2.2)
  invFun s := (s.2.2.1,s.2.1,s.1,s.2.2.2)

theorem residual_last_role_indicator (α : ℝ) (u : SymmetricPathAtom → ℝ) (hα : α < 1)
    (hk : ∀ s, ternaryPathMassThree s = α * symmetricAtomMass s + (1-α) * u s)
    (b : Sym3) :
    (∑ s : SymmetricPathAtom, if s.2.2.1 = b then u s else 0) = 1/3 := by
  calc
    _ = ∑ s : Sym3 × (Sym3 × Sym3 × (Triple Sym3 × Triple Sym3)),
          if s.1 = b then u (promoteLast.symm s) else 0 := by
      apply Fintype.sum_equiv promoteLast
      intro s
      rw [Equiv.symm_apply_apply]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp only [ite_true, Fintype.sum_prod_type, promoteLast, Equiv.symm_mk,
          Equiv.coe_fn_mk]
        simpa only [Fintype.sum_prod_type] using residual_last_uniform α u hα hk b
      · intro a _ ha
        simp [ha]
      · simp


def freezeOutside {I S : Type*} [DecidableEq I] (m : Finset I) (f : (I → S) → ℂ)
    (y : {i : I // i ∉ m} → S) (x : ↥m → S) : ℂ :=
  f ((maskWords m).symm (x,y))


noncomputable def uniformRestrictionSwapMean {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (f : (I → Sym3) → ℂ) : ℝ :=
  ∑ m : Finset I, mixtureMaskMass α m *
    ∑ y : {i : I // i ∉ m} → Sym3, outsideWeight m symUniform y *
      wordSwapEnergy symUniform (freezeOutside m f y) (freezeOutside m f y)

theorem mixture_role_swap_mean_eq {I : Type*} [Fintype I] [DecidableEq I]
    (α : ℝ) (u : SymmetricPathAtom → ℝ) (role : SymmetricPathAtom → Sym3)
    (hmarg : ∀ a, (∑ s : SymmetricPathAtom, if role s = a then u s else 0) = 1/3)
    (f : (I → Sym3) → ℂ) :
    (∑ b : MixtureIndex I SymmetricPathAtom,
      mixtureIndexMass α u b * wordSwapEnergy symUniform (restrictRole b role f) (restrictRole b role f)) =
      uniformRestrictionSwapMean α f := by
  unfold uniformRestrictionSwapMean
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  simp only [mixtureIndexMass, mul_assoc, ← Finset.mul_sum]
  congr 1
  let F (p : {i : I // i ∉ m} → Sym3) :=
    wordSwapEnergy symUniform (freezeOutside m f p) (freezeOutside m f p)
  have hrole (y : {i : I // i ∉ m} → SymmetricPathAtom) :
      restrictRole ⟨m,y⟩ role f = freezeOutside m f (fun i => role (y i)) := rfl
  simp_rw [hrole]
  change (∑ y : {i : I // i ∉ m} → SymmetricPathAtom,
    (∏ i, u (y i)) * F (fun i => role (y i))) =
      ∑ y, (outsideWeight m symUniform y) * F y
  rw [product_word_role_marginal]
  simp only [hmarg, outsideWeight, symUniform]



end Green17
end
-- Green17/LocalToProductWitness.lean
section
open scoped BigOperators
namespace Green17
open Classical

noncomputable def optionExpectedSwap {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (a : ℝ) (w : I → S → ℝ) (f : (I → S) → ℂ) : ℝ :=
  ∑ o : I → Option S, (∏ i, halfOutputMass (w i) a (o i)) *
    wordSwapEnergy (fun i : HalfActive o => w i.val) (halfActiveSlice o f) (halfActiveSlice o f)

theorem bernoulli_finset_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (a : ℝ) (w : I → S → ℝ) (F : FinsetRestriction I S → ℝ) :
    (∑ r : BernoulliRestriction I S, bernoulliRestrictionMass a w r *
      F (asFinsetRestriction r)) =
      ∑ m : Finset I, mixtureMaskMass a m *
        ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * F ⟨m,z⟩ := by
  rw [Fintype.sum_sigma]
  apply Fintype.sum_equiv (boolKeptEquiv I)
  intro b
  let E : {i : I // ¬b i = true} ≃ {i : I // i ∉ boolKeptFinset b} :=
    Equiv.subtypeEquivRight (fun i => not_congr (mem_boolKeptFinset b i).symm)
  let W (z : {i : I // i ∉ boolKeptFinset b} → S) :=
    outsideWeight (boolKeptFinset b) w z * F ⟨boolKeptFinset b,z⟩
  change _ = mixtureMaskMass a (boolKeptFinset b) * ∑ z, W z
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (wordReindex (S := S) E)
  intro z
  have hconst : (∏ i : I, if b i then a else 1-a) = mixtureMaskMass a (boolKeptFinset b) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, mixtureMaskMass, Finset.filter_not, boolKeptFinset]
  have hprod : outsideWeight (boolKeptFinset b) w (wordReindex E z) =
      ∏ i : {i : I // ¬b i = true}, w i.val (z i) :=
    wordReindex_prod E (fun i => w i.val) z
  have he : asFinsetRestriction (⟨b,z⟩ : BernoulliRestriction I S) =
    ⟨boolKeptFinset b, wordReindex E z⟩ := rfl
  simp only [W, bernoulliRestrictionMass, hconst, hprod, he, mul_assoc]


end Green17
end
