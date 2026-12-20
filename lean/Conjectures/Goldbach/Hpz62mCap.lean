import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz62mCap : (by
  classical
  exact
    ∀ (n : ℕ) (x y : ℕ → ℚ) (e : ℚ), 2 ≤ n → 0 ≤ e →
      let I := Finset.range n
      (∀ i ∈ I, x i < y i) → (∀ i : ℕ, i+1 < n → y i < x (i+1)) →
      let D := y (n-1) - x 0
      let G := ∑ i ∈ I, (y i - x i)
      let B := max (1 / (n : ℚ)) ((D-e)/(n*D-G))
      let ok := fun b : ℚ => ∃ p q : ℕ → ℚ,
        (∀ i ∈ I, 0 ≤ p i ∧ p i ≤ b ∧ 0 ≤ q i ∧ q i ≤ b) ∧
        (∑ i ∈ I, p i) = 1 ∧ (∑ i ∈ I, q i) = 1 ∧
        |∑ i ∈ I, (q i * y i - p i * x i)| ≤ e
      ok B ∧ ∀ b : ℚ, ok b → B ≤ b) := by
  classical

  intro n x y e hn he I xy sep D G B ok
  have ident (p q : ℕ → ℚ) (b : ℚ) (hp : (∑ i ∈ I, p i) = 1) (hq : (∑ i ∈ I, q i) = 1) :
      (∑ i ∈ I, (b-p i)*(x i-x 0)) + (∑ i ∈ I, (b-q i)*(y (n-1)-y i)) =
        b*(n*D-G)-D+(∑ i ∈ I, (q i*y i-p i*x i)) := by
    have c : I.card = n := Finset.card_range _
    unfold D G
    simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,c,hp,hq]
    ring
  have nn : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
  have pn : (0:ℚ) < n := by linarith
  have z : 0 ∈ I := Finset.mem_range.mpr (by omega)
  have w : n-1 ∈ I := Finset.mem_range.mpr (by omega)
  have mono (j k : ℕ) (h : j ≤ k) (hk : k < n) : x j ≤ x k ∧ y j ≤ y k := by
    induction k, h using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k _ ih =>
      have a := ih (by omega)
      have l := xy k (Finset.mem_range.mpr (by omega))
      have u := xy (k+1) (Finset.mem_range.mpr hk)
      have t := sep k hk
      exact ⟨a.1.trans (l.trans t).le,a.2.trans (t.trans u).le⟩
  have ds : 0 < D := sub_pos.mpr ((xy 0 z).trans_le (mono 0 (n-1) (by omega) (by omega)).2)
  have g0 : 0 ≤ G := Finset.sum_nonneg fun i h => sub_nonneg.mpr (xy i h).le
  have recu (k : ℕ) (hk : k < n) : (∑ i ∈ Finset.range (k+1), (y i-x i)) ≤ y k-x 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega),sep k hk]
  have gd : G ≤ D := by
    have a := recu (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at a
    exact a
  have den : 0 < n*D-G := by nlinarith
  have lower : 1 ≤ B*n := (div_le_iff₀ pn).mp (le_max_left _ _)
  have upper : D-e ≤ B*(n*D-G) := (div_le_iff₀ den).mp (le_max_right _ _)
  have bp : 0 ≤ B := (div_nonneg zero_le_one pn.le).trans (le_max_left _ _)
  have bd : B*(n*D-G) ≤ D := by
    apply (le_div_iff₀ den).mp
    unfold B
    exact max_le ((div_le_div_iff₀ pn den).mpr (by linarith)) (div_le_div_of_nonneg_right (by linarith) den.le)
  have small : n*B-1 ≤ B := by
    apply le_of_mul_le_mul_right _ ds
    nlinarith [mul_le_mul_of_nonneg_left gd bp]
  constructor
  · let P := fun k i : ℕ => B - (if i = k then (n:ℚ)*B-1 else 0)
    have mass (k) (m : k ∈ I) : (∑ i ∈ I, P k i) = 1 := by
      simp [P,Finset.sum_sub_distrib,m,show I.card = n from Finset.card_range _,nsmul_eq_mul]
    have lim (k i) : 0 ≤ P k i ∧ P k i ≤ B := by
      unfold P
      split <;> constructor <;> linarith
    refine ⟨P 0,P (n-1),fun i _ => ⟨(lim 0 i).1,(lim 0 i).2,lim _ i⟩,mass _ z,mass _ w,?_⟩
    have l : (∑ i ∈ I, (B-P 0 i)*(x i-x 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = 0 <;> simp [P,h]
    have r : (∑ i ∈ I, (B-P (n-1) i)*(y (n-1)-y i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = n-1 <;> simp [P,h]
    have eq := ident _ _ B (mass _ z) (mass _ w)
    rw [l,r] at eq
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rintro b ⟨p,q,h,hp,hq,err⟩
  apply max_le
  · have l := Finset.sum_le_sum (s := I) (fun i m => (h i m).2.1)
    rw [hp,Finset.sum_const,show I.card = n from Finset.card_range _,nsmul_eq_mul] at l
    exact (div_le_iff₀ pn).mpr (by linarith)
  apply (div_le_iff₀ den).mpr
  have a : 0 ≤ ∑ i ∈ I, (b-p i)*(x i-x 0) := by
    apply Finset.sum_nonneg
    intro i m
    exact mul_nonneg (sub_nonneg.mpr (h i m).2.1) (sub_nonneg.mpr (mono 0 i (Nat.zero_le _) (Finset.mem_range.mp m)).1)
  have u : 0 ≤ ∑ i ∈ I, (b-q i)*(y (n-1)-y i) := by
    apply Finset.sum_nonneg
    intro i m
    have t := Finset.mem_range.mp m
    exact mul_nonneg (sub_nonneg.mpr (h i m).2.2.2) (sub_nonneg.mpr (mono i (n-1) (by omega) (by omega)).2)
  linarith [ident p q b hp hq,(abs_le.mp err).2]
