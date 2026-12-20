import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.Hpz28mShiftRadius : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      let g := fun i => H i i - ∑ j ∈ Finset.univ.erase i, |H i j|
      (∀ i, 0 ≤ g i) →
      ∀ (L U : Fin n → ℤ) (b c : Fin n → ℚ) (R : ℕ),
      (∀ i, |c i - b i| ≤ 2 * (R : ℚ) * g i) →
      let ok := fun x : Fin n → ℤ => ∀ i, L i ≤ x i ∧ x i ≤ U i
      let q := fun (a : Fin n → ℚ) (x : Fin n → ℤ) => (∑ i, a i * (x i : ℚ)) +
        ∑ i, ∑ j, (x i : ℚ) * H i j * (x j : ℚ)
      ∀ x, ok x → (∀ y, ok y → q b x ≤ q b y) →
      ∃ z, ok z ∧ (∀ i, |z i - x i| ≤ (R : ℤ)) ∧
        ∀ y, ok y → q c z ≤ q c y) := by
  classical
  intro n H hsym g hg L U b c R hnoise ok q x hx hxopt
  let B := (i : Fin n) → ↥(Finset.Icc (L i) (U i))
  let f : B → Fin n → ℤ := fun p i => (p i).val
  have liftB (p : Fin n → ℤ) (hp : ok p) : ∃ t : B, f t = p :=
    ⟨fun i => ⟨p i, Finset.mem_Icc.mpr (hp i)⟩, rfl⟩
  obtain ⟨tx, htx⟩ := liftB x hx
  obtain ⟨ty, hty, hopt⟩ := Finset.exists_min_image (Finset.univ : Finset B) (fun p => q c (f p))
    ⟨tx, Finset.mem_univ _⟩
  let y := f ty
  have hy : ok y := fun i => Finset.mem_Icc.mp (ty i).property
  have hyopt (p : Fin n → ℤ) (hp : ok p) : q c y ≤ q c p := by
    obtain ⟨t,rfl⟩ := liftB p hp
    exact hopt t (Finset.mem_univ _)
  let v := fun i => min (R : ℤ) (max (-(R : ℤ)) (y i-x i))
  let z := fun i => x i+v i
  let w := fun i => y i-z i
  let u := fun i => x i+w i
  have casesV (i : Fin n) :
      (v i = (R : ℤ) ∧ (R : ℤ) ≤ y i-x i) ∨
      (v i = -(R : ℤ) ∧ y i-x i ≤ -(R : ℤ)) ∨
      (v i = y i-x i ∧ -(R : ℤ) ≤ y i-x i ∧ y i-x i ≤ (R : ℤ)) := by
    by_cases h₁ : (R : ℤ) ≤ y i-x i
    · exact Or.inl ⟨by dsimp [v]; rw [max_eq_right (by omega),min_eq_left h₁],h₁⟩
    by_cases h₂ : y i-x i ≤ -(R : ℤ)
    · exact Or.inr (Or.inl ⟨by dsimp [v]; rw [max_eq_left h₂,min_eq_right (by omega)],h₂⟩)
    · exact Or.inr (Or.inr ⟨by dsimp [v]; rw [max_eq_right (by omega),min_eq_right (by omega)],by omega,by omega⟩)
  have hv (i : Fin n) : |v i| ≤ (R : ℤ) := by
    apply abs_le.mpr
    rcases casesV i with h|h|h <;> omega
  have hz : ok z := by
    intro i
    have h₁ := hx i
    have h₂ := hy i
    dsimp [z]
    rcases casesV i with h|h|h <;> omega
  have hu : ok u := by
    intro i
    have h₁ := hx i
    have h₂ := hy i
    dsimp [u,w,z]
    rcases casesV i with h|h|h <;> omega
  have hvq (i : Fin n) : |(v i : ℚ)| ≤ (R : ℚ) := by exact_mod_cast hv i
  have align (i : Fin n) : (w i : ℚ)*(v i : ℚ) = |(w i : ℚ)| *(R : ℚ) := by
    have hint : w i*v i = |w i| *(R : ℤ) := by
      rcases casesV i with ⟨h,hd⟩|⟨h,hd⟩|⟨h,_,_⟩
      · rw [h,abs_of_nonneg (by dsimp [w,z]; omega)]
      · rw [h,abs_of_nonpos (by dsimp [w,z]; omega)]
        ring
      · have hw : w i = 0 := by dsimp [w,z]; omega
        simp [hw]
    exact_mod_cast hint
  refine ⟨z,hz,fun i => by simpa [z, add_sub_cancel_left] using hv i,?_⟩
  have elem (i j : Fin n) :
      -|(w i : ℚ)| * (R : ℚ) * |H i j| ≤ (w i : ℚ)*H i j*(v j : ℚ) := by
    have hh := mul_le_mul_of_nonneg_left (hvq j) (abs_nonneg ((w i : ℚ)*H i j))
    have h := neg_abs_le ((w i : ℚ)*H i j*(v j : ℚ))
    rw [abs_mul, abs_mul] at h
    rw [abs_mul] at hh
    linarith only [h,hh, show -|(w i : ℚ)| * (R : ℚ) * |H i j| = -(|(w i : ℚ)| * |H i j| * (R : ℚ)) by ring]
  have charge (i : Fin n) : 0 ≤ (w i : ℚ)*(c i-b i) + 2*(∑ j, (w i : ℚ)*H i j*(v j : ℚ)) := by
    have off := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => elem i j)
    rw [← Finset.mul_sum] at off
    have row := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => (w i : ℚ)*H i j*(v j : ℚ)) (Finset.mem_univ i)
    have dia : (w i : ℚ)*H i i*(v i : ℚ) = |(w i : ℚ)| *(R : ℚ)*H i i := by
      calc
        _ = ((w i : ℚ)*(v i : ℚ))*H i i := by ring
        _ = _ := by rw [align]
    rw [dia] at row
    have noise := neg_abs_le ((w i : ℚ)*(c i-b i))
    rw [abs_mul] at noise
    have nn := mul_le_mul_of_nonneg_left (hnoise i) (abs_nonneg (w i : ℚ))
    dsimp [g] at nn
    linarith only [off,row,noise,nn,
      show |(w i : ℚ)| *(2*(R : ℚ)*(H i i-∑ j ∈ Finset.univ.erase i,|H i j|)) =
        2*(|(w i : ℚ)| *(R : ℚ)*H i i + (-|(w i : ℚ)| *(R : ℚ))*(∑ j ∈ Finset.univ.erase i,|H i j|)) by ring]
  have margin := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n))) (fun i _ => charge i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at margin
  have splitQ (a : Fin n → ℚ) (p d : Fin n → ℤ) :
      q a (fun i => p i + d i) = q a p + q (fun _ => 0) d +
        (∑ i, (d i : ℚ)*a i) + 2*(∑ i, ∑ j, (d i : ℚ)*H i j*(p j : ℚ)) := by
    have hswap : (∑ i, ∑ j, (p i : ℚ)*H i j*(d j : ℚ)) =
        ∑ i, ∑ j, (d i : ℚ)*H i j*(p j : ℚ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsym j i]
      ring
    dsimp [q]
    simp only [Int.cast_add, add_mul, mul_add, zero_mul, Finset.sum_const_zero, zero_add]
    simp only [Finset.sum_add_distrib]
    rw [hswap]
    have hlin : (∑ i, a i*(d i : ℚ)) = ∑ i, (d i : ℚ)*a i :=
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hlin]
    ring
  have zplus : (fun i => z i+w i) = y := by funext i; dsimp [w]; omega
  have e₁ := splitQ c z w
  rw [zplus] at e₁
  have e₂ := splitQ b x w
  change q b u = _ at e₂
  have e₃ : (∑ i, (w i : ℚ)*c i) - (∑ i, (w i : ℚ)*b i) =
      ∑ i, (w i : ℚ)*(c i-b i) := by simp [mul_sub,Finset.sum_sub_distrib]
  have e₄ : (∑ i, ∑ j, (w i : ℚ)*H i j*(z j : ℚ)) =
      (∑ i, ∑ j, (w i : ℚ)*H i j*(x j : ℚ)) + (∑ i, ∑ j, (w i : ℚ)*H i j*(v j : ℚ)) := by
    simp only [z,Int.cast_add,mul_add,Finset.sum_add_distrib]
  have huopt := hxopt u hu
  intro p hp
  exact (show q c z ≤ q c y by linarith only [e₁,e₂,e₃,e₄,margin,huopt]).trans (hyopt p hp)
