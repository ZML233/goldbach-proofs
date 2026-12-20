import Conjectures.TriangleLogSaving.SI16V2.Finish

open Sixteen

theorem Conjectures.TriangleLogSaving.SI16V2 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (w : ℝ → ℝ) (D : ℕ → ℝ), (∀ order : ℕ, ContDiff ℝ order w) → w (1/2) = 1 →
 (∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x) → (∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0) →
 MonotoneOn w (Set.Icc 0 (1/2)) → AntitoneOn w (Set.Icc (1/2) 1) →
 (∀ j, 0 < D j) →
∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 →
∃ (c : ℝ) (K₀ : ℕ), 0 < c ∧ 100 ≤ K₀ ∧ ∀ (u T η : ℝ) (K : ℕ) (B : ℝ → ℝ),
 K₀ ≤ K → 0 < T → 0 ≤ η →
let X := (K:ℝ)/4
let J := Set.Icc u (u+T)
let W : ℝ → ℝ := fun y => w ((y-u)/T)
let Y : ℝ → ℝ := fun y => Real.exp (-deriv B y)
let s : ℝ → ℝ := fun y => 2*Real.pi*deriv Y y
(∀ order : ℕ, ContDiff ℝ order B) → (∀ y ∈ J, 5/7 ≤ s y ∧ s y ≤ 5/3) →
(∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j B y| ≤ D j*X^((1:ℤ)-(j:ℤ))) →
Y u = X → Y (u+T) = (1+δ)*X →
(∫ y in J, W y * Real.sqrt (s y)) ≤ (1+η)*(∫ y in J, W y) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let F : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 K, a n*e (-(Real.log n)*u)/(Real.sqrt n:ℂ)
let V := ∫ y in J, W y * ‖F y‖^2
0 < V →
let E := (∫ y in J, W y * ‖F y-e (B y)*star (F y)‖^2)/(2*V)
let μ := η + X/T^2 + 1/X + Real.sqrt (E*Real.log K)
(1/δ+Real.log X)*μ^(1/3:ℝ) ≤ c →
 ∃ τ : ℝ, |τ-u| ≤ 10*(K:ℝ) ∧
 (∑ p ∈ (Finset.Icc 2 K).filter Nat.Prime, (1-(a p*e (-τ*Real.log p)).re)/(p:ℝ))
   ≤ Real.log (1/δ)+2*Real.log (Real.log K/Real.log X)+C) := by
  intro e w D hw hmid hpos hout hinc hdec hD
  have hwin : Window w := ⟨hw,hmid,hpos,hout,hinc,hdec⟩
  obtain ⟨C,hC,hbound⟩ := hwin.bound hD
  refine ⟨C,hC,?_⟩
  intro δ hd hd'
  obtain ⟨c,X₀,hc,h₀,h⟩ := hbound δ hd hd'
  refine ⟨c,max 100 ⌈4*X₀⌉₊,hc,le_max_left _ _,?_⟩
  intro u T η K B hK hT hη X J W Y s hB hs hj hu hv hm a ha hmul F V hV err μ hsmall
  have h₁ : 4*X₀ ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.mpr (max_le_iff.mp hK).2)
  have hk : (K:ℝ) = 4*X := by unfold X; ring
  have hx : X₀ ≤ X := by linarith only [h₁,hk]
  have hx' : 1 < X := by linarith only [hx,h₀]
  have hxp : 0 < X := zero_lt_one.trans hx'
  have htop : Y (u+T) ≤ 2*X := by
    rw [hv]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd']) hxp.le
  have hsw : Sweep D X δ u T B :=
    ⟨⟨hxp,hT,hB,hs,hj,hu.ge,htop⟩,hd,hd',hu,hv⟩
  have ev : V = energy W F := hwin.restrict u hT (fun y => ‖F y‖^2)
  have ed : (∫ y in J, W y * ‖F y-e (B y)*star (F y)‖^2) =
      energy W (defect B K a) :=
    hwin.restrict u hT (fun y => ‖F y-e (B y)*star (F y)‖^2)
  rw [ev] at hV
  unfold μ err at hsmall
  rw [ed,ev] at hsmall
  obtain ⟨τ,ht,hpd⟩ := h hx hk hsw hη hm (a := a) ⟨ha,hmul⟩ hV hsmall
  refine ⟨τ,ht,?_⟩
  have hδ : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((one_le_div hd).mpr (by linarith only [hd']))
  have hl : 0 ≤ Real.log (Real.log K/Real.log X) := Real.log_nonneg ((one_le_div (Real.log_pos hx')).mpr
    (Real.log_le_log hxp (show X ≤ (K:ℝ) by linarith only [hk,hxp])))
  exact hpd.trans (le_add_of_nonneg_left (add_nonneg hδ (mul_nonneg (by norm_num) hl)))
