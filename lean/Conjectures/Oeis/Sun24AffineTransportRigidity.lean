import Mathlib
namespace SunSim

abbrev Vec := Fin 4 → ℚ
def F (a b : ℚ) := 577 * a^4 - 2 * a^2 * b^2 + b^4
def G (x : Vec) := F (x 0) (x 1) + 576 * ((x 2)^2 + (x 3)^2)
def P (a b u v : ℚ) := (577*a^3-a*b^2)*u + (b^3-a^2*b)*v

lemma nosq (a b : ℚ) (ha : a ≠ 0) (h : b^2 = 577 * a^2) : False := by
  have hs : (b/a)^2 = (577:ℚ) := by rw [div_pow,h]; field_simp
  have hr : ((b/a:ℚ):ℝ)^2 = 577 := by exact_mod_cast hs
  apply (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 577)).ne_rat |b/a|
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr]
  norm_num

lemma turn (a b u v : ℚ) (h : P a b u v = 0) (h' : P u v a b = 0)
    (hf : F a b ≠ 0) (hg : F u v ≠ 0) : a = 0 ∨ b = 0 := by
  let d := a*v-b*u
  have hu : F a b * u = -b*(b^2-a^2)*d := by
    unfold F d
    unfold P at h
    linear_combination a * h
  have hv : F a b * v = a*(577*a^2-b^2)*d := by
    unfold F d
    unfold P at h
    linear_combination b * h
  have hd : d ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hu hv
    rw [(mul_eq_zero.mp hu).resolve_left hf, (mul_eq_zero.mp hv).resolve_left hf] at hg
    norm_num [F] at hg
  have hz : P (F a b*u) (F a b*v) a b = 0 := by
    unfold P at *
    linear_combination (F a b)^3 * h'
  rw [hu,hv] at hz
  have he : 576*a*b*(577*a^4-b^4)*F a b*d^3 = 0 := by
    unfold P F at *
    linear_combination hz
  by_cases ha : a = 0
  · exact .inl ha
  by_cases hb : b = 0
  · exact .inr hb
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (pow_ne_zero 3 hd))).resolve_right hf)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
  exact (nosq (a^2) (b^2) (pow_ne_zero _ ha) (by linear_combination -hh)).elim

lemma binary (a b u v c : ℚ) (hc : c ≠ 0) (h1 : F a b = c) (h2 : F u v = 577*c)
    (hx : ∀ t : ℚ, F (a+t*u) (b+t*v) = c * F t 1) : ∃ q : ℚ, q ≠ 0 ∧ c = q^4 := by
  have ho : P a b u v = 0 := by
    have e := hx 1
    have f := hx (-1)
    have g := hx 2
    have h := hx (-2)
    unfold P F at *
    linear_combination e/6 - f/6 - g/48 + h/48
  have ho' : P u v a b = 0 := by
    have e := hx 1
    have f := hx (-1)
    have g := hx 2
    have h := hx (-2)
    unfold P F at *
    linear_combination g/48 - h/48 - e/24 + f/24
  rcases turn a b u v ho ho' (h1 ▸ hc) (h2 ▸ mul_ne_zero (by norm_num) hc) with ha | hb
  · subst a
    simp [F] at h1
    exact ⟨b,fun he => hc (by simp [← h1, he]),h1.symm⟩
  subst b
  simp [F] at h1
  have ha : a ≠ 0 := by intro he; exact hc (by simp [← h1, he])
  simp [P,ha] at ho
  subst u
  simp [F,← h1] at h2
  have h : v^2 = 577*a^2 := by
    have hh : (v^2)^2 = (577*a^2)^2 := by linear_combination h2
    nlinarith [sq_nonneg (v^2-577*a^2)]
  exact (nosq a v ha h).elim


lemma gv (x : Vec) (h : G x = 0) : x = 0 := by
  unfold G F at h
  have h0 : x 0 = 0 := by
    have h1 : (x 0)^2 = 0 := by
      nlinarith [sq_nonneg ((x 0)^2-(x 1)^2),sq_nonneg (x 2),sq_nonneg (x 3)]
    exact sq_eq_zero_iff.mp h1
  rw [h0] at h
  have h1 : x 1 = 0 := by
    have ha : (x 1)^2 = 0 := by nlinarith [sq_nonneg (x 2),sq_nonneg (x 3)]
    exact sq_eq_zero_iff.mp ha
  rw [h1] at h
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 3)]
  have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 2)]
  ext i; fin_cases i <;> assumption

lemma quart (x y : Vec) :
    G ((2:ℚ) • x + y) + G ((-2:ℚ) • x + y) - 4 * (G (x+y) + G (-x+y)) + 6 * G y =
      24*F (x 0) (x 1) := by
  simp only [G,F,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
  ring

lemma main (N M c : ℚ) (hc : c ≠ 0) (L : Vec →ₗ[ℚ] Vec) (v : Vec)
    (h : ∀ x, G (L x + v) - 576 * N = c * (G x - 576*M)) :
    ∃ q : ℚ, q ≠ 0 ∧ c = q ^ 4 ∧ N = q ^ 4 * M := by
  have e := h 0
  rw [map_zero, zero_add] at e
  have g0 : G 0 = 0 := by simp [G,F]
  have hi : Function.Injective L := by
    intro a b hab
    have ex := h (a-b)
    rw [map_sub,hab,sub_self,zero_add] at ex
    have hg : c * G (a-b) = 0 := by rw [g0] at e; linear_combination e-ex
    exact sub_eq_zero.mp (gv _ ((mul_eq_zero.mp hg).resolve_left hc))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi v
  have hneg : G (-x) = G x := by simp [G,F]; ring
  have hm := h (-x)
  have hp := h x
  rw [map_neg,hx,neg_add_cancel,g0,hneg] at hm
  rw [hx] at hp
  have hv : v + v = 0 := gv _ (by linear_combination hp - hm)
  have hvc : v = 0 := by
    ext i
    have ht := congrFun hv i
    simp only [Pi.add_apply, Pi.zero_apply] at ht ⊢
    linarith
  rw [hvc] at h e
  have hq (y : Vec) : F (L y 0) (L y 1) = c * F (y 0) (y 1) := by
    have ha := h ((2:ℚ) • y)
    have hb := h ((-2:ℚ) • y)
    have hd := h (-y)
    have ht := h y
    have qa := quart y 0
    have qb := quart (L y) 0
    simp only [map_smul,map_neg,add_zero] at ha hb hd ht qa qb
    linear_combination (ha+hb-4*hd-4*ht+6*e+c*qa-qb)/24
  let a : Vec := ![0,1,0,0]
  let b : Vec := ![1,0,0,0]
  have ha := hq a
  have hb := hq b
  rw [show F (a 0) (a 1) = 1 by norm_num [F,a],mul_one] at ha
  rw [show F (b 0) (b 1) = 577 by norm_num [F,b],mul_comm] at hb
  have ht (t : ℚ) : F (L a 0+t*L b 0) (L a 1+t*L b 1) = c * F t 1 := by
    have hm' := hq (a+t • b)
    rw [map_add,map_smul] at hm'
    simpa [a,b] using hm'
  obtain ⟨q,hq0,hqc⟩ := binary _ _ _ _ _ hc ha hb ht
  exact ⟨q,hq0,hqc,by rw [← hqc]; rw [g0] at e; linarith⟩
end SunSim


theorem sunRigid : (
by
  classical
  exact
    let G : ℚ → ℚ → ℚ → ℚ → ℚ := fun a b z w =>
      577 * a ^ 4 - 2 * a ^ 2 * b ^ 2 + b ^ 4 + 576 * (z ^ 2 + w ^ 2)
    ∀ (N N' : ℕ) (c : ℚ) (L : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) (v : Fin 4 → ℚ),
      1 ≤ N → 1 ≤ N' → c ≠ 0 →
      (∀ a b z w : ℚ,
        let u : Fin 4 → ℚ := L ![a, b, z, w] + v
        G (u 0) (u 1) (u 2) (u 3) - 576 * (N : ℚ) = c * (G a b z w - 576 * (N' : ℚ))) →
      ∃ q : ℚ, q ≠ 0 ∧ c = q ^ 4 ∧ (N : ℚ) = q ^ 4 * (N' : ℚ)
) := by
  intro G N M c L v _ _ hc h
  refine SunSim.main N M c hc L v ?_
  intro x
  have hxx : ![x 0,x 1,x 2,x 3] = x := by ext i; fin_cases i <;> rfl
  have hh := h (x 0) (x 1) (x 2) (x 3)
  dsimp only at hh
  rw [hxx] at hh
  exact hh

theorem Conjectures.Oeis.Sun24AffineTransportRigidity : (
by
  classical
  exact
    let G : ℚ → ℚ → ℚ → ℚ → ℚ := fun a b z w =>
      577 * a ^ 4 - 2 * a ^ 2 * b ^ 2 + b ^ 4 + 576 * (z ^ 2 + w ^ 2)
    ∀ (N N' : ℕ) (c : ℚ) (L : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)) (v : Fin 4 → ℚ),
      1 ≤ N → 1 ≤ N' → c ≠ 0 →
      (∀ a b z w : ℚ,
        let u : Fin 4 → ℚ := L ![a, b, z, w] + v
        G (u 0) (u 1) (u 2) (u 3) - 576 * (N : ℚ) = c * (G a b z w - 576 * (N' : ℚ))) →
      ∃ q : ℚ, q ≠ 0 ∧ c = q ^ 4 ∧ (N : ℚ) = q ^ 4 * (N' : ℚ)
) :=
  sunRigid
