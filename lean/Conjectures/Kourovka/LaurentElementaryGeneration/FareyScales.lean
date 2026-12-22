import Conjectures.Kourovka.LaurentElementaryGeneration.FareyTransport

noncomputable section
namespace LaurentSteps.Farey
open Matrix

variable {S : Set F} {s x : F} {A B : I₂} {j : ℕ}

theorem det_d₁ {a : ℤ} (ha : a ≠ 0) : (d₁ a).det ≠ 0 := by
  simpa [d₁,det_fin_two]
theorem det_d₂ {a : ℤ} (ha : a ≠ 0) : (d₂ a).det ≠ 0 := by
  simpa [d₂,det_fin_two]

theorem Low.single (h : Low S s) : FirstLevel {1+s} s where
  nz := h.nz
  units := fun _ hx => h.units _ (Set.singleton_subset_iff.mpr h.basic hx)
  basic := rfl
  forms := by
    intro y hy
    obtain rfl : y = 1+s := hy
    exact ⟨1,by simp [add_comm]⟩

theorem Low.translation (h : Low S s) (a b : ℤ) :
    Fits S s (up (a*s + b)) (U b) := by
  have hs : {1+s} ⊆ S := Set.singleton_subset_iff.mpr h.basic
  have g : Fits S s (up (a*s)) 1 := by
    apply Fits.baseline h
    intro H hH
    exact gen_mono hs (acts_up_int h.nz h.single.units hH (first_all h.single H hH).top a)
  have p := Fits.mul h.nz g (Fits.fixed h (U_unit b)) (U_unit b).ne_zero
  rw [lift_U, up_mul, one_mul] at p
  exact p

theorem Fits.mirror {M : R₂} (h : Low S s) (g : Fits S s M A)
    (hd : A.det ≠ 0) : Fits S s (swap*M*swap) (W*A*W) := by
  rw [← lift_W]
  exact Fits.mul h.nz (Fits.mul h.nz (Fits.fixed h W_unit) g hd)
    (Fits.fixed h W_unit) W_unit.ne_zero

theorem Low.lower_translation (h : Low S s) (a b : ℤ) :
    Fits S s (lo (a*s + b)) (L b) := by
  have p := (h.translation a b).mirror h (U_unit b).ne_zero
  have e : W * U b * W = L b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W,U,L]
  rw [swap_up, e] at p
  exact p

theorem Fits.swap_scale {i : ℤ} (h : Low S s) (hi : i ≠ 0)
    (g : Fits S s (diag₁ x) (d₁ i)) : Fits S s (diag₂ x) (d₂ i) := by
  have p := g.mirror h (det_d₁ hi)
  have e : W * d₁ i * W = d₂ i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [W,d₁,d₂]
  rw [swap_diag₁, e] at p
  exact p

theorem Fits.inv_scale {i : ℤ} (h : Low S s) (hi : i ≠ 0) (hx : x ∈ S)
    (g : Fits S s (diag₁ x) (d₁ i)) : Fits S s (diag₁ x⁻¹) (d₂ i) := by
  have p : Fits S s (x⁻¹ • (1 : R₂)) 1 :=
    Fits.baseline h (fun _ hu => acts_scalar h.nz hu (Gen.neg hx))
  have k := Fits.mul h.nz p (g.swap_scale h hi) (det_d₂ hi)
  have e : (x⁻¹ • (1 : R₂)) * diag₂ x = diag₁ x⁻¹ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [diag₂,diag₁,h.units _ hx]
  rw [e,one_mul] at k
  exact k

def Move (S : Set F) (s x : F) (j : ℕ) (K : I₂) : Prop :=
  ∃ (J : I₂) (k l : R₂), K.det ≠ 0 ∧ J.det ≠ 0 ∧ Fits S s k K ∧ Fits S s l J ∧
    diag₁ x * k = l * diag₁ x ∧ d₁ j * K = J * d₁ j

theorem Move.mul (hs : s ≠ 0) (h₁ : Move S s x j A) (h₂ : Move S s x j B) :
    Move S s x j (A * B) := by
  obtain ⟨P,k,l,ha,hp,hk,hl,hf,hi⟩ := h₁
  obtain ⟨Q,m,n,hb,hq,hm,hn,hg,hj⟩ := h₂
  refine ⟨P*Q,k*m,l*n,?_,?_,Fits.mul hs hk hm hb,Fits.mul hs hl hn hq,?_,?_⟩
  · rw [det_mul]; exact mul_ne_zero ha hb
  · rw [det_mul]; exact mul_ne_zero hp hq
  · rw [← mul_assoc, hf, mul_assoc, hg, mul_assoc]
  · rw [← mul_assoc, hi, mul_assoc, hj, mul_assoc]

theorem Move.top (h : Low S s) {a : ℤ} (hx : x = a*s + j) (q : ℤ) :
    Move S s x j (U q) := by
  have f := Fits.fixed h (U_unit q)
  rw [lift_U] at f
  have g := h.translation (a*q) (j*q)
  have e : (↑(a*q):F) * s + (↑((j:ℤ)*q):F) = x*q := by rw [hx]; push_cast; ring
  rw [e] at g
  refine ⟨U (j*q),_,_,(U_unit _).ne_zero,(U_unit _).ne_zero,f,g,?_,?_⟩
  · ext i k; fin_cases i <;> fin_cases k <;> simp [diag₁, up]
  · ext i k; fin_cases i <;> fin_cases k <;> simp [d₁, U]

theorem Move.bottom (h : Low S s) {a : ℤ} (hx : x = a*s + j) (q : ℤ) :
    Move S s x j (L (j*q)) := by
  have f := Fits.fixed h (L_unit q)
  rw [lift_L] at f
  have g := h.lower_translation (a*q) (j*q)
  have e : (↑(a*q):F) * s + (↑((j:ℤ)*q):F) = x*q := by rw [hx]; push_cast; ring
  rw [e] at g
  refine ⟨L q,_,_,(L_unit _).ne_zero,(L_unit _).ne_zero,g,f,?_,?_⟩
  · ext i k; fin_cases i <;> fin_cases k <;> simp [diag₁, lo, mul_comm]
  · ext i k; fin_cases i <;> fin_cases k <;> simp [d₁, L, mul_comm]

theorem Move.scale (h : Low S s) {i : ℕ} {y : F}
    (hi : 0 < i) (g : Fits S s (diag₁ y) (d₁ i)) :
    Move S s x j (d₂ i) := by
  have hi₀ : (i:ℤ) ≠ 0 := by omega
  have p := g.swap_scale h hi₀
  refine ⟨d₂ i,_,_,det_d₂ hi₀,det_d₂ hi₀,p,p,?_,?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [diag₁,diag₂]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [d₁,d₂]

theorem Move.take {V R : I₂} (h : Low S s) (hj : 0 < j) (hV : IsUnit V.det)
    (g : Move S s x j A) (hR : IsUnit R.det) (hr : (R*A*V) 0 1 = 0)
    (hc : Carries S s (diag₁ x) (d₁ j) R⁻¹) :
    Carries S s (diag₁ x) (d₁ j) V := by
  obtain ⟨P,k,l,_,_,hk,hl,hf,hi⟩ := g
  exact shift h (det_d₁ (by omega)) hV hk hl hf hi hR hr hc

theorem axis_one (h : Low S s) (hx : x ∈ S) :
    Carries S s (diag₁ x) (d₁ j) 1 := by
  intro A ha h₀
  rw [mul_one] at h₀
  have he : A 0 1 = 0 := by
    simpa [d₁,Matrix.mul_apply,Fin.sum_univ_two] using h₀
  rw [lift_one,mul_one,inside_mul h.nz,inside_diag h.nz]
  exact (h.tri ha he).mul (Gen.pos hx)

theorem axis_swap (h : Low S s) (hx : x ∈ S) (hj : 0 < j) :
    Carries S s (diag₁ x) (d₁ j) W := by
  intro A ha h₀
  have hz : (A*W) 0 1 = 0 := by
    have hj' : j ≠ 0 := by omega
    simpa [d₁,W,Matrix.mul_apply,Fin.sum_univ_two,hj'] using h₀
  have k := h.tri (int_mul_unit ha W_unit) hz
  have e : diag₁ x * swap = swap * diag₂ x := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [diag₁,diag₂,swap]
  have f : inside s (diag₂ x) = diag₂ x := by
    rw [inside, diag₂_mul,diag₂_mul, mul_comm s, mul_assoc, mul_inv_cancel₀ h.nz, mul_one]
  rw [lift_W,mul_assoc,e,← mul_assoc,← lift_W,← lift_mul,inside_mul h.nz,f]
  exact k.mul (gen_swap (Gen.pos hx))

end LaurentSteps.Farey
