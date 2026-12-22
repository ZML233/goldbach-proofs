import Conjectures.Kourovka.LaurentElementaryGeneration.FareyScales
import Conjectures.Kourovka.LaurentElementaryGeneration.FareyEval

noncomputable section
namespace LaurentSteps.Farey
open Matrix

variable {S : Set F} {s x : F} {z : ℚ} {j : ℕ}

theorem all_scales (h : Low S s)
    (hpr : ∀ p : ℕ, p.Prime → p < j → ∃ y : F, Fits S s (diag₁ y) (d₁ p))
    (i : ℕ) (hi : 0 < i) (hij : i < j) : ∃ y : F, Fits S s (diag₁ y) (d₁ i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi₁ : i = 1
    · subst i
      refine ⟨1,?_⟩
      rw [Nat.cast_one,one_d₁,diag₁_one,← lift_one]
      exact Fits.fixed h (by simp)
    obtain ⟨p,hp,q,hq⟩ := Nat.exists_prime_and_dvd hi₁
    have hq₀ : 0 < q := by
      by_contra! he
      have : q = 0 := by omega
      simp [this] at hq
      omega
    have hp₁ := hp.one_lt
    have hqi : q < i := by rw [hq]; nlinarith
    have hpi : p ≤ i := by rw [hq]; nlinarith
    obtain ⟨u,hu⟩ := hpr p hp (by omega)
    obtain ⟨v,hv⟩ := ih q hqi hq₀ (by omega)
    have c := Fits.mul h.nz hu hv (det_d₁ (by omega))
    rw [d₁_mul,diag₁_mul,← Nat.cast_mul,← hq] at c
    exact ⟨_,c⟩

theorem move_to_axis (h : Low S s) (hx : x ∈ S) {a : ℤ} (he : x = a*s + j)
    (hj : 1 < j)
    (hpr : ∀ p : ℕ, p.Prime → p < j → ∃ y : F, Fits S s (diag₁ y) (d₁ p)) :
    Fits S s (diag₁ x) (d₁ j) := by
  have hj₀ : 0 < j := by omega
  suffices step : ∀ n : ℕ, ∀ V : I₂, (V 0 1).natAbs = n → IsUnit V.det →
      Carries S s (diag₁ x) (d₁ j) V from fun V hv => step _ V rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hv hV
    by_cases hv₀ : V 0 1 = 0
    · intro P hp hz
      have hl : P 0 1 = 0 := by
        rw [mul_assoc] at hz
        have hn : (d₁ j * V).det ≠ 0 := by
          rw [det_mul]
          exact mul_ne_zero (det_d₁ (by omega)) hV.ne_zero
        exact lower_cancel hn (lower_mul (by simp [d₁]) hv₀) hz
      rw [inside_mul h.nz, inside_mul h.nz, inside_diag h.nz]
      exact ((h.tri hp hl).mul (Gen.pos hx)).mul (h.tri hV hv₀)
    obtain ⟨i,q,hi,hij,hq⟩ := small_shear hj hv₀ (V 1 1)
    obtain ⟨y,hy⟩ := all_scales h hpr i hi hij
    have g := Move.mul h.nz (Move.bottom h he q) (Move.scale h hi hy)
    let K := L (j*q) * d₂ i
    have hk : (K*V) 1 1 = (i:ℤ) * V 1 1 + (j:ℤ)*q * V 0 1 := by
      simp [K,L,d₂,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
    have hk₀ : (K*V) 0 1 = V 0 1 := by simp [K,L,d₂,Matrix.mul_apply,Fin.sum_univ_two]
    rw [← hk] at hq
    by_cases hz : (K*V) 1 1 = 0
    · apply Move.take h hj₀ hV g W_unit
      · rw [mul_assoc]
        change (W * (K*V)) 0 1 = 0
        simpa [W,Matrix.mul_apply,Fin.sum_univ_two] using hz
      · rw [Matrix.inv_eq_right_inv W_sq]
        exact axis_swap h hx hj₀
    obtain ⟨r,hr⟩ := mod_reduce hz (V 0 1)
    let B := U r * K
    have g' : Move S s x j B := Move.mul h.nz (Move.top h he r) g
    have lt : ((B * V) 0 1).natAbs < n := by
      have hd : (B * V) 0 1 = V 0 1 + r * (K*V) 1 1 := by
        rw [show B = U r * K from rfl, mul_assoc]
        rw [Matrix.mul_apply,Fin.sum_univ_two,hk₀]
        simp [U]
      rw [hd,← hv]
      refine lt_of_lt_of_le hr ?_
      rwa [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
    by_cases hzero : (B*V) 0 1 = 0
    · apply Move.take h hj₀ hV g' (show IsUnit (1 : I₂).det by simp)
      · rwa [one_mul]
      · rw [inv_one]
        exact axis_one h hx
    obtain ⟨R,hR,h₀⟩ := center (B*V)
    have lr := Int.natAbs_le_of_dvd_ne_zero (center_dvd hR h₀) hzero
    rw [← mul_assoc] at h₀
    exact Move.take h hj₀ hV g' hR h₀ (ih _ (lt_of_le_of_lt lr lt) _ rfl (int_inv_unit hR))

def Levels (S : Set F) (s : F) : Prop :=
  ∀ x ∈ S, ∃ (a : ℤ) (j : ℕ), 0 < j ∧ x = a*s + j ∧
    ∀ p : ℕ, p.Prime → p < j → ∃ (y : F) (b : ℤ), y ∈ S ∧ y = b*s + p

theorem value_form (hz : Value z s 0) (a : ℤ) (j : ℕ) : Value z (a*s+j) (j:ℚ) := by
  simpa using ((Value.int z a).mul hz).sum (Value.int z (j:ℤ))

theorem levels_pos (h : Low S s) (hz : Value z s 0) (hl : Levels S s)
    (j : ℕ) (x : F) (hx : x ∈ S) (hxz : Value z x (j:ℚ)) :
    Fits S s (diag₁ x) (d₁ j) := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    obtain ⟨a,k,hk,e,pr⟩ := hl x hx
    have hk' : j = k := by
      rw [e] at hxz
      exact_mod_cast (hxz.unique (value_form hz a k))
    subst k
    by_cases hj : j = 1
    · subst j
      let T : Set F := {x,1+s}
      have st : T ⊆ S := by
        intro y hy
        rcases hy with rfl|hy
        · exact hx
        · obtain rfl : y = 1+s := hy
          exact h.basic
      have h₁ : FirstLevel T s := by
        refine ⟨h.nz,fun y hy => h.units y (st hy),by simp [T],?_⟩
        intro y hy
        rcases hy with rfl|hy
        · exact ⟨a, by simpa using e⟩
        · obtain rfl : y = 1+s := hy
          exact ⟨1,by simp [add_comm]⟩
      rw [Nat.cast_one]
      exact (Fits.positive h₁ (by simp [T] : x ∈ T)).mono st
    apply move_to_axis h hx e (by omega)
    intro p hp hpj
    obtain ⟨y,b,hy,ey⟩ := pr p hp hpj
    exact ⟨y,ih p hpj y hy (by rw [ey]; exact value_form hz b p)⟩

theorem levels_compatible (h : Low S s) (hz : Value z s 0) (hl : Levels S s)
    {M : R₂} (g : Gen S M) :
    ∃ A : I₂, A.det ≠ 0 ∧ Project z M A ∧ Fits S s M A := by
  induction g with
  | fixed A hu => exact ⟨A,hu.ne_zero,Project.fixed _ _,Fits.fixed h hu⟩
  | @pos x hx =>
    obtain ⟨a,j,hj,e,_⟩ := hl x hx
    have hv : Value z x (j:ℚ) := by rw [e]; exact value_form hz a j
    exact ⟨d₁ j,det_d₁ (by omega),Project.diag (by simpa using hv),
      levels_pos h hz hl _ _ hx hv⟩
  | @neg x hx =>
    obtain ⟨a,j,hj,e,_⟩ := hl x hx
    have hv : Value z x (j:ℚ) := by rw [e]; exact value_form hz a j
    have h₀ : (j:ℤ) ≠ 0 := by omega
    exact ⟨d₂ j,det_d₂ h₀,Project.inverse_diag (by simpa using hv) h₀,
      Fits.inv_scale h h₀ hx (levels_pos h hz hl _ _ hx hv)⟩
  | mul _ _ ih jh =>
    obtain ⟨A,ha,ea,fa⟩ := ih
    obtain ⟨B,hb,eb,fb⟩ := jh
    exact ⟨A*B,by rw [det_mul]; exact mul_ne_zero ha hb,ea.mul eb,Fits.mul h.nz fa fb hb⟩

end LaurentSteps.Farey
