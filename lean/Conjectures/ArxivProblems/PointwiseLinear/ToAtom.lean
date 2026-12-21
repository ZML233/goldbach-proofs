import Conjectures.ArxivProblems.PointwiseLinear.LawTools
import Conjectures.ArxivProblems.PointwiseLinear.PiLaw
import Conjectures.ArxivProblems.PointwiseLinear.Spectrum

noncomputable section
open Filter
open scoped Classical
namespace Multi

/- Lift the cyclic averaged test to an integer atom, generalizing our
three-direction argument. Each coordinate is translated separately
as in the finite averaging step of Qiu, Hexagon 2612.03576v1, §3. -/
private def liftedChar {p : ℕ} [Fact p.Prime] (k : ZMod p) : AddChar ℤ Circle where
  toFun n := ZMod.toCircle (k * (n : ZMod p))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [Int.cast_add, mul_add, AddChar.map_add_eq_mul]

private theorem test_shift {p : ℕ} [Fact p.Prime] {R ρ : ℝ} (hR : 2 ≤ R)
    (F : Finset (ZMod p)) (K : Box p) (hk : K.cost R) (hs : K.Γ ⊆ F) (hr : 0 ≤ ρ)
    (s : ℤ) (h : SmallPhase (F.image liftedChar) s ρ) :
    (K.ν.shift s).Close K.ν (Real.exp (R^10) * ρ) := by
  apply (box_close K hR hk s).mono
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Finset.sup'_le
  intro i hi
  rcases Finset.mem_insert.mp hi with h0 | hΓ
  · subst i
    simpa using hr
  · have he := h (liftedChar i) (Finset.mem_image_of_mem liftedChar (hs hΓ))
    have hc : (liftedChar i s : ℂ) = ZMod.stdAddChar (i*(s:ZMod p)) := rfl
    rw [hc] at he
    exact he

private theorem test_budget {R : ℝ} (hR : 2 ≤ R) :
    R ^ 2 ≤ R ^ 12 ∧ R * Real.exp (R^10) ≤ Real.exp (R^12) := by
  have h1 : 1 ≤ R := by linarith
  have h10 : R ≤ R^10 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 10 by decide)
  refine ⟨pow_le_pow_right₀ h1 (by decide), ?_⟩
  calc
    _ ≤ Real.exp R * Real.exp (R^10) :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, show R^12 = R^10 * R^2 by ring]
      nlinarith [mul_nonneg (by positivity : 0 ≤ R^10)
        (show 0 ≤ R^2-2 by nlinarith)]

private theorem test_zeroed_sum {m : ℕ} (s : Fin m → ℤ) (q : Fin m) :
    (∑ j, Function.update s q 0 j) + s q = ∑ j, s j := by
  rw [← Finset.sum_erase Finset.univ (f := Function.update s q 0) (Function.update_self q 0 s)]
  have he : (∑ j ∈ Finset.univ.erase q, Function.update s q 0 j) =
      ∑ j ∈ Finset.univ.erase q, s j :=
    Finset.sum_congr rfl fun _ h => Function.update_of_ne (Finset.mem_erase.mp h).1 _ _
  rw [he, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

theorem Test.to_atom {p m : ℕ} [Fact p.Prime] {R : ℝ} (hR : 2 ≤ R) (hm : (m:ℝ) ≤ R)
    (B : Fin m → Box p) (hB : ∀ i, (B i).cost R) (t : Test p m) :
    Atom m (R^12) (fun z : ℤ => t.eval B (z : ZMod p)) := by
  let F := Finset.univ.biUnion (fun q => (B q).Γ)
  have hF (q : Fin m) : (B q).Γ ⊆ F :=
    fun _ h => Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, h⟩
  have card : ((F.image liftedChar).card : ℝ) ≤ R^12 := by
    calc
      _ ≤ (∑ q, ((B q).Γ.card : ℝ)) := by
        have hc : (F.image liftedChar).card ≤ ∑ q, (B q).Γ.card :=
          Finset.card_image_le.trans Finset.card_biUnion_le
        exact_mod_cast hc
      _ ≤ ∑ _q : Fin m, R := Finset.sum_le_sum (fun q _ => (hB q).1)
      _ = (m:ℝ) * R := by simp
      _ ≤ R^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hm (by linarith)
      _ ≤ R^12 := (test_budget hR).1
  let P := fun q => (B q).ν
  let v := fun (s : Fin m → ℤ) (q : Fin m) => (s q : ZMod p)
  let b := fun (u : Fin m → ZMod p) (q : Fin m) (z : ℤ) (s : Fin m → ℤ) =>
    t.b q ((z + ∑ j, s j : ℤ) : ZMod p) (u - v s)
  have hb (u q z s) : |b u q z s| ≤ 1 := t.bd _ _ _
  refine ⟨?_, F.image liftedChar, card, Fin m → ZMod p, Law.pi P, b, hb, ?_⟩
  · intro z
    unfold Test.eval
    refine Law.abs_expect_le_of_bound _ ?_
    intro x _
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => t.bd _ _ _)
  intro ρ hr z s hs
  let g := fun u => ∏ q, b u q z (Function.update s q 0)
  have hg (u) : |g u| ≤ 1 := by
    rw [show g u = ∏ q, b u q z (Function.update s q 0) from rfl, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hb _ _ _ _)
  have hclose := Law.Close.pi_shift P (v s) (ε := Real.exp (R^10) * ρ)
    (fun q => test_shift hR F (B q) (hB q) (hF q) hr (s q) (hs q))
  have he : ((Law.pi P).shift (v s)).expect g =
      t.eval B ((z + ∑ j, s j : ℤ) : ZMod p) := by
    rw [Law.expect_shift]
    unfold Test.eval
    refine (Law.pi P).expect_congr fun u _ => Finset.prod_congr rfl fun q _ => ?_
    apply t.miss
    · have hh := congrArg (fun a : ℤ => (a : ZMod p)) (test_zeroed_sum s q)
      simp only [Int.cast_add] at hh
      simp only [Pi.sub_apply, Pi.add_apply, v, Function.update_self, Int.cast_zero,
        Int.cast_add, sub_zero]
      rw [← hh]
      abel
    · intro j hj
      simp only [Pi.sub_apply, Pi.add_apply, v, Function.update_of_ne hj, add_sub_cancel_right]
  have hv := hclose g hg
  rw [he, Fintype.card_fin] at hv
  refine hv.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans
    (test_budget hR).2) hr

end Multi
