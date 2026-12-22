import Mathlib

/- Bound weighted product collisions by character orthogonality. -/

section
namespace RC
open Finset
open scoped Classical

lemma bad (t : ℕ) [Fact t.Prime] (n : ℕ) :
    (univ.filter (fun χ : DirichletCharacter ℂ t => χ^n = 1)).card ≤ n.gcd (t-1) := by
  let φ := (DirichletCharacter.mulEquiv_units ℂ t).some
  let : IsCyclic (DirichletCharacter ℂ t) :=
    isCyclic_of_surjective φ.symm φ.symm.surjective
  have h := IsCyclic.card_powMonoidHom_ker (DirichletCharacter ℂ t) n
  change Nat.card {χ : DirichletCharacter ℂ t // χ^n = 1} = _ at h
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ t,
    Nat.totient_prime (Fact.out : t.Prime),Nat.gcd_comm,Nat.card_eq_fintype_card,
    Fintype.card_subtype] at h
  exact h.le

end RC
end

section
noncomputable section
namespace RC
open Finset

-- As in charOrthUnits of Conjectures.Goldbach.MultiplicativeLargeSieve,
-- use the orthogonality theorem of Mathlib on the group of units.
lemma unit_orth {r : ℕ} [NeZero r] (x y : (ZMod r)ˣ) :
    (∑ χ : DirichletCharacter ℂ r, star (χ (x : ZMod r)) * χ (y : ZMod r)) =
      if x = y then (r.totient : ℂ) else 0 := by
  have hs (χ : DirichletCharacter ℂ r) : star (χ (x : ZMod r)) = χ ((x : ZMod r)⁻¹) := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    simp
  simp_rw [hs]
  simpa only [Units.val_inj] using
    DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) x.isUnit (y : ZMod r)


lemma unit_parse (t : ℕ) [NeZero t] (b : (ZMod t)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ t, ‖∑ v : (ZMod t)ˣ, b v * χ (v : ZMod t)‖^2) =
      (t.totient:ℝ) * ∑ v, ‖b v‖^2 := by
  have ex (χ : DirichletCharacter ℂ t) :
      ((‖∑ v : (ZMod t)ˣ, b v * χ (v : ZMod t)‖^2:ℝ):ℂ) =
      ∑ u : (ZMod t)ˣ, ∑ v : (ZMod t)ˣ,
        star (b u) * b v * (star (χ (u:ZMod t)) * χ (v:ZMod t)) := by
    rw [Complex.sq_norm,← Complex.mul_conj,mul_comm,map_sum,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul,Complex.star_def]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  simp_rw [ex]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,unit_orth,mul_ite,mul_zero]
  rw [sum_ite_eq,ite_eq_left hi,Complex.star_def,mul_comm ((starRingEnd ℂ) _),
    Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]

theorem collision (t : ℕ) [Fact t.Prime] {X : Type} [Fintype X] (u : X → (ZMod t)ˣ)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h : X → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ((t-1 : ℕ) : ℝ) * (∑ v : (ZMod t)ˣ, ‖∑ x, if u x = v then h x * (w x:ℂ) else 0‖^2) ≤
      ∑ χ : DirichletCharacter ℂ t, ‖∑ x, (w x:ℂ) * χ (u x : ZMod t)‖^2 := by
  let b := fun v : (ZMod t)ˣ => ∑ x, if u x = v then (w x:ℂ) else 0
  have he (χ : DirichletCharacter ℂ t) :
      (∑ x, (w x:ℂ) * χ (u x : ZMod t)) = ∑ v : (ZMod t)ˣ, b v * χ (v:ZMod t) := by
    simp only [b,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s := univ) (t := (univ : Finset X))]
    simp
  simp_rw [he]
  rw [unit_parse,Nat.totient_prime (Fact.out : t.Prime)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  let y (x : X) := if u x = v then w x else 0
  have hb : b v = ((∑ x, y x : ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : u x = v <;> simp [y,h]
  have hy : 0 ≤ ∑ x, y x := sum_nonneg fun x _ => by unfold y;split;exact hw x;exact le_rfl
  rw [hb,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  by_cases hx : u x = v
  · simp only [y,ite_eq_left hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw x)]
    exact mul_le_of_le_one_left (hw x) (hh x)
  · simp [hx,y]

end RC
end

section
namespace RC
open Finset

theorem factor (t : ℕ) [Fact t.Prime] (d : ℕ) (a : Fin d → (ZMod t)ˣ → ℝ)
    (n : Fin d → ℕ) (χ : DirichletCharacter ℂ t) :
    ‖∑ x : Fin d → (ZMod t)ˣ, ((∏ i, a i (x i) : ℝ):ℂ) *
      χ ((∏ i, x i ^ n i : (ZMod t)ˣ) : ZMod t)‖^2 =
    ∏ i, ‖∑ u : (ZMod t)ˣ, (a i u : ℂ) * (χ ^ n i) (u : ZMod t)‖^2 := by
  rw [prod_pow,← norm_prod,Fintype.prod_sum]
  simp only [Complex.ofReal_prod,Units.coe_prod,Units.val_pow_eq_pow_val,map_prod,
    map_pow,MulChar.pow_apply_coe,prod_mul_distrib]

theorem unit (t : ℕ) [Fact t.Prime] (a : (ZMod t)ˣ → ℝ) (ha : ∑ u, a u = 1)
    (hp : ∀ u, 0 ≤ a u) (χ : DirichletCharacter ℂ t) :
    ‖∑ u : (ZMod t)ˣ, (a u:ℂ) * χ (u : ZMod t)‖^2 ≤ 1 := by
  refine pow_le_one₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _),
    DirichletCharacter.unit_norm_eq_one,mul_one,ha,le_refl]

end RC
end

section
namespace RC
open Finset
theorem total (t : ℕ) [Fact t.Prime] (d : ℕ) (B : Fin d → ℝ) (n : Fin d → ℕ)
    (f : DirichletCharacter ℂ t → Fin d → ℝ)
    (hf : ∀ χ i, 0 ≤ f χ i ∧ f χ i ≤ 1)
    (hb : ∀ χ i, χ ^ n i ≠ 1 → f χ i ≤ B i)
    (hB : ∀ i, 0 ≤ B i)
    (hc : ∀ i, (univ.filter (fun χ : DirichletCharacter ℂ t => χ^n i = 1)).card ≤ (n i).gcd (t-1)) :
    (∑ χ, ∏ i, f χ i) ≤ ((t-1 : ℕ) : ℝ) * (∏ i, B i) + ∑ i, ((n i).gcd (t-1) : ℝ) := by
  classical
  have h (χ : DirichletCharacter ℂ t) :
      (∏ i, f χ i) ≤ (∏ i, B i) + ∑ i, if χ ^ n i = 1 then (1:ℝ) else 0 := by
    by_cases hz : ∃ i, χ ^ n i = 1
    · obtain ⟨i,hi⟩ := hz
      refine (prod_le_one₀ (fun j _ => (hf χ j).1) (fun j _ => (hf χ j).2)).trans ?_
      refine le_add_of_nonneg_of_le (prod_nonneg fun j _ => hB j) ?_
      have hs := single_le_sum (s:=univ)
        (f:=fun i => if χ ^ n i = 1 then (1:ℝ) else 0) (fun j _ => by split <;> norm_num) (mem_univ i)
      simpa only [ite_eq_left hi] using hs
    push Not at hz
    simp only [ite_eq_right (hz _),sum_const_zero,add_zero]
    exact prod_le_prod₀ (fun j _ => (hf χ j).1) (fun j _ => hb χ j (hz j))
  refine (sum_le_sum (fun χ _ => h χ)).trans ?_
  have ht : t.Prime := Fact.out
  rw [sum_add_distrib,sum_const,card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,Nat.totient_prime ht,nsmul_eq_mul,
    sum_comm]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc i
end RC
end

section
open Finset RC

theorem Conjectures.Goldbach.RoughWeightedCollisionsOfProductsOfIndependentPowers : (by
  classical
  exact
    ∀ (t : ℕ) [Fact t.Prime] (d : ℕ)
      (a : Fin d → (ZMod t)ˣ → ℝ) (B : Fin d → ℝ) (n : Fin d → ℕ)
      (h : (Fin d → (ZMod t)ˣ) → ℂ),
    (∀ i, 0 ≤ B i ∧ (∑ u, a i u) = 1 ∧ ∀ u, 0 ≤ a i u) →
    (∀ i, ∀ χ : DirichletCharacter ℂ t, χ ≠ 1 →
      ‖∑ u : (ZMod t)ˣ, (a i u : ℂ) * χ (u : ZMod t)‖^2 ≤ B i) →
    (∀ x, ‖h x‖ ≤ 1) →
    let μ := fun v : (ZMod t)ˣ =>
      ∑ x : Fin d → (ZMod t)ˣ,
        if (∏ i, x i ^ n i) = v then h x * ∏ i, (a i (x i) : ℂ) else 0
    ((t-1 : ℕ) : ℝ) * (∑ v, ‖μ v‖^2) ≤
      ((t-1 : ℕ) : ℝ) * (∏ i, B i) + ∑ i, ((n i).gcd (t-1) : ℝ)) := by

  classical
  intro t inst d a B n h ha hb hh μ
  have he := RC.collision t (fun x : Fin d → (ZMod t)ˣ => ∏ i, x i ^ n i)
    (fun x => ∏ i, a i (x i)) (fun x => prod_nonneg (fun i _ => (ha i).2.2 _)) h hh
  let f := fun (χ : DirichletCharacter ℂ t) (i : Fin d) =>
    ‖∑ u : (ZMod t)ˣ, (a i u : ℂ) * (χ ^ n i) (u : ZMod t)‖^2
  have hs := RC.total t d B n f
    (fun χ i => ⟨sq_nonneg _,RC.unit t (a i) (ha i).2.1 (ha i).2.2 _⟩)
    (fun χ i hi => hb i _ hi) (fun i => (ha i).1) (fun i => RC.bad t _)
  refine le_trans ?_ hs
  simp_rw [RC.factor t d a n] at he
  simpa only [μ,Complex.ofReal_prod] using he
end
