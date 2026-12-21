import Mathlib

private theorem sunDiagBound {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Injective f) (u : B → ℝ) (hu : ∀ b, 0 ≤ u b)
    (t : ℝ) (h : ∀ a, t ≤ u (f a)) : (Fintype.card A : ℝ) * t ≤ ∑ b, u b := by
  classical
  calc
    _ = ∑ _ : A, t := by simp
    _ ≤ ∑ a : A, u (f a) := Finset.sum_le_sum fun i _ => h i
    _ = ∑ b ∈ Finset.univ.image f, u b := (Finset.sum_image hf.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hu b)

private theorem sunNormSum {A : Type} [Fintype A] (f : A → ℂ) (a : A) :
    ‖f a‖ ^ 2 ≤ ‖∑ x, f x * starRingEnd ℂ (f x)‖ := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact Finset.single_le_sum (f := fun x => ‖f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ a)

set_option maxHeartbeats 1200000 in
theorem sunMoment : (by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime] (N : ZMod p) (l m : ℕ),
    1 ≤ l → 1 ≤ m →
    let C : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter (fun ab => 577 * ab.1 ^ 4 - 2 * ab.1 ^ 2 * ab.2 ^ 2 + ab.2 ^ 4 = 576 * N)
    let e : ZMod p → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℂ) / (p : ℂ)))
    let K : ZMod p × ZMod p → ℂ := fun h =>
      ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ∑ ab ∈ C, e (h.1 * ab.1 + h.2 * ab.2)
    let M : ℝ :=
      ∑ g : Fin (m + m) → (ZMod p × ZMod p) × {s : ZMod p // s ≠ 0},
        ‖∑ x : ZMod p × ZMod p,
          (∏ j : Fin m, K ((g (Fin.castAdd m j)).2.1 * (x.1 + (g (Fin.castAdd m j)).1.1),
                           (g (Fin.castAdd m j)).2.1 * (x.2 + (g (Fin.castAdd m j)).1.2))) *
          (∏ j : Fin m, starRingEnd ℂ (K ((g (Fin.natAdd m j)).2.1 * (x.1 + (g (Fin.natAdd m j)).1.1),
                                          (g (Fin.natAdd m j)).2.1 * (x.2 + (g (Fin.natAdd m j)).1.2))))‖ ^ (2 * l)
    ((p : ℝ) ^ 2) * (((p - 1 : ℕ) : ℝ) ^ m) * ((C.card : ℝ) / Real.sqrt (p : ℝ)) ^ (4 * l * m) ≤ M) := by
  classical
  intro p hp N l m hl hm C e K M
  let X := ZMod p × ZMod p
  let S := {s : ZMod p // s ≠ 0}
  let A := X × (Fin m → S)
  let d : A → Fin m → X × S := fun a j => (a.1, a.2 j)
  let f : A → Fin (m+m) → X × S := fun a => Fin.append (d a) (d a)
  have hf : Function.Injective f := by
    intro a b hab
    have ht (j : Fin m) : (a.1,a.2 j) = (b.1,b.2 j) := by
      simpa only [f,Fin.append_left,d] using congrFun hab (Fin.castAdd m j)
    exact Prod.ext ((Prod.mk.inj (ht ⟨0,hm⟩)).1) (funext fun j => (Prod.mk.inj (ht j)).2)
  have hS : Fintype.card S = p-1 := by
    simpa only [S,Fintype.card_subtype_eq,ZMod.card] using
      (Fintype.card_subtype_compl (fun s : ZMod p => s = 0))
  have hA : (Fintype.card A : ℝ) = (p : ℝ)^2 * ((p-1:ℕ):ℝ)^m := by
    simp only [A,X,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,hS,
      Nat.cast_mul,Nat.cast_pow,pow_two]
  have hK : ‖K (0,0)‖ = (C.card : ℝ)/Real.sqrt p := by
    simp [K,e,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv,mul_comm]
  rw [← hA]
  unfold M
  apply sunDiagBound f hf _ (fun _ => by positivity)
  intro a
  simp only [f,Fin.append_left,Fin.append_right,d,← map_prod]
  let F : X → ℂ := fun x => ∏ j : Fin m, K ((a.2 j).1 * (x.1+a.1.1),
    (a.2 j).1 * (x.2+a.1.2))
  have h0 : ‖F (-a.1)‖ = ((C.card : ℝ)/Real.sqrt p)^m := by
    simp [F,norm_prod,hK,show (-a.1).1 = -a.1.1 by rfl,show (-a.1).2 = -a.1.2 by rfl]
  have hh := pow_le_pow_left₀ (sq_nonneg _) (sunNormSum F (-a.1)) (2*l)
  rw [h0,←pow_mul,←pow_mul,show m*(2*(2*l))=4*l*m by ring] at hh
  exact hh

theorem Conjectures.Oeis.Sun24UnpuncturedMomentOriginBlowup : (
by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime] (N : ZMod p) (l m : ℕ),
    1 ≤ l → 1 ≤ m →
    let C : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter (fun ab => 577 * ab.1 ^ 4 - 2 * ab.1 ^ 2 * ab.2 ^ 2 + ab.2 ^ 4 = 576 * N)
    let e : ZMod p → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℂ) / (p : ℂ)))
    let K : ZMod p × ZMod p → ℂ := fun h =>
      ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ∑ ab ∈ C, e (h.1 * ab.1 + h.2 * ab.2)
    let M : ℝ :=
      ∑ g : Fin (m + m) → (ZMod p × ZMod p) × {s : ZMod p // s ≠ 0},
        ‖∑ x : ZMod p × ZMod p,
          (∏ j : Fin m, K ((g (Fin.castAdd m j)).2.1 * (x.1 + (g (Fin.castAdd m j)).1.1),
                           (g (Fin.castAdd m j)).2.1 * (x.2 + (g (Fin.castAdd m j)).1.2))) *
          (∏ j : Fin m, starRingEnd ℂ (K ((g (Fin.natAdd m j)).2.1 * (x.1 + (g (Fin.natAdd m j)).1.1),
                                          (g (Fin.natAdd m j)).2.1 * (x.2 + (g (Fin.natAdd m j)).1.2))))‖ ^ (2 * l)
    ((p : ℝ) ^ 2) * (((p - 1 : ℕ) : ℝ) ^ m) * ((C.card : ℝ) / Real.sqrt (p : ℝ)) ^ (4 * l * m) ≤ M
) :=
  sunMoment
