import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.GlynnPfaffDet

open scoped BigOperators

namespace GlynnPfaffFiber

open OMA.BGS GlynnPfaffDet

noncomputable def permTerm {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Slot m) (Slot m) R) (π : Equiv.Perm (Slot m)) : R :=
  ((Equiv.Perm.sign π : ℤ) : R) * ∏ k : Fin m, A (π (k, 0)) (π (k, 1))

def project {m : ℕ} (π : Equiv.Perm (Slot m)) : Equiv.Perm (Slot m) :=
  π * baseInv m * π⁻¹

theorem base_mul_base (m : ℕ) : baseInv m * baseInv m = 1 :=
  Equiv.Perm.ext fun ⟨k,b⟩ => by fin_cases b <;> simp [baseInv]

theorem project_mem {m : ℕ} (π : Equiv.Perm (Slot m)) :
    project π ∈ fpfInvolutions (Slot m) := by
  simp only [fpfInvolutions, Finset.mem_filter, Finset.mem_univ, true_and, project]
  refine ⟨?_, ?_⟩
  · calc (π * baseInv m * π⁻¹) * (π * baseInv m * π⁻¹) =
        π * (baseInv m * baseInv m) * π⁻¹ := by group
      _ = 1 := by rw [base_mul_base]; group
  · intro x hx
    have h1 : baseInv m (π⁻¹ x) = π⁻¹ x := by
      apply π.injective
      simpa [Equiv.Perm.coe_mul] using hx
    rcases hpx : π⁻¹ x with ⟨k,b⟩
    rw [hpx] at h1
    fin_cases b <;> simp [baseInv] at h1

private theorem flip_sign_int {m : ℕ} (fl : Fin m → Bool) :
    (Equiv.Perm.sign (pairAction 1 fl) : ℤ) =
      ∏ k : Fin m, if fl k then (-1 : ℤ) else 1 := by
  apply Rat.intCast_injective
  push_cast
  simpa only [apply_ite, Int.cast_neg, Int.cast_one] using pairFlip_sign fl

theorem term_action {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Slot m) (Slot m) R}
    (hskew : ∀ x y, A y x = -A x y)
    (π : Equiv.Perm (Slot m)) (σ : Equiv.Perm (Fin m)) (fl : Fin m → Bool) :
    permTerm A (π * pairAction σ fl) = permTerm A π := by
  classical
  have hsplit : pairAction σ fl = pairAction σ (fun _ => false) * pairAction 1 fl := by
    ext ⟨k, b⟩ <;> cases fl k <;> fin_cases b <;> simp [pairAction]
  have hsign : ((Equiv.Perm.sign (pairAction σ fl) : ℤ) : R) =
      ∏ k : Fin m, if fl k then (-1 : R) else 1 := by
    rw [hsplit, map_mul, pairPerm_sign, one_mul]
    have hq := congrArg (Int.castRingHom R) (flip_sign_int fl)
    simpa [map_prod, apply_ite] using hq
  unfold permTerm
  rw [map_mul, Units.val_mul, Int.cast_mul, hsign, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  have hterm (k : Fin m) :
      (if fl k then (-1 : R) else 1) *
        A ((π * pairAction σ fl) (k, 0)) ((π * pairAction σ fl) (k, 1)) =
      A (π (σ k, 0)) (π (σ k, 1)) := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, pairAction, Equiv.coe_fn_mk]
    cases fl k
    · simp
    · simp only [↓reduceIte, neg_one_mul]
      have h0 : (1 : Fin 2) - 0 = 1 := by decide
      have h1 : (1 : Fin 2) - 1 = 0 := by decide
      rw [h0, h1, hskew, neg_neg]
  rw [Finset.prod_congr rfl fun k _ => hterm k]
  exact Equiv.prod_comp σ (fun k => A (π (k, 0)) (π (k, 1)))

theorem pfTerm_repr {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Slot m) (Slot m) R}
    (hskew : ∀ x y, A y x = -A x y)
    {ι π : Equiv.Perm (Slot m)} (hπ : project π = ι) :
    pfTerm A ι = permTerm A π := by
  classical
  have hi : ι ∈ fpfInvolutions (Slot m) := hπ ▸ project_mem π
  simp only [pfTerm, dite_eq_left hi]
  let π₀ := Classical.choose (zz07 hi)
  change permTerm A π₀ = permTerm A π
  have hπ₀ : project π₀ = ι := Classical.choose_spec (zz07 hi)
  let g := π⁻¹ * π₀
  have hg : g * baseInv m = baseInv m * g := by
    have hp : π * baseInv m * π⁻¹ = π₀ * baseInv m * π₀⁻¹ := hπ.trans hπ₀.symm
    calc g * baseInv m = π⁻¹ * (π₀ * baseInv m * π₀⁻¹) * π₀ := by dsimp [g]; group
      _ = π⁻¹ * (π * baseInv m * π⁻¹) * π₀ := by rw [hp]
      _ = baseInv m * g := by dsimp [g]; group
  obtain ⟨σ, fl, h⟩ := zz0q hg
  have hfactor : π₀ = π * pairAction σ fl := by rw [← h]; simp [g]
  rw [hfactor, term_action hskew]

theorem fiber_card {m : ℕ} (ι : Equiv.Perm (Slot m)) (hι : ι ∈ fpfInvolutions (Slot m)) :
    (Finset.univ.filter fun π => project π = ι).card = 2^m * m.factorial := by
  classical
  obtain ⟨π₀, hπ₀⟩ := zz07 hι
  have hcard : Fintype.card (Equiv.Perm (Fin m) × (Fin m → Bool)) = 2 ^ m * m.factorial := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, mul_comm]
  rw [← hcard]
  refine (Finset.card_bij (fun (p : Equiv.Perm (Fin m) × (Fin m → Bool)) _ => π₀ * pairAction p.1 p.2)
    ?_ ?_ ?_).symm
  · rintro ⟨σ,fl⟩ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold project
    have hcomm : pairAction σ fl * baseInv m = baseInv m * pairAction σ fl :=
      Equiv.Perm.ext fun ⟨k,b⟩ => by cases h : fl k <;> fin_cases b <;> simp [pairAction, baseInv, h]
    calc (π₀ * pairAction σ fl) * baseInv m * (π₀ * pairAction σ fl)⁻¹ =
        π₀ * (pairAction σ fl * baseInv m) * (pairAction σ fl)⁻¹ * π₀⁻¹ := by group
      _ = π₀ * (baseInv m * pairAction σ fl) * (pairAction σ fl)⁻¹ * π₀⁻¹ := by rw [hcomm]
      _ = π₀ * baseInv m * π₀⁻¹ := by group
      _ = ι := hπ₀
  · rintro ⟨σ₁,fl₁⟩ _ ⟨σ₂,fl₂⟩ _ heq
    have h1 : pairAction σ₁ fl₁ = pairAction σ₂ fl₂ := mul_left_cancel heq
    have hσ : σ₁ = σ₂ := Equiv.Perm.ext fun k => by
      have := congrArg Prod.fst (Equiv.Perm.congr_fun h1 (k,0))
      simpa [pairAction] using this
    subst hσ
    have hfl : fl₁ = fl₂ := by
      ext k
      have := congrArg Prod.snd (Equiv.Perm.congr_fun h1 (k,0))
      simp only [pairAction, Equiv.coe_fn_mk] at this
      cases h1k : fl₁ k <;> cases h2k : fl₂ k <;> simp_all
    subst hfl
    rfl
  · intro π hπ
    have hp : π * baseInv m * π⁻¹ = ι := (Finset.mem_filter.1 hπ).2
    let g := π₀⁻¹ * π
    have hg : g * baseInv m = baseInv m * g := by
      calc g * baseInv m = π₀⁻¹ * (π * baseInv m * π⁻¹) * π := by dsimp [g]; group
        _ = π₀⁻¹ * (π₀ * baseInv m * π₀⁻¹) * π := by rw [hp, ← hπ₀]
        _ = baseInv m * g := by dsimp [g]; group
    obtain ⟨σ,fl,h⟩ := zz0q hg
    exact ⟨(σ,fl), Finset.mem_univ _, by rw [← h]; simp [g]⟩

theorem sum_perm_eq_raw {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Slot m) (Slot m) R) (hskew : ∀ x y, A y x = -A x y) :
    (∑ π : Equiv.Perm (Slot m), permTerm A π) =
      ((2^m * m.factorial : ℕ) : R) * raw A := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun π _ => project_mem π)]
  unfold raw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι hι => ?_
  have hc (π) (hπ : π ∈ Finset.univ.filter (fun π => project π = ι)) :
      permTerm A π = pfTerm A ι := (pfTerm_repr hskew (Finset.mem_filter.1 hπ).2).symm
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, fiber_card ι hι]


end GlynnPfaffFiber
