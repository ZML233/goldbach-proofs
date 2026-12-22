import Mathlib

open Finset

namespace FerrCoset

variable {N : ℕ} [NeZero N]

noncomputable def annDual (H : Subgroup (ZMod N)ˣ) :
    Subgroup (DirichletCharacter ℂ N) :=
  OrderDual.ofDual (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ H)

lemma mem_annDual {H : Subgroup (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ ∈ annDual (N := N) H ↔ ∀ h ∈ H, χ (h : ZMod N) = 1 := by
  unfold annDual
  exact MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff

noncomputable def annFinset (H : Subgroup (ZMod N)ˣ) : Finset (DirichletCharacter ℂ N) := by
  classical
  exact (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
    (fun χ => ∀ h ∈ H, χ (h : ZMod N) = 1)

lemma mem_annFinset {H : Subgroup (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ ∈ annFinset H ↔ χ ∈ annDual H := by
  classical
  simp [annFinset, mem_annDual]

lemma double_annDual {H : Subgroup (ZMod N)ˣ} {x : (ZMod N)ˣ} :
    (∀ χ ∈ annDual (N := N) H, χ (x : ZMod N) = 1) ↔ x ∈ H := by
  have h := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff
      (M := ZMod N) (R := ℂ) (X := annDual (N := N) H) (m := x))
  rw [← h]
  congr 1
  have h' : OrderDual.toDual (annDual (N := N) H) =
      MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ H := by
    simp [annDual]
  rw [h', OrderIso.symm_apply_apply]

lemma sum_annDual_mem (H : Subgroup (ZMod N)ˣ) (x : (ZMod N)ˣ) (hx : x ∈ H) :
    (∑ χ ∈ annFinset H, χ (x : ZMod N)) = ((annFinset H).card : ℂ) := by
  classical
  have h1 : ∀ χ ∈ annFinset H, χ (x : ZMod N) = 1 := by
    intro χ hχ
    exact (mem_annDual.mp (mem_annFinset.mp hχ)) x hx
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma sum_annDual_not (H : Subgroup (ZMod N)ˣ) (x : (ZMod N)ˣ) (hx : x ∉ H) :
    (∑ χ ∈ annFinset H, χ (x : ZMod N)) = 0 := by
  classical
  have hne : ∃ χ₀ ∈ annDual (N := N) H, χ₀ (x : ZMod N) ≠ 1 := by
    by_contra hall
    push_neg at hall
    exact hx (double_annDual.mp hall)
  obtain ⟨χ₀, hχ₀, hval⟩ := hne
  set A := annFinset H with hAdef
  have hχ₀A : χ₀ ∈ A := mem_annFinset.mpr hχ₀
  have hsub : χ₀ (x : ZMod N) - 1 ≠ 0 := sub_ne_zero.mpr hval
  have himg : A.image (fun χ => χ₀ * χ) = A := by
    ext η
    constructor
    · intro hη
      rcases Finset.mem_image.mp hη with ⟨χ, hχ, rfl⟩
      exact mem_annFinset.mpr ((annDual H).mul_mem (mem_annFinset.mp hχ₀A) (mem_annFinset.mp hχ))
    · intro hη
      refine Finset.mem_image.mpr ⟨χ₀⁻¹ * η, ?_, ?_⟩
      · rw [mem_annFinset] at hη ⊢
        exact (annDual H).mul_mem ((annDual H).inv_mem hχ₀) hη
      · group
  have hinj : Function.Injective (fun χ : DirichletCharacter ℂ N => χ₀ * χ) := by
    intro a b hab
    exact mul_left_cancel hab
  have hmul : χ₀ (x : ZMod N) * (∑ χ ∈ A, χ (x : ZMod N)) =
      ∑ χ ∈ A, χ (x : ZMod N) := by
    rw [Finset.mul_sum]
    have h1 : (∑ χ ∈ A, χ₀ (x : ZMod N) * χ (x : ZMod N))
        = ∑ χ ∈ A, (χ₀ * χ) (x : ZMod N) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [MulChar.mul_apply]
    rw [h1]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  have hfac : (χ₀ (x : ZMod N) - 1) * (∑ χ ∈ A, χ (x : ZMod N)) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left hsub

lemma char_mul_star {u v : (ZMod N)ˣ} {χ : DirichletCharacter ℂ N} :
    χ (u : ZMod N) * star (χ (v : ZMod N)) = χ ((u * v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have hs : star (χ (v : ZMod N)) = χ ((v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    have h : χ (v : ZMod N) * χ ((v⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
      rw [← map_mul]
      congr 1
      simp
    exact inv_eq_of_mul_eq_one_right h
  rw [hs, ← map_mul]
  congr 1

lemma star_apply_unit (u : (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    star (χ (u : ZMod N)) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  have h : χ (u : ZMod N) * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [← map_mul]
    congr 1
    simp
  exact inv_eq_of_mul_eq_one_right h

end FerrCoset



theorem Conjectures.Goldbach.FerrNextLevelDiamond :
    (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ d e : ℕ, d ∣ N → e ∣ N → (∑ u : (ZMod N)ˣ, ((d.totient : ℝ) * B d u) * ((e.totient : ℝ) * B e u)) = (N.totient : ℝ) * ∑ χ ∈ D (Nat.gcd d e), ‖S χ‖^2)
    ) := by
  classical
  intro N _ hN heven
  dsimp only
  intro d e hdN heN
  haveI : NeZero d := ⟨by
    intro h
    have h0 : (0:ℕ) ∣ N := by rw [← h]; exact hdN
    exact NeZero.ne N (Nat.eq_zero_of_zero_dvd h0)⟩
  haveI : NeZero e := ⟨by
    intro h
    have h0 : (0:ℕ) ∣ N := by rw [← h]; exact heN
    exact NeZero.ne N (Nat.eq_zero_of_zero_dvd h0)⟩
  haveI : NeZero (Nat.gcd d e) := ⟨by
    intro h
    have h0 : (0:ℕ) ∣ N := by
      rw [← h]
      exact dvd_trans (Nat.gcd_dvd_left d e) hdN
    exact NeZero.ne N (Nat.eq_zero_of_zero_dvd h0)⟩
  set P : Finset (ZMod N)ˣ := (Finset.univ : Finset (ZMod N)ˣ).filter
    (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime) with hP
  set S : DirichletCharacter ℂ N → ℂ := fun χ => ∑ a ∈ P, χ (a : ZMod N) with hS
  set D : ℕ → Finset (DirichletCharacter ℂ N) := fun k =>
    (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ.conductor ∣ k) with hD
  set B : ℕ → (ZMod N)ˣ → ℕ := fun k u =>
    (P.filter (fun a => (a : ZMod N).val % k = (u : ZMod N).val % k)).card with hB
  have hBcard : ∀ (k : ℕ) (u : (ZMod N)ˣ),
      B k u = (P.filter (fun a : (ZMod N)ˣ =>
        (a : ZMod N).val % k = (u : ZMod N).val % k)).card := by
    intro k u
    have hmap : (do let a ← P; pure (a : ZMod N)) =
        P.image (fun a : (ZMod N)ˣ => (a : ZMod N)) := by
      rw [LawfulMonad.bind_pure_comp, Finset.fmap_def]
      ext x
      simp
    have hBimg : B k u = ((P.image (fun a : (ZMod N)ˣ => (a : ZMod N))).filter
        (fun x : ZMod N => x.val % k = (u : ZMod N).val % k)).card := by
      rw [hB]
      simp only
      rw [hmap]
    rw [hBimg, Finset.filter_image,
      Finset.card_image_of_injective _ (fun a b h => Units.ext h)]
  have hlevel : ∀ (k : ℕ) (hk : k ∣ N) (u : (ZMod N)ˣ),
      (∑ χ ∈ D k, star (χ (u : ZMod N)) * S χ) = (k.totient : ℂ) * (B k u : ℂ) := by
    intro k hk u
    haveI : NeZero k := ⟨by
      intro h
      have h0 : (0:ℕ) ∣ N := by rw [← h]; exact hk
      exact NeZero.ne N (Nat.eq_zero_of_zero_dvd h0)⟩
    have hDimg : D k = (Finset.univ : Finset (DirichletCharacter ℂ k)).image
        (DirichletCharacter.changeLevel hk) := by
      ext χ
      constructor
      · intro hχ
        have hχ' : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
            (fun χ => χ.conductor ∣ k) := by
          simp only [hD] at hχ
          exact hχ
        have hcond : χ.conductor ∣ k := (Finset.mem_filter.mp hχ').2
        have hft : χ.FactorsThrough k := (χ.mem_conductorSet_iff_conductor_dvd hk).mpr hcond
        obtain ⟨χ₀, hχ₀eq, -⟩ := hft.existsUnique
        exact Finset.mem_image.mpr ⟨χ₀, Finset.mem_univ _, hχ₀eq.symm⟩
      · intro hη
        rcases Finset.mem_image.mp hη with ⟨χ₀, -, rfl⟩
        have : DirichletCharacter.changeLevel hk χ₀ ∈ D k := by
          simp only [hD]
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [DirichletCharacter.conductor_changeLevel χ₀ hk]
          exact DirichletCharacter.conductor_dvd_level χ₀
        exact this
    have hreindex : (∑ χ ∈ D k, star (χ (u : ZMod N)) * S χ)
        = ∑ χ₀ : DirichletCharacter ℂ k,
            star ((DirichletCharacter.changeLevel hk χ₀) (u : ZMod N)) *
              S (DirichletCharacter.changeLevel hk χ₀) := by
      rw [hDimg]
      rw [Finset.sum_image (fun a _ b _ h => DirichletCharacter.changeLevel_injective hk h)]
    have hstarVal : ∀ (χ₀ : DirichletCharacter ℂ k) (z : (ZMod N)ˣ),
        star (χ₀ (((z : ZMod N)).cast)) = χ₀ ((((z⁻¹ : (ZMod N)ˣ) : ZMod N)).cast) := by
      intro χ₀ z
      rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
      have hmul : (((z : ZMod N)).cast : ZMod k) * ((((z⁻¹ : (ZMod N)ˣ) : ZMod N)).cast) = 1 := by
        rw [← ZMod.unitsMap_val hk z, ← ZMod.unitsMap_val hk z⁻¹, ← Units.val_mul]
        rw [← map_mul (ZMod.unitsMap hk)]
        simp
      have hmulχ : χ₀ (((z : ZMod N)).cast) * χ₀ ((((z⁻¹ : (ZMod N)ˣ) : ZMod N)).cast) = 1 := by
        rw [← map_mul, hmul, map_one]
      exact inv_eq_of_mul_eq_one_right hmulχ
    have hterm : ∀ χ₀ : DirichletCharacter ℂ k,
        star ((DirichletCharacter.changeLevel hk χ₀) (u : ZMod N)) *
            S (DirichletCharacter.changeLevel hk χ₀)
          = ∑ a ∈ P, χ₀ (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast) := by
      intro χ₀
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hk u]
      rw [show S (DirichletCharacter.changeLevel hk χ₀) =
          ∑ a ∈ P, (DirichletCharacter.changeLevel hk χ₀) (a : ZMod N) from by rw [hS]]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hk a]
      rw [hstarVal χ₀ u, ← map_mul]
      congr 1
      rw [← ZMod.unitsMap_val hk u⁻¹, ← ZMod.unitsMap_val hk a, ← Units.val_mul,
        ← map_mul (ZMod.unitsMap hk), ZMod.unitsMap_val hk (u⁻¹ * a)]
    have hswapped : (∑ χ₀ : DirichletCharacter ℂ k,
        ∑ a ∈ P, χ₀ (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast))
        = ∑ a ∈ P, ∑ χ₀ : DirichletCharacter ℂ k,
            χ₀ (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast) := by
      rw [Finset.sum_comm]
    have hinner : ∀ a : (ZMod N)ˣ,
        (∑ χ₀ : DirichletCharacter ℂ k, χ₀ (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast))
          = if (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast : ZMod k) = 1
              then (k.totient : ℂ) else 0 := by
      intro a
      exact DirichletCharacter.sum_characters_eq ℂ (n := k) (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast)
    have hcond : ∀ a : (ZMod N)ˣ,
        (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast : ZMod k) = 1 ↔
          (a : ZMod N).val % k = (u : ZMod N).val % k := by
      intro a
      have h1 : (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast : ZMod k) = 1 ↔
          ZMod.unitsMap hk (u⁻¹ * a) = 1 := by
        constructor
        · intro h
          apply Units.ext
          rw [Units.val_one]
          rw [ZMod.unitsMap_val hk (u⁻¹ * a)]
          exact h
        · intro h
          rw [← ZMod.unitsMap_val hk (u⁻¹ * a), h]
          simp
      rw [h1]
      have hmul : ZMod.unitsMap hk (u⁻¹ * a) =
          (ZMod.unitsMap hk u)⁻¹ * ZMod.unitsMap hk a := by
        rw [map_mul, map_inv]
      rw [hmul, inv_mul_eq_one]
      constructor
      · intro h
        have hv : (((u : ZMod N)).cast : ZMod k) = (((a : ZMod N)).cast : ZMod k) := by
          rw [← ZMod.unitsMap_val hk u, ← ZMod.unitsMap_val hk a]
          exact congrArg (fun x : (ZMod k)ˣ => (x : ZMod k)) h
        rw [ZMod.cast_eq_val, ZMod.cast_eq_val] at hv
        have hmod : (u : ZMod N).val ≡ (a : ZMod N).val [MOD k] :=
          (ZMod.natCast_eq_natCast_iff _ _ k).mp hv
        exact hmod.symm
      · intro h
        have hv : (((a : ZMod N)).cast : ZMod k) = (((u : ZMod N)).cast : ZMod k) := by
          rw [ZMod.cast_eq_val, ZMod.cast_eq_val]
          exact (ZMod.natCast_eq_natCast_iff _ _ k).mpr h
        apply Units.ext
        rw [ZMod.unitsMap_val hk u, ZMod.unitsMap_val hk a]
        exact hv.symm
    have hcollapse : (∑ a ∈ P, if (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast : ZMod k) = 1
          then (k.totient : ℂ) else 0) = (k.totient : ℂ) * (B k u : ℂ) := by
      have hcongr : ∀ a ∈ P,
          (if (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast : ZMod k) = 1
            then (k.totient : ℂ) else 0) =
          (if (a : ZMod N).val % k = (u : ZMod N).val % k then (k.totient : ℂ) else 0) := by
        intro a ha
        by_cases h : (((( (u⁻¹ * a : (ZMod N)ˣ) : ZMod N))).cast : ZMod k) = 1
        · rw [if_pos h, if_pos ((hcond a).mp h)]
        · rw [if_neg h, if_neg (fun hq => h ((hcond a).mpr hq))]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [hBcard k u]

      push_cast
      ring
    rw [hreindex]
    simp_rw [hterm]
    rw [hswapped]
    simp_rw [hinner]
    rw [hcollapse]
  have hsum_units : ∀ η : DirichletCharacter ℂ N,
      (∑ u : (ZMod N)ˣ, η (u : ZMod N)) = if η = 1 then (N.totient : ℂ) else 0 := by
    intro η
    by_cases hη : η = 1
    · rw [if_pos hη, hη]
      simp only [MulChar.one_apply_coe]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [ZMod.card_units_eq_totient N]
    · rw [if_neg hη]
      have hone : MulChar.toUnitHom (1 : DirichletCharacter ℂ N) = 1 := by
        refine MonoidHom.ext fun g => Units.ext ?_
        rw [MulChar.coe_toUnitHom]
        simp
      have hne : MulChar.toUnitHom η ≠ 1 := by
        intro h
        apply hη
        apply (DirichletCharacter.toUnitHom_inj η 1).mp
        rw [h, hone]
      have hex : ∃ g : (ZMod N)ˣ, η (g : ZMod N) ≠ 1 := by
        by_contra hall
        push_neg at hall
        apply hne
        refine MonoidHom.ext fun g => Units.ext ?_
        simp only [MulChar.coe_toUnitHom, MonoidHom.one_apply, Units.val_one]
        exact hall g
      obtain ⟨g, hg⟩ := hex
      have hcomp := Equiv.sum_comp (Equiv.mulLeft g) (fun u : (ZMod N)ˣ => η (u : ZMod N))
      have hpair : ∀ u : (ZMod N)ˣ,
          η ((g * u : (ZMod N)ˣ) : ZMod N) = η (g : ZMod N) * η (u : ZMod N) := by
        intro u
        rw [← map_mul]
        congr 1
      have hsum_eq : (∑ u : (ZMod N)ˣ, η (u : ZMod N)) =
          η (g : ZMod N) * ∑ u : (ZMod N)ˣ, η (u : ZMod N) := by
        conv_lhs => rw [← hcomp]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        simp only [Equiv.coe_mulLeft]
        exact hpair u
      have hfac : (η (g : ZMod N) - 1) * (∑ u : (ZMod N)ˣ, η (u : ZMod N)) = 0 := by
        have hval : (η (g : ZMod N) - 1) * (∑ u : (ZMod N)ˣ, η (u : ZMod N)) =
            η (g : ZMod N) * (∑ u : (ZMod N)ˣ, η (u : ZMod N)) -
              (∑ u : (ZMod N)ˣ, η (u : ZMod N)) := by ring
        rw [hval]
        nth_rewrite 2 [hsum_eq]
        rw [sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hg)
  let Fk : ℕ → (ZMod N)ˣ → ℂ := fun k u => (k.totient : ℂ) * (B k u : ℂ)
  have hFd : ∀ u : (ZMod N)ˣ, Fk d u = ∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ := by
    intro u
    exact (hlevel d hdN u).symm
  have hFe : ∀ u : (ZMod N)ˣ, Fk e u = ∑ χ ∈ D e, star (χ (u : ZMod N)) * S χ := by
    intro u
    exact (hlevel e heN u).symm
  have hinneru : ∀ χ ψ : DirichletCharacter ℂ N,
      (∑ u : (ZMod N)ˣ, star (χ (u : ZMod N)) * star (ψ (u : ZMod N)))
        = if χ * ψ = 1 then (N.totient : ℂ) else 0 := by
    intro χ ψ
    have h1 : ∀ u : (ZMod N)ˣ,
        star (χ (u : ZMod N)) * star (ψ (u : ZMod N)) = star ((χ * ψ) (u : ZMod N)) := by
      intro u
      rw [MulChar.mul_apply, star_mul]
      ring
    calc (∑ u : (ZMod N)ˣ, star (χ (u : ZMod N)) * star (ψ (u : ZMod N)))
        = ∑ u : (ZMod N)ˣ, star ((χ * ψ) (u : ZMod N)) := by
          apply Finset.sum_congr rfl
          intro u hu
          exact h1 u
      _ = star (∑ u : (ZMod N)ˣ, (χ * ψ) (u : ZMod N)) := by
          rw [Complex.star_def]
          exact (map_sum (starRingEnd ℂ) _ _).symm
      _ = if χ * ψ = 1 then (N.totient : ℂ) else 0 := by
          rw [hsum_units (χ * ψ)]
          split_ifs with h
          · simp
          · simp
  have hinnerψ : ∀ χ : DirichletCharacter ℂ N,
      (∑ ψ ∈ D e, S χ * S ψ * (if χ * ψ = 1 then (N.totient : ℂ) else 0))
        = if χ⁻¹ ∈ D e then S χ * S (χ⁻¹) * (N.totient : ℂ) else 0 := by
    intro χ
    have hstep : ∀ ψ ∈ D e, S χ * S ψ * (if χ * ψ = 1 then (N.totient : ℂ) else 0)
        = if ψ = χ⁻¹ then S χ * S ψ * (N.totient : ℂ) else 0 := by
      intro ψ hψ
      by_cases h : χ * ψ = 1
      · have h' : ψ = χ⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
        rw [if_pos h, if_pos h']
      · have h' : ψ ≠ χ⁻¹ := by
          intro hq
          exact h (by rw [hq, mul_inv_cancel])
        rw [if_neg h, if_neg h']
        simp
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_ite_eq' (D e) (χ⁻¹) (fun ψ => S χ * S ψ * (N.totient : ℂ))]
  have hSinv : ∀ χ : DirichletCharacter ℂ N, S (χ⁻¹) = star (S χ) := by
    intro χ
    calc S (χ⁻¹) = ∑ a ∈ P, (χ⁻¹) (a : ZMod N) := by
          rw [show S (χ⁻¹) = ∑ a ∈ P, (χ⁻¹) (a : ZMod N) from by rw [hS]]
      _ = ∑ a ∈ P, star (χ (a : ZMod N)) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact (MulChar.star_apply' χ (a : ZMod N)).symm
      _ = star (∑ a ∈ P, χ (a : ZMod N)) := by
          rw [Complex.star_def]
          exact (map_sum (starRingEnd ℂ) _ _).symm
      _ = star (S χ) := by
          rw [show S χ = ∑ a ∈ P, χ (a : ZMod N) from by rw [hS]]
  have hDcond : (D d).filter (fun χ => χ⁻¹ ∈ D e) = D (Nat.gcd d e) := by
    ext χ
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hχd, hχe⟩
      rw [DirichletCharacter.conductor_inv] at hχe
      exact Nat.dvd_gcd hχd hχe
    · intro hg
      have hdg : χ.conductor ∣ d := dvd_trans hg (Nat.gcd_dvd_left d e)
      have heg : χ.conductor ∣ e := dvd_trans hg (Nat.gcd_dvd_right d e)
      exact ⟨hdg, by rwa [DirichletCharacter.conductor_inv]⟩
  have hmain : (∑ u : (ZMod N)ˣ, Fk d u * Fk e u)
      = (N.totient : ℂ) * ∑ χ ∈ D (Nat.gcd d e), S χ * star (S χ) := by
    have step1 : (∑ u : (ZMod N)ˣ, Fk d u * Fk e u)
        = ∑ u : (ZMod N)ˣ, (∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ) *
            (∑ ψ ∈ D e, star (ψ (u : ZMod N)) * S ψ) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hFd u, hFe u]
    rw [step1]
    have step2 : (∑ u : (ZMod N)ˣ, (∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ) *
          (∑ ψ ∈ D e, star (ψ (u : ZMod N)) * S ψ))
        = ∑ u : (ZMod N)ˣ, ∑ χ ∈ D d, ∑ ψ ∈ D e,
            (star (χ (u : ZMod N)) * S χ) * (star (ψ (u : ZMod N)) * S ψ) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact Finset.sum_mul_sum (D d) (D e) _ _
    rw [step2]
    have step3 : (∑ u : (ZMod N)ˣ, ∑ χ ∈ D d, ∑ ψ ∈ D e,
          (star (χ (u : ZMod N)) * S χ) * (star (ψ (u : ZMod N)) * S ψ))
        = ∑ χ ∈ D d, ∑ ψ ∈ D e, S χ * S ψ *
            (∑ u : (ZMod N)ˣ, star (χ (u : ZMod N)) * star (ψ (u : ZMod N))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ hψ
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    rw [step3]
    have step4 : (∑ χ ∈ D d, ∑ ψ ∈ D e, S χ * S ψ *
          (∑ u : (ZMod N)ˣ, star (χ (u : ZMod N)) * star (ψ (u : ZMod N))))
        = ∑ χ ∈ D d, ∑ ψ ∈ D e, S χ * S ψ *
            (if χ * ψ = 1 then (N.totient : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      apply Finset.sum_congr rfl
      intro ψ hψ
      rw [hinneru χ ψ]
    rw [step4]
    have step5 : (∑ χ ∈ D d, ∑ ψ ∈ D e, S χ * S ψ *
          (if χ * ψ = 1 then (N.totient : ℂ) else 0))
        = ∑ χ ∈ D d, if χ⁻¹ ∈ D e then S χ * S (χ⁻¹) * (N.totient : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro χ hχ
      exact hinnerψ χ
    rw [step5]
    have step6 : (∑ χ ∈ D d, if χ⁻¹ ∈ D e then S χ * S (χ⁻¹) * (N.totient : ℂ) else 0)
        = (N.totient : ℂ) * ∑ χ ∈ D (Nat.gcd d e), S χ * star (S χ) := by
      have hre : ∀ χ : DirichletCharacter ℂ N,
          S χ * S (χ⁻¹) * (N.totient : ℂ) = (N.totient : ℂ) * (S χ * star (S χ)) := by
        intro χ
        rw [hSinv χ]
        ring
      simp_rw [hre]
      rw [← Finset.sum_filter, hDcond, Finset.mul_sum]
    rw [step6]
  apply Complex.ofReal_injective
  have hL : ((∑ u : (ZMod N)ˣ, ((d.totient : ℝ) * (B d u : ℝ)) *
        ((e.totient : ℝ) * (B e u : ℝ)) : ℝ) : ℂ)
      = ∑ u : (ZMod N)ˣ, Fk d u * Fk e u := by
    push_cast
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Fk]
  have hR : (((N.totient : ℝ) * ∑ χ ∈ D (Nat.gcd d e), ‖S χ‖ ^ 2 : ℝ) : ℂ)
      = (N.totient : ℂ) * ∑ χ ∈ D (Nat.gcd d e), S χ * star (S χ) := by
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    rw [Complex.star_def, ← Complex.mul_conj]
  rw [hL, hmain, ← hR]
