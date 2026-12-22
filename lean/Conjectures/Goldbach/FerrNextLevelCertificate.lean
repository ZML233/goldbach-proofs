import Mathlib

open Finset

private lemma val_unitsMap {N k : ℕ} [NeZero N] (hk : k ∣ N) (x : (ZMod N)ˣ) :
    (((ZMod.unitsMap hk x : (ZMod k)ˣ) : ZMod k)).val = (x : ZMod N).val % k := by
  have h : ((ZMod.unitsMap hk x : (ZMod k)ˣ) : ZMod k) = ((x : ZMod N).cast : ZMod k) := rfl
  rw [h]
  have h2 : ((x : ZMod N).cast : ZMod k) = ((x : ZMod N).val : ZMod k) := ZMod.cast_eq_val _
  rw [h2, ZMod.val_natCast]

private lemma mod_iff_unitsMap {N k : ℕ} [NeZero N] (hk : k ∣ N) (a u : (ZMod N)ˣ) :
    ((a : ZMod N).val % k = (u : ZMod N).val % k) ↔
      ZMod.unitsMap hk a = ZMod.unitsMap hk u := by
  haveI hk0 : NeZero k := ⟨by
    rintro rfl
    exact (NeZero.ne N) (zero_dvd_iff.mp hk)⟩
  constructor
  · intro h
    exact Units.ext (ZMod.val_injective k (by rw [val_unitsMap hk a, val_unitsMap hk u, h]))
  · intro h
    have h' := congrArg (fun x : (ZMod k)ˣ => ((x : (ZMod k)ˣ) : ZMod k).val) h
    simpa [val_unitsMap hk a, val_unitsMap hk u] using h'

private lemma level_inversion_aux : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ d : ℕ, d ∣ N → ∀ u : (ZMod N)ˣ, (∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ) = (d.totient : ℂ) * (B d u : ℂ))) := by
  classical
  intro N hN h4 hEven
  dsimp only
  intro d hd u
  set P : Finset (ZMod N)ˣ := (Finset.univ.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)) with hP
  set X : Finset (DirichletCharacter ℂ N) := Finset.univ with hX
  set S : DirichletCharacter ℂ N → ℂ := fun χ => ∑ a ∈ P, χ (a : ZMod N) with hS
  set D : ℕ → Finset (DirichletCharacter ℂ N) := fun k => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ k) with hD
  set B : ℕ → (ZMod N)ˣ → ℕ := fun k v => (P.filter (fun a => (a : ZMod N).val % k = (v : ZMod N).val % k)).card with hB
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hN.out (zero_dvd_iff.mp hd)
  haveI hNd : NeZero d := ⟨hd0⟩
  have hB_eq : ∀ (k : ℕ) (v : (ZMod N)ˣ),
      B k v = (P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % k = (v : ZMod N).val % k)).card := by
    intro k v
    rw [hB]
    symm
    refine Finset.card_bij (fun a _ => (a : ZMod N)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton] at ha ⊢
      exact ⟨⟨a, ha.1, rfl⟩, ha.2⟩
    · intro a1 ha1 a2 ha2 h
      exact Units.ext h
    · intro b hb
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton] at hb
      obtain ⟨⟨a, haP, rfl⟩, hmod⟩ := hb
      exact ⟨a, by simp only [Finset.mem_filter]; exact ⟨haP, hmod⟩, rfl⟩
  let cl : DirichletCharacter ℂ d →* DirichletCharacter ℂ N :=
    DirichletCharacter.changeLevel (R := ℂ) hd
  have hcl_apply : ∀ (χ₀ : DirichletCharacter ℂ d) (v : (ZMod N)ˣ),
      cl χ₀ (v : ZMod N) = χ₀ ((ZMod.unitsMap hd v : (ZMod d)ˣ) : ZMod d) := by
    intro χ₀ v
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hd v, ZMod.unitsMap_val]
  have hstar_apply : ∀ (χ₀ : DirichletCharacter ℂ d) (v : (ZMod d)ˣ),
      star (χ₀ (v : ZMod d)) = χ₀ ((v⁻¹ : (ZMod d)ˣ) : ZMod d) := by
    intro χ₀ v
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]
  have hcl_mem : ∀ χ₀ : DirichletCharacter ℂ d, cl χ₀ ∈ D d := by
    intro χ₀
    rw [hD, hX]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (cl χ₀).conductor = χ₀.conductor from DirichletCharacter.conductor_changeLevel χ₀ hd]
    exact DirichletCharacter.conductor_dvd_level χ₀
  have hcl_surj : ∀ χ ∈ D d, ∃ χ₀ : DirichletCharacter ℂ d, cl χ₀ = χ := by
    intro χ hχ
    rw [hD, hX] at hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hfac : DirichletCharacter.FactorsThrough χ d :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd (χ := χ) hd).mpr hχ
    rcases hfac with ⟨h, χ₀, hχ₀⟩
    exact ⟨χ₀, by simpa [cl] using hχ₀.symm⟩
  have hsum_change :
      (∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ)
        = ∑ χ₀ : DirichletCharacter ℂ d, star (cl χ₀ (u : ZMod N)) * S (cl χ₀) := by
    symm
    refine Finset.sum_nbij (s := Finset.univ) (t := D d) cl ?_ ?_ ?_ ?_
    · intro χ₀ _
      exact hcl_mem χ₀
    · intro χ₁ _ χ₂ _ h
      exact DirichletCharacter.changeLevel_injective hd h
    · intro χ hχ
      obtain ⟨χ₀, hχ₀⟩ := hcl_surj χ hχ
      exact ⟨χ₀, Finset.mem_univ _, hχ₀⟩
    · intro χ₀ _
      rfl
  have hstep2 :
      (∑ χ₀ : DirichletCharacter ℂ d, star (cl χ₀ (u : ZMod N)) * S (cl χ₀))
        = ∑ a ∈ P, ∑ χ₀ : DirichletCharacter ℂ d,
            star (cl χ₀ (u : ZMod N)) * cl χ₀ (a : ZMod N) := by
    simp only [hS, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hstep3 :
      (∑ a ∈ P, ∑ χ₀ : DirichletCharacter ℂ d,
            star (cl χ₀ (u : ZMod N)) * cl χ₀ (a : ZMod N))
        = ∑ a ∈ P, ∑ χ₀ : DirichletCharacter ℂ d,
            χ₀ (((ZMod.unitsMap hd u : (ZMod d)ˣ)⁻¹ : (ZMod d)ˣ) : ZMod d) *
              χ₀ ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro χ₀ _
    rw [hcl_apply χ₀ u, hcl_apply χ₀ a, hstar_apply χ₀ (ZMod.unitsMap hd u)]
  have hstep4 :
      (∑ a ∈ P, ∑ χ₀ : DirichletCharacter ℂ d,
            χ₀ (((ZMod.unitsMap hd u : (ZMod d)ˣ)⁻¹ : (ZMod d)ˣ) : ZMod d) *
              χ₀ ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d))
        = ∑ a ∈ P, if ZMod.unitsMap hd u = ZMod.unitsMap hd a then (d.totient : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    rw [← ZMod.inv_coe_unit (ZMod.unitsMap hd u)]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d)
      (a := ((ZMod.unitsMap hd u : (ZMod d)ˣ) : ZMod d)) (ZMod.unitsMap hd u).isUnit
      ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d)]
    simp only [Units.ext_iff]
  have hfilter : (P.filter (fun a : (ZMod N)ˣ => ZMod.unitsMap hd u = ZMod.unitsMap hd a))
      = (P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % d = (u : ZMod N).val % d)) := by
    apply Finset.filter_congr
    intro a _
    rw [mod_iff_unitsMap hd a u]
    exact eq_comm
  have hstep5 :
      (∑ a ∈ P, if ZMod.unitsMap hd u = ZMod.unitsMap hd a then (d.totient : ℂ) else 0)
        = (d.totient : ℂ) * (B d u : ℂ) := by
    have hpull : (∑ a ∈ P, if ZMod.unitsMap hd u = ZMod.unitsMap hd a then (d.totient : ℂ) else 0)
        = (d.totient : ℂ) * ∑ a ∈ P, if ZMod.unitsMap hd u = ZMod.unitsMap hd a then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
    rw [hpull]
    congr 1
    rw [Finset.sum_boole]
    rw [hfilter]
    rw [hB_eq d u]
  calc (∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ)
      = ∑ χ₀ : DirichletCharacter ℂ d, star (cl χ₀ (u : ZMod N)) * S (cl χ₀) := hsum_change
    _ = ∑ a ∈ P, ∑ χ₀ : DirichletCharacter ℂ d,
            star (cl χ₀ (u : ZMod N)) * cl χ₀ (a : ZMod N) := hstep2
    _ = ∑ a ∈ P, ∑ χ₀ : DirichletCharacter ℂ d,
            χ₀ (((ZMod.unitsMap hd u : (ZMod d)ˣ)⁻¹ : (ZMod d)ˣ) : ZMod d) *
              χ₀ ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d) := hstep3
    _ = ∑ a ∈ P, if ZMod.unitsMap hd u = ZMod.unitsMap hd a then (d.totient : ℂ) else 0 := hstep4
    _ = (d.totient : ℂ) * (B d u : ℂ) := hstep5


private lemma level_average_aux : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ d : ℕ, d ∣ N → ∀ u : (ZMod N)ˣ, ∀ L : ℝ, 0 ≤ L →
      (∀ χ ∈ D d, χ ≠ 1 → χ (-1) = 1 → ‖S χ‖ ≤ L) →
      |(d.totient : ℝ) * B d u - P.card| ≤
        (((D d).filter (fun χ => χ ≠ 1 ∧ χ (-1) = 1)).card : ℝ) * L)) := by
  classical
  intro N hN h4 hEven
  dsimp only
  intro d hd u L hL hbound
  set P : Finset (ZMod N)ˣ := (Finset.univ.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)) with hP
  set X : Finset (DirichletCharacter ℂ N) := Finset.univ with hX
  set S : DirichletCharacter ℂ N → ℂ := fun χ => ∑ a ∈ P, χ (a : ZMod N) with hS
  set D : ℕ → Finset (DirichletCharacter ℂ N) := fun k => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ k) with hD
  set B : ℕ → (ZMod N)ˣ → ℕ := fun k v => (P.filter (fun a => (a : ZMod N).val % k = (v : ZMod N).val % k)).card with hB
  set E : Finset (DirichletCharacter ℂ N) := (D d).filter (fun χ => χ ≠ 1 ∧ χ (-1) = 1) with hE
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hN.out (zero_dvd_iff.mp hd)
  haveI hNd : NeZero d := ⟨hd0⟩
  -- P is invariant under negation
  have hP_neg : ∀ a : (ZMod N)ˣ, a ∈ P ↔ -a ∈ P := by
    intro a
    rw [hP]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using h2, by simpa using h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using h2, by simpa using h1⟩
  -- odd characters have zero S
  have hodd_zero : ∀ χ : DirichletCharacter ℂ N, χ (-1) ≠ 1 → S χ = 0 := by
    intro χ hχ
    have hsq : (χ (-1)) ^ 2 = 1 := by
      rw [sq, ← map_mul]
      norm_num
    have hval : χ (-1) = -1 := by
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact absurd h hχ
      · exact h
    have hmul : ∀ a : (ZMod N)ˣ,
        χ ((-a : (ZMod N)ˣ) : ZMod N) = χ (-1) * χ (a : ZMod N) := by
      intro a
      have hneg : ((-a : (ZMod N)ˣ) : ZMod N) = (-1) * (a : ZMod N) := by
        simp
      rw [hneg, map_mul]
    have hreindex : (∑ a ∈ P, χ ((-a : (ZMod N)ˣ) : ZMod N)) = S χ := by
      rw [hS]
      symm
      refine Finset.sum_nbij (s := P) (t := P) (fun a => -a) ?_ ?_ ?_ ?_
      · intro a ha
        exact (hP_neg a).mp ha
      · intro a1 _ a2 _ h
        exact neg_injective h
      · intro b hb
        exact ⟨-b, (hP_neg b).mp hb, by simp⟩
      · intro a _
        simp
    have hS_eq : S χ = χ (-1) * S χ := by
      calc S χ = ∑ a ∈ P, χ ((-a : (ZMod N)ˣ) : ZMod N) := hreindex.symm
        _ = ∑ a ∈ P, χ (-1) * χ (a : ZMod N) := by
            apply Finset.sum_congr rfl
            intro a _
            exact hmul a
        _ = χ (-1) * S χ := by
            rw [hS, Finset.mul_sum]
    rw [hval] at hS_eq
    have h2 : (2 : ℂ) * S χ = 0 := by
      calc (2 : ℂ) * S χ = S χ + S χ := by ring
        _ = (-1 * S χ) + S χ := by
            nth_rewrite 1 [hS_eq]
            rfl
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- level inversion identity
  have hLI : (∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ) = (d.totient : ℂ) * (B d u : ℂ) := by
    simpa [hP, hX, hS, hD, hB] using level_inversion_aux N h4 hEven d hd u
  -- principal term
  have h1memD : (1 : DirichletCharacter ℂ N) ∈ D d := by
    rw [hD, hX]
    simp [DirichletCharacter.conductor_one]
  have h1term : star ((1 : DirichletCharacter ℂ N) (u : ZMod N)) * S 1 = (P.card : ℂ) := by
    rw [hS]
    simp
  -- split sum
  have hsubset : insert (1 : DirichletCharacter ℂ N) E ⊆ D d := by
    intro χ hχ
    rw [Finset.mem_insert] at hχ
    rcases hχ with rfl | hχE
    · exact h1memD
    · rw [hE] at hχE
      exact (Finset.mem_filter.mp hχE).1
  have hzero_comp : ∀ χ ∈ D d, χ ∉ insert (1 : DirichletCharacter ℂ N) E →
      star (χ (u : ZMod N)) * S χ = 0 := by
    intro χ hχD hχnot
    have hχne : χ ≠ 1 := by
      intro h
      exact hχnot (Finset.mem_insert.mpr (Or.inl h))
    have hneg : χ (-1) ≠ 1 := by
      intro hneg1
      apply hχnot
      refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [hE]
      exact Finset.mem_filter.mpr ⟨hχD, hχne, hneg1⟩
    rw [hodd_zero χ hneg, mul_zero]
  have hsum_sub : (∑ χ ∈ insert (1 : DirichletCharacter ℂ N) E, star (χ (u : ZMod N)) * S χ)
      = ∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ := by
    exact Finset.sum_subset hsubset (fun χ hχD hχnot => hzero_comp χ hχD hχnot)
  have h1notE : (1 : DirichletCharacter ℂ N) ∉ E := by
    rw [hE]
    simp
  have hsplit : (∑ χ ∈ D d, star (χ (u : ZMod N)) * S χ)
      = (P.card : ℂ) + ∑ χ ∈ E, star (χ (u : ZMod N)) * S χ := by
    rw [← hsum_sub, Finset.sum_insert h1notE, h1term]
  have hcomplex : (d.totient : ℂ) * (B d u : ℂ) - (P.card : ℂ)
      = ∑ χ ∈ E, star (χ (u : ZMod N)) * S χ := by
    rw [← hLI, hsplit]
    ring
  -- norm bound
  have hnorm : ‖(d.totient : ℂ) * (B d u : ℂ) - (P.card : ℂ)‖ ≤ (E.card : ℝ) * L := by
    rw [hcomplex]
    calc ‖∑ χ ∈ E, star (χ (u : ZMod N)) * S χ‖
        ≤ ∑ χ ∈ E, ‖star (χ (u : ZMod N)) * S χ‖ := norm_sum_le _ _
      _ = ∑ χ ∈ E, ‖S χ‖ := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [norm_mul, norm_star, DirichletCharacter.unit_norm_eq_one χ u, one_mul]
      _ ≤ ∑ χ ∈ E, L := by
          apply Finset.sum_le_sum
          intro χ hχ
          rw [hE] at hχ
          obtain ⟨hχD, hχne, hχeven⟩ := Finset.mem_filter.mp hχ
          exact hbound χ hχD hχne hχeven
      _ = (E.card : ℝ) * L := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hrealcast : (d.totient : ℂ) * (B d u : ℂ) - (P.card : ℂ)
      = (((d.totient : ℝ) * (B d u : ℝ) - (P.card : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hrealcast] at hnorm
  rwa [Complex.norm_real, Real.norm_eq_abs] at hnorm

theorem Conjectures.Goldbach.FerrNextLevelCertificate : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ d : ℕ, d ∣ N → ∀ u : (ZMod N)ˣ, let Q := Finset.univ.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % d = (u : ZMod N).val % d)
    let R := Q.filter (fun a => (a : ZMod N).val.Prime)
    let L := Q.filter (fun a => (-(a : ZMod N)).val.Prime)
    d.totient * Q.card + P.card < d.totient * (R.card + L.card) → ∃ χ ∈ D d, χ ≠ 1 ∧ χ (-1) = 1 ∧ S χ ≠ 0)) := by
  classical
  intro N hN h4 hEven
  dsimp only
  intro d hd u hineq
  by_contra hno
  push_neg at hno
  have havg := level_average_aux N h4 hEven d hd u 0 (le_refl 0) (by
    intro χ hχD hχne hχeven
    have hS0 := hno χ hχD hχne hχeven
    simpa [hS0])
  set P : Finset (ZMod N)ˣ := (Finset.univ.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)) with hP
  set X : Finset (DirichletCharacter ℂ N) := Finset.univ with hX
  set S : DirichletCharacter ℂ N → ℂ := fun χ => ∑ a ∈ P, χ (a : ZMod N) with hS
  set D : ℕ → Finset (DirichletCharacter ℂ N) := fun k => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ k) with hD
  set B : ℕ → (ZMod N)ˣ → ℕ := fun k v => (P.filter (fun a => (a : ZMod N).val % k = (v : ZMod N).val % k)).card with hB
  set Q : Finset (ZMod N)ˣ := Finset.univ.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % d = (u : ZMod N).val % d) with hQ
  set R : Finset (ZMod N)ˣ := Q.filter (fun a => (a : ZMod N).val.Prime) with hR
  set L : Finset (ZMod N)ˣ := Q.filter (fun a => (-(a : ZMod N)).val.Prime) with hL
  have hB_eq : ∀ (k : ℕ) (v : (ZMod N)ˣ),
      B k v = (P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % k = (v : ZMod N).val % k)).card := by
    intro k v
    rw [hB]
    symm
    refine Finset.card_bij (fun a _ => (a : ZMod N)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton] at ha ⊢
      exact ⟨⟨a, ha.1, rfl⟩, ha.2⟩
    · intro a1 ha1 a2 ha2 h
      exact Units.ext h
    · intro b hb
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton] at hb
      obtain ⟨⟨a, haP, rfl⟩, hmod⟩ := hb
      exact ⟨a, by simp only [Finset.mem_filter]; exact ⟨haP, hmod⟩, rfl⟩
  have hRcard : (Finset.filter (fun a : ZMod N => Nat.Prime a.val)
      (Q >>= fun a => pure (a : ZMod N))).card = R.card := by
    rw [hR]
    symm
    refine Finset.card_bij (fun a _ => (a : ZMod N)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton] at ha ⊢
      exact ⟨⟨a, ha.1, rfl⟩, ha.2⟩
    · intro a1 _ a2 _ h
      exact Units.ext h
    · intro b hb
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton] at hb
      obtain ⟨⟨a, haQ, rfl⟩, hprime⟩ := hb
      exact ⟨a, by simp only [Finset.mem_filter]; exact ⟨haQ, hprime⟩, rfl⟩
  have hLcard : (Finset.filter (fun a : ZMod N => Nat.Prime (-a).val)
      (Q >>= fun a => pure (a : ZMod N))).card = L.card := by
    rw [hL]
    symm
    refine Finset.card_bij (fun a _ => (a : ZMod N)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton] at ha ⊢
      exact ⟨⟨a, ha.1, rfl⟩, ha.2⟩
    · intro a1 _ a2 _ h
      exact Units.ext h
    · intro b hb
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_filter, Finset.mem_sup, Finset.mem_singleton] at hb
      obtain ⟨⟨a, haQ, rfl⟩, hprime⟩ := hb
      exact ⟨a, by simp only [Finset.mem_filter]; exact ⟨haQ, hprime⟩, rfl⟩
  rw [hRcard, hLcard] at hineq
  have hzero : |(d.totient : ℝ) * (B d u : ℝ) - (P.card : ℝ)| ≤ 0 := by
    simpa using havg
  have hreal : (d.totient : ℝ) * (B d u : ℝ) = (P.card : ℝ) := by
    have hz : (d.totient : ℝ) * (B d u : ℝ) - (P.card : ℝ) = 0 :=
      abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))
    linarith
  have hnat : d.totient * B d u = P.card := by
    have h' : ((d.totient * B d u : ℕ) : ℝ) = (P.card : ℝ) := by
      push_cast
      exact hreal
    exact_mod_cast h'
  have hsubR : R ⊆ Q := by rw [hR]; exact Finset.filter_subset _ _
  have hsubL : L ⊆ Q := by rw [hL]; exact Finset.filter_subset _ _
  have hle_union : (R ∪ L).card ≤ Q.card := Finset.card_le_card (Finset.union_subset hsubR hsubL)
  have hcard_sum : R.card + L.card = (R ∩ L).card + (R ∪ L).card := by
    have h := Finset.card_union_add_card_inter R L
    omega
  have hinter : (R ∩ L).card = B d u := by
    have hset : R ∩ L = P.filter (fun a : (ZMod N)ˣ => (a : ZMod N).val % d = (u : ZMod N).val % d) := by
      ext a
      simp only [hR, hL, hQ, hP, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hset, hB_eq d u]
  have hbound : R.card + L.card ≤ Q.card + B d u := by
    rw [hcard_sum, hinter]
    omega
  have hcontra : d.totient * Q.card + P.card < d.totient * Q.card + P.card := by
    calc d.totient * Q.card + P.card
        < d.totient * (R.card + L.card) := hineq
      _ ≤ d.totient * (Q.card + B d u) := Nat.mul_le_mul_left _ hbound
      _ = d.totient * Q.card + d.totient * B d u := Nat.mul_add _ _ _
      _ = d.totient * Q.card + P.card := by rw [hnat]
  exact lt_irrefl _ hcontra
