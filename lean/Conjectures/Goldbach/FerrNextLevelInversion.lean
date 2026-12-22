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

theorem Conjectures.Goldbach.FerrNextLevelInversion : (by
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
