import Mathlib

open Finset
open scoped Classical

namespace FerrNextCosetSkewAux

private lemma exists_zpow_root {z : ℂ} (hz : z ≠ 0) {d : ℕ} (hd : 0 < d) :
    ∃ w : ℂ, w ≠ 0 ∧ w ^ d = z := by
  refine ⟨Complex.exp (Complex.log z / (d : ℂ)), Complex.exp_ne_zero _, ?_⟩
  rw [← Complex.exp_nat_mul]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [mul_div_cancel₀ _ hd0, Complex.exp_log hz]

private lemma extend_hom_one {G : Type*} [CommGroup G] [Fintype G]
    (K : Subgroup G) (φ : K →* ℂˣ) (x : G) :
    ∃ ψ : (K ⊔ Subgroup.zpowers x : Subgroup G) →* ℂˣ,
      ∀ k : K, ψ ⟨k.1, Subgroup.mem_sup_left k.2⟩ = φ k := by
  let qx : G ⧸ K := QuotientGroup.mk x
  let d : ℕ := orderOf qx
  have hd : 0 < d := orderOf_pos qx
  have hxd : x ^ d ∈ K := by
    have h1 : (QuotientGroup.mk (x ^ d) : G ⧸ K) = 1 := by
      rw [QuotientGroup.mk_pow, pow_orderOf_eq_one]
    exact (QuotientGroup.eq_one_iff (x ^ d)).mp h1
  obtain ⟨w, hw0, hwd⟩ := exists_zpow_root (φ ⟨x ^ d, hxd⟩).ne_zero hd
  let wu : ℂˣ := Units.mk0 w hw0
  have hwu : wu ^ d = φ ⟨x ^ d, hxd⟩ := by
    ext
    simpa [wu] using hwd
  have hmem : ∀ y : (K ⊔ Subgroup.zpowers x : Subgroup G),
      ∃ k : K, ∃ j : ℤ, (y : G) = k.1 * x ^ j := by
    intro ⟨y, hy⟩
    rw [Subgroup.mem_sup] at hy
    obtain ⟨k, hk, z, hz, rfl⟩ := hy
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨⟨k, hk⟩, j, rfl⟩
  have hwd_int : ∀ (k₁ k₂ : K) (j₁ j₂ : ℤ),
      k₁.1 * x ^ j₁ = k₂.1 * x ^ j₂ → φ k₁ * wu ^ j₁ = φ k₂ * wu ^ j₂ := by
    intro k₁ k₂ j₁ j₂ heq
    have hdiff : x ^ (j₁ - j₂) ∈ K := by
      have h1 : x ^ (j₁ - j₂) = k₁.1⁻¹ * k₂.1 := by
        rw [zpow_sub]
        have h2 : k₁.1⁻¹ * (k₁.1 * x ^ j₁) * (x ^ j₂)⁻¹ =
            k₁.1⁻¹ * (k₂.1 * x ^ j₂) * (x ^ j₂)⁻¹ := by rw [heq]
        simpa [mul_assoc] using h2
      rw [h1]
      exact K.mul_mem (K.inv_mem k₁.2) k₂.2
    have hq1 : qx ^ (j₁ - j₂) = 1 := by
      have : (QuotientGroup.mk (x ^ (j₁ - j₂)) : G ⧸ K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hdiff
      simpa [qx] using this
    have hdvd : (d : ℤ) ∣ j₁ - j₂ := orderOf_dvd_iff_zpow_eq_one.mpr hq1
    obtain ⟨t, ht⟩ := hdvd
    have hkrel : k₂ = k₁ * ⟨x ^ d, hxd⟩ ^ t := by
      ext
      simp only [Subgroup.coe_mul, Subgroup.coe_zpow]
      have h1 : x ^ (j₁ - j₂) = (x ^ d) ^ t := by
        rw [ht, zpow_mul, zpow_natCast]
      have h2 : k₁.1 * x ^ j₁ = k₂.1 * x ^ j₂ := heq
      rw [← h1, zpow_sub]
      calc k₂.1 = k₂.1 * x ^ j₂ * (x ^ j₂)⁻¹ := by group
        _ = k₁.1 * x ^ j₁ * (x ^ j₂)⁻¹ := by rw [← h2]
        _ = k₁.1 * (x ^ j₁ * (x ^ j₂)⁻¹) := by group
    have hφrel : φ k₂ = φ k₁ * (φ ⟨x ^ d, hxd⟩) ^ t := by
      rw [hkrel, map_mul, map_zpow]
    rw [hφrel, ← hwu, ← zpow_natCast, ← zpow_mul, ← ht, mul_assoc, ← zpow_add,
      sub_add_cancel]
  choose kfun jfun hkj using hmem
  let f : (K ⊔ Subgroup.zpowers x : Subgroup G) → ℂˣ := fun y => φ (kfun y) * wu ^ (jfun y)
  have hf_eq : ∀ (y : (K ⊔ Subgroup.zpowers x : Subgroup G)) (k : K) (j : ℤ),
      (y : G) = k.1 * x ^ j → f y = φ k * wu ^ j := by
    intro y k j hy
    exact hwd_int (kfun y) k (jfun y) j ((hkj y).symm.trans hy)
  refine ⟨{ toFun := f
            map_one' := by
              have h1 : ((1 : (K ⊔ Subgroup.zpowers x : Subgroup G)) : G) = (1 : K).1 * x ^ (0 : ℤ) := by
                simp
              rw [hf_eq 1 1 0 h1, map_one, zpow_zero, mul_one]
            map_mul' := fun y₁ y₂ => by
              have h12 : ((y₁ * y₂ : (K ⊔ Subgroup.zpowers x : Subgroup G)) : G) =
                  (kfun y₁ * kfun y₂).1 * x ^ (jfun y₁ + jfun y₂) := by
                simp only [Subgroup.coe_mul, hkj y₁, hkj y₂, zpow_add]
                exact mul_mul_mul_comm _ _ _ _
              rw [hf_eq (y₁ * y₂) (kfun y₁ * kfun y₂) (jfun y₁ + jfun y₂) h12, map_mul, zpow_add]
              change φ (kfun y₁) * φ (kfun y₂) * (wu ^ jfun y₁ * wu ^ jfun y₂) =
                (φ (kfun y₁) * wu ^ jfun y₁) * (φ (kfun y₂) * wu ^ jfun y₂)
              exact mul_mul_mul_comm _ _ _ _ }, ?_⟩
  intro k
  have hk : ((⟨k.1, Subgroup.mem_sup_left k.2⟩ : (K ⊔ Subgroup.zpowers x : Subgroup G)) : G) =
      k.1 * x ^ (0 : ℤ) := by simp
  change f ⟨k.1, Subgroup.mem_sup_left k.2⟩ = φ k
  rw [hf_eq _ k 0 hk, zpow_zero, mul_one]

private lemma extend_hom_top {G : Type*} [CommGroup G] [Fintype G]
    (K : Subgroup G) (φ : K →* ℂˣ) :
    ∃ ψ : G →* ℂˣ, ∀ k : K, ψ k.1 = φ k := by
  suffices h : ∀ (n : ℕ) (K : Subgroup G),
      Fintype.card G - Fintype.card K ≤ n →
      ∀ (φ : K →* ℂˣ), ∃ ψ : G →* ℂˣ, ∀ k : K, ψ k.1 = φ k from
    h (Fintype.card G - Fintype.card K) K le_rfl φ
  intro n
  induction n with
  | zero =>
    intro K hcard φ
    have hle : Fintype.card G ≤ Fintype.card K := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hcard)
    have htop : K = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      exact le_antisymm (Subgroup.card_le_card_group K) (by simpa [Nat.card_eq_fintype_card] using hle)
    refine ⟨{ toFun := fun g => φ ⟨g, htop.symm ▸ Subgroup.mem_top g⟩
              map_one' := map_one φ
              map_mul' := fun a b => map_mul φ ⟨a, htop.symm ▸ Subgroup.mem_top a⟩ ⟨b, htop.symm ▸ Subgroup.mem_top b⟩ },
      fun k => by rfl⟩
  | succ n ih =>
    intro K hcard φ
    by_cases htop : K = ⊤
    · refine ⟨{ toFun := fun g => φ ⟨g, htop.symm ▸ Subgroup.mem_top g⟩
                map_one' := map_one φ
                map_mul' := fun a b => map_mul φ ⟨a, htop.symm ▸ Subgroup.mem_top a⟩ ⟨b, htop.symm ▸ Subgroup.mem_top b⟩ },
        fun k => by rfl⟩
    · have hex : ∃ x : G, x ∉ K := by
        by_contra hall
        push Not at hall
        exact htop (Subgroup.ext fun x => ⟨fun _ => Subgroup.mem_top x, fun _ => hall x⟩)
      obtain ⟨x, hx⟩ := hex
      obtain ⟨φ', hφ'⟩ := extend_hom_one K φ x
      have hlt : Fintype.card K < Fintype.card (K ⊔ Subgroup.zpowers x : Subgroup G) := by
        apply Fintype.card_lt_of_injective_not_surjective
          (fun k : K => (⟨k.1, Subgroup.mem_sup_left k.2⟩ : (K ⊔ Subgroup.zpowers x : Subgroup G)))
        · intro a b hab
          exact Subtype.ext (congrArg (fun z : (K ⊔ Subgroup.zpowers x : Subgroup G) => (z : G)) hab)
        · intro hsurj
          obtain ⟨k, hk⟩ := hsurj ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩
          have hkx : k.1 = x := congrArg Subtype.val hk
          exact hx (hkx ▸ k.2)
      have hle' : Fintype.card G - Fintype.card (K ⊔ Subgroup.zpowers x : Subgroup G) ≤ n := by
        omega
      obtain ⟨ψ, hψ⟩ := ih (K ⊔ Subgroup.zpowers x) hle' φ'
      refine ⟨ψ, fun k => ?_⟩
      rw [← hφ' k, ← hψ ⟨k.1, Subgroup.mem_sup_left k.2⟩]

private lemma exists_hom_ne_one {G : Type*} [CommGroup G] [Fintype G]
    {g : G} (hg : g ≠ 1) :
    ∃ ψ : G →* ℂˣ, ψ g ≠ 1 := by
  let d : ℕ := orderOf g
  have hd : 1 < d := by
    have hpos := orderOf_pos g
    have hne1 : d ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
    omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  let ζu : ℂˣ := Units.mk0 ζ hζ0
  have hζd : ζu ^ d = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, ζu, Units.val_mk0, ζ]
    rw [← Complex.exp_nat_mul]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hd0, Complex.exp_two_pi_mul_I]
  have hζne1 : ζu ≠ 1 := by
    intro h
    have h1 : ζ = 1 := congrArg Units.val h
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp [this, Complex.I_ne_zero]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnd : (n : ℂ) * (d : ℂ) = 1 := by
      have h2 : (2 * Real.pi * Complex.I : ℂ) = (n : ℂ) * (d : ℂ) * (2 * Real.pi * Complex.I) := by
        calc (2 * Real.pi * Complex.I : ℂ)
            = (2 * Real.pi * Complex.I / (d : ℂ)) * (d : ℂ) := by rw [div_mul_cancel₀ _ hd0]
          _ = ((n : ℂ) * (2 * Real.pi * Complex.I)) * (d : ℂ) := by rw [hn]
          _ = (n : ℂ) * (d : ℂ) * (2 * Real.pi * Complex.I) := by ring
      exact mul_right_cancel₀ hpi (by simpa [one_mul] using h2.symm)
    have hndZ : n * (d : ℤ) = 1 := by exact_mod_cast hnd
    have hdvd : (d : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have hd1 : d = 1 := by
      have := Int.eq_one_of_dvd_one (by omega) hdvd
      omega
    omega
  have hmem : ∀ y : Subgroup.zpowers g, ∃ j : ℤ, (y : G) = g ^ j := fun y =>
    let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y.2
    ⟨k, hk.symm⟩
  have hwd : ∀ j₁ j₂ : ℤ, g ^ j₁ = g ^ j₂ → ζu ^ j₁ = ζu ^ j₂ := by
    intro j₁ j₂ heq
    have h1 : g ^ (j₁ - j₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
    have hdvd : (d : ℤ) ∣ j₁ - j₂ := orderOf_dvd_iff_zpow_eq_one.mpr h1
    obtain ⟨t, ht⟩ := hdvd
    have h2 : ζu ^ (j₁ - j₂) = 1 := by
      rw [ht, zpow_mul, zpow_natCast, hζd, one_zpow]
    rw [zpow_sub, mul_inv_eq_one] at h2
    exact h2
  choose jfun hj using hmem
  let φ : Subgroup.zpowers g →* ℂˣ :=
    { toFun := fun y => ζu ^ (jfun y)
      map_one' := by
        have h0 : g ^ (jfun 1) = g ^ (0 : ℤ) := by rw [← hj 1]; simp
        rw [hwd _ 0 h0, zpow_zero]
      map_mul' := fun y₁ y₂ => by
        have h12 : g ^ (jfun (y₁ * y₂)) = g ^ (jfun y₁ + jfun y₂) := by
          rw [← hj (y₁ * y₂), zpow_add, Subgroup.coe_mul, hj y₁, hj y₂]
        rw [hwd _ _ h12, zpow_add] }
  obtain ⟨ψ, hψ⟩ := extend_hom_top (Subgroup.zpowers g) φ
  refine ⟨ψ, ?_⟩
  have hgmem : g ∈ Subgroup.zpowers g := Subgroup.mem_zpowers g
  rw [hψ ⟨g, hgmem⟩]
  have h1 : g ^ (jfun ⟨g, hgmem⟩) = g ^ (1 : ℤ) := by
    simpa using (hj ⟨g, hgmem⟩).symm
  change ζu ^ (jfun ⟨g, hgmem⟩) ≠ 1
  rw [hwd _ 1 h1, zpow_one]
  exact hζne1

lemma exists_dirichlet_annihilator_ne_one {N : ℕ} [NeZero N]
    (H : Subgroup (ZMod N)ˣ) {g : (ZMod N)ˣ} (hg : g ∉ H) :
    ∃ ψ : DirichletCharacter ℂ N, (∀ h ∈ H, ψ (h : ZMod N) = 1) ∧ ψ (g : ZMod N) ≠ 1 := by
  have hq : (QuotientGroup.mk g : (ZMod N)ˣ ⧸ H) ≠ 1 := by
    intro h
    exact hg ((QuotientGroup.eq_one_iff g).mp h)
  obtain ⟨φ, hφ⟩ := exists_hom_ne_one hq
  let u : (ZMod N)ˣ →* ℂˣ := φ.comp (QuotientGroup.mk' H)
  let ψ : DirichletCharacter ℂ N := MulChar.ofUnitHom u
  refine ⟨ψ, ?_, ?_⟩
  · intro h hh
    have heq : ψ (h : ZMod N) = (u h : ℂ) := by simp [ψ]
    rw [heq]
    simp only [u, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    have h1 : (QuotientGroup.mk h : (ZMod N)ˣ ⧸ H) = 1 :=
      (QuotientGroup.eq_one_iff h).mpr hh
    rw [h1, map_one, Units.val_one]
  · have heq : ψ (g : ZMod N) = (u g : ℂ) := by simp [ψ]
    rw [heq]
    simp only [u, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    intro h1
    exact hφ (Units.ext h1)

lemma sum_annihilator {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ) (g : (ZMod N)ˣ) :
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let A := X.filter (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    (∑ χ ∈ A, χ (g : ZMod N)) = if g ∈ H then (A.card : ℂ) else 0 := by
  intro X A
  by_cases hg : g ∈ H
  · rw [ite_eq_left hg]
    calc ∑ χ ∈ A, χ (g : ZMod N)
        = ∑ _χ ∈ A, (1 : ℂ) := Finset.sum_congr rfl fun χ hχ => (Finset.mem_filter.mp hχ).2 g hg
      _ = (A.card : ℂ) := by simp
  · rw [ite_eq_right hg]
    obtain ⟨ψ, hψH, hψg⟩ := exists_dirichlet_annihilator_ne_one H hg
    have hshift : ψ (g : ZMod N) * (∑ χ ∈ A, χ (g : ZMod N)) = ∑ χ ∈ A, χ (g : ZMod N) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun χ _ => ψ * χ) ?_ ?_ ?_ ?_
      · intro χ hχ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun h hh => ?_⟩
        rw [MulChar.mul_apply, hψH h hh, (Finset.mem_filter.mp hχ).2 h hh, mul_one]
      · intro χ₁ _ χ₂ _ h
        exact mul_left_cancel h
      · intro χ hχ
        refine ⟨ψ⁻¹ * χ, ?_, mul_inv_cancel_left ψ χ⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun h hh => ?_⟩
        rw [MulChar.mul_apply, (Finset.mem_filter.mp hχ).2 h hh, mul_one]
        have h1 : ψ⁻¹ (h : ZMod N) * ψ (h : ZMod N) = 1 := by
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply h.isUnit]
        rw [hψH h hh, mul_one] at h1
        exact h1
      · intro χ _
        rw [MulChar.mul_apply]
    have h0 : (ψ (g : ZMod N) - 1) * (∑ χ ∈ A, χ (g : ZMod N)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hψg)

lemma sum_units_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    (∑ u : (ZMod N)ˣ, χ (u : ZMod N)) = 0 := by
  have hex : ∃ g : (ZMod N)ˣ, χ (g : ZMod N) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    ext u
    rw [hall u, MulChar.one_apply u.isUnit]
  obtain ⟨g, hg⟩ := hex
  have hshift : χ (g : ZMod N) * (∑ u : (ZMod N)ˣ, χ (u : ZMod N)) =
      ∑ u : (ZMod N)ˣ, χ (u : ZMod N) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => g * u) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact mul_left_cancel h
    · intro u _; exact ⟨g⁻¹ * u, Finset.mem_univ _, mul_inv_cancel_left g u⟩
    · intro u _; rw [Units.val_mul, map_mul]
  have h0 : (χ (g : ZMod N) - 1) * (∑ u : (ZMod N)ˣ, χ (u : ZMod N)) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hg)

end FerrNextCosetSkewAux

theorem Conjectures.Goldbach.FerrNextCosetSkew : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    ∀ H : Subgroup (ZMod N)ˣ,
    let A := X.filter (fun χ : DirichletCharacter ℂ N => ∀ h ∈ H, χ (h : ZMod N) = 1)
    let C := fun u : (ZMod N)ˣ => (P.filter (fun a => u⁻¹ * a ∈ H)).card
    ((∃ u v : (ZMod N)ˣ, C u ≠ C v) ↔ (∃ χ ∈ A, χ ≠ 1 ∧ χ (-1) = 1 ∧ S χ ≠ 0))) := by
  classical
  intro N _ _ _ P X S H A C
  have hneg : ∀ χ : DirichletCharacter ℂ N, χ (-1) * S χ = S χ := by
    intro χ
    change χ (-1) * (∑ a ∈ P, χ (a : ZMod N)) = ∑ a ∈ P, χ (a : ZMod N)
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Units.val_neg] using ⟨ha.2.2, ha.2.1⟩
    · intro a₁ _ a₂ _ h; exact neg_injective h
    · intro a ha
      refine ⟨-a, ?_, neg_neg a⟩
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Units.val_neg] using ⟨ha.2.2, ha.2.1⟩
    · intro a _
      rw [← map_mul, Units.val_neg, neg_one_mul]
  have heven_of_ne : ∀ χ : DirichletCharacter ℂ N, S χ ≠ 0 → χ (-1) = 1 := by
    intro χ hS
    have h0 : (χ (-1) - 1) * S χ = 0 := by linear_combination hneg χ
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hS)
  have h1A : (1 : DirichletCharacter ℂ N) ∈ A := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h _ => MulChar.one_apply h.isUnit⟩
  constructor
  · rintro ⟨u, v, huv⟩
    by_contra hno
    push Not at hno
    have hzero : ∀ χ ∈ A, χ ≠ 1 → S χ = 0 := by
      intro χ hχ hne1
      by_contra hS
      exact hS (hno χ hχ hne1 (heven_of_ne χ hS))
    have hrec : ∀ w : (ZMod N)ˣ, (A.card : ℂ) * (C w : ℂ) = S 1 := by
      intro w
      have hterm : ∀ χ : DirichletCharacter ℂ N, ∀ a : (ZMod N)ˣ,
          star (χ (w : ZMod N)) * χ (a : ZMod N) = χ ((w⁻¹ * a : (ZMod N)ˣ) : ZMod N) := by
        intro χ a
        rw [← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply,
          Ring.inverse_unit, ← map_mul, Units.val_mul]
      have h1 : (∑ χ ∈ A, star (χ (w : ZMod N)) * S χ) = (A.card : ℂ) * (C w : ℂ) := by
        calc ∑ χ ∈ A, star (χ (w : ZMod N)) * S χ
            = ∑ χ ∈ A, ∑ a ∈ P, star (χ (w : ZMod N)) * χ (a : ZMod N) :=
              Finset.sum_congr rfl fun χ _ => Finset.mul_sum P _ _
          _ = ∑ a ∈ P, ∑ χ ∈ A, star (χ (w : ZMod N)) * χ (a : ZMod N) := Finset.sum_comm
          _ = ∑ a ∈ P, ∑ χ ∈ A, χ ((w⁻¹ * a : (ZMod N)ˣ) : ZMod N) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun χ _ => hterm χ a
          _ = ∑ a ∈ P, if w⁻¹ * a ∈ H then (A.card : ℂ) else 0 :=
              Finset.sum_congr rfl fun a _ => FerrNextCosetSkewAux.sum_annihilator H (w⁻¹ * a)
          _ = (A.card : ℂ) * (C w : ℂ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 : (∑ χ ∈ A, star (χ (w : ZMod N)) * S χ) = S 1 := by
        rw [← Finset.add_sum_erase A _ h1A]
        have herase : ∑ χ ∈ A.erase 1, star (χ (w : ZMod N)) * S χ = 0 := by
          refine Finset.sum_eq_zero fun χ hχ => ?_
          rw [Finset.mem_erase] at hχ
          rw [hzero χ hχ.2 hχ.1, mul_zero]
        rw [herase, add_zero, MulChar.one_apply w.isUnit, star_one, one_mul]
      exact h1.symm.trans h2
    have heqC : (A.card : ℂ) * (C u : ℂ) = (A.card : ℂ) * (C v : ℂ) := by
      rw [hrec u, hrec v]
    have hApos : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, h1A⟩).ne'
    have hCeq : (C u : ℂ) = (C v : ℂ) := mul_left_cancel₀ hApos heqC
    exact huv (Nat.cast_injective hCeq)
  · rintro ⟨χ, hχA, hχne1, _, hSχ⟩
    by_contra hconst
    push Not at hconst
    have hCconst : ∀ u : (ZMod N)ˣ, C u = C 1 := fun u => hconst u 1
    have hleft : (∑ u : (ZMod N)ˣ, χ (u : ZMod N) * (C u : ℂ)) = 0 := by
      calc ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * (C u : ℂ)
          = ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * (C 1 : ℂ) := by
            refine Finset.sum_congr rfl fun u _ => by rw [hCconst u]
        _ = (∑ u : (ZMod N)ˣ, χ (u : ZMod N)) * (C 1 : ℂ) := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [FerrNextCosetSkewAux.sum_units_eq_zero hχne1, zero_mul]
    have hright : (∑ u : (ZMod N)ˣ, χ (u : ZMod N) * (C u : ℂ)) =
        (Fintype.card H : ℂ) * S χ := by
      have hCsum : ∀ u : (ZMod N)ˣ, (C u : ℂ) = ∑ a ∈ P, if u⁻¹ * a ∈ H then (1 : ℂ) else 0 := by
        intro u
        simp [C]
      calc ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * (C u : ℂ)
          = ∑ u : (ZMod N)ˣ, ∑ a ∈ P, if u⁻¹ * a ∈ H then χ (u : ZMod N) else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hCsum u, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        _ = ∑ a ∈ P, ∑ u : (ZMod N)ˣ, if u⁻¹ * a ∈ H then χ (u : ZMod N) else 0 := Finset.sum_comm
        _ = ∑ a ∈ P, (Fintype.card H : ℂ) * χ (a : ZMod N) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter]
            have hbij : (∑ u ∈ (Finset.univ : Finset (ZMod N)ˣ).filter (fun u => u⁻¹ * a ∈ H), χ (u : ZMod N)) =
                ∑ _h : H, χ (a : ZMod N) := by
              refine Finset.sum_bij (fun u hu => ⟨a⁻¹ * u, ?_⟩) ?_ ?_ ?_ ?_
              · have hm : u⁻¹ * a ∈ H := (Finset.mem_filter.mp hu).2
                have hinv := H.inv_mem hm
                simpa [mul_inv_rev] using hinv
              · intro _ _; exact Finset.mem_univ _
              · intro u₁ _ u₂ _ h
                have h1 : a⁻¹ * u₁ = a⁻¹ * u₂ := congrArg Subtype.val h
                exact mul_left_cancel h1
              · intro h _
                refine ⟨a * h.1, ?_, by ext; simp⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have : (a * h.1)⁻¹ * a = h.1⁻¹ := by group
                rw [this]
                exact H.inv_mem h.2
              · intro u hu
                have hm : a⁻¹ * u ∈ H := by
                  have := H.inv_mem (Finset.mem_filter.mp hu).2
                  simpa [mul_inv_rev] using this
                have hχh : χ ((a⁻¹ * u : (ZMod N)ˣ) : ZMod N) = 1 :=
                  (Finset.mem_filter.mp hχA).2 (a⁻¹ * u) hm
                calc χ (u : ZMod N) = χ ((a * (a⁻¹ * u) : (ZMod N)ˣ) : ZMod N) := by
                      congr 1; simp
                  _ = χ (a : ZMod N) * χ ((a⁻¹ * u : (ZMod N)ˣ) : ZMod N) := by
                      rw [Units.val_mul, map_mul]
                  _ = χ (a : ZMod N) := by rw [hχh, mul_one]
            rw [hbij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Fintype.card H : ℂ) * S χ := (Finset.mul_sum P _ _).symm
    have h0 : (Fintype.card H : ℂ) * S χ = 0 := hright.symm.trans hleft
    have hHpos : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact hSχ ((mul_eq_zero.mp h0).resolve_left hHpos)
