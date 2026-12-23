import Mathlib

open scoped commutatorElement

namespace SolvableInvariantLineProof

/-! ### 1. Arithmetic bounds -/

private lemma bound_mono {a b : ℕ} (h : a ≤ b) :
    a ^ 2 * (a ^ 2).factorial ≤ b ^ 2 * (b ^ 2).factorial := by
  have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left h 2
  exact Nat.mul_le_mul hsq (Nat.factorial_le hsq)

private lemma bound_imprimitive {r m : ℕ} (hr : 1 ≤ r) :
    r * (m ^ 2 * (m ^ 2).factorial) ≤ (r * m) ^ 2 * ((r * m) ^ 2).factorial := by
  have h1 : r * m ^ 2 ≤ (r * m) ^ 2 := by
    have : r ≤ r ^ 2 := by nlinarith
    calc r * m ^ 2 ≤ r ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ this
      _ = (r * m) ^ 2 := by ring
  have h2 : m ^ 2 ≤ (r * m) ^ 2 := by
    have : m ≤ r * m := Nat.le_mul_of_pos_left m hr
    exact Nat.pow_le_pow_left this 2
  calc r * (m ^ 2 * (m ^ 2).factorial)
      = (r * m ^ 2) * (m ^ 2).factorial := by ring
    _ ≤ (r * m) ^ 2 * ((r * m) ^ 2).factorial := Nat.mul_le_mul h1 (Nat.factorial_le h2)

private lemma bound_tensor {d1 k : ℕ} (hd1 : 2 ≤ d1) (hk : 1 ≤ k) :
    (d1 ^ 2 * (d1 ^ 2).factorial) * (k ^ 2 * (k ^ 2).factorial) ≤
      (d1 * k) ^ 2 * ((d1 * k) ^ 2).factorial := by
  have hfac : (d1 ^ 2).factorial * (k ^ 2).factorial ≤ ((d1 * k) ^ 2).factorial := by
    by_cases hk1 : k = 1
    · subst hk1
      simp
    · have hk2 : 2 ≤ k := by omega
      have hsum : d1 ^ 2 + k ^ 2 ≤ (d1 * k) ^ 2 := by
        have h1 : 4 ≤ d1 ^ 2 := by nlinarith
        have h2 : 4 ≤ k ^ 2 := by nlinarith
        nlinarith
      have hdvd : (d1 ^ 2).factorial * (k ^ 2).factorial ∣ (d1 ^ 2 + k ^ 2).factorial :=
        Nat.factorial_mul_factorial_dvd_factorial_add (d1 ^ 2) (k ^ 2)
      exact (Nat.le_of_dvd (Nat.factorial_pos _) hdvd).trans (Nat.factorial_le hsum)
  calc (d1 ^ 2 * (d1 ^ 2).factorial) * (k ^ 2 * (k ^ 2).factorial)
      = (d1 * k) ^ 2 * ((d1 ^ 2).factorial * (k ^ 2).factorial) := by ring
    _ ≤ (d1 * k) ^ 2 * ((d1 * k) ^ 2).factorial := Nat.mul_le_mul_left _ hfac

/-! ### 2. Subgroup index helpers -/

private lemma finiteIndex_and_index_le_of_hom {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (f : G →* Q) : f.ker.FiniteIndex ∧ f.ker.index ≤ Nat.card Q := by
  have : Finite (G ⧸ f.ker) :=
    Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).toEquiv.symm
  have hfi : f.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card (G ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hle : Nat.card f.range ≤ Nat.card Q :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  refine ⟨hfi, ?_⟩
  rw [Subgroup.index_eq_card, hcard]
  exact hle

private lemma map_subtype_finiteIndex_and_index {G : Type*} [Group G]
    (H1 : Subgroup G) [H1.FiniteIndex] (H2 : Subgroup H1) [H2.FiniteIndex] :
    (H2.map H1.subtype).FiniteIndex ∧ (H2.map H1.subtype).index = H1.index * H2.index := by
  have hle : H2.map H1.subtype ≤ H1 := Subgroup.map_subtype_le H2
  have hker : H1.subtype.ker ≤ H2 := by
    rw [Subgroup.ker_subtype]
    exact bot_le
  have hsub : (H2.map H1.subtype).subgroupOf H1 = H2 :=
    Subgroup.comap_map_eq_self hker
  have hrel : (H2.map H1.subtype).relIndex H1 = H2.index := by
    rw [Subgroup.relIndex, hsub]
  have hidx : (H2.map H1.subtype).index = H1.index * H2.index := by
    have h := Subgroup.relIndex_mul_index hle
    rw [hrel] at h
    linarith
  have hne : (H2.map H1.subtype).index ≠ 0 := by
    rw [hidx]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  exact ⟨⟨hne⟩, hidx⟩

/-! ### 3. Character group cardinality bound for finite abelian groups -/

private lemma card_roots_of_unity_le {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) :
    Finite {u : Kˣ | u ^ m = 1} ∧ Nat.card {u : Kˣ | u ^ m = 1} ≤ m := by
  classical
  let P : Polynomial K := Polynomial.X ^ m - 1
  have hdegP : P.natDegree = m := by
    dsimp [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow m
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact hm
  have hP_ne : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdegP
    omega
  have hdeg_le : P.roots.toFinset.card ≤ m := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = m := hdegP
  let f : {u : Kˣ | u ^ m = 1} → P.roots.toFinset := fun x =>
    ⟨(x.1 : K), by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      dsimp [P]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hx : ((x.1 ^ m : Kˣ) : K) = ((1 : Kˣ) : K) := congrArg Units.val x.2
      rw [Units.val_pow_eq_pow_val, Units.val_one] at hx
      rw [hx, sub_self]⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val hxy
  have : Finite {u : Kˣ | u ^ m = 1} := Finite.of_injective f hf
  refine ⟨inferInstance, ?_⟩
  have hle : Nat.card {u : Kˣ | u ^ m = 1} ≤ Nat.card P.roots.toFinset :=
    Nat.card_le_card_of_injective f hf
  calc Nat.card {u : Kˣ | u ^ m = 1} ≤ Nat.card P.roots.toFinset := hle
    _ = P.roots.toFinset.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
    _ ≤ m := hdeg_le

private lemma card_hom_units_zpowers_le {A K : Type*} [CommGroup A] [Finite A] [Field K]
    (a : A) :
    Finite (Subgroup.zpowers a →* Kˣ) ∧
      Nat.card (Subgroup.zpowers a →* Kˣ) ≤ Nat.card (Subgroup.zpowers a) := by
  classical
  have hm : 0 < orderOf a := orderOf_pos a
  let S := {u : Kˣ | u ^ orderOf a = 1}
  have ⟨hSfin, hScard⟩ := card_roots_of_unity_le (K := K) hm
  have : Finite S := hSfin
  let ev : (Subgroup.zpowers a →* Kˣ) → S := fun φ =>
    ⟨φ ⟨a, Subgroup.mem_zpowers a⟩, by
      change (φ ⟨a, Subgroup.mem_zpowers a⟩) ^ orderOf a = 1
      rw [← map_pow]
      have hpow : (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) ^ orderOf a = 1 := by
        apply Subtype.ext
        simp [pow_orderOf_eq_one]
      rw [hpow, map_one]⟩
  have hev : Function.Injective ev := by
    intro φ₁ φ₂ h
    have ha : φ₁ ⟨a, Subgroup.mem_zpowers a⟩ = φ₂ ⟨a, Subgroup.mem_zpowers a⟩ :=
      congrArg Subtype.val h
    ext ⟨x, hx⟩
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
    have hx_eq : (⟨a ^ k, hx⟩ : Subgroup.zpowers a) = (⟨a, Subgroup.mem_zpowers a⟩) ^ k := by
      apply Subtype.ext
      simp
    rw [hx_eq, map_zpow, map_zpow, ha]
  have : Finite (Subgroup.zpowers a →* Kˣ) := Finite.of_injective ev hev
  refine ⟨inferInstance, ?_⟩
  have hord : Nat.card (Subgroup.zpowers a) = orderOf a := Nat.card_zpowers a
  rw [hord]
  exact (Nat.card_le_card_of_injective ev hev).trans hScard

private lemma card_hom_units_le_aux (K : Type*) [Field K] :
    ∀ n : ℕ, ∀ (A : Type*) [CommGroup A] [Finite A], Nat.card A = n →
      Finite (A →* Kˣ) ∧ Nat.card (A →* Kˣ) ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A _ _ hcard
    let : Fintype A := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card] at hcard
    by_cases h1 : n ≤ 1
    · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have : Subsingleton (A →* Kˣ) := by
        refine ⟨fun f g => ?_⟩
        ext x
        rw [Subsingleton.elim x 1, map_one, map_one]
      have hle : Nat.card (A →* Kˣ) ≤ 1 := by
        let : Fintype (A →* Kˣ) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      have hpos : 0 < n := by rw [← hcard]; exact Fintype.card_pos
      exact ⟨inferInstance, by omega⟩
    · have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, ha⟩ := exists_ne (1 : A)
      let B : Subgroup A := Subgroup.zpowers a
      have hBnt : Nontrivial B :=
        ⟨⟨1, B.one_mem⟩, ⟨a, Subgroup.mem_zpowers a⟩, fun h => ha (congrArg Subtype.val h).symm⟩
      have hBgt : 1 < Nat.card B := by
        let : Fintype B := Fintype.ofFinite B
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff_nontrivial.mpr hBnt
      let Q := A ⧸ B
      have hmul : Nat.card Q * Nat.card B = Nat.card A :=
        (Subgroup.card_eq_card_quotient_mul_card_subgroup B).symm
      have hQpos : 0 < Nat.card Q := Nat.card_pos
      have hQlt : Nat.card Q < n := by
        rw [← hcard, ← Nat.card_eq_fintype_card, ← hmul]
        nlinarith
      have ⟨hQfin, hQle⟩ := ih (Nat.card Q) hQlt Q rfl
      have : Finite (Q →* Kˣ) := hQfin
      have ⟨hBfin, hBle⟩ := card_hom_units_zpowers_le (K := K) a
      have : Finite (B →* Kˣ) := hBfin
      let res : (A →* Kˣ) →* (B →* Kˣ) :=
        { toFun := fun φ => φ.comp B.subtype
          map_one' := by ext x; rfl
          map_mul' := fun φ₁ φ₂ => by ext x; rfl }
      let eKer : res.ker ≃ (Q →* Kˣ) :=
        { toFun := fun φ => QuotientGroup.lift B φ.1 (fun b hb => by
            have h := φ.2
            change φ.1.comp B.subtype = 1 at h
            exact DFunLike.congr_fun h ⟨b, hb⟩)
          invFun := fun ψ => ⟨ψ.comp (QuotientGroup.mk' B), by
            change (ψ.comp (QuotientGroup.mk' B)).comp B.subtype = 1
            apply MonoidHom.ext
            rintro ⟨b, hb⟩
            change ψ (b : Q) = 1
            rw [(QuotientGroup.eq_one_iff b).mpr hb, map_one]⟩
          left_inv := fun φ => by ext x; rfl
          right_inv := fun ψ => by
            apply MonoidHom.ext
            intro q
            induction q using QuotientGroup.induction_on with
            | H x => rfl }
      have : Finite res.ker := Finite.of_equiv (Q →* Kˣ) eKer.symm
      have : Finite res.range := Subtype.finite
      have : Finite ((A →* Kˣ) ⧸ res.ker) :=
        Finite.of_equiv res.range (QuotientGroup.quotientKerEquivRange res).toEquiv.symm
      have : Finite (A →* Kˣ) := by
        have e := Subgroup.groupEquivQuotientProdSubgroup (s := res.ker)
        exact Finite.of_equiv _ e.symm
      refine ⟨inferInstance, ?_⟩
      have htot : Nat.card (A →* Kˣ) = Nat.card ((A →* Kˣ) ⧸ res.ker) * Nat.card res.ker :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup res.ker
      have hquot : Nat.card ((A →* Kˣ) ⧸ res.ker) = Nat.card res.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv
      have hrng : Nat.card res.range ≤ Nat.card (B →* Kˣ) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hker : Nat.card res.ker = Nat.card (Q →* Kˣ) := Nat.card_congr eKer
      rw [htot, hquot, hker, ← hcard, ← Nat.card_eq_fintype_card, ← hmul]
      calc Nat.card res.range * Nat.card (Q →* Kˣ)
          ≤ Nat.card (B →* Kˣ) * Nat.card Q := Nat.mul_le_mul hrng hQle
        _ ≤ Nat.card B * Nat.card Q := Nat.mul_le_mul_right _ hBle
        _ = Nat.card Q * Nat.card B := Nat.mul_comm _ _

private lemma card_hom_units_le {A K : Type*} [CommGroup A] [Finite A] [Field K] :
    Finite (A →* Kˣ) ∧ Nat.card (A →* Kˣ) ≤ Nat.card A :=
  card_hom_units_le_aux K (Nat.card A) A rfl

/-! ### 4. Representations, invariance, simplicity, and Schur's lemma -/

private lemma finrank_iSup_eq_sum {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype ι] {A : ι → Submodule K V} (hind : iSupIndep A) :
    Module.finrank K ↥(⨆ i, A i) = ∑ i, Module.finrank K (A i) := by
  classical
  have h : ∀ s : Finset ι, Module.finrank K ↥(⨆ i ∈ s, A i) = ∑ i ∈ s, Module.finrank K (A i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset ι), A i) = ⊥ := by simp
      rw [hbot, finrank_bot, Finset.sum_empty]
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      have hsup : (⨆ i ∈ insert a s, A i) = A a ⊔ ⨆ i ∈ s, A i := by
        apply le_antisymm
        · refine iSup₂_le (fun i hi => ?_)
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂_of_le i his le_rfl)
        · exact sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a s) le_rfl)
            (iSup₂_le (fun i his => le_iSup₂_of_le i (Finset.mem_insert_of_mem his) le_rfl))
      rw [hsup]
      have hdisj : Disjoint (A a) (⨆ i ∈ s, A i) := by
        have hd := (iSupIndep_def.mp hind) a
        refine hd.mono_right (iSup₂_le fun i his => ?_)
        have hne : i ≠ a := fun h => has (h ▸ his)
        exact le_iSup₂_of_le i hne le_rfl
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A a) (⨆ i ∈ s, A i)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
      rw [h1, ih]
  have huniv : (⨆ i ∈ (Finset.univ : Finset ι), A i) = ⨆ i, A i := by
    apply le_antisymm
    · exact iSup₂_le (fun i _ => le_iSup A i)
    · exact iSup_le (fun i => le_iSup₂_of_le i (Finset.mem_univ i) le_rfl)
  rw [← huniv, h Finset.univ]

private lemma map_rep_mul {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (g₁ g₂ : G) (W : Submodule K V) :
    (W.map (ρ g₂).toLinearMap).map (ρ g₁).toLinearMap = W.map (ρ (g₁ * g₂)).toLinearMap := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, map_mul]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨ρ g₂ w, ⟨w, hw, rfl⟩, rfl⟩

private lemma map_rep_one {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (W : Submodule K V) :
    W.map (ρ 1).toLinearMap = W := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, map_one]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · intro hv; exact ⟨v, hv, rfl⟩

private def IsInv {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (W : Submodule K V) : Prop :=
  ∀ g : G, ∀ v ∈ W, ρ g v ∈ W

private def restrictRep {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (W : Submodule K V) (hW : IsInv ρ W) : G →* (W ≃ₗ[K] W) where
  toFun g :=
    { toFun := fun x => ⟨ρ g x.1, hW g x.1 x.2⟩
      invFun := fun x => ⟨ρ g⁻¹ x.1, hW g⁻¹ x.1 x.2⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add (ρ g) x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul (ρ g) c x.1
      left_inv := fun x => by
        apply Subtype.ext
        change ρ g⁻¹ (ρ g x.1) = x.1
        have h : (ρ g⁻¹ * ρ g) x.1 = x.1 := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
        exact h
      right_inv := fun x => by
        apply Subtype.ext
        change ρ g (ρ g⁻¹ x.1) = x.1
        have h : (ρ g * ρ g⁻¹) x.1 = x.1 := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
        exact h }
  map_one' := by
    ext x
    change ρ 1 x.1 = x.1
    rw [map_one]; rfl
  map_mul' g₁ g₂ := by
    ext x
    change ρ (g₁ * g₂) x.1 = ρ g₁ (ρ g₂ x.1)
    rw [map_mul]; rfl

private def IsSimpleRep {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) : Prop :=
  ∀ W : Submodule K V, IsInv ρ W → W = ⊥ ∨ W = ⊤

private lemma schur_end_scalar {K V G : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V] [Group G]
    {ρ : G →* (V ≃ₗ[K] V)} (hS : IsSimpleRep ρ)
    (f : V →ₗ[K] V) (hf : ∀ g v, f (ρ g v) = ρ g (f v)) :
    ∃ c : K, f = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  let E : Submodule K V := Module.End.eigenspace f c
  have hE_inv : IsInv ρ E := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [hf g v, hv, map_smul]
  have hE_ne : E ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hc
  have hE_top : E = ⊤ := (hS E hE_inv).resolve_left hE_ne
  refine ⟨c, ?_⟩
  ext v
  have hv : v ∈ E := by rw [hE_top]; trivial
  exact Module.End.mem_eigenspace_iff.mp hv

private lemma simple_of_comm_finrank_eq_one {K V G : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V] [Group G]
    {ρ : G →* (V ≃ₗ[K] V)} (hS : IsSimpleRep ρ)
    (hcomm : ∀ g₁ g₂, ρ g₁ * ρ g₂ = ρ g₂ * ρ g₁) :
    Module.finrank K V = 1 ∧ ∀ g : G, ∃ c : K, (ρ g).toLinearMap = c • LinearMap.id := by
  have hscal : ∀ g : G, ∃ c : K, (ρ g).toLinearMap = c • LinearMap.id := by
    intro g
    apply schur_end_scalar hS (ρ g).toLinearMap
    intro h v
    have hc := hcomm g h
    exact DFunLike.congr_fun hc v
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let L := K ∙ v
  have hL_inv : IsInv ρ L := by
    intro g x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hscal g
    have hgx : ρ g (a • v) = (c * a) • v := by
      calc ρ g (a • v) = (ρ g).toLinearMap (a • v) := rfl
        _ = (c • LinearMap.id) (a • v) := by rw [hc]
        _ = c • (a • v) := rfl
        _ = (c * a) • v := by rw [mul_smul]
    rw [hgx]
    exact Submodule.mem_span_singleton.mpr ⟨c * a, rfl⟩
  have hL_ne : L ≠ ⊥ := by
    intro h
    apply hv
    have : v ∈ (⊥ : Submodule K V) := h ▸ Submodule.mem_span_singleton_self v
    exact (Submodule.mem_bot K).mp this
  have hL_top : L = ⊤ := (hS L hL_inv).resolve_left hL_ne
  refine ⟨?_, hscal⟩
  rw [← finrank_top K V, ← hL_top]
  exact finrank_span_singleton hv

private lemma schur_hom_eq_zero_or_bijective {K V₁ V₂ G : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [Group G]
    {ρ₁ : G →* (V₁ ≃ₗ[K] V₁)} {ρ₂ : G →* (V₂ ≃ₗ[K] V₂)}
    (hS₁ : IsSimpleRep ρ₁) (hS₂ : IsSimpleRep ρ₂)
    (f : V₁ →ₗ[K] V₂) (hf : ∀ g v, f (ρ₁ g v) = ρ₂ g (f v)) :
    f = 0 ∨ Function.Bijective f := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right
    have hker_inv : IsInv ρ₁ (LinearMap.ker f) := by
      intro g v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hf g v, hv, map_zero]
    have hker_ne_top : LinearMap.ker f ≠ ⊤ := by
      intro htop
      apply h0
      ext v
      have : v ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
      exact this
    have hker_bot : LinearMap.ker f = ⊥ := (hS₁ _ hker_inv).resolve_right hker_ne_top
    have hrng_inv : IsInv ρ₂ (LinearMap.range f) := by
      intro g y hy
      rcases hy with ⟨v, rfl⟩
      exact ⟨ρ₁ g v, hf g v⟩
    have hrng_ne_bot : LinearMap.range f ≠ ⊥ := by
      intro hbot
      apply h0
      ext v
      have : f v ∈ (⊥ : Submodule K V₂) := hbot ▸ LinearMap.mem_range_self f v
      exact (Submodule.mem_bot K).mp this
    have hrng_top : LinearMap.range f = ⊤ := (hS₂ _ hrng_inv).resolve_left hrng_ne_bot
    exact ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrng_top⟩

/-! ### 5. Isotypic decomposition & Clifford's theorem -/

private def EquivRep {K V₁ V₂ G : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [Group G]
    (ρ₁ : G →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : G →* (V₂ ≃ₗ[K] V₂)) : Prop :=
  ∃ e : V₁ ≃ₗ[K] V₂, ∀ g v, e (ρ₁ g v) = ρ₂ g (e v)

private lemma equivRep_refl {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) : EquivRep ρ ρ :=
  ⟨LinearEquiv.refl K V, fun _ _ => rfl⟩

private lemma equivRep_symm {K V₁ V₂ G : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [Group G]
    {ρ₁ : G →* (V₁ ≃ₗ[K] V₁)} {ρ₂ : G →* (V₂ ≃ₗ[K] V₂)}
    (h : EquivRep ρ₁ ρ₂) : EquivRep ρ₂ ρ₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun g v => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

private lemma equivRep_trans {K V₁ V₂ V₃ G : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] [Group G]
    {ρ₁ : G →* (V₁ ≃ₗ[K] V₁)} {ρ₂ : G →* (V₂ ≃ₗ[K] V₂)} {ρ₃ : G →* (V₃ ≃ₗ[K] V₃)}
    (h₁₂ : EquivRep ρ₁ ρ₂) (h₂₃ : EquivRep ρ₂ ρ₃) : EquivRep ρ₁ ρ₃ := by
  rcases h₁₂ with ⟨e₁, he₁⟩
  rcases h₂₃ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun g v => by simp [he₁, he₂]⟩

private lemma simple_exists_min_inv {K V G : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) :
    ∃ (W : Submodule K V) (hW : IsInv ρ W), W ≠ ⊥ ∧ IsSimpleRep (restrictRep ρ W hW) := by
  classical
  let S : Set ℕ := {d | ∃ W : Submodule K V, IsInv ρ W ∧ W ≠ ⊥ ∧ Module.finrank K W = d}
  have hSne : S.Nonempty := ⟨Module.finrank K (⊤ : Submodule K V), ⊤, fun _ _ _ => trivial,
    top_ne_bot, rfl⟩
  let d0 := Nat.find hSne
  obtain ⟨W, hW, hWne, hWdim⟩ := Nat.find_spec hSne
  refine ⟨W, hW, hWne, ?_⟩
  intro U hU
  by_cases hUbot : U = ⊥
  · exact Or.inl hUbot
  · right
    let U' : Submodule K V := U.map W.subtype
    have hU'_inv : IsInv ρ U' := by
      intro g v hv
      rcases hv with ⟨u, hu, rfl⟩
      exact ⟨(restrictRep ρ W hW) g u, hU g u hu, rfl⟩
    have hU'_ne : U' ≠ ⊥ := by
      intro hbot
      apply hUbot
      ext u
      simp only [Submodule.mem_bot]
      constructor
      · intro hu
        have : (u : V) ∈ (⊥ : Submodule K V) := hbot ▸ ⟨u, hu, rfl⟩
        exact Subtype.ext ((Submodule.mem_bot K).mp this)
      · rintro rfl; exact U.zero_mem
    have hle : d0 ≤ Module.finrank K U' := Nat.find_min' hSne ⟨U', hU'_inv, hU'_ne, rfl⟩
    have hdimU : Module.finrank K U' = Module.finrank K U :=
      Submodule.finrank_map_subtype_eq W U
    have hUleW : Module.finrank K U ≤ Module.finrank K W := Submodule.finrank_le U
    have heq : Module.finrank K U = Module.finrank K W := by omega
    exact Submodule.eq_top_of_finrank_eq heq

private lemma map_inv_normal {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (N : Subgroup G) [hN : N.Normal]
    (W : Submodule K V) (hW : IsInv (ρ.comp N.subtype) W) (g : G) :
    IsInv (ρ.comp N.subtype) (W.map (ρ g).toLinearMap) := by
  intro n v hv
  rcases hv with ⟨w, hw, rfl⟩
  let n' : N := ⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩
  refine ⟨ρ n'.1 w, hW n' w hw, ?_⟩
  change ρ g (ρ (g⁻¹ * n.1 * g) w) = ρ n.1 (ρ g w)
  have h1 : g * (g⁻¹ * n.1 * g) = n.1 * g := by group
  calc ρ g (ρ (g⁻¹ * n.1 * g) w)
      = (ρ g * ρ (g⁻¹ * n.1 * g)) w := rfl
    _ = ρ (g * (g⁻¹ * n.1 * g)) w := by rw [← map_mul]
    _ = ρ (n.1 * g) w := by rw [h1]
    _ = (ρ n.1 * ρ g) w := by rw [map_mul]
    _ = ρ n.1 (ρ g w) := rfl

private lemma map_simple_normal {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (N : Subgroup G) [hN : N.Normal]
    (W : Submodule K V) (hW : IsInv (ρ.comp N.subtype) W)
    (hS : IsSimpleRep (restrictRep (ρ.comp N.subtype) W hW)) (g : G) :
    IsSimpleRep (restrictRep (ρ.comp N.subtype) (W.map (ρ g).toLinearMap) (map_inv_normal ρ N W hW g)) := by
  intro U hU
  let eWg : W ≃ₗ[K] (W.map (ρ g).toLinearMap) :=
    { toFun := fun w => ⟨ρ g w.1, ⟨w.1, w.2, rfl⟩⟩
      invFun := fun v => ⟨ρ g⁻¹ v.1, by
        rcases v.2 with ⟨w, hw, hwg⟩
        have : ρ g⁻¹ v.1 = w := by
          rw [← hwg]; change (ρ g⁻¹ * ρ g) w = w; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [this]; exact hw⟩
      map_add' := fun a b => by apply Subtype.ext; exact map_add (ρ g) a.1 b.1
      map_smul' := fun c a => by apply Subtype.ext; exact map_smul (ρ g) c a.1
      left_inv := fun a => by
        apply Subtype.ext; change (ρ g⁻¹ * ρ g) a.1 = a.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun b => by
        apply Subtype.ext; change (ρ g * ρ g⁻¹) b.1 = b.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl }
  let U' : Submodule K W := U.comap eWg.toLinearMap
  have hU'_inv : IsInv (restrictRep (ρ.comp N.subtype) W hW) U' := by
    intro n w hw
    let n' : N := ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩
    have hmem : restrictRep (ρ.comp N.subtype) (W.map (ρ g).toLinearMap)
        (map_inv_normal ρ N W hW g) n' (eWg w) ∈ U := hU n' (eWg w) hw
    have heq : eWg (restrictRep (ρ.comp N.subtype) W hW n w) =
        restrictRep (ρ.comp N.subtype) (W.map (ρ g).toLinearMap)
          (map_inv_normal ρ N W hW g) n' (eWg w) := by
      apply Subtype.ext
      change ρ g (ρ n.1 w.1) = ρ (g * n.1 * g⁻¹) (ρ g w.1)
      have h1 : g * n.1 = (g * n.1 * g⁻¹) * g := by group
      calc ρ g (ρ n.1 w.1) = (ρ g * ρ n.1) w.1 := rfl
        _ = ρ (g * n.1) w.1 := by rw [← map_mul]
        _ = ρ ((g * n.1 * g⁻¹) * g) w.1 := congrArg (fun x => ρ x w.1) h1
        _ = (ρ (g * n.1 * g⁻¹) * ρ g) w.1 := by rw [map_mul]
        _ = ρ (g * n.1 * g⁻¹) (ρ g w.1) := rfl
    change eWg (restrictRep (ρ.comp N.subtype) W hW n w) ∈ U
    rw [heq]
    exact hmem
  rcases hS U' hU'_inv with hbot | htop
  · left
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have : eWg.symm x ∈ U' := by
        change eWg (eWg.symm x) ∈ U
        simpa using hx
      rw [hbot, Submodule.mem_bot] at this
      have h0 := congrArg eWg this
      simpa using h0
    · intro hx; rw [hx]; exact U.zero_mem
  · right
    ext x
    simp only [Submodule.mem_top, iff_true]
    have : eWg.symm x ∈ U' := htop ▸ Submodule.mem_top
    change eWg (eWg.symm x) ∈ U at this
    simpa using this

/-- No nonzero `N`-equivariant map from an `N`-simple `W` into a finite sum of `N`-simple
submodules none of which is `N`-isomorphic to `W`. -/
private lemma hom_to_noniso_sum_eq_zero {K V N : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Group N]
    (ρ : N →* (V ≃ₗ[K] V))
    (W : Submodule K V) (hW : IsInv ρ W) (hSW : IsSimpleRep (restrictRep ρ W hW))
    (l : List (Submodule K V))
    (hl : ∀ U ∈ l, ∃ (hU : IsInv ρ U), IsSimpleRep (restrictRep ρ U hU) ∧
      ¬ EquivRep (restrictRep ρ W hW) (restrictRep ρ U hU)) :
    let X : Submodule K V := l.foldr (· ⊔ ·) (⊥ : Submodule K V)
    ∀ (f : W →ₗ[K] V), (∀ n w, f (restrictRep ρ W hW n w) = ρ n (f w)) →
      LinearMap.range f ≤ X → f = 0 := by
  induction l with
  | nil =>
    intro X f _ hle
    ext w
    have : f w ∈ (⊥ : Submodule K V) := hle (LinearMap.mem_range_self f w)
    exact (Submodule.mem_bot K).mp this
  | cons U tail ih =>
    intro X f hf hle
    have hUspec := hl U (by simp)
    rcases hUspec with ⟨hU, hSU, hnotiso⟩
    have htail : ∀ U' ∈ tail, ∃ (hU' : IsInv ρ U'), IsSimpleRep (restrictRep ρ U' hU') ∧
        ¬ EquivRep (restrictRep ρ W hW) (restrictRep ρ U' hU') :=
      fun U' hmem => hl U' (List.mem_cons_of_mem U hmem)
    let X' : Submodule K V := tail.foldr (· ⊔ ·) (⊥ : Submodule K V)
    have hX'_inv : IsInv ρ X' := by
      clear ih f hf hle X hU hSU hnotiso U hl
      induction tail with
      | nil =>
        intro _ _ hv
        rw [(Submodule.mem_bot K).mp hv, map_zero]
        exact Submodule.zero_mem _
      | cons A as iha =>
        have hA : IsInv ρ A := (htail A (by simp)).1
        have has : IsInv ρ (as.foldr (· ⊔ ·) (⊥ : Submodule K V)) :=
          iha (fun B hB => htail B (List.mem_cons_of_mem A hB))
        intro g v hv
        change v ∈ A ⊔ as.foldr (· ⊔ ·) (⊥ : Submodule K V) at hv
        rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        exact Submodule.add_mem_sup (hA g a ha) (has g b hb)
    have hX_eq : X = U ⊔ X' := rfl
    let I : Submodule K U := X'.comap U.subtype
    have hI_inv : IsInv (restrictRep ρ U hU) I := fun g u hu => hX'_inv g u.1 hu
    rcases hSU I hI_inv with hIbot | hItop
    · have hdisj : Disjoint U X' := by
        rw [Submodule.disjoint_def]
        intro x hxU hxX'
        have hxI : (⟨x, hxU⟩ : U) ∈ I := hxX'
        rw [hIbot, Submodule.mem_bot] at hxI
        exact congrArg Subtype.val hxI
      have huniq : ∀ v ∈ U ⊔ X', ∃! u : U, v - u.1 ∈ X' := by
        intro v hv
        rcases Submodule.mem_sup.mp hv with ⟨u, hu, x', hx', rfl⟩
        refine ⟨⟨u, hu⟩, by simp [hx'], ?_⟩
        rintro ⟨u₂, hu₂⟩ h2
        apply Subtype.ext
        have hdiff : u - u₂ ∈ U ⊓ X' := by
          refine ⟨U.sub_mem hu hu₂, ?_⟩
          have : u - u₂ = (u + x' - u₂) - x' := by abel
          rw [this]
          exact X'.sub_mem h2 hx'
        rw [hdisj.eq_bot, Submodule.mem_bot] at hdiff
        exact (sub_eq_zero.mp hdiff).symm
      let π : (U ⊔ X' : Submodule K V) →ₗ[K] U :=
        { toFun := fun v => Classical.choose (huniq v.1 v.2)
          map_add' := fun v₁ v₂ => by
            have h1 := (Classical.choose_spec (huniq v₁.1 v₁.2)).1
            have h2 := (Classical.choose_spec (huniq v₂.1 v₂.2)).1
            have hsum : (v₁.1 + v₂.1) - (Classical.choose (huniq v₁.1 v₁.2) + Classical.choose (huniq v₂.1 v₂.2)).1 ∈ X' := by
              have : (v₁.1 + v₂.1) - (Classical.choose (huniq v₁.1 v₁.2) + Classical.choose (huniq v₂.1 v₂.2)).1 =
                (v₁.1 - (Classical.choose (huniq v₁.1 v₁.2)).1) + (v₂.1 - (Classical.choose (huniq v₂.1 v₂.2)).1) := by
                simp only [Submodule.coe_add]; abel
              rw [this]; exact X'.add_mem h1 h2
            exact ((Classical.choose_spec (huniq (v₁ + v₂).1 (v₁ + v₂).2)).2 _ hsum).symm
          map_smul' := fun c v => by
            have h1 := (Classical.choose_spec (huniq v.1 v.2)).1
            have hsm : c • v.1 - (c • Classical.choose (huniq v.1 v.2)).1 ∈ X' := by
              have : c • v.1 - (c • Classical.choose (huniq v.1 v.2)).1 = c • (v.1 - (Classical.choose (huniq v.1 v.2)).1) := by
                simp only [SetLike.val_smul, smul_sub]
              rw [this]; exact X'.smul_mem c h1
            exact ((Classical.choose_spec (huniq (c • v).1 (c • v).2)).2 _ hsm).symm }
      let gmap : W →ₗ[K] U :=
        { toFun := fun w => π ⟨f w, hX_eq ▸ hle (LinearMap.mem_range_self f w)⟩
          map_add' := fun w₁ w₂ => by
            have : (⟨f (w₁ + w₂), hX_eq ▸ hle (LinearMap.mem_range_self f (w₁ + w₂))⟩ : (U ⊔ X' : Submodule K V)) =
              ⟨f w₁, hX_eq ▸ hle (LinearMap.mem_range_self f w₁)⟩ + ⟨f w₂, hX_eq ▸ hle (LinearMap.mem_range_self f w₂)⟩ := by
              apply Subtype.ext; exact map_add f w₁ w₂
            rw [this, map_add]
          map_smul' := fun c w => by
            have : (⟨f (c • w), hX_eq ▸ hle (LinearMap.mem_range_self f (c • w))⟩ : (U ⊔ X' : Submodule K V)) =
              c • ⟨f w, hX_eq ▸ hle (LinearMap.mem_range_self f w)⟩ := by
              apply Subtype.ext; exact map_smul f c w
            rw [this, map_smul]; rfl }
      have hg_equiv : ∀ n w, gmap (restrictRep ρ W hW n w) = restrictRep ρ U hU n (gmap w) := by
        intro n w
        have hspec : f w - (gmap w).1 ∈ X' :=
          (Classical.choose_spec (huniq (f w) (hX_eq ▸ hle (LinearMap.mem_range_self f w)))).1
        have hmem : f (restrictRep ρ W hW n w) - (restrictRep ρ U hU n (gmap w)).1 ∈ X' := by
          rw [hf n w]
          change ρ n (f w) - ρ n (gmap w).1 ∈ X'
          rw [← map_sub]
          exact hX'_inv n _ hspec
        exact ((Classical.choose_spec (huniq (f (restrictRep ρ W hW n w))
          (hX_eq ▸ hle (LinearMap.mem_range_self f (restrictRep ρ W hW n w))))).2 _ hmem).symm
      have hg0 : gmap = 0 := by
        rcases schur_hom_eq_zero_or_bijective hSW hSU gmap hg_equiv with h0 | hbij
        · exact h0
        · exfalso
          exact hnotiso ⟨LinearEquiv.ofBijective gmap hbij, hg_equiv⟩
      have hle' : LinearMap.range f ≤ X' := by
        rintro _ ⟨w, rfl⟩
        have hspec : f w - (gmap w).1 ∈ X' :=
          (Classical.choose_spec (huniq (f w) (hX_eq ▸ hle (LinearMap.mem_range_self f w)))).1
        have hgw : gmap w = 0 := by rw [hg0]; rfl
        rw [hgw, ZeroMemClass.coe_zero, sub_zero] at hspec
        exact hspec
      exact ih htail f hf hle'
    · have hUle : U ≤ X' := by
        intro u hu
        have : (⟨u, hu⟩ : U) ∈ I := hItop ▸ Submodule.mem_top
        exact this
      have hle' : LinearMap.range f ≤ X' := by
        calc LinearMap.range f ≤ U ⊔ X' := hle
          _ ≤ X' := sup_le hUle le_rfl
      exact ih htail f hf hle'

/-- Any nonzero `N`-invariant submodule of a finite sum of `N`-simple submodules isomorphic to `W`
contains an `N`-simple submodule isomorphic to `W`. -/
private lemma exists_iso_simple_of_le_isotypic {K V N : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group N]
    (ρ : N →* (V ≃ₗ[K] V))
    (W : Submodule K V) (hW : IsInv ρ W)
    (l : List (Submodule K V))
    (hl : ∀ U ∈ l, ∃ (hU : IsInv ρ U), IsSimpleRep (restrictRep ρ U hU) ∧
      EquivRep (restrictRep ρ W hW) (restrictRep ρ U hU))
    (M : Submodule K V) (hM : IsInv ρ M) (hMne : M ≠ ⊥)
    (hMle : M ≤ l.foldr (· ⊔ ·) (⊥ : Submodule K V)) :
    ∃ (W' : Submodule K V) (hW' : IsInv ρ W'), W' ≤ M ∧
      IsSimpleRep (restrictRep ρ W' hW') ∧ EquivRep (restrictRep ρ W hW) (restrictRep ρ W' hW') := by
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  obtain ⟨M0, hM0_inv, hM0_ne, hM0_simple⟩ := simple_exists_min_inv (restrictRep ρ M hM)
  let W' : Submodule K V := M0.map M.subtype
  have hW'_le : W' ≤ M := Submodule.map_subtype_le M M0
  have hW'_inv : IsInv ρ W' := by
    intro g v hv
    rcases hv with ⟨m, hm, rfl⟩
    exact ⟨restrictRep ρ M hM g m, hM0_inv g m hm, rfl⟩
  let eM0 : M0 ≃ₗ[K] W' :=
    { toFun := fun m => ⟨m.1.1, ⟨m.1, m.2, rfl⟩⟩
      invFun := fun w => ⟨⟨w.1, hW'_le w.2⟩, by
        rcases w.2 with ⟨m, hm, hmw⟩
        have : (⟨w.1, hW'_le w.2⟩ : M) = m := Subtype.ext hmw.symm
        rw [this]; exact hm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hW'_simple : IsSimpleRep (restrictRep ρ W' hW'_inv) := by
    intro U hU
    let U' : Submodule K M0 := U.comap eM0.toLinearMap
    have hU'_inv : IsInv (restrictRep (restrictRep ρ M hM) M0 hM0_inv) U' := fun g m hm => hU g (eM0 m) hm
    rcases hM0_simple U' hU'_inv with hbot | htop
    · left
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx
        have : eM0.symm x ∈ U' := by change eM0 (eM0.symm x) ∈ U; simpa using hx
        rw [hbot, Submodule.mem_bot] at this
        simpa using congrArg eM0 this
      · intro hx; rw [hx]; exact U.zero_mem
    · right
      ext x
      simp only [Submodule.mem_top, iff_true]
      have : eM0.symm x ∈ U' := htop ▸ Submodule.mem_top
      change eM0 (eM0.symm x) ∈ U at this
      simpa using this
  refine ⟨W', hW'_inv, hW'_le, hW'_simple, ?_⟩
  by_contra hnotiso
  have hl' : ∀ U ∈ l, ∃ (hU : IsInv ρ U), IsSimpleRep (restrictRep ρ U hU) ∧
      ¬ EquivRep (restrictRep ρ W' hW'_inv) (restrictRep ρ U hU) := by
    intro U hUmem
    rcases hl U hUmem with ⟨hU, hSU, hiso⟩
    refine ⟨hU, hSU, fun h' => hnotiso (equivRep_trans hiso (equivRep_symm h'))⟩
  have hzero := hom_to_noniso_sum_eq_zero ρ W' hW'_inv hW'_simple l hl' W'.subtype
    (fun _ _ => rfl) (by
      rw [Submodule.range_subtype]
      exact hW'_le.trans hMle)
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    apply hM0_ne
    ext m
    simp only [Submodule.mem_bot]
    constructor
    · intro hm
      have : m.1 ∈ (⊥ : Submodule K V) := hbot ▸ ⟨m, hm, rfl⟩
      exact Subtype.ext ((Submodule.mem_bot K).mp this)
    · rintro rfl; exact M0.zero_mem
  obtain ⟨v, hvW', hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
  have := DFunLike.congr_fun hzero ⟨v, hvW'⟩
  exact hv0 this

/-- Any `⨆` of submodules in a finite-dimensional space equals a finite list foldr. -/
private lemma iSup_eq_list_foldr {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} (f : ι → Submodule K V) :
    ∃ l : List ι, (⨆ i, f i) = (l.map f).foldr (· ⊔ ·) (⊥ : Submodule K V) := by
  classical
  let fold : List ι → Submodule K V := fun l => (l.map f).foldr (· ⊔ ·) (⊥ : Submodule K V)
  let S : Set ℕ := {d | ∃ l : List ι, Module.finrank K (fold l) = d}
  have hbd : BddAbove S := ⟨Module.finrank K V, by rintro d ⟨l, rfl⟩; exact Submodule.finrank_le _⟩
  have hne : S.Nonempty := ⟨0, [], by simp [fold]⟩
  let dmax := sSup S
  have hdmax : dmax ∈ S := Nat.sSup_mem hne hbd
  rcases hdmax with ⟨l, hl⟩
  refine ⟨l, le_antisymm ?_ ?_⟩
  · refine iSup_le (fun i => ?_)
    let M : Submodule K V := fold l
    have hle : M ≤ f i ⊔ M := le_sup_right
    have hdim_le : Module.finrank K ↥(f i ⊔ M) ≤ dmax := by
      apply le_csSup hbd
      exact ⟨i :: l, rfl⟩
    have hdim_eq : Module.finrank K M = Module.finrank K ↥(f i ⊔ M) :=
      le_antisymm (Submodule.finrank_mono hle) (hl ▸ hdim_le)
    have heq : M = f i ⊔ M := Submodule.eq_of_le_of_finrank_eq hle hdim_eq
    calc f i ≤ f i ⊔ M := le_sup_left
      _ = M := heq.symm
  · clear hl dmax hne hbd S
    induction l with
    | nil => exact bot_le
    | cons i tail ih => exact sup_le (le_iSup f i) ih

/-- Isotypic component of `W` inside `V` for `N`-representation `ρ`. -/
private def isoComp {K V N : Type*} [Field K] [AddCommGroup V] [Module K V] [Group N]
    (ρ : N →* (V ≃ₗ[K] V)) (W : Submodule K V) (hW : IsInv ρ W) : Submodule K V :=
  ⨆ (U : {U : Submodule K V // ∃ hU : IsInv ρ U, EquivRep (restrictRep ρ W hW) (restrictRep ρ U hU)}), U.1

private lemma isoComp_inv {K V N : Type*} [Field K] [AddCommGroup V] [Module K V] [Group N]
    (ρ : N →* (V ≃ₗ[K] V)) (W : Submodule K V) (hW : IsInv ρ W) :
    IsInv ρ (isoComp ρ W hW) := by
  intro g v hv
  have hle : (isoComp ρ W hW).map (ρ g).toLinearMap ≤ isoComp ρ W hW := by
    rw [isoComp, Submodule.map_iSup]
    refine iSup_le (fun U => ?_)
    have hUinv : IsInv ρ U.1 := U.2.1
    calc U.1.map (ρ g).toLinearMap ≤ U.1 := by
          rintro _ ⟨u, hu, rfl⟩; exact hUinv g u hu
      _ ≤ isoComp ρ W hW := le_iSup (fun X : {U : Submodule K V // ∃ hU : IsInv ρ U, EquivRep (restrictRep ρ W hW) (restrictRep ρ U hU)} => X.1) U
  exact hle ⟨v, hv, rfl⟩

private lemma le_isoComp_self {K V N : Type*} [Field K] [AddCommGroup V] [Module K V] [Group N]
    (ρ : N →* (V ≃ₗ[K] V)) (W : Submodule K V) (hW : IsInv ρ W) :
    W ≤ isoComp ρ W hW :=
  le_iSup (fun X : {U : Submodule K V // ∃ hU : IsInv ρ U, EquivRep (restrictRep ρ W hW) (restrictRep ρ U hU)} => X.1)
    ⟨W, hW, equivRep_refl _⟩

private lemma isoComp_eq_of_equiv {K V N : Type*} [Field K] [AddCommGroup V] [Module K V] [Group N]
    (ρ : N →* (V ≃ₗ[K] V))
    (W₁ : Submodule K V) (hW₁ : IsInv ρ W₁)
    (W₂ : Submodule K V) (hW₂ : IsInv ρ W₂)
    (heq : EquivRep (restrictRep ρ W₁ hW₁) (restrictRep ρ W₂ hW₂)) :
    isoComp ρ W₁ hW₁ = isoComp ρ W₂ hW₂ := by
  apply le_antisymm
  · refine iSup_le (fun ⟨U, hU, h1U⟩ => ?_)
    exact le_iSup (fun X : {U : Submodule K V // ∃ hU : IsInv ρ U, EquivRep (restrictRep ρ W₂ hW₂) (restrictRep ρ U hU)} => X.1)
      ⟨U, hU, equivRep_trans (equivRep_symm heq) h1U⟩
  · refine iSup_le (fun ⟨U, hU, h2U⟩ => ?_)
    exact le_iSup (fun X : {U : Submodule K V // ∃ hU : IsInv ρ U, EquivRep (restrictRep ρ W₁ hW₁) (restrictRep ρ U hU)} => X.1)
      ⟨U, hU, equivRep_trans heq h2U⟩

private lemma isoComp_map_normal {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (N : Subgroup G) [hN : N.Normal]
    (W : Submodule K V) (hW : IsInv (ρ.comp N.subtype) W) (g : G) :
    (isoComp (ρ.comp N.subtype) W hW).map (ρ g).toLinearMap =
      isoComp (ρ.comp N.subtype) (W.map (ρ g).toLinearMap) (map_inv_normal ρ N W hW g) := by
  let ρN := ρ.comp N.subtype
  have htr : ∀ (U₁ U₂ : Submodule K V) (h₁ : IsInv ρN U₁) (h₂ : IsInv ρN U₂) (x : G),
      EquivRep (restrictRep ρN U₁ h₁) (restrictRep ρN U₂ h₂) →
      EquivRep (restrictRep ρN (U₁.map (ρ x).toLinearMap) (map_inv_normal ρ N U₁ h₁ x))
        (restrictRep ρN (U₂.map (ρ x).toLinearMap) (map_inv_normal ρ N U₂ h₂ x)) := by
    intro U₁ U₂ h₁ h₂ x ⟨e, he⟩
    let hmap_equiv : ∀ (U : Submodule K V), U ≃ₗ[K] (U.map (ρ x).toLinearMap) := fun U =>
      { toFun := fun u => ⟨ρ x u.1, ⟨u.1, u.2, rfl⟩⟩
        invFun := fun v => ⟨ρ x⁻¹ v.1, by
          rcases v.2 with ⟨u, hu, hux⟩
          have : ρ x⁻¹ v.1 = u := by
            rw [← hux]; change (ρ x⁻¹ * ρ x) u = u; rw [← map_mul, inv_mul_cancel, map_one]; rfl
          rw [this]; exact hu⟩
        map_add' := fun a b => by apply Subtype.ext; exact map_add (ρ x) a.1 b.1
        map_smul' := fun c a => by apply Subtype.ext; exact map_smul (ρ x) c a.1
        left_inv := fun a => by
          apply Subtype.ext; change (ρ x⁻¹ * ρ x) a.1 = a.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
        right_inv := fun b => by
          apply Subtype.ext; change (ρ x * ρ x⁻¹) b.1 = b.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl }
    let e' := (hmap_equiv U₁).symm.trans (e.trans (hmap_equiv U₂))
    refine ⟨e', fun n ⟨v, hv⟩ => ?_⟩
    rcases hv with ⟨u, hu, rfl⟩
    let n' : N := ⟨x⁻¹ * n.1 * x, hN.conj_mem' n.1 n.2 x⟩
    have h1 : x * (x⁻¹ * n.1 * x) = n.1 * x := by group
    have h2 : (x⁻¹ * n.1 * x) = x⁻¹ * (n.1 * x) := by group
    have hleft : (hmap_equiv U₁).symm
        (restrictRep ρN (U₁.map (ρ x).toLinearMap) (map_inv_normal ρ N U₁ h₁ x) n ⟨ρ x u, ⟨u, hu, rfl⟩⟩) =
        restrictRep ρN U₁ h₁ n' ⟨u, hu⟩ := by
      apply Subtype.ext
      change (ρ x⁻¹ * (ρ n.1 * ρ x)) u = ρ (x⁻¹ * n.1 * x) u
      rw [← map_mul, ← map_mul, h2]
    have hright : (hmap_equiv U₁).symm ⟨ρ x u, ⟨u, hu, rfl⟩⟩ = ⟨u, hu⟩ := by
      apply Subtype.ext
      change (ρ x⁻¹ * ρ x) u = u; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    apply Subtype.ext
    change (hmap_equiv U₂ (e ((hmap_equiv U₁).symm
      (restrictRep ρN (U₁.map (ρ x).toLinearMap) (map_inv_normal ρ N U₁ h₁ x) n ⟨ρ x u, ⟨u, hu, rfl⟩⟩)))).1 =
      ρ n.1 (hmap_equiv U₂ (e ((hmap_equiv U₁).symm ⟨ρ x u, ⟨u, hu, rfl⟩⟩))).1
    rw [hleft, hright, he n' ⟨u, hu⟩]
    change ρ x (ρ (x⁻¹ * n.1 * x) (e ⟨u, hu⟩).1) = ρ n.1 (ρ x (e ⟨u, hu⟩).1)
    calc ρ x (ρ (x⁻¹ * n.1 * x) (e ⟨u, hu⟩).1)
        = (ρ x * ρ (x⁻¹ * n.1 * x)) (e ⟨u, hu⟩).1 := rfl
      _ = ρ (x * (x⁻¹ * n.1 * x)) (e ⟨u, hu⟩).1 := by rw [← map_mul]
      _ = ρ (n.1 * x) (e ⟨u, hu⟩).1 := by rw [h1]
      _ = (ρ n.1 * ρ x) (e ⟨u, hu⟩).1 := by rw [map_mul]
      _ = ρ n.1 (ρ x (e ⟨u, hu⟩).1) := rfl
  apply le_antisymm
  · rw [isoComp, Submodule.map_iSup]
    refine iSup_le (fun ⟨U, hU, hiso⟩ => ?_)
    exact le_iSup (fun X : {U : Submodule K V // ∃ hU : IsInv ρN U, EquivRep (restrictRep ρN (W.map (ρ g).toLinearMap) (map_inv_normal ρ N W hW g)) (restrictRep ρN U hU)} => X.1)
      ⟨U.map (ρ g).toLinearMap, map_inv_normal ρ N U hU g, htr W U hW hU g hiso⟩
  · refine iSup_le (fun ⟨U, hU, hiso⟩ => ?_)
    let U' := U.map (ρ g⁻¹).toLinearMap
    have hU' : IsInv ρN U' := map_inv_normal ρ N U hU g⁻¹
    have hmap_back : (W.map (ρ g).toLinearMap).map (ρ g⁻¹).toLinearMap = W := by
      rw [map_rep_mul, inv_mul_cancel, map_rep_one]
    have hU_back : U'.map (ρ g).toLinearMap = U := by
      dsimp [U']; rw [map_rep_mul, mul_inv_cancel, map_rep_one]
    have hiso' := htr (W.map (ρ g).toLinearMap) U (map_inv_normal ρ N W hW g) hU g⁻¹ hiso
    have hiso'' : EquivRep (restrictRep ρN W hW) (restrictRep ρN U' hU') := by
      have heW : EquivRep (restrictRep ρN W hW)
          (restrictRep ρN ((W.map (ρ g).toLinearMap).map (ρ g⁻¹).toLinearMap)
            (map_inv_normal ρ N (W.map (ρ g).toLinearMap) (map_inv_normal ρ N W hW g) g⁻¹)) := by
        refine ⟨LinearEquiv.ofEq _ _ hmap_back.symm, fun n w => ?_⟩
        apply Subtype.ext; rfl
      exact equivRep_trans heW hiso'
    have hle : U' ≤ isoComp ρN W hW :=
      le_iSup (fun X : {U : Submodule K V // ∃ hU : IsInv ρN U, EquivRep (restrictRep ρN W hW) (restrictRep ρN U hU)} => X.1)
        ⟨U', hU', hiso''⟩
    calc U = U'.map (ρ g).toLinearMap := hU_back.symm
      _ ≤ (isoComp ρN W hW).map (ρ g).toLinearMap := Submodule.map_mono hle

/-- Direct sum decomposition of an isotypic space `V = isoComp ρ W hW` into copies of `W`,
and resulting basis of `Hom_N(W, V)`. -/
private lemma isotypic_decomp_and_hom_finrank {K V N : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Group N]
    (ρ : N →* (V ≃ₗ[K] V))
    (W : Submodule K V) (hW : IsInv ρ W) (hWne : W ≠ ⊥)
    (hSW : IsSimpleRep (restrictRep ρ W hW))
    (hiso_top : isoComp ρ W hW = ⊤) :
    ∃ (k : ℕ) (e : Fin k → (W →ₗ[K] V)),
      0 < k ∧
      Module.finrank K V = k * Module.finrank K W ∧
      (∀ i n w, e i (restrictRep ρ W hW n w) = ρ n (e i w)) ∧
      (∀ i, Function.Injective (e i)) ∧
      (∀ (f : W →ₗ[K] V), (∀ n w, f (restrictRep ρ W hW n w) = ρ n (f w)) →
        ∃! c : Fin k → K, f = ∑ i, c i • e i) ∧
      (∀ n : N, ∀ c : K, (∀ w : W, ρ n w.1 = c • w.1) → ∀ v : V, ρ n v = c • v) := by
  classical
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
  let Good (k : ℕ) : Prop :=
    ∃ (e : Fin k → (W →ₗ[K] V)),
      (∀ i n w, e i (restrictRep ρ W hW n w) = ρ n (e i w)) ∧
      (∀ i, Function.Injective (e i)) ∧
      iSupIndep (fun i => LinearMap.range (e i))
  have hGood_le : ∀ k, Good k → k ≤ Module.finrank K V := by
    intro k ⟨e, _, hinj, hind⟩
    have hsum : ∑ i : Fin k, Module.finrank K (LinearMap.range (e i)) =
        Module.finrank K ↥(⨆ i, LinearMap.range (e i)) :=
      (finrank_iSup_eq_sum hind).symm
    have hWpos : 1 ≤ Module.finrank K W := Module.finrank_pos
    have h1 : k ≤ ∑ i : Fin k, Module.finrank K (LinearMap.range (e i)) := by
      calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, Module.finrank K (LinearMap.range (e i)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [LinearMap.finrank_range_of_inj (hinj i)]
          exact hWpos
    exact h1.trans (hsum ▸ Submodule.finrank_le _)
  let S : Set ℕ := {k | Good k}
  have hSne : S.Nonempty := ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    by intro i; exact Fin.elim0 i⟩
  have hSbd : BddAbove S := ⟨Module.finrank K V, hGood_le⟩
  let k := sSup S
  have hkS : k ∈ S := Nat.sSup_mem hSne hSbd
  rcases hkS with ⟨e, he_eq, he_inj, he_ind⟩
  let M : Submodule K V := ⨆ i, LinearMap.range (e i)
  have hM_inv : IsInv ρ M := by
    intro g v hv
    have hle : M.map (ρ g).toLinearMap ≤ M := by
      rw [Submodule.map_iSup]
      refine iSup_le (fun i => ?_)
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact le_iSup (fun j => LinearMap.range (e j)) i ⟨restrictRep ρ W hW g w, he_eq i g w⟩
    exact hle ⟨v, hv, rfl⟩
  have hM_top : M = ⊤ := by
    by_contra hne_top
    rw [← hiso_top] at hne_top
    have hex : ∃ (U : Submodule K V) (hU : IsInv ρ U),
        EquivRep (restrictRep ρ W hW) (restrictRep ρ U hU) ∧ ¬ U ≤ M := by
      by_contra hall
      push Not at hall
      apply hne_top
      apply le_antisymm (le_top.trans hiso_top.symm.le)
      refine iSup_le (fun ⟨U, hU, hiso⟩ => hall U hU hiso)
    rcases hex with ⟨U, hU, ⟨eU, heU⟩, hnotle⟩
    let fU : W →ₗ[K] V := U.subtype.comp eU.toLinearMap
    have hfU_eq : ∀ n w, fU (restrictRep ρ W hW n w) = ρ n (fU w) := by
      intro n w; exact congrArg Subtype.val (heU n w)
    have hfU_inj : Function.Injective fU := U.injective_subtype.comp eU.injective
    have hdisj : Disjoint (LinearMap.range fU) M := by
      have hSU : IsSimpleRep (restrictRep ρ U hU) := by
        intro Z hZ
        let Z' : Submodule K W := Z.comap eU.toLinearMap
        have hZ'_inv : IsInv (restrictRep ρ W hW) Z' := by
          intro n w hw; change eU (restrictRep ρ W hW n w) ∈ Z; rw [heU]; exact hZ n _ hw
        rcases hSW Z' hZ'_inv with hbot | htop
        · left; ext u; simp only [Submodule.mem_bot]
          constructor
          · intro hu
            have : eU.symm u ∈ Z' := by change eU (eU.symm u) ∈ Z; simpa using hu
            rw [hbot, Submodule.mem_bot] at this
            simpa using congrArg eU this
          · intro hu; rw [hu]; exact Z.zero_mem
        · right; ext u; simp only [Submodule.mem_top, iff_true]
          have : eU.symm u ∈ Z' := htop ▸ Submodule.mem_top
          change eU (eU.symm u) ∈ Z at this; simpa using this
      let I : Submodule K U := M.comap U.subtype
      have hI_inv : IsInv (restrictRep ρ U hU) I := fun n u hu => hM_inv n u.1 hu
      rcases hSU I hI_inv with hIbot | hItop
      · rw [Submodule.disjoint_def]
        intro x hx1 hxM
        have hxU : x ∈ U := by rcases hx1 with ⟨w, rfl⟩; exact (eU w).2
        have hxI : (⟨x, hxU⟩ : U) ∈ I := hxM
        rw [hIbot, Submodule.mem_bot] at hxI
        exact congrArg Subtype.val hxI
      · exfalso; apply hnotle; intro u hu
        have : (⟨u, hu⟩ : U) ∈ I := hItop ▸ Submodule.mem_top
        exact this
    let e' : Fin (k + 1) → (W →ₗ[K] V) := Fin.cons (α := fun _ => W →ₗ[K] V) fU e
    have hgood' : Good (k + 1) := by
      refine ⟨e', ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hfU_eq he_eq i
      · intro i; refine Fin.cases hfU_inj he_inj i
      · rw [iSupIndep_def]
        intro i
        refine Fin.cases ?_ ?_ i
        · simp only [e', Fin.cons_zero]
          have hsup : (⨆ j : Fin (k + 1), ⨆ (_ : j ≠ 0), LinearMap.range (e' j)) ≤ M := by
            refine iSup₂_le (fun j hj => ?_)
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
            exact le_iSup (fun t => LinearMap.range (e t)) j'
          exact hdisj.mono_right hsup
        · intro j
          simp only [e', Fin.cons_succ]
          have hsup : (⨆ t : Fin (k + 1), ⨆ (_ : t ≠ j.succ), LinearMap.range (e' t)) ≤
              (⨆ t : Fin k, ⨆ (_ : t ≠ j), LinearMap.range (e t)) ⊔ LinearMap.range fU := by
            refine iSup₂_le (fun t ht => ?_)
            revert ht
            refine Fin.cases ?_ ?_ t
            · intro _; exact le_sup_right
            · intro t' ht
              have ht' : t' ≠ j := fun h => ht (congrArg Fin.succ h)
              exact le_sup_of_le_left (le_iSup₂_of_le t' ht' le_rfl)
          have h1 : Disjoint (LinearMap.range (e j)) (⨆ t : Fin k, ⨆ (_ : t ≠ j), LinearMap.range (e t)) :=
            (iSupIndep_def.mp he_ind) j
          have h2 : Disjoint (LinearMap.range fU) (LinearMap.range (e j) ⊔ ⨆ t : Fin k, ⨆ (_ : t ≠ j), LinearMap.range (e t)) :=
            hdisj.mono_right (sup_le (le_iSup (fun t => LinearMap.range (e t)) j)
              (iSup₂_le (fun s _ => le_iSup (fun t => LinearMap.range (e t)) s)))
          exact (Disjoint.disjoint_sup_right_of_disjoint_sup_left h1 h2.symm).mono_right hsup
    have hle : k + 1 ≤ k := le_csSup hSbd hgood'
    omega
  have hdim : Module.finrank K V = k * Module.finrank K W := by
    have h1 := finrank_iSup_eq_sum he_ind
    change Module.finrank K M = _ at h1
    rw [hM_top, finrank_top] at h1
    rw [h1]
    calc ∑ i : Fin k, Module.finrank K (LinearMap.range (e i))
        = ∑ _i : Fin k, Module.finrank K W :=
          Finset.sum_congr rfl (fun i _ => LinearMap.finrank_range_of_inj (he_inj i))
      _ = k * Module.finrank K W := by simp
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', zero_mul] at hdim
    have hWpos : 0 < Module.finrank K W := Module.finrank_pos
    have hle : Module.finrank K W ≤ Module.finrank K V := Submodule.finrank_le W
    omega
  have hisInt : DirectSum.IsInternal (fun i : Fin k => LinearMap.range (e i)) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨he_ind, hM_top⟩
  let equivDS : (DirectSum (Fin k) (fun i => LinearMap.range (e i))) ≃ₗ[K] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i : Fin k => LinearMap.range (e i))) hisInt
  let eEquiv : ∀ i : Fin k, W ≃ₗ[K] LinearMap.range (e i) := fun i =>
    LinearEquiv.ofInjective (e i) (he_inj i)
  let proj : ∀ i : Fin k, V →ₗ[K] W := fun i =>
    { toFun := fun v => (eEquiv i).symm ((equivDS.symm v) i)
      map_add' := fun v₁ v₂ => by
        rw [map_add, DirectSum.add_apply, map_add]
      map_smul' := fun c v => by
        rw [map_smul, DirectSum.smul_apply, map_smul]; rfl }
  have hcoe : ∀ x : DirectSum (Fin k) (fun i => LinearMap.range (e i)),
      equivDS x = ∑ i : Fin k, (x i).1 := by
    intro x
    conv_lhs => rw [← DirectSum.sum_univ_of x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact DirectSum.coeLinearMap_of (fun j : Fin k => LinearMap.range (e j)) i (x i)
  have hsum_proj : ∀ v : V, ∑ i : Fin k, e i (proj i v) = v := by
    intro v
    conv_rhs => rw [← equivDS.apply_symm_apply v, hcoe]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h := (eEquiv i).apply_symm_apply ((equivDS.symm v) i)
    exact congrArg Subtype.val h
  have hproj_ei : ∀ i j w, proj i (e j w) = if i = j then w else 0 := by
    intro i j w
    have huniq : equivDS.symm (e j w) =
        DirectSum.of (fun t : Fin k => LinearMap.range (e t)) j ⟨e j w, LinearMap.mem_range_self (e j) w⟩ := by
      apply equivDS.injective
      rw [equivDS.apply_symm_apply]
      exact (DirectSum.coeLinearMap_of (fun t : Fin k => LinearMap.range (e t)) j
        ⟨e j w, LinearMap.mem_range_self (e j) w⟩).symm
    change (eEquiv i).symm ((equivDS.symm (e j w)) i) = _
    rw [huniq]
    by_cases hij : i = j
    · subst hij
      simp only [DirectSum.of_eq_same, ↓reduceIte]
      exact (eEquiv i).symm_apply_apply w
    · simp only [DirectSum.of_eq_of_ne _ _ _ hij, hij, ↓reduceIte, map_zero]
  have hproj_eq : ∀ i n v, proj i (ρ n v) = restrictRep ρ W hW n (proj i v) := by
    intro i n v
    have hv := hsum_proj v
    conv_lhs => rw [← hv]
    rw [map_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [← he_eq i n (proj i v), hproj_ei]
      simp only [↓reduceIte]
    · intro j _ hji
      rw [← he_eq j n (proj j v), hproj_ei]
      simp only [hji.symm, ↓reduceIte]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨k, e, hkpos, hdim, he_eq, he_inj, ?_, ?_⟩
  · intro f hf
    have hc : ∀ i : Fin k, ∃ c : K, (proj i).comp f = c • LinearMap.id := by
      intro i
      apply schur_end_scalar hSW ((proj i).comp f)
      intro n w
      change proj i (f (restrictRep ρ W hW n w)) = restrictRep ρ W hW n (proj i (f w))
      rw [hf n w, hproj_eq]
    choose c hc using hc
    refine ⟨c, ?_, ?_⟩
    · ext w
      rw [LinearMap.sum_apply]
      conv_lhs => rw [← hsum_proj (f w)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hci : proj i (f w) = c i • w := DFunLike.congr_fun (hc i) w
      rw [hci, map_smul]; rfl
    · intro c' hc'
      ext i
      obtain ⟨w0, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
      have hw0' : (⟨w0, hw0.1⟩ : W) ≠ 0 := fun h => hw0.2 (congrArg Subtype.val h)
      have h1 : proj i (f ⟨w0, hw0.1⟩) = c i • ⟨w0, hw0.1⟩ := DFunLike.congr_fun (hc i) ⟨w0, hw0.1⟩
      have h2 : proj i (f ⟨w0, hw0.1⟩) = c' i • ⟨w0, hw0.1⟩ := by
        rw [hc', LinearMap.sum_apply, map_sum, Finset.sum_eq_single i]
        · rw [LinearMap.smul_apply, map_smul, hproj_ei]
          simp only [↓reduceIte]
        · intro j _ hji
          rw [LinearMap.smul_apply, map_smul, hproj_ei]
          simp only [hji.symm, ↓reduceIte, smul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h3 : (c' i - c i) • (⟨w0, hw0.1⟩ : W) = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
      rcases smul_eq_zero.mp h3 with hsub | h0
      · exact sub_eq_zero.mp hsub
      · exact absurd h0 hw0'
  · intro n c hcw v
    rw [← hsum_proj v, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← he_eq i n (proj i v)]
    have : restrictRep ρ W hW n (proj i v) = c • proj i v := Subtype.ext (hcw (proj i v))
    rw [this, map_smul]

/-- Clifford's theorem: for a simple `G`-representation `V` and normal `N ⊴ G`,
either `V` is `N`-isotypic or `V` decomposes into `r ≥ 2` transitively permuted isotypic
components of equal dimension `finrank V / r`. -/
private lemma clifford_dichotomy {K V G : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (hS : IsSimpleRep ρ)
    (N : Subgroup G) [N.Normal] :
    ∃ (W : Submodule K V) (hW : IsInv (ρ.comp N.subtype) W),
      W ≠ ⊥ ∧ IsSimpleRep (restrictRep (ρ.comp N.subtype) W hW) ∧
      (isoComp (ρ.comp N.subtype) W hW = ⊤ ∨
        ∃ (G1 : Subgroup G) (r : ℕ),
          2 ≤ r ∧ G1.FiniteIndex ∧ G1.index = r ∧
          IsInv (ρ.comp G1.subtype) (isoComp (ρ.comp N.subtype) W hW) ∧
          Module.finrank K V = r * Module.finrank K (isoComp (ρ.comp N.subtype) W hW)) := by
  classical
  let ρN := ρ.comp N.subtype
  obtain ⟨W, hW, hWne, hSW⟩ := simple_exists_min_inv ρN
  refine ⟨W, hW, hWne, hSW, ?_⟩
  let I0 := isoComp ρN W hW
  by_cases htop : I0 = ⊤
  · exact Or.inl htop
  · right
    let orb : Set (Submodule K V) := Set.range (fun g : G => I0.map (ρ g).toLinearMap)
    have horb_iso : ∀ g : G, I0.map (ρ g).toLinearMap =
        isoComp ρN (W.map (ρ g).toLinearMap) (map_inv_normal ρ N W hW g) :=
      fun g => isoComp_map_normal ρ N W hW g
    have hindep : ∀ (s : Finset (Submodule K V)), (↑s : Set (Submodule K V)) ⊆ orb →
        iSupIndep (fun U : s => U.1) := by
      intro s hs
      rw [iSupIndep_def]
      intro ⟨U, hUs⟩
      obtain ⟨gU, rfl⟩ := hs hUs
      dsimp only
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      by_contra hx0
      let Wg := W.map (ρ gU).toLinearMap
      have hWg : IsInv ρN Wg := map_inv_normal ρ N W hW gU
      have hSWg : IsSimpleRep (restrictRep ρN Wg hWg) := map_simple_normal ρ N W hW hSW gU
      let rest : Finset (Submodule K V) := s.erase (I0.map (ρ gU).toLinearMap)
      have hsup_eq : (⨆ t : s, ⨆ (_ : t ≠ ⟨I0.map (ρ gU).toLinearMap, hUs⟩), t.1) =
          ⨆ t : rest, t.1 := by
        apply le_antisymm
        · refine iSup₂_le (fun ⟨t, hts⟩ hne => ?_)
          have htrest : t ∈ rest := Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hts⟩
          exact le_iSup (fun y : rest => y.1) ⟨t, htrest⟩
        · refine iSup_le (fun ⟨t, htrest⟩ => ?_)
          have ⟨hne, hts⟩ := Finset.mem_erase.mp htrest
          exact le_iSup₂_of_le (⟨t, hts⟩ : s) (fun h => hne (congrArg Subtype.val h)) le_rfl
      have ⟨lU, hlU⟩ := iSup_eq_list_foldr
        (fun X : {U : Submodule K V // ∃ hU : IsInv ρN U, EquivRep (restrictRep ρN Wg hWg) (restrictRep ρN U hU)} => X.1)
      have hU_eq : I0.map (ρ gU).toLinearMap = (lU.map (fun X => X.1)).foldr (· ⊔ ·) (⊥ : Submodule K V) := by
        rw [horb_iso gU]; exact hlU
      have hrest_list : ∀ t : rest, ∃ lt : List (Submodule K V),
          t.1 = lt.foldr (· ⊔ ·) (⊥ : Submodule K V) ∧
          ∀ A ∈ lt, ∃ (hA : IsInv ρN A), IsSimpleRep (restrictRep ρN A hA) ∧
            ¬ EquivRep (restrictRep ρN Wg hWg) (restrictRep ρN A hA) := by
        intro ⟨t, htrest⟩
        have ⟨hne, hts⟩ := Finset.mem_erase.mp htrest
        obtain ⟨gt, hgt⟩ := hs hts
        dsimp only at hgt
        subst hgt
        let Wt := W.map (ρ gt).toLinearMap
        have hWt : IsInv ρN Wt := map_inv_normal ρ N W hW gt
        have hSWt : IsSimpleRep (restrictRep ρN Wt hWt) := map_simple_normal ρ N W hW hSW gt
        have hnotiso_gt : ¬ EquivRep (restrictRep ρN Wg hWg) (restrictRep ρN Wt hWt) := by
          intro hiso
          apply hne
          rw [horb_iso gt, horb_iso gU]
          exact isoComp_eq_of_equiv ρN Wt hWt Wg hWg (equivRep_symm hiso)
        have ⟨lt0, hlt0⟩ := iSup_eq_list_foldr
          (fun X : {U : Submodule K V // ∃ hU : IsInv ρN U, EquivRep (restrictRep ρN Wt hWt) (restrictRep ρN U hU)} => X.1)
        refine ⟨lt0.map (fun X => X.1), ?_, ?_⟩
        · change I0.map (ρ gt).toLinearMap = _; rw [horb_iso gt]; exact hlt0
        · intro A hA
          rcases List.mem_map.mp hA with ⟨⟨A, hAinv, hAiso⟩, _, rfl⟩
          have hSA : IsSimpleRep (restrictRep ρN A hAinv) := by
            rcases hAiso with ⟨eA, heA⟩
            intro Z hZ
            let Z' : Submodule K Wt := Z.comap eA.toLinearMap
            have hZ'_inv : IsInv (restrictRep ρN Wt hWt) Z' := by
              intro n w hw; change eA (restrictRep ρN Wt hWt n w) ∈ Z; rw [heA]; exact hZ n _ hw
            rcases hSWt Z' hZ'_inv with hbot | htop
            · left; ext a; simp only [Submodule.mem_bot]
              constructor
              · intro ha
                have : eA.symm a ∈ Z' := by change eA (eA.symm a) ∈ Z; simpa using ha
                rw [hbot, Submodule.mem_bot] at this; simpa using congrArg eA this
              · intro ha; rw [ha]; exact Z.zero_mem
            · right; ext a; simp only [Submodule.mem_top, iff_true]
              have : eA.symm a ∈ Z' := htop ▸ Submodule.mem_top
              change eA (eA.symm a) ∈ Z at this; simpa using this
          exact ⟨hAinv, hSA, fun h => hnotiso_gt (equivRep_trans h (equivRep_symm hAiso))⟩
      choose lrest hlrest_eq hlrest_spec using hrest_list
      let Lall : List (Submodule K V) := (Finset.univ.toList.map lrest).flatten
      have hLall_spec : ∀ A ∈ Lall, ∃ (hA : IsInv ρN A), IsSimpleRep (restrictRep ρN A hA) ∧
          ¬ EquivRep (restrictRep ρN Wg hWg) (restrictRep ρN A hA) := by
        intro A hA
        rcases List.mem_flatten.mp hA with ⟨lt, hlt, hAlt⟩
        rcases List.mem_map.mp hlt with ⟨t, _, rfl⟩
        exact hlrest_spec t A hAlt
      have hLall_sup : (⨆ t : rest, t.1) ≤ Lall.foldr (· ⊔ ·) (⊥ : Submodule K V) := by
        refine iSup_le (fun t => ?_)
        rw [hlrest_eq t]
        have hsub : ∀ A ∈ lrest t, A ∈ Lall := fun A hA =>
          List.mem_flatten.mpr ⟨lrest t, List.mem_map.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), rfl⟩, hA⟩
        have hfold : ∀ (l₁ l₂ : List (Submodule K V)), (∀ a ∈ l₁, a ∈ l₂) →
            l₁.foldr (· ⊔ ·) (⊥ : Submodule K V) ≤ l₂.foldr (· ⊔ ·) (⊥ : Submodule K V) := by
          intro l₁ l₂ h
          induction l₁ with
          | nil => exact bot_le
          | cons a as iha =>
            refine sup_le ?_ (iha (fun b hb => h b (List.mem_cons_of_mem a hb)))
            have ha := h a (by simp)
            clear iha h as
            induction l₂ with
            | nil => simp at ha
            | cons c cs ihc =>
              rcases List.mem_cons.mp ha with rfl | hcs
              · exact le_sup_left
              · exact le_sup_of_le_right (ihc hcs)
        exact hfold (lrest t) Lall hsub
      let M := (I0.map (ρ gU).toLinearMap) ⊓ (⨆ t : rest, t.1)
      have hM_inv : IsInv ρN M := by
        intro n v ⟨hv1, hv2⟩
        refine ⟨?_, ?_⟩
        · rw [horb_iso gU] at hv1 ⊢; exact isoComp_inv ρN Wg hWg n v hv1
        · have hle : (⨆ t : rest, t.1).map (ρN n).toLinearMap ≤ (⨆ t : rest, t.1) := by
            rw [Submodule.map_iSup]
            refine iSup_le (fun t => ?_)
            have ⟨_, hts⟩ := Finset.mem_erase.mp t.2
            obtain ⟨gt, hgt⟩ := hs hts
            dsimp only at hgt
            have htinv : IsInv ρN t.1 := by
              rw [← hgt, horb_iso gt]; exact isoComp_inv ρN _ _
            exact (by rintro _ ⟨u, hu, rfl⟩; exact htinv n u hu : t.1.map (ρN n).toLinearMap ≤ t.1).trans
              (le_iSup (fun y : rest => y.1) t)
          exact hle ⟨v, hv2, rfl⟩
      have hM_ne : M ≠ ⊥ := by
        intro hbot
        apply hx0
        have : x ∈ (⊥ : Submodule K V) := hbot ▸ ⟨hx1, hsup_eq ▸ hx2⟩
        exact (Submodule.mem_bot K).mp this
      have hlU_spec : ∀ A ∈ lU.map (fun X => X.1), ∃ (hA : IsInv ρN A),
          IsSimpleRep (restrictRep ρN A hA) ∧ EquivRep (restrictRep ρN Wg hWg) (restrictRep ρN A hA) := by
        intro A hA
        rcases List.mem_map.mp hA with ⟨⟨A, hAinv, hAiso⟩, _, rfl⟩
        have hSA : IsSimpleRep (restrictRep ρN A hAinv) := by
          rcases hAiso with ⟨eA, heA⟩
          intro Z hZ
          let Z' : Submodule K Wg := Z.comap eA.toLinearMap
          have hZ'_inv : IsInv (restrictRep ρN Wg hWg) Z' := by
            intro n w hw; change eA (restrictRep ρN Wg hWg n w) ∈ Z; rw [heA]; exact hZ n _ hw
          rcases hSWg Z' hZ'_inv with hbot | htop
          · left; ext a; simp only [Submodule.mem_bot]
            constructor
            · intro ha
              have : eA.symm a ∈ Z' := by change eA (eA.symm a) ∈ Z; simpa using ha
              rw [hbot, Submodule.mem_bot] at this; simpa using congrArg eA this
            · intro ha; rw [ha]; exact Z.zero_mem
          · right; ext a; simp only [Submodule.mem_top, iff_true]
            have : eA.symm a ∈ Z' := htop ▸ Submodule.mem_top
            change eA (eA.symm a) ∈ Z at this; simpa using this
        exact ⟨hAinv, hSA, hAiso⟩
      obtain ⟨W', hW', hW'_le, hSW', hiso'⟩ :=
        exists_iso_simple_of_le_isotypic ρN Wg hWg (lU.map (fun X => X.1)) hlU_spec M hM_inv hM_ne
          (hU_eq ▸ inf_le_left)
      have hLall_spec' : ∀ A ∈ Lall, ∃ (hA : IsInv ρN A), IsSimpleRep (restrictRep ρN A hA) ∧
          ¬ EquivRep (restrictRep ρN W' hW') (restrictRep ρN A hA) := by
        intro A hA
        rcases hLall_spec A hA with ⟨hAinv, hSA, hnot⟩
        exact ⟨hAinv, hSA, fun h => hnot (equivRep_trans hiso' h)⟩
      have hzero := hom_to_noniso_sum_eq_zero ρN W' hW' hSW' Lall hLall_spec' W'.subtype
        (fun _ _ => rfl) (by
          rw [Submodule.range_subtype]
          exact hW'_le.trans (inf_le_right.trans hLall_sup))
      rcases hiso' with ⟨eW', _⟩
      obtain ⟨w0, hw0W, hw0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
      let wg0 : Wg := ⟨ρ gU w0, ⟨w0, hw0W, rfl⟩⟩
      have hwg0_ne : wg0 ≠ 0 := by
        intro h
        have : ρ gU w0 = 0 := congrArg Subtype.val h
        exact hw0ne ((ρ gU).injective (by rw [this, map_zero]))
      have hw'_ne : eW' wg0 ≠ 0 := fun h => hwg0_ne (eW'.injective (by rw [h, map_zero]))
      have h0 := DFunLike.congr_fun hzero (eW' wg0)
      exact hw'_ne (Subtype.ext h0)
    have hI0_pos : 1 ≤ Module.finrank K I0 := by
      have hWpos : 1 ≤ Module.finrank K W := by
        have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
        exact Module.finrank_pos
      exact hWpos.trans (Submodule.finrank_mono (le_isoComp_self ρN W hW))
    have horb_dim : ∀ U ∈ orb, Module.finrank K U = Module.finrank K I0 := by
      rintro _ ⟨g, rfl⟩
      exact LinearEquiv.finrank_map_eq (ρ g) I0
    have horb_fin : orb.Finite := by
      by_contra hinf
      obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank K V + 1)
      have hind := hindep s hs_sub
      have hsum := finrank_iSup_eq_sum hind
      have h1 : s.card ≤ ∑ U : s, Module.finrank K U.1 := by
        calc s.card = ∑ _U : s, 1 := by simp
          _ ≤ ∑ U : s, Module.finrank K U.1 := by
            refine Finset.sum_le_sum (fun U _ => ?_)
            rw [horb_dim U.1 (hs_sub U.2)]
            exact hI0_pos
      have hle : Module.finrank K ↥(⨆ U : s, U.1) ≤ Module.finrank K V := Submodule.finrank_le _
      omega
    let sOrb : Finset (Submodule K V) := horb_fin.toFinset
    have hsOrb_sub : (↑sOrb : Set (Submodule K V)) ⊆ orb := by
      intro U hU; exact horb_fin.mem_toFinset.mp hU
    have hsup_top : (⨆ U : sOrb, U.1) = ⊤ := by
      have hinv : IsInv ρ (⨆ U : sOrb, U.1) := by
        intro g v hv
        have hle : (⨆ U : sOrb, U.1).map (ρ g).toLinearMap ≤ ⨆ U : sOrb, U.1 := by
          rw [Submodule.map_iSup]
          refine iSup_le (fun ⟨U, hU⟩ => ?_)
          obtain ⟨g0, hUeq⟩ := horb_fin.mem_toFinset.mp hU
          dsimp only at hUeq
          change U.map (ρ g).toLinearMap ≤ _
          rw [← hUeq, map_rep_mul]
          have hmem : I0.map (ρ (g * g0)).toLinearMap ∈ sOrb :=
            horb_fin.mem_toFinset.mpr ⟨g * g0, rfl⟩
          exact le_iSup (fun Y : sOrb => Y.1) ⟨_, hmem⟩
        exact hle ⟨v, hv, rfl⟩
      have hne : (⨆ U : sOrb, U.1) ≠ ⊥ := by
        intro hbot
        apply hWne
        have hI0mem : I0 ∈ sOrb := horb_fin.mem_toFinset.mpr ⟨1, map_rep_one ρ I0⟩
        have hWle : W ≤ ⊥ := hbot ▸ (le_isoComp_self ρN W hW).trans
          (le_iSup (fun Y : sOrb => Y.1) ⟨I0, hI0mem⟩)
        exact le_bot_iff.mp hWle
      exact (hS _ hinv).resolve_left hne
    have hdim_eq : Module.finrank K V = sOrb.card * Module.finrank K I0 := by
      have h1 := finrank_iSup_eq_sum (hindep sOrb hsOrb_sub)
      rw [hsup_top, finrank_top] at h1
      rw [h1]
      calc ∑ U : sOrb, Module.finrank K U.1
          = ∑ _U : sOrb, Module.finrank K I0 :=
            Finset.sum_congr rfl (fun U _ => horb_dim U.1 (hsOrb_sub U.2))
        _ = sOrb.card * Module.finrank K I0 := by simp
    have hcard_ge2 : 2 ≤ sOrb.card := by
      by_contra hlt
      have hI0mem : I0 ∈ sOrb := horb_fin.mem_toFinset.mpr ⟨1, map_rep_one ρ I0⟩
      have hpos : 1 ≤ sOrb.card := Finset.card_pos.mpr ⟨I0, hI0mem⟩
      have hcard1 : sOrb.card = 1 := by omega
      rw [hcard1, one_mul] at hdim_eq
      exact htop (Submodule.eq_top_of_finrank_eq hdim_eq.symm)
    let G1 : Subgroup G :=
      { carrier := {g : G | I0.map (ρ g).toLinearMap = I0}
        one_mem' := map_rep_one ρ I0
        mul_mem' := fun {a b} ha hb => by
          change I0.map (ρ (a * b)).toLinearMap = I0
          rw [← map_rep_mul, hb, ha]
        inv_mem' := fun {a} ha => by
          change I0.map (ρ a⁻¹).toLinearMap = I0
          calc I0.map (ρ a⁻¹).toLinearMap
              = (I0.map (ρ a).toLinearMap).map (ρ a⁻¹).toLinearMap := by rw [ha]
            _ = I0.map (ρ (a⁻¹ * a)).toLinearMap := map_rep_mul ρ a⁻¹ a I0
            _ = I0 := by rw [inv_mul_cancel, map_rep_one] }
    let φ : G ⧸ G1 → sOrb := Quotient.lift
      (fun g : G => ⟨I0.map (ρ g).toLinearMap, horb_fin.mem_toFinset.mpr ⟨g, rfl⟩⟩)
      (fun g₁ g₂ h => by
        apply Subtype.ext
        have hmem : g₁⁻¹ * g₂ ∈ G1 := QuotientGroup.leftRel_apply.mp h
        have h1 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        change I0.map (ρ g₁).toLinearMap = I0.map (ρ g₂).toLinearMap
        rw [h1, ← map_rep_mul, hmem])
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using QuotientGroup.induction_on with
        | H g₁ =>
          induction q₂ using QuotientGroup.induction_on with
          | H g₂ =>
            rw [QuotientGroup.eq]
            change I0.map (ρ (g₁⁻¹ * g₂)).toLinearMap = I0
            have heq : I0.map (ρ g₁).toLinearMap = I0.map (ρ g₂).toLinearMap := congrArg Subtype.val hq
            rw [← map_rep_mul, ← heq, map_rep_mul, inv_mul_cancel, map_rep_one]
      · rintro ⟨U, hU⟩
        obtain ⟨g, rfl⟩ := horb_fin.mem_toFinset.mp hU
        exact ⟨g, rfl⟩
    let eQ : (G ⧸ G1) ≃ sOrb := Equiv.ofBijective φ hφ_bij
    have : Finite (G ⧸ G1) := Finite.of_equiv sOrb eQ.symm
    have hfi : G1.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hidx : G1.index = sOrb.card := by
      rw [Subgroup.index_eq_card, Nat.card_congr eQ, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hG1_inv : IsInv (ρ.comp G1.subtype) I0 := by
      intro ⟨g, hg⟩ v hv
      have : ρ g v ∈ I0.map (ρ g).toLinearMap := ⟨v, hv, rfl⟩
      rw [hg] at this
      exact this
    exact ⟨G1, sOrb.card, hcard_ge2, hfi, hidx, hG1_inv, hdim_eq⟩

/-! ### 6. Solvable non-scalar normal subgroup step -/

private lemma exists_abelian_nontrivial_normal_of_solvable {Q : Type*} [Group Q]
    [Group.IsSolvable Q] [Nontrivial Q] :
    ∃ A : Subgroup Q, A.Normal ∧ A ≠ ⊥ ∧ ∀ a b : A, a * b = b * a := by
  classical
  have hsol : ∃ k : ℕ, Subgroup.derivedSeries Q k = ⊥ := Group.IsSolvable.solvable
  let k := Nat.find hsol
  have hk_bot : Subgroup.derivedSeries Q k = ⊥ := Nat.find_spec hsol
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Subgroup.derivedSeries_zero] at hk_bot
    exact top_ne_bot hk_bot
  let A := Subgroup.derivedSeries Q (k - 1)
  have hA_ne : A ≠ ⊥ := Nat.find_min hsol (by omega : k - 1 < k)
  have hA_comm : ⁅A, A⁆ = ⊥ := by
    have hk1 : (k - 1) + 1 = k := by omega
    have h := Subgroup.derivedSeries_succ Q (k - 1)
    rw [hk1, hk_bot] at h
    exact h.symm
  refine ⟨A, Subgroup.derivedSeries_normal Q (k - 1), hA_ne, ?_⟩
  intro ⟨a, ha⟩ ⟨b, hb⟩
  apply Subtype.ext
  have hcomm : ⁅a, b⁆ ∈ ⁅A, A⁆ := Subgroup.commutator_mem_commutator ha hb
  rw [hA_comm, Subgroup.mem_bot] at hcomm
  rw [commutatorElement_def] at hcomm
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = 1 * (b * a) := by rw [hcomm]
    _ = b * a := one_mul _

/-! ### 7. Main induction on `Module.finrank K V` -/

private lemma main_induction :
    ∀ (d : ℕ) (K V G : Type) [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] [Nontrivial V] [Group G],
      Group.IsSolvable G → Module.finrank K V = d → ∀ ρ : G →* (V ≃ₗ[K] V),
      ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ d ^ 2 * Nat.factorial (d ^ 2) ∧
        ∃ L : Submodule K V, Module.finrank K L = 1 ∧ ∀ g ∈ H, ∀ v ∈ L, ρ g v ∈ L := by
  classical
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro K V G _ _ _ _ _ _ _ hsol hd ρ
    have : Group.IsSolvable G := hsol
    have hd_pos : 1 ≤ d := by
      rw [← hd]
      exact Module.finrank_pos
    by_cases hS : IsSimpleRep ρ
    · let Z : Subgroup G :=
        { carrier := {g : G | ∃ c : K, (ρ g).toLinearMap = c • LinearMap.id}
          one_mem' := ⟨1, by ext v; simp⟩
          mul_mem' := fun {a b} ⟨ca, ha⟩ ⟨cb, hb⟩ => ⟨ca * cb, by
            ext v
            change ρ (a * b) v = (ca * cb) • v
            rw [map_mul]
            change (ρ a).toLinearMap ((ρ b).toLinearMap v) = (ca * cb) • v
            rw [hb, ha]
            simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]⟩
          inv_mem' := fun {a} ⟨ca, ha⟩ => by
            have hca : ca ≠ 0 := by
              intro h0
              obtain ⟨v, hv⟩ := exists_ne (0 : V)
              have : ρ a v = 0 := by
                change (ρ a).toLinearMap v = 0; rw [ha, h0]; simp
              exact hv ((ρ a).injective (by rw [this, map_zero]))
            refine ⟨ca⁻¹, ?_⟩
            ext v
            apply (ρ a).injective
            have h1 : ρ a (ρ a⁻¹ v) = v := by
              change (ρ a * ρ a⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
            change ρ a (ρ a⁻¹ v) = (ρ a).toLinearMap (ca⁻¹ • v)
            rw [h1, ha]
            simp [hca] }
      have hZ_norm : Z.Normal := by
        refine ⟨fun z ⟨c, hc⟩ g => ⟨c, ?_⟩⟩
        ext v
        change ρ (g * z * g⁻¹) v = c • v
        rw [map_mul, map_mul]
        change ρ g ((ρ z).toLinearMap (ρ g⁻¹ v)) = c • v
        rw [hc]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
        have h1 : ρ g (ρ g⁻¹ v) = v := by
          change (ρ g * ρ g⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
        rw [h1]
      have : Z.Normal := hZ_norm
      by_cases hZtop : Z = ⊤
      · obtain ⟨v, hv⟩ := exists_ne (0 : V)
        refine ⟨⊤, inferInstance, ?_, K ∙ v, finrank_span_singleton hv, ?_⟩
        · rw [Subgroup.index_top]
          exact Nat.mul_pos (Nat.pow_pos hd_pos) (Nat.factorial_pos _)
        · intro g _ x hx
          rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
          have hgZ : g ∈ Z := hZtop ▸ Subgroup.mem_top g
          rcases hgZ with ⟨c, hc⟩
          have : ρ g (a • v) = (c * a) • v := by
            change (ρ g).toLinearMap (a • v) = (c * a) • v
            rw [hc]
            simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
          rw [this]
          exact Submodule.mem_span_singleton.mpr ⟨c * a, rfl⟩
      · have : Nontrivial (G ⧸ Z) := by
          have hex : ∃ g : G, g ∉ Z := by
            by_contra hall
            push Not at hall
            exact hZtop (eq_top_iff.mpr (fun g _ => hall g))
          rcases hex with ⟨g, hg⟩
          exact ⟨1, (g : G ⧸ Z), fun h => hg ((QuotientGroup.eq_one_iff g).mp h.symm)⟩
        have : Group.IsSolvable (G ⧸ Z) :=
          Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective Z)
        obtain ⟨A, hAnorm, hAne, hAcomm⟩ := exists_abelian_nontrivial_normal_of_solvable (Q := G ⧸ Z)
        let M : Subgroup G := A.comap (QuotientGroup.mk' Z)
        have hM_norm : M.Normal :=
          ⟨fun m hm g => by
            change QuotientGroup.mk' Z (g * m * g⁻¹) ∈ A
            rw [map_mul, map_mul, map_inv]
            exact hAnorm.conj_mem _ hm (QuotientGroup.mk' Z g)⟩
        have : M.Normal := hM_norm
        have hZleM : Z ≤ M := by
          intro z hz
          change (z : G ⧸ Z) ∈ A
          rw [(QuotientGroup.eq_one_iff z).mpr hz]
          exact A.one_mem
        have hMneZ : M ≠ Z := by
          intro hMZ
          apply hAne
          ext q
          induction q using QuotientGroup.induction_on with
          | H g =>
            simp only [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
            have : g ∈ M ↔ g ∈ Z := by rw [hMZ]
            exact this
        have hMcomm : ∀ x ∈ M, ∀ y ∈ M, x * y * x⁻¹ * y⁻¹ ∈ Z := by
          intro x hx y hy
          rw [← QuotientGroup.eq_one_iff]
          have h1 : (⟨QuotientGroup.mk' Z x, hx⟩ : A) * ⟨QuotientGroup.mk' Z y, hy⟩ =
              ⟨QuotientGroup.mk' Z y, hy⟩ * ⟨QuotientGroup.mk' Z x, hx⟩ := hAcomm _ _
          have h2 : QuotientGroup.mk' Z x * QuotientGroup.mk' Z y =
              QuotientGroup.mk' Z y * QuotientGroup.mk' Z x := congrArg Subtype.val h1
          have h3 : ((x * y * x⁻¹ * y⁻¹ : G) : G ⧸ Z) =
              QuotientGroup.mk' Z x * QuotientGroup.mk' Z y * (QuotientGroup.mk' Z x)⁻¹ * (QuotientGroup.mk' Z y)⁻¹ := by
            change QuotientGroup.mk' Z (x * y * x⁻¹ * y⁻¹) = _
            simp [map_mul, map_inv]
          rw [h3, h2]
          group
        obtain ⟨W, hW, hWne, hSW, hcliff⟩ := clifford_dichotomy ρ hS M
        rcases hcliff with hiso_top | ⟨G1, r, hr2, hG1fi, hG1idx, hG1inv, hdim_eq⟩
        · let ρM := ρ.comp M.subtype
          let R : Subgroup G :=
            { carrier := {x : G | x ∈ M ∧ ∀ y ∈ M, ρ x * ρ y = ρ y * ρ x}
              one_mem' := ⟨M.one_mem, fun y _ => by rw [map_one, one_mul, mul_one]⟩
              mul_mem' := fun {a b} ⟨haM, haC⟩ ⟨hbM, hbC⟩ => ⟨M.mul_mem haM hbM, fun y hy => by
                rw [map_mul, mul_assoc, hbC y hy, ← mul_assoc, haC y hy, mul_assoc]⟩
              inv_mem' := fun {a} ⟨haM, haC⟩ => ⟨M.inv_mem haM, fun y hy => by
                rw [map_inv]
                have h := congrArg (fun t => (ρ a)⁻¹ * t * (ρ a)⁻¹) (haC y hy)
                simp only [inv_mul_cancel_left, mul_assoc, mul_inv_cancel, mul_one] at h
                exact h.symm⟩ }
          have hR_norm : R.Normal := by
            refine ⟨fun x ⟨hxM, hxC⟩ g => ⟨hM_norm.conj_mem x hxM g, fun y hy => ?_⟩⟩
            have hy' : g⁻¹ * y * g ∈ M := hM_norm.conj_mem' y hy g
            have hc := hxC (g⁻¹ * y * g) hy'
            have h1 : g * x * g⁻¹ * y = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by group
            have h2 : y * (g * x * g⁻¹) = g * ((g⁻¹ * y * g) * x) * g⁻¹ := by group
            calc ρ (g * x * g⁻¹) * ρ y = ρ (g * x * g⁻¹ * y) := (map_mul ρ _ _).symm
              _ = ρ (g * (x * (g⁻¹ * y * g)) * g⁻¹) := by rw [h1]
              _ = ρ g * (ρ x * ρ (g⁻¹ * y * g)) * ρ g⁻¹ := by simp [map_mul]
              _ = ρ g * (ρ (g⁻¹ * y * g) * ρ x) * ρ g⁻¹ := by rw [hc]
              _ = ρ (g * ((g⁻¹ * y * g) * x) * g⁻¹) := by simp [map_mul]
              _ = ρ (y * (g * x * g⁻¹)) := by rw [h2]
              _ = ρ y * ρ (g * x * g⁻¹) := map_mul ρ _ _
          have : R.Normal := hR_norm
          obtain ⟨WR, hWR, hWRne, hSWR, hcliffR⟩ := clifford_dichotomy ρ hS R
          rcases hcliffR with hisoR_top | ⟨G1, r, hr2, hG1fi, hG1idx, hG1inv, hdim_eq⟩
          · have hR_comm : ∀ x₁ x₂ : R, restrictRep (ρ.comp R.subtype) WR hWR x₁ *
                restrictRep (ρ.comp R.subtype) WR hWR x₂ =
                restrictRep (ρ.comp R.subtype) WR hWR x₂ *
                restrictRep (ρ.comp R.subtype) WR hWR x₁ := by
              intro x₁ x₂
              ext ⟨w, hw⟩
              have hc := x₁.2.2 x₂.1 x₂.2.1
              exact DFunLike.congr_fun hc w
            have : Nontrivial WR := Submodule.nontrivial_iff_ne_bot.mpr hWRne
            have ⟨_, hWR_scal⟩ := simple_of_comm_finrank_eq_one hSWR hR_comm
            obtain ⟨_, _, _, _, _, _, _, hR_lift⟩ :=
              isotypic_decomp_and_hom_finrank (ρ.comp R.subtype) WR hWR hWRne hSWR hisoR_top
            have hRleZ : R ≤ Z := by
              intro x hx
              obtain ⟨c, hc⟩ := hWR_scal ⟨x, hx⟩
              refine ⟨c, ?_⟩
              ext v
              exact hR_lift ⟨x, hx⟩ c (fun w => by
                have := DFunLike.congr_fun hc w
                exact congrArg Subtype.val this) v
            have hR_eq_Z : ∀ x ∈ M, (∀ y ∈ M, ρ x * ρ y = ρ y * ρ x) → x ∈ Z :=
              fun x hxM hxC => hRleZ ⟨hxM, hxC⟩
            obtain ⟨k, e, hkpos, hdim_W, he_eq, he_inj, he_basis, hM_lift⟩ :=
              isotypic_decomp_and_hom_finrank ρM W hW hWne hSW hiso_top
            let d1 := Module.finrank K W
            have hd1_ge2 : 2 ≤ d1 := by
              by_contra hlt
              have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
              have hd1_pos : 1 ≤ d1 := Module.finrank_pos
              have hd1_eq1 : Module.finrank K W = 1 := by omega
              apply hMneZ
              apply le_antisymm _ hZleM
              intro x hxM
              obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (restrictRep ρM W hW ⟨x, hxM⟩).toLinearMap
              let E := Module.End.eigenspace (restrictRep ρM W hW ⟨x, hxM⟩).toLinearMap c
              have hE_ne : E ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hc
              have hE_top : E = ⊤ := by
                have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE_ne
                have hpos : 1 ≤ Module.finrank K E := Module.finrank_pos
                have hle := Submodule.finrank_le E
                exact Submodule.eq_top_of_finrank_eq (by omega)
              refine ⟨c, ?_⟩
              ext v
              exact hM_lift ⟨x, hxM⟩ c (fun w => by
                have hw : w ∈ E := hE_top ▸ Submodule.mem_top
                exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw)) v
            let ZM : Subgroup M := Z.subgroupOf M
            have hZM_norm : ZM.Normal :=
              ⟨fun z hz m => hZ_norm.conj_mem z.1 hz m.1⟩
            have : ZM.Normal := hZM_norm
            have hlam_ex : ∀ x y : M, ∃ c : K, (ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹)).toLinearMap = c • LinearMap.id :=
              fun x y => hMcomm x.1 x.2 y.1 y.2
            choose lam hlam using hlam_ex
            have hlam_conj : ∀ x y : M, (restrictRep ρM W hW x).toLinearMap ∘ₗ
                (restrictRep ρM W hW y).toLinearMap ∘ₗ (restrictRep ρM W hW x⁻¹).toLinearMap =
                lam x y • (restrictRep ρM W hW y).toLinearMap := by
              intro x y
              ext ⟨w, hw⟩
              change ρ x.1 (ρ y.1 (ρ x.1⁻¹ w)) = lam x y • ρ y.1 w
              have h1 : x.1 * y.1 * x.1⁻¹ = (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * y.1 := by group
              have h0 : ρ x.1 (ρ y.1 (ρ x.1⁻¹ w)) = ρ (x.1 * y.1 * x.1⁻¹) w := by
                rw [map_mul, map_mul]; rfl
              rw [h0, h1, map_mul]
              change (ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹)).toLinearMap (ρ y.1 w) = lam x y • ρ y.1 w
              rw [hlam x y]; rfl
            have hlam_eq_iff : ∀ x y : M, lam x y = 1 ↔ ρ x.1 * ρ y.1 = ρ y.1 * ρ x.1 := by
              intro x y
              constructor
              · intro h1
                ext v
                have h2 : x.1 * y.1 = (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * (y.1 * x.1) := by group
                have hmul : ρ x.1 * ρ y.1 = ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * (ρ y.1 * ρ x.1) := by
                  calc ρ x.1 * ρ y.1 = ρ (x.1 * y.1) := (map_mul ρ _ _).symm
                    _ = ρ ((x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * (y.1 * x.1)) := congrArg ρ h2
                    _ = ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * (ρ y.1 * ρ x.1) := by
                      rw [map_mul ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) (y.1 * x.1), map_mul ρ y.1 x.1]
                rw [hmul]
                change (ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹)).toLinearMap ((ρ y.1 * ρ x.1) v) = _
                rw [hlam x y, h1, one_smul]; rfl
              · intro hc
                obtain ⟨v, hv⟩ := exists_ne (0 : V)
                have h1 : (ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹)).toLinearMap v = v := by
                  change ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) v = v
                  have : ρ (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) = 1 := by
                    simp only [map_mul, map_inv]
                    rw [hc]; group
                  rw [this]; rfl
                rw [hlam x y] at h1
                simp only [LinearMap.smul_apply, LinearMap.id_apply] at h1
                have h2 : (lam x y - 1) • v = 0 := by rw [sub_smul, one_smul, h1, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv)
            have hlam_mul_right : ∀ x y₁ y₂ : M, lam x (y₁ * y₂) = lam x y₁ * lam x y₂ := by
              intro x y₁ y₂
              obtain ⟨v, hv⟩ := exists_ne (0 : V)
              let c1 := x.1 * y₁.1 * x.1⁻¹ * y₁.1⁻¹
              let c2 := x.1 * y₂.1 * x.1⁻¹ * y₂.1⁻¹
              have h1 : x.1 * (y₁.1 * y₂.1) * x.1⁻¹ * (y₁.1 * y₂.1)⁻¹ = c1 * (y₁.1 * c2 * y₁.1⁻¹) := by
                dsimp [c1, c2]; group
              have h2 : ρ (x.1 * (y₁.1 * y₂.1) * x.1⁻¹ * (y₁.1 * y₂.1)⁻¹) v =
                  (lam x y₁ * lam x y₂) • v := by
                rw [h1, map_mul]
                change (ρ c1).toLinearMap (ρ (y₁.1 * c2 * y₁.1⁻¹) v) = _
                have hinner : ρ (y₁.1 * c2 * y₁.1⁻¹) v = ρ y₁.1 ((ρ c2).toLinearMap (ρ y₁.1⁻¹ v)) := by
                  rw [map_mul, map_mul]; rfl
                rw [hinner, hlam x y₂, hlam x y₁]
                simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, mul_smul]
                have : ρ y₁.1 (ρ y₁.1⁻¹ v) = v := by
                  change (ρ y₁.1 * ρ y₁.1⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
                rw [this, smul_smul, mul_comm, mul_smul]
              have h3 : ρ (x.1 * (y₁.1 * y₂.1) * x.1⁻¹ * (y₁.1 * y₂.1)⁻¹) v = lam x (y₁ * y₂) • v := by
                change (ρ (x.1 * (y₁ * y₂).1 * x.1⁻¹ * (y₁ * y₂).1⁻¹)).toLinearMap v = _
                rw [hlam x (y₁ * y₂)]; rfl
              have h4 : (lam x (y₁ * y₂) - lam x y₁ * lam x y₂) • v = 0 := by
                rw [sub_smul, ← h3, ← h2, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hv)
            have hlam_inv_right : ∀ x y : M, lam x y⁻¹ = (lam x y)⁻¹ := by
              intro x y
              have h1 := hlam_mul_right x y y⁻¹
              rw [mul_inv_cancel] at h1
              have hone : lam x 1 = 1 := (hlam_eq_iff x 1).mpr (by simp)
              rw [hone] at h1
              exact eq_inv_of_mul_eq_one_right h1.symm
            let rep : (M ⧸ ZM) → (W →ₗ[K] W) := fun q =>
              (restrictRep ρM W hW (Quotient.out q)).toLinearMap
            have hlinind : LinearIndependent K rep := by
              rw [linearIndependent_iff']
              intro s c hc
              suffices ∀ t : ℕ, ∀ (s : Finset (M ⧸ ZM)) (c : (M ⧸ ZM) → K),
                  s.card = t → ∑ q ∈ s, c q • rep q = 0 → ∀ q ∈ s, c q = 0 from
                this s.card s c rfl hc
              intro t
              induction t using Nat.strongRecOn with
              | ind t iht =>
                intro s c hcard hsum q hqs
                by_contra hcq
                by_cases hs1 : s.card = 1
                · rw [Finset.card_eq_one] at hs1
                  rcases hs1 with ⟨q0, rfl⟩
                  have hqq0 : q = q0 := Finset.mem_singleton.mp hqs
                  subst hqq0
                  rw [Finset.sum_singleton] at hsum
                  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
                  obtain ⟨w0, hw0⟩ := exists_ne (0 : W)
                  have h1 : c q • (restrictRep ρM W hW (Quotient.out q)) w0 = 0 :=
                    DFunLike.congr_fun hsum w0
                  rcases smul_eq_zero.mp h1 with hc0 | hw
                  · exact hcq hc0
                  · exact hw0 ((restrictRep ρM W hW (Quotient.out q)).injective (by rw [hw, map_zero]))
                · have hs2 : 2 ≤ s.card := by
                    have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨q, hqs⟩
                    omega
                  obtain ⟨q2, hq2s, hq2ne⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) q
                  have hlam_eq : ∀ y : M, lam y (Quotient.out q2) = lam y (Quotient.out q) := by
                    intro y
                    let yW := (restrictRep ρM W hW y).toLinearMap
                    let yWi := (restrictRep ρM W hW y⁻¹).toLinearMap
                    have hconj : ∑ r ∈ s, (c r * lam y (Quotient.out r)) • rep r = 0 := by
                      have h0 : yW ∘ₗ (∑ r ∈ s, c r • rep r) ∘ₗ yWi = 0 := by rw [hsum]; simp
                      have hcomp : yW ∘ₗ (∑ r ∈ s, c r • rep r) ∘ₗ yWi =
                          ∑ r ∈ s, yW ∘ₗ (c r • rep r) ∘ₗ yWi := by
                        ext w
                        simp [LinearMap.sum_apply, map_sum]
                      rw [hcomp] at h0
                      rw [← h0]
                      refine Finset.sum_congr rfl (fun r _ => ?_)
                      rw [LinearMap.smul_comp, LinearMap.comp_smul, hlam_conj, smul_smul]
                    have hdiff : ∑ r ∈ s.erase q, (c r * (lam y (Quotient.out r) - lam y (Quotient.out q))) • rep r = 0 := by
                      have hsub : (∑ r ∈ s, (c r * lam y (Quotient.out r)) • rep r) -
                          lam y (Quotient.out q) • (∑ r ∈ s, c r • rep r) = 0 := by
                        rw [hconj, hsum, smul_zero, sub_self]
                      rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at hsub
                      rw [← Finset.add_sum_erase s _ hqs] at hsub
                      have hzero_q : (c q * lam y (Quotient.out q)) • rep q -
                          lam y (Quotient.out q) • (c q • rep q) = 0 := by
                        rw [smul_smul, mul_comm (lam y _), sub_self]
                      rw [hzero_q, zero_add] at hsub
                      rw [← hsub]
                      refine Finset.sum_congr rfl (fun r _ => ?_)
                      ext w
                      simp only [LinearMap.sub_apply, LinearMap.smul_apply]
                      rw [mul_sub, sub_smul, smul_smul, mul_comm (lam y _)]
                    have hlt : (s.erase q).card < t := by
                      rw [← hcard]; exact Finset.card_erase_lt_of_mem hqs
                    have hq2er : q2 ∈ s.erase q := Finset.mem_erase.mpr ⟨hq2ne, hq2s⟩
                    have hzero := iht (s.erase q).card hlt (s.erase q)
                      (fun r => c r * (lam y (Quotient.out r) - lam y (Quotient.out q)))
                      rfl hdiff q2 hq2er
                    by_cases hcq2 : c q2 = 0
                    · exfalso
                      have hsum' : ∑ r ∈ s.erase q2, c r • rep r = 0 := by
                        rw [← Finset.add_sum_erase s _ hq2s] at hsum
                        rw [hcq2, zero_smul, zero_add] at hsum
                        exact hsum
                      have hlt2 : (s.erase q2).card < t := by
                        rw [← hcard]; exact Finset.card_erase_lt_of_mem hq2s
                      exact hcq (iht (s.erase q2).card hlt2 (s.erase q2) c rfl hsum' q
                        (Finset.mem_erase.mpr ⟨hq2ne.symm, hqs⟩))
                    · exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcq2)
                  have hcomm_diff : ∀ y ∈ M, ρ ((Quotient.out q2 * (Quotient.out q)⁻¹ : M).1) * ρ y =
                      ρ y * ρ ((Quotient.out q2 * (Quotient.out q)⁻¹ : M).1) := by
                    intro y hy
                    have h1 := (hlam_eq_iff ⟨y, hy⟩ (Quotient.out q2 * (Quotient.out q)⁻¹)).mp (by
                      rw [hlam_mul_right, hlam_inv_right, hlam_eq ⟨y, hy⟩]
                      have hne0 : lam ⟨y, hy⟩ (Quotient.out q) ≠ 0 := by
                        intro h0
                        obtain ⟨v, hv⟩ := exists_ne (0 : V)
                        have hv0 : ρ (y * (Quotient.out q).1 * y⁻¹ * (Quotient.out q).1⁻¹) v = 0 := by
                          change (ρ (y * (Quotient.out q).1 * y⁻¹ * (Quotient.out q).1⁻¹)).toLinearMap v = 0
                          rw [hlam ⟨y, hy⟩ (Quotient.out q), h0]; simp
                        exact hv ((ρ _).injective (by rw [hv0, map_zero]))
                      exact mul_inv_cancel₀ hne0)
                    exact h1.symm
                  have hinZ : (Quotient.out q2 * (Quotient.out q)⁻¹ : M) ∈ ZM :=
                    hR_eq_Z _ (Quotient.out q2 * (Quotient.out q)⁻¹).2 hcomm_diff
                  have hqeq : q2 = q := by
                    rw [← QuotientGroup.out_eq' q2, ← QuotientGroup.out_eq' q]
                    rw [QuotientGroup.eq]
                    have hconj := hZM_norm.conj_mem' _ hinZ (Quotient.out q2)
                    have hinv := ZM.inv_mem hconj
                    convert hinv using 1
                    group
                  exact hq2ne hqeq
            have hfin_MZ : Finite (M ⧸ ZM) := hlinind.finite
            have : Finite (M ⧸ ZM) := hfin_MZ
            let : Fintype (M ⧸ ZM) := Fintype.ofFinite (M ⧸ ZM)
            have hcard_MZ : Nat.card (M ⧸ ZM) ≤ d1 ^ 2 := by
              have hle := hlinind.fintype_card_le_finrank
              rw [Module.finrank_linearMap, ← sq] at hle
              rwa [Nat.card_eq_fintype_card]
            let conjM : G → M → M := fun g m => ⟨g * m.1 * g⁻¹, hM_norm.conj_mem m.1 m.2 g⟩
            let conjM' : G → M → M := fun g m => ⟨g⁻¹ * m.1 * g, hM_norm.conj_mem' m.1 m.2 g⟩
            let act : G →* Equiv.Perm (M ⧸ ZM) :=
              { toFun := fun g =>
                  { toFun := Quotient.lift
                      (fun m : M => (conjM g m : M ⧸ ZM))
                      (fun m₁ m₂ h => by
                        rw [QuotientGroup.eq]
                        have h1 : m₁⁻¹ * m₂ ∈ ZM := QuotientGroup.leftRel_apply.mp h
                        change (g * m₁.1 * g⁻¹)⁻¹ * (g * m₂.1 * g⁻¹) ∈ Z
                        have : (g * m₁.1 * g⁻¹)⁻¹ * (g * m₂.1 * g⁻¹) = g * (m₁.1⁻¹ * m₂.1) * g⁻¹ := by group
                        rw [this]
                        exact hZ_norm.conj_mem _ h1 g)
                    invFun := Quotient.lift
                      (fun m : M => (conjM' g m : M ⧸ ZM))
                      (fun m₁ m₂ h => by
                        rw [QuotientGroup.eq]
                        have h1 : m₁⁻¹ * m₂ ∈ ZM := QuotientGroup.leftRel_apply.mp h
                        change (g⁻¹ * m₁.1 * g)⁻¹ * (g⁻¹ * m₂.1 * g) ∈ Z
                        have : (g⁻¹ * m₁.1 * g)⁻¹ * (g⁻¹ * m₂.1 * g) = g⁻¹ * (m₁.1⁻¹ * m₂.1) * g := by group
                        rw [this]
                        exact hZ_norm.conj_mem' _ h1 g)
                    left_inv := fun q => by
                      induction q using QuotientGroup.induction_on with
                      | H m =>
                        apply congrArg (QuotientGroup.mk' ZM)
                        apply Subtype.ext; dsimp [conjM, conjM']; group
                    right_inv := fun q => by
                      induction q using QuotientGroup.induction_on with
                      | H m =>
                        apply congrArg (QuotientGroup.mk' ZM)
                        apply Subtype.ext; dsimp [conjM, conjM']; group }
                map_one' := by
                  ext q
                  induction q using QuotientGroup.induction_on with
                  | H m => apply congrArg (QuotientGroup.mk' ZM); apply Subtype.ext; dsimp [conjM]; group
                map_mul' := fun g₁ g₂ => by
                  ext q
                  induction q using QuotientGroup.induction_on with
                  | H m => apply congrArg (QuotientGroup.mk' ZM); apply Subtype.ext; dsimp [conjM]; group }
            let C : Subgroup G := act.ker
            have ⟨hCfi, hCidx⟩ := finiteIndex_and_index_le_of_hom act
            have : C.FiniteIndex := hCfi
            have hCidx_le : C.index ≤ (d1 ^ 2).factorial := by
              calc C.index ≤ Nat.card (Equiv.Perm (M ⧸ ZM)) := hCidx
                _ = (Nat.card (M ⧸ ZM)).factorial := by
                  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
                _ ≤ (d1 ^ 2).factorial := Nat.factorial_le hcard_MZ
            let : CommGroup (M ⧸ ZM) :=
              { mul_comm := fun q₁ q₂ => by
                  induction q₁ using QuotientGroup.induction_on with
                  | H m₁ =>
                    induction q₂ using QuotientGroup.induction_on with
                    | H m₂ =>
                      change ((m₁ * m₂ : M) : M ⧸ ZM) = ((m₂ * m₁ : M) : M ⧸ ZM)
                      rw [QuotientGroup.eq]
                      have hc := hMcomm m₁.1 m₁.2 m₂.1 m₂.2
                      have hconj := hZ_norm.conj_mem' _ hc (m₁.1 * m₂.1)
                      have hinv := Z.inv_mem hconj
                      change (m₁.1 * m₂.1)⁻¹ * (m₂.1 * m₁.1) ∈ Z
                      convert hinv using 1
                      group }
            have hC_scal : ∀ (g : C) (m : M), ∃ u : Kˣ,
                (ρ (g.1 * m.1 * g.1⁻¹ * m.1⁻¹)).toLinearMap = (u : K) • LinearMap.id := by
              intro g m
              have hg : act g.1 (m : M ⧸ ZM) = (m : M ⧸ ZM) := by
                have := g.2
                change act g.1 = 1 at this
                rw [this]; rfl
              change (conjM g.1 m : M ⧸ ZM) = (m : M ⧸ ZM) at hg
              rw [QuotientGroup.eq] at hg
              have hinZ : g.1 * m.1 * g.1⁻¹ * m.1⁻¹ ∈ Z := by
                have hconj := hZ_norm.conj_mem _ hg (g.1 * m.1 * g.1⁻¹)
                have hinv := Z.inv_mem hconj
                convert hinv using 1; dsimp [conjM]; group
              rcases hinZ with ⟨c, hc⟩
              have hc0 : c ≠ 0 := by
                intro h0
                obtain ⟨v, hv⟩ := exists_ne (0 : V)
                have : ρ (g.1 * m.1 * g.1⁻¹ * m.1⁻¹) v = 0 := by
                  change (ρ _).toLinearMap v = 0; rw [hc, h0]; simp
                exact hv ((ρ _).injective (by rw [this, map_zero]))
              exact ⟨Units.mk0 c hc0, hc⟩
            choose μ hμ using hC_scal
            have hμ_mul_m : ∀ (g : C) (m₁ m₂ : M), μ g (m₁ * m₂) = μ g m₁ * μ g m₂ := by
              intro g m₁ m₂
              apply Units.ext
              obtain ⟨v, hv⟩ := exists_ne (0 : V)
              let c1 := g.1 * m₁.1 * g.1⁻¹ * m₁.1⁻¹
              let c2 := g.1 * m₂.1 * g.1⁻¹ * m₂.1⁻¹
              have h1 : g.1 * (m₁.1 * m₂.1) * g.1⁻¹ * (m₁.1 * m₂.1)⁻¹ = c1 * (m₁.1 * c2 * m₁.1⁻¹) := by
                dsimp [c1, c2]; group
              have h2 : ρ (g.1 * (m₁.1 * m₂.1) * g.1⁻¹ * (m₁.1 * m₂.1)⁻¹) v =
                  ((μ g m₁ : K) * (μ g m₂ : K)) • v := by
                rw [h1, map_mul]
                change (ρ c1).toLinearMap (ρ (m₁.1 * c2 * m₁.1⁻¹) v) = _
                have hinner : ρ (m₁.1 * c2 * m₁.1⁻¹) v = ρ m₁.1 ((ρ c2).toLinearMap (ρ m₁.1⁻¹ v)) := by
                  rw [map_mul, map_mul]; rfl
                rw [hinner, hμ g m₂, hμ g m₁]
                simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, mul_smul]
                have : ρ m₁.1 (ρ m₁.1⁻¹ v) = v := by
                  change (ρ m₁.1 * ρ m₁.1⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
                rw [this, smul_smul, mul_comm, mul_smul]
              have h3 : ρ (g.1 * (m₁.1 * m₂.1) * g.1⁻¹ * (m₁.1 * m₂.1)⁻¹) v = (μ g (m₁ * m₂) : K) • v := by
                change (ρ (g.1 * (m₁ * m₂).1 * g.1⁻¹ * (m₁ * m₂).1⁻¹)).toLinearMap v = _
                rw [hμ g (m₁ * m₂)]; rfl
              have h4 : ((μ g (m₁ * m₂) : K) - (μ g m₁ : K) * (μ g m₂ : K)) • v = 0 := by
                rw [sub_smul, ← h3, ← h2, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hv)
            have hμ_ker : ∀ (g : C) (m : M), m ∈ ZM → μ g m = 1 := by
              intro g m hmZ
              apply Units.ext
              obtain ⟨v, hv⟩ := exists_ne (0 : V)
              rcases hmZ with ⟨c, hc⟩
              change (ρ m.1).toLinearMap = c • LinearMap.id at hc
              have h1 : ρ (g.1 * m.1 * g.1⁻¹ * m.1⁻¹) v = v := by
                rw [map_mul, map_mul, map_mul]
                change ρ g.1 ((ρ m.1).toLinearMap (ρ g.1⁻¹ (ρ m.1⁻¹ v))) = v
                rw [hc]
                simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
                have hgg : ρ g.1 (ρ g.1⁻¹ (ρ m.1⁻¹ v)) = ρ m.1⁻¹ v := by
                  change (ρ g.1 * ρ g.1⁻¹) _ = _; rw [← map_mul, mul_inv_cancel, map_one]; rfl
                rw [hgg]
                have hcm : c • ρ m.1⁻¹ v = (ρ m.1).toLinearMap (ρ m.1⁻¹ v) := by rw [hc]; rfl
                rw [hcm]
                change (ρ m.1 * ρ m.1⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
              have h2 : ρ (g.1 * m.1 * g.1⁻¹ * m.1⁻¹) v = (μ g m : K) • v := by
                change (ρ _).toLinearMap v = _; rw [hμ g m]; rfl
              have h3 : ((μ g m : K) - 1) • v = 0 := by
                rw [sub_smul, one_smul, ← h2, h1, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hv)
            have hμ_mul_g : ∀ (g₁ g₂ : C) (m : M), μ (g₁ * g₂) m = μ g₁ m * μ g₂ m := by
              intro g₁ g₂ m
              apply Units.ext
              obtain ⟨v, hv⟩ := exists_ne (0 : V)
              let c1 := g₁.1 * m.1 * g₁.1⁻¹ * m.1⁻¹
              let c2 := g₂.1 * m.1 * g₂.1⁻¹ * m.1⁻¹
              have h1 : (g₁.1 * g₂.1) * m.1 * (g₁.1 * g₂.1)⁻¹ * m.1⁻¹ =
                  (g₁.1 * c2 * g₁.1⁻¹) * c1 := by dsimp [c1, c2]; group
              have h2 : ρ ((g₁.1 * g₂.1) * m.1 * (g₁.1 * g₂.1)⁻¹ * m.1⁻¹) v =
                  ((μ g₁ m : K) * (μ g₂ m : K)) • v := by
                rw [h1, map_mul]
                change ρ (g₁.1 * c2 * g₁.1⁻¹) ((ρ c1).toLinearMap v) = _
                rw [map_mul, map_mul]
                change ρ g₁.1 ((ρ c2).toLinearMap (ρ g₁.1⁻¹ ((ρ c1).toLinearMap v))) = _
                rw [hμ g₁ m, hμ g₂ m]
                simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul]
                have : ρ g₁.1 (ρ g₁.1⁻¹ v) = v := by
                  change (ρ g₁.1 * ρ g₁.1⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
                rw [this]
              have h3 : ρ ((g₁.1 * g₂.1) * m.1 * (g₁.1 * g₂.1)⁻¹ * m.1⁻¹) v = (μ (g₁ * g₂) m : K) • v := by
                change (ρ ((g₁ * g₂).1 * m.1 * (g₁ * g₂).1⁻¹ * m.1⁻¹)).toLinearMap v = _
                rw [hμ (g₁ * g₂) m]; rfl
              have h4 : ((μ (g₁ * g₂) m : K) - (μ g₁ m : K) * (μ g₂ m : K)) • v = 0 := by
                rw [sub_smul, ← h3, ← h2, sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hv)
            let ψ : C →* ((M ⧸ ZM) →* Kˣ) :=
              { toFun := fun g => QuotientGroup.lift ZM
                  { toFun := fun m => μ g m
                    map_one' := hμ_ker g 1 ZM.one_mem
                    map_mul' := fun m₁ m₂ => hμ_mul_m g m₁ m₂ }
                  (fun m hm => hμ_ker g m hm)
                map_one' := by
                  apply MonoidHom.ext
                  intro q
                  induction q using QuotientGroup.induction_on with
                  | H m =>
                    change μ 1 m = 1
                    have h := hμ_mul_g 1 1 m
                    rw [one_mul] at h
                    exact mul_left_cancel (a := μ 1 m) (by simpa using h.symm)
                map_mul' := fun g₁ g₂ => by
                  apply MonoidHom.ext
                  intro q
                  induction q using QuotientGroup.induction_on with
                  | H m => exact hμ_mul_g g₁ g₂ m }
            have ⟨hCharFin, hCharCard⟩ := card_hom_units_le (A := M ⧸ ZM) (K := K)
            have : Finite ((M ⧸ ZM) →* Kˣ) := hCharFin
            have ⟨hD0fi, hD0idx⟩ := finiteIndex_and_index_le_of_hom ψ
            have : ψ.ker.FiniteIndex := hD0fi
            let D : Subgroup G := ψ.ker.map C.subtype
            have ⟨hDfi, hDidx_eq⟩ := map_subtype_finiteIndex_and_index C ψ.ker
            have : D.FiniteIndex := hDfi
            have hDidx_le : D.index ≤ d1 ^ 2 * (d1 ^ 2).factorial := by
              rw [hDidx_eq]
              calc C.index * ψ.ker.index
                  ≤ (d1 ^ 2).factorial * Nat.card ((M ⧸ ZM) →* Kˣ) := Nat.mul_le_mul hCidx_le hD0idx
                _ ≤ (d1 ^ 2).factorial * Nat.card (M ⧸ ZM) := Nat.mul_le_mul_left _ hCharCard
                _ ≤ (d1 ^ 2).factorial * d1 ^ 2 := Nat.mul_le_mul_left _ hcard_MZ
                _ = d1 ^ 2 * (d1 ^ 2).factorial := Nat.mul_comm _ _
            have hD_comm : ∀ g ∈ D, ∀ m : M, ρ g * ρ m.1 = ρ m.1 * ρ g := by
              intro g hg m
              rcases hg with ⟨⟨g, hgC⟩, hgker, rfl⟩
              have hμ1 : μ ⟨g, hgC⟩ m = 1 := DFunLike.congr_fun hgker (m : M ⧸ ZM)
              ext v
              have h1 : g * m.1 = (g * m.1 * g⁻¹ * m.1⁻¹) * (m.1 * g) := by group
              have hmul : ρ g * ρ m.1 = ρ (g * m.1 * g⁻¹ * m.1⁻¹) * (ρ m.1 * ρ g) := by
                calc ρ g * ρ m.1 = ρ (g * m.1) := (map_mul ρ _ _).symm
                  _ = ρ ((g * m.1 * g⁻¹ * m.1⁻¹) * (m.1 * g)) := congrArg ρ h1
                  _ = ρ (g * m.1 * g⁻¹ * m.1⁻¹) * (ρ m.1 * ρ g) := by
                    rw [map_mul ρ (g * m.1 * g⁻¹ * m.1⁻¹) (m.1 * g), map_mul ρ m.1 g]
              change (ρ g * ρ m.1) v = (ρ m.1 * ρ g) v
              rw [hmul]
              change (ρ (g * m.1 * g⁻¹ * m.1⁻¹)).toLinearMap ((ρ m.1 * ρ g) v) = _
              rw [hμ ⟨g, hgC⟩ m, hμ1, Units.val_one, one_smul]; rfl
            let U : Submodule K (W →ₗ[K] V) :=
              { carrier := {f : W →ₗ[K] V | ∀ n : M, ∀ w : W, f (restrictRep ρM W hW n w) = ρM n (f w)}, add_mem' := fun {f₁ f₂} h₁ h₂ n w => by
                  simp only [LinearMap.add_apply, map_add]
                  rw [h₁, h₂]
                zero_mem' := fun _ _ => by simp
                smul_mem' := fun c {f} hf n w => by
                  simp only [LinearMap.smul_apply, map_smul]
                  rw [hf] }
            let bU : Module.Basis (Fin k) K U :=
              Module.Basis.mk
                (v := fun i => ⟨e i, he_eq i⟩)
                (by
                  rw [Fintype.linearIndependent_iff]
                  intro c hc i
                  have hsum : ∑ j : Fin k, c j • e j = 0 := by
                    ext w
                    have := congrArg (fun x : U => x.1 w) hc
                    simpa [Finset.sum_apply] using this
                  rcases he_basis 0 (fun _ _ => by simp) with ⟨c0, _, huniq⟩
                  have hc0 : c = c0 := huniq c hsum.symm
                  have hz0 : (0 : Fin k → K) = c0 := huniq 0 (by simp)
                  exact congrFun (hc0.trans hz0.symm) i)
                (by
                  intro ⟨f, hf⟩ _
                  rcases he_basis f hf with ⟨c, hc, _⟩
                  rw [Submodule.mem_span_range_iff_exists_fun]
                  refine ⟨c, ?_⟩
                  apply Subtype.ext
                  simp only [Submodule.coe_sum, SetLike.val_smul]
                  exact hc.symm)
            have hU_dim : Module.finrank K U = k := by
              rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
            have : FiniteDimensional K U := Module.Finite.of_basis bU
            have : Nontrivial U := by
              rw [← Module.finrank_pos_iff (R := K)]
              rw [hU_dim]; exact hkpos
            let σ : D →* (U ≃ₗ[K] U) :=
              { toFun := fun g =>
                  { toFun := fun f => ⟨(ρ g.1).toLinearMap.comp f.1, fun m w => by
                      change ρ g.1 (f.1 (restrictRep ρM W hW m w)) = ρ m.1 (ρ g.1 (f.1 w))
                      rw [f.2 m w]
                      exact DFunLike.congr_fun (hD_comm g.1 g.2 m) (f.1 w)⟩
                    invFun := fun f => ⟨(ρ g.1⁻¹).toLinearMap.comp f.1, fun m w => by
                      change ρ g.1⁻¹ (f.1 (restrictRep ρM W hW m w)) = ρ m.1 (ρ g.1⁻¹ (f.1 w))
                      rw [f.2 m w]
                      exact DFunLike.congr_fun (hD_comm g.1⁻¹ (D.inv_mem g.2) m) (f.1 w)⟩
                    map_add' := fun f₁ f₂ => by apply Subtype.ext; ext w; exact map_add (ρ g.1) _ _
                    map_smul' := fun c f => by apply Subtype.ext; ext w; exact map_smul (ρ g.1) c _
                    left_inv := fun f => by
                      apply Subtype.ext; ext w
                      change (ρ g.1⁻¹ * ρ g.1) (f.1 w) = f.1 w
                      rw [← map_mul, inv_mul_cancel, map_one]; rfl
                    right_inv := fun f => by
                      apply Subtype.ext; ext w
                      change (ρ g.1 * ρ g.1⁻¹) (f.1 w) = f.1 w
                      rw [← map_mul, mul_inv_cancel, map_one]; rfl }
                map_one' := by
                  ext f w; change ρ 1 (f.1 w) = f.1 w; rw [map_one]; rfl
                map_mul' := fun g₁ g₂ => by
                  ext f w; change ρ (g₁.1 * g₂.1) (f.1 w) = ρ g₁.1 (ρ g₂.1 (f.1 w)); rw [map_mul]; rfl }
            have hk_lt : k < d := by
              rw [← hd, hdim_W]
              nlinarith
            obtain ⟨HD, hHDfi, hHDidx, LU, hLUdim, hLUinv⟩ :=
              ih k hk_lt K U D inferInstance hU_dim σ
            have : HD.FiniteIndex := hHDfi
            let H : Subgroup G := HD.map D.subtype
            have ⟨hHfi, hHidx_eq⟩ := map_subtype_finiteIndex_and_index D HD
            have hLU_ne : LU ≠ ⊥ := by
              intro hbot; rw [hbot, finrank_bot] at hLUdim; omega
            obtain ⟨f0, hf0LU, hf0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLU_ne
            have hf0_ne_zero : f0.1 ≠ 0 := fun h => hf0ne (Subtype.ext h)
            have hf0_inj : Function.Injective f0.1 := by
              have hker_inv : IsInv (restrictRep ρM W hW) (LinearMap.ker f0.1) := by
                intro m w hw
                rw [LinearMap.mem_ker] at hw ⊢
                rw [f0.2 m w, hw, map_zero]
              have hker_ne_top : LinearMap.ker f0.1 ≠ ⊤ := by
                intro htop
                apply hf0_ne_zero
                ext w
                have : w ∈ LinearMap.ker f0.1 := htop ▸ Submodule.mem_top
                exact this
              exact LinearMap.ker_eq_bot.mp ((hSW _ hker_inv).resolve_right hker_ne_top)
            have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
            obtain ⟨w0, hw0⟩ := exists_ne (0 : W)
            let v0 : V := f0.1 w0
            have hv0_ne : v0 ≠ 0 := fun h => hw0 (hf0_inj (by dsimp [v0] at h; rw [h, map_zero]))
            refine ⟨H, hHfi, ?_, K ∙ v0, finrank_span_singleton hv0_ne, ?_⟩
            · rw [hHidx_eq, ← hd, hdim_W, mul_comm k d1]
              calc D.index * HD.index
                  ≤ (d1 ^ 2 * (d1 ^ 2).factorial) * (k ^ 2 * (k ^ 2).factorial) :=
                    Nat.mul_le_mul hDidx_le hHDidx
                _ ≤ (d1 * k) ^ 2 * ((d1 * k) ^ 2).factorial := bound_tensor hd1_ge2 hkpos
            · intro g hg x hx
              rcases hg with ⟨gD, hgD, rfl⟩
              rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
              have hmem : σ gD f0 ∈ LU := hLUinv gD hgD f0 hf0LU
              have hLU_span : K ∙ f0 = LU := by
                have hle : K ∙ f0 ≤ LU := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf0LU)
                have hdim_eq : Module.finrank K (K ∙ f0) = Module.finrank K LU := by
                  rw [finrank_span_singleton hf0ne, hLUdim]
                exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq
              rw [← hLU_span, Submodule.mem_span_singleton] at hmem
              rcases hmem with ⟨c, hc⟩
              have hgv0 : ρ gD.1 v0 = c • v0 := by
                have := congrArg (fun f : U => f.1 w0) hc
                exact this.symm
              change ρ gD.1 (a • v0) ∈ K ∙ v0
              rw [map_smul, hgv0, smul_smul]
              exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩
          · let I0 := isoComp (ρ.comp R.subtype) WR hWR
            have : Nontrivial I0 := by
              rw [Submodule.nontrivial_iff_ne_bot]
              intro hbot
              exact hWRne (le_bot_iff.mp (hbot ▸ le_isoComp_self _ WR hWR))
            have hm_pos : 1 ≤ Module.finrank K I0 := Module.finrank_pos
            have hm_lt : Module.finrank K I0 < d := by rw [← hd, hdim_eq]; nlinarith
            have : G1.FiniteIndex := hG1fi
            obtain ⟨H1, hH1fi, hH1idx, L1, hL1dim, hL1inv⟩ :=
              ih (Module.finrank K I0) hm_lt K I0 G1 inferInstance rfl (restrictRep (ρ.comp G1.subtype) I0 hG1inv)
            have : H1.FiniteIndex := hH1fi
            let H := H1.map G1.subtype
            have ⟨hHfi, hHidx_eq⟩ := map_subtype_finiteIndex_and_index G1 H1
            refine ⟨H, hHfi, ?_, L1.map I0.subtype, ?_, ?_⟩
            · rw [hHidx_eq, hG1idx, ← hd, hdim_eq]
              calc r * H1.index
                  ≤ r * (Module.finrank K I0 ^ 2 * (Module.finrank K I0 ^ 2).factorial) :=
                    Nat.mul_le_mul_left r hH1idx
                _ ≤ (r * Module.finrank K I0) ^ 2 * ((r * Module.finrank K I0) ^ 2).factorial :=
                    bound_imprimitive (by omega)
            · rw [Submodule.finrank_map_subtype_eq, hL1dim]
            · intro g hg v hv
              rcases hg with ⟨g1, hg1, rfl⟩
              rcases hv with ⟨x, hx, rfl⟩
              exact ⟨(restrictRep (ρ.comp G1.subtype) I0 hG1inv) g1 x, hL1inv g1 hg1 x hx, rfl⟩
        · let I0 := isoComp (ρ.comp M.subtype) W hW
          have : Nontrivial I0 := by
            rw [Submodule.nontrivial_iff_ne_bot]
            intro hbot
            exact hWne (le_bot_iff.mp (hbot ▸ le_isoComp_self _ W hW))
          have hm_pos : 1 ≤ Module.finrank K I0 := Module.finrank_pos
          have hm_lt : Module.finrank K I0 < d := by rw [← hd, hdim_eq]; nlinarith
          have : G1.FiniteIndex := hG1fi
          obtain ⟨H1, hH1fi, hH1idx, L1, hL1dim, hL1inv⟩ :=
            ih (Module.finrank K I0) hm_lt K I0 G1 inferInstance rfl (restrictRep (ρ.comp G1.subtype) I0 hG1inv)
          have : H1.FiniteIndex := hH1fi
          let H := H1.map G1.subtype
          have ⟨hHfi, hHidx_eq⟩ := map_subtype_finiteIndex_and_index G1 H1
          refine ⟨H, hHfi, ?_, L1.map I0.subtype, ?_, ?_⟩
          · rw [hHidx_eq, hG1idx, ← hd, hdim_eq]
            calc r * H1.index
                ≤ r * (Module.finrank K I0 ^ 2 * (Module.finrank K I0 ^ 2).factorial) :=
                  Nat.mul_le_mul_left r hH1idx
              _ ≤ (r * Module.finrank K I0) ^ 2 * ((r * Module.finrank K I0) ^ 2).factorial :=
                  bound_imprimitive (by omega)
          · rw [Submodule.finrank_map_subtype_eq, hL1dim]
          · intro g hg v hv
            rcases hg with ⟨g1, hg1, rfl⟩
            rcases hv with ⟨x, hx, rfl⟩
            exact ⟨(restrictRep (ρ.comp G1.subtype) I0 hG1inv) g1 x, hL1inv g1 hg1 x hx, rfl⟩
    · unfold IsSimpleRep at hS
      push Not at hS
      obtain ⟨W, hW, hWne, hWtop⟩ := hS
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
      have hWlt : Module.finrank K W < d := by
        rw [← hd]
        exact Submodule.finrank_lt hWtop
      obtain ⟨H, hHfi, hHidx, LW, hLWdim, hLWinv⟩ :=
        ih (Module.finrank K W) hWlt K W G hsol rfl (restrictRep ρ W hW)
      refine ⟨H, hHfi, hHidx.trans (bound_mono hWlt.le), LW.map W.subtype, ?_, ?_⟩
      · rw [Submodule.finrank_map_subtype_eq, hLWdim]
      · intro g hg v hv
        rcases hv with ⟨w, hw, rfl⟩
        exact ⟨restrictRep ρ W hW g w, hLWinv g hg w hw, rfl⟩

end SolvableInvariantLineProof

theorem Conjectures.CenterManuscripts.SolvableInvariantLine : (by
  classical
  exact ∀ (n : ℕ) (K V G : Type) [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V] [Group G], IsSolvable G → Module.finrank K V ≤ n → ∀ ρ : G →* (V ≃ₗ[K] V), ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ n^2 * Nat.factorial (n^2) ∧ ∃ L : Submodule K V, Module.finrank K L = 1 ∧ ∀ g ∈ H, ∀ v ∈ L, ρ g v ∈ L) := by
  classical
  intro n K V G _ _ _ _ _ _ _ hsol hle ρ
  obtain ⟨H, hHfi, hHidx, L, hLdim, hLinv⟩ :=
    SolvableInvariantLineProof.main_induction (Module.finrank K V) K V G hsol rfl ρ
  exact ⟨H, hHfi, hHidx.trans (SolvableInvariantLineProof.bound_mono hle), L, hLdim, hLinv⟩

