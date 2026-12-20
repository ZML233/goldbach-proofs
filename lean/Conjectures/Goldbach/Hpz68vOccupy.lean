import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
private lemma mod_map_inj {p q a s j j' : ℕ}
    (hsq : s ≤ q) (hcop : Nat.Coprime p q)
    (hj : j < s) (hj' : j' < s)
    (hmod : (a + p*j) % q = (a + p*j') % q) : j = j' := by
  have hmodEq : a + p*j ≡ a + p*j' [MOD q] := hmod
  have hpmod : p*j ≡ p*j' [MOD q] :=
    (Nat.ModEq.add_iff_left (Nat.ModEq.refl (n := q) a)).mp hmodEq
  have hjq : j < q := lt_of_lt_of_le hj hsq
  have hj'q : j' < q := lt_of_lt_of_le hj' hsq
  rcases le_total j j' with hle | hle
  · have hdiv : q ∣ p * (j' - j) := by
      have hd := hpmod.dvd'
      have heq : (p * j') - (p * j) = p * (j' - j) :=
        (Nat.mul_sub_left_distrib p j' j).symm
      rwa [heq] at hd
    have hdiv' : q ∣ j' - j :=
      Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdiv
    have hlt : j' - j < q := by omega
    have hzero := Nat.eq_zero_of_dvd_of_lt hdiv' hlt
    omega
  · have hdiv : q ∣ p * (j - j') := by
      have hd := hpmod.symm.dvd'
      have heq : (p * j) - (p * j') = p * (j - j') :=
        (Nat.mul_sub_left_distrib p j j').symm
      rwa [heq] at hd
    have hdiv' : q ∣ j - j' :=
      Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdiv
    have hlt : j - j' < q := by omega
    have hzero := Nat.eq_zero_of_dvd_of_lt hdiv' hlt
    omega

private lemma card_allowed (p a s q : ℕ) (t : Finset ℕ)
    (hq : 0 < q) (hsq : s ≤ q) (hcop : Nat.Coprime p q)
    (ht : t ⊆ Finset.range s) :
    ((Finset.univ : Finset (Fin q)).filter
      (fun v => ∀ j ∈ t, (a + p*j) % q ≠ v.val)).card = q - t.card := by
  classical
  let f : ℕ → Fin q := fun j => ⟨(a + p*j) % q, Nat.mod_lt _ hq⟩
  have hfinj : Set.InjOn f ↑t := by
    intro j hj j' hj' hfj
    have hval : (a + p*j) % q = (a + p*j') % q := by
      have := congrArg Fin.val hfj
      simpa [f] using this
    have hjlt : j < s := Finset.mem_range.mp (ht hj)
    have hj'lt : j' < s := Finset.mem_range.mp (ht hj')
    exact mod_map_inj hsq hcop hjlt hj'lt hval
  let allowed : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter
      (fun v => ∀ j ∈ t, (a + p*j) % q ≠ v.val)
  change allowed.card = q - t.card
  have hallowed_eq : allowed = (Finset.univ : Finset (Fin q)) \ (t.image f) := by
    apply Finset.ext
    intro v
    simp only [allowed, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · intro h hmem
      rcases hmem with ⟨j, hj, hfj⟩
      have hv : (a + p*j) % q = v.val := by
        have := congrArg Fin.val hfj
        simpa [f] using this
      exact h j hj hv
    · intro h j hj hv
      apply h
      refine ⟨j, hj, ?_⟩
      exact Fin.ext (by simpa [f] using hv)
  rw [hallowed_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hcu : (Finset.univ : Finset (Fin q)).card = q := by simp
  rw [hcu, Finset.card_image_of_injOn hfinj]

theorem Conjectures.Goldbach.Hpz68vOccupy : (by
  classical
  exact
    ∀ (n p a s : ℕ) (q : Fin n → ℕ), a < p →
      (∀ i, 0 < q i ∧ s ≤ q i ∧ Nat.Coprime p (q i)) →
      let Ω := (Finset.univ : Finset (Fin p × (∀ i, Fin (q i))))
      let H := Ω.filter (fun u => ∀ j ∈ Finset.range s,
        (a + p*j) % p = u.1.val ∨ ∃ i, (a+p*j) % (q i) = (u.2 i).val)
      (H.card : ℤ) = (∏ i, (q i : ℤ)) + ((p : ℤ)-1) *
        ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
          ∏ i, ((q i : ℤ)-(j : ℤ))) := by
  classical
  intro n p a s q ha hq
  dsimp only
  let H : Finset (Fin p × (∀ i, Fin (q i))) :=
    (Finset.univ : Finset (Fin p × (∀ i, Fin (q i)))).filter
      (fun u => ∀ j ∈ Finset.range s,
        (a + p*j) % p = u.1.val ∨ ∃ i, (a + p*j) % (q i) = (u.2 i).val)
  change (H.card : ℤ) = (∏ i, (q i : ℤ)) + ((p : ℤ) - 1) *
    ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
      ∏ i, ((q i : ℤ) - (j : ℤ))
  let U2 : Finset (∀ i, Fin (q i)) := Finset.univ
  let miss : ℕ → Finset (∀ i, Fin (q i)) := fun j =>
    U2.filter (fun u => ∀ i, (a + p*j) % (q i) ≠ (u i).val)
  let cover : Finset (∀ i, Fin (q i)) :=
    (Finset.range s).inf fun j => (miss j)ᶜ
  let goodA : Finset (Fin p) := Finset.univ.filter (fun v : Fin p => v.val = a)
  let goodB : Finset (Fin p) := Finset.univ.filter (fun v : Fin p => v.val ≠ a)
  let A : Finset (Fin p × (∀ i, Fin (q i))) := goodA ×ˢ U2
  let B : Finset (Fin p × (∀ i, Fin (q i))) := goodB ×ˢ cover
  have hmodp : ∀ j : ℕ, (a + p*j) % p = a := by
    intro j
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hmem_miss : ∀ j u, u ∈ miss j ↔
      ∀ i, (a + p*j) % (q i) ≠ (u i).val := by
    intro j u
    dsimp only [miss, U2]
    rw [Finset.mem_filter]
    simp
  have hcover_mem : ∀ u, u ∈ cover ↔
      ∀ j ∈ Finset.range s, ∃ i, (a + p*j) % (q i) = (u i).val := by
    intro u
    dsimp only [cover]
    rw [Finset.mem_inf]
    constructor
    · intro h j hj
      have hnot : ¬ (u ∈ miss j) := by
        have hu := h j hj
        rwa [Finset.mem_compl] at hu
      rw [hmem_miss j u] at hnot
      by_contra hnone
      apply hnot
      intro i
      by_contra heq
      exact hnone ⟨i, heq⟩
    · intro h j hj
      rw [Finset.mem_compl]
      intro hmem
      rw [hmem_miss j u] at hmem
      rcases h j hj with ⟨i, hi⟩
      exact hmem i hi
  have hH_mem : ∀ u, u ∈ H ↔
      ∀ j ∈ Finset.range s,
        (a + p*j) % p = u.1.val ∨ ∃ i, (a + p*j) % (q i) = (u.2 i).val := by
    intro u
    dsimp only [H]
    rw [Finset.mem_filter]
    simp
  have hH_mem' : ∀ u, u ∈ H ↔ (u.1.val = a ∨ u.2 ∈ cover) := by
    intro u
    rw [hH_mem]
    constructor
    · intro h
      by_cases hva : u.1.val = a
      · exact Or.inl hva
      · right
        rw [hcover_mem u.2]
        intro j hj
        have hcond := h j hj
        rw [hmodp j] at hcond
        rcases hcond with h1 | h2
        · exact absurd h1.symm hva
        · exact h2
    · intro h j hj
      rw [hmodp j]
      rcases h with hva | hcov
      · exact Or.inl hva.symm
      · exact Or.inr ((hcover_mem u.2).mp hcov j hj)
  have hA_mem : ∀ u, u ∈ A ↔ u.1.val = a := by
    intro u
    dsimp only [A, goodA, U2]
    rw [Finset.mem_product, Finset.mem_filter]
    simp
  have hB_mem : ∀ u, u ∈ B ↔ (u.1.val ≠ a ∧ u.2 ∈ cover) := by
    intro u
    dsimp only [B, goodB]
    rw [Finset.mem_product, Finset.mem_filter]
    simp
  have hA_eq : H.filter (fun u => u.1.val = a) = A := by
    apply Finset.ext
    intro u
    rw [Finset.mem_filter, hA_mem u, hH_mem' u]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨Or.inl h, h⟩
  have hB_eq : H.filter (fun u => u.1.val ≠ a) = B := by
    apply Finset.ext
    intro u
    rw [Finset.mem_filter, hB_mem u, hH_mem' u]
    constructor
    · intro h
      rcases h with ⟨hh, hne⟩
      rcases hh with hva | hcov
      · exact absurd hva hne
      · exact ⟨hne, hcov⟩
    · intro h
      exact ⟨Or.inr h.2, h.1⟩
  have hgoodA_card : goodA.card = 1 := by
    have hset : goodA = {⟨a, ha⟩} := by
      apply Finset.ext
      intro v
      simp only [goodA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hv
        exact Fin.ext hv
      · intro hv
        rw [hv]
    rw [hset, Finset.card_singleton]
  have hU2_card : U2.card = ∏ i, (q i) := by
    dsimp only [U2]
    rw [Finset.card_univ, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i hi
    exact Fintype.card_fin (q i)
  have hA_card : A.card = ∏ i, (q i) := by
    dsimp only [A]
    rw [Finset.card_product, hgoodA_card, hU2_card]
    simp
  have hA_cast : (A.card : ℤ) = ∏ i, (q i : ℤ) := by
    rw [hA_card, Nat.cast_prod]
  have hgoodB_card : goodB.card = p - 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p))) (p := fun v : Fin p => v.val = a)
    have h1 : (Finset.univ : Finset (Fin p)).filter (fun v : Fin p => v.val = a) = goodA := rfl
    have h2 : (Finset.univ : Finset (Fin p)).filter (fun v : Fin p => ¬ v.val = a) = goodB := rfl
    rw [h1, h2, hgoodA_card] at h
    have hp : (Finset.univ : Finset (Fin p)).card = p := by simp
    rw [hp] at h
    omega
  have hB_card : (B.card : ℤ) = ((p : ℤ) - 1) * (cover.card : ℤ) := by
    have hp1 : 1 ≤ p := by omega
    dsimp only [B]
    rw [Finset.card_product, hgoodB_card, Nat.cast_mul, Nat.cast_sub hp1]
    simp
  have hHcard : H.card = A.card + B.card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := H) (p := fun u : Fin p × (∀ i, Fin (q i)) => u.1.val = a)]
    rw [hA_eq, hB_eq]
  have hInf_card : ∀ t ⊆ Finset.range s,
      ((t.inf miss).card : ℤ) = ∏ i, ((q i : ℤ) - (t.card : ℤ)) := by
    intro t ht
    let allowed : (i : Fin n) → Finset (Fin (q i)) := fun i =>
      (Finset.univ : Finset (Fin (q i))).filter
        (fun v => ∀ j ∈ t, (a + p*j) % (q i) ≠ v.val)
    have hinf_eq : t.inf miss = Fintype.piFinset allowed := by
      apply Finset.ext
      intro u
      rw [Finset.mem_inf, Fintype.mem_piFinset]
      simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i j hj
        have hmem := h j hj
        rw [hmem_miss j u] at hmem
        exact hmem i
      · intro h j hj
        rw [hmem_miss j u]
        intro i
        exact h i j hj
    rw [hinf_eq, Fintype.card_piFinset, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hci : (allowed i).card = q i - t.card := by
      dsimp only [allowed]
      exact card_allowed p a s (q i) t (hq i).1 (hq i).2.1 (hq i).2.2 ht
    have htcard : t.card ≤ s := by
      have := Finset.card_le_card ht
      simpa using this
    have hle : t.card ≤ q i := le_trans htcard (hq i).2.1
    rw [hci, Nat.cast_sub hle]
  have hcover_card : (cover.card : ℤ) =
      ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
        ∏ i, ((q i : ℤ) - (j : ℤ)) := by
    have hIE : (cover.card : ℤ) =
        ∑ t ∈ (Finset.range s).powerset,
          (-1 : ℤ)^t.card * ((t.inf miss).card : ℤ) := by
      dsimp only [cover]
      exact Finset.inclusion_exclusion_card_inf_compl (Finset.range s) miss
    rw [hIE, Finset.sum_powerset]
    simp only [Finset.card_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hconst : ∀ t ∈ Finset.powersetCard j (Finset.range s),
        (-1 : ℤ)^t.card * ((t.inf miss).card : ℤ)
          = (-1 : ℤ)^j * ∏ i, ((q i : ℤ) - (j : ℤ)) := by
      intro t htpc
      rw [Finset.mem_powersetCard] at htpc
      rcases htpc with ⟨htsub, htcard⟩
      rw [htcard, hInf_card t htsub, htcard]
    rw [Finset.sum_congr rfl hconst]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hHcard, Nat.cast_add, hA_cast, hB_card, hcover_card]
