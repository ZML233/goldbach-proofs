import Mathlib

private theorem selContain (H A : Finset ℤ) (k z : ℕ) (hA : A ⊆ H) (hk : A.card ≤ k) :
    (∑ S ∈ H.powersetCard k, if A ⊆ S then z else 0) =
      Nat.choose (H.card - A.card) (k - A.card) * z := by
  classical
  rw [← Finset.sum_filter (s := H.powersetCard k) (fun S => A ⊆ S) (fun _ => z)]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
    Finset.card_filter_powersetCard_subset A H k hA hk]

private theorem selSquare (H : Finset ℤ) (g : ℤ → ℕ) :
    (∑ a ∈ H, g a)^2 = ∑ a ∈ H, ∑ b ∈ H, g a * g b := by
  rw [pow_two, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.mul_sum .. 

private theorem selDiagonal (H : Finset ℤ) (g : ℤ → ℕ) (α β : ℕ) (hβα : β ≤ α) :
    (∑ a ∈ H, ∑ b ∈ H, (if a = b then α else β) * (g a * g b)) =
      (α - β) * (∑ a ∈ H, (g a)^2) + β * (∑ a ∈ H, g a)^2 := by
  classical
  have hp (a b : ℤ) : (if a = b then α else β) * (g a * g b) =
      (if b = a then (α - β) * (g a)^2 else 0) + β * (g a * g b) := by
    by_cases he : a = b
    · subst b
      simp only [ite_true, pow_two, ← Nat.add_mul, Nat.sub_add_cancel hβα]
    · simp [he, Ne.symm he]
  simp_rw [hp]
  calc
    _ = ∑ a ∈ H, ((α - β) * (g a)^2 + β * ∑ b ∈ H, g a * g b) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp [ha]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← selSquare]


theorem Conjectures.Goldbach.Hpz38sSelect : (by
  classical
  exact
    ∀ (T H : Finset ℤ) (w : ℤ → ℤ → ℕ) (k : ℕ), 2 ≤ k → k ≤ H.card →
      let M := ∑ t ∈ T, ∑ h ∈ H, w t h
      let E := ∑ t ∈ T, ∑ h ∈ H, (w t h)^2
      let V := ∑ t ∈ T, (∑ h ∈ H, w t h)^2
      ∃ S ∈ H.powersetCard k,
        k * (H.card - 1) * M^2 ≤ H.card * (T.filter (fun t => 0 < ∑ h ∈ S, w t h)).card *
          ((H.card - k)*E + (k-1)*V)) := by
  classical
  intro T H w k hk hkn M E V
  let n := H.card
  let G := H.powersetCard k
  let N := G.card
  let α := Nat.choose (n-1) (k-1)
  let β := Nat.choose (n-2) (k-2)
  let row (t : ℤ) (S : Finset ℤ) := ∑ h ∈ S, w t h
  let supp (S : Finset ℤ) := (T.filter (fun t => 0 < row t S)).card
  let J := (G ×ˢ T).filter (fun z => 0 < row z.2 z.1)
  have hn : 2 ≤ n := hk.trans hkn
  have hApos : 0 < α := Nat.choose_pos (by dsimp [n]; omega)
  have hN : N = Nat.choose n k := Finset.card_powersetCard _ _
  have hNA : n * α = k * N := by
    have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [show n-1+1 = n by omega, show k-1+1 = k by omega, ← hN, mul_comm N k] at h
    exact h
  have hAB : (n-1) * β = (k-1) * α := by
    have h := Nat.add_one_mul_choose_eq (n-2) (k-2)
    rw [show n-2+1 = n-1 by omega, show k-2+1 = k-1 by omega] at h
    exact h.trans (mul_comm _ _)
  have hβα : β ≤ α := by
    apply Nat.le_of_mul_le_mul_left (c := n-1) _ (by omega)
    rw [hAB]
    exact Nat.mul_le_mul_right _ (by dsimp [n]; omega)
  have hdiff : (n-1) * (α-β) = (n-k) * α := by
    rw [Nat.mul_sub, hAB, ← Nat.sub_mul]
    congr 1
    omega
  have hG : G.Nonempty := Finset.card_pos.mp (show 0 < N by rw [hN]; exact Nat.choose_pos hkn)
  obtain ⟨S₀, hS₀, hMax⟩ := G.exists_max_image supp hG
  have hsub (S : Finset ℤ) (hS : S ∈ G) : S ⊆ H := (Finset.mem_powersetCard.mp hS).1
  have hfil (S : Finset ℤ) (hS : S ∈ G) : H.filter (fun a => a ∈ S) = S := by
    ext a
    exact ⟨fun ha => (Finset.mem_filter.mp ha).2,
      fun ha => Finset.mem_filter.mpr ⟨hsub S hS ha,ha⟩⟩
  have hrow (t : ℤ) : (∑ S ∈ G, row t S) = α * row t H := by
    calc
      _ = ∑ S ∈ G, ∑ a ∈ H, (if a ∈ S then w t a else 0) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter (s := H) (fun a => a ∈ S) (w t), hfil S hS]
      _ = ∑ a ∈ H, ∑ S ∈ G, (if a ∈ S then w t a else 0) := Finset.sum_comm
      _ = ∑ a ∈ H, α * w t a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simpa [G, α, n, Finset.singleton_subset_iff] using
          selContain H {a} k (w t a) (Finset.singleton_subset_iff.mpr ha) (by simpa using Nat.le_of_succ_le hk)
      _ = _ := (Finset.mul_sum ..).symm
  have hrowE (t : ℤ) : (∑ S ∈ G, (row t S)^2) =
      (α-β) * (∑ a ∈ H, (w t a)^2) + β * (row t H)^2 := by
    calc
      _ = ∑ S ∈ G, ∑ a ∈ H, ∑ b ∈ H, (if a ∈ S ∧ b ∈ S then w t a * w t b else 0) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [show row t S = ∑ a ∈ S, w t a from rfl, selSquare]
        have he : S ×ˢ S = (H ×ˢ H).filter (fun z : ℤ × ℤ => z.1 ∈ S ∧ z.2 ∈ S) := by
          rw [Finset.filter_product, hfil S hS]
        calc
          _ = ∑ z ∈ S ×ˢ S, w t z.1 * w t z.2 :=
            (Finset.sum_product S S (fun z : ℤ × ℤ => w t z.1 * w t z.2)).symm
          _ = _ := by rw [he, Finset.sum_filter, Finset.sum_product]
      _ = ∑ a ∈ H, ∑ b ∈ H, ∑ S ∈ G, (if a ∈ S ∧ b ∈ S then w t a * w t b else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a ∈ H, ∑ b ∈ H, (if a = b then α else β) * (w t a * w t b) := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        by_cases he : a = b
        · subst b
          simpa [G, α, n, Finset.singleton_subset_iff] using
            selContain H {a} k (w t a * w t a) (Finset.singleton_subset_iff.mpr ha)
              (by simpa using Nat.le_of_succ_le hk)
        · have hc : ({a,b} : Finset ℤ).card = 2 := by simp [he]
          have hs : ({a,b} : Finset ℤ) ⊆ H :=
            Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
          simpa [G, β, n, hc, he, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
            selContain H {a,b} k (w t a * w t b) hs (by rw [hc]; exact hk)
      _ = _ := selDiagonal H (w t) α β hβα
  have hcardJ : J.card ≤ N * supp S₀ := by
    calc
      J.card = ∑ z ∈ J, 1 := by simp
      _ = ∑ S ∈ G, supp S := by
        unfold J
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.sum_filter (s := T) (fun t => 0 < row t S) (fun _ => (1 : ℕ))]
        simp [supp]
      _ ≤ ∑ _S ∈ G, supp S₀ := Finset.sum_le_sum hMax
      _ = _ := by simp [N]
  have hmass : (∑ z ∈ J, row z.2 z.1) = α * M := by
    calc
      _ = ∑ S ∈ G, ∑ t ∈ T, row t S := by
        unfold J
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun t _ => ?_
        by_cases h : 0 < row t S
        · simp [h]
        · have he : row t S = 0 := by omega
          simp [he]
      _ = ∑ t ∈ T, ∑ S ∈ G, row t S := Finset.sum_comm
      _ = ∑ t ∈ T, α * row t H := Finset.sum_congr rfl fun t _ => hrow t
      _ = _ := (Finset.mul_sum ..).symm
  have henergy : (∑ z ∈ J, (row z.2 z.1)^2) = (α-β)*E + β*V := by
    calc
      _ = ∑ S ∈ G, ∑ t ∈ T, (row t S)^2 := by
        unfold J
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun t _ => ?_
        by_cases h : 0 < row t S
        · simp [h]
        · have he : row t S = 0 := by omega
          simp [he]
      _ = ∑ t ∈ T, ∑ S ∈ G, (row t S)^2 := Finset.sum_comm
      _ = ∑ t ∈ T, ((α-β)*(∑ a ∈ H, (w t a)^2) + β*(row t H)^2) :=
        Finset.sum_congr rfl fun t _ => hrowE t
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hc :
      (α * M)^2 ≤ (N * supp S₀) * ((α-β)*E + β*V) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) J (fun _ => 1) (fun z => row z.2 z.1)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
      hmass, henergy] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hcardJ)
  have hscaled :
      (n-1) * ((α-β)*E + β*V) = α * ((n-k)*E + (k-1)*V) := by
    calc
      _ = ((n-1)*(α-β))*E + ((n-1)*β)*V := by ring
      _ = _ := by rw [hdiff, hAB]; ring
  refine ⟨S₀, hS₀, ?_⟩
  change k * (n-1) * M^2 ≤ n * supp S₀ * ((n-k)*E + (k-1)*V)
  apply Nat.le_of_mul_le_mul_left (c := α^2) _ (pow_pos hApos _)
  calc
    _ = (k*(n-1)) * (α*M)^2 := by ring
    _ ≤ (k*(n-1)) * ((N*supp S₀)*((α-β)*E + β*V)) := Nat.mul_le_mul_left _ hc
    _ = (k*N)*supp S₀*((n-1)*((α-β)*E + β*V)) := by ring
    _ = _ := by rw [← hNA, hscaled]; ring

