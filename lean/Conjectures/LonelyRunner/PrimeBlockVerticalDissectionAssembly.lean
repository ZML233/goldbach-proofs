import Mathlib
import Conjectures.LonelyRunner.PrimeBlockPrimitiveAndShortDenominators
import Conjectures.LonelyRunner.PrimeBlockBudgetWindowAbsorption
import Conjectures.LonelyRunner.PrimeBlockRatioForestAndRationalCollision
import Conjectures.LonelyRunner.PrimeBlockCorankOneUnitCofactorAndTwentyPeel
import Conjectures.LonelyRunner.PrimeBlockMultiComponentPrimeAndOverlapFloor
import Conjectures.LonelyRunner.PrimeBlockShortTripleRelationRankBarrier

set_option maxHeartbeats 3500000 in
theorem Conjectures.LonelyRunner.PrimeBlockVerticalDissectionAssembly : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let W : (m p : ℕ) → [Fact p.Prime] → ℕ → (Fin m → ZMod p) → Submodule (ZMod p) (Fin m → ZMod p) :=
    fun m p _ H r => Submodule.span (ZMod p) {y : Fin m → ZMod p | ∃ h : Fin m → ℤ,
      (Finset.univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
      (∀ j, (h j).natAbs ≤ H) ∧
      (∑ j, (h j : ZMod p) * r j) = 0 ∧
      ∀ j, y j = (h j : ZMod p)}
  let wVec : ∀ (N p : ℕ) (v : Fin (N - 1) → ℕ), Function.Injective v →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5 → Fin (N - 1 - 2 * N / 5) → ℕ :=
    fun N p v hv hcard j =>
      have hm : ((Finset.univ.filter (fun i : Fin (N - 1) => ¬ p ∣ v i)).image v).card =
          N - 1 - 2 * N / 5 := by
        rw [Finset.card_image_of_injective _ hv]
        have h := (Finset.univ : Finset (Fin (N - 1))).card_filter_add_card_filter_not (fun i => p ∣ v i)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        omega
      ((Finset.univ.filter (fun i : Fin (N - 1) => ¬ p ∣ v i)).image v).orderEmbOfFin hm j
  let Shared : ∀ (N p : ℕ), p.Prime → ∀ (v : Fin (N - 1) → ℕ), Function.Injective v →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5 → Prop :=
    fun N p hp v hv hcard =>
      haveI : Fact p.Prime := ⟨hp⟩
      let m := N - 1 - 2 * N / 5
      let w := wVec N p v hv hcard
      let r : Fin m → ZMod p := fun j => (w j : ZMod p)
      Finset.univ.gcd v = 1 ∧
      (∀ D : ℕ, 2 ≤ D → D ≤ 2 * N → (∀ i, v i % D ≠ 0) →
        N < D ∧ ∀ b : ℕ, 0 < b → b < D → Nat.Coprime b D →
          ∃ i, v i % D = b ∨ v i % D = D - b) ∧
      (¬ ∃ s L : ℝ, 0 ≤ s ∧ 0 < L ∧
        (∀ i, p ∣ v i → (16 : ℝ) / 5 ≤ (v i : ℝ) * L) ∧
        ∀ t ∈ Set.Icc s (s + L), ∀ j, ¬ p ∣ v j → 1 / (N : ℝ) ≤ ρ ((v j : ℝ) * t)) ∧
      (∀ (E : Finset (Fin m)) (parent : Fin m → Fin m), (∀ i ∈ E, parent i < i) →
        p + ∑ i ∈ E, 2 * p / (N * (w i / Nat.gcd (w i) (w (parent i)))) ≤
          m * (2 * p / N + 1)) ∧
      (∀ q k : ℕ, 2 ≤ q → 0 < k → k < q →
        (∀ i, p ∣ v i → 1 / (N : ℝ) ≤ ρ (((v i / p : ℕ) : ℝ) * (k : ℝ) / (q : ℝ))) →
        N ≤ 2 * (Finset.univ.image (fun j : Fin m =>
          min (w j % (q * p)) (q * p - w j % (q * p)))).card) ∧
      (¬ ∃ (a : ℤ) (π : Equiv.Perm (Fin m)) (σ : Fin m → ℤ),
        (∀ i, σ i = -1 ∨ σ i = 1) ∧
        ∀ i : Fin m, ρ ((a : ℝ) * (w (π i) : ℝ) / (p : ℝ) -
          (σ i : ℝ) / (3 : ℝ) ^ (m - i.val)) ≤ 1 / (6 * (3 : ℝ) ^ (m - i.val))) ∧
      (∃ θ : Fin m → ℝ, ∀ x : ZMod p, ∃ j : Fin m,
        ρ (θ j + ((x * r j).val : ℝ) / (p : ℝ)) < 1 / (N : ℝ)) ∧
      m - N / 4 < Module.finrank (ZMod p) (W m p (4 * N - 1) r) ∧
      (N = 20 → p < 2390413893210433)
  let T1 : Prop :=
    ∀ (N p : ℕ), 20 ≤ N → ∀ (hp : p.Prime), N ^ 2 < p →
    ∀ (v : Fin (N - 1) → ℕ) (hv : Function.Injective v), (∀ i, 0 < v i) →
    ∀ (hcard : (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5),
    haveI : Fact p.Prime := ⟨hp⟩
    let m := N - 1 - 2 * N / 5
    let r : Fin m → ZMod p := fun j => (wVec N p v hv hcard j : ZMod p)
    Shared N p hp v hv hcard →
    Module.finrank (ZMod p) (W m p (20 * N - 1) r) = m - 1 →
    (∃ (U : ZMod p) (d : Fin m → ℤ), U ≠ 0 ∧
      (∀ j, d j ≠ 0 ∧ r j = (d j : ZMod p) * U) ∧
      (∑ j : Fin m, (d j) ^ 2) ≤ (3 * ((20 * N - 1 : ℕ) : ℤ) ^ 2) ^ (m - 1)) →
    (N = 20 → ¬ ∃ u : ZMod p, u ≠ 0 ∧ ∀ j, r j = u ∨ r j = -u) →
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t)
  let T2 : Prop :=
    ∀ (N p : ℕ), 20 ≤ N → ∀ (hp : p.Prime), N ^ 2 < p →
    ∀ (v : Fin (N - 1) → ℕ) (hv : Function.Injective v), (∀ i, 0 < v i) →
    ∀ (hcard : (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5),
    haveI : Fact p.Prime := ⟨hp⟩
    let m := N - 1 - 2 * N / 5
    let r : Fin m → ZMod p := fun j => (wVec N p v hv hcard j : ZMod p)
    Shared N p hp v hv hcard →
    m - (N / 8 + 2) < Module.finrank (ZMod p) (W m p (20 * N - 1) r) →
    Module.finrank (ZMod p) (W m p (20 * N - 1) r) ≤ m - 2 →
    400 * N ^ 2 < p →
    (Module.finrank (ZMod p) (W m p (20 * N - 1) r) ≤ m - 3 → 8000 * N ^ 3 < p) →
    (∃ S : Finset (Fin m), S.Nonempty ∧ (∃ j : Fin m, j ∉ S) ∧
      ∀ i ∈ S, ∀ j : Fin m, j ∉ S →
        (∀ a b : ℤ, a.natAbs ≤ 20 * N - 1 → b.natAbs ≤ 20 * N - 1 →
          (a : ZMod p) * r i + (b : ZMod p) * r j = 0 → a = 0 ∧ b = 0) ∧
        ∀ θ₁ θ₂ : ℝ, (19 : ℝ) / (5 * (N : ℝ) ^ 2) ≤
          ((Finset.univ.filter (fun x : ZMod p =>
            ρ (θ₁ + ((x * r i).val : ℝ) / (p : ℝ)) ≤ 1 / (N : ℝ) ∧
            ρ (θ₂ + ((x * r j).val : ℝ) / (p : ℝ)) ≤ 1 / (N : ℝ))).card : ℝ) / (p : ℝ)) →
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t)
  exact
    T1 → T2 →
    ∀ (N p : ℕ), 20 ≤ N → p.Prime → N ^ 2 < p →
    ∀ v : Fin (N - 1) → ℕ, Function.Injective v → (∀ i, 0 < v i) →
    (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5 →
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t)) := by
  classical
  intro ρ W wVec Shared T1 T2 caseOne caseMany N p hN hp hNp v₀ hv₀ pos₀ card₀
  let _ : Fact p.Prime := ⟨hp⟩
  let c := 2 * N / 5
  let m := N - 1 - c
  let v := fun i => v₀ i / Finset.univ.gcd v₀
  obtain ⟨_, _, hv, pos, gcdOne, _, card, liftTime⟩ :=
    (Conjectures.LonelyRunner.PrimeBlockPrimitiveAndShortDenominators N p hN hp hNp v₀ hv₀ pos₀ card₀).1
  apply liftTime
  by_contra noTime
  let A := Finset.univ.filter (fun i => p ∣ v i)
  let B := (Finset.univ.filter (fun i => ¬ p ∣ v i)).image v
  have hA : A.card = c := card
  have hB : B.card = m := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ hv]
    have h := (Finset.univ : Finset (Fin (N - 1))).card_filter_add_card_filter_not (fun i => p ∣ v i)
    change A.card + _ = _ at h
    rw [hA, Finset.card_univ, Fintype.card_fin] at h
    dsimp only [m]
    omega
  let w := wVec N p v hv card
  let r : Fin m → ZMod p := fun j => (w j : ZMod p)
  let u := fun i => v (A.orderEmbOfFin hA i) / p
  have div (i : Fin c) : p ∣ v (A.orderEmbOfFin hA i) :=
    (Finset.mem_filter.mp (A.orderEmbOfFin_mem hA i)).2
  have recov (i : Fin c) : p * u i = v (A.orderEmbOfFin hA i) :=
    Nat.mul_div_cancel' (div i)
  have hu : ∀ i, 0 < u i := by
    intro i
    by_contra! h
    have he := recov i
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
    exact (pos _).ne he
  have hw : ∀ j, 0 < w j ∧ ¬ p ∣ w j := by
    intro j
    have hj : w j ∈ B := B.orderEmbOfFin_mem hB j
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
    rw [← he]
    exact ⟨pos _, (Finset.mem_filter.mp hi).2⟩
  have hr : ∀ j, r j ≠ 0 := fun j he => (hw j).2 ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have listed (i) (hi : ¬ p ∣ v i) : ∃ j, w j = v i := by
    change v i ∈ Set.range (B.orderEmbOfFin hB)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have impossible (t : ℝ) (ht : 0 < t)
      (safeU : ∀ i, 1 / (N : ℝ) ≤ ρ (((p * u i : ℕ) : ℝ) * t))
      (safeW : ∀ j, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) : False := by
    apply noTime
    refine ⟨t, ht, fun i => ?_⟩
    change 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t)
    by_cases hi : p ∣ v i
    · have hm : i ∈ Set.range (A.orderEmbOfFin hA) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      obtain ⟨j, rfl⟩ := hm
      rw [← recov]
      exact safeU _
    · obtain ⟨j, hj⟩ := listed i hi
      rw [← hj]
      exact safeW _
  obtain ⟨_, hForest, hRat, hTernary, hMod⟩ := Conjectures.LonelyRunner.PrimeBlockRatioForestAndRationalCollision N p hp hN hNp u w hu hw
  have cover : ∃ θ : Fin m → ℝ, ∀ x : ZMod p, ∃ j : Fin m,
      ρ (θ j + ((x * r j).val : ℝ) / (p : ℝ)) < 1 / (N : ℝ) := by
    by_contra! bad
    obtain ⟨t, ht, su, sw⟩ := hMod bad
    exact impossible t ht su sw
  obtain ⟨θ, holes⟩ := cover
  have empty : (Finset.univ.filter (fun x : ZMod p =>
      ∀ j : Fin m, 1 / (N : ℝ) < ρ (θ j + ((x * r j).val : ℝ) / (p : ℝ)))).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨j, hj⟩ := holes x
    exact hj.not_ge ((Finset.mem_filter.mp hx).2 j).le
  obtain ⟨_, rank20, rank4⟩ := Conjectures.LonelyRunner.PrimeBlockShortTripleRelationRankBarrier N p hp hN hNp r θ hr
  have low4 : m - N / 4 < Module.finrank (ZMod p) (W m p (4 * N - 1) r) := by
    by_contra! h
    have hf := rank4 h
    rw [empty, Nat.cast_zero, zero_div] at hf
    norm_num at hf
  have low20 : m - (N / 8 + 2) < Module.finrank (ZMod p) (W m p (20 * N - 1) r) := by
    by_contra! h
    have hf := rank20 h
    rw [empty, Nat.cast_zero, zero_div] at hf
    norm_num at hf
  have twenty (h : N = 20) : p < 2390413893210433 ∧
      ¬ ∃ u : ZMod p, u ≠ 0 ∧ ∀ j, r j = u ∨ r j = -u := by
    subst N
    have cut := Conjectures.LonelyRunner.PrimeBlockCorankOneUnitCofactorAndTwentyPeel.2 p hp (by norm_num at hNp; exact hNp) v hv pos card
    constructor
    · by_contra! hm
      exact noTime (by simpa only [Nat.cast_ofNat] using cut (.inl hm))
    · rintro ⟨a, ha, eq⟩
      have all : ∀ i, ¬ p ∣ v i → ((v i : ZMod p) = a ∨ (v i : ZMod p) = -a) := by
        intro i hi
        obtain ⟨j, hj⟩ := listed i hi
        rw [← hj]
        exact eq j
      exact noTime (by simpa only [Nat.cast_ofNat] using cut (.inr ⟨a, ha, all⟩))
  have shared : Shared N p hp v hv card := by
    refine ⟨gcdOne, ?_, ?_, ?_, ?_, ?_, ⟨θ, holes⟩, low4, fun h => (twenty h).1⟩
    · intro D hD hmax avoid
      have cut := (Conjectures.LonelyRunner.PrimeBlockPrimitiveAndShortDenominators N p hN hp hNp v hv pos card).2 D hD hmax avoid
      refine ⟨lt_of_not_ge fun h => noTime (cut (.inl h)), ?_⟩
      intro b hb hd cop
      by_contra! h
      exact noTime (cut (.inr ⟨b, hb, hd, cop, h⟩))
    · rintro ⟨s, L, hs, hL, large, safe⟩
      exact noTime ((Conjectures.LonelyRunner.PrimeBlockBudgetWindowAbsorption.2 N p hN hp hNp v hv pos card).1 s L hs hL large safe)
    · intro E parent he
      by_contra! h
      obtain ⟨t, ht, su, sw⟩ := hForest (B.orderEmbOfFin hB).strictMono E parent he h
      exact impossible t ht (fun i => (su i).le) (fun j => (sw j).le)
    · intro q k hq hk hlt safe
      by_contra! h
      obtain ⟨x, ht, su, sw⟩ := hRat q k hq hk hlt (fun i => safe _ (div i)) h
      exact impossible _ ht su sw
    · rintro ⟨a, π, σ, signs, bound⟩
      obtain ⟨t, ht, su, sw⟩ := hTernary a π σ signs bound
      exact impossible t ht su sw
  have hm : 2 ≤ m := by dsimp [m,c]; omega
  let H := 20 * N - 1
  have hpH : H < p := by dsimp [H]; nlinarith [Nat.sub_le (20*N) 1]
  by_cases small : Module.finrank (ZMod p) (W m p H r) ≤ m - 2
  · obtain ⟨sq, cube, part⟩ := Conjectures.LonelyRunner.PrimeBlockMultiComponentPrimeAndOverlapFloor N p hp hN hNp r hr small
    exact noTime (caseMany N p hN hp hNp v hv pos card shared low20 small sq cube part)
  have proper : W m p H r ≠ ⊤ := by
    let L : (Fin m → ZMod p) →ₗ[ZMod p] ZMod p :=
      ∑ j, r j • LinearMap.proj j
    have bound : W m p H r ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro y ⟨a, _, _, hz, he⟩
      apply LinearMap.mem_ker.mpr
      simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, show y = fun j => (a j : ZMod p) from funext he, mul_comm] using hz
    intro full
    let i : Fin m := ⟨0, by omega⟩
    have val : L (Pi.single i 1) = r i := by
      simp [L, Pi.single_apply]
    have zero := LinearMap.mem_ker.mp (bound (show Pi.single i 1 ∈ W m p H r by rw [full]; trivial))
    exact hr i (val.symm.trans zero)
  have upper := Submodule.finrank_lt proper
  rw [Module.finrank_pi] at upper
  rw [Fintype.card_fin] at upper
  have eq : Module.finrank (ZMod p) (W m p H r) = m - 1 := by omega
  have witness := Conjectures.LonelyRunner.PrimeBlockCorankOneUnitCofactorAndTwentyPeel.1 m p H hp hm (by dsimp [H]; omega) hpH r hr eq
  exact noTime (caseOne N p hN hp hNp v hv pos card shared eq witness fun h => (twenty h).2)

