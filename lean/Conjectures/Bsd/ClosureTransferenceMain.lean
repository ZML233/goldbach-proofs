import Mathlib

namespace BsdClosureTransferenceMain

open scoped BigOperators Matrix
open MeasureTheory

private lemma submod_zero {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) : (0 : M) ∈ S := (0 : S).2

private lemma submod_add {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) {a b : M} (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  ((⟨a, ha⟩ : S) + ⟨b, hb⟩).2

private lemma submod_neg {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) {a : M} (ha : a ∈ S) : -a ∈ S :=
  (-(⟨a, ha⟩ : S)).2

private lemma submod_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) {a b : M} (ha : a ∈ S) (hb : b ∈ S) : a - b ∈ S :=
  ((⟨a, ha⟩ : S) - ⟨b, hb⟩).2

private lemma submod_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) (r : R) {a : M} (ha : a ∈ S) : r • a ∈ S :=
  (r • (⟨a, ha⟩ : S)).2

private lemma submod_sum {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) (s : Finset ι) (f : ι → M) (hf : ∀ i ∈ s, f i ∈ S) :
    (∑ i ∈ s, f i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using submod_zero S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact submod_add S (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intCast_smul_real {V : Type*} [AddCommGroup V] [Module ℝ V] (m : ℤ) (x : V) :
    (m : ℝ) • x = m • x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_smul, ih, one_smul, add_zsmul, one_zsmul]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_smul, ih, one_smul, sub_zsmul, one_zsmul]
    abel

private lemma repr_sum_apply {F ι : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (B : Module.Basis (Fin N) ℝ F) (t : Finset ι) (f : ι → F) (i : Fin N) :
    B.repr (∑ x ∈ t, f x) i = ∑ x ∈ t, B.repr (f x) i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, map_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := le_trans ha h
  have h1 : 0 ≤ (b - a) * (b + a) := mul_nonneg (sub_nonneg.mpr h) (by linarith)
  linarith [show (b - a) * (b + a) = b ^ 2 - a ^ 2 by ring]

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hgt
  push_neg at hgt
  have ha : 0 ≤ a := le_trans hb (le_of_lt hgt)
  have h1 : 0 < (a - b) * (a + b) := mul_pos (sub_pos.mpr hgt) (by linarith)
  linarith [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]

private lemma nat_div_mod (n k : ℕ) (hk : 0 < k) :
    ∃ q r : ℕ, r < k ∧ k * q + r = n := by
  induction n with
  | zero => exact ⟨0, 0, hk, by omega⟩
  | succ n ih =>
    rcases ih with ⟨q, r, hr, hq⟩
    by_cases hlt : r + 1 < k
    · exact ⟨q, r + 1, hlt, by omega⟩
    · refine ⟨q + 1, 0, hk, ?_⟩
      have hrk : r + 1 = k := by omega
      calc k * (q + 1) + 0 = k * q + (r + 1) := by rw [hrk]; ring
        _ = n + 1 := by omega

private lemma int_div_mod (a : ℤ) {k : ℕ} (hk : 0 < k) :
    ∃ q r : ℤ, 0 ≤ r ∧ r < (k : ℤ) ∧ (k : ℤ) * q + r = a := by
  cases a with
  | ofNat n =>
    rcases nat_div_mod n k hk with ⟨q, r, hr, hq⟩
    refine ⟨(q : ℤ), (r : ℤ), by positivity, by exact_mod_cast hr, ?_⟩
    change (k : ℤ) * (q : ℤ) + (r : ℤ) = (n : ℤ)
    exact_mod_cast hq
  | negSucc n =>
    rcases nat_div_mod (n + 1) k hk with ⟨q, r, hr, hq⟩
    have hqz : (k : ℤ) * (q : ℤ) + (r : ℤ) = (n : ℤ) + 1 := by exact_mod_cast hq
    have han : Int.negSucc n = -((n : ℤ) + 1) := rfl
    rw [han]
    by_cases hr0 : r = 0
    · refine ⟨-(q : ℤ), 0, le_rfl, by exact_mod_cast hk, ?_⟩
      subst hr0; linarith
    · refine ⟨-(q : ℤ) - 1, (k : ℤ) - (r : ℤ), by omega, by omega, ?_⟩
      linarith

private lemma pythagoras_real {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : F} (hxy : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, hxy, hyx]
  ring

private lemma mem_orth_singleton_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v x : F) :
    x ∈ (Submodule.span ℝ ({v} : Set F))ᗮ ↔ inner ℝ v x = 0 := by
  constructor
  · intro hx
    exact hx v (Submodule.subset_span (Set.mem_singleton v))
  · intro h u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨r, rfl⟩
    rw [real_inner_smul_left, h, mul_zero]

private lemma orthonormal_inner_coord {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {N : ℕ} (e : OrthonormalBasis (Fin N) ℝ F) (c : Fin N → ℝ) (k : Fin N) :
    inner ℝ (e k) (∑ j : Fin N, c j • e j) = c k := by
  rw [inner_sum]
  simp [real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal, mul_ite, mul_one, mul_zero]

private lemma orthonormal_repr_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {N : ℕ} (e : OrthonormalBasis (Fin N) ℝ F) (x : F) (k : Fin N) :
    e.toBasis.repr x k = inner ℝ (e k) x := by
  conv_rhs => rw [← e.toBasis.sum_repr x]
  exact (orthonormal_inner_coord e (e.toBasis.repr x) k).symm

private lemma orthonormal_norm_sq_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {N : ℕ} (e : OrthonormalBasis (Fin N) ℝ F) (c : Fin N → ℝ) :
    ‖∑ j : Fin N, c j • e j‖ ^ 2 = ∑ j : Fin N, (c j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_smul_left, orthonormal_inner_coord e c i, sq]

private lemma int_eq_zero_of_abs_lt_one {n : ℤ} (h : |(n : ℝ)| < 1) : n = 0 := by
  have hbounds := abs_lt.mp h
  have h1 : ((-1 : ℤ) : ℝ) < (n : ℝ) := by simpa using hbounds.1
  have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by simpa using hbounds.2
  have h1' : (-1 : ℤ) < n := Int.cast_lt.mp h1
  have h2' : n < 1 := Int.cast_lt.mp h2
  omega

private lemma blichfeldt {N : ℕ} {S : Set (Fin N → ℝ)} (hS : MeasurableSet S)
    (hvol : (1 : ENNReal) < volume S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ i : Fin N, ∃ m : ℤ, x i - y i = m := by
  let U : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Ico (0 : ℝ) 1)
  have hU_vol : volume U = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ico]
  let kR : (Fin N → ℤ) → (Fin N → ℝ) := fun k i => (k i : ℝ)
  let Uk : (Fin N → ℤ) → Set (Fin N → ℝ) :=
    fun k => Set.univ.pi (fun i : Fin N => Set.Ico (k i : ℝ) ((k i : ℝ) + 1))
  have hUk_meas : ∀ k : Fin N → ℤ, MeasurableSet (Uk k) := by
    intro k
    have heq : Uk k = ⋂ i : Fin N, (fun x : Fin N → ℝ => x i) ⁻¹' Set.Ico (k i : ℝ) ((k i : ℝ) + 1) := by
      ext x
      simp [Uk, Set.mem_pi]
    rw [heq]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Ico)
  have hUk_cover : (⋃ k : Fin N → ℤ, S ∩ Uk k) = S := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx
      refine ⟨fun i => ⌊x i⌋, hx, ?_⟩
      intro i _
      exact ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
  have hUk_disj : Pairwise (fun k₁ k₂ : Fin N → ℤ => Disjoint (S ∩ Uk k₁) (S ∩ Uk k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext i
    have h1 := hx₁.2 i (Set.mem_univ i)
    have h2 := hx₂.2 i (Set.mem_univ i)
    have hlt1 : ((k₁ i : ℤ) : ℝ) < ((k₂ i + 1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
    have hlt2 : ((k₂ i : ℤ) : ℝ) < ((k₁ i + 1 : ℤ) : ℝ) := by push_cast; linarith [h2.1, h1.2]
    have hi1 : k₁ i < k₂ i + 1 := Int.cast_lt.mp hlt1
    have hi2 : k₂ i < k₁ i + 1 := Int.cast_lt.mp hlt2
    omega
  let Tk : (Fin N → ℤ) → Set (Fin N → ℝ) :=
    fun k => (fun u : Fin N → ℝ => u + kR k) ⁻¹' (S ∩ Uk k)
  have hTk_meas : ∀ k, MeasurableSet (Tk k) := fun k =>
    (measurable_id.add measurable_const) (hS.inter (hUk_meas k))
  have hTk_sub : ∀ k, Tk k ⊆ U := by
    intro k u hu i _
    have hi : (k i : ℝ) ≤ (u + kR k) i ∧ (u + kR k) i < (k i : ℝ) + 1 :=
      hu.2 i (Set.mem_univ i)
    simp only [Pi.add_apply, kR] at hi
    show (0 : ℝ) ≤ u i ∧ u i < 1
    constructor <;> linarith
  have hTk_vol : ∀ k, volume (Tk k) = volume (S ∩ Uk k) := fun k =>
    MeasureTheory.measure_preimage_add_right volume (kR k) (S ∩ Uk k)
  have hnot_disj : ¬ Pairwise (fun k₁ k₂ : Fin N → ℤ => Disjoint (Tk k₁) (Tk k₂)) := by
    intro hdisj
    have hsum : volume S = volume (⋃ k, Tk k) := by
      calc volume S
          = volume (⋃ k, S ∩ Uk k) := by rw [hUk_cover]
        _ = ∑' k, volume (S ∩ Uk k) :=
            MeasureTheory.measure_iUnion hUk_disj (fun k => hS.inter (hUk_meas k))
        _ = ∑' k, volume (Tk k) := tsum_congr (fun k => (hTk_vol k).symm)
        _ = volume (⋃ k, Tk k) := (MeasureTheory.measure_iUnion hdisj hTk_meas).symm
    have hle : volume (⋃ k, Tk k) ≤ 1 := by
      rw [← hU_vol]
      exact MeasureTheory.measure_mono (Set.iUnion_subset hTk_sub)
    exact not_lt_of_ge (hsum.trans_le hle) hvol
  unfold Pairwise at hnot_disj
  push_neg at hnot_disj
  rcases hnot_disj with ⟨k₁, k₂, hne, hnd⟩
  rw [Set.not_disjoint_iff] at hnd
  rcases hnd with ⟨u, hu₁, hu₂⟩
  refine ⟨u + kR k₁, hu₁.1, u + kR k₂, hu₂.1, ?_, ?_⟩
  · intro heq
    apply hne
    ext i
    have hi : u i + (k₁ i : ℝ) = u i + (k₂ i : ℝ) := congr_fun heq i
    have hc : (k₁ i : ℝ) = (k₂ i : ℝ) := by linarith
    exact Int.cast_injective hc
  · intro i
    refine ⟨k₁ i - k₂ i, ?_⟩
    simp only [Pi.add_apply, kR, Int.cast_sub]
    ring

private def consZeroLin (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin (m + 1) → ℤ) where
  toFun y := Fin.cons 0 y
  map_add' x y := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma zsubmodule_triangular_basis :
    ∀ (d : ℕ) (L : Submodule ℤ (Fin d → ℤ)) (M : ℕ), 0 < M →
      (∀ i : Fin d, (M : ℤ) • (Pi.single i (1 : ℤ) : Fin d → ℤ) ∈ L) →
      ∃ g : Fin d → (Fin d → ℤ),
        (∀ i, g i ∈ L) ∧
        (∀ i j : Fin d, j < i → g i j = 0) ∧
        (∀ i : Fin d, 0 < g i i) ∧
        (∀ x ∈ L, ∃ k : Fin d → ℤ, x = ∑ i : Fin d, k i • g i)
  | 0, L, M, _, _ => by
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro x _
    refine ⟨Fin.elim0, ?_⟩
    ext i
    exact Fin.elim0 i
  | m + 1, L, M, hM, hML => by
    classical
    let P : ℕ → Prop := fun k => 0 < k ∧ ∃ x ∈ L, x 0 = (k : ℤ)
    have hP : ∃ k, P k := by
      refine ⟨M, hM, (M : ℤ) • (Pi.single 0 (1 : ℤ) : Fin (m + 1) → ℤ), hML 0, ?_⟩
      simp
    let k₀ : ℕ := Nat.find hP
    have hk₀_pos : 0 < k₀ := (Nat.find_spec hP).1
    rcases (Nat.find_spec hP).2 with ⟨v₀, hv₀_mem, hv₀_zero⟩
    have hdiv : ∀ x ∈ L, ∃ q : ℤ, x 0 = q * (k₀ : ℤ) := by
      intro x hx
      rcases int_div_mod (x 0) hk₀_pos with ⟨q, r, hr_nonneg, hr_lt, hdiv_eq⟩
      let y : Fin (m + 1) → ℤ := x - q • v₀
      have hy_mem : y ∈ L := submod_sub L hx (submod_smul L q hv₀_mem)
      have hy0 : y 0 = r := by
        simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv₀_zero]
        linarith
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
        have htoNat_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
        have htoNat_pos : 0 < r.toNat := by omega
        have htoNat_lt : r.toNat < k₀ := by omega
        exact Nat.find_min hP htoNat_lt ⟨htoNat_pos, y, hy_mem, by rw [hy0, htoNat_eq]⟩
      exact ⟨q, by linarith⟩
    let L' : Submodule ℤ (Fin m → ℤ) := L.comap (consZeroLin m)
    have hML' : ∀ j : Fin m, (M : ℤ) • (Pi.single j (1 : ℤ) : Fin m → ℤ) ∈ L' := by
      intro j
      rw [Submodule.mem_comap]
      have heq : consZeroLin m ((M : ℤ) • (Pi.single j (1 : ℤ) : Fin m → ℤ)) =
          (M : ℤ) • (Pi.single j.succ (1 : ℤ) : Fin (m + 1) → ℤ) := by
        ext t
        refine Fin.cases ?_ ?_ t
        · simp [consZeroLin]
        · intro s
          simp only [consZeroLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ, Pi.smul_apply,
            Pi.single_apply, Fin.succ_inj]
      rw [heq]
      exact hML j.succ
    rcases zsubmodule_triangular_basis m L' M hM hML' with ⟨g', hg'_mem, hg'_tri, hg'_pos, hg'_span⟩
    let g : Fin (m + 1) → (Fin (m + 1) → ℤ) :=
      Fin.cons v₀ (fun i => Fin.cons 0 (g' i))
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hv₀_mem
      · intro s
        exact hg'_mem s
    · intro i j hji
      refine Fin.cases ?_ ?_ i hji
      · intro hlt
        exact (Fin.not_lt_zero j hlt).elim
      · intro s
        refine Fin.cases ?_ ?_ j
        · intro _
          simp [g]
        · intro t hlt
          simp [g, hg'_tri s t (Fin.succ_lt_succ_iff.mp hlt)]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [g, Fin.cons_zero, hv₀_zero]
        exact_mod_cast hk₀_pos
      · intro s
        simpa only [g, Fin.cons_succ] using hg'_pos s
    · intro x hx
      rcases hdiv x hx with ⟨q, hx0⟩
      let x₁ : Fin (m + 1) → ℤ := x - q • v₀
      have hx₁_mem : x₁ ∈ L := submod_sub L hx (submod_smul L q hv₀_mem)
      have hx₁_zero : x₁ 0 = 0 := by
        simp only [x₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv₀_zero]
        linarith
      let y : Fin m → ℤ := fun s => x₁ s.succ
      have hcons_y : Fin.cons 0 y = x₁ := by
        ext t
        refine Fin.cases ?_ ?_ t
        · simp [hx₁_zero]
        · intro s; rfl
      have hy_mem : y ∈ L' := by
        rw [Submodule.mem_comap]
        simpa [consZeroLin, hcons_y] using hx₁_mem
      rcases hg'_span y hy_mem with ⟨k', hk'⟩
      refine ⟨Fin.cons q k', ?_⟩
      rw [Fin.sum_univ_succ]
      ext t
      refine Fin.cases ?_ ?_ t
      · simp only [Fin.cons_zero, Fin.cons_succ, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, hv₀_zero, mul_zero, Finset.sum_const_zero, add_zero]
        exact hx0
      · intro s
        have hs : y s = ∑ i : Fin m, k' i * g' i s := by
          have hval := congr_fun hk' s
          simpa [Finset.sum_apply] using hval
        have hsum_s : (∑ i : Fin m, k' i • (Fin.cons (0 : ℤ) (g' i) : Fin (m + 1) → ℤ)) s.succ = y s := by
          rw [hs]
          simp [Finset.sum_apply]
        simp only [Fin.cons_zero, Fin.cons_succ, g, Pi.add_apply]
        rw [hsum_s]
        simp only [y, x₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring

private lemma exists_rbasis_in_submodule {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {N : ℕ}
    (hN : Module.finrank ℝ F = N) (Λ : Submodule ℤ F)
    (hspan : Submodule.span ℝ (Λ : Set F) = ⊤) :
    ∃ b : Module.Basis (Fin N) ℝ F, ∀ i : Fin N, b i ∈ Λ := by
  have haux : ∀ k : ℕ, k ≤ N → ∃ f : Fin k → F, (∀ i, f i ∈ Λ) ∧ LinearIndependent ℝ f := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g _ i
      exact Fin.elim0 i
    | succ k ih =>
      intro hkN
      rcases ih (Nat.le_of_succ_le hkN) with ⟨f, hf_mem, hf_li⟩
      let W : Submodule ℝ F := Submodule.span ℝ (Set.range f)
      have hW_dim : Module.finrank ℝ W = k := by
        simpa [W] using finrank_span_eq_card hf_li
      have hnot_sub : ¬ ((Λ : Set F) ⊆ (W : Set F)) := by
        intro hsub
        have htop_le : (⊤ : Submodule ℝ F) ≤ W := by
          rw [← hspan]
          exact Submodule.span_le.mpr hsub
        have hW_top : W = ⊤ := top_unique htop_le
        have htop_dim : Module.finrank ℝ W = N := by
          rw [hW_top, finrank_top, hN]
        omega
      rw [Set.not_subset] at hnot_sub
      rcases hnot_sub with ⟨v, hv_mem, hv_not⟩
      refine ⟨Fin.cons v f, ?_, ?_⟩
      · intro i
        refine Fin.cases hv_mem hf_mem i
      · rw [Fintype.linearIndependent_iff] at hf_li ⊢
        intro g hg
        rw [Fin.sum_univ_succ] at hg
        have hg0 : g 0 = 0 := by
          by_contra hne
          have hv_eq : v = ∑ i : Fin k, (-(g 0)⁻¹ * g i.succ) • f i := by
            have h1 : g 0 • v = - ∑ i : Fin k, g i.succ • f i := eq_neg_of_add_eq_zero_left hg
            calc v = (g 0)⁻¹ • (g 0 • v) := by rw [inv_smul_smul₀ hne]
              _ = (g 0)⁻¹ • (- ∑ i : Fin k, g i.succ • f i) := by rw [h1]
              _ = ∑ i : Fin k, (-(g 0)⁻¹ * g i.succ) • f i := by
                  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [smul_smul, ← neg_smul, neg_mul]
          apply hv_not
          change v ∈ W
          rw [hv_eq]
          exact submod_sum W Finset.univ _ (fun i _ =>
            submod_smul W _ (Submodule.subset_span ⟨i, rfl⟩))
        have hg_rest : ∑ i : Fin k, g i.succ • f i = 0 := by
          simpa [hg0] using hg
        intro i
        refine Fin.cases hg0 (fun s => hf_li (fun t => g t.succ) hg_rest s) i
  rcases haux N le_rfl with ⟨f, hf_mem, hf_li⟩
  have hspan_f : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hf_li, Fintype.card_fin, hN]
  let b : Module.Basis (Fin N) ℝ F := Module.Basis.mk hf_li hspan_f.ge
  refine ⟨b, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hf_mem i

private lemma exists_zbasis_rbasis {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {N : ℕ} {h : ℝ}
    (hh : 0 < h) (hN : Module.finrank ℝ F = N) (hN_pos : 1 ≤ N)
    (Λ : Submodule ℤ F) (hspan : Submodule.span ℝ (Λ : Set F) = ⊤)
    (hshort : ∀ v ∈ Λ, v ≠ 0 → 2 * (N : ℝ) < ‖v‖ * h) :
    ∃ B : Module.Basis (Fin N) ℝ F,
      (∀ i : Fin N, B i ∈ Λ) ∧
      (∀ z ∈ Λ, ∃ k : Fin N → ℤ, z = ∑ i : Fin N, (k i : ℝ) • B i) := by
  classical
  rcases exists_rbasis_in_submodule hN Λ hspan with ⟨b, hb_mem⟩
  let ψ_Z : (Fin N → ℤ) →ₗ[ℤ] F :=
    { toFun := fun c => ∑ i : Fin N, c i • b i
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum] }
  let Λ₀ : Submodule ℤ F := LinearMap.range ψ_Z
  let z_rem : F → F := fun z => z - ∑ i : Fin N, (⌊b.repr z i⌋ : ℤ) • b i
  have hz_rem_mem : ∀ z ∈ Λ, z_rem z ∈ Λ := by
    intro z hz
    exact submod_sub Λ hz (submod_sum Λ Finset.univ _ (fun i _ => submod_smul Λ _ (hb_mem i)))
  have hz_sub_mem : ∀ z : F, z - z_rem z ∈ Λ₀ := by
    intro z
    refine ⟨fun i => ⌊b.repr z i⌋, ?_⟩
    simp [ψ_Z, z_rem]
  let Bnd : ℝ := ∑ i : Fin N, ‖b i‖
  have hz_rem_norm : ∀ z : F, ‖z_rem z‖ ≤ Bnd := by
    intro z
    have heq : z_rem z = ∑ i : Fin N, (b.repr z i - (⌊b.repr z i⌋ : ℝ)) • b i := by
      dsimp only [z_rem]
      conv_lhs => arg 1; rw [← b.sum_repr z]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sub_smul, intCast_smul_real]
    rw [heq]
    calc ‖∑ i : Fin N, (b.repr z i - (⌊b.repr z i⌋ : ℝ)) • b i‖
        ≤ ∑ i : Fin N, ‖(b.repr z i - (⌊b.repr z i⌋ : ℝ)) • b i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, 1 * ‖b i‖ := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 := Int.floor_le (b.repr z i)
          have h2 := Int.lt_floor_add_one (b.repr z i)
          rw [abs_le]
          constructor <;> linarith
      _ = Bnd := by simp [Bnd]
  let K : Set F := (Λ : Set F) ∩ Metric.closedBall 0 Bnd
  have hrad_pos : 0 < (N : ℝ) / h := by
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    exact div_pos hN_rpos hh
  have hK_fin : K.Finite := by
    rcases (isCompact_closedBall (0 : F) Bnd).elim_finite_subcover
        (fun x => Metric.ball x ((N : ℝ) / h)) (fun _ => Metric.isOpen_ball)
        (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hrad_pos⟩) with ⟨t, ht⟩
    have hsub : K ⊆ ⋃ x ∈ t, (Λ : Set F) ∩ Metric.ball x ((N : ℝ) / h) := by
      intro z hz
      have hzb := ht hz.2
      simp only [Set.mem_iUnion] at hzb ⊢
      rcases hzb with ⟨x, hxt, hzx⟩
      exact ⟨x, hxt, hz.1, hzx⟩
    refine (t.finite_toSet.biUnion (fun x _ => ?_)).subset hsub
    refine Set.Subsingleton.finite (fun z₁ hz₁ z₂ hz₂ => ?_)
    by_contra hne
    have hdiff_mem : z₁ - z₂ ∈ Λ := submod_sub Λ hz₁.1 hz₂.1
    have hdiff_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
    have hgt := hshort (z₁ - z₂) hdiff_mem hdiff_ne
    have hdist : ‖z₁ - z₂‖ < 2 * ((N : ℝ) / h) := by
      rw [← dist_eq_norm]
      calc dist z₁ z₂ ≤ dist z₁ x + dist x z₂ := dist_triangle z₁ x z₂
        _ = dist z₁ x + dist z₂ x := by rw [dist_comm x z₂]
        _ < (N : ℝ) / h + (N : ℝ) / h := add_lt_add hz₁.2 hz₂.2
        _ = 2 * ((N : ℝ) / h) := by ring
    have hlt_mul : ‖z₁ - z₂‖ * h < 2 * (N : ℝ) := by
      calc ‖z₁ - z₂‖ * h < (2 * ((N : ℝ) / h)) * h := mul_lt_mul_of_pos_right hdist hh
        _ = 2 * (((N : ℝ) / h) * h) := by ring
        _ = 2 * (N : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hh)]
    linarith
  let Kf : Finset F := hK_fin.toFinset
  let C : ℕ := Kf.card
  let M : ℕ := Nat.factorial C
  have hM_pos : 0 < M := Nat.factorial_pos C
  have hM_into : ∀ z ∈ Λ, (M : ℤ) • z ∈ Λ₀ := by
    intro z hz
    let g_map : Fin (C + 1) → Kf := fun j =>
      ⟨z_rem ((j.1 : ℤ) • z), hK_fin.mem_toFinset.mpr
        ⟨hz_rem_mem _ (submod_smul Λ (j.1 : ℤ) hz), by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hz_rem_norm _⟩⟩
    have hcard_lt : Fintype.card Kf < Fintype.card (Fin (C + 1)) := by
      simp [C]
    rcases Fintype.exists_ne_map_eq_of_card_lt g_map hcard_lt with ⟨j₁, j₂, hne, heq⟩
    have heq_val : z_rem ((j₁.1 : ℤ) • z) = z_rem ((j₂.1 : ℤ) • z) :=
      congr_arg Subtype.val heq
    have hwlog : ∃ d : ℕ, 1 ≤ d ∧ d ≤ C ∧ (d : ℤ) • z ∈ Λ₀ := by
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | hval_eq | hgt
      · refine ⟨j₂.1 - j₁.1, by omega, by omega, ?_⟩
        have hcast : ((j₂.1 - j₁.1 : ℕ) : ℤ) • z =
            ((j₂.1 : ℤ) • z - z_rem ((j₂.1 : ℤ) • z)) -
            ((j₁.1 : ℤ) • z - z_rem ((j₁.1 : ℤ) • z)) := by
          rw [heq_val, Nat.cast_sub (le_of_lt hlt), sub_zsmul]
          abel
        rw [hcast]
        exact submod_sub Λ₀ (hz_sub_mem _) (hz_sub_mem _)
      · exact (hne (Fin.ext hval_eq)).elim
      · refine ⟨j₁.1 - j₂.1, by omega, by omega, ?_⟩
        have hcast : ((j₁.1 - j₂.1 : ℕ) : ℤ) • z =
            ((j₁.1 : ℤ) • z - z_rem ((j₁.1 : ℤ) • z)) -
            ((j₂.1 : ℤ) • z - z_rem ((j₂.1 : ℤ) • z)) := by
          rw [heq_val, Nat.cast_sub (le_of_lt hgt), sub_zsmul]
          abel
        rw [hcast]
        exact submod_sub Λ₀ (hz_sub_mem _) (hz_sub_mem _)
    rcases hwlog with ⟨d, hd1, hdC, hd_mem⟩
    have hdvd : d ∣ M := Nat.dvd_factorial (by omega) hdC
    rcases hdvd with ⟨q, hq⟩
    have hMz : (M : ℤ) • z = (q : ℤ) • ((d : ℤ) • z) := by
      rw [hq, Nat.cast_mul, mul_comm, mul_zsmul]
    rw [hMz]
    exact submod_smul Λ₀ (q : ℤ) hd_mem
  have hΛ₀_int : ∀ w ∈ Λ₀, ∀ i : Fin N, ∃ m : ℤ, b.repr w i = (m : ℝ) := by
    rintro _ ⟨c, rfl⟩ i
    refine ⟨c i, ?_⟩
    dsimp [ψ_Z]
    rw [repr_sum_apply]
    have hterm : ∀ x : Fin N, b.repr (c x • b x) i = if x = i then (c i : ℝ) else 0 := by
      intro x
      rw [← intCast_smul_real (c x) (b x), map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hxi : x = i
      · subst hxi; simp
      · simp [Finsupp.single_apply, hxi, Ne.symm hxi]
    simp_rw [hterm]
    simp
  have hcoord_int : ∀ z : Λ, ∀ i : Fin N, ∃ m : ℤ, b.repr ((M : ℝ) • (z : F)) i = (m : ℝ) := by
    intro z i
    have hM_eq : (M : ℝ) • (z : F) = (M : ℤ) • (z : F) := by
      rw [← Int.cast_natCast M, intCast_smul_real]
    rw [hM_eq]
    exact hΛ₀_int ((M : ℤ) • (z : F)) (hM_into (z : F) z.2) i
  let φ_fun : Λ → (Fin N → ℤ) := fun z i => Classical.choose (hcoord_int z i)
  have hφ_spec : ∀ (z : Λ) (i : Fin N), (φ_fun z i : ℝ) = b.repr ((M : ℝ) • (z : F)) i :=
    fun z i => (Classical.choose_spec (hcoord_int z i)).symm
  let φ : Λ →ₗ[ℤ] (Fin N → ℤ) :=
    { toFun := φ_fun
      map_add' := fun x y => by
        ext i
        apply Int.cast_injective (α := ℝ)
        push_cast
        simp [hφ_spec, smul_add]
      map_smul' := fun c x => by
        ext i
        apply Int.cast_injective (α := ℝ)
        push_cast
        have hsmul : ((c • x : Λ) : F) = (c : ℝ) • (x : F) := by
          rw [intCast_smul_real]; rfl
        simp only [RingHom.id_apply, id_eq, Pi.smul_apply, smul_eq_mul, Int.cast_mul, hφ_spec, hsmul,
          smul_comm (M : ℝ) (c : ℝ), map_smul, Finsupp.coe_smul] }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hrepr : b.repr ((M : ℝ) • (x : F)) = b.repr ((M : ℝ) • (y : F)) := by
      ext i
      rw [← hφ_spec x i, ← hφ_spec y i]
      exact congr_arg Int.cast (congr_fun hxy i)
    have hsmul_eq : (M : ℝ) • (x : F) = (M : ℝ) • (y : F) := b.repr.injective hrepr
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM_pos)
    have hval_eq : (x : F) = (y : F) := by
      calc (x : F) = (M : ℝ)⁻¹ • ((M : ℝ) • (x : F)) := by rw [inv_smul_smul₀ hM_ne]
        _ = (M : ℝ)⁻¹ • ((M : ℝ) • (y : F)) := by rw [hsmul_eq]
        _ = (y : F) := by rw [inv_smul_smul₀ hM_ne]
    exact Subtype.ext hval_eq
  let L : Submodule ℤ (Fin N → ℤ) := LinearMap.range φ
  have hML : ∀ i : Fin N, (M : ℤ) • (Pi.single i (1 : ℤ) : Fin N → ℤ) ∈ L := by
    intro i
    refine ⟨⟨b i, hb_mem i⟩, ?_⟩
    ext j
    apply Int.cast_injective (α := ℝ)
    change (φ_fun ⟨b i, hb_mem i⟩ j : ℝ) = _
    rw [hφ_spec]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_apply, Finsupp.single_apply, hij, Ne.symm hij]
  rcases zsubmodule_triangular_basis N L M hM_pos hML with ⟨g, hg_mem, hg_tri, hg_pos, hg_span⟩
  let v_sub : Fin N → Λ := fun i => Classical.choose (hg_mem i)
  have hv_spec : ∀ i : Fin N, φ (v_sub i) = g i := fun i => Classical.choose_spec (hg_mem i)
  let v : Fin N → F := fun i => (v_sub i : F)
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hM_smul : ∑ i : Fin N, c i • ((M : ℝ) • v i) = 0 := by
      have h1 : (M : ℝ) • (∑ i : Fin N, c i • v i) = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at h1
      simpa [smul_comm (M : ℝ)] using h1
    have hmat : ∀ j : Fin N, ∑ i : Fin N, c i * (g i j : ℝ) = 0 := by
      intro j
      have hj : b.repr (∑ i : Fin N, c i • ((M : ℝ) • v i)) j = 0 := by
        rw [hM_smul, map_zero, Finsupp.zero_apply]
      rw [repr_sum_apply] at hj
      rw [← hj]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hgi : (g i j : ℝ) = b.repr ((M : ℝ) • v i) j := by
        rw [← hφ_spec (v_sub i) j]
        exact congr_arg Int.cast (congr_fun (hv_spec i).symm j)
      rw [hgi]
    have hrec : ∀ n : ℕ, ∀ j : Fin N, j.1 = n → c j = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro j hjn
        have hsum_j := hmat j
        have hsplit : ∑ i : Fin N, c i * (g i j : ℝ) = c j * (g j j : ℝ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          suffices hzero : ∑ i ∈ Finset.univ.erase j, c i * (g i j : ℝ) = 0 by linarith
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          rcases lt_trichotomy i j with hlt | heq | hgt
          · have hci : c i = 0 := ih i.1 (by rw [← hjn]; exact hlt) i rfl
            simp [hci]
          · exact (hij heq).elim
          · have hgij : g i j = 0 := hg_tri i j hgt
            simp [hgij]
        rw [hsplit] at hsum_j
        have hgjj_ne : (g j j : ℝ) ≠ 0 := by
          exact_mod_cast (ne_of_gt (hg_pos j))
        exact (mul_eq_zero.mp hsum_j).resolve_right hgjj_ne
    intro j
    exact hrec j.1 j rfl
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv_li, Fintype.card_fin, hN]
  let B : Module.Basis (Fin N) ℝ F := Module.Basis.mk hv_li hspan_v.ge
  have hB_eq : ∀ i : Fin N, B i = v i := fun i => Module.Basis.mk_apply hv_li hspan_v.ge i
  refine ⟨B, fun i => by rw [hB_eq]; exact (v_sub i).2, ?_⟩
  intro z hz
  rcases hg_span (φ ⟨z, hz⟩) ⟨⟨z, hz⟩, rfl⟩ with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hφ_eq : φ ⟨z, hz⟩ = φ (∑ i : Fin N, k i • v_sub i) := by
    rw [hk, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, hv_spec i]
  have hsub_eq : (⟨z, hz⟩ : Λ) = ∑ i : Fin N, k i • v_sub i := hφ_inj hφ_eq
  have hval_eq : z = Λ.subtype (∑ i : Fin N, k i • v_sub i) := congr_arg Subtype.val hsub_eq
  rw [hval_eq, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (((k i • v_sub i : Λ) : F)) = (k i : ℝ) • B i
  rw [hB_eq, intCast_smul_real]
  rfl

private lemma short_dual {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {N : ℕ} {h : ℝ}
    (hh : 0 < h) (hN : Module.finrank ℝ F = N) (hN_pos : 1 ≤ N)
    (Λ : Submodule ℤ F) (hspan : Submodule.span ℝ (Λ : Set F) = ⊤)
    (hshort : ∀ v ∈ Λ, v ≠ 0 → 2 * (N : ℝ) < ‖v‖ * h) :
    ∃ y : F, y ≠ 0 ∧ (∀ z ∈ Λ, ∃ k : ℤ, inner ℝ y z = k) ∧ ‖y‖ ≤ h := by
  rcases exists_zbasis_rbasis hh hN hN_pos Λ hspan hshort with ⟨B, hB_mem, hB_span⟩
  let e : OrthonormalBasis (Fin N) ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (finCongr hN)
  let A : Matrix (Fin N) (Fin N) ℝ := fun i k => inner ℝ (B i) (e k)
  let M₂ : Matrix (Fin N) (Fin N) ℝ := fun i k => B.repr (e k) i
  have hAT_M₂ : Aᵀ * M₂ = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    dsimp only [A, M₂]
    have hl : e l = ∑ i : Fin N, (B.repr (e l) i) • B i := (B.sum_repr (e l)).symm
    have hinner : inner ℝ (e k) (e l) = ∑ i : Fin N, inner ℝ (B i) (e k) * B.repr (e l) i := by
      conv_lhs => rw [hl]
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [real_inner_smul_right, real_inner_comm (e k) (B i)]
      ring
    rw [← hinner, orthonormal_iff_ite.mp e.orthonormal]
  have hM₂_AT : M₂ * Aᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    dsimp only [A, M₂]
    have hj : B j = ∑ k : Fin N, (e.toBasis.repr (B j) k) • e k := (e.toBasis.sum_repr (B j)).symm
    have hrepr : B.repr (B j) i = ∑ k : Fin N, B.repr (e k) i * inner ℝ (B j) (e k) := by
      conv_lhs => rw [hj]
      rw [repr_sum_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, orthonormal_repr_apply,
        real_inner_comm (e k) (B j)]
      ring
    rw [← hrepr]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Finsupp.single_apply, hij, Ne.symm hij]
  have hA_M₂T : A * M₂ᵀ = 1 := by
    have h1 := congr_arg Matrix.transpose hM₂_AT
    simpa using h1
  have hM₂T_A : M₂ᵀ * A = 1 := by
    have h1 := congr_arg Matrix.transpose hAT_M₂
    simpa using h1
  have hdet_prod : |A.det| * |M₂.det| = 1 := by
    have h1 : (Aᵀ * M₂).det = 1 := by rw [hAT_M₂, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    rw [← abs_mul, h1, abs_one]
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_rpos
  let r₁ : ℝ := 2 * Real.sqrt (N : ℝ) / h
  let r₂ : ℝ := h / Real.sqrt (N : ℝ)
  have hr₁_pos : 0 < r₁ := div_pos (by positivity) hh
  have hr₂_pos : 0 < r₂ := div_pos hh hsqrt_pos
  have hr_mul : r₁ * r₂ = 2 := by
    dsimp [r₁, r₂]
    field_simp [ne_of_gt hh, ne_of_gt hsqrt_pos]
  let Box₁ : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Ioo (0 : ℝ) r₁)
  let S₁ : Set (Fin N → ℝ) := (Matrix.toLin' M₂) '' Box₁
  have hS₁_eq : S₁ = (Matrix.toLin' Aᵀ) ⁻¹' Box₁ := by
    ext y
    simp only [S₁, Set.mem_image, Set.mem_preimage, Matrix.toLin'_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [Matrix.mulVec_mulVec, hAT_M₂, Matrix.one_mulVec]
    · intro hy
      refine ⟨Aᵀ.mulVec y, hy, ?_⟩
      rw [Matrix.mulVec_mulVec, hM₂_AT, Matrix.one_mulVec]
  have hS₁_meas : MeasurableSet S₁ := by
    rw [hS₁_eq]
    have hopen_box : IsOpen Box₁ := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    exact (hopen_box.preimage (Matrix.toLin' Aᵀ).continuous_of_finiteDimensional).measurableSet
  have hS₁_vol : volume S₁ = ENNReal.ofReal (|M₂.det| * r₁ ^ N) := by
    dsimp [S₁]
    rw [MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin']
    have hbox_vol : volume Box₁ = ENNReal.ofReal (r₁ ^ N) := by
      rw [MeasureTheory.volume_pi_pi]
      simp [Real.volume_Ioo, ENNReal.ofReal_pow (le_of_lt hr₁_pos)]
    rw [hbox_vol, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have hS₁_le : |M₂.det| * r₁ ^ N ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hvol_gt : (1 : ENNReal) < volume S₁ := by
      rw [hS₁_vol, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt
    rcases blichfeldt hS₁_meas hvol_gt with ⟨u₁, hu₁, u₂, hu₂, hne, hint⟩
    rcases hu₁ with ⟨w₁, hw₁, rfl⟩
    rcases hu₂ with ⟨w₂, hw₂, rfl⟩
    have hw_ne : w₁ ≠ w₂ := fun h => hne (by rw [h])
    let v : F := ∑ k : Fin N, (w₁ k - w₂ k) • e k
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hw_ne
      ext k
      have hk : inner ℝ (e k) v = w₁ k - w₂ k :=
        orthonormal_inner_coord e (fun j => w₁ j - w₂ j) k
      rw [hv0, inner_zero_right] at hk
      linarith
    have hv_repr : ∀ i : Fin N, B.repr v i = (Matrix.toLin' M₂ w₁ - Matrix.toLin' M₂ w₂) i := by
      intro i
      rw [Pi.sub_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]
      dsimp only [v, Matrix.mulVec, dotProduct, M₂]
      rw [repr_sum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hv_mem : v ∈ Λ := by
      rw [← B.sum_repr v]
      refine submod_sum Λ Finset.univ _ (fun i _ => ?_)
      rcases hint i with ⟨m, hm⟩
      have hi : B.repr v i = (m : ℝ) := by
        rw [hv_repr i]
        exact hm
      rw [hi, intCast_smul_real]
      exact submod_smul Λ m (hB_mem i)
    have hv_norm_sq : ‖v‖ ^ 2 ≤ (2 * (N : ℝ) / h) ^ 2 := by
      rw [orthonormal_norm_sq_sum e (fun k => w₁ k - w₂ k)]
      have hterm : ∀ k : Fin N, (w₁ k - w₂ k) ^ 2 ≤ r₁ ^ 2 := by
        intro k
        have h1 := hw₁ k (Set.mem_univ k)
        have h2 := hw₂ k (Set.mem_univ k)
        have habs : |w₁ k - w₂ k| ≤ r₁ := by
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        exact sq_le_sq.mpr (by rwa [abs_of_pos hr₁_pos])
      calc ∑ k : Fin N, (w₁ k - w₂ k) ^ 2
          ≤ ∑ _ : Fin N, r₁ ^ 2 := Finset.sum_le_sum (fun k _ => hterm k)
        _ = (N : ℝ) * r₁ ^ 2 := by simp
        _ = (2 * (N : ℝ) / h) ^ 2 := by
            dsimp [r₁]
            have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hN_rpos)
            field_simp [ne_of_gt hh]
            ring_nf
            rw [hsq]
    have hv_norm : ‖v‖ ≤ 2 * (N : ℝ) / h :=
      le_of_sq_le_sq_nonneg (by positivity) hv_norm_sq
    have hv_mul : ‖v‖ * h ≤ 2 * (N : ℝ) := by
      calc ‖v‖ * h ≤ (2 * (N : ℝ) / h) * h := mul_le_mul_of_nonneg_right hv_norm (le_of_lt hh)
        _ = 2 * (N : ℝ) := div_mul_cancel₀ _ (ne_of_gt hh)
    linarith [hshort v hv_mem hv_ne]
  let Box₂ : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) r₂)
  let S₂ : Set (Fin N → ℝ) := (Matrix.toLin' A) '' Box₂
  have hS₂_eq : S₂ = (Matrix.toLin' M₂ᵀ) ⁻¹' Box₂ := by
    ext y
    simp only [S₂, Set.mem_image, Set.mem_preimage, Matrix.toLin'_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [Matrix.mulVec_mulVec, hM₂T_A, Matrix.one_mulVec]
    · intro hy
      refine ⟨M₂ᵀ.mulVec y, hy, ?_⟩
      rw [Matrix.mulVec_mulVec, hA_M₂T, Matrix.one_mulVec]
  have hS₂_meas : MeasurableSet S₂ := by
    rw [hS₂_eq]
    have hclosed_box : IsClosed Box₂ := isClosed_set_pi (fun _ _ => isClosed_Icc)
    exact (hclosed_box.preimage (Matrix.toLin' M₂ᵀ).continuous_of_finiteDimensional).measurableSet
  have hS₂_vol : volume S₂ = ENNReal.ofReal (|A.det| * r₂ ^ N) := by
    dsimp [S₂]
    rw [MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin']
    have hbox_vol : volume Box₂ = ENNReal.ofReal (r₂ ^ N) := by
      rw [MeasureTheory.volume_pi_pi]
      simp [Real.volume_Icc, ENNReal.ofReal_pow (le_of_lt hr₂_pos)]
    rw [hbox_vol, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have hS₂_gt : 1 < |A.det| * r₂ ^ N := by
    have hprod : (|M₂.det| * r₁ ^ N) * (|A.det| * r₂ ^ N) = (2 : ℝ) ^ N := by
      calc (|M₂.det| * r₁ ^ N) * (|A.det| * r₂ ^ N)
          = (|A.det| * |M₂.det|) * (r₁ * r₂) ^ N := by
              rw [mul_pow]; ring
        _ = 1 * (2 : ℝ) ^ N := by rw [hdet_prod, hr_mul]
        _ = (2 : ℝ) ^ N := one_mul _
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨n, rfl⟩
      rw [pow_succ']
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    have hnonneg : 0 ≤ |A.det| * r₂ ^ N := mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hr₂_pos) _)
    have hle_prod : (|M₂.det| * r₁ ^ N) * (|A.det| * r₂ ^ N) ≤ 1 * (|A.det| * r₂ ^ N) :=
      mul_le_mul_of_nonneg_right hS₁_le hnonneg
    linarith
  have hvol₂_gt : (1 : ENNReal) < volume S₂ := by
    rw [hS₂_vol, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hS₂_gt
  rcases blichfeldt hS₂_meas hvol₂_gt with ⟨u₁, hu₁, u₂, hu₂, hne, hint⟩
  rcases hu₁ with ⟨w₁, hw₁, rfl⟩
  rcases hu₂ with ⟨w₂, hw₂, rfl⟩
  have hw_ne : w₁ ≠ w₂ := fun h => hne (by rw [h])
  let y : F := ∑ k : Fin N, (w₁ k - w₂ k) • e k
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hw_ne
    ext k
    have hk : inner ℝ (e k) y = w₁ k - w₂ k :=
      orthonormal_inner_coord e (fun j => w₁ j - w₂ j) k
    rw [hy0, inner_zero_right] at hk
    linarith
  have hy_B : ∀ i : Fin N, ∃ m : ℤ, inner ℝ y (B i) = (m : ℝ) := by
    intro i
    rcases hint i with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [real_inner_comm]
    dsimp only [y]
    rw [inner_sum]
    have hval : ∑ k : Fin N, inner ℝ (B i) ((w₁ k - w₂ k) • e k) =
        (Matrix.toLin' A w₁) i - (Matrix.toLin' A w₂) i := by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
      dsimp only [Matrix.mulVec, dotProduct, A]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [real_inner_smul_right]
      ring
    rw [hval, hm]
  have hy_dual : ∀ z ∈ Λ, ∃ k : ℤ, inner ℝ y z = (k : ℝ) := by
    intro z hz
    rcases hB_span z hz with ⟨c, rfl⟩
    rw [inner_sum]
    choose m hm using hy_B
    refine ⟨∑ i : Fin N, c i * m i, ?_⟩
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_right, hm i]
  have hy_norm_sq : ‖y‖ ^ 2 ≤ h ^ 2 := by
    rw [orthonormal_norm_sq_sum e (fun k => w₁ k - w₂ k)]
    have hterm : ∀ k : Fin N, (w₁ k - w₂ k) ^ 2 ≤ r₂ ^ 2 := by
      intro k
      have h1 := hw₁ k (Set.mem_univ k)
      have h2 := hw₂ k (Set.mem_univ k)
      have habs : |w₁ k - w₂ k| ≤ r₂ := by
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      exact sq_le_sq.mpr (by rwa [abs_of_pos hr₂_pos])
    calc ∑ k : Fin N, (w₁ k - w₂ k) ^ 2
        ≤ ∑ _ : Fin N, r₂ ^ 2 := Finset.sum_le_sum (fun k _ => hterm k)
      _ = (N : ℝ) * r₂ ^ 2 := by simp
      _ = h ^ 2 := by
          dsimp [r₂]
          rw [div_pow, Real.sq_sqrt (le_of_lt hN_rpos), mul_div_cancel₀ _ (ne_of_gt hN_rpos)]
  have hy_norm : ‖y‖ ≤ h :=
    le_of_sq_le_sq_nonneg (le_of_lt hh) hy_norm_sq
  exact ⟨y, hy_ne, hy_dual, hy_norm⟩

private lemma primitive_dual {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {h : ℝ} (Λ : Submodule ℤ F)
    (hspan : Submodule.span ℝ (Λ : Set F) = ⊤)
    {y : F} (hy_ne : y ≠ 0) (hy_dual : ∀ z ∈ Λ, ∃ k : ℤ, inner ℝ y z = k)
    (hy_norm : ‖y‖ ≤ h) :
    ∃ (w z₀ : F), w ≠ 0 ∧ z₀ ∈ Λ ∧ inner ℝ w z₀ = 1 ∧
      (∀ z ∈ Λ, ∃ k : ℤ, inner ℝ w z = k) ∧ ‖w‖ ≤ h := by
  classical
  have hex_nz : ∃ z₁ ∈ Λ, inner ℝ y z₁ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hsub : (Λ : Set F) ⊆ ((Submodule.span ℝ ({y} : Set F))ᗮ : Set F) := by
      intro z hz
      exact (mem_orth_singleton_iff y z).mpr (hall z hz)
    have htop : (⊤ : Submodule ℝ F) ≤ (Submodule.span ℝ ({y} : Set F))ᗮ := by
      rw [← hspan]
      exact Submodule.span_le.mpr hsub
    have hy_orth : y ∈ (Submodule.span ℝ ({y} : Set F))ᗮ := htop Submodule.mem_top
    have hyy : inner ℝ y y = 0 := (mem_orth_singleton_iff y y).mp hy_orth
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hyy
    exact hy_ne hyy
  rcases hex_nz with ⟨z₁, hz₁_mem, hz₁_ne⟩
  have hex_pos : ∃ k : ℕ, 0 < k ∧ ∃ z ∈ Λ, inner ℝ y z = (k : ℝ) := by
    rcases hy_dual z₁ hz₁_mem with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := by
      intro hm0
      apply hz₁_ne
      simp [hm, hm0]
    rcases lt_or_gt_of_ne hm_ne with hneg | hpos
    · refine ⟨(-m).toNat, by omega, -z₁, submod_neg Λ hz₁_mem, ?_⟩
      have hcast : (((-m).toNat : ℕ) : ℝ) = ((-m : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
      rw [inner_neg_right, hm, hcast]
      push_cast
      ring
    · refine ⟨m.toNat, by omega, z₁, hz₁_mem, ?_⟩
      have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
      rw [hm, hcast]
  let k₀ : ℕ := Nat.find hex_pos
  have hk₀_pos : 0 < k₀ := (Nat.find_spec hex_pos).1
  rcases (Nat.find_spec hex_pos).2 with ⟨z₀, hz₀_mem, hz₀_val⟩
  have hk₀_rpos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀_pos
  let w : F := (k₀ : ℝ)⁻¹ • y
  refine ⟨w, z₀, ?_, hz₀_mem, ?_, ?_, ?_⟩
  · exact smul_ne_zero (inv_ne_zero (ne_of_gt hk₀_rpos)) hy_ne
  · dsimp [w]
    rw [real_inner_smul_left, hz₀_val, inv_mul_cancel₀ (ne_of_gt hk₀_rpos)]
  · intro z hz
    rcases hy_dual z hz with ⟨m, hm⟩
    rcases int_div_mod m hk₀_pos with ⟨q, r, hr_nonneg, hr_lt, hdiv_eq⟩
    have hr0 : r = 0 := by
      by_contra hr_ne
      let z' : F := z - q • z₀
      have hz'_mem : z' ∈ Λ := submod_sub Λ hz (submod_smul Λ q hz₀_mem)
      have hz'_val : inner ℝ y z' = (r : ℝ) := by
        dsimp [z']
        rw [← intCast_smul_real q z₀, inner_sub_right, real_inner_smul_right, hm, hz₀_val]
        have hcast : (k₀ : ℝ) * (q : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hdiv_eq
        linarith
      have htoNat_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
      have htoNat_pos : 0 < r.toNat := by omega
      have htoNat_lt : r.toNat < k₀ := by omega
      exact Nat.find_min hex_pos htoNat_lt ⟨htoNat_pos, z', hz'_mem, by
        rw [hz'_val]
        exact_mod_cast htoNat_eq.symm⟩
    have hm_eq : (m : ℝ) = (k₀ : ℝ) * (q : ℝ) := by
      rw [hr0, add_zero] at hdiv_eq
      exact_mod_cast hdiv_eq.symm
    refine ⟨q, ?_⟩
    dsimp [w]
    rw [real_inner_smul_left, hm, hm_eq, inv_mul_cancel_left₀ (ne_of_gt hk₀_rpos)]
  · dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk₀_rpos)]
    have hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
    have hinv_le1 : (k₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk₀_ge1
    calc (k₀ : ℝ)⁻¹ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hinv_le1 (norm_nonneg y)
      _ = ‖y‖ := one_mul _
      _ ≤ h := hy_norm

theorem transference_main (h : ℝ) (N : ℕ) (hh : 0 < h) :
    ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
      Module.finrank ℝ F = N →
      ∀ (Λ : Submodule ℤ F) (u : F),
        (∀ y : F, (∀ z ∈ Λ, ∃ n : ℤ, inner ℝ y z = n) → ‖y‖ ^ 2 ≤ N * h ^ 2 →
          ∃ n : ℤ, |inner ℝ y u - n| ≤ 1 / 8) →
        ∃ z ∈ Λ, ‖u - z‖ ^ 2 * h ^ 2 ≤ (N : ℝ) ^ 3 := by
  induction N with
  | zero =>
    intro F _ _ _ hN Λ u _
    haveI : Subsingleton F := Module.finrank_zero_iff.mp hN
    refine ⟨0, submod_zero Λ, ?_⟩
    have hu0 : u - 0 = 0 := Subsingleton.elim _ _
    simp [hu0]
  | succ n ih =>
    intro F _ _ _ hN Λ u hHyp
    classical
    have hN_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    by_cases hspan : Submodule.span ℝ (Λ : Set F) ≠ ⊤
    · -- Case 1: span ℝ Λ ≠ ⊤
      let W : Submodule ℝ F := Submodule.span ℝ (Λ : Set F)
      have hW_orth_ne : Wᗮ ≠ ⊥ := by
        intro hbot
        have hsum := Submodule.finrank_add_finrank_orthogonal W
        have horth0 : Module.finrank ℝ (Wᗮ : Submodule ℝ F) = 0 := by simp [hbot]
        have hW_eq : Module.finrank ℝ W = Module.finrank ℝ F := by omega
        exact hspan (Submodule.eq_top_of_finrank_eq hW_eq)
      rcases (Submodule.ne_bot_iff Wᗮ).mp hW_orth_ne with ⟨v, hv_mem, hv_ne⟩
      have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let e : F := ‖v‖⁻¹ • v
      have he_mem : e ∈ Wᗮ := submod_smul Wᗮ ‖v‖⁻¹ hv_mem
      have he_norm : ‖e‖ = 1 := by
        dsimp [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos),
          inv_mul_cancel₀ (ne_of_gt hv_norm_pos)]
      have he_ne : e ≠ 0 := by
        intro he0
        rw [he0, norm_zero] at he_norm
        norm_num at he_norm
      have he_orth_Λ : ∀ z ∈ Λ, inner ℝ e z = 0 := by
        intro z hz
        rw [real_inner_comm]
        exact he_mem z (Submodule.subset_span hz)
      let H : Submodule ℝ F := (Submodule.span ℝ ({e} : Set F))ᗮ
      have hH_dim : Module.finrank ℝ H = n := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({e} : Set F))
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({e} : Set F)) = 1 :=
          finrank_span_singleton he_ne
        rw [h1, hN] at hsum
        change Module.finrank ℝ (Submodule.span ℝ ({e} : Set F))ᗮ = n
        omega
      have hΛ_in_H : ∀ z ∈ Λ, z ∈ H := fun z hz =>
        (mem_orth_singleton_iff e z).mpr (he_orth_Λ z hz)
      let Λ_H : Submodule ℤ H := Λ.comap (H.subtype.restrictScalars ℤ)
      let ue : ℝ := inner ℝ e u
      have hue_bound : |ue| * h ≤ 1 / 8 := by
        by_contra hgt
        push_neg at hgt
        by_cases hlt_half : |ue| * h < 1 / 2
        · let y : F := h • e
          have hy_dual : ∀ z ∈ Λ, ∃ m : ℤ, inner ℝ y z = m := fun z hz =>
            ⟨0, by simp [y, real_inner_smul_left, he_orth_Λ z hz]⟩
          have hy_norm : ‖y‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
            dsimp [y]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, he_norm, mul_one]
            simpa using mul_le_mul_of_nonneg_right hN_ge1 (sq_nonneg h)
          rcases hHyp y hy_dual hy_norm with ⟨m, hm⟩
          have hyu : inner ℝ y u = h * ue := by
            dsimp [y, ue]
            rw [real_inner_smul_left]
          rw [hyu] at hm
          have habs_hu : |h * ue| < 1 / 2 := by
            rwa [abs_mul, abs_of_pos hh, mul_comm]
          have hm_lt : |(m : ℝ)| < 1 := by
            have h1 : |(m : ℝ)| ≤ |h * ue| + |h * ue - (m : ℝ)| := by
              calc |(m : ℝ)| = |(h * ue) - (h * ue - (m : ℝ))| := by ring_nf
                _ ≤ |h * ue| + |h * ue - (m : ℝ)| := abs_sub _ _
            linarith
          have hm0 : m = 0 := int_eq_zero_of_abs_lt_one hm_lt
          rw [hm0, Int.cast_zero, sub_zero, abs_mul, abs_of_pos hh, mul_comm] at hm
          linarith
        · push_neg at hlt_half
          have hue_pos : 0 < |ue| := by
            by_contra hle
            have h0 : |ue| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg ue)
            rw [h0, zero_mul] at hlt_half
            norm_num at hlt_half
          let t : ℝ := 1 / (2 * |ue|)
          have ht_pos : 0 < t := by positivity
          have ht_le : t ≤ h := by
            dsimp [t]
            calc 1 / (2 * |ue|) ≤ (2 * (|ue| * h)) / (2 * |ue|) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  linarith
              _ = h := by field_simp [ne_of_gt hue_pos]
          let y : F := t • e
          have hy_dual : ∀ z ∈ Λ, ∃ m : ℤ, inner ℝ y z = m := fun z hz =>
            ⟨0, by simp [y, real_inner_smul_left, he_orth_Λ z hz]⟩
          have hy_norm : ‖y‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
            dsimp [y]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he_norm, mul_one]
            have htsq : t ^ 2 ≤ h ^ 2 := sq_le_sq_of_nonneg (le_of_lt ht_pos) ht_le
            have h1 : (1 : ℝ) * h ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 :=
              mul_le_mul_of_nonneg_right hN_ge1 (sq_nonneg h)
            linarith
          rcases hHyp y hy_dual hy_norm with ⟨m, hm⟩
          have hyu_abs : |inner ℝ y u| = 1 / 2 := by
            dsimp [y]
            rw [real_inner_smul_left]
            change |t * ue| = 1 / 2
            rw [abs_mul, abs_of_pos ht_pos]
            dsimp [t]
            field_simp [ne_of_gt hue_pos]
          rcases eq_or_eq_neg_of_abs_eq hyu_abs with hyu1 | hyu2
          · rw [hyu1] at hm
            have h2m : |((2 * m - 1 : ℤ) : ℝ)| < 1 := by
              push_cast
              have h1 := abs_le.mp hm
              rw [abs_lt]
              constructor <;> linarith
            have h0 : 2 * m - 1 = 0 := int_eq_zero_of_abs_lt_one h2m
            omega
          · rw [hyu2] at hm
            have h2m : |((2 * m + 1 : ℤ) : ℝ)| < 1 := by
              push_cast
              have h1 := abs_le.mp hm
              rw [abs_lt]
              constructor <;> linarith
            have h0 : 2 * m + 1 = 0 := int_eq_zero_of_abs_lt_one h2m
            omega
      have huH_mem : u - ue • e ∈ H := by
        rw [mem_orth_singleton_iff]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
        dsimp [ue]
        ring
      let u_H : H := ⟨u - ue • e, huH_mem⟩
      have hHyp_H : ∀ y' : H, (∀ z' ∈ Λ_H, ∃ m : ℤ, inner ℝ y' z' = m) →
          ‖y'‖ ^ 2 ≤ (n : ℝ) * h ^ 2 → ∃ m : ℤ, |inner ℝ y' u_H - m| ≤ 1 / 8 := by
        intro y' hy'_dual hy'_norm
        have hy_dual : ∀ z ∈ Λ, ∃ m : ℤ, inner ℝ (y' : F) z = m := by
          intro z hz
          exact hy'_dual ⟨z, hΛ_in_H z hz⟩ hz
        have hy_norm : ‖(y' : F)‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
          have h1 : ‖(y' : F)‖ = ‖y'‖ := rfl
          rw [h1]
          have hle : (n : ℝ) * h ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
            push_cast; linarith [sq_nonneg h]
          exact hy'_norm.trans hle
        have hy'_orth_e : inner ℝ (y' : F) e = 0 := by
          rw [real_inner_comm]
          exact (mem_orth_singleton_iff e (y' : F)).mp y'.2
        have hinner_eq : inner ℝ y' u_H = inner ℝ (y' : F) u := by
          change inner ℝ (y' : F) (u - ue • e) = inner ℝ (y' : F) u
          rw [inner_sub_right, real_inner_smul_right, hy'_orth_e, mul_zero, sub_zero]
        rw [hinner_eq]
        exact hHyp (y' : F) hy_dual hy_norm
      rcases ih hH_dim Λ_H u_H hHyp_H with ⟨z', hz'_mem, hz'_bound⟩
      refine ⟨(z' : F), hz'_mem, ?_⟩
      have hdecomp : u - (z' : F) = ((u_H - z' : H) : F) + ue • e := by
        change u - (z' : F) = (u - ue • e - (z' : F)) + ue • e
        abel
      have horth : inner ℝ ((u_H - z' : H) : F) (ue • e) = 0 := by
        rw [real_inner_smul_right, real_inner_comm,
          (mem_orth_singleton_iff e ((u_H - z' : H) : F)).mp (u_H - z').2, mul_zero]
      rw [hdecomp, pythagoras_real horth, add_mul]
      have hnorm_sub : ‖((u_H - z' : H) : F)‖ = ‖u_H - z'‖ := rfl
      rw [hnorm_sub, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
      have hue_sq : (|ue| * h) ^ 2 ≤ 1 := by
        have h1 : (|ue| * h) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
          sq_le_sq_of_nonneg (mul_nonneg (abs_nonneg ue) (le_of_lt hh)) hue_bound
        linarith
      have hterm2 : |ue| ^ 2 * h ^ 2 ≤ 1 := by
        calc |ue| ^ 2 * h ^ 2 = (|ue| * h) ^ 2 := by ring
          _ ≤ 1 := hue_sq
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq_n : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
      have hcube : ((n : ℝ) + 1) ^ 3 = (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1 := by ring
      push_cast
      linarith
    · push_neg at hspan
      by_cases hex_short : ∃ v₀ ∈ Λ, v₀ ≠ 0 ∧ ‖v₀‖ * h ≤ 2 * ((n + 1 : ℕ) : ℝ)
      · -- Case 2: there exists a nonzero short vector v₀ ∈ Λ
        rcases hex_short with ⟨v₀, hv₀_mem, hv₀_ne, hv₀_short⟩
        have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
        have hv₀_sq_ne : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hv₀_norm_pos)
        let H : Submodule ℝ F := (Submodule.span ℝ ({v₀} : Set F))ᗮ
        have hH_dim : Module.finrank ℝ H = n := by
          have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v₀} : Set F))
          have h1 : Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set F)) = 1 :=
            finrank_span_singleton hv₀_ne
          rw [h1, hN] at hsum
          change Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set F))ᗮ = n
          omega
        have hproj_mem : ∀ x : F, x - (inner ℝ v₀ x / ‖v₀‖ ^ 2) • v₀ ∈ H := by
          intro x
          rw [mem_orth_singleton_iff, inner_sub_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv₀_sq_ne, sub_self]
        let π : F →ₗ[ℝ] H :=
          { toFun := fun x => ⟨x - (inner ℝ v₀ x / ‖v₀‖ ^ 2) • v₀, hproj_mem x⟩
            map_add' := fun x y => by
              ext
              simp only [Submodule.coe_add, inner_add_right]
              rw [add_div, add_smul]
              abel
            map_smul' := fun r x => by
              ext
              simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, real_inner_smul_right]
              rw [mul_div_assoc, mul_smul, smul_sub] }
        let Λ_H : Submodule ℤ H := Λ.map (π.restrictScalars ℤ)
        let u_H : H := π u
        have hHyp_H : ∀ y' : H, (∀ z' ∈ Λ_H, ∃ m : ℤ, inner ℝ y' z' = m) →
            ‖y'‖ ^ 2 ≤ (n : ℝ) * h ^ 2 → ∃ m : ℤ, |inner ℝ y' u_H - m| ≤ 1 / 8 := by
          intro y' hy'_dual hy'_norm
          have hy'_orth : inner ℝ (y' : F) v₀ = 0 := by
            rw [real_inner_comm]
            exact (mem_orth_singleton_iff v₀ (y' : F)).mp y'.2
          have hinner_π : ∀ x : F, inner ℝ y' (π x) = inner ℝ (y' : F) x := by
            intro x
            change inner ℝ (y' : F) (x - (inner ℝ v₀ x / ‖v₀‖ ^ 2) • v₀) = inner ℝ (y' : F) x
            rw [inner_sub_right, real_inner_smul_right, hy'_orth, mul_zero, sub_zero]
          have hy_dual : ∀ z ∈ Λ, ∃ m : ℤ, inner ℝ (y' : F) z = m := by
            intro z hz
            rw [← hinner_π z]
            exact hy'_dual (π z) (Submodule.mem_map_of_mem hz)
          have hy_norm : ‖(y' : F)‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
            have h1 : ‖(y' : F)‖ = ‖y'‖ := rfl
            rw [h1]
            have hle : (n : ℝ) * h ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
              push_cast; linarith [sq_nonneg h]
            exact hy'_norm.trans hle
          rw [hinner_π u]
          exact hHyp (y' : F) hy_dual hy_norm
        rcases ih hH_dim Λ_H u_H hHyp_H with ⟨z', hz'_mem, hz'_bound⟩
        rcases Submodule.mem_map.mp hz'_mem with ⟨z₁, hz₁_mem, hz₁_eq⟩
        let c : ℝ := inner ℝ v₀ (u - z₁) / ‖v₀‖ ^ 2
        let m : ℤ := ⌊c + 1 / 2⌋
        have hcm_abs : |c - (m : ℝ)| ≤ 1 / 2 := by
          have h1 := Int.floor_le (c + 1 / 2)
          have h2 := Int.lt_floor_add_one (c + 1 / 2)
          rw [abs_le]
          constructor <;> linarith
        have hcm_sq : (c - (m : ℝ)) ^ 2 ≤ 1 / 4 := by
          have h1 : |c - (m : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            sq_le_sq_of_nonneg (abs_nonneg _) hcm_abs
          rw [sq_abs] at h1
          linarith
        let z : F := z₁ + m • v₀
        refine ⟨z, submod_add Λ hz₁_mem (submod_smul Λ m hv₀_mem), ?_⟩
        have hπ_diff : ((u_H - z' : H) : F) = (u - z₁) - c • v₀ := by
          have hz₁_eq' : π z₁ = z' := hz₁_eq
          have h1 : u_H - z' = π (u - z₁) := by
            change π u - z' = π (u - z₁)
            rw [← hz₁_eq', ← map_sub]
          rw [h1]
          rfl
        have hdecomp : u - z = ((u_H - z' : H) : F) + (c - (m : ℝ)) • v₀ := by
          dsimp only [z]
          rw [hπ_diff, sub_smul, intCast_smul_real]
          abel
        have horth : inner ℝ ((u_H - z' : H) : F) ((c - (m : ℝ)) • v₀) = 0 := by
          rw [real_inner_smul_right, real_inner_comm,
            (mem_orth_singleton_iff v₀ ((u_H - z' : H) : F)).mp (u_H - z').2, mul_zero]
        rw [hdecomp, pythagoras_real horth, add_mul]
        have hnorm_sub : ‖((u_H - z' : H) : F)‖ = ‖u_H - z'‖ := rfl
        rw [hnorm_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hv₀_sq : ‖v₀‖ ^ 2 * h ^ 2 ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
          calc ‖v₀‖ ^ 2 * h ^ 2 = (‖v₀‖ * h) ^ 2 := by ring
            _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 :=
                sq_le_sq_of_nonneg (mul_nonneg (norm_nonneg v₀) (le_of_lt hh)) hv₀_short
        have hterm2 : (c - (m : ℝ)) ^ 2 * (‖v₀‖ ^ 2 * h ^ 2) ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
          calc (c - (m : ℝ)) ^ 2 * (‖v₀‖ ^ 2 * h ^ 2)
              ≤ (1 / 4) * (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 :=
                mul_le_mul hcm_sq hv₀_sq (by positivity) (by norm_num)
            _ = (((n + 1 : ℕ) : ℝ)) ^ 2 := by ring
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hpoly : (n : ℝ) ^ 3 + ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
          have hsq_n : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
          have hid : ((n : ℝ) + 1) ^ 3 = (n : ℝ) ^ 3 + ((n : ℝ) + 1) ^ 2 + 2 * (n : ℝ) ^ 2 + (n : ℝ) := by ring
          linarith
        have hterm2' : (c - (m : ℝ)) ^ 2 * ‖v₀‖ ^ 2 * h ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
          have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
          rw [← hcast, mul_assoc]
          exact hterm2
        push_cast
        linarith
      · -- Case 3: span ℝ Λ = ⊤ and all nonzero v ∈ Λ satisfy 2*(n+1) < ‖v‖ * h
        push_neg at hex_short
        rcases short_dual hh hN (Nat.succ_pos n) Λ hspan hex_short with
          ⟨y₀, hy₀_ne, hy₀_dual, hy₀_norm⟩
        rcases primitive_dual Λ hspan hy₀_ne hy₀_dual hy₀_norm with
          ⟨w, z₀, hw_ne, hz₀_mem, hwz₀, hw_dual, hw_norm⟩
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hw_pos)
        have hw_norm_N : ‖w‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
          have h1 : ‖w‖ ^ 2 ≤ h ^ 2 := sq_le_sq_of_nonneg (norm_nonneg w) hw_norm
          have h2 : (1 : ℝ) * h ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 :=
            mul_le_mul_of_nonneg_right hN_ge1 (sq_nonneg h)
          linarith
        rcases hHyp w hw_dual hw_norm_N with ⟨m, hm⟩
        let u₁ : F := u - m • z₀
        have hwu₁ : inner ℝ w u₁ = inner ℝ w u - (m : ℝ) := by
          dsimp [u₁]
          rw [← intCast_smul_real m z₀, inner_sub_right, real_inner_smul_right, hwz₀, mul_one]
        have hwu₁_le : |inner ℝ w u₁| ≤ 1 / 8 := by rwa [hwu₁]
        have hmult_le : ∀ k : ℕ, (k : ℝ) * ‖w‖ ≤ h → |(k : ℝ) * inner ℝ w u₁| ≤ 1 / 8 := by
          intro k
          induction k with
          | zero =>
            intro _
            simp
          | succ k ihk =>
            intro hk_le
            have hk_prev : (k : ℝ) * ‖w‖ ≤ h := by
              have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
              calc (k : ℝ) * ‖w‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖w‖ :=
                    mul_le_mul_of_nonneg_right hle (le_of_lt hw_pos)
                _ ≤ h := hk_le
            have hprev_abs := ihk hk_prev
            let yk : F := ((k + 1 : ℕ) : ℝ) • w
            have hyk_dual : ∀ z ∈ Λ, ∃ q : ℤ, inner ℝ yk z = q := by
              intro z hz
              rcases hw_dual z hz with ⟨q, hq⟩
              refine ⟨((k + 1 : ℕ) : ℤ) * q, ?_⟩
              dsimp [yk]
              rw [real_inner_smul_left, hq]
              push_cast
              ring
            have hyk_norm : ‖yk‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
              dsimp [yk]
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (k + 1))]
              have h1 : (((k + 1 : ℕ) : ℝ) * ‖w‖) ^ 2 ≤ h ^ 2 :=
                sq_le_sq_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hw_pos)) hk_le
              have h2 : (1 : ℝ) * h ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 :=
                mul_le_mul_of_nonneg_right hN_ge1 (sq_nonneg h)
              linarith
            rcases hHyp yk hyk_dual hyk_norm with ⟨nk, hnk⟩
            have hyku : inner ℝ yk u =
                ((k + 1 : ℕ) : ℝ) * inner ℝ w u₁ + ((((k + 1 : ℕ) : ℤ) * m : ℤ) : ℝ) := by
              dsimp [yk]
              rw [real_inner_smul_left, hwu₁]
              push_cast
              ring
            let nk' : ℤ := nk - ((k + 1 : ℕ) : ℤ) * m
            have hnk' : |((k + 1 : ℕ) : ℝ) * inner ℝ w u₁ - (nk' : ℝ)| ≤ 1 / 8 := by
              have heq : ((k + 1 : ℕ) : ℝ) * inner ℝ w u₁ - (nk' : ℝ) =
                  inner ℝ yk u - (nk : ℝ) := by
                dsimp only [nk']
                rw [hyku]
                push_cast
                ring
              rwa [heq]
            have hsum_quarter : |((k + 1 : ℕ) : ℝ) * inner ℝ w u₁| ≤ 1 / 4 := by
              have hsplit : ((k + 1 : ℕ) : ℝ) * inner ℝ w u₁ =
                  (k : ℝ) * inner ℝ w u₁ + inner ℝ w u₁ := by push_cast; ring
              rw [hsplit]
              calc |(k : ℝ) * inner ℝ w u₁ + inner ℝ w u₁|
                  ≤ |(k : ℝ) * inner ℝ w u₁| + |inner ℝ w u₁| := abs_add_le _ _
                _ ≤ 1 / 8 + 1 / 8 := by linarith [hprev_abs, hwu₁_le]
                _ = 1 / 4 := by norm_num
            have hnk'_lt1 : |(nk' : ℝ)| < 1 := by
              have h1 : |(nk' : ℝ)| ≤ |((k + 1 : ℕ) : ℝ) * inner ℝ w u₁| +
                  |((k + 1 : ℕ) : ℝ) * inner ℝ w u₁ - (nk' : ℝ)| := by
                calc |(nk' : ℝ)| = |(((k + 1 : ℕ) : ℝ) * inner ℝ w u₁) -
                      (((k + 1 : ℕ) : ℝ) * inner ℝ w u₁ - (nk' : ℝ))| := by ring_nf
                  _ ≤ _ := abs_sub _ _
              linarith
            have hnk'_zero : nk' = 0 := int_eq_zero_of_abs_lt_one hnk'_lt1
            simpa [hnk'_zero] using hnk'
        let K : ℕ := ⌊h / ‖w‖⌋₊
        have hdiv_ge1 : 1 ≤ h / ‖w‖ := by
          calc (1 : ℝ) = ‖w‖ / ‖w‖ := (div_self (ne_of_gt hw_pos)).symm
            _ ≤ h / ‖w‖ := div_le_div_of_nonneg_right hw_norm (le_of_lt hw_pos)
        have hK_le : (K : ℝ) * ‖w‖ ≤ h := by
          have h1 : (K : ℝ) ≤ h / ‖w‖ := Nat.floor_le (by positivity)
          calc (K : ℝ) * ‖w‖ ≤ (h / ‖w‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt hw_pos)
            _ = h := div_mul_cancel₀ h (ne_of_gt hw_pos)
        have hdiv_lt : h / ‖w‖ < (K : ℝ) + 1 := Nat.lt_floor_add_one (h / ‖w‖)
        have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
          have hK_pos : 0 < K := by
            by_contra h0
            have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
            rw [hK0, Nat.cast_zero, zero_add] at hdiv_lt
            linarith
          exact_mod_cast hK_pos
        have hperp_le : (|inner ℝ w u₁| / ‖w‖) * h ≤ 1 / 4 := by
          have hdiv_le2K : h / ‖w‖ ≤ 2 * (K : ℝ) := by linarith
          have hK_bound := hmult_le K hK_le
          have hK_abs : |(K : ℝ) * inner ℝ w u₁| = (K : ℝ) * |inner ℝ w u₁| := by
            rw [abs_mul, abs_of_nonneg (by linarith)]
          rw [hK_abs] at hK_bound
          calc (|inner ℝ w u₁| / ‖w‖) * h
              = |inner ℝ w u₁| * (h / ‖w‖) := by ring
            _ ≤ |inner ℝ w u₁| * (2 * (K : ℝ)) :=
                mul_le_mul_of_nonneg_left hdiv_le2K (abs_nonneg _)
            _ = 2 * ((K : ℝ) * |inner ℝ w u₁|) := by ring
            _ ≤ 2 * (1 / 8) := by linarith
            _ = 1 / 4 := by norm_num
        let H : Submodule ℝ F := (Submodule.span ℝ ({w} : Set F))ᗮ
        have hH_dim : Module.finrank ℝ H = n := by
          have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w} : Set F))
          have h1 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set F)) = 1 :=
            finrank_span_singleton hw_ne
          rw [h1, hN] at hsum
          change Module.finrank ℝ (Submodule.span ℝ ({w} : Set F))ᗮ = n
          omega
        let Λ_H : Submodule ℤ H := Λ.comap (H.subtype.restrictScalars ℤ)
        let cw : ℝ := inner ℝ w u₁ / ‖w‖ ^ 2
        have huH_mem : u₁ - cw • w ∈ H := by
          rw [mem_orth_singleton_iff, inner_sub_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
          dsimp [cw]
          rw [div_mul_cancel₀ _ hw_sq_ne, sub_self]
        let u_H : H := ⟨u₁ - cw • w, huH_mem⟩
        have hHyp_H : ∀ y' : H, (∀ z' ∈ Λ_H, ∃ q : ℤ, inner ℝ y' z' = q) →
            ‖y'‖ ^ 2 ≤ (n : ℝ) * h ^ 2 → ∃ q : ℤ, |inner ℝ y' u_H - q| ≤ 1 / 8 := by
          intro y' hy'_dual hy'_norm
          have hy'_orth : inner ℝ (y' : F) w = 0 := by
            rw [real_inner_comm]
            exact (mem_orth_singleton_iff w (y' : F)).mp y'.2
          let β : ℝ := inner ℝ (y' : F) z₀
          let k₀ : ℤ := ⌊β⌋
          let α_minus : ℝ := (k₀ : ℝ) - β
          let α_plus : ℝ := ((k₀ + 1 : ℤ) : ℝ) - β
          have hβ_lo : (k₀ : ℝ) ≤ β := Int.floor_le β
          have hβ_hi : β < (k₀ : ℝ) + 1 := Int.lt_floor_add_one β
          have hα_minus_nonpos : α_minus ≤ 0 := by dsimp [α_minus]; linarith
          have hα_minus_gt : -1 < α_minus := by dsimp [α_minus]; linarith
          have hα_plus_pos : 0 < α_plus := by dsimp [α_plus]; push_cast; linarith
          have hα_plus_le : α_plus ≤ 1 := by dsimp [α_plus]; push_cast; linarith
          have hα_diff : α_plus - α_minus = 1 := by dsimp [α_plus, α_minus]; push_cast; ring
          have hlift : ∀ (α : ℝ) (k_int : ℤ), α = (k_int : ℝ) - β → |α| ≤ 1 →
              ∃ q : ℤ, |inner ℝ y' u_H + α * inner ℝ w u₁ - (q : ℝ)| ≤ 1 / 8 := by
            intro α k_int hα_eq hα_abs
            let y : F := (y' : F) + α • w
            have hy_dual : ∀ z ∈ Λ, ∃ q : ℤ, inner ℝ y z = q := by
              intro z hz
              rcases hw_dual z hz with ⟨c, hc⟩
              let z' : F := z - c • z₀
              have hz'_mem : z' ∈ Λ := submod_sub Λ hz (submod_smul Λ c hz₀_mem)
              have hz'_H : z' ∈ H := by
                rw [mem_orth_singleton_iff]
                dsimp [z']
                rw [← intCast_smul_real c z₀, inner_sub_right, real_inner_smul_right,
                  hc, hwz₀, mul_one, sub_self]
              rcases hy'_dual ⟨z', hz'_H⟩ hz'_mem with ⟨d, hd⟩
              refine ⟨d + c * k_int, ?_⟩
              have hz_decomp : z = z' + (c : ℝ) • z₀ := by
                dsimp [z']
                rw [intCast_smul_real]
                abel
              dsimp [y]
              rw [inner_add_left, real_inner_smul_left, hc]
              conv_lhs => arg 1; rw [hz_decomp]
              rw [inner_add_right, real_inner_smul_right]
              have hd' : inner ℝ (y' : F) z' = (d : ℝ) := hd
              rw [hd', hα_eq]
              dsimp [β]
              push_cast
              ring
            have hy_norm : ‖y‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * h ^ 2 := by
              dsimp [y]
              have horth_yw : inner ℝ (y' : F) (α • w) = 0 := by
                rw [real_inner_smul_right, hy'_orth, mul_zero]
              rw [pythagoras_real horth_yw, norm_smul, Real.norm_eq_abs]
              have h1 : ‖(y' : F)‖ = ‖y'‖ := rfl
              rw [h1]
              have hα_sq : |α| ^ 2 ≤ 1 := by
                simpa using sq_le_sq_of_nonneg (abs_nonneg α) hα_abs
              have hw_sq : ‖w‖ ^ 2 ≤ h ^ 2 := sq_le_sq_of_nonneg (norm_nonneg w) hw_norm
              have hprod : |α| ^ 2 * ‖w‖ ^ 2 ≤ h ^ 2 := by
                calc |α| ^ 2 * ‖w‖ ^ 2 ≤ 1 * h ^ 2 :=
                      mul_le_mul hα_sq hw_sq (by positivity) (by norm_num)
                  _ = h ^ 2 := one_mul _
              rw [mul_pow]
              push_cast
              linarith
            rcases hHyp y hy_dual hy_norm with ⟨ny, hny⟩
            have hyu : inner ℝ y u =
                inner ℝ y' u_H + α * inner ℝ w u₁ + ((m * k_int : ℤ) : ℝ) := by
              have hu_eq : u = u₁ + (m : ℝ) • z₀ := by
                dsimp [u₁]; rw [intCast_smul_real]; abel
              have hy'u₁ : inner ℝ (y' : F) u₁ = inner ℝ y' u_H := by
                change inner ℝ (y' : F) u₁ = inner ℝ (y' : F) (u₁ - cw • w)
                conv_rhs =>
                  rw [inner_sub_right, real_inner_smul_right, hy'_orth, mul_zero, sub_zero]
              dsimp [y]
              rw [hu_eq, inner_add_right, inner_add_left, inner_add_left, real_inner_smul_right,
                real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
                hy'u₁, hwz₀, hα_eq]
              dsimp [β]
              push_cast
              ring
            refine ⟨ny - m * k_int, ?_⟩
            push_cast
            have heq : inner ℝ y' u_H + α * inner ℝ w u₁ - ((ny : ℝ) - (m : ℝ) * (k_int : ℝ)) =
                inner ℝ y u - (ny : ℝ) := by
              rw [hyu]; push_cast; ring
            rwa [heq]
          have hαm_abs : |α_minus| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          have hαp_abs : |α_plus| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          rcases hlift α_minus k₀ rfl hαm_abs with ⟨qm, hqm⟩
          rcases hlift α_plus (k₀ + 1) rfl hαp_abs with ⟨qp, hqp⟩
          let r : ℝ := inner ℝ y' u_H
          let δ : ℝ := inner ℝ w u₁
          have hdiff_pts : |(r + α_plus * δ) - (r + α_minus * δ)| ≤ 1 / 8 := by
            have heq : (r + α_plus * δ) - (r + α_minus * δ) = δ := by
              calc (r + α_plus * δ) - (r + α_minus * δ) = (α_plus - α_minus) * δ := by ring
                _ = 1 * δ := by rw [hα_diff]
                _ = δ := one_mul _
            rw [heq]
            exact hwu₁_le
          have hq_diff_lt1 : |((qp - qm : ℤ) : ℝ)| < 1 := by
            push_cast
            have h1 : |(qp : ℝ) - (qm : ℝ)| ≤
                |(r + α_plus * δ) - (qp : ℝ)| + |(r + α_plus * δ) - (r + α_minus * δ)| +
                |(r + α_minus * δ) - (qm : ℝ)| := by
              calc |(qp : ℝ) - (qm : ℝ)|
                  = |((qp : ℝ) - (r + α_plus * δ)) + (((r + α_plus * δ) - (r + α_minus * δ)) +
                      ((r + α_minus * δ) - (qm : ℝ)))| := by ring_nf
                _ ≤ |(qp : ℝ) - (r + α_plus * δ)| + |((r + α_plus * δ) - (r + α_minus * δ)) +
                      ((r + α_minus * δ) - (qm : ℝ))| := abs_add_le _ _
                _ ≤ |(qp : ℝ) - (r + α_plus * δ)| + (|(r + α_plus * δ) - (r + α_minus * δ)| +
                      |(r + α_minus * δ) - (qm : ℝ)|) := by
                    linarith [abs_add_le ((r + α_plus * δ) - (r + α_minus * δ))
                      ((r + α_minus * δ) - (qm : ℝ))]
                _ = |(r + α_plus * δ) - (qp : ℝ)| + |(r + α_plus * δ) - (r + α_minus * δ)| +
                      |(r + α_minus * δ) - (qm : ℝ)| := by
                    rw [abs_sub_comm (qp : ℝ) (r + α_plus * δ)]
                    ring
            dsimp only [r, δ] at h1 hdiff_pts
            linarith [hqm, hqp, hdiff_pts, h1]
          have hqp_eq_qm : qp = qm := sub_eq_zero.mp (int_eq_zero_of_abs_lt_one hq_diff_lt1)
          rw [hqp_eq_qm] at hqp
          refine ⟨qm, ?_⟩
          have hconv : r - (qm : ℝ) =
              α_plus * ((r + α_minus * δ) - (qm : ℝ)) +
              (-α_minus) * ((r + α_plus * δ) - (qm : ℝ)) := by
            calc r - (qm : ℝ)
                = (α_plus - α_minus) * (r - (qm : ℝ)) := by rw [hα_diff, one_mul]
              _ = α_plus * ((r + α_minus * δ) - (qm : ℝ)) +
                  (-α_minus) * ((r + α_plus * δ) - (qm : ℝ)) := by ring
          change |r - (qm : ℝ)| ≤ 1 / 8
          rw [hconv]
          calc |α_plus * ((r + α_minus * δ) - (qm : ℝ)) +
                (-α_minus) * ((r + α_plus * δ) - (qm : ℝ))|
              ≤ |α_plus * ((r + α_minus * δ) - (qm : ℝ))| +
                |(-α_minus) * ((r + α_plus * δ) - (qm : ℝ))| := abs_add_le _ _
            _ = α_plus * |(r + α_minus * δ) - (qm : ℝ)| +
                (-α_minus) * |(r + α_plus * δ) - (qm : ℝ)| := by
                rw [abs_mul, abs_mul, abs_of_pos hα_plus_pos,
                  abs_of_nonneg (by linarith : 0 ≤ -α_minus)]
            _ ≤ α_plus * (1 / 8) + (-α_minus) * (1 / 8) := by
                have hle1 : α_plus * |(r + α_minus * δ) - (qm : ℝ)| ≤ α_plus * (1 / 8) :=
                  mul_le_mul_of_nonneg_left hqm (le_of_lt hα_plus_pos)
                have hle2 : (-α_minus) * |(r + α_plus * δ) - (qm : ℝ)| ≤ (-α_minus) * (1 / 8) :=
                  mul_le_mul_of_nonneg_left hqp (by linarith)
                linarith
            _ = (α_plus - α_minus) * (1 / 8) := by ring
            _ = 1 / 8 := by rw [hα_diff, one_mul]
        rcases ih hH_dim Λ_H u_H hHyp_H with ⟨z', hz'_mem, hz'_bound⟩
        let z : F := (z' : F) + m • z₀
        refine ⟨z, submod_add Λ hz'_mem (submod_smul Λ m hz₀_mem), ?_⟩
        have hdecomp : u - z = ((u_H - z' : H) : F) + cw • w := by
          change u - ((z' : F) + m • z₀) = ((u - m • z₀ - cw • w) - (z' : F)) + cw • w
          abel
        have horth : inner ℝ ((u_H - z' : H) : F) (cw • w) = 0 := by
          rw [real_inner_smul_right, real_inner_comm,
            (mem_orth_singleton_iff w ((u_H - z' : H) : F)).mp (u_H - z').2, mul_zero]
        rw [hdecomp, pythagoras_real horth, add_mul]
        have hnorm_sub : ‖((u_H - z' : H) : F)‖ = ‖u_H - z'‖ := rfl
        rw [hnorm_sub, norm_smul, Real.norm_eq_abs]
        have hcw_norm : |cw| * ‖w‖ * h ≤ 1 / 4 := by
          have hcw_abs : |cw| * ‖w‖ = |inner ℝ w u₁| / ‖w‖ := by
            dsimp [cw]
            rw [abs_div, abs_pow, abs_of_pos hw_pos]
            field_simp [ne_of_gt hw_pos]
          rwa [hcw_abs]
        have hterm2 : (|cw| * ‖w‖) ^ 2 * h ^ 2 ≤ 1 := by
          have h0 : 0 ≤ |cw| * ‖w‖ * h :=
            mul_nonneg (mul_nonneg (abs_nonneg cw) (le_of_lt hw_pos)) (le_of_lt hh)
          have h1 : (|cw| * ‖w‖ * h) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
            sq_le_sq_of_nonneg h0 hcw_norm
          calc (|cw| * ‖w‖) ^ 2 * h ^ 2 = (|cw| * ‖w‖ * h) ^ 2 := by ring
            _ ≤ (1 / 4 : ℝ) ^ 2 := h1
            _ ≤ 1 := by norm_num
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsq_n : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
        have hcube : ((n : ℝ) + 1) ^ 3 = (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1 := by ring
        push_cast
        linarith

end BsdClosureTransferenceMain

theorem Conjectures.Bsd.ClosureTransferenceMain : (by classical exact ∀ (h : ℝ) (N : ℕ), 0 < h → ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F], Module.finrank ℝ F = N → ∀ (Λ : Submodule ℤ F) (u : F), (∀ y : F, (∀ z ∈ Λ, ∃ n : ℤ, inner ℝ y z = n) → ‖y‖^2 ≤ N * h^2 → ∃ n : ℤ, |inner ℝ y u - n| ≤ 1/8) → ∃ z ∈ Λ, ‖u - z‖^2 * h^2 ≤ (N:ℝ)^3) := by
  intro h N hh F _ _ _ hN Λ u hHyp
  exact BsdClosureTransferenceMain.transference_main h N hh hN Λ u hHyp
