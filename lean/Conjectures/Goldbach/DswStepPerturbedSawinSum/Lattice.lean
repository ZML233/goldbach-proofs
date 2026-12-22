import Conjectures.Goldbach.DswStepPerturbedSawinSum.Theta
import Mathlib

/- WordWalk -/
section
open Equiv Dwork
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {D S K : Type} {p n : ℕ} [Fact p.Prime]

def Walk (R : ℕ → D → S → S → Prop) {n : ℕ} (k : Fin n → D) (y x : S) : Prop :=
  ∃ L : ℕ → S, L 0 = x ∧ L n = y ∧ ∀ t : Fin n, R t.val (k t) (L (t.val + 1)) (L t.val)

def Forward (R : ℕ → D → S → S → Prop) : Prop :=
  ∀ t d y y' x, R t d y x → R t d y' x → y = y'

variable {R : ℕ → D → S → S → Prop}

lemma walk_nil (k : Fin 0 → D) (y x : S) : Walk R k y x ↔ y = x := by
  refine ⟨fun ⟨_, hx, hy, _⟩ => hy.symm.trans hx, ?_⟩
  intro he
  exact ⟨fun _ => x, rfl, he.symm, fun t => Fin.elim0 t⟩

lemma Walk.unique (hr : Forward R) {k : Fin n → D} {x y z : S}
    (hy : Walk R k y x) (hz : Walk R k z x) : y = z := by
  obtain ⟨L, hL, eL, wL⟩ := hy
  obtain ⟨M, hM, eM, wM⟩ := hz
  have he (i : ℕ) (hi : i ≤ n) : L i = M i := by
    induction i with
    | zero => exact hL.trans hM.symm
    | succ i ih =>
      have hm := wM ⟨i, hi⟩
      change R i (k ⟨i, hi⟩) (M (i+1)) (M i) at hm
      rw [← ih (Nat.le_of_succ_le hi)] at hm
      exact hr _ _ _ _ _ (wL ⟨i, hi⟩) hm
  exact eL.symm.trans ((he n le_rfl).trans eM)

lemma walk_succ (k : Fin (n + 1) → D) (y x : S) :
    Walk R k y x ↔ ∃ z, R n (k (Fin.last n)) y z ∧ Walk R (fun t : Fin n => k t.castSucc) z x := by
  constructor
  · rintro ⟨L, hx, hy, H⟩
    refine ⟨L n, ?_, L, hx, rfl, fun t => H t.castSucc⟩
    rw [← hy]
    exact H (Fin.last n)
  · rintro ⟨z, hz, L, hx, he, H⟩
    let M (i : ℕ) := if i ≤ n then L i else y
    refine ⟨M, by simp [M, hx], by simp [M], ?_⟩
    intro t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simpa [M, he] using hz
    · simpa only [Fin.val_castSucc, M, Nat.succ_le_of_lt i.isLt, i.isLt.le, ite_true]
        using H i

def pathWeight (F : ℕ → D → ℂ_[p]) {n : ℕ} (k : Fin n → D) :=
  ∏ t : Fin n, F t.val (k t)

lemma pathWeight_snoc (F : ℕ → D → ℂ_[p]) (d : D) (k : Fin n → D) :
    pathWeight F (Fin.snoc k d : Fin (n + 1) → D) = F n d * pathWeight F k := by
  rw [pathWeight, Fin.prod_univ_castSucc, mul_comm]
  simp only [Fin.snoc_last, Fin.val_last, Fin.snoc_castSucc, Fin.val_castSucc, pathWeight]

lemma sum_partition [Nonempty S] (P : S → K → Prop)
    (hu : ∀ s t k, P s k → P t k → s = t)
    (W : K → ℂ_[p]) (hw : Summable W) (v : S → ℂ_[p])
    (hv : ∀ s, HasSum (fun k => if P s k then W k else 0) (v s)) :
    HasSum (fun k => if ∃ s, P s k then W k else 0) (∑' s, v s) := by
  let f (k : K) := if e : ∃ s, P s k then e.choose else Classical.arbitrary S
  let g (k : K) := if ∃ s, P s k then W k else 0
  have hg : Summable g := hw.indicator {k | ∃ s, P s k}
  have he (s : S) : (∑' k : f ⁻¹' {s}, g k) = v s := by
    rw [tsum_subtype, ← (hv s).tsum_eq]
    refine tsum_congr fun k => ?_
    by_cases h : ∃ s, P s k
    · have hs : P s k ↔ h.choose = s :=
        ⟨fun e => hu _ _ _ h.choose_spec e, fun e => e ▸ h.choose_spec⟩
      simp [Set.indicator, f, g, h, hs]
    · have hn : ¬ P s k := fun e => h ⟨s, e⟩
      simp [Set.indicator, g, h, hn]
  have ht := hg.hasSum.tsum_fiberwise f
  simp_rw [he] at ht
  rw [ht.tsum_eq]
  exact hg.hasSum

abbrev Op (p : ℕ) [Fact p.Prime] (S : Type) :=
  Raw.Space p S →L[ℂ_[p]] Raw.Space p S

def compose (U : ℕ → Op p S) : ℕ → Op p S
  | 0 => ContinuousLinearMap.id ℂ_[p] (Raw.Space p S)
  | n + 1 => (U n).comp (compose U n)

def relabel (p : ℕ) [Fact p.Prime] (π : Perm S) : Op p S :=
  WeightedC0.mkCLM (fun i => WeightedC0.single (π.symm i) 1) 1 zero_le_one
    (fun i => by simp only [WeightedC0.norm_single, norm_one, one_mul, le_refl])

lemma relabel_entry (π : Perm S) (U : Op p S) (y x : S) :
    matrixEntry ((relabel p π).comp U) y x = matrixEntry U (π y) x := by
  rw [matrixEntry_comp, tsum_eq_single (π y)]
  · rw [matrixEntry_def, relabel, WeightedC0.mkCLM_single, one_smul, Equiv.symm_apply_apply,
      WeightedC0.single_apply_same, one_mul]
  · intro i hi
    have he : y ≠ π.symm i := fun h => hi ((π.eq_symm_apply.mp h).symm)
    rw [matrixEntry_def, relabel, WeightedC0.mkCLM_single, one_smul,
      WeightedC0.single_apply_ne he, zero_mul]

def scale (r : ℂ_[p]) (γ : S → ℂ_[p]) (n : ℕ) (y x : S) :=
  r ^ n * (γ x / γ y)

lemma scale_succ (r : ℂ_[p]) (γ : S → ℂ_[p]) (hγ : ∀ x, γ x ≠ 0)
    (n : ℕ) (y z x : S) : scale r γ 1 y z * scale r γ n z x = scale r γ (n + 1) y x := by
  simp only [scale, pow_succ]
  field_simp [hγ]

variable {U : ℕ → Op p S} {F : ℕ → D → ℂ_[p]} {r : ℂ_[p]} {γ : S → ℂ_[p]}

def Expanded (U : ℕ → Op p S) (R : ℕ → D → S → S → Prop)
    (F : ℕ → D → ℂ_[p]) (r : ℂ_[p]) (γ : S → ℂ_[p]) (n : ℕ) : Prop :=
  ∀ t, t < n → ∀ y x, HasSum (fun d => if R t d y x then
    scale r γ 1 y x * F t d else 0) (matrixEntry (U t) y x)

private def Via (R : ℕ → D → S → S → Prop) (k : Fin (n+1) → D) (y z x : S) :=
  R n (k (Fin.last n)) y z ∧ Walk R (fun t : Fin n => k t.castSucc) z x

set_option maxHeartbeats 1000000 in
private lemma multiply_step (hγ : ∀ x, γ x ≠ 0)
    (hs : Summable (fun k : Fin (n+1) → D => pathWeight F k))
    (y z x : S) (hU : HasSum (fun d => if R n d y z then
      scale r γ 1 y z * F n d else 0) (matrixEntry (U n) y z))
    (hV : HasSum (fun k : Fin n → D => if Walk R k z x then
      scale r γ n z x * pathWeight F k else 0) (matrixEntry (compose U n) z x)) :
    HasSum (fun k : Fin (n+1) → D =>
      if Via R k y z x then
        scale r γ (n+1) y x * pathWeight F k else 0)
      (matrixEntry (U n) y z * matrixEntry (compose U n) z x) := by
  let e := Fin.snocEquiv (fun _ : Fin (n+1) => D)
  let g (k : Fin (n+1) → D) :=
    if Via R k y z x then
      scale r γ (n+1) y x * pathWeight F k else 0
  have hg : Summable g := (hs.mul_left (scale r γ (n+1) y x)).indicator
    {k | Via R k y z x}
  have he (u : D × (Fin n → D)) :
      (if R n u.1 y z then scale r γ 1 y z * F n u.1 else 0) *
        (if Walk R u.2 z x then scale r γ n z x * pathWeight F u.2 else 0) =
      g (e u) := by
    obtain ⟨d, k⟩ := u
    simp only [g, Via, e, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc, pathWeight_snoc]
    by_cases hd : R n d y z
    · by_cases hk : Walk R k z x
      · simp only [hd, hk, ite_true, and_self]
        rw [mul_mul_mul_comm, scale_succ _ _ hγ]
      · simp [hk]
    · simp [hd]
  apply e.hasSum_iff.mp
  refine (hU.mul hV ?_).congr_fun (fun u => (he u).symm)
  exact (e.summable_iff.mpr hg).congr fun u => (he u).symm

set_option maxHeartbeats 1000000 in
theorem compose_entry [Nonempty S] (hr : Forward R) (hγ : ∀ x, γ x ≠ 0)
    (hw : ∀ m, m ≤ n → Summable (fun k : Fin m → D => pathWeight F k))
    (hu : Expanded U R F r γ n) (y x : S) :
    HasSum (fun k : Fin n → D => if Walk R k y x then
      scale r γ n y x * pathWeight F k else 0) (matrixEntry (compose U n) y x) := by
  induction n generalizing y with
  | zero =>
    rw [compose, matrixEntry_def]
    change HasSum _ ((WeightedC0.single (w := fun _ => PosReal.one) x (1 : ℂ_[p])) y)
    rw [WeightedC0.single_apply]
    convert hasSum_fintype (fun k : Fin 0 → D => if Walk R k y x then
      scale r γ 0 y x * pathWeight F k else 0) using 1
    by_cases he : y = x
    · subst y
      simp [walk_nil, scale, hγ, pathWeight]
    · simp [walk_nil, he]
  | succ n ih =>
    rw [compose, matrixEntry_comp]
    have hw' := hw (n+1) le_rfl
    let P (z : S) (k : Fin (n+1) → D) :=
      Via R k y z x
    have ht (z : S) := multiply_step hγ hw' y z x (hu n (Nat.lt_succ_self _) y z)
      (ih (fun m hm => hw m (Nat.le_succ_of_le hm))
        (fun t h => hu t (Nat.lt_succ_of_lt h)) z)
    refine (sum_partition P (fun _ _ _ h g => h.2.unique hr g.2)
      (fun k => scale r γ (n+1) y x * pathWeight F k) (hw'.mul_left _)
      (fun z => matrixEntry (U n) y z * matrixEntry (compose U n) z x) ht).congr_fun fun k => ?_
    have he : Walk R k y x ↔ ∃ z, P z k := walk_succ k y x
    by_cases h : Walk R k y x
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

theorem trace_walk [Nonempty S] (π : Perm S) (hr : Forward R) (hγ : ∀ x, γ x ≠ 0)
    (hπ : ∀ x, γ (π x) = γ x)
    (hw : ∀ m, m ≤ n → Summable (fun k : Fin m → D => pathWeight F k))
    (hu : Expanded U R F r γ n)
    (uniq : ∀ (x y : S) (k : Fin n → D), Walk R k (π x) x → Walk R k (π y) y → x = y) :
    HasSum (fun k : Fin n → D => if ∃ x, Walk R k (π x) x then r ^ n * pathWeight F k else 0)
      (nuclearTrace ((relabel p π).comp (compose U n))) := by
  rw [nuclearTrace_def]
  refine sum_partition (fun x k => Walk R k (π x) x) uniq _ ((hw n le_rfl).mul_left _) _ ?_
  intro x
  rw [relabel_entry]
  refine (compose_entry hr hγ hw hu (π x) x).congr_fun fun k => ?_
  rw [scale, hπ, div_self (hγ x), mul_one]

end Fruit.Word
end
end

/- WordLattice -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace Fruit.Word

section Diagonal

variable {A J B I : Type} {Q : ℕ}

def ColZero (x : A → J → ℕ) : Prop := ∀ j, ∃ i, x i j = 0

def RowBound [Fintype J] [Fintype B] (x : A → J → ℕ) (y : A → B → ℕ) : Prop :=
  ∀ i, (∑ j, x i j) ≤ ∑ b, y i b

structure Cartier (Q : ℕ) (wT : A → J → ℕ) (wY : A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) (z : A → J → ℕ) (v : A → B → ℕ)
    (h : J → ℕ) : Prop where
  normal : ColZero z
  torus : ∀ i j, wT i j + x i j = Q * z i j + h j
  affine : ∀ i b, wY i b + y i b = Q * v i b

structure Closed (Q : ℕ) (σ : Perm A) (τ : Perm J) (wT : A → J → ℕ) (wY : A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) (h : J → ℕ) : Prop where
  normal : ColZero x
  torus : ∀ i j, wT i j + x i j = Q * x (σ i) (τ j) + h j
  affine : ∀ i b, wY i b + y i b = Q * y (σ i) b

variable {σ : Perm A} {τ : Perm J} {wT x z : A → J → ℕ} {wY y v : A → B → ℕ}
variable {h c : J → ℕ}

lemma closed_iff_cartier : Closed Q σ τ wT wY x y h ↔
    Cartier Q wT wY x y (fun i j => x (σ i) (τ j)) (fun i => y (σ i)) h := by
  constructor
  · intro H
    refine ⟨fun j => ?_, H.torus, H.affine⟩
    obtain ⟨i, hi⟩ := H.normal (τ j)
    exact ⟨σ.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩
  · intro H
    refine ⟨fun j => ?_, H.torus, H.affine⟩
    obtain ⟨i, hi⟩ := H.normal (τ.symm j)
    exact ⟨σ i, by simpa only [Equiv.apply_symm_apply] using hi⟩

private lemma contraction [Fintype I] (hQ : 1 < Q) (π : Perm I) (d : I → ℤ)
    (hd : ∀ i, (Q : ℤ) * d (π i) ≤ d i) (i : I) : d i ≤ 0 := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ d ⟨i, mem_univ i⟩
  refine (hk i (mem_univ i)).trans ?_
  have hm := (hd (π.symm k)).trans (hk _ (mem_univ _))
  rw [Equiv.apply_symm_apply] at hm
  by_contra! h
  exact (lt_mul_of_one_lt_left h (show (1 : ℤ) < Q by exact_mod_cast hQ)).not_ge hm

private lemma rigid [Fintype I] (hQ : 1 < Q) (π : Perm I) (d : I → ℤ)
    (hd : ∀ i, (Q : ℤ) * d (π i) = d i) (i : I) : d i = 0 := by
  have hi := contraction hQ π d (fun j => (hd j).le) i
  have hn : -d i ≤ 0 := contraction hQ π (fun j => -d j) (fun j => by
    rw [mul_neg, hd]) i
  omega

variable [Fintype A] [Fintype J] [Fintype B]

lemma Closed.rowBound (hQ : 1 < Q) (hw : RowBound wT wY)
    (H : Closed Q σ τ wT wY x y h) : RowBound x y := by
  let D (i : A) : ℤ := ((∑ j, x i j : ℕ) : ℤ) - ((∑ b, y i b : ℕ) : ℤ)
  have hd (i : A) : (Q : ℤ) * D (σ i) ≤ D i := by
    have ht : (∑ j, Q * x (σ i) (τ j)) ≤ ∑ j, (wT i j + x i j) :=
      sum_le_sum fun j _ => (Nat.le_add_right _ _).trans_eq (H.torus i j).symm
    have hy : (∑ b, (wY i b + y i b)) = ∑ b, Q * y (σ i) b :=
      sum_congr rfl fun b _ => H.affine i b
    rw [← mul_sum, Equiv.sum_comp τ (x (σ i)), sum_add_distrib] at ht
    rw [sum_add_distrib, ← mul_sum] at hy
    have hi := hw i
    have he : Q * (∑ j, x (σ i) j) + (∑ b, y i b) ≤
        (∑ j, x i j) + Q * (∑ b, y (σ i) b) := by omega
    dsimp only [D]
    rw [mul_sub, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
    exact_mod_cast he
  intro i
  have hi := contraction hQ σ D hd i
  exact_mod_cast (sub_nonpos.mp hi)

lemma Closed.unique (hQ : 1 < Q) (H : Closed Q σ τ wT wY x y h)
    (G : Closed Q σ τ wT wY z v c) : x = z ∧ y = v ∧ h = c := by
  let D (u : A × A × J) : ℤ :=
    ((x u.1 u.2.2 : ℤ) - z u.1 u.2.2) - ((x u.2.1 u.2.2 : ℤ) - z u.2.1 u.2.2)
  let π := Equiv.prodCongr σ (Equiv.prodCongr σ τ)
  have hd (u : A × A × J) : (Q : ℤ) * D (π u) = D u := by
    obtain ⟨i, k, j⟩ := u
    have hi := H.torus i j
    have hk := H.torus k j
    have gi := G.torus i j
    have gk := G.torus k j
    zify at hi hk gi gk
    change (Q : ℤ) * D (σ i, σ k, τ j) = D (i, k, j)
    dsimp only [D]
    linarith only [hi, hk, gi, gk]
  have hx : x = z := by
    funext i j
    obtain ⟨k, hk⟩ := H.normal j
    obtain ⟨l, hl⟩ := G.normal j
    have hik := rigid hQ π D hd (i, k, j)
    have hil := rigid hQ π D hd (i, l, j)
    dsimp only [D] at hik hil
    omega
  have hy : y = v := by
    let E (u : A × B) : ℤ := (y u.1 u.2 : ℤ) - v u.1 u.2
    let ρ := Equiv.prodCongr σ (Equiv.refl B)
    have he (u : A × B) : (Q : ℤ) * E (ρ u) = E u := by
      obtain ⟨i, b⟩ := u
      have hi := H.affine i b
      have gi := G.affine i b
      zify at hi gi
      change (Q : ℤ) * E (σ i, b) = E (i, b)
      dsimp only [E]
      linarith only [hi, gi]
    funext i b
    have hi := rigid hQ ρ E he (i, b)
    dsimp only [E] at hi
    omega
  refine ⟨hx, hy, ?_⟩
  subst z
  funext j
  obtain ⟨i, _⟩ := H.normal j
  exact Nat.add_left_cancel ((H.torus i j).symm.trans (G.torus i j))

theorem normalize [Nonempty A] (hQ : 1 < Q) (σ : Perm A) (τ : Perm J)
    (hw : RowBound wT wY) {X : A → J → ℤ} {H : J → ℤ}
    (hx : ∀ i j, (wT i j : ℤ) + X i j = (Q : ℤ) * X (σ i) (τ j) + H j)
    (hy : ∀ i b, wY i b + y i b = Q * y (σ i) b) :
    ∃ (x : A → J → ℕ) (h : J → ℕ) (t : J → ℤ),
      Closed Q σ τ wT wY x y h ∧ RowBound x y ∧
      (∀ i j, (x i j : ℤ) + t j = X i j) ∧
      (∀ j, (h j : ℤ) - H j = (Q : ℤ) * t (τ j) - t j) := by
  have hm (j : J) : ∃ k, ∀ i, X k j ≤ X i j := by
    obtain ⟨k, _, hk⟩ := exists_min_image univ (fun i => X i j) univ_nonempty
    exact ⟨k, fun i => hk i (mem_univ i)⟩
  choose k hk using hm
  let t (j : J) := X (k j) j
  let x (i : A) (j : J) := (X i j - t j).toNat
  let a (j : J) : ℤ := H j + (Q : ℤ) * t (τ j) - t j
  have he (i : A) (j : J) : (x i j : ℤ) + t j = X i j := by
    rw [show (x i j : ℤ) = X i j - t j from Int.toNat_of_nonneg (sub_nonneg.mpr (hk j i)),
      sub_add_cancel]
  have hn : ColZero x := fun j => ⟨k j, by simp [x, t]⟩
  have ht (i : A) (j : J) :
      (wT i j : ℤ) + x i j = (Q : ℤ) * x (σ i) (τ j) + a j := by
    have e := hx i j
    rw [← he i j, ← he (σ i) (τ j)] at e
    unfold a
    linarith only [e]
  have ha (j : J) : 0 ≤ a j := by
    obtain ⟨i, hi⟩ := hn (τ j)
    have e := ht (σ.symm i) j
    rw [Equiv.apply_symm_apply, hi, Nat.cast_zero, mul_zero, zero_add] at e
    rw [← e]
    positivity
  have hc : Closed Q σ τ wT wY x y (fun j => (a j).toNat) := by
    refine ⟨hn, fun i j => ?_, hy⟩
    have e := ht i j
    rw [← Int.toNat_of_nonneg (ha j)] at e
    exact_mod_cast e
  refine ⟨x, _, t, hc, hc.rowBound hQ hw, he, fun j => ?_⟩
  rw [Int.toNat_of_nonneg (ha j)]
  unfold a
  ring

end Diagonal

section Division

variable {A J B R : Type} {p q : ℕ}
variable {wT uT x z X : A → J → ℕ} {wY uY y v Y : A → B → ℕ}
variable {a b h : J → ℕ}

def Divisible (p : ℕ) (T : A → J → ℕ) (U : A → B → ℕ) : Prop :=
  (∀ i k j, T i j % p = T k j % p) ∧ (∀ i l, p ∣ U i l)

lemma Cartier.digits (H : Cartier p wT wY x y z v h) (hp : 0 < p) (i : A) (j : J) :
    (wT i j + x i j) % p = h j % p ∧
    (wT i j + x i j) / p = z i j + h j / p := by
  rw [H.torus, add_comm (p * z i j), Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hp, add_comm (h j / p)]
  exact ⟨rfl, rfl⟩

lemma Cartier.divisible (H : Cartier p wT wY x y z v h) :
    Divisible p (wT + x) (wY + y) := by
  constructor
  · intro i k j
    simp only [Pi.add_apply, H.torus, add_comm (p * _) (h j), Nat.add_mul_mod_self_left]
  · exact fun i l => ⟨v i l, H.affine i l⟩

theorem cartier_iff [Fintype A] [Nonempty A] :
    (∃ z v h, Cartier p wT wY x y z v h) ↔ Divisible p (wT + x) (wY + y) := by
  refine ⟨fun ⟨_, _, _, H⟩ => H.divisible, fun hd => ?_⟩
  let T := wT + x
  let U := wY + y
  have hm (j : J) : ∃ k, ∀ i, T k j / p ≤ T i j / p := by
    obtain ⟨k, _, hk⟩ := exists_min_image univ (fun i => T i j / p) univ_nonempty
    exact ⟨k, fun i => hk i (mem_univ i)⟩
  choose k hk using hm
  let z (i : A) (j : J) := T i j / p - T (k j) j / p
  refine ⟨z, fun i l => U i l / p, fun j => T (k j) j, ?_⟩
  refine ⟨fun j => ⟨k j, Nat.sub_self _⟩, fun i j => ?_, fun i l => ?_⟩
  · change T i j = p * z i j + T (k j) j
    have hr : T i j % p = T (k j) j % p := hd.1 i (k j) j
    have hx : z i j + T (k j) j / p = T i j / p := Nat.sub_add_cancel (hk j i)
    calc
      _ = T i j % p + p * (T i j / p) := (Nat.mod_add_div _ _).symm
      _ = p * z i j + (T (k j) j % p + p * (T (k j) j / p)) := by
        rw [hr, ← hx, mul_add]
        ac_rfl
      _ = _ := by rw [Nat.mod_add_div]
  · exact (Nat.mul_div_cancel' (hd.2 i l)).symm

lemma Cartier.unique (hp : 0 < p) (H : Cartier p wT wY x y z v a)
    (G : Cartier p wT wY x y X Y b) : z = X ∧ v = Y ∧ a = b := by
  have hab : a = b := by
    funext j
    obtain ⟨i, hi⟩ := H.normal j
    obtain ⟨k, hk⟩ := G.normal j
    have ei := (H.torus i j).symm.trans (G.torus i j)
    have ek := (H.torus k j).symm.trans (G.torus k j)
    rw [hi, mul_zero, zero_add] at ei
    rw [hk, mul_zero, zero_add] at ek
    omega
  subst b
  refine ⟨?_, ?_, rfl⟩
  · funext i j
    exact Nat.mul_left_cancel hp (Nat.add_right_cancel ((H.torus i j).symm.trans (G.torus i j)))
  · funext i l
    exact Nat.mul_left_cancel hp ((H.affine i l).symm.trans (G.affine i l))

lemma Cartier.rowBound [Fintype J] [Fintype B] (H : Cartier p wT wY x y z v h)
    (hp : 0 < p) (hw : RowBound wT wY) (hx : RowBound x y) : RowBound z v := by
  intro i
  have he : (∑ j, p * z i j) ≤ ∑ j, (wT i j + x i j) :=
    sum_le_sum fun j _ => (Nat.le_add_right _ _).trans_eq (H.torus i j).symm
  rw [← mul_sum, sum_add_distrib] at he
  apply Nat.le_of_mul_le_mul_left _ hp
  refine (he.trans (Nat.add_le_add (hw i) (hx i))).trans_eq ?_
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun l _ => H.affine i l

def combine {D : Type} (p : ℕ) (u w : A → D → ℕ) (i : A) (j : D) : ℕ :=
  u i j + p * w i j

lemma Cartier.comp (H : Cartier p wT wY x y z v a) (G : Cartier q uT uY z v X Y b) :
    Cartier (p * q) (combine p wT uT) (combine p wY uY) x y X Y
      (fun j => a j + p * b j) := by
  refine ⟨G.normal, fun i j => ?_, fun i l => ?_⟩
  · unfold combine
    calc
      _ = wT i j + x i j + p * uT i j := by ac_rfl
      _ = a j + p * (uT i j + z i j) := by rw [H.torus, mul_add]; ac_rfl
      _ = _ := by rw [G.torus]; ring
  · unfold combine
    rw [add_right_comm, H.affine, ← mul_add, add_comm (v i l), G.affine, mul_assoc]

theorem cartier_comp_iff [Fintype A] [Nonempty A] (hp : 0 < p) :
    Cartier (p * q) (combine p wT uT) (combine p wY uY) x y X Y h ↔
      ∃ z v a b, Cartier p wT wY x y z v a ∧ Cartier q uT uY z v X Y b ∧
        ∀ j, h j = a j + p * b j := by
  constructor
  · intro H
    have et (i : A) (j : J) : wT i j + x i j + p * uT i j = h j + p * (q * X i j) := by
      rw [add_right_comm, ← combine, H.torus, mul_assoc, add_comm]
    have ey (i : A) (l : B) : wY i l + y i l + p * uY i l = p * (q * Y i l) := by
      rw [add_right_comm, ← combine, H.affine, mul_assoc]
    have ht (i : A) (j : J) : (wT i j + x i j) % p = h j % p := by
      simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n => n % p) (et i j)
    have hd : Divisible p (wT + x) (wY + y) := by
      refine ⟨fun i k j => (ht i j).trans (ht k j).symm, fun i l => ?_⟩
      apply (Nat.dvd_add_left (Nat.dvd_mul_right p (uY i l))).mp
      exact ⟨q * Y i l, ey i l⟩
    obtain ⟨z, v, a, H₁⟩ := cartier_iff.mpr hd
    have ht' (i : A) (j : J) : a j + p * (uT i j + z i j) = h j + p * (q * X i j) := by
      rw [← et, H₁.torus, mul_add]
      ac_rfl
    choose k hk using H.normal
    let b (j : J) := uT (k j) j + z (k j) j
    have carry (j : J) : h j = a j + p * b j := by
      simpa only [hk, mul_zero, add_zero, b] using (ht' (k j) j).symm
    refine ⟨z, v, a, b, H₁, ⟨H.normal, fun i j => ?_, fun i l => ?_⟩, carry⟩
    · have e := ht' i j
      rw [carry, add_assoc, ← mul_add] at e
      exact (Nat.mul_left_cancel hp (Nat.add_left_cancel e)).trans (add_comm _ _)
    · have e := ey i l
      rw [H₁.affine, ← mul_add, add_comm (v i l)] at e
      exact Nat.mul_left_cancel hp e
  · rintro ⟨z, v, a, b, H₁, H₂, carry⟩
    rw [funext carry]
    exact H₁.comp H₂

variable [Fintype J] [CommMonoid R]

def betaWeight (β : J → R) (h : J → ℕ) : R := ∏ j, β j ^ h j

lemma betaWeight_add (β : J → R) (a b : J → ℕ) (p : ℕ) :
    betaWeight β (fun j => a j + p * b j) =
      betaWeight β a * betaWeight (fun j => β j ^ p) b := by
  simp only [betaWeight, pow_add, pow_mul, prod_mul_distrib]

lemma betaWeight_div (β : J → R) (h : J → ℕ) (p : ℕ) :
    betaWeight β h = betaWeight β (fun j => h j % p) *
      betaWeight (fun j => β j ^ p) (fun j => h j / p) := by
  rw [← betaWeight_add]
  exact congrArg (betaWeight β) (funext fun j => (Nat.mod_add_div _ _).symm)

end Division

end Fruit.Word
end
end

/- WordLatticeLoop -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace Fruit.Word

section Iteration

variable {A J B R : Type} {p f : ℕ}

def expansion (p f : ℕ) (w : ℕ → A → J → ℕ) (i : A) (j : J) : ℕ :=
  ∑ u ∈ range f, p ^ u * w u i j

def carrySum (p f : ℕ) (c : ℕ → J → ℕ) (j : J) : ℕ :=
  ∑ u ∈ range f, p ^ u * c u j

lemma expansion_succ (p f : ℕ) (w : ℕ → A → J → ℕ) :
    expansion p (f + 1) w = combine (p ^ f) (expansion p f w) (w f) := by
  funext i j
  exact sum_range_succ _ f

lemma carrySum_succ (p f : ℕ) (c : ℕ → J → ℕ) :
    carrySum p (f + 1) c = fun j => carrySum p f c j + p ^ f * c f j := by
  funext j
  exact sum_range_succ _ f

def Steps (p f : ℕ) (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (T : ℕ → A → J → ℕ) (U : ℕ → A → B → ℕ) (c : ℕ → J → ℕ) : Prop :=
  ∀ u, u < f → Cartier p (wT u) (wY u) (T u) (U u) (T (u + 1)) (U (u + 1)) (c u)

variable {wT T T' : ℕ → A → J → ℕ} {wY U U' : ℕ → A → B → ℕ}
variable {c c' : ℕ → J → ℕ} {x z : A → J → ℕ} {y v : A → B → ℕ} {h : J → ℕ}

private lemma cartier_zero (p : ℕ) (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (hx : ColZero x) (y : A → B → ℕ) :
    Cartier (p ^ 0) (expansion p 0 wT) (expansion p 0 wY) x y x y (fun _ => 0) :=
  ⟨hx, fun _ _ => by simp [expansion], fun _ _ => by simp [expansion]⟩

lemma Steps.compose (hx : ColZero (T 0)) (S : Steps p f wT wY T U c) :
    Cartier (p ^ f) (expansion p f wT) (expansion p f wY)
      (T 0) (U 0) (T f) (U f) (carrySum p f c) := by
  induction f with
  | zero =>
    rw [show carrySum p 0 c = fun _ => 0 by funext j; simp [carrySum]]
    exact cartier_zero p wT wY hx _
  | succ f ih =>
    rw [pow_succ, expansion_succ, expansion_succ, carrySum_succ]
    exact (ih (fun k hk => S k (Nat.lt_succ_of_lt hk))).comp (S f (Nat.lt_succ_self f))

theorem iterate_iff [Fintype A] [Nonempty A] (hp : 0 < p) (hx : ColZero x) :
    Cartier (p ^ f) (expansion p f wT) (expansion p f wY) x y z v h ↔
      ∃ T U c, T 0 = x ∧ U 0 = y ∧ T f = z ∧ U f = v ∧ Steps p f wT wY T U c ∧
        h = carrySum p f c := by
  constructor
  · intro H
    induction f generalizing z v h with
    | zero =>
      obtain ⟨hz, hv, hh⟩ := H.unique (pow_pos hp 0) (cartier_zero p wT wY hx y)
      subst z v h
      refine ⟨fun _ => x, fun _ => y, fun _ _ => 0, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact fun u hu => (Nat.not_lt_zero u hu).elim
      · funext j
        simp [carrySum]
    | succ f ih =>
      rw [pow_succ, expansion_succ, expansion_succ, cartier_comp_iff (pow_pos hp f)] at H
      obtain ⟨X, Y, a, b, H₁, H₂, he⟩ := H
      obtain ⟨T, U, c, ht, hu, ht', hu', S, ha⟩ := ih H₁
      let T₁ (k : ℕ) := if k ≤ f then T k else z
      let U₁ (k : ℕ) := if k ≤ f then U k else v
      let c₁ (k : ℕ) := if k < f then c k else b
      refine ⟨T₁, U₁, c₁, by simp [T₁, ht], by simp [U₁, hu],
        by simp [T₁], by simp [U₁], ?_, ?_⟩
      · intro k hk
        rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
        · simpa only [T₁, U₁, c₁, le_refl, ite_true, Nat.not_succ_le_self, ite_false,
            lt_self_iff_false, ht', hu'] using H₂
        · simpa only [T₁, U₁, c₁, hlt, hlt.le, Nat.succ_le_of_lt hlt, ite_true] using S k hlt
      · have heq : carrySum p f c₁ = carrySum p f c := by
          funext j
          refine sum_congr rfl fun k hk => ?_
          simp only [c₁, mem_range.mp hk, ite_true]
        rw [carrySum_succ, heq, ← ha]
        funext j
        simpa [c₁] using he j
  · rintro ⟨T, U, c, rfl, rfl, rfl, rfl, S, rfl⟩
    exact S.compose hx

theorem Steps.unique (hp : 0 < p) (S : Steps p f wT wY T U c)
    (S' : Steps p f wT wY T' U' c') (ht : T 0 = T' 0) (hu : U 0 = U' 0) :
    (∀ k, k ≤ f → T k = T' k ∧ U k = U' k) ∧ ∀ k, k < f → c k = c' k := by
  have hs (k : ℕ) (hk : k < f) (ht : T k = T' k) (hu : U k = U' k) :
      T (k + 1) = T' (k + 1) ∧ U (k + 1) = U' (k + 1) ∧ c k = c' k := by
    have e := S k hk
    rw [ht, hu] at e
    exact e.unique hp (S' k hk)
  have he (k : ℕ) (hk : k ≤ f) : T k = T' k ∧ U k = U' k := by
    induction k with
    | zero => exact ⟨ht, hu⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨t, u, _⟩ := hs k hk a b
      exact ⟨t, u⟩
  refine ⟨he, fun k hk => ?_⟩
  exact (hs k hk (he k hk.le).1 (he k hk.le).2).2.2

lemma Steps.rowBound [Fintype J] [Fintype B] (hp : 0 < p) (S : Steps p f wT wY T U c)
    (hw : ∀ k, k < f → RowBound (wT k) (wY k)) (hx : RowBound (T 0) (U 0))
    (k : ℕ) (hk : k ≤ f) : RowBound (T k) (U k) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    exact (S k hk).rowBound hp (hw k hk) (ih (Nat.le_of_succ_le hk))

lemma betaWeight_sum [Fintype J] [CommMonoid R] (β : J → R) (c : ℕ → J → ℕ) (p f : ℕ) :
    betaWeight β (carrySum p f c) =
      ∏ u ∈ range f, betaWeight (fun j => β j ^ (p ^ u)) (c u) := by
  simp only [betaWeight, carrySum, ← prod_pow_eq_pow_sum, pow_mul]
  exact prod_comm

end Iteration

section Twisted

variable {A J B R : Type} {Q p f : ℕ} {σ : Perm A} {τ : Perm J}
variable {x : A → J → ℕ} {y : A → B → ℕ} {h : J → ℕ}
variable {wT T T' : ℕ → A → J → ℕ} {wY U U' : ℕ → A → B → ℕ}
variable {c c' : ℕ → J → ℕ}

structure Loop (p f : ℕ) (σ : Perm A) (τ : Perm J) (wT : ℕ → A → J → ℕ)
    (wY : ℕ → A → B → ℕ) (T : ℕ → A → J → ℕ) (U : ℕ → A → B → ℕ)
    (c : ℕ → J → ℕ) : Prop where
  normal : ColZero (T 0)
  steps : Steps p f wT wY T U c
  endT : T f = fun i j => T 0 (σ i) (τ j)
  endY : U f = fun i => U 0 (σ i)

lemma Loop.closed (L : Loop p f σ τ wT wY T U c) :
    Closed (p ^ f) σ τ (expansion p f wT) (expansion p f wY) (T 0) (U 0) (carrySum p f c) := by
  have e := L.steps.compose L.normal
  rw [L.endT, L.endY] at e
  exact closed_iff_cartier.mpr e

lemma Loop.normalAt (L : Loop p f σ τ wT wY T U c) (k : ℕ) (hk : k ≤ f) :
    ColZero (T k) := by
  cases k with
  | zero => exact L.normal
  | succ k => exact (L.steps k hk).normal

theorem closed_iff_loop [Fintype A] [Nonempty A] (hp : 0 < p) :
    Closed (p ^ f) σ τ (expansion p f wT) (expansion p f wY) x y h ↔
      ∃ T U c, Loop p f σ τ wT wY T U c ∧ T 0 = x ∧ U 0 = y ∧ carrySum p f c = h := by
  constructor
  · intro H
    obtain ⟨T, U, c, ht, hu, ht', hu', hs, he⟩ :=
      (iterate_iff hp H.normal).mp (closed_iff_cartier.mp H)
    refine ⟨T, U, c, ⟨?_, hs, ?_, ?_⟩, ht, hu, he.symm⟩
    · rw [ht]
      exact H.normal
    · rw [ht]
      exact ht'
    · rw [hu]
      exact hu'
  · rintro ⟨T, U, c, L, rfl, rfl, rfl⟩
    exact L.closed

private lemma base_pos (hQ : 1 < p ^ f) : 0 < p := by
  have hf : f ≠ 0 := by
    intro e
    rw [e, pow_zero] at hQ
    exact lt_irrefl _ hQ
  exact Nat.zero_lt_one.trans ((one_lt_pow_iff_of_nonneg (Nat.zero_le p) hf).mp hQ)

lemma Loop.unique [Fintype A] [Fintype J] [Fintype B] (hQ : 1 < p ^ f)
    (L : Loop p f σ τ wT wY T U c) (L' : Loop p f σ τ wT wY T' U' c') :
    (∀ k, k ≤ f → T k = T' k ∧ U k = U' k) ∧ ∀ k, k < f → c k = c' k := by
  obtain ⟨ht, hu, _⟩ := L.closed.unique hQ L'.closed
  exact L.steps.unique (base_pos hQ) L'.steps ht hu

lemma expansion_rowBound [Fintype J] [Fintype B] (p : ℕ)
    (hw : ∀ k, k < f → RowBound (wT k) (wY k)) :
    RowBound (expansion p f wT) (expansion p f wY) := by
  intro i
  unfold expansion
  rw [sum_comm, sum_comm (s := (univ : Finset B))]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sum, ← mul_sum]
  exact Nat.mul_le_mul_left _ (hw k (mem_range.mp hk) i)

lemma Loop.rowBound [Fintype A] [Fintype J] [Fintype B] (hQ : 1 < p ^ f)
    (L : Loop p f σ τ wT wY T U c) (hw : ∀ k, k < f → RowBound (wT k) (wY k))
    (k : ℕ) (hk : k ≤ f) : RowBound (T k) (U k) :=
  L.steps.rowBound (base_pos hQ) hw (L.closed.rowBound hQ (expansion_rowBound p hw)) k hk

lemma betaWeight_shift [Fintype J] [CommGroup R] (β : J → R)
    (hβ : ∀ j, β (τ j) = β j ^ Q) {t H : J → ℤ}
    (he : ∀ j, (h j : ℤ) - H j = (Q : ℤ) * t (τ j) - t j) :
    betaWeight β h = ∏ j, β j ^ H j := by
  have e (j : J) : β j ^ h j * β j ^ t j = β j ^ H j * β (τ j) ^ t (τ j) := by
    rw [← zpow_natCast, ← zpow_add, hβ, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    exact congrArg (fun z : ℤ => β j ^ z) (by linarith only [he j])
  have hprod : (∏ j, β j ^ h j * β j ^ t j) = ∏ j, β j ^ H j * β (τ j) ^ t (τ j) :=
    prod_congr rfl fun j _ => e j
  rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp τ (fun j => β j ^ t j)] at hprod
  exact mul_right_cancel hprod

theorem loopWeight [Fintype J] [CommGroup R] (β : J → R)
    (hβ : ∀ j, β (τ j) = β j ^ (p ^ f)) {t H : J → ℤ}
    (he : ∀ j, (carrySum p f c j : ℤ) - H j = (p ^ f : ℕ) * t (τ j) - t j) :
    (∏ j, β j ^ H j) =
      ∏ u ∈ range f, betaWeight (fun j => β j ^ (p ^ u)) (c u) :=
  (betaWeight_shift β hβ he).symm.trans (betaWeight_sum β c p f)

variable [Fintype A] [Nonempty A] [Fintype J] [Fintype B]

theorem normalize_unique (hQ : 1 < Q) (σ : Perm A) (τ : Perm J)
    {w : A → J → ℕ} {u : A → B → ℕ} (hw : RowBound w u)
    {X : A → J → ℤ} {H : J → ℤ}
    (hx : ∀ i j, (w i j : ℤ) + X i j = (Q : ℤ) * X (σ i) (τ j) + H j)
    (hy : ∀ i l, u i l + y i l = Q * y (σ i) l) :
    ∃! d : (A → J → ℕ) × (J → ℕ) × (J → ℤ),
      Closed Q σ τ w u d.1 y d.2.1 ∧ RowBound d.1 y ∧
      (∀ i j, (d.1 i j : ℤ) + d.2.2 j = X i j) ∧
      (∀ j, (d.2.1 j : ℤ) - H j = (Q : ℤ) * d.2.2 (τ j) - d.2.2 j) := by
  obtain ⟨a, b, t, hc, hb, he, hh⟩ := normalize hQ σ τ hw hx hy
  refine ⟨(a, b, t), ⟨hc, hb, he, hh⟩, ?_⟩
  rintro ⟨a', b', t'⟩ ⟨hc', _, he', _⟩
  change Closed Q σ τ w u a' y b' at hc'
  obtain ⟨rfl, _, rfl⟩ := hc'.unique hQ hc
  have ht : t' = t := by
    funext j
    obtain ⟨i⟩ := ‹Nonempty A›
    exact add_left_cancel ((he' i j).trans (he i j).symm)
  rw [ht]

theorem normalize_loop (hQ : 1 < p ^ f) (σ : Perm A) (τ : Perm J)
    (hw : RowBound (expansion p f wT) (expansion p f wY))
    {X : A → J → ℤ} {H : J → ℤ}
    (hx : ∀ i j, (expansion p f wT i j : ℤ) + X i j =
      (p ^ f : ℕ) * X (σ i) (τ j) + H j)
    (hy : ∀ i l, expansion p f wY i l + y i l = p ^ f * y (σ i) l) :
    ∃ T U c, ∃ t : J → ℤ, Loop p f σ τ wT wY T U c ∧ U 0 = y ∧ RowBound (T 0) y ∧
      (∀ i j, (T 0 i j : ℤ) + t j = X i j) ∧
      (∀ j, (carrySum p f c j : ℤ) - H j = (p ^ f : ℕ) * t (τ j) - t j) := by
  obtain ⟨a, b, t, hc, hb, he, hh⟩ := normalize hQ σ τ hw hx hy
  obtain ⟨T, U, c, L, ht, hu, hsum⟩ := (closed_iff_loop (base_pos hQ)).mp hc
  refine ⟨T, U, c, t, L, hu, ?_, ?_, ?_⟩
  · rwa [ht]
  · rwa [ht]
  · rwa [hsum]

end Twisted

end Fruit.Word
end
end

/- WordLatticeCarry -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace Fruit.Word

section Maximum

variable {J A B R : Type} {Q : ℕ} {τ : Perm J} {h c a d b : J → ℕ}

def NoFull (Q : ℕ) (τ : Perm J) (a : J → ℕ) : Prop :=
  ∀ j, ∃ k, τ.SameCycle j k ∧ a k ≠ Q - 1

def carryUpdate (Q : ℕ) (τ : Perm J) (h c : J → ℕ) (j : J) : ℕ :=
  (h (τ.symm j) + c (τ.symm j)) / Q

structure Carry (Q : ℕ) (τ : Perm J) (h c a : J → ℕ) : Prop where
  digit : ∀ j, a j < Q
  eqn : ∀ j, h j + c j = Q * c (τ j) + a j

def CarryLower (Q : ℕ) (τ : Perm J) (h c : J → ℕ) : Prop :=
  ∀ j, Q * c (τ j) ≤ h j + c j

lemma Carry.lower (C : Carry Q τ h c a) : CarryLower Q τ h c := fun j =>
  (Nat.le_add_right _ _).trans_eq (C.eqn j).symm

lemma Carry.fixed (hQ : 1 < Q) (C : Carry Q τ h c a) : carryUpdate Q τ h c = c := by
  funext j
  rw [carryUpdate, C.eqn, Equiv.apply_symm_apply, add_comm (Q * c j),
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (C.digit _), zero_add]

lemma lower_iff (hQ : 1 < Q) : CarryLower Q τ h c ↔ c ≤ carryUpdate Q τ h c := by
  constructor
  · intro H j
    rw [carryUpdate, Nat.le_div_iff_mul_le (by omega), mul_comm]
    simpa only [Equiv.apply_symm_apply] using H (τ.symm j)
  · intro H j
    have e := H (τ j)
    rw [carryUpdate, Equiv.symm_apply_apply, Nat.le_div_iff_mul_le (by omega), mul_comm] at e
    exact e

lemma carryUpdate_mono (Q : ℕ) (τ : Perm J) (h : J → ℕ) :
    Monotone (carryUpdate Q τ h) := by
  intro u v huv j
  exact Nat.div_le_div_right (Nat.add_le_add_left (huv _) _)

lemma CarryLower.bound [Fintype J] (hQ : 1 < Q) (H : CarryLower Q τ h c) (j : J) :
    c j ≤ ∑ k, h k := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ c ⟨j, mem_univ j⟩
  have e := H (τ.symm k)
  rw [Equiv.apply_symm_apply] at e
  have ht : 2 * c k ≤ Q * c k := Nat.mul_le_mul_right _ hQ
  have hs : h (τ.symm k) ≤ ∑ i, h i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hc := hk (τ.symm k) (mem_univ _)
  exact (hk j (mem_univ j)).trans (by omega)

theorem greatest_lower [Fintype J] (hQ : 1 < Q) (τ : Perm J) (h : J → ℕ) :
    ∃ c, IsGreatest {d | CarryLower Q τ h d} c := by
  let P (j : J) (n : ℕ) := ∃ d, CarryLower Q τ h d ∧ d j = n
  let c (j : J) := Nat.findGreatest (P j) (∑ i, h i)
  have hm (d : J → ℕ) (hd : CarryLower Q τ h d) : d ≤ c :=
    fun j => Nat.le_findGreatest (P := P j) (hd.bound hQ j) ⟨d, hd, rfl⟩
  have hz (j : J) : P j 0 := ⟨fun _ => 0, fun _ => by simp, rfl⟩
  refine ⟨c, ?_, fun d hd => hm d hd⟩
  intro j
  have hc : P (τ j) (c (τ j)) := Nat.findGreatest_spec (Nat.zero_le _) (hz (τ j))
  obtain ⟨d, hd, he⟩ := hc
  rw [← he]
  exact (hd j).trans (Nat.add_le_add_left (hm d hd j) _)

lemma Carry.noFull (hQ : 1 < Q) (C : Carry Q τ h c a)
    (hm : IsGreatest {d | CarryLower Q τ h d} c) : NoFull Q τ a := by
  intro j
  by_contra! ha
  let d (k : J) := if τ.SameCycle j k then c k + 1 else c k
  have hd : CarryLower Q τ h d := by
    intro k
    by_cases hk : τ.SameCycle j k
    · simp only [d, Perm.sameCycle_apply_right, hk, ite_true, mul_add, mul_one]
      have e := C.eqn k
      rw [ha k hk] at e
      omega
    · simpa only [d, Perm.sameCycle_apply_right, hk, ite_false] using C.lower k
  have e := hm.2 hd j
  simp [d, Perm.SameCycle.refl] at e

theorem maxCarry [Fintype J] (hQ : 1 < Q) (τ : Perm J) (h : J → ℕ) :
    ∃ c a, Carry Q τ h c a ∧ NoFull Q τ a ∧
      IsGreatest {d | carryUpdate Q τ h d = d} c := by
  obtain ⟨c, hm⟩ := greatest_lower hQ τ h
  have hc : c ≤ carryUpdate Q τ h c := (lower_iff hQ).mp hm.1
  have hf : carryUpdate Q τ h c = c :=
    le_antisymm (hm.2 ((lower_iff hQ).mpr (carryUpdate_mono Q τ h hc))) hc
  let a (j : J) := (h j + c j) % Q
  have C : Carry Q τ h c a := by
    refine ⟨fun j => Nat.mod_lt _ (by omega), fun j => ?_⟩
    have e := congrFun hf (τ j)
    rw [carryUpdate, Equiv.symm_apply_apply] at e
    rw [← e, add_comm (Q * _)]
    exact (Nat.mod_add_div _ _).symm
  refine ⟨c, a, C, C.noFull hQ hm, hf, ?_⟩
  intro d hd
  exact hm.2 ((lower_iff hQ).mpr (le_of_eq (show carryUpdate Q τ h d = d from hd).symm))

lemma Carry.greatest [Fintype J] (hQ : 1 < Q) (C : Carry Q τ h c a)
    (hs : NoFull Q τ a) (D : CarryLower Q τ h d) : d ≤ c := by
  intro i
  change d i ≤ c i
  refine le_of_not_gt fun hi => ?_
  let δ (k : J) : ℤ := (d k : ℤ) - c k
  obtain ⟨j, _, hmax⟩ := exists_max_image univ δ ⟨i, mem_univ i⟩
  have hi' : 0 < δ i := sub_pos.mpr (by exact_mod_cast hi)
  have hpos : 1 ≤ δ j := by
    have e := hi'.trans_le (hmax i (mem_univ i))
    omega
  have hback (k : J) (hk : δ (τ k) = δ j) : δ k = δ j ∧ a k = Q - 1 := by
    have he : (Q : ℤ) * δ (τ k) ≤ δ k + a k := by
      have e := C.eqn k
      have l := D k
      zify at e l
      dsimp only [δ]
      linarith only [e, l]
    rw [hk] at he
    have hm : δ j + ((Q : ℤ) - 1) ≤ (Q : ℤ) * δ j := by
      nlinarith only [mul_nonneg (show 0 ≤ (Q : ℤ) - 1 by omega) (sub_nonneg.mpr hpos)]
    have hle := hmax k (mem_univ k)
    have hlt := C.digit k
    omega
  have heq (k : J) (hk : τ.SameCycle j k) : δ k = δ j := by
    obtain ⟨n, hn⟩ := hk.symm.exists_nat_pow_eq
    have aux (m : ℕ) : δ ((τ ^ m) k) = δ j → δ k = δ j := by
      induction m with
      | zero => exact fun e => e
      | succ m ih =>
        intro e
        rw [pow_succ', Perm.mul_apply] at e
        exact ih (hback _ e).1
    exact aux n (by rw [hn])
  obtain ⟨k, hk, hne⟩ := hs j
  exact hne (hback k (heq _ hk.apply_right)).2

lemma Carry.unique [Fintype J] (hQ : 1 < Q) (C : Carry Q τ h c a) (D : Carry Q τ h d b)
    (ha : NoFull Q τ a) (hb : NoFull Q τ b) : c = d ∧ a = b := by
  have he := le_antisymm (D.greatest hQ hb C.lower) (C.greatest hQ ha D.lower)
  subst d
  exact ⟨rfl, funext fun j => Nat.add_left_cancel ((C.eqn j).symm.trans (D.eqn j))⟩

lemma Carry.betaWeight_eq [Fintype J] [CommGroup R] (C : Carry Q τ h c a)
    (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ Q) : betaWeight β a = betaWeight β h := by
  have he (j : J) : (a j : ℤ) - h j =
      (Q : ℤ) * (-(c (τ j) : ℤ)) - (-(c j : ℤ)) := by
    have e := C.eqn j
    zify at e
    linarith only [e]
  have e := betaWeight_shift (h := a) (H := fun j => (h j : ℤ))
    (t := fun j => -(c j : ℤ)) β hβ he
  simpa only [zpow_natCast, betaWeight] using e

end Maximum

section Branches

variable {A J B R : Type} {p q Q : ℕ} {σ : Perm A} {τ : Perm J}
variable {wT uT x z X : A → J → ℕ} {wY uY y v Y : A → B → ℕ}
variable {a b h c : J → ℕ}

structure RawStep (Q : ℕ) (wT : A → J → ℕ) (wY : A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) (z : A → J → ℕ) (v : A → B → ℕ)
    (a : J → ℕ) : Prop where
  digit : ∀ j, a j < Q
  torus : ∀ i j, wT i j + x i j = Q * z i j + a j
  affine : ∀ i l, wY i l + y i l = Q * v i l

abbrev Branch (Q : ℕ) (σ : Perm A) (τ : Perm J) (wT : A → J → ℕ) (wY : A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) (a : J → ℕ) :=
  RawStep Q wT wY x y (fun i j => x (σ i) (τ j)) (fun i => y (σ i)) a

lemma Closed.lift (H : Closed Q σ τ wT wY x y h) (C : Carry Q τ h c a) :
    Branch Q σ τ wT wY (fun i j => x i j + c j) y a := by
  refine ⟨C.digit, fun i j => ?_, H.affine⟩
  rw [← add_assoc, H.torus, add_assoc, C.eqn, mul_add, add_assoc]

lemma Closed.survivor [Fintype J] (hQ : 1 < Q) (H : Closed Q σ τ wT wY x y h) :
    ∃ c a, Carry Q τ h c a ∧ Branch Q σ τ wT wY (fun i j => x i j + c j) y a ∧
      NoFull Q τ a ∧ IsGreatest {d | carryUpdate Q τ h d = d} c := by
  obtain ⟨c, a, C, hs, hm⟩ := maxCarry hQ τ h
  exact ⟨c, a, C, H.lift C, hs, hm⟩

lemma Branch.reduce [Fintype A] [Nonempty A] [Fintype J] [Fintype B]
    (hQ : 1 < Q) (hw : RowBound wT wY) (H : Branch Q σ τ wT wY x y a) :
    ∃ z h c, Closed Q σ τ wT wY z y h ∧ Carry Q τ h c a ∧
      (∀ i j, z i j + c j = x i j) ∧ RowBound z y := by
  have hx (i : A) (j : J) : (wT i j : ℤ) + x i j = (Q : ℤ) * x (σ i) (τ j) + a j := by
    exact_mod_cast H.torus i j
  obtain ⟨z, h, t, G, hr, he, hh⟩ :=
    normalize hQ σ τ hw (X := fun i j => (x i j : ℤ)) (H := fun j => (a j : ℤ)) hx H.affine
  have ht (j : J) : 0 ≤ t j := by
    obtain ⟨i, hi⟩ := G.normal j
    have e := he i j
    rw [hi, Nat.cast_zero, zero_add] at e
    exact e.symm ▸ Int.natCast_nonneg _
  refine ⟨z, h, fun j => (t j).toNat, G, ⟨H.digit, fun j => ?_⟩, fun i j => ?_, hr⟩
  · apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg (ht j), Int.toNat_of_nonneg (ht (τ j))]
    linarith only [hh j]
  · apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Int.toNat_of_nonneg (ht j)]
    exact he i j

theorem survivor_unique [Fintype A] [Nonempty A] [Fintype J] [Fintype B]
    (hQ : 1 < Q) (hw : RowBound wT wY)
    (H : Branch Q σ τ wT wY x y a) (G : Branch Q σ τ wT wY z v b)
    (ha : NoFull Q τ a) (hb : NoFull Q τ b) : x = z ∧ y = v ∧ a = b := by
  obtain ⟨s, h, c, S, C, ex, _⟩ := H.reduce hQ hw
  obtain ⟨t, g, d, T, D, ez, _⟩ := G.reduce hQ hw
  obtain ⟨hst, hyv, hhg⟩ := S.unique hQ T
  subst t g
  obtain ⟨hcd, hab⟩ := C.unique hQ D ha hb
  subst d
  exact ⟨funext fun i => funext fun j => (ex i j).symm.trans (ez i j), hyv, hab⟩

theorem survivor_iff [Fintype A] [Nonempty A] [Fintype J] [Fintype B]
    (hQ : 1 < Q) (σ : Perm A) (τ : Perm J) (hw : RowBound wT wY) :
    (∃ x y h, Closed Q σ τ wT wY x y h) ↔
    ∃! d : (A → J → ℕ) × (A → B → ℕ) × (J → ℕ),
      Branch Q σ τ wT wY d.1 d.2.1 d.2.2 ∧ NoFull Q τ d.2.2 := by
  constructor
  · rintro ⟨x, y, h, H⟩
    obtain ⟨c, a, _, G, ha, _⟩ := H.survivor hQ
    refine ⟨((fun i j => x i j + c j), y, a), ⟨G, ha⟩, ?_⟩
    rintro ⟨z, v, b⟩ ⟨L, hb⟩
    obtain ⟨he, hv, he'⟩ := survivor_unique hQ hw L G hb ha
    exact Prod.ext he (Prod.ext hv he')
  · rintro ⟨⟨x, y, a⟩, ⟨G, _⟩, _⟩
    obtain ⟨z, h, _, H, _⟩ := G.reduce hQ hw
    exact ⟨z, y, h, H⟩

variable [Fintype J] [Fintype B] {I : Finset J}

def Layer (Q : ℕ) (I : Finset J) (a : J → ℕ) : Prop := ∀ j ∈ I, a j = Q - 1

def Fits (I : Finset J) (x : A → J → ℕ) (y : A → B → ℕ) : Prop :=
  ∀ i, (∑ j, x i j) + I.card ≤ ∑ l, y i l

lemma Layer.bound (H : Layer Q I a) : (Q - 1) * I.card ≤ ∑ j, a j := by
  calc
    _ = ∑ _j ∈ I, (Q - 1) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ = ∑ j ∈ I, a j := sum_congr rfl fun j hj => (H j hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

lemma RawStep.balance (hp : 0 < p) (H : RawStep p wT wY x y z v a)
    (hw : RowBound wT wY) (hi : Layer p I a) (i : A) :
    p * ((∑ j, z i j) + I.card) + (∑ l, y i l) ≤
      (∑ j, x i j) + I.card + p * (∑ l, v i l) := by
  have ht : (∑ j, (wT i j + x i j)) = ∑ j, (p * z i j + a j) :=
    sum_congr rfl fun j _ => H.torus i j
  have hy : (∑ l, (wY i l + y i l)) = ∑ l, p * v i l :=
    sum_congr rfl fun l _ => H.affine i l
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at ht
  rw [sum_add_distrib, ← mul_sum] at hy
  have hc : (p - 1) * I.card + I.card = p * I.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  have hh := hi.bound
  have hb := hw i
  rw [mul_add]
  omega

lemma RawStep.fits (hp : 0 < p) (H : RawStep p wT wY x y z v a)
    (hw : RowBound wT wY) (hi : Layer p I a) (hx : Fits I x y) : Fits I z v := by
  intro i
  apply Nat.le_of_mul_le_mul_left _ hp
  have e := H.balance hp hw hi i
  have hi' := hx i
  omega

lemma Branch.fits [Fintype A] (hQ : 1 < Q) (H : Branch Q σ τ wT wY x y a)
    (hw : RowBound wT wY) (hi : Layer Q I a) : Fits I x y := by
  let D (i : A) := (∑ j, x i j) + I.card - ∑ l, y i l
  intro i
  obtain ⟨k, _, hk⟩ := exists_max_image univ D ⟨i, mem_univ i⟩
  have e := H.balance (by omega) hw hi (σ.symm k)
  rw [Equiv.apply_symm_apply, Equiv.sum_comp τ (x k)] at e
  have hm := hk (σ.symm k) (mem_univ _)
  have he := hk i (mem_univ i)
  have hmul : Q * D k = Q * ((∑ j, x k j) + I.card) - Q * (∑ l, y k l) :=
    Nat.mul_sub _ _ _
  have ht : 2 * D k ≤ Q * D k := Nat.mul_le_mul_right _ hQ
  dsimp only [D] at hm he hmul ht
  omega

end Branches

end Fruit.Word
end
end

/- WordLatticeDirect -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {A J B R : Type} {p q f Q : ℕ} {σ : Perm A} {τ : Perm J}

section Raw

variable {wT uT x z X : A → J → ℕ} {wY uY y v Y : A → B → ℕ}
variable {a b h : J → ℕ}

lemma RawStep.divide (hp : 0 < p) (H : RawStep p wT wY x y z v a) (i : A) (j : J) :
    (wT i j + x i j) % p = a j ∧ (wT i j + x i j) / p = z i j := by
  rw [H.torus, add_comm (p * z i j), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (H.digit j), Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt (H.digit j), zero_add]
  exact ⟨rfl, rfl⟩

lemma RawStep.unique [Nonempty A] (hp : 0 < p) (H : RawStep p wT wY x y z v a)
    (G : RawStep p wT wY x y X Y b) : z = X ∧ v = Y ∧ a = b := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    exact (H.divide hp i j).2.symm.trans (G.divide hp i j).2
  · funext i l
    exact Nat.mul_left_cancel hp ((H.affine i l).symm.trans (G.affine i l))
  · obtain ⟨i⟩ := ‹Nonempty A›
    exact funext fun j => (H.divide hp i j).1.symm.trans (G.divide hp i j).1

private lemma digit_lt {a b : ℕ} (ha : a < p) (hb : b < q) : a + p * b < p * q := by
  have he := Nat.mul_le_mul_left p (show b + 1 ≤ q from hb)
  rw [mul_add, mul_one] at he
  omega

lemma RawStep.comp (H : RawStep p wT wY x y z v a) (G : RawStep q uT uY z v X Y b) :
    RawStep (p * q) (combine p wT uT) (combine p wY uY) x y X Y
      (fun j => a j + p * b j) := by
  refine ⟨fun j => digit_lt (H.digit j) (G.digit j), fun i j => ?_, fun i l => ?_⟩
  · unfold combine
    rw [add_right_comm, H.torus, add_comm (p * z i j), add_assoc,
      ← mul_add, add_comm (z i j), G.torus]
    ring
  · unfold combine
    rw [add_right_comm, H.affine, ← mul_add, add_comm (v i l), G.affine, mul_assoc]

lemma RawStep.split (hp : 0 < p)
    (H : RawStep (p * q) (combine p wT uT) (combine p wY uY) x y X Y h) :
    ∃ z v a b, RawStep p wT wY x y z v a ∧ RawStep q uT uY z v X Y b ∧
      ∀ j, h j = a j + p * b j := by
  let z (i : A) (j : J) := (wT i j + x i j) / p
  let v (i : A) (l : B) := (wY i l + y i l) / p
  have et (i : A) (j : J) : wT i j + x i j + p * uT i j = h j + p * (q * X i j) := by
    rw [add_right_comm, ← combine, H.torus, mul_assoc, add_comm]
  have ey (i : A) (l : B) : wY i l + y i l + p * uY i l = 0 + p * (q * Y i l) := by
    rw [add_right_comm, ← combine, H.affine, mul_assoc, zero_add]
  refine ⟨z, v, fun j => h j % p, fun j => h j / p,
    ⟨fun _ => Nat.mod_lt _ hp, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ => (Nat.mod_add_div _ _).symm⟩
  · intro i j
    have he : (wT i j + x i j) % p = h j % p := by
      simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n => n % p) (et i j)
    rw [← he, add_comm (p * z i j)]
    exact (Nat.mod_add_div _ _).symm
  · intro i l
    have he : p ∣ wY i l + y i l := by
      apply (Nat.dvd_add_left (Nat.dvd_mul_right p (uY i l))).mp
      rw [ey, zero_add]
      exact Nat.dvd_mul_right _ _
    exact (Nat.mul_div_cancel' he).symm
  · intro j
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm]
    exact H.digit j
  · intro i j
    have he := congrArg (fun n : ℕ => n / p) (et i j)
    simp only [Nat.add_mul_div_left _ _ hp] at he
    rw [add_comm, add_comm (q * X i j)]
    exact he
  · intro i l
    have he := congrArg (fun n : ℕ => n / p) (ey i l)
    simp only [Nat.add_mul_div_left _ _ hp, zero_add, Nat.mul_div_cancel_left _ hp] at he
    rw [add_comm]
    exact he

end Raw

section Path

variable {wT T T' : ℕ → A → J → ℕ} {wY U U' : ℕ → A → B → ℕ}
variable {d d' : ℕ → J → ℕ} {x z : A → J → ℕ} {y v : A → B → ℕ} {a h c : J → ℕ}

def RawSteps (p f : ℕ) (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (T : ℕ → A → J → ℕ) (U : ℕ → A → B → ℕ) (d : ℕ → J → ℕ) : Prop :=
  ∀ u, u < f → RawStep p (wT u) (wY u) (T u) (U u) (T (u + 1)) (U (u + 1)) (d u)

private lemma raw_zero (p : ℕ) (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (x : A → J → ℕ) (y : A → B → ℕ) :
    RawStep (p ^ 0) (expansion p 0 wT) (expansion p 0 wY) x y x y (fun _ => 0) :=
  ⟨fun _ => by simp, fun _ _ => by simp [expansion], fun _ _ => by simp [expansion]⟩

lemma RawSteps.compose (S : RawSteps p f wT wY T U d) :
    RawStep (p ^ f) (expansion p f wT) (expansion p f wY)
      (T 0) (U 0) (T f) (U f) (carrySum p f d) := by
  induction f with
  | zero =>
    rw [show carrySum p 0 d = fun _ => 0 by funext j; simp [carrySum]]
    exact raw_zero p wT wY _ _
  | succ f ih =>
    rw [pow_succ, expansion_succ, expansion_succ, carrySum_succ]
    exact (ih (fun k hk => S k (Nat.lt_succ_of_lt hk))).comp (S f (Nat.lt_succ_self f))

theorem raw_iterate_iff [Nonempty A] (hp : 0 < p) :
    RawStep (p ^ f) (expansion p f wT) (expansion p f wY) x y z v a ↔
      ∃ T U d, T 0 = x ∧ U 0 = y ∧ T f = z ∧ U f = v ∧ RawSteps p f wT wY T U d ∧
        a = carrySum p f d := by
  constructor
  · intro H
    induction f generalizing z v a with
    | zero =>
      obtain ⟨hz, hv, ha⟩ := H.unique (pow_pos hp 0) (raw_zero p wT wY x y)
      subst z v a
      refine ⟨fun _ => x, fun _ => y, fun _ _ => 0, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact fun u hu => (Nat.not_lt_zero u hu).elim
      · funext j
        simp [carrySum]
    | succ f ih =>
      rw [pow_succ, expansion_succ, expansion_succ] at H
      obtain ⟨X, Y, b, e, H₁, H₂, he⟩ := H.split (pow_pos hp f)
      obtain ⟨T, U, d, ht, hu, ht', hu', S, hb⟩ := ih H₁
      let T₁ (k : ℕ) := if k ≤ f then T k else z
      let U₁ (k : ℕ) := if k ≤ f then U k else v
      let d₁ (k : ℕ) := if k < f then d k else e
      refine ⟨T₁, U₁, d₁, by simp [T₁, ht], by simp [U₁, hu],
        by simp [T₁], by simp [U₁], ?_, ?_⟩
      · intro k hk
        rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
        · simpa only [T₁, U₁, d₁, le_refl, ite_true, Nat.not_succ_le_self, ite_false,
            lt_self_iff_false, ht', hu'] using H₂
        · simpa only [T₁, U₁, d₁, hlt, hlt.le, Nat.succ_le_of_lt hlt, ite_true] using S k hlt
      · have heq : carrySum p f d₁ = carrySum p f d := by
          funext j
          refine sum_congr rfl fun k hk => ?_
          simp only [d₁, mem_range.mp hk, ite_true]
        rw [carrySum_succ, heq, ← hb]
        funext j
        simpa [d₁] using he j
  · rintro ⟨T, U, d, rfl, rfl, rfl, rfl, S, rfl⟩
    exact S.compose

lemma RawSteps.unique [Nonempty A] (hp : 0 < p) (S : RawSteps p f wT wY T U d)
    (S' : RawSteps p f wT wY T' U' d') (ht : T 0 = T' 0) (hu : U 0 = U' 0) :
    (∀ k, k ≤ f → T k = T' k ∧ U k = U' k) ∧ ∀ k, k < f → d k = d' k := by
  have he (k : ℕ) (hk : k ≤ f) : T k = T' k ∧ U k = U' k := by
    have F : RawSteps p k wT wY T U d := fun u h => S u (h.trans_le hk)
    have G : RawSteps p k wT wY T' U' d' := fun u h => S' u (h.trans_le hk)
    have e := F.compose
    rw [ht, hu] at e
    obtain ⟨et, eu, _⟩ := e.unique (pow_pos hp k) G.compose
    exact ⟨et, eu⟩
  refine ⟨he, fun k hk => ?_⟩
  have e := S k hk
  rw [(he k hk.le).1, (he k hk.le).2] at e
  exact (e.unique hp (S' k hk)).2.2

lemma RawSteps.top_iff (hp : 0 < p) (S : RawSteps p f wT wY T U d) (j : J) :
    carrySum p f d j = p ^ f - 1 ↔ ∀ k, k < f → d k j = p - 1 := by
  induction f with
  | zero => simp [carrySum]
  | succ f ih =>
    have P : RawSteps p f wT wY T U d := fun k hk => S k (Nat.lt_succ_of_lt hk)
    have hl := P.compose.digit j
    have hd := (S f (Nat.lt_succ_self f)).digit j
    have hm := Nat.mul_le_mul_left (p ^ f) (show d f j ≤ p - 1 by omega)
    have he : p ^ f * (p - 1) + p ^ f = p ^ f * p := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    have emax : p ^ f * p - 1 = (p ^ f - 1) + p ^ f * (p - 1) := by
      rw [← he, Nat.add_sub_assoc (show 1 ≤ p ^ f from pow_pos hp _), add_comm]
    have hlow : carrySum p f d j ≤ p ^ f - 1 := by omega
    rw [carrySum_succ, pow_succ, emax]
    change carrySum p f d j + p ^ f * d f j = (p ^ f - 1) + p ^ f * (p - 1) ↔ _
    constructor
    · intro e
      have hlo : carrySum p f d j = p ^ f - 1 := by omega
      have hhi : p ^ f * d f j = p ^ f * (p - 1) := by omega
      intro k hk
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
      · exact Nat.mul_left_cancel (pow_pos hp _) hhi
      · exact (ih P).mp hlo k hlt
    · intro e
      have hlo := (ih P).mpr (fun k hk => e k (Nat.lt_succ_of_lt hk))
      rw [e f (Nat.lt_succ_self f), hlo]

end Path

section Period

variable {wT T T' : ℕ → A → J → ℕ} {wY U U' : ℕ → A → B → ℕ}
variable {d d' : ℕ → J → ℕ} {x : A → J → ℕ} {y : A → B → ℕ} {a h c : J → ℕ}
variable {I : Finset J}

structure RawLoop (p f : ℕ) (σ : Perm A) (τ : Perm J)
    (wT : ℕ → A → J → ℕ) (wY : ℕ → A → B → ℕ)
    (T : ℕ → A → J → ℕ) (U : ℕ → A → B → ℕ) (d : ℕ → J → ℕ) : Prop where
  steps : RawSteps p f wT wY T U d
  endT : T f = fun i j => T 0 (σ i) (τ j)
  endY : U f = fun i => U 0 (σ i)

lemma RawLoop.branch (L : RawLoop p f σ τ wT wY T U d) :
    Branch (p ^ f) σ τ (expansion p f wT) (expansion p f wY) (T 0) (U 0) (carrySum p f d) := by
  have H := L.steps.compose
  rw [L.endT, L.endY] at H
  exact H

theorem branch_iff_raw [Nonempty A] (hp : 0 < p) :
    Branch (p ^ f) σ τ (expansion p f wT) (expansion p f wY) x y a ↔
      ∃ T U d, RawLoop p f σ τ wT wY T U d ∧ T 0 = x ∧ U 0 = y ∧ carrySum p f d = a := by
  constructor
  · intro H
    obtain ⟨T, U, d, ht, hu, ht', hu', S, he⟩ := (raw_iterate_iff hp).mp H
    refine ⟨T, U, d, ⟨S, ?_, ?_⟩, ht, hu, he.symm⟩
    · rw [ht]
      exact ht'
    · rw [hu]
      exact hu'
  · rintro ⟨T, U, d, L, rfl, rfl, rfl⟩
    exact L.branch

lemma RawLoop.layer_iff (hp : 0 < p) (L : RawLoop p f σ τ wT wY T U d) :
    Layer (p ^ f) I (carrySum p f d) ↔ ∀ k, k < f → Layer p I (d k) := by
  exact ⟨fun h k hk j hj => (L.steps.top_iff hp j).mp (h j hj) k hk,
    fun h j hj => (L.steps.top_iff hp j).mpr fun k hk => h k hk j hj⟩

lemma RawLoop.fits [Fintype A] [Fintype J] [Fintype B] (hp : 0 < p) (hQ : 1 < p ^ f)
    (L : RawLoop p f σ τ wT wY T U d) (hw : ∀ k, k < f → RowBound (wT k) (wY k))
    (hi : Layer (p ^ f) I (carrySum p f d)) (k : ℕ) (hk : k ≤ f) : Fits I (T k) (U k) := by
  induction k with
  | zero => exact Branch.fits hQ L.branch (expansion_rowBound p hw) hi
  | succ k ih =>
    exact (L.steps k hk).fits hp (hw k hk) ((L.layer_iff hp).mp hi k hk)
      (ih (Nat.le_of_succ_le hk))

variable [Fintype J]

theorem Closed.direct [Nonempty A] (hp : 0 < p) (hQ : 1 < p ^ f)
    (H : Closed (p ^ f) σ τ (expansion p f wT) (expansion p f wY) x y h) :
    ∃ T U d c, RawLoop p f σ τ wT wY T U d ∧
      T 0 = (fun i j => x i j + c j) ∧ U 0 = y ∧
      Carry (p ^ f) τ h c (carrySum p f d) ∧ NoFull (p ^ f) τ (carrySum p f d) := by
  obtain ⟨c, a, C, G, hs, _⟩ := H.survivor hQ
  obtain ⟨T, U, d, L, ht, hu, he⟩ := (branch_iff_raw hp).mp G
  exact ⟨T, U, d, c, L, ht, hu, he.symm ▸ C, he.symm ▸ hs⟩

lemma RawLoop.unique [Fintype A] [Nonempty A] [Fintype B] (hp : 0 < p) (hQ : 1 < p ^ f)
    (hw : RowBound (expansion p f wT) (expansion p f wY))
    (L : RawLoop p f σ τ wT wY T U d) (L' : RawLoop p f σ τ wT wY T' U' d')
    (hs : NoFull (p ^ f) τ (carrySum p f d)) (hs' : NoFull (p ^ f) τ (carrySum p f d')) :
    (∀ k, k ≤ f → T k = T' k ∧ U k = U' k) ∧ ∀ k, k < f → d k = d' k := by
  obtain ⟨ht, hu, _⟩ := survivor_unique hQ hw L.branch L'.branch hs hs'
  exact L.steps.unique hp L'.steps ht hu

lemma NoFull.layer_empty (S : NoFull Q τ a) (hi : Layer Q I a)
    (hI : ∀ j, τ j ∈ I ↔ j ∈ I) : I = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨k, hk, hn⟩ := S j
  obtain ⟨n, he⟩ := hk.exists_nat_pow_eq
  have hp (m : ℕ) : (τ ^ m) j ∈ I := by
    induction m with
    | zero => exact hj
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, hI]
      exact ih
  exact hn (hi k (he ▸ hp n))

lemma Carry.betaWeight_field [CommGroupWithZero R] (C : Carry Q τ h c a)
    (β : J → R) (hn : ∀ j, β j ≠ 0) (hβ : ∀ j, β (τ j) = β j ^ Q) :
    betaWeight β a = betaWeight β h := by
  let γ (j : J) := Units.mk0 (β j) (hn j)
  have e (j : J) : γ (τ j) = γ j ^ Q := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hβ j
  have u := congrArg (fun r : Rˣ => (r : R)) (C.betaWeight_eq γ e)
  simp only [betaWeight, Units.coe_prod, Units.val_pow_eq_pow_val] at u
  exact u

variable [CommGroup R]

theorem Carry.stepWeight (C : Carry (p ^ f) τ h c (carrySum p f d))
    (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ (p ^ f)) :
    betaWeight β h = ∏ k ∈ range f, betaWeight (fun j => β j ^ (p ^ k)) (d k) :=
  (C.betaWeight_eq β hβ).symm.trans (betaWeight_sum β d p f)

lemma Layer.weight_compl [DecidableEq J] (hQ : 0 < Q) (hi : Layer Q I a)
    (hI : ∀ j, τ j ∈ I ↔ j ∈ I) (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ Q) :
    (∏ j ∈ Iᶜ, β j ^ a j) = betaWeight β a := by
  have he : (∏ j ∈ I, β (τ j)) = ∏ j ∈ I, β j := by
    refine prod_nbij τ (fun j hj => (hI j).mpr hj) τ.injective.injOn ?_ (fun _ _ => rfl)
    intro j hj
    exact ⟨τ.symm j, (hI _).mp (by simpa using hj), τ.apply_symm_apply j⟩
  have hu : (∏ j ∈ I, β j ^ a j) = 1 := by
    have hm : (∏ j ∈ I, β j ^ a j) * (∏ j ∈ I, β j) = 1 * (∏ j ∈ I, β j) := by
      rw [one_mul, ← prod_mul_distrib]
      refine Eq.trans ?_ he
      refine prod_congr rfl fun j hj => ?_
      rw [← pow_succ, hi j hj, Nat.sub_add_cancel hQ, hβ]
    exact mul_right_cancel hm
  rw [betaWeight, ← prod_mul_prod_compl I, hu, one_mul]

lemma Layer.stepWeight_compl [DecidableEq J] (hQ : 0 < p ^ f)
    (hi : Layer (p ^ f) I (carrySum p f d))
    (hI : ∀ j, τ j ∈ I ↔ j ∈ I) (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ (p ^ f)) :
    (∏ k ∈ range f, ∏ j ∈ Iᶜ, (β j ^ (p ^ k)) ^ d k j) = betaWeight β (carrySum p f d) := by
  rw [prod_comm]
  refine Eq.trans ?_ (hi.weight_compl hQ hI β hβ)
  refine prod_congr rfl fun j _ => ?_
  simp only [carrySum, ← pow_mul, prod_pow_eq_pow_sum]

theorem RawLoop.standard [Fintype A] [Nonempty A] [Fintype B]
    (hQ : 1 < p ^ f) (hw : RowBound (expansion p f wT) (expansion p f wY))
    (L : RawLoop p f σ τ wT wY T U d) (β : J → R) (hβ : ∀ j, β (τ j) = β j ^ (p ^ f)) :
    ∃ x h c, Closed (p ^ f) σ τ (expansion p f wT) (expansion p f wY) x (U 0) h ∧
      Carry (p ^ f) τ h c (carrySum p f d) ∧ (∀ i j, x i j + c j = T 0 i j) ∧
      betaWeight β h = ∏ k ∈ range f, betaWeight (fun j => β j ^ (p ^ k)) (d k) := by
  obtain ⟨z, a, b, H, C, he, _⟩ := Branch.reduce hQ hw L.branch
  exact ⟨z, a, b, H, C, he, C.stepWeight β hβ⟩

end Period

end Fruit.Word
end
end
