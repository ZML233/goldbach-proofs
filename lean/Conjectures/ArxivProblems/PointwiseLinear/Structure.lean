import Conjectures.ArxivProblems.PointwiseLinear.StructureBase
import Conjectures.ArxivProblems.PointwiseLinear.PiLaw

noncomputable section
open Filter
open scoped Classical
namespace Multi

namespace MeanLin

/- Section 4 of Qiu, Hexagon 2612.03576v1. Each input keeps its own law.
We absorb the integer slopes in the arguments of the factors and then set
the omitted coordinate to zero, before imposing the constraint on the sum. -/

private theorem pack_abs_prod {ι : Type} (s : Finset ι) {g : ι → ℝ}
    (h : ∀ i, |g i| ≤ 1) : |∏ i ∈ s, g i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => h i

private theorem pack_prod_error {ι : Type} (s : Finset ι) {f g : ι → ℝ} {r : ℝ}
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (he : ∀ i, |f i - g i| ≤ r) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * r := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * r)]
    have hs := pack_abs_prod s hf
    calc
      _ = |(f i - g i) * (∏ j ∈ s, f j) +
          g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)| := by congr 1; ring
      _ ≤ _ := by
        refine (abs_add_le ..).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans (he i)
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih

private theorem pack_rate {p : Profile} {B : ℝ} (hB : Large p B) :
    lam B ≤ Real.exp (-B) := by
  have h2 : 2 ≤ B := by linarith [hB.floor]
  simpa only [pow_one] using (lam_le (E := 1) h2 (by norm_num; linarith))

private theorem pack_budget {p : Profile} {B : ℝ} (hB : Large p B) :
    p.k * (Real.exp B * (B * (lam B)^2)) ≤ B^2 * Real.exp (-B) := by
  have hk : (p.k:ℝ) ≤ B := by linarith [hB.count, hB.floor]
  have hp : 0 ≤ B := by linarith [hB.floor]
  have hl := pack_rate hB
  have hl' := lam_pos B
  calc
    _ ≤ B * (Real.exp B * (B * (Real.exp (-B))^2)) := by gcongr
    _ = B^2 * (Real.exp B * Real.exp (-B)) * Real.exp (-B) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem pack_phase {p : Profile} {Γ : Frequencies} {B : ℝ} (hB : Large p B)
    (i : Fin p.k) (x : ℤ) (hx : SmallPhase Γ x ((lam B)^2)) :
    SmallPhase Γ (p.a i * x) (B * (lam B)^2) := by
  have hp : 0 ≤ B := by linarith [hB.floor]
  have hs : |(p.a i:ℝ)| ≤ B := by
    have ha : ((p.a i).natAbs:ℝ) ≤ (p.M:ℝ) := by exact_mod_cast p.le i
    rw [Nat.cast_natAbs, Int.cast_abs] at ha
    linarith [hB.slope]
  refine (distB_le Γ _ (by positivity)).1 ((distB_mul Γ _ _).trans ?_)
  exact mul_le_mul hs ((distB_le Γ x (sq_nonneg _)).2 hx) (distB_nonneg ..) hp

private theorem pack_update {m : ℕ} (q : Fin m) (t : Fin m → ℤ) (s a : ℤ) :
    Function.update (fun j => a * Function.update t q s j) q 0 =
      Function.update (fun j => a * t j) q 0 := by
  funext j
  by_cases h : j = q
  · subst j
    simp
  · simp only [Function.update_of_ne h]

theorem mk_pack {p : Profile} {Γ : Frequencies} {B : ℝ} (hB : Large p B)
    {f : Fin p.k → ℤ → ℝ} (hf : ∀ i, AtomAt p Γ B (f i)) :
    ∃ C : Pack p, C.Fits Γ B f := by
  choose A P b hb using fun i => (hf i).2
  let C : Pack p := {
    A := ∀ i, A i
    H := Law.dpi P
    b := fun a i q z t => b i (a i) q z (Function.update (fun j => p.a i * t j) q 0)
    bound := fun a i q z t => (hb i).1 _ _ _ _
    miss := by
      intro a i q z t s
      rw [pack_update] }
  refine ⟨C, ?_⟩
  intro x y t ht
  let v (i : Fin p.k) (j : Fin p.m) := p.a i * t j
  let F (i : Fin p.k) (a : A i) :=
    ∏ q, b i a q (x+p.a i*y) (Function.update (v i) q 0)
  change |(∏ i, f i (x+p.a i*(y+∑ q, t q))) -
    (Law.dpi P).expect (fun a => ∏ i, F i (a i))| ≤ _
  rw [Law.expect_dpi_prod P F]
  have hu (i : Fin p.k) : |(P i).expect (F i)| ≤ 1 :=
    (P i).abs_expect_le_of_bound fun a _ =>
      pack_abs_prod Finset.univ (fun q => (hb i).1 a q _ _)
  have he (i : Fin p.k) :
      |f i (x+p.a i*(y+∑ q, t q)) - (P i).expect (F i)| ≤ Real.exp B * (B * (lam B)^2) := by
    have hp : 0 ≤ B := by linarith [hB.floor]
    rw [mul_add, Finset.mul_sum, ← add_assoc]
    exact (hb i).2 _ (by positivity) _ (v i) (fun j => pack_phase hB i _ (ht j))
  have h := pack_prod_error Finset.univ (fun i => (hf i).1 _) hu he
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (pack_budget hB)

private theorem pack_pivot_sum {m : ℕ} (q : Fin m) (τ : ℤ) (u : Fin m → ℤ) :
    (∑ j, pivot q τ u j) = τ := by
  have h : (∑ j ∈ Finset.univ.erase q, pivot q τ u j) =
      ∑ j ∈ Finset.univ.erase q, u j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), h]
  simp [pivot]

private theorem pack_error {α : Type} (P : Law α) {f g : α → ℝ} {ε : ℝ}
    (h : ∀ i ∈ P.support, |f i - g i| ≤ ε) : |P.expect f - P.expect g| ≤ ε := by
  rw [← P.expect_sub]
  exact P.abs_expect_le_of_bound h

private theorem pack_sweep {α β γ : Type} (P : Law α) (Q : Law β) (T : Law γ)
    (G : α → β → γ → ℝ) :
    P.expect (fun a => Q.expect (fun t => T.expect (G a t))) =
      Q.expect (fun t => T.expect (fun u => P.expect (fun a => G a t u))) := by
  rw [P.expect_swap Q (fun a t => T.expect (G a t))]
  exact Q.expect_congr fun t _ => P.expect_swap T (fun a u => G a t u)

private def packTime (p : Profile) (f : Tuple p) (x n : ℤ) :=
  ∏ i, f i (x + p.a i * n)

private theorem pack_avg (p : Profile) (f : Tuple p) (x : ℤ) (n : ℕ) :
    (n:ℝ)⁻¹ * ∑ j ∈ Finset.Icc (1:ℤ) n, packTime p f x j = avg p f x n := by
  unfold avg
  congr 1
  refine Finset.sum_bij' (fun (j : ℤ) _ => j.toNat) (fun (j : ℕ) _ => (j : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr (by omega)
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr (by omega)
  · intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  · intro j _
    omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    rw [Int.toNat_of_nonneg (show 0 ≤ j by omega)]
    rfl

private theorem pack_point {p : Profile} {Γ : Frequencies} {M U : ℕ} {B : ℝ}
    (D : Rebuild p Γ M U B) (C : Pack p) {f : Tuple p} (hc : C.Fits Γ B f)
    (x y : ℤ) (n : ℕ) (hn : M ≤ n) (hn' : n ≤ U) (Y : Fin p.m → ℤ)
    (hy : ∀ q, |Y q| ≤ 4*((p.k*p.m:ℕ):ℤ)*U) :
    |(D.K.μ 0 n).expect (fun τ => packTime p f x (y+(∑ q, D.p (Y q))+τ)) -
      C.H.expect (fun a => tested D C a x y Y n)| ≤ B^2*Real.exp (-B) := by
  let T := Law.iid (Fin p.m) D.K.ϑ
  let t (τ : ℤ) (u : Fin p.m → ℤ) (j : Fin p.m) := pivot (anchor p) τ u j + D.p (Y j)
  let G (a : C.A) (τ : ℤ) (u : Fin p.m → ℤ) :=
    ∏ i, ∏ q, C.b a i q (x+p.a i*y) (t τ u)
  change |(D.K.μ 0 n).expect _ -
    C.H.expect (fun a => (D.K.μ 0 n).expect (fun τ => T.expect (G a τ)))| ≤ _
  rw [pack_sweep]
  refine pack_error _ fun τ hτ => ?_
  have he (u : Fin p.m → ℤ) (hu : u ∈ T.support) :
      |packTime p f x (y+(∑ q, D.p (Y q))+τ) - C.H.expect (fun a => G a τ u)| ≤
        B^2*Real.exp (-B) := by
    have ht : y+(∑ q, D.p (Y q))+τ = y+∑ q, t τ u q := by
      unfold t
      rw [Finset.sum_add_distrib, pack_pivot_sum]
      abel
    rw [ht]
    exact hc x y (t τ u) (fun q => D.small n hn hn' τ hτ u hu _ (hy q) q)
  have h := pack_error T (f := fun _ => packTime p f x (y+(∑ q, D.p (Y q))+τ))
    (g := fun u => C.H.expect (fun a => G a τ u)) he
  rw [Law.expect_const] at h
  exact h

theorem endpoint_error {p : Profile} {Γ : Frequencies} {M U : ℕ} {B : ℝ}
    (hB : Large p B) (D : Rebuild p Γ M U B) (C : Pack p) {f : Fin p.k → ℤ → ℝ}
    (hf : ∀ i, AtomAt p Γ B (f i)) (hc : C.Fits Γ B f)
    (hM : 0 < M) (hU : (Finset.Icc (1:ℤ) U).Nonempty) (x : ℤ) (n : ℕ) (hn : M ≤ n) (hn' : n ≤ U)
    (Y : ℤ → Fin p.m → ℤ)
    (hY : ∀ y ∈ Finset.Icc (1:ℤ) U, (∑ q, Y y q) = y ∧
      ∀ q, |Y y q| ≤ 4*((p.k*p.m:ℕ):ℤ)*U) :
    |avg p f x n - (Law.uniform _ hU).expect
      (fun y => C.H.expect (fun a => tested D C a x y (Y y) n))| ≤
      (4+B^2)*Real.exp (-B) := by
  have h₁ : (1:ℕ) ≤ U := hM.trans_le (hn.trans hn')
  have hq : (Finset.Icc (1:ℤ) U).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast h₁⟩⟩
  let Q := Law.uniform _ hq
  let F (y : ℤ) := (D.K.μ 0 n).expect
    (fun τ => packTime p f x (y+(∑ q, D.p (Y y q))+τ))
  have htime (v : ℤ) : |packTime p f x v| ≤ 1 :=
    pack_abs_prod Finset.univ fun i => (hf i).1 _
  have hl : |avg p f x n - Q.expect F| ≤ 4*lam B := by
    have h := D.law n hn hn' Y hY (packTime p f x) htime
    rw [pack_avg] at h
    rw [abs_sub_comm, Law.expect_uniform _ hq F]
    have hcU : (Finset.Icc (1:ℤ) U).card = U := by
      rw [Int.card_Icc]
      omega
    rw [hcU]
    exact h
  have hr : |Q.expect F - Q.expect (fun y => C.H.expect
      (fun a => tested D C a x y (Y y) n))| ≤ B^2 * Real.exp (-B) := by
    refine pack_error Q fun y hy => ?_
    exact pack_point D C hc x y n hn hn' (Y y) (hY y
      ((Law.mem_support_uniform _ hU y).1 hy)).2
  refine (abs_sub_le _ (Q.expect F) _).trans ((add_le_add hl hr).trans ?_)
  rw [add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (pack_rate hB) (by norm_num)) _

/- Qiu, Hexagon 2612.03576v1, Lemma 4.1. This extends our finite
three-observable cancellation argument to the full row-column rectangle.
We move the time summation from a common anchor, eliminate each cell,
and use a finite joint sample for the family of longer kernels. -/
namespace CancelAux

open Function

abbrev Ix (p : Profile) := Fin p.k × Fin p.m
abbrev V (p : Profile) := Ix p → ℤ
abbrev X (p : Profile) := Fin p.m → ℤ
abbrev Test (p : Profile) := V p → X p → ℝ

variable {p : Profile}

def slot (q : Fin p.m) (i : Ix p) : ℕ :=
  (p.k*p.m)*q.val + (finProdFinEquiv i).val

lemma slot_lt (q : Fin p.m) (i : Ix p) :
    slot q i < p.k*p.m*p.m := by
  have h := Nat.mul_le_mul_left (p.k*p.m) q.isLt
  rw [Nat.mul_succ] at h
  exact lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv i).isLt _) h

lemma slot_mono {q l : Fin p.m} (h : q < l) (i j : Ix p) : slot q i < slot l j := by
  have h' := Nat.mul_le_mul_left (p.k*p.m) (show q.val + 1 ≤ l.val from h)
  rw [Nat.mul_succ] at h'
  exact lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv i).isLt _)
    (h'.trans (Nat.le_add_right _ _))

lemma slot_inj {q l : Fin p.m} {i j : Ix p} (h : slot q i = slot l j) : q = l ∧ i = j := by
  have he : q = l := le_antisymm
    (not_lt.mp (fun h' => (slot_mono h' j i).ne h.symm))
    (not_lt.mp (fun h' => (slot_mono h' i j).ne h))
  subst l
  exact ⟨rfl, finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel h))⟩

lemma slot_cover (m : ℕ) (hm : m < p.k*p.m*p.m) :
    ∃ (q : Fin p.m) (i : Ix p), m = slot q i := by
  have hp : 0 < p.k*p.m := Nat.mul_pos (by have := p.hk; omega) p.hm
  let q : Fin p.m := ⟨m / (p.k*p.m),
    (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm p.m] using hm)⟩
  let i : Fin (p.k*p.m) := ⟨m % (p.k*p.m), Nat.mod_lt _ hp⟩
  refine ⟨q, finProdFinEquiv.symm i, ?_⟩
  rw [slot, Equiv.apply_symm_apply]
  exact (Nat.div_add_mod m _).symm

def axis (q : Fin p.m) (t : ℤ) : X p := fun j => if j = q then t else 0

lemma axis_add (q : Fin p.m) (a b : ℤ) : axis q (a+b) = axis q a + axis q b := by
  funext i
  by_cases hi : i = q <;> simp [axis,hi]

lemma axis_update (x : X p) (q : Fin p.m) (t : ℤ) :
    x + axis q t = update x q (x q+t) := by
  funext j
  by_cases h : j = q
  · subst j; simp [axis]
  · simp [axis,h]

def Small (F : Test p) : Prop := ∀ v x, |F v x| ≤ 1
def Row (i : Ix p) (F : Test p) : Prop :=
  ∀ (v : V p) (a : ℤ) (x : X p), F (update v i a) x = F v x
def Col (q : Fin p.m) (F : Test p) : Prop :=
  ∀ (v : V p) (x : X p) (t : ℤ), F v (x + axis q t) = F v x

lemma unit_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma Small.mul {F G : Test p} (h : Small F) (k : Small G) :
    Small (fun v x => F v x * G v x) :=
  fun v x => unit_mul (h v x) (k v x)

lemma Row.mul {i : Ix p} {F G : Test p} (h : Row i F) (k : Row i G) :
    Row i (fun v x => F v x * G v x) := by
  intro v a x
  dsimp only; rw [h, k]

lemma Col.mul {q : Fin p.m} {F G : Test p} (h : Col q F) (k : Col q G) :
    Col q (fun v x => F v x * G v x) := by
  intro v x t
  dsimp only; rw [h, k]

/-- Products in the remaining positions after erasing the first m cells. -/
inductive Allowed (m : ℕ) : Test p → Prop
  | cell {F : Test p} (i : Ix p) (q : Fin p.m) (hi : m ≤ slot q i)
      (hs : Small F) (hr : Row i F) (hc : Col q F) : Allowed m F
  | one : Allowed m (fun _ _ => 1)
  | join {F G : Test p} (hf : Allowed m F) (hg : Allowed m G) :
      Allowed m (fun v x => F v x * G v x)

lemma Allowed.small {m : ℕ} {F : Test p} (h : Allowed m F) : Small F := by
  induction h with
  | cell _ _ _ hs => exact hs
  | one => intro _ _; simp
  | join _ _ ih ik => exact ih.mul ik

lemma Allowed.last {F : Test p} (h : Allowed (p.k*p.m*p.m) F) : ∀ v x, F v x = 1 := by
  induction h with
  | cell i q hi => exact (not_le.mpr (slot_lt q i) hi).elim
  | one => exact fun _ _ => rfl
  | join _ _ ih ik => simp [ih, ik]

lemma allowed_prod {m : ℕ} {α : Type} (F : α → Test p) (h : ∀ i, Allowed m (F i))
    (s : Finset α) : Allowed m (fun v x => ∏ i ∈ s, F i v x) := by
  induction s using Finset.induction_on with
  | empty => simp; exact .one
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).join ih

lemma Allowed.peel {m : ℕ} {q : Fin p.m} {F : Test p} (h : Allowed m F)
    (i : Ix p) (hm : m = slot q i) :
    ∃ B G : Test p, Small B ∧ Row i B ∧ Col q B ∧ Allowed (m+1) G ∧
      ∀ v x, F v x = B v x * G v x := by
  induction h with
  | @cell F j l hj hs hr hc =>
    by_cases e : m = slot l j
    · obtain ⟨rfl,rfl⟩ := slot_inj (hm.symm.trans e)
      exact ⟨F, _, hs, hr, hc, .one, by simp⟩
    · exact ⟨fun _ _ => 1, F, by intro v x; simp, fun _ _ _ => rfl,
        fun _ _ _ => rfl, .cell j l (by omega) hs hr hc, by simp⟩
  | one =>
    exact ⟨fun _ _ => 1, _, by intro v x; simp, fun _ _ _ => rfl,
      fun _ _ _ => rfl, .one, by simp⟩
  | join _ _ ih ik =>
    obtain ⟨A, B, ha, ra, ca, hb, h⟩ := ih
    obtain ⟨C, D, hc, rc, cc, hd, k⟩ := ik
    refine ⟨_, _, ha.mul hc, ra.mul rc, ca.mul cc, hb.join hd, ?_⟩
    intro v x
    simp only [h, k]
    ring

lemma Allowed.first {m : ℕ} {F : Test p} (h : Allowed m F) (q : Fin p.m) (b : ℤ) :
    Allowed m (fun v x => F v (x + axis q b)) := by
  induction h with
  | cell i l hi hs hr hc =>
    exact .cell i l hi (fun v x => hs v _) (fun v a x => hr v a _) (by
      intro v x t
      dsimp only; rw [add_right_comm, hc])
  | one => exact .one
  | join _ _ ih ik => exact ih.join ik

lemma Allowed.second {m : ℕ} {q : Fin p.m} {F : Test p} (h : Allowed (m+1) F)
    (i : Ix p) (hm : m = slot q i) (a : ℤ) (z : V p → ℤ) :
    Allowed (m+1) (fun v x => F (update v i a) (x + axis q (z (update v i a)))) := by
  induction h with
  | @cell F j l hj hs hr hc =>
    by_cases e : l = q
    · subst l
      have hij : j ≠ i := by intro H; subst j; omega
      simp only [show ∀ v t u, F v (t + axis q u) = F v t from hc]
      exact .cell j q hj (fun v x => hs _ _) (by
        intro v d x
        dsimp only; rw [update_comm hij, hr]) (fun v x t => hc _ _ _)
    · have hlt : q < l := lt_of_not_ge fun hl => by
        have hlt := slot_mono (lt_of_le_of_ne hl e) j i
        omega
      refine .cell i l (hm ▸ slot_mono hlt i i) (fun v x => hs _ _) ?_ ?_
      · intro v d x
        simp only [update_idem]
      · intro v x t
        dsimp only; rw [add_right_comm, hc]
  | one => exact .one
  | join _ _ ih ik => exact ih.join ik

/-- Common finite sample for a finite family of laws with different underlying types. -/
lemma sampler (μ : ℕ → Law ℤ) (n : ℕ) :
    ∃ R : Law (ℕ → ℤ), ∀ j, j < n → ∀ f : ℤ → ℝ,
      R.expect (fun h => f (h j)) = (μ j).expect f := by
  induction n with
  | zero => exact ⟨Law.pure 0, fun j h => by omega⟩
  | succ n ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨(R.prod (μ n)).map (fun p => update p.1 n p.2), ?_⟩
    intro j hj f
    rw [Law.expect_map, Law.expect_prod]
    by_cases h : j = n
    · subst j
      simp only [update_self, Law.expect_const]
    · simp only [update_of_ne h, Law.expect_const]
      exact hR j (by omega) f

lemma diff_exp {α : Type} (P : Law α) {f g : α → ℝ} {b : ℝ}
    (h : ∀ a ∈ P.support, |f a - g a| ≤ b) :
    |P.expect f - P.expect g| ≤ b := by
  rw [← P.expect_sub]
  exact P.abs_expect_le_of_bound h

lemma diff_diff {a b c d e : ℝ} (h : |a - b| ≤ e) (k : |c - d| ≤ e) :
    |(a-c) - (b-d)| ≤ 2*e := by
  rw [show a-c-(b-d) = (a-b)-(c-d) by ring, two_mul]
  exact (abs_sub _ _).trans (add_le_add h k)

lemma diff_coeff {a b r e : ℝ} (hr : |r| ≤ 1) (h : |a-b| ≤ e) :
    |r*a-r*b| ≤ e := by
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans h

def balance (u : X p) : X p := u + axis (anchor p) (-(∑ j, u j))

lemma balance_add (u : X p) (q : Fin p.m) (t : ℤ) :
    balance (u + axis q t) + axis (anchor p) t = balance u + axis q t := by
  have hw : ∑ j, axis q t j = t := by simp [axis]
  simp only [balance, Pi.add_apply]
  rw [Finset.sum_add_distrib, hw, add_assoc, ← axis_add,
    show -((∑ j, u j) + t) + t = -(∑ j, u j) by omega]
  abel

lemma balance_pivot (u : X p) (t : ℤ) :
    balance u + axis (anchor p) t = pivot (anchor p) t u := by
  rw [balance, add_assoc, ← axis_add, axis_update, pivot,
    ← Finset.add_sum_erase _ u (Finset.mem_univ (anchor p))]
  congr 1
  omega

def cloud (p : Profile) (A : Law ℤ) : Law (X p) :=
  (Law.iid (Fin p.m) A).map balance

lemma move_zero (A : Law ℤ) (f : X p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (q : Fin p.m) (t : ℤ) (e : ℝ) (ht : (A.shift t).Close A e) :
    |(cloud p A).expect (fun y => f (y + axis q t)) -
      (cloud p A).expect (fun y => f (y + axis (anchor p) t))| ≤ e := by
  rw [cloud, Law.expect_map, Law.expect_map]
  have eq : (fun u => f (balance u + axis q t)) =
      (fun u => f (balance (u + axis q t) + axis (anchor p) t)) :=
    funext fun u => congrArg f (balance_add u q t).symm
  rw [eq]
  rw [Law.expect_update A q, Law.expect_update A q (fun u => f (balance u + axis (anchor p) t))]
  apply diff_exp
  intro u _
  have hh := ht (fun a => f (balance (update u q a) + axis (anchor p) t)) (fun _ => hf _)
  rw [Law.expect_shift] at hh
  simpa only [axis_update, update_self, update_idem] using hh

structure Setup (p : Profile) where
  M : ℕ
  U : ℕ
  l : ℝ
  γ : ℝ
  θ : ℝ
  B : ℝ
  hB : 1 ≤ B
  K : KernelFamily p M U l
  hM : 0 < M
  hl : 0 < l
  hl' : l ≤ 1 / 100
  hg : 0 ≤ γ
  ht : 0 < θ
  ht' : θ ≤ 1
  he : l ≤ θ ^ p.E
  P : Law (V p)
  rv : Law ℤ
  res : ∀ (i : Ix p) (f : V p → ℝ),
    P.expect f = P.expect (fun v => rv.expect (fun a => f (update v i a)))
  N : V p → ℕ
  L : V p → ℕ
  ranges : ∀ v, M ≤ N v ∧ N v ≤ L v ∧ L v ≤ U
  E : V p → Prop
  conf : ∀ (i : Ix p) (v : V p),
    rv.expect (fun a => rv.expect (fun b =>
      let x := update v i a
      let y := update v i b
      if E x ∧ E y ∧ l * N y < L x ∧ l * N x < L y
      then (1:ℝ) else 0)) ≤ B^2 * γ ^ p.E

namespace Setup
variable (s : Setup p)

def coeff (c : V p → ℝ) : Prop := (∀ v, |c v| ≤ 1) ∧ ∀ v, ¬ s.E v → c v = 0

def diff (m : ℕ) (v : V p) (f : ℤ → ℝ) : ℝ :=
  (s.K.μ m (s.N v)).expect f - (s.K.μ m (s.L v)).expect f

lemma diff_bound (m : ℕ) (v : V p) (f : ℤ → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    |s.diff m v f| ≤ 2 := by
  unfold diff
  exact (abs_sub _ _).trans <| by
    simpa only [one_add_one_eq_two] using add_le_add
      ((s.K.μ m (s.N v)).abs_expect_le_of_bound (f := f) (fun t _ => hf t))
      ((s.K.μ m (s.L v)).abs_expect_le_of_bound (f := f) (fun t _ => hf t))

lemma diff_free (m : ℕ) (v : V p) (f : ℤ → ℝ) (k : ℝ) :
    s.diff m v (fun t => k * f t) = k * s.diff m v f := by
  rw [diff, diff, Law.mul_expect, Law.mul_expect, mul_sub]

lemma diff_swap {α : Type} (m : ℕ) (v : V p) (P : Law α) (f : α → ℤ → ℝ) :
    P.expect (fun a => s.diff m v (f a)) =
      s.diff m v (fun t => P.expect (fun a => f a t)) := by
  unfold diff
  rw [Law.expect_sub, Law.expect_swap P, Law.expect_swap P]

lemma diff_comm (m n : ℕ) (v w : V p) (f : ℤ → ℤ → ℝ) :
    s.diff m v (fun a => s.diff n w (f a)) =
      s.diff n w (fun b => s.diff m v (fun a => f a b)) := by
  unfold diff
  simp only [Law.expect_sub]
  rw [Law.expect_swap (s.K.μ m (s.N v)) (s.K.μ n (s.N w)),
    Law.expect_swap (s.K.μ m (s.N v)) (s.K.μ n (s.L w)),
    Law.expect_swap (s.K.μ m (s.L v)) (s.K.μ n (s.N w)),
    Law.expect_swap (s.K.μ m (s.L v)) (s.K.μ n (s.L w))]
  ring

lemma diff_split {m : ℕ} (hm : m < p.k*p.m*p.m) (v : V p) (f : ℤ → ℝ) :
    s.diff m v f = (s.K.ν m).expect (fun b => s.diff (m+1) v (fun u => f (b+u))) := by
  obtain ⟨h₁,h₂,h₃⟩ := s.ranges v
  unfold diff
  rw [s.K.split m _ hm h₁ (h₂.trans h₃),
    s.K.split m _ hm (h₁.trans h₂) h₃, Law.expect_conv, Law.expect_conv, Law.expect_sub]

def localAvg (m : ℕ) (q : Fin p.m) (F : Test p) (v : V p) (y : X p) : ℝ :=
  s.diff m v fun t => F v (y + axis q t)

def avgPair (m : ℕ) (q : Fin p.m) (c : V p → ℝ) (F : Test p) : ℝ :=
  s.P.expect fun v => (cloud p s.K.ϑ).expect fun y => c v * s.localAvg m q F v y

lemma avg_unroll (m : ℕ) (q : Fin p.m) (c : V p → ℝ) (F : Test p) :
    s.avgPair m q c F = s.P.expect (fun v => c v *
      s.diff m v (fun t => (cloud p s.K.ϑ).expect (fun y => F v (y + axis q t)))) := by
  apply s.P.expect_congr
  intro v _
  rw [Law.mul_expect]
  unfold localAvg
  rw [diff_swap]

lemma avg_move {m : ℕ} (hm : m ≤ p.k*p.m*p.m) (q : Fin p.m) {c : V p → ℝ} (hc : s.coeff c)
    {F : Test p} (hf : Small F) :
    |s.avgPair m q c F - s.avgPair m (anchor p) c F| ≤ 4*s.l := by
  rw [avg_unroll, avg_unroll]
  apply diff_exp
  intro v _
  apply diff_coeff (hc.1 v)
  rw [diff, diff, show 4*s.l = 2*(2*s.l) by ring]
  obtain ⟨h₁,h₂,h₃⟩ := s.ranges v
  exact diff_diff
    (diff_exp _ fun t h => move_zero _ _ (hf v) q t _ (s.K.shiftϑ m _ hm h₁
      (h₂.trans h₃) t h))
    (diff_exp _ fun t h => move_zero _ _ (hf v) q t _ (s.K.shiftϑ m _ hm
      (h₁.trans h₂) h₃ t h))

def joint (i : Ix p) (R : V p → V p → ℝ) : ℝ :=
  s.P.expect fun v => s.rv.expect fun a => s.rv.expect fun b =>
    R (update v i a) (update v i b)

lemma joint_symm (i : Ix p) (R : V p → V p → ℝ) :
    s.joint i (fun v w => R w v) = s.joint i R := by
  exact s.P.expect_congr fun v _ => s.rv.expect_swap s.rv
    (fun a b => R (update v i b) (update v i a))

lemma joint_reduce (i : Ix p) (R : V p → V p → ℝ) :
    s.joint i R = s.rv.expect (fun a => s.P.expect (fun v => R v (update v i a))) := by
  rw [Law.expect_swap s.rv s.P, s.res i (fun v => s.rv.expect (fun a => R v (update v i a)))]
  unfold joint
  simp only [update_idem]

lemma joint_add (i : Ix p) (R T : V p → V p → ℝ) :
    s.joint i (fun v w => R v w + T v w) = s.joint i R + s.joint i T := by
  simp only [joint, Law.expect_add]

lemma joint_mono (i : Ix p) {R T : V p → V p → ℝ} (h : ∀ v w, R v w ≤ T v w) :
    s.joint i R ≤ s.joint i T :=
  s.P.expect_mono fun _ _ => s.rv.expect_mono fun _ _ => s.rv.expect_mono fun _ _ => h _ _

def cross (m : ℕ) (q : Fin p.m) (G : Test p) (v w : V p) : ℝ :=
  (cloud p s.K.ϑ).expect fun y => s.localAvg m q G v y * s.localAvg m q G w y

lemma cross_symm (m : ℕ) (q : Fin p.m) (G : Test p) (v w : V p) :
    s.cross m q G v w = s.cross m q G w v := by
  exact (cloud p s.K.ϑ).expect_congr fun _ _ => mul_comm _ _

lemma cross_bound (m : ℕ) (q : Fin p.m) {G : Test p} (hg : Small G) (v w : V p) :
    |s.cross m q G v w| ≤ 4 := by
  apply Law.abs_expect_le_of_bound
  intro y _
  rw [abs_mul]
  calc
    _ ≤ (2:ℝ) * 2 := mul_le_mul
      (s.diff_bound m v _ fun _ => hg _ _)
      (s.diff_bound m w _ fun _ => hg _ _) (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

lemma local_prod (m : ℕ) (q : Fin p.m) {F B G : Test p}
    (h : ∀ v x, F v x = B v x * G v x) (hB : Col q B) (v : V p) (y : X p) :
    s.localAvg m q F v y = B v y * s.localAvg m q G v y := by
  unfold localAvg
  simp only [h, show ∀ v x t, B v (x + axis q t) = B v x from hB]
  exact s.diff_free _ _ _ _

lemma local_square (m : ℕ) (q : Fin p.m) (i : Ix p) (c : V p → ℝ) (G : Test p) (v : V p) :
    (cloud p s.K.ϑ).expect (fun y =>
      (s.rv.expect (fun a => c (update v i a) * s.localAvg m q G (update v i a) y))^2) =
      s.rv.expect (fun a => s.rv.expect (fun b =>
        c (update v i a) * c (update v i b) *
        s.cross m q G (update v i a) (update v i b))) := by
  let A := cloud p s.K.ϑ
  let Z := fun y a => c (update v i a) * s.localAvg m q G (update v i a) y
  calc
    _ = A.expect (fun y => s.rv.expect fun a => s.rv.expect fun b =>
        Z y a * Z y b) := by
      simp only [Z, A, Law.mul_expect, Law.expect_mul, sq]
    _ = _ := by
      rw [Law.expect_swap A s.rv]
      apply s.rv.expect_congr
      intro a _
      rw [Law.expect_swap A s.rv]
      apply s.rv.expect_congr
      intro b _
      unfold cross
      rw [← Law.mul_expect]
      apply A.expect_congr
      intro y _
      unfold Z
      ring

/-- The Cauchy–Schwarz step with two independent refreshes of one row. -/
lemma erase_one (m : ℕ) (q : Fin p.m) (i : Ix p) (c : V p → ℝ) {F B G : Test p}
    (hb : Small B) (hr : Row i B) (hx : Col q B)
    (h : ∀ v x, F v x = B v x * G v x) :
    s.avgPair m q c F ^ 2 ≤ s.joint i (fun v w => c v * c w * s.cross m q G v w) := by
  let A := cloud p s.K.ϑ
  unfold avgPair joint
  rw [s.res i (fun v => A.expect fun y => c v * s.localAvg m q F v y)]
  apply (s.P.sq_expect_le _).trans
  apply s.P.expect_mono
  intro v _
  rw [← s.local_square m q i c G v, Law.expect_swap s.rv A]
  apply (A.sq_expect_le _).trans
  apply A.expect_mono
  intro y _
  have he :
      s.rv.expect (fun a => c (update v i a) * s.localAvg m q F (update v i a) y)
      = B v y * s.rv.expect (fun a =>
          c (update v i a) * s.localAvg m q G (update v i a) y) := by
    rw [← Law.mul_expect]
    apply s.rv.expect_congr
    intro a _
    rw [s.local_prod m q h hx, hr, mul_left_comm]
  rw [he, mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hb v y) 2

def before (v w : V p) : Prop := (s.L v : ℝ) ≤ s.l * s.N w

lemma before_asymm {v w : V p} (h : s.before v w) : ¬ s.before w v := by
  have aux (z : V p) : s.l * s.N z < s.L z := by
    have hp : (0:ℝ) < s.N z := by exact_mod_cast s.hM.trans_le (s.ranges z).1
    exact (mul_lt_of_lt_one_left hp (by linarith only [s.hl'] : s.l < 1)).trans_le
      (by exact_mod_cast (s.ranges z).2.1)
  exact not_le.mpr ((aux v).trans_le h |>.trans (aux w))

def coef (c : V p → ℝ) (v w : V p) : ℝ := if s.before v w then c v * c w else 0

def bad (v w : V p) : ℝ :=
  if s.E v ∧ s.E w ∧ s.l * s.N w < s.L v ∧ s.l * s.N v < s.L w then 1 else 0

lemma bad_nonneg (v w : V p) : 0 ≤ s.bad v w := by unfold bad; split <;> norm_num

lemma ordered_split (m : ℕ) (q : Fin p.m) {c : V p → ℝ} (hc : s.coeff c) {G : Test p} (hg : Small G)
    (v w : V p) :
    c v * c w * s.cross m q G v w ≤ s.coef c v w * s.cross m q G v w +
      s.coef c w v * s.cross m q G w v + 4 * s.bad v w := by
  have hb := s.bad_nonneg v w
  rw [s.cross_symm m q G w v]
  by_cases hvw : s.before v w
  · simp only [coef, ite_eq_left hvw, ite_eq_right (s.before_asymm hvw), zero_mul, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hwv : s.before w v
  · simp only [coef, ite_eq_right hvw, ite_eq_left hwv, zero_mul, zero_add, mul_comm (c w) (c v)]
    exact le_add_of_nonneg_right (by positivity)
  simp only [coef, ite_eq_right hvw, ite_eq_right hwv, zero_mul, zero_add]
  by_cases hv : s.E v
  · by_cases hw : s.E w
    · rw [bad, ite_eq_left ⟨hv,hw,lt_of_not_ge hvw,lt_of_not_ge hwv⟩, mul_one]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unit_mul (hc.1 v) (hc.1 w))).trans
        (s.cross_bound m q hg v w)
    · rw [hc.2 _ hw, mul_zero, zero_mul]
      positivity
  · rw [hc.2 _ hv, zero_mul, zero_mul]
    positivity

lemma bound_pairs (m : ℕ) (q : Fin p.m) (i : Ix p) {c : V p → ℝ} (hc : s.coeff c)
    {G : Test p} (hg : Small G) :
    s.joint i (fun v w => c v * c w * s.cross m q G v w) ≤
      2 * s.joint i (fun v w => s.coef c v w * s.cross m q G v w) +
        4 * s.B^2 * s.γ ^ p.E := by
  apply (s.joint_mono i (s.ordered_split m q hc hg)).trans
  rw [joint_add, joint_add, s.joint_symm i (fun v w => s.coef c v w * s.cross m q G v w),
    two_mul]
  apply add_le_add_right
  have h : s.joint i s.bad ≤ s.B^2 * s.γ ^ p.E := s.P.expect_le (fun v _ => s.conf i v)
  have eq : s.joint i (fun v w => 4*s.bad v w) = 4*s.joint i s.bad := by
    simp only [joint, Law.mul_expect]
  rw [eq]
  linarith only [h]

lemma diff_right (m : ℕ) (v : V p) (f : ℤ → ℝ) (k : ℝ) :
    s.diff m v (fun t => f t * k) = s.diff m v f * k := by
  rw [diff, diff, Law.expect_mul, Law.expect_mul, sub_mul]

lemma shift_long {m : ℕ} (hm : m < p.k*p.m*p.m) {v w : V p} (h : s.before v w)
    {n : ℕ} (hn : s.M ≤ n) (hn' : n ≤ s.L v) {u : ℤ}
    (hu : u ∈ (s.K.μ (m+1) n).support) (g : ℤ → ℝ) (hg : ∀ t, |g t| ≤ 1) :
    |s.diff m w g - s.diff m w (fun t => g (t+u))| ≤ 12*s.l := by
  obtain ⟨hw, hw', hw''⟩ := s.ranges w
  have H (l : ℕ) (hl : s.N w ≤ l) (hl' : l ≤ s.U) :
      |(s.K.μ m l).expect g - (s.K.μ m l).expect (fun t => g (t+u))| ≤ 6*s.l := by
    have hr : (n:ℝ) ≤ s.l*l := calc
      (n : ℝ) ≤ s.L v := by exact_mod_cast hn'
      _ ≤ s.l * s.N w := h
      _ ≤ s.l*l := mul_le_mul_of_nonneg_left (by exact_mod_cast hl) s.hl.le
    have ht := s.K.shiftμ m l n hm (hw.trans hl) hl' hn
      (hn'.trans (s.ranges v).2.2) hr u hu g hg
    rw [Law.expect_shift, abs_sub_comm] at ht
    exact ht
  rw [diff, diff, show 12*s.l = 2*(6*s.l) by ring]
  exact diff_diff (H _ le_rfl (hw'.trans hw'')) (H _ hw' hw'')

/-- Replace the longer kernel's argument by h+u, after splitting the shorter one. -/
lemma shift_pair {m : ℕ} (hm : m < p.k*p.m*p.m) {v w : V p} (h : s.before v w)
    (f g : ℤ → ℝ) (hf : ∀ t, |f t| ≤ 1) (hg : ∀ t, |g t| ≤ 1) :
    |s.diff m v f * s.diff m w g -
      (s.K.ν m).expect (fun b => s.diff m w fun t =>
        s.diff (m+1) v fun u => f (b+u) * g (t+u))| ≤ 24*s.l := by
  rw [s.diff_split hm, ← Law.expect_mul]
  apply diff_exp
  intro b _
  rw [← s.diff_right, s.diff_comm m (m+1) w v]
  have H (n : ℕ) (hn : s.M ≤ n) (hn' : n ≤ s.L v) :
      |(s.K.μ (m+1) n).expect (fun u => f (b+u) * s.diff m w g) -
        (s.K.μ (m+1) n).expect (fun u => s.diff m w fun t => f (b+u) * g (t+u))| ≤
        12*s.l := by
    apply diff_exp
    intro u hu
    rw [s.diff_free]
    exact diff_coeff (hf _) (s.shift_long hm h hn hn' hu g hg)
  obtain ⟨hv,hv',_⟩ := s.ranges v
  rw [show 24*s.l = 2*(12*s.l) by ring]
  exact diff_diff (H _ hv hv') (H _ (hv.trans hv') le_rfl)

def joined (m : ℕ) (q : Fin p.m) (G : Test p) (v w : V p) (b t : ℤ) : ℝ :=
  (cloud p s.K.ϑ).expect fun y => s.diff (m+1) v fun u =>
    G v (y + axis q (b+u)) * G w (y + axis q (t+u))

def main (m : ℕ) (q : Fin p.m) (G : Test p) (v w : V p) : ℝ :=
  (s.K.ν m).expect fun b => s.diff m w (s.joined m q G v w b)

lemma shift_cross {m : ℕ} (hm : m < p.k*p.m*p.m) (q : Fin p.m) {G : Test p} (hg : Small G)
    {v w : V p} (h : s.before v w) :
    |s.cross m q G v w - s.main m q G v w| ≤ 24*s.l := by
  unfold main joined
  simp_rw [← s.diff_swap]
  rw [Law.expect_swap (s.K.ν m)]
  apply diff_exp
  intro y _
  exact s.shift_pair hm h (fun t => G v (y + axis q t)) (fun t => G w (y + axis q t))
    (fun _ => hg _ _) (fun _ => hg _ _)

lemma apply_shift {m : ℕ} (hm : m < p.k*p.m*p.m) (q : Fin p.m) (i : Ix p)
    {c : V p → ℝ} (hc : s.coeff c) {G : Test p} (hg : Small G) :
    s.joint i (fun v w => s.coef c v w * s.cross m q G v w) ≤
      s.joint i (fun v w => s.coef c v w * s.main m q G v w) + 24*s.l := by
  have eq : s.joint i (fun _ _ => 24*s.l) = 24*s.l := by simp only [joint, Law.expect_const]
  nth_rw 1 [← eq]
  rw [← s.joint_add]
  apply s.joint_mono
  intro v w
  by_cases h : s.before v w
  · rw [coef, ite_eq_left h]
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
      (diff_coeff (unit_mul (hc.1 v) (hc.1 w)) (s.shift_cross hm q hg h)))
  · rw [coef, ite_eq_right h, zero_mul, zero_mul, zero_add]
    exact mul_nonneg (by norm_num) s.hl.le

def Bound (m : ℕ) (B : ℝ) : Prop :=
  ∀ c : V p → ℝ, s.coeff c → ∀ F : Test p, Allowed m F →
    |s.avgPair m (anchor p) c F| ≤ B

lemma move_bound {m : ℕ} (hm : m ≤ p.k*p.m*p.m) (q : Fin p.m) {B : ℝ} (hb : s.Bound m B)
    {c : V p → ℝ} (hc : s.coeff c) {F : Test p} (hf : Allowed m F) :
    |s.avgPair m q c F| ≤ B + 4*s.l := by
  have h₁ := s.avg_move hm q hc hf.small
  have h₃ := hb c hc F hf
  rw [abs_le] at h₁ h₃ ⊢
  constructor <;> linarith

lemma coeff_pair {c : V p → ℝ} (hc : s.coeff c) (i : Ix p) (a : ℤ) :
    s.coeff (fun v => s.coef c v (update v i a)) := by
  constructor
  · intro v
    unfold coef
    dsimp only
    split
    · exact unit_mul (hc.1 _) (hc.1 _)
    · simp
  · intro v h
    simp only [coef, hc.2 v h, zero_mul, ite_self]

def doubled (G : Test p) (q : Fin p.m) (i : Ix p) (a b : ℤ) (z : V p → ℤ) : Test p :=
  fun v x => G v (x + axis q b) * G (update v i a) (x + axis q (z (update v i a)))

lemma joined_eq (m : ℕ) (q : Fin p.m) (G : Test p) (i : Ix p) (a b : ℤ) (z : V p → ℤ) (v : V p) :
    s.joined m q G v (update v i a) b (z (update v i a)) =
      (cloud p s.K.ϑ).expect (s.localAvg (m+1) q (doubled G q i a b z) v) := by
  unfold joined localAvg doubled
  simp only [axis_add,
    ← add_assoc, add_right_comm _ (axis q b), add_right_comm _ (axis q (z (update v i a)))]

lemma joined_bound {m : ℕ} {q : Fin p.m} (hm : m < p.k*p.m*p.m) (i : Ix p) (he : m = slot q i)
    {B : ℝ} (hb : s.Bound (m+1) B)
    {c : V p → ℝ} (hc : s.coeff c) {G : Test p} (hg : Allowed (m+1) G)
    (a b : ℤ) (z : V p → ℤ) :
    |s.P.expect (fun v => s.coef c v (update v i a) *
      s.joined m q G v (update v i a) b (z (update v i a)))| ≤ B + 4*s.l := by
  have hh : Allowed (m+1) (doubled G q i a b z) :=
    (hg.first q b).join (hg.second i he a z)
  have ht := s.move_bound hm q hb (s.coeff_pair hc i a) hh
  unfold avgPair at ht
  simp only [Law.mul_expect] at ht
  simp_rw [s.joined_eq]
  exact ht

/-- Aggregate the second copy using a random vector indexed by all lengths. -/
lemma main_bound {m : ℕ} {q : Fin p.m} (hm : m < p.k*p.m*p.m) (i : Ix p) (he : m = slot q i)
    {B : ℝ} (hb : s.Bound (m+1) B)
    {c : V p → ℝ} (hc : s.coeff c) {G : Test p} (hg : Allowed (m+1) G) :
    s.joint i (fun v w => s.coef c v w * s.main m q G v w) ≤ 2*(B+4*s.l) := by
  obtain ⟨R, hR⟩ := sampler (s.K.μ m) (s.U+1)
  rw [s.joint_reduce]
  apply s.rv.expect_le
  intro a _
  unfold main
  simp_rw [← Law.mul_expect]
  rw [Law.expect_swap s.P (s.K.ν m)]
  apply Law.expect_le
  intro b _
  let J := fun (v : V p) (h : ℕ → ℤ) (z : V p → ℕ) =>
    s.coef c v (update v i a) * s.joined m q G v (update v i a) b (h (z (update v i a)))
  have ha (v : V p) :
      s.coef c v (update v i a) * s.diff m (update v i a) (s.joined m q G v (update v i a) b) =
      R.expect (fun h => J v h s.N - J v h s.L) := by
    let w := update v i a
    obtain ⟨_,hn,hl⟩ := s.ranges w
    dsimp only [J]
    rw [Law.expect_sub, Law.mul_expect, Law.mul_expect,
      hR _ (Nat.lt_succ_of_le (hn.trans hl)), hR _ (Nat.lt_succ_of_le hl), diff, mul_sub]
  simp_rw [ha]
  rw [Law.expect_swap s.P R]
  apply R.expect_le
  intro h _
  rw [Law.expect_sub]
  have hn := s.joined_bound hm i he hb hc hg a b (fun w => h (s.N w))
  have hl := s.joined_bound hm i he hb hc hg a b (fun w => h (s.L w))
  change s.P.expect (fun v => J v h s.N) -
    s.P.expect (fun v => J v h s.L) ≤ _
  exact (sub_le_sub (abs_le.mp hn).2 (abs_le.mp hl).1).trans (by linarith)

lemma trivial_bound (m : ℕ) (q : Fin p.m) {c : V p → ℝ} (hc : s.coeff c)
    {F : Test p} (hf : Small F) : |s.avgPair m q c F| ≤ 2 := by
  apply s.P.abs_expect_le_of_bound
  intro v _
  apply Law.abs_expect_le_of_bound
  intro y _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc.1 v)).trans
    (s.diff_bound _ _ _ fun t => hf _ _)

lemma move_square {m : ℕ} (hm : m ≤ p.k*p.m*p.m) (q : Fin p.m)
    {c : V p → ℝ} (hc : s.coeff c) {F : Test p} (hf : Small F) :
    s.avgPair m (anchor p) c F ^ 2 ≤ s.avgPair m q c F ^ 2 + 16*s.l := by
  let a := s.avgPair m (anchor p) c F
  let b := s.avgPair m q c F
  have h : |b-a| ≤ 4*s.l := s.avg_move hm q hc hf
  have hk : |b+a| ≤ 4 :=
    (abs_add_le b a).trans ((add_le_add (s.trivial_bound m q hc hf)
      (s.trivial_bound m (anchor p) hc hf)).trans (by norm_num))
  have hv : |(b-a)*(b+a)| ≤ 4*s.l*4 := by
    rw [abs_mul]
    exact mul_le_mul h hk (abs_nonneg _) ((abs_nonneg _).trans h)
  change a^2 ≤ b^2 + 16*s.l
  nlinarith only [(abs_le.mp hv).1]

theorem step {m : ℕ} (hm : m < p.k*p.m*p.m) {B : ℝ} (hb : s.Bound (m+1) B)
    {c : V p → ℝ} (hc : s.coeff c) {F : Test p} (hf : Allowed m F) :
    s.avgPair m (anchor p) c F ^ 2 ≤ 4*s.B^2*s.γ^p.E + 80*s.l + 4*B := by
  obtain ⟨q,i,he⟩ := slot_cover m hm
  obtain ⟨A,G,ha,hr,hx,hg,h⟩ := hf.peel i he
  have h₀ := s.move_square hm.le q hc hf.small
  have h₁ := s.erase_one m q i c ha hr hx h
  have h₂ := s.bound_pairs m q i hc hg.small
  have h₃ := s.apply_shift hm q i hc hg.small
  have h₄ := s.main_bound hm i he hb hc hg
  linarith only [h₀,h₁,h₂,h₃,h₄]

lemma last_bound (B : ℝ) (hB : 0 ≤ B) : s.Bound (p.k*p.m*p.m) B := by
  intro c _ F hf
  have eq : s.avgPair (p.k*p.m*p.m) (anchor p) c F = 0 := by
    simp only [avgPair, localAvg, hf.last, diff, Law.expect_const, sub_self, mul_zero]
  rw [eq, abs_zero]
  exact hB

lemma scalar {u v w y : ℝ} (hv : v ≤ y) (hw : w ≤ y) (hy : 0 ≤ y) (hu : 1 ≤ u) :
    4*u^2*v + 80*w + 4*(64*u*y) ≤ (64*u)^2*y := by
  calc
    _ ≤ 4*u^2*y + 80*y + 4*(64*u*y) := by
      exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
        (mul_le_mul_of_nonneg_left hw (by norm_num))) _
    _ = (4*u^2 + 80 + 256*u)*y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hy

lemma induction_bound (h : s.γ+s.θ ≤ 1) {m : ℕ} (hm : m ≤ p.k*p.m*p.m) :
    s.Bound m (64*s.B * (s.γ+s.θ) ^ (2^m : ℕ)) := by
  have ht := s.ht
  have hg := s.hg
  have hb := s.hB
  have hn : 0 ≤ s.γ+s.θ := add_nonneg hg ht.le
  induction hm using Nat.decreasingInduction with
  | self => exact s.last_bound _ (by positivity)
  | of_succ m hm ih =>
    intro c hc F hf
    have he : 2^(m+1) ≤ p.E := Nat.pow_le_pow_right (n:=2) (by decide) hm
    have h₁ : s.γ ^ p.E ≤ (s.γ+s.θ) ^ (2^(m+1) : ℕ) :=
      (pow_le_pow_left₀ hg (le_add_of_nonneg_right ht.le) _).trans
        (pow_le_pow_of_le_one hn h he)
    have h₂ : s.l ≤ (s.γ+s.θ) ^ (2^(m+1) : ℕ) :=
      s.he.trans ((pow_le_pow_left₀ ht.le (le_add_of_nonneg_left hg) _).trans
        (pow_le_pow_of_le_one hn h he))
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, ← pow_mul, ← pow_succ]
    exact (s.step hm ih hc hf).trans (scalar h₁ h₂ (pow_nonneg hn _) hb)

lemma initial : s.Bound 0 (64*s.B*(s.γ+s.θ)) := by
  by_cases h : s.γ+s.θ ≤ 1
  · simpa only [pow_zero,pow_one] using (s.induction_bound h (m := 0) (Nat.zero_le _))
  intro c hc F hf
  exact (s.trivial_bound _ _ hc hf.small).trans (by nlinarith [s.hB])

end Setup

def combined (F : Fin p.k → Fin p.m → Test p) : Test p :=
  fun v x => ∏ i, ∏ q, F i q v x

lemma allowed_combined (F : Fin p.k → Fin p.m → Test p)
    (hf : ∀ i q v x, |F i q v x| ≤ 1)
    (hf₁ : ∀ i q v t x, F i q (update v (i,q) t) x = F i q v x)
    (hf₂ : ∀ i q v x t, F i q v (update x q t) = F i q v x) :
    Allowed 0 (combined F) := by
  apply allowed_prod (fun i v x => ∏ q, F i q v x)
  intro i
  apply allowed_prod (F i)
  intro q
  exact .cell (i,q) q (Nat.zero_le _) (hf i q) (hf₁ i q) (by
    intro v x t
    rw [axis_update, hf₂])

end CancelAux

open CancelAux in
theorem cancel {p : Profile} {M U : ℕ} {lam γ θ B : ℝ}
    (K : KernelFamily p M U lam) (hM : 0 < M) (hB : 1 ≤ B)
    (hlam : 0 < lam) (hlam' : lam ≤ 1 / 100)
    (hg : 0 ≤ γ) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (ht : lam ≤ θ ^ p.E)
    (rv : Law ℤ)
    (N L : (Fin p.k × Fin p.m → ℤ) → ℕ)
    (hNL : ∀ v, M ≤ N v ∧ N v ≤ L v ∧ L v ≤ U)
    (c : (Fin p.k × Fin p.m → ℤ) → ℝ) (hc : ∀ v, |c v| ≤ 1)
    (E : (Fin p.k × Fin p.m → ℤ) → Prop) (hczero : ∀ v, ¬ E v → c v = 0)
    (hconf : ∀ (j : Fin p.k × Fin p.m) (v : Fin p.k × Fin p.m → ℤ),
      rv.expect (fun a => rv.expect (fun b =>
        let x := Function.update v j a
        let y := Function.update v j b
        if E x ∧ E y ∧ lam * N y < L x ∧ lam * N x < L y
        then (1:ℝ) else 0)) ≤ B^2 * γ ^ p.E)
    (F : Fin p.k → Fin p.m → (Fin p.k × Fin p.m → ℤ) → (Fin p.m → ℤ) → ℝ)
    (hf : ∀ i q v x, |F i q v x| ≤ 1)
    (hf₁ : ∀ i q v t x, F i q (Function.update v (i,q) t) x = F i q v x)
    (hf₂ : ∀ i q v x t, F i q v (Function.update x q t) = F i q v x) :
    let term := fun v n => (K.μ 0 n).expect (fun τ =>
      (Law.iid (Fin p.m) K.ϑ).expect (fun u =>
        ∏ i, ∏ q, F i q v (pivot (anchor p) τ u)))
    |(Law.iid (Fin p.k × Fin p.m) rv).expect
      (fun v => c v * (term v (N v) - term v (L v)))| ≤ 64 * B * (γ + θ) := by
  let s : Setup p :=
    ⟨M,U,lam,γ,θ,B,hB,K,hM,hlam,hlam',hg,hθ,hθ',ht,Law.iid (Ix p) rv,rv,
      Law.expect_update rv,N,L,hNL,E,hconf⟩
  have h := s.initial c ⟨hc,hczero⟩ _ (allowed_combined F hf hf₁ hf₂)
  rw [Setup.avg_unroll] at h
  simpa only [s, Setup.diff, cloud, Law.expect_map, combined, balance_pivot] using h

/- Push forward the product law in Qiu, Hexagon 2612.03576v1,
Section 4, (4.23)–(4.29). Adapted from our three-observable argument.
Both ends of the rectangle are enlarged to allow signed slopes.
No conditioning is used in resampling a single auxiliary coordinate. -/
namespace ApplyAux

open Finset

abbrev Key (p : Profile) := Fin p.k × Fin p.m
abbrev Row (p : Profile) := Key p → ℤ
abbrev Point := ℤ × ℤ

variable {p : Profile} {B : ℝ} {Γ : Frequencies} {M₀ U : ℕ}

def times (U : ℕ) : Finset ℤ := Icc 1 U

lemma times_card (U : ℕ) : (times U).card = U := by
  simp [times, Int.card_Icc]

lemma times_ne {U : ℕ} (h : 0 < U) : (times U).Nonempty :=
  card_pos.mp ((times_card U).symm ▸ h)

def oneLaw {U : ℕ} (h : 0 < U) : Law ℤ := Law.uniform (times U) (times_ne h)

def rowLaw (p : Profile) {U : ℕ} (h : 0 < U) : Law (Row p) :=
  Law.iid (Key p) (oneLaw h)

def Valid (U : ℕ) (v : Row p) : Prop := ∀ i, v i ∈ times U

lemma valid_of_mem {h : 0 < U} {v : Row p} (hv : v ∈ (rowLaw p h).support) :
    Valid U v := by
  intro i
  exact (Law.mem_support_uniform _ _ _).mp ((Law.mem_support_iid _ _ _).mp hv i)

lemma one_expect {U : ℕ} (h : 0 < U) (g : ℤ → ℝ) :
    (oneLaw h).expect g = (U : ℝ)⁻¹ * ∑ t ∈ times U, g t := by
  rw [oneLaw, Law.expect_uniform, times_card]

def offset (v : Row p) : ℤ := ∑ j, p.a j.1 * v j
def total (v : Row p) : ℤ := ∑ j, v j

def xx (z : Point) (v : Row p) : ℤ := z.1 - offset v
def yy (z : Point) (v : Row p) : ℤ := z.2 + total v
def atX (z : Point) (v : Row p) : ℕ := (xx z v).toNat
def active (X : Finset ℕ) (U : ℕ) (z : Point) (v : Row p) : Prop :=
  0 ≤ xx z v ∧ atX z v ∈ X ∧ yy z v ∈ times U

def place (v : Row p) (x : ℕ) (y : ℤ) : Point := ((x : ℤ) + offset v, y - total v)

lemma num_coords (p : Profile) : 1 ≤ p.k * p.m :=
  Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by have := p.hk; omega) (by have := p.hm; omega))

lemma sum_le {f : Key p → ℤ} {b : ℤ} (h : ∀ i, f i ≤ b) :
    (∑ i, f i) ≤ ((p.k*p.m:ℕ):ℤ) * b := by
  calc
    _ ≤ ∑ _i : Key p, b := sum_le_sum fun i _ => h i
    _ = _ := by simp [Key]

lemma row_ranges {v : Row p} (hv : Valid U v) :
    |offset v| ≤ ((p.k*p.m:ℕ):ℤ) * p.M * U ∧
    0 ≤ total v ∧ total v ≤ ((p.k*p.m:ℕ):ℤ) * U := by
  have h (i : Key p) : 1 ≤ v i ∧ v i ≤ (U:ℤ) := mem_Icc.mp (hv i)
  refine ⟨?_, Finset.sum_nonneg (fun i _ => le_trans (by decide) (h i).1),
    sum_le (fun i => (h i).2)⟩
  rw [mul_assoc]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le
  intro j
  have ha := p.le j.1
  have hi := h j
  rw [abs_mul]
  rw [← Int.natCast_natAbs (p.a j.1), abs_of_nonneg (by omega : 0 ≤ v j)]
  exact mul_le_mul (by exact_mod_cast ha) hi.2 (by omega) (by positivity)

def column (z : Point) (v : Row p) (q : Fin p.m) : ℤ :=
  (∑ j : Key p, if j.2 = q then v j else 0) + if q = anchor p then z.2 else 0

lemma column_sum (z : Point) (v : Row p) : ∑ q, column z v q = yy z v := by
  unfold column yy total
  rw [sum_add_distrib, sum_comm]
  simp [add_comm]

lemma column_valid {v : Row p} (hv : Valid U v) (x : ℕ)
    (y : ℤ) (hy : y ∈ times U) :
    (∑ q, column (place v x y) v q) = y ∧
      ∀ q, |column (place v x y) v q| ≤ 4*((p.k*p.m:ℕ):ℤ)*U := by
  refine ⟨by rw [column_sum]; simp [yy, place], fun q => ?_⟩
  have h0 : 0 ≤ ∑ j : Key p, if j.2 = q then v j else 0 := by
    refine Finset.sum_nonneg fun i _ => ?_
    have := (mem_Icc.mp (hv i)).1
    split <;> omega
  have h1 : (∑ j : Key p, if j.2 = q then v j else 0) ≤ ((p.k*p.m:ℕ):ℤ)*U := by
    apply sum_le
    intro i
    have := (mem_Icc.mp (hv i)).2
    split <;> omega
  have h2 : (U:ℤ) ≤ ((p.k*p.m:ℕ):ℤ)*U := by
    exact_mod_cast (Nat.le_mul_of_pos_left U (num_coords p))
  have h3 := mem_Icc.mp hy
  have h4 := row_ranges hv
  rw [mul_assoc, column, abs_le]
  simp only [place]
  split <;> omega

lemma column_other (z : Point) (v : Row p) (j : Key p) (a : ℤ)
    {q : Fin p.m} (hq : q ≠ j.2) :
    column z (Function.update v j a) q = column z v q := by
  unfold column
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [Ne.symm hq]
  · rw [Function.update_of_ne hi]

lemma offset_shift (v : Row p) (j : Key p) (t : ℤ) :
    offset (Function.update v j t) - offset v = p.a j.1 * (t - v j) := by
  unfold offset
  rw [← sum_sub_distrib, Finset.sum_eq_single j]
  · simp [mul_sub]
  · intro i _ hi
    rw [Function.update_of_ne hi, sub_self]
  · simp

lemma total_shift (v : Row p) (j : Key p) (t : ℤ) :
    total (Function.update v j t) - total v = t - v j := by
  unfold total
  rw [← sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Function.update_of_ne hi, sub_self]
  · simp

lemma pivot_shift (z : Point) (v : Row p) (j : Key p) (t : ℤ) :
    xx z (Function.update v j t) + p.a j.1 * yy z (Function.update v j t) =
    xx z v + p.a j.1 * yy z v := by
  unfold xx yy
  linear_combination p.a j.1 * (total_shift v j t) - offset_shift v j t

lemma row_inj {z : Point} {v : Row p} (i : Key p) {a b : ℤ}
    (ha : 0 ≤ xx z (Function.update v i a))
    (hb : 0 ≤ xx z (Function.update v i b))
    (h : atX z (Function.update v i a) = atX z (Function.update v i b)) :
    a = b := by
  have he := congrArg Int.ofNat h
  simp only [atX, Int.ofNat_eq_natCast, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at he
  unfold xx at he
  have he' : p.a i.1 * (a - v i) = p.a i.1 * (b - v i) := by
    rw [← offset_shift, ← offset_shift, sub_right_inj.mp he]
  exact sub_left_inj.mp (mul_left_cancel₀ (p.nz i.1) he')

lemma place_x (v : Row p) (x : ℕ) (y : ℤ) : xx (place v x y) v = x := by
  simp [xx, place]

lemma place_y (v : Row p) (x : ℕ) (y : ℤ) : yy (place v x y) v = y := by
  simp [yy, place]

lemma place_index (v : Row p) (x : ℕ) (y : ℤ) : atX (place v x y) v = x := by
  simp [atX, place_x]

lemma place_active {X : Finset ℕ} {U x : ℕ} {y : ℤ} (v : Row p)
    (hx : x ∈ X) (hy : y ∈ times U) : active X U (place v x y) v :=
  ⟨by rw [place_x]; exact_mod_cast Nat.zero_le x, (place_index v x y).symm ▸ hx,
    (place_y v x y).symm ▸ hy⟩

def rect (p : Profile) (a l U : ℕ) : Finset Point :=
  Ico ((a:ℤ)-((p.k*p.m*p.M*U:ℕ):ℤ)) ((a:ℤ)+l+((p.k*p.m*p.M*U:ℕ):ℤ)) ×ˢ
  Icc (1-((p.k*p.m*U:ℕ):ℤ)) (U:ℤ)

lemma rect_size (p : Profile) (a l U : ℕ) :
    (rect p a l U).card =
      (l + 2*(p.k*p.m*p.M*U)) * (U + p.k*p.m*U) := by
  rw [rect, card_product, Int.card_Ico, Int.card_Icc]
  congr 1 <;> omega

lemma rect_card (hB : Large p B) (a l U : ℕ) (hul : U ≤ l) :
    ((rect p a l U).card : ℝ) ≤ 6 * B^3 * l * U := by
  have hf := hB.floor
  have hb : 1 ≤ B := by linarith
  have hb' : 0 ≤ B := by linarith
  have hp := hB.aux
  have hm := hB.slope
  have hu : (U:ℝ) ≤ l := by exact_mod_cast hul
  have hp' : ((p.k*p.m:ℕ):ℝ) ≤ B := by linarith
  have hm' : (p.M:ℝ) ≤ B := by linarith
  have hx : ((l+2*(p.k*p.m*p.M*U):ℕ):ℝ) ≤ 3*B^2*l := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ (B^2)*l + 2*(B*B*l) := by
        apply add_le_add
        · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)
        · gcongr
      _ = _ := by ring
  have hy : ((U+p.k*p.m*U:ℕ):ℝ) ≤ 2*B*U := by
    rw [Nat.cast_add, Nat.cast_mul]
    calc
      _ ≤ B*U + B*U := add_le_add (le_mul_of_one_le_left (by positivity) hb)
        (mul_le_mul_of_nonneg_right hp' (by positivity))
      _ = _ := by ring
  rw [rect_size, Nat.cast_mul]
  calc
    _ ≤ (3*B^2*l) * (2*B*U) := by gcongr
    _ = _ := by ring

lemma place_mem {X : Finset ℕ} {a l U x : ℕ} {y : ℤ} {v : Row p}
    (hX : X ⊆ Ico a (a+l)) (hv : Valid U v) (hx : x ∈ X) (hy : y ∈ times U) :
    place v x y ∈ rect p a l U := by
  have h₁ := mem_Ico.mp (hX hx)
  have h₂ : 1 ≤ y ∧ y ≤ (U : ℤ) := mem_Icc.mp hy
  have h₃ := row_ranges hv
  rw [abs_le] at h₃
  simp only [place, rect, mem_product, mem_Ico, mem_Icc]
  push_cast at h₃ ⊢
  omega

lemma sum_place {X : Finset ℕ} {a l U : ℕ} {v : Row p}
    (hX : X ⊆ Ico a (a+l)) (hv : Valid U v) (g : Point → ℝ) :
    (∑ z ∈ rect p a l U, if active X U z v then g z else 0) =
      ∑ x ∈ X, ∑ y ∈ times U, g (place v x y) := by
  let S := (rect p a l U).filter (fun z => active X U z v)
  rw [← sum_filter]
  calc
    (∑ z ∈ S, g z) =
        ∑ p ∈ X ×ˢ times U, g (place v p.1 p.2) := by
      refine sum_bij' (fun z _ => (atX z v, yy z v)) (fun p _ => place v p.1 p.2)
        ?_ ?_ ?_ ?_ ?_
      · exact fun z hz => mem_product.mpr (mem_filter.mp hz).2.2
      · intro p hp
        obtain ⟨hx, hy⟩ := mem_product.mp hp
        exact mem_filter.mpr ⟨place_mem hX hv hx hy, place_active v hx hy⟩
      · intro z hz
        have h := (mem_filter.mp hz).2.1
        unfold xx at h
        apply Prod.ext <;> simp only [place, atX, xx, yy] <;> omega
      · intro p hp
        simp only [place_index, place_y]
      · intro z hz
        have h := (mem_filter.mp hz).2.1
        congr 1
        unfold xx at h
        apply Prod.ext <;> simp only [place, atX, xx, yy] <;> omega
    _ = _ := sum_product _ _ _

def endpoint (X : Finset ℕ) (U low : ℕ) (z : Point) (N : ℕ → ℕ) (v : Row p) : ℕ :=
  if active X U z v then N (atX z v) else low

lemma real_to_nat_clash {r₀ : ℝ} {L n m : ℕ} (hL : 1 ≤ r₀ * (2:ℝ)^L)
    (h : r₀ * (n:ℝ) < m) : n < 2^L * m := by
  have he : (n:ℝ) < 2^L * (m:ℝ) := by
    calc
      (n:ℝ) = 1*n := (one_mul _).symm
      _ ≤ (r₀ * 2^L) * n := by gcongr
      _ = 2^L * (r₀ * n) := by ring
      _ < 2^L * (m:ℝ) := by gcongr
  exact_mod_cast he

lemma pair_average {U : ℕ} (hu : 0 < U) (E : ℤ → ℤ → Prop) [DecidableRel E] :
    (oneLaw hu).expect (fun x => (oneLaw hu).expect (fun y => if E x y then (1:ℝ) else 0)) =
    (U:ℝ)⁻¹ * ((U:ℝ)⁻¹ * (((times U ×ˢ times U).filter fun p => E p.1 p.2).card : ℝ)) := by
  simp only [one_expect, ← Finset.mul_sum]
  congr 2
  rw [← Finset.sum_product (times U) (times U) (fun p => if E p.1 p.2 then (1:ℝ) else 0),
    ← sum_filter]
  simp

lemma scaled_card (hB : Large p B) {U l : ℕ} {b c : ℝ} (hu : 0 < U) (hlu : l ≤ 64*p.M*U)
    (hc : 0 ≤ c) (h : b ≤ c*(l:ℝ)^2) :
    (U:ℝ)⁻¹ * ((U:ℝ)⁻¹ * b) ≤ B^2*c := by
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  have hl' : (l:ℝ) ≤ 64*(p.M:ℝ)*U := by exact_mod_cast hlu
  have hl := hl'.trans (mul_le_mul_of_nonneg_right hB.slope (by positivity))
  rw [inv_mul_le_iff₀ hu', inv_mul_le_iff₀ hu']
  calc
    b ≤ c*(l:ℝ)^2 := h
    _ ≤ c*(B*(U:ℝ))^2 := by gcongr
    _ = _ := by ring

lemma active_conflict (hB : Large p B) {X : Finset ℕ} {U low L : ℕ} {r₀ γ : ℝ}
    (hu : 0 < U) {l : ℕ} (hlu : l ≤ 64*p.M*U) (hL : 1 ≤ r₀ * (2:ℝ)^L)
    (N M : ℕ → ℕ) (hg : 0 ≤ γ)
    (hconf : (((X ×ˢ X).filter fun p => Conflict L N M p.1 p.2).card : ℝ)
        ≤ γ^p.E * (l:ℝ)^2)
    (z : Point) (i : Key p) (v : Row p) :
    (oneLaw hu).expect (fun a => (oneLaw hu).expect (fun b =>
      let x := Function.update v i a
      let y := Function.update v i b
      if active X U z x ∧ active X U z y ∧
        r₀ * endpoint X U low z N y < endpoint X U low z M x ∧
        r₀ * endpoint X U low z N x < endpoint X U low z M y
      then (1:ℝ) else 0)) ≤ B^2*γ^p.E := by
  let v' (a : ℤ) := Function.update v i a
  let ev (a b : ℤ) := active X U z (v' a) ∧ active X U z (v' b) ∧
    r₀ * endpoint X U low z N (v' b) < endpoint X U low z M (v' a) ∧
    r₀ * endpoint X U low z N (v' a) < endpoint X U low z M (v' b)
  let S := (times U ×ˢ times U).filter fun p => ev p.1 p.2
  let T := (X ×ˢ X).filter fun p => Conflict L N M p.1 p.2
  let r (a : ℤ) := atX z (v' a)
  have hinj : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun p : ℤ × ℤ => (r p.1, r p.2))
    · intro p hp
      obtain ⟨ha, hb, h₁, h₂⟩ := (mem_filter.mp hp).2
      simp only [endpoint, ite_eq_left ha, ite_eq_left hb] at h₁ h₂
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha.2.1, hb.2.1⟩,
        real_to_nat_clash hL h₁, real_to_nat_clash hL h₂⟩
    · intro p hp q hq e
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      exact Prod.ext (row_inj i hp'.1.1 hq'.1.1 (congrArg Prod.fst e))
        (row_inj i hp'.2.1.1 hq'.2.1.1 (congrArg Prod.snd e))
  change (oneLaw hu).expect (fun a => (oneLaw hu).expect
    (fun b => if ev a b then (1:ℝ) else 0)) ≤ _
  rw [pair_average hu ev]
  apply scaled_card hB hu hlu (pow_nonneg hg _)
  exact le_trans (Nat.cast_le.mpr hinj) hconf

/- In row (i,q), changing that row's auxiliary value does not
move x + aᵢy. The only column shift it can affect is omitted. -/
lemma miss_except (C : Pack p) (a : C.A) (i : Fin p.k) (q : Fin p.m) (x : ℤ)
    (u v : Fin p.m → ℤ) (h : ∀ j, j ≠ q → u j = v j) :
    C.b a i q x u = C.b a i q x v := by
  have hu : u = Function.update v q (u q) := by
    funext j
    by_cases hj : j = q
    · subst j
      rw [Function.update_self]
    · exact (h j hj).trans (Function.update_of_ne hj ..).symm
  exact (congrArg (C.b a i q x) hu).trans (C.miss a i q x v (u q))

def factor (D : Rebuild p Γ M₀ U B) (C : Pack p) (z : Point) (a : C.A)
    (i : Fin p.k) (q : Fin p.m) (v : Row p) (u : Fin p.m → ℤ) : ℝ :=
  C.b a i q (xx z v + p.a i * yy z v) (fun j => u j + D.p (column z v j))

lemma miss_row (D : Rebuild p Γ M₀ U B) (C : Pack p) (z : Point) (a : C.A)
    (i : Fin p.k) (q : Fin p.m) (v : Row p) (t : ℤ) (u : Fin p.m → ℤ) :
    factor D C z a i q (Function.update v (i,q) t) u = factor D C z a i q v u := by
  unfold factor
  rw [pivot_shift z v (i,q) t]
  apply miss_except
  intro j hj
  rw [column_other z v (i,q) t hj]

lemma miss_col (D : Rebuild p Γ M₀ U B) (C : Pack p) (z : Point) (a : C.A)
    (i : Fin p.k) (q : Fin p.m) (v : Row p) (u : Fin p.m → ℤ) (t : ℤ) :
    factor D C z a i q v (Function.update u q t) = factor D C z a i q v u := by
  apply miss_except
  intro j hj
  rw [Function.update_of_ne hj]

def coeff (X : Finset ℕ) (U : ℕ) (w : ℕ → ℝ) (z : Point) (v : Row p) : ℝ :=
  if active X U z v then w (atX z v) else 0

def entry (D : Rebuild p Γ M₀ U B) (C : Pack p) (X : Finset ℕ) (w : ℕ → ℝ)
    (N M : ℕ → ℕ) (z : Point) (v : Row p) (a : C.A) : ℝ :=
  coeff X U w z v *
    (tested D C a (xx z v) (yy z v) (column z v) (endpoint X U M₀ z N v) -
     tested D C a (xx z v) (yy z v) (column z v) (endpoint X U M₀ z M v))

lemma entry_bound (hB : Large p B) (hM : 0 < M₀) (hU : M₀ ≤ U)
    (D : Rebuild p Γ M₀ U B) (C : Pack p) (X : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ x, |w x| ≤ 1)
    (N M : ℕ → ℕ) (hNM : ∀ x ∈ X, M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U)
    {L l : ℕ} (hL : 1 ≤ lam B * (2:ℝ)^L) (hlu : l ≤ 64 * p.M * U)
    {γ : ℝ} (hg : 0 ≤ γ)
    (hconf : (((X ×ˢ X).filter fun t => Conflict L N M t.1 t.2).card : ℝ)
      ≤ γ^p.E * (l:ℝ)^2)
    (z : Point) (a : C.A) :
    |(rowLaw p (hM.trans_le hU)).expect (fun v => entry D C X w N M z v a)| ≤
      64 * B * (γ + Real.exp (-B)) := by
  have hu := hM.trans_le hU
  have hends : ∀ v : Row p, M₀ ≤ endpoint X U M₀ z N v ∧
      endpoint X U M₀ z N v ≤ endpoint X U M₀ z M v ∧ endpoint X U M₀ z M v ≤ U := by
    intro v
    by_cases he : active X U z v
    · simpa only [endpoint, ite_eq_left he] using hNM (atX z v) he.2.1
    · simp [endpoint, he, hU]
  have hc : ∀ v : Row p, |coeff X U w z v| ≤ 1 := by
    intro v
    unfold coeff
    split
    · exact hw _
    · simp
  have hf := hB.floor
  have hb : 2 ≤ B := by linarith
  exact cancel D.K hM (by linarith : 1 ≤ B) (lam_pos B) (lam_small hb) hg (Real.exp_pos (-B))
    (Real.exp_le_one_iff.mpr (by linarith)) (lam_le hb hB.power)
    (oneLaw hu) (endpoint X U M₀ z N) (endpoint X U M₀ z M) hends
    (coeff X U w z) hc (active X U z) (fun v hv => by simp [coeff, hv])
    (active_conflict (low := M₀) hB hu hlu hL N M hg hconf z)
    (factor D C z a) (fun i q _ _ => C.bound a i q _ _)
    (miss_row D C z a) (miss_col D C z a)

def sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sign_bound (x : ℝ) : |sign x| ≤ 1 := by
  unfold sign
  split <;> norm_num

lemma sign_error {a b s t e : ℝ} (hs : |a-s| ≤ e) (ht : |b-t| ≤ e) :
    |a-b| ≤ sign (a-b) * (s-t) + 2*e := by
  rw [abs_le] at hs ht
  unfold sign
  split
  · rename_i h
    rw [abs_of_nonneg h]
    linarith
  · rename_i h
    rw [abs_of_neg (not_le.mp h)]
    linarith

def phase (f : Tuple p) (N M : ℕ → ℕ) (x : ℕ) :=
  sign (avg p f x (N x) - avg p f x (M x))

def cost (D : Rebuild p Γ M₀ U B) (C : Pack p) (X : Finset ℕ)
    (f : Tuple p) (N M : ℕ → ℕ) (z : Point) (v : Row p) : ℝ :=
  C.H.expect (entry D C X (phase f N M) N M z v)

lemma rectangle_identity (D : Rebuild p Γ M₀ U B) (C : Pack p) (f : Tuple p)
    (N M : ℕ → ℕ) {a l : ℕ} {X : Finset ℕ} (hX : X ⊆ Ico a (a+l))
    {v : Row p} (hv : Valid U v) :
    (∑ x ∈ X, ∑ y ∈ times U, cost D C X f N M (place v x y) v) =
    ∑ z ∈ rect p a l U, cost D C X f N M z v := by
  rw [← sum_place hX hv (fun z => cost D C X f N M z v)]
  apply sum_congr rfl
  intro z hz
  by_cases he : active X U z v
  · exact ite_eq_left he
  · rw [ite_eq_right he]
    delta cost entry
    simp only [coeff, ite_eq_right he, zero_mul, Law.expect_zero]

def readout (hu : 0 < U) (D : Rebuild p Γ M₀ U B) (C : Pack p)
    (v : Row p) (x n : ℕ) : ℝ :=
  (oneLaw hu).expect (fun y =>
    C.H.expect (fun a => tested D C a x y (column (place v x y) v) n))

lemma signed_identity (hu : 0 < U) (D : Rebuild p Γ M₀ U B) (C : Pack p)
    (f : Tuple p) (N M : ℕ → ℕ) {X : Finset ℕ} {x : ℕ} (hx : x ∈ X) (v : Row p) :
    (oneLaw hu).expect (fun y => cost D C X f N M (place v x y) v) =
      phase f N M x * (readout hu D C v x (N x) - readout hu D C v x (M x)) := by
  unfold readout
  rw [← Law.expect_sub, ← Law.mul_expect]
  apply Law.expect_congr
  intro y hy
  have h := place_active v hx ((Law.mem_support_uniform _ _ _).mp hy)
  delta cost entry
  simp only [coeff, endpoint, ite_eq_left h, place_index, place_x, place_y,
    Law.mul_expect, Law.expect_sub]

lemma one_row_bound (hB : Large p B) (hM : 0 < M₀) (hu : 0 < U) (D : Rebuild p Γ M₀ U B)
    {C : Pack p} {f : Tuple p} (hg : C.Fits Γ B f) (hf : ∀ i, AtomAt p Γ B (f i))
    {v : Row p} (hv : Valid U v) (N M : ℕ → ℕ) {x : ℕ} {X : Finset ℕ} (hx : x ∈ X)
    (hn : M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U) :
    (U:ℝ) * |avg p f x (N x) - avg p f x (M x)| ≤
      (∑ y ∈ times U, cost D C X f N M (place v x y) v) + (U:ℝ)*((2*(4+B^2))*Real.exp (-B)) := by
  have ha : |avg p f x (N x) - readout hu D C v x (N x)| ≤ (4+B^2)*Real.exp (-B) :=
    endpoint_error hB D C hf hg hM (times_ne hu) x (N x) hn.1 (hn.2.1.trans hn.2.2)
      (fun y => column (place v x y) v) (column_valid hv x)
  have hb : |avg p f x (M x) - readout hu D C v x (M x)| ≤ (4+B^2)*Real.exp (-B) :=
    endpoint_error hB D C hf hg hM (times_ne hu) x (M x) (hn.1.trans hn.2.1) hn.2.2
      (fun y => column (place v x y) v) (column_valid hv x)
  have h := sign_error ha hb
  have he := signed_identity hu D C f N M hx v
  rw [one_expect] at he
  unfold phase at he
  rw [← he] at h
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  calc
    _ ≤ (U:ℝ) * ((U:ℝ)⁻¹ * (∑ y ∈ times U, cost D C X f N M (place v x y) v) +
        2*((4+B^2)*Real.exp (-B))) := mul_le_mul_of_nonneg_left h hu'.le
    _ = _ := by
      rw [mul_add, mul_inv_cancel_left₀ hu'.ne']
      ring

lemma row_bound (hB : Large p B) (hM : 0 < M₀) (hu : 0 < U) (D : Rebuild p Γ M₀ U B)
    {C : Pack p} {f : Tuple p} (hg : C.Fits Γ B f) (hf : ∀ i, AtomAt p Γ B (f i))
    {a l : ℕ} {X : Finset ℕ} (hX : X ⊆ Ico a (a+l)) (N M : ℕ → ℕ)
    (hNM : ∀ x ∈ X, M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U)
    {v : Row p} (hv : Valid U v) :
    (U:ℝ) * (∑ x ∈ X, |avg p f x (N x) - avg p f x (M x)|) ≤
      (∑ z ∈ rect p a l U, cost D C X f N M z v) + X.card*((U:ℝ)*((2*(4+B^2))*Real.exp (-B))) := by
  rw [mul_sum, ← rectangle_identity D C f N M hX hv]
  calc
    _ ≤ ∑ x ∈ X, ((∑ y ∈ times U, cost D C X f N M (place v x y) v) +
        (U:ℝ)*((2*(4+B^2))*Real.exp (-B))) :=
      sum_le_sum fun x hx => one_row_bound hB hM hu D hg hf hv N M hx (hNM x hx)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]

lemma cost_bound (hB : Large p B) (hM : 0 < M₀) (hU : M₀ ≤ U)
    (D : Rebuild p Γ M₀ U B) (C : Pack p) (X : Finset ℕ)
    (f : Tuple p) (N M : ℕ → ℕ) (hNM : ∀ x ∈ X, M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U)
    {L l : ℕ} (hL : 1 ≤ lam B * (2:ℝ)^L) (hlu : l ≤ 64 * p.M * U)
    {γ : ℝ} (hg : 0 ≤ γ)
    (hconf : (((X ×ˢ X).filter fun p => Conflict L N M p.1 p.2).card : ℝ)
      ≤ γ^p.E * (l:ℝ)^2) (z : Point) :
    (rowLaw p (hM.trans_le hU)).expect (cost D C X f N M z) ≤ 64 * B * (γ + Real.exp (-B)) := by
  unfold cost
  rw [Law.expect_swap _ C.H (entry D C X (phase f N M) N M z)]
  apply Law.expect_le
  intro a _
  exact (le_abs_self _).trans (entry_bound hB hM hU D C X (phase f N M)
    (fun _ => sign_bound _) N M hNM hL hlu hg hconf z a)

lemma constant_bound (hB : 64 ≤ B) : 384*B^4+2*(4+B^2) ≤ B^6 := by
  have h1 : 4096 ≤ B ^ 2 := by nlinarith
  have h2 : B ^ 2 ≤ B ^ 4 := by
    calc
      B ^ 2 ≤ B ^ 2 * B ^ 2 := le_mul_of_one_le_right (sq_nonneg _) (by linarith)
      _ = _ := by ring
  calc
    _ ≤ 4096 * B ^ 4 := by linarith
    _ ≤ B^2 * B^4 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

lemma final_budget {l U c b : ℕ} {d γ θ : ℝ}
    (hB : 64 ≤ B) (hu : 0 < U) (hg : 0 ≤ γ) (hθ : 0 ≤ θ)
    (hc : (c:ℝ) ≤ 6 * B^3 * l * U) (hb : (b:ℝ) ≤ l)
    (h : (U:ℝ) * d ≤ c * (64*B*(γ+θ)) + b*((U:ℝ)*((2*(4+B^2))*θ))) :
    d ≤ (l:ℝ)*B^6*(γ+θ) := by
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  have hB' : 0 ≤ B := by linarith
  have hd : θ ≤ γ+θ := by linarith
  apply le_of_mul_le_mul_left _ hu'
  calc
    _ ≤ _ := h
    _ ≤ (6*B^3*(l:ℝ)*U)*(64*B*(γ+θ)) + l*((U:ℝ)*((2*(4+B^2))*(γ+θ))) := by gcongr
    _ = (U:ℝ) * ((l:ℝ)*(384*B^4+2*(4+B^2))*(γ+θ)) := by ring
    _ ≤ _ := by gcongr; exact constant_bound hB

end ApplyAux

open ApplyAux in
theorem apply_mean (p : Profile) (B : ℝ) (hB : Large p B) (Γ : Frequencies)
    (M₀ U : ℕ) (hM : 0 < M₀) (hU : M₀ ≤ U) (D : Rebuild p Γ M₀ U B)
    (f : Tuple p) (hf : ∀ i, AtomAt p Γ B (f i)) (L : ℕ) (hL : 1 ≤ lam B * (2:ℝ)^L)
    (a l : ℕ) (hul : U ≤ l) (hlu : l ≤ 64*p.M*U)
    (X : Finset ℕ) (hX : X ⊆ Finset.Ico a (a+l)) (N M : ℕ → ℕ)
    (hNM : ∀ x ∈ X, M₀ ≤ N x ∧ N x ≤ M x ∧ M x ≤ U)
    (γ : ℝ) (hg : 0 ≤ γ)
    (hconf : (((X ×ˢ X).filter fun t => Conflict L N M t.1 t.2).card : ℝ)
        ≤ γ^p.E * (l:ℝ)^2) :
    (∑ x ∈ X, |avg p f x (N x) - avg p f x (M x)|) ≤
      (l:ℝ) * B^6 * (γ + Real.exp (-B)) := by
  have hu := hM.trans_le hU
  obtain ⟨C, hc⟩ := mk_pack hB hf
  have hsize : X.card ≤ l :=
    (Finset.card_le_card hX).trans (by simp)
  refine final_budget hB.floor hu hg (Real.exp_pos _).le (rect_card hB a l U hul)
    (Nat.cast_le.mpr hsize) ?_
  let P := rowLaw p hu
  let g := cost D C X f N M
  let b := (X.card:ℝ) * ((U:ℝ)*((2*(4+B^2))*Real.exp (-B)))
  have hsum : (U:ℝ) * (∑ x ∈ X, |avg p f x (N x) - avg p f x (M x)|) ≤
      P.expect (fun v => (∑ z ∈ rect p a l U, g z v) + b) :=
    P.le_expect fun _ hv => row_bound hB hM hu D hc hf hX N M hNM (valid_of_mem hv)
  rw [P.expect_add, P.expect_sum _ g, P.expect_const] at hsum
  apply hsum.trans
  apply add_le_add_left
  calc
    _ ≤ ∑ _z ∈ rect p a l U, 64 * B * (γ + Real.exp (-B)) :=
      Finset.sum_le_sum fun z _ => cost_bound hB hM hU D C X f N M hNM hL hlu hg hconf z
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma large_scale (p : Profile) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ R : ℝ, 2 ≤ R → R ≤ R^J ∧ Large p (R^J) := by
  let L : ℝ := 70 + 64*(p.M:ℝ) + 2*p.k + p.m + ((p.k*p.m:ℕ):ℝ) +
    ((p.k*p.m*p.m:ℕ):ℝ) + ((2^(p.k*p.m*p.m):ℕ):ℝ)
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt L (show (1:ℝ) < 2 by norm_num)
  refine ⟨J+1,by omega,?_⟩
  intro R hR
  have h1 : 1 ≤ R := by linarith
  have h : L ≤ R^(J+1) := hJ.le.trans ((pow_le_pow_left₀ (by norm_num) hR _).trans
    (pow_le_pow_right₀ h1 (by omega)))
  have hle := pow_le_pow_right₀ h1 (show 1 ≤ J+1 by omega)
  rw [pow_one] at hle
  refine ⟨hle,?_⟩
  have h₁ := Nat.cast_nonneg (α:=ℝ) p.M
  have h₂ := Nat.cast_nonneg (α:=ℝ) p.k
  have h₃ := Nat.cast_nonneg (α:=ℝ) p.m
  have h₄ := Nat.cast_nonneg (α:=ℝ) (p.k*p.m)
  have h₅ := Nat.cast_nonneg (α:=ℝ) (p.k*p.m*p.m)
  have h₆ := Nat.cast_nonneg (α:=ℝ) (2^(p.k*p.m*p.m))
  unfold L at h
  constructor <;> linarith only [h,h₁,h₂,h₃,h₄,h₅,h₆]

private lemma spread {p : Profile} {R B : ℝ} {g : ℤ → ℝ} {Γ Δ : Frequencies}
    (hg : AtomAt p Γ R g) (h : Γ ⊆ Δ) (hr : R ≤ B) : AtomAt p Δ B g := by
  obtain ⟨bd,A,P,b,bh,HH⟩ := hg
  refine ⟨bd,A,P,b,bh,?_⟩
  intro ρ hp z s hs
  exact (HH ρ hp z s (fun i χ hχ => hs _ _ (h hχ))).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) hp)

private lemma scaled (p : Profile) (R : ℝ) (f : Tuple p)
    (hf : ∀ i, Structured p.m R (f i)) :
    ∃ (Γ : Frequencies) (F : Tuple p) (C : ℝ), (Γ.card:ℝ) ≤ p.k*R ∧
      (∀ i, AtomAt p Γ R (F i)) ∧ |C| ≤ R^p.k ∧
      ∀ x n, avg p f x n = C * avg p F x n := by
  choose c F hc hF he using hf
  have ha (i : Fin p.k) : ∃ G : Frequencies, (G.card:ℝ) ≤ R ∧ AtomAt p G R (F i) := by
    obtain ⟨bd,G,hG,H⟩ := hF i
    exact ⟨G,hG,bd,H⟩
  choose G hG h using ha
  let Γ := Finset.univ.biUnion G
  refine ⟨Γ,F,∏ i, c i,?_,?_,?_,?_⟩
  · have hU := Finset.card_biUnion_le (s := Finset.univ) (t := G)
    calc
      _ ≤ ∑ i, ((G i).card:ℝ) := by exact_mod_cast hU
      _ ≤ ∑ _ : Fin p.k, R := Finset.sum_le_sum (fun i _ => hG i)
      _ = _ := by simp
  · exact fun i => spread (h i) (fun _ hχ => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hχ⟩)
      le_rfl
  · rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => abs_nonneg (c i)) (fun i _ => hc i)).trans_eq
      (by simp)
  · intro x n
    unfold avg
    rw [mul_left_comm (∏ i, c i), Finset.mul_sum (a := ∏ i, c i)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [he,Finset.prod_mul_distrib]

private lemma signed_sum (p : Profile) (R B : ℝ) (hRB : R ≤ B) (hR : 2 ≤ R)
    (hB : Large p B) (L : ℕ) (hl : 1 ≤ lam B * (2:ℝ)^L)
    {f g F G : Tuple p} {c d : ℝ} {Γ : Frequencies} {S : Finset ℕ}
    (hf : ∀ x n, avg p f x n = c * avg p F x n)
    (hg : ∀ x n, avg p g x n = d * avg p G x n)
    (hc : |c| ≤ B^p.k) (hd : |d| ≤ B^p.k)
    (hF : ∀ i, AtomAt p Γ B (F i)) (hG : ∀ i, AtomAt p Γ B (G i))
    (hp : ∀ n ∈ S, 0 < n)
    (hr : ∀ M ∈ S, ∀ U ∈ S, M ≤ U →
      ∃ r : ℤ → ℤ, Represents Γ M U (p.k*p.m) (p.k*p.m*p.m) B (lam B) r) :
    Stable p R (B^(100+p.k)) L f g S := by
  intro U hU a l hul hlu X hX N M hNM γ hγ hconf
  let m := S.min' ⟨U,hU⟩
  have hm : m ∈ S := Finset.min'_mem S _
  have hu : m ≤ U := Finset.min'_le S U hU
  obtain ⟨r,hrep⟩ := hr m hm U hU hu
  obtain ⟨D⟩ := rebuild_exists p Γ hB (hp m hm) hu hrep
  have hnm : ∀ x ∈ X, m ≤ N x ∧ N x ≤ M x ∧ M x ≤ U := by
    intro x hx
    exact ⟨Finset.min'_le S _ (hNM x hx).1,(hNM x hx).2.2⟩
  have h₁ := apply_mean p B hB Γ m U (hp m hm) hu D F hF L hl a l hul hlu X hX N M hnm γ hγ hconf
  have h₂ := apply_mean p B hB Γ m U (hp m hm) hu D G hG L hl a l hul hlu X hX N M hnm γ hγ hconf
  have hB0 : 0 ≤ B := by linarith
  have hcst : 2 * B^6 * B^p.k ≤ B^(100+p.k) := by
    rw [pow_add B 100 p.k]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ B * B^6 := mul_le_mul_of_nonneg_right (hR.trans hRB) (by positivity)
      _ = B^7 := by ring
      _ ≤ B^100 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ (∑ x ∈ X, B^p.k * |avg p F x (N x) - avg p F x (M x)|) +
        ∑ x ∈ X, B^p.k * |avg p G x (N x) - avg p G x (M x)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro x _
      rw [hf,hg,hf,hg,sub_sub_sub_comm,← mul_sub,← mul_sub]
      exact (abs_sub _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))
    _ ≤ l * (2 * B^6 * B^p.k) * (γ + Real.exp (-B)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ B^p.k))
        (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ B^p.k))).trans_eq (by ring)
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hcst (by positivity))
      (add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hRB)) γ) (by positivity) (by positivity)

theorem conclusion (p : Profile) : StructuredMean p := by
  obtain ⟨J,hJ,hscale⟩ := large_scale p
  refine ⟨J*(100+p.k),Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro R hR b hb T hT f g hf hg
  let B := R^J
  obtain ⟨hr,hB⟩ := hscale R hR
  have hR0 : 0 ≤ R := by linarith
  have hB0 : 1 ≤ B := by change 1 ≤ R^J; linarith
  obtain ⟨Γ,F,c,hΓ,hF,hc,hf'⟩ := scaled p R f hf
  obtain ⟨Δ,G,d,hΔ,hG,hd,hg'⟩ := scaled p R g hg
  have hn : ((Γ ∪ Δ).card:ℝ) ≤ 2*B^2 := by
    have ha : ((Γ ∪ Δ).card:ℝ) ≤ (Γ.card:ℝ) + Δ.card := by
      exact_mod_cast Finset.card_union_le Γ Δ
    have hk : (p.k:ℝ) ≤ B := by linarith [show 2*(p.k:ℝ) ≤ B from hB.count]
    have hprod : (p.k:ℝ)*R ≤ B*B := mul_le_mul hk hr hR0 (by linarith)
    nlinarith only [ha,hΓ,hΔ,hprod]
  have hpos : 0 < p.k * p.m := Nat.mul_pos (by have := p.hk; omega) p.hm
  obtain ⟨L,D,Q,hL,hL',hl,hD,hQ,hcover,hs⟩ :=
    stable_segments B (hR.trans hr) b (hb.trans hr) T hT (Γ ∪ Δ) hn
      _ _ hpos (by linarith only [hB.aux] : ((p.k*p.m:ℕ):ℝ) ≤ R^J)
      (by linarith only [hB.depth] : ((p.k*p.m*p.m:ℕ):ℝ) ≤ R^J)
  rw [pow_mul]
  have hle := pow_le_pow_right₀ hB0 (show 100 ≤ 100 + p.k by omega)
  refine ⟨L,D,Q,hL,hL'.trans hle,hD.trans hle,hQ.trans hle,hcover,?_⟩
  intro S hS
  obtain ⟨hseg,hr'⟩ := hs S hS
  have ht := pow_le_pow_left₀ hR0 hr p.k
  exact ⟨hseg,signed_sum p R B hr hR hB L hl hf' hg' (hc.trans ht) (hd.trans ht)
    (fun i => spread (hF i) Finset.subset_union_left hr)
    (fun i => spread (hG i) Finset.subset_union_right hr)
    (fun n h => hT.1 n (hseg.1 h)) hr'⟩


end MeanLin

theorem structured_mean (p : Profile) : StructuredMean p := by
  exact MeanLin.conclusion p

end Multi
