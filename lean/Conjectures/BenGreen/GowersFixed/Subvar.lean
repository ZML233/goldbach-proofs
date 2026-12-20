import Conjectures.BenGreen.GowersFixed.Analysis
import Conjectures.BenGreen.GowersFixed.Events

-- SPDX-License-Identifier: Apache-2.0

/-!
Averaging in individual coordinates. The growth estimate packages both
the directional convolution argument and the last density comparison of
L. Milićević, Low-codimensional subvarieties inside dense multilinear
varieties, arXiv:2512.14529, Lemma 4 and Claim 6.
-/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι V : Type} [DecidableEq ι] [Fintype ι] [Fintype V] [Nonempty V]

omit [Fintype ι] [Fintype V] [Nonempty V] in
def swapCoord (i : ι) : Equiv.Perm ((ι → V) × V) :=
  let f := fun p : (ι → V) × V => (update p.1 i p.2, p.1 i)
  have hf : Involutive f := fun x => by simp [f]
  ⟨f,f,hf,hf⟩

lemma avg_update (f : (ι → V) → ℝ) (i : ι) :
    (𝔼 y, 𝔼 a, f (update y i a)) = 𝔼 y, f y := by
  have he := Fintype.expect_equiv (swapCoord (V := V) i)
    (fun p => f (update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [avg_prod,avg_prod (fun p : (ι → V) × V => f p.1)] at he
  simpa only [Fintype.expect_const] using he

def mix (s : Finset ι) (x y : ι → V) : ι → V :=
  fun i => if i ∈ s then y i else x i

omit [Fintype ι] [Fintype V] [Nonempty V] in
lemma mix_step (s : Finset ι) {i : ι} (hi : i ∉ s) (x y : ι → V) (a : V) :
    mix s (update x i a) y = mix (insert i s) x (update y i a) := by
  funext j
  by_cases hj : j = i <;> simp [mix,hj,hi]

lemma grow_mixed {q : ℝ} (hq : 0 ≤ q) (f : ℕ → (ι → V) → ℝ)
    (s : Finset ι) (h : ∀ i ∈ s, ∀ k x, q * f (k+1) x ≤ 𝔼 a, f k (update x i a))
    (x : ι → V) : q^s.card * f s.card x ≤ 𝔼 y, f 0 (mix s x y) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he (y : ι → V) : mix ∅ x y = x := by funext i; simp [mix]
    simp [he]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h i (mem_insert_self _ _) s.card x)
      (pow_nonneg hq s.card)).trans ?_
    rw [mul_expect]
    have hu (a) := ih (fun j hj => h j (mem_insert_of_mem hj)) (update x i a)
    refine (avg_le hu).trans_eq ?_
    simp only [mix_step s hi]
    rw [expect_comm]
    exact avg_update (fun y => f 0 (mix (insert i s) x y)) i

lemma grow {q : ℝ} (hq : 0 ≤ q) (f : ℕ → (ι → V) → ℝ)
    (s : Finset ι) (h : ∀ i ∈ s, ∀ k x, q * f (k+1) x ≤ 𝔼 a, f k (update x i a))
    (hf : ∀ x y : ι → V, (∀ i ∈ s, x i = y i) → f 0 x = f 0 y)
    (x : ι → V) : q^s.card * f s.card x ≤ 𝔼 y, f 0 y :=
  (grow_mixed hq f s h x).trans_eq (avg_ext fun y => hf _ _ (fun i hi => by simp [mix,hi]))

lemma fiber_spread {q : ℝ} (hq : 0 ≤ q) (P : (ι → V) → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ x, P x → q ≤ prob (fun a => P (update x i a)))
    (hf : ∀ x y : ι → V, (∀ i ∈ s, x i = y i) → (P x ↔ P y))
    {x : ι → V} (hx : P x) : q^s.card ≤ prob P := by
  have he : q^s.card * bit (P x) ≤ 𝔼 y, bit (P y) := by
    refine grow hq (fun _ y => bit (P y)) s ?_
      (fun a b h' => congrArg bit (propext (hf a b h'))) x
    intro i hi k y
    by_cases hy : P y
    · rw [bit_true hy,mul_one]
      exact h i hi y hy
    · rw [bit_false hy,mul_zero]
      exact expect_nonneg fun _ _ => bit_nn _
  rwa [bit_true hx,mul_one] at he

end BGFixed

end

/-! Counting vector space fibers over a finite field. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped Classical BigOperators

variable {K V W : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] [AddCommGroup W] [Module K W] [Fintype W]

abbrev sizeF (K : Type) [Fintype K] : ℝ := Fintype.card K

lemma sizeF_gt_one (K : Type) [Field K] [Fintype K] : 1 < sizeF K :=
  by unfold sizeF; exact_mod_cast Fintype.one_lt_card

omit [Fintype K] in
lemma sub_prob_card (A : Submodule K V) :
    prob (fun x => x ∈ A) = (Fintype.card A:ℝ) / Fintype.card V := by
  rw [← density_filter, density_eq]
  congr 2
  exact (Fintype.card_subtype _).symm

lemma sub_prob_inf (A B : Submodule K V) :
    prob (fun x => x ∈ A) * prob (fun x => x ∈ B) ≤ prob (fun x => x ∈ A ⊓ B) := by
  have he : prob (fun x => x ∈ A) * prob (fun x => x ∈ B) =
      prob (fun x => x ∈ (A ⊔ B : Submodule K V)) * prob (fun x => x ∈ A ⊓ B) := by
    simp only [sub_prob_card, div_mul_div_comm, ← Nat.cast_mul]
    congr 2
    rw [Module.card_eq_pow_finrank (K := K) (V := A),
      Module.card_eq_pow_finrank (K := K) (V := B),
      Module.card_eq_pow_finrank (K := K) (V := ↥(A ⊔ B)),
      Module.card_eq_pow_finrank (K := K) (V := ↥(A ⊓ B)),
      ← pow_add, ← pow_add, Submodule.finrank_sup_add_finrank_inf_eq]
  rw [he]
  exact mul_le_of_le_one_left (prob_nn _) (prob_le _)

omit [Fintype W] in
lemma ker_prob (L : V →ₗ[K] W) :
    prob (fun x => L x = 0) = (sizeF K ^ Module.finrank K (LinearMap.range L))⁻¹ := by
  change prob (fun x => x ∈ LinearMap.ker L) = _
  rw [sub_prob_card, Module.card_eq_pow_finrank (K := K),
    Module.card_eq_pow_finrank (K := K) (V := V),Nat.cast_pow,Nat.cast_pow]
  have hp : 0 < sizeF K := zero_lt_one.trans (sizeF_gt_one K)
  rw [div_eq_iff (pow_pos hp _).ne', ← div_eq_inv_mul,eq_div_iff (pow_pos hp _).ne',
    ← pow_add,add_comm,LinearMap.finrank_range_add_finrank_ker]

lemma ker_prob_lower (L : V →ₗ[K] W) :
    (Fintype.card W : ℝ)⁻¹ ≤ prob (fun x => L x = 0) := by
  rw [ker_prob, Module.card_eq_pow_finrank (K := K) (V := W),Nat.cast_pow]
  have hp := sizeF_gt_one K
  exact (inv_le_inv₀ (by positivity) (pow_pos (zero_lt_one.trans hp) _)).mpr
    (pow_le_pow_right₀ hp.le (Submodule.finrank_le _))

omit [Fintype K] in
lemma coset_lower (P : Submodule K V) (Q : V → Prop) (x : V)
    (h : ∀ y ∈ P, Q (y+x)) : prob (fun y => y ∈ P) ≤ prob Q := by
  rw [← prob_equiv (Equiv.addRight x) Q]
  exact prob_mono h

variable {ι : Type} [DecidableEq ι]

def fibers (f : (ι → V) → W) (i : ι) (x : ι → V) :=
  prob fun y => f (update x i y) = 0

omit [Fintype K] [Fintype W] in
lemma fibers_off {f : (ι → V) → W} {s : Finset ι} (hf : Slots K s f) (i : ι)
    {x y : ι → V} (he : ∀ j ∈ s.erase i, x j = y j) : fibers f i x = fibers f i y := by
  have h : ∀ v, f (update x i v) = f (update y i v) := fun v => (hf.cut i v).same _ _ he
  simp only [fibers,h]

omit [Fintype W] in
lemma fibers_diff {f : (ι → V) → W} {s : Finset ι} (hf : Slots K s f) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s.erase i) (x : ι → V) (a : V) :
    fibers f i (update x j (a+x j)) * fibers f i (update x j a) ≤ fibers f i x := by
  let L := hf.lin hi (update x j (a+x j))
  let R := hf.lin hi (update x j a)
  refine (sub_prob_inf (LinearMap.ker L) (LinearMap.ker R)).trans (prob_mono fun v hv => ?_)
  have hl : f (update (update x j (a+x j)) i v) = 0 := hv.1
  have hr : f (update (update x j a) i v) = 0 := hv.2
  have he := (hf.cut i v).add x j hj a (x j)
  simp only [hl,hr,zero_add,update_eq_self] at he
  exact he.symm

end BGFixed

end

/-! Density scales and finite-dimensional random linear projections. -/
noncomputable section
namespace BGFixed
open Finset
open scoped BigOperators Classical

variable {K : Type} [Field K] [Fintype K]

def scaleF (K : Type) [Fintype K] (r : ℕ) : ℝ := (sizeF K ^ r)⁻¹

lemma scale_pos (K : Type) [Field K] [Fintype K] (r : ℕ) : 0 < scaleF K r :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans (sizeF_gt_one K)) _)

lemma scale_anti (K : Type) [Field K] [Fintype K] : StrictAnti (scaleF K) := by
  intro r s h
  have hp := zero_lt_one.trans (sizeF_gt_one K)
  exact (inv_lt_inv₀ (pow_pos hp s) (pow_pos hp r)).mpr
    (pow_lt_pow_right₀ (sizeF_gt_one K) h)

lemma scale_le {a b : ℕ} : scaleF K a ≤ scaleF K b ↔ b ≤ a :=
  (scale_anti K).le_iff_ge

lemma scale_le_half {a : ℕ} (ha : 0 < a) : scaleF K a ≤ 1/2 := by
  have h : 2 ≤ sizeF K := by
    have h0 := Fintype.one_lt_card (α := K)
    unfold sizeF
    exact_mod_cast (show 2 ≤ Fintype.card K by omega)
  refine (scale_le (K := K) (b := 1) |>.mpr ha).trans ?_
  rw [scaleF,pow_one,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

omit [Field K] in
lemma scale_add (K : Type) [Fintype K] (r s : ℕ) :
    scaleF K (r+s) = scaleF K r * scaleF K s := by
  rw [scaleF,scaleF,scaleF,pow_add,mul_inv]

omit [Field K] in
lemma scale_mul (K : Type) [Fintype K] (r s : ℕ) :
    scaleF K (r*s) = scaleF K r ^ s := by
  rw [scaleF,scaleF,pow_mul,inv_pow]

variable {W U : Type} [AddCommGroup W] [Module K W] [Fintype W]
  [AddCommGroup U] [Module K U] [Fintype U]

lemma proj_zero [Fintype (W →ₗ[K] U)] {w : W} (hw : w ≠ 0) :
    prob (fun L : W →ₗ[K] U => L w = 0) = (Fintype.card U:ℝ)⁻¹ := by
  let e : (W →ₗ[K] U) →ₗ[K] U := LinearMap.applyₗ (R := K) (M := W) (M₂ := U) w
  have he : Function.Surjective e := by
    intro u
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hw
    refine ⟨φ.smulRight u,?_⟩
    change φ w • u = u
    rw [hφ,one_smul]
  have h := ker_prob e
  rw [LinearMap.range_eq_top.mpr he,finrank_top] at h
  rw [Module.card_eq_pow_finrank (K := K) (V := U),Nat.cast_pow]
  exact h

lemma approx_linear_tests {X : Type} [Fintype X] [Nonempty X] (K : Type) [Field K]
    [Fintype K] [Module K W] (m : ℕ) (f : X → W) :
    ∃ L : W →ₗ[K] (Fin m → K), prob (fun x => L (f x) = 0 ∧ f x ≠ 0) ≤ scaleF K m := by
  let U := Fin m → K
  let _ : Fintype (W →ₗ[K] U) := Fintype.ofInjective (fun L => (L : W → U))
    (fun _ _ h => LinearMap.ext (congrFun h))
  apply (exists_le_of_expect_le univ_nonempty (f := fun L : W →ₗ[K] U =>
    prob (fun x => L (f x) = 0 ∧ f x ≠ 0)) ?_).imp (fun _ h => h.2)
  unfold prob
  rw [expect_comm]
  refine expect_le univ_nonempty fun x _ => ?_
  by_cases hx : f x = 0
  · simpa [hx] using (scale_pos K m).le
  · simp only [and_iff_left hx]
    change prob (fun L : W →ₗ[K] U => L (f x) = 0) ≤ _
    rw [proj_zero hx]
    simp [U,scaleF,sizeF]

end BGFixed

end

/-! Multilinear equations and the lower bounds on their fiber sizes. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped Classical BigOperators

abbrev Eqn (ι K V : Type) := Finset ι × ((ι → V) → K)
abbrev SystemEq (ι K V : Type) := Finset (Eqn ι K V)

variable {ι K V : Type} [DecidableEq ι] [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] {s t : Finset ι} {A B : SystemEq ι K V}

def Valid (s : Finset ι) (A : SystemEq ι K V) : Prop :=
  ∀ e ∈ A, e.1.Nonempty ∧ e.1 ⊆ s ∧ Slots K e.1 e.2

def van (A : SystemEq ι K V) (x : ι → V) := ∀ e ∈ A, e.2 x = 0

omit [Fintype K] [Fintype V] in
lemma Valid.mono (h : Valid s A) (ht : s ⊆ t) (hb : B ⊆ A) : Valid t B :=
  fun e he => ⟨(h e (hb he)).1,(h e (hb he)).2.1.trans ht,(h e (hb he)).2.2⟩

omit [Fintype K] [Fintype V] in
lemma Valid.union (ha : Valid s A) (hb : Valid s B) : Valid s (A ∪ B) :=
  fun e he => (mem_union.mp he).elim (ha e) (hb e)

omit [Fintype K] [Fintype V] in
lemma Valid.same (ha : Valid s A) (x y : ι → V) (h : ∀ i ∈ s, x i = y i) :
    van A x ↔ van A y := by
  have he (e) (h' : e ∈ A) := (ha e h').2.2.same x y
    (fun i hi => h i ((ha e h').2.1 hi))
  exact ⟨fun hx e h' => (he e h').symm.trans (hx e h'), fun hy e h' =>
    (he e h').trans (hy e h')⟩

omit [Fintype K] [Fintype V] in
lemma Valid.zero (ha : Valid s A) : van A 0 := by
  intro e he
  obtain ⟨⟨i,hi⟩,_,hf⟩ := ha e he
  simpa using hf.zero_at hi 0

omit [Fintype K] [Fintype V] in
def localMap (ha : Valid s A) (i : ι) (x : ι → V) : V →ₗ[K] (A → K) :=
  LinearMap.pi fun e => if h : i ∈ e.val.1 then
    (ha _ e.property).2.2.lin h x else 0

omit [Fintype K] [Fintype V] in
lemma local_iff (ha : Valid s A) (i : ι) (x : ι → V)
    (hx : ∀ e ∈ A, i ∉ e.1 → e.2 x = 0) (v : V) :
    van A (update x i v) ↔ localMap ha i x v = 0 := by
  have he (e : A) : localMap ha i x v e = e.val.2 (update x i v) := by
    rw [localMap,LinearMap.pi_apply]
    split
    · rfl
    next h =>
      rw [(ha _ e.property).2.2.off h, hx _ e.property h]
      rfl
  constructor
  · intro hv
    funext e
    rw [he,hv _ e.property]
    rfl
  · intro hv e h
    simpa only [he,Pi.zero_apply] using congrFun hv ⟨e,h⟩

lemma local_large (ha : Valid s A) (i : ι) (x : ι → V)
    (hx : ∀ e ∈ A, i ∉ e.1 → e.2 x = 0) :
    (sizeF K ^ A.card)⁻¹ ≤ prob (fun v => van A (update x i v)) := by
  have hc : (Fintype.card (A → K) : ℝ) = sizeF K ^ A.card := by
    simp [sizeF]
  rw [← hc]
  exact (ker_prob_lower (localMap ha i x)).trans
    (prob_mono fun v => (local_iff ha i x hx v).mpr)

omit [Fintype K] [Fintype V] in
lemma local_shift (ha : Valid s A) {x : ι → V} (hx : van A x) (i : ι)
    {v : V} (hv : van A (update x i v)) : van A (update x i (v+x i)) := by
  intro e he
  by_cases h : i ∈ e.1
  · rw [(ha _ he).2.2.add _ i h,update_eq_self,hv _ he,hx _ he,zero_add]
  · rw [(ha _ he).2.2.off h,hx _ he]

lemma van_large [Fintype ι] (ha : Valid s A) :
    ((sizeF K ^ A.card)⁻¹)^s.card ≤ prob (van A) := by
  exact fiber_spread (by unfold sizeF; positivity) (van A) s
    (fun i _ x h => local_large ha i x (fun e he _ => h e he)) ha.same ha.zero

end BGFixed

end

/-! Filling the exceptional set in the dense fiber argument. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped Classical BigOperators

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Fintype V] [AddCommGroup W] [Module K W]

lemma fill_fibers {s : Finset ι} {A : SystemEq ι K V} {f : (ι → V) → W}
    (hf : Slots K s f) {i : ι} (hi : i ∈ s) (ha : Valid (s.erase i) A)
    {c : ℝ} (hc : 0 < c)
    (hex : prob (fun x => van A x ∧ fibers f i x < c) <
      ((sizeF K ^ A.card)⁻¹/2)^(s.erase i).card) :
    ∀ x, van A x → c^(2^(s.erase i).card) ≤ fibers f i x := by
  let B := fun (k : ℕ) x => van A x ∧ fibers f i x < c^(2^k)
  let q := (sizeF K ^ A.card)⁻¹
  have hq : 0 < q := by unfold q sizeF; positivity
  have step (j) (hj : j ∈ s.erase i) (k : ℕ) (x : ι → V) :
      q/2 * bit (B (k+1) x) ≤ 𝔼 a, bit (B k (update x j a)) := by
    by_cases hx : B (k+1) x
    · rw [bit_true hx,mul_one,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      let P := fun a => B k (update x j a)
      have h : q ≤ prob (fun a => P (a+x j) ∨ P a) := by
        refine (local_large ha j x (fun e he _ => hx.1 e he)).trans (prob_mono fun a hax => ?_)
        by_cases h' : fibers f i (update x j a) < c^(2^k)
        · exact .inr ⟨hax,h'⟩
        left
        refine ⟨local_shift ha hx.1 j hax,?_⟩
        by_contra! hn
        have hbad := hx.2
        rw [pow_succ,pow_mul,sq] at hbad
        exact hbad.not_ge ((mul_le_mul hn (not_lt.mp h') (by positivity)
          ((pow_pos hc _).le.trans hn)).trans (fibers_diff hf hi hj x a))
      have hl := h.trans (prob_or _ _)
      have he : prob (fun a => P (a+x j)) = prob P := prob_equiv (Equiv.addRight (x j)) P
      rw [he] at hl
      change q ≤ prob P * 2
      linarith
    · rw [bit_false hx,mul_zero]
      exact expect_nonneg fun _ _ => bit_nn _
  have hs (x y : ι → V) (he : ∀ j ∈ s.erase i, x j = y j) :
      bit (B 0 x) = bit (B 0 y) := by
    simp only [B, ha.same x y he, fibers_off hf i he]
  intro x hx
  by_contra! hn
  have ha' := grow (half_pos hq).le (fun k y => bit (B k y)) _ step hs x
  rw [bit_true (show B (s.erase i).card x from ⟨hx,hn⟩),mul_one] at ha'
  simp only [B,pow_zero,pow_one] at ha'
  exact hex.not_ge ha'

end BGFixed

end

/-! Selecting a dense slice with few exceptional fibers. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped Classical BigOperators

lemma select_slice {ι V W : Type} [DecidableEq ι] [Fintype ι]
    [Fintype V] [Nonempty V] [AddCommGroup W]
    (i : ι) (f : (ι → V) → W) {t c ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hc : 0 < c) (he : c < t^2 * ε) (h : t ≤ prob (fun x => f x = 0)) :
    ∃ v : V, t^2 ≤ prob (fun x => f (update x i v) = 0) ∧
      prob (fun x => f (update x i v) = 0 ∧ fibers f i x < c) < ε := by
  let A := fun v => prob (fun x => f (update x i v) = 0)
  let B := fun v => prob (fun x => f (update x i v) = 0 ∧ fibers f i x < c)
  have hA : t ≤ 𝔼 v, A v := by
    unfold A prob
    rw [expect_comm,avg_update (fun x => bit (f x = 0))]
    exact h
  have hB : (𝔼 v, B v) ≤ c := by
    unfold B prob
    rw [expect_comm]
    refine expect_le univ_nonempty fun x _ => ?_
    by_cases hx : fibers f i x < c
    · simp only [and_iff_left hx]
      exact hx.le
    · simpa [hx] using hc.le
  obtain ⟨H,hH,ha⟩ := select_dense (a := A) (fun _ => prob_le _) ht ht' hA
  by_contra! hn
  have hp : 0 < ε := pos_of_mul_pos_right (hc.trans he) (sq_nonneg _)
  have hf : density H * ε ≤ 𝔼 v, B v := by
    rw [density,expect_mul]
    refine avg_le fun v => ?_
    split
    next hv =>
      rw [one_mul]
      exact hn v (ha v hv)
    next =>
      rw [zero_mul]
      exact prob_nn _
  exact he.not_ge ((mul_le_mul_of_nonneg_right hH hp.le).trans (hf.trans hB))

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Fintype V] [AddCommGroup W] [Module K W]

def Subvar (ι K V W : Type) [DecidableEq ι] [Fintype ι] [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [AddCommGroup W] [Module K W]
    (k C : ℕ) : Prop :=
  ∀ (s : Finset ι), s.card = k → ∀ (f : (ι → V) → W), Slots K s f →
    ∀ r : ℕ, 0 < r → scaleF K r ≤ prob (fun x => f x = 0) →
    ∃ A : SystemEq ι K V, Valid s A ∧ A.card ≤ C*r ∧ ∀ x, van A x → f x = 0

def fiberCost (k C : ℕ) := (3 + (2*C+1)*k)*2^k

lemma dense_fibers {k C : ℕ} (ih : Subvar ι K V W k C)
    {s : Finset ι} (hs : s.card = k+1) {f : (ι → V) → W} (hf : Slots K s f)
    {r : ℕ} (hr : 0 < r) (h : scaleF K r ≤ prob (fun x => f x = 0)) (i : ι) (hi : i ∈ s) :
    ∃ A : SystemEq ι K V, Valid (s.erase i) A ∧ A.card ≤ 2*C*r ∧
      ∀ x, van A x → scaleF K (fiberCost k C * r) ≤ fibers f i x := by
  let b := 2*C*r
  let m := r*2 + (b+1)*k + 1
  have hc : scaleF K m < scaleF K r ^ 2 * scaleF K ((b+1)*k) := by
    rw [← scale_mul, ← scale_add]
    exact scale_anti K (Nat.lt_succ_self _)
  obtain ⟨v,hv,he⟩ := select_slice i f (scale_pos K r) (scale_le_half hr) (scale_pos K m) hc h
  have hs' : (s.erase i).card = k := by rw [card_erase_of_mem hi,hs,Nat.add_sub_cancel]
  rw [← scale_mul] at hv
  obtain ⟨A,ha,hb,hfA⟩ := ih _ hs' _ (hf.cut i v) _ (by positivity) hv
  have hb' : A.card ≤ b := by unfold b; convert hb using 1; ring
  refine ⟨A,ha,hb',?_⟩
  have hex : prob (fun x => van A x ∧ fibers f i x < scaleF K m) <
      ((sizeF K ^ A.card)⁻¹/2)^(s.erase i).card := by
    refine lt_of_le_of_lt (prob_mono (fun x hx => ⟨hfA x hx.1,hx.2⟩)) (he.trans_le ?_)
    rw [hs',scale_mul]
    apply pow_le_pow_left₀ (scale_pos _ _).le
    rw [scale_add,div_eq_mul_one_div]
    exact mul_le_mul (scale_le.mpr hb') (scale_le_half (by decide)) (scale_pos _ _).le
      (scale_pos K _).le
  have hmr : m ≤ (3+(2*C+1)*k)*r := by
    have hb1 : b+1 ≤ (2*C+1)*r := by unfold b; nlinarith
    unfold m
    nlinarith [Nat.mul_le_mul_right k hb1]
  intro x hx
  have hg := fill_fibers hf hi ha (scale_pos K m) hex x hx
  rw [hs',← scale_mul] at hg
  refine le_trans (scale_le.mpr ?_) hg
  unfold fiberCost
  rw [mul_right_comm _ (2^k) r]
  exact Nat.mul_le_mul_right _ hmr

end BGFixed

end

/-!
Dense varieties contain low-codimension subvarieties, in the full-support
case needed for tensor contractions. This is the argument of Milićević,
arXiv:2512.14529, Theorem 2, in the finite field generality used by
Chen and Ye. Constants are independent of the field and all dimensions.
-/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Fintype V] [AddCommGroup W] [Module K W]
  {s : Finset ι} {A : SystemEq ι K V} {f : (ι → V) → W} {k C r : ℕ}

lemma uniform_fibers (ih : Subvar ι K V W k C) (hs : s.card = k+1) (hf : Slots K s f)
    (hr : 0 < r) (h : scaleF K r ≤ prob (fun x => f x = 0)) :
    ∃ A : SystemEq ι K V, Valid s A ∧ A.card ≤ (k+1)*(2*C)*r ∧
      ∀ x, van A x → ∀ i ∈ s, scaleF K (fiberCost k C * r) ≤ fibers f i x := by
  choose B hb hc hd using fun i : s => dense_fibers ih hs hf hr h i.val i.property
  let A := univ.biUnion B
  have hu (i : s) : B i ⊆ A := fun e he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  refine ⟨A,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (hb i).mono (erase_subset _ _) Subset.rfl e hi
  · refine card_biUnion_le.trans ((sum_le_sum (fun i _ => hc i)).trans ?_)
    simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,hs,mul_assoc,le_refl]
  · intro x hx i hi
    exact hd ⟨i,hi⟩ x (fun e he => hx e (hu _ he))

omit [Fintype ι] in
lemma fixed_fiber_bound (ha : Valid s A) (hf : Slots K s f)
    {i : ι} (hi : i ∈ s) (x : ι → V) (hx : van A x) :
    scaleF K A.card * fibers f i x ≤
    prob (fun y => van A (update x i y) ∧ f (update x i y) = f x) := by
  let B := LinearMap.ker (localMap ha i x)
  let D := LinearMap.ker (hf.lin hi x)
  have he := local_iff ha i x (fun e he _ => hx e he)
  have hb : scaleF K A.card ≤ prob (fun v => v ∈ B) :=
    (local_large ha i x (fun e he _ => hx e he)).trans (prob_mono fun v => (he v).mp)
  have hd : fibers f i x = prob (fun v => v ∈ D) := rfl
  rw [hd]
  refine (mul_le_mul_of_nonneg_right hb (prob_nn _)).trans ((sub_prob_inf B D).trans
    (coset_lower _ _ (x i) ?_))
  intro v hv
  have hz : f (update x i v) = 0 := hv.2
  refine ⟨local_shift ha hx _ ((he v).mpr hv.1),?_⟩
  rw [hf.add _ _ hi,update_eq_self,hz,zero_add]

lemma capture {m b : ℕ} (ha : Valid s A) (hf : Slots K s f)
    (hu : ∀ x, van A x → ∀ i ∈ s, scaleF K b ≤ fibers f i x)
    (hm : (A.card+b)*s.card < m)
    (L : W →ₗ[K] (Fin m → K))
    (hL : prob (fun x => L (f x) = 0 ∧ f x ≠ 0) ≤ scaleF K m) :
    ∀ x, van A x → L (f x) = 0 → f x = 0 := by
  intro x hx h0
  by_contra hn
  let P := fun y => van A y ∧ L (f y) = 0 ∧ f y ≠ 0
  have hp (i : ι) (hi : i ∈ s) (y : ι → V) (hy : P y) :
      scaleF K (A.card+b) ≤ prob (fun v => P (update y i v)) := by
    rw [scale_add]
    refine (mul_le_mul_of_nonneg_left (hu y hy.1 i hi) (scale_pos _ _).le).trans
      ((fixed_fiber_bound ha hf hi y hy.1).trans (prob_mono fun v hv => ?_))
    exact ⟨hv.1,by rw [hv.2]; exact hy.2⟩
  have he (y z : ι → V) (hyz : ∀ j ∈ s, y j = z j) : P y ↔ P z := by
    unfold P
    rw [ha.same y z hyz, hf.same y z hyz]
  have hl := (fiber_spread (scale_pos _ _).le P s hp he (x := x) ⟨hx,h0,hn⟩).trans
    ((prob_mono fun _ h => h.2).trans hL)
  rw [← scale_mul] at hl
  exact (scale_anti K hm).not_ge hl

omit [Fintype ι] [Fintype K] [Fintype V] in
lemma coord_eqns {m : ℕ} (hs : s.Nonempty) (hf : Slots K s f)
    (L : W →ₗ[K] (Fin m → K)) :
    ∃ B : SystemEq ι K V, Valid s B ∧ B.card ≤ m ∧ ∀ x, van B x → L (f x) = 0 := by
  let g : Fin m → Eqn ι K V := fun j => (s,fun y => L (f y) j)
  refine ⟨univ.image g, ?_,card_image_le.trans (by simp),?_⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact ⟨hs,Subset.rfl,hf.post ((LinearMap.proj j).comp L)⟩
  · intro x hx
    funext j
    exact hx (g j) (mem_image_of_mem _ (mem_univ j))

def varietyCost : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let A := (k+1)*(2*varietyCost k)
    A + ((A+fiberCost k (varietyCost k))*(k+1) + 1)

theorem subvariety (ι K V W : Type) [DecidableEq ι] [Fintype ι] [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [AddCommGroup W] [Module K W] [Fintype W] (k : ℕ) :
    Subvar ι K V W k (varietyCost k) := by
  induction k with
  | zero =>
    intro s hs f hf r _ h
    have hs' := card_eq_zero.mp hs
    obtain ⟨x,hx⟩ := prob_pos ((scale_pos _ _).trans_le h)
    refine ⟨∅,fun _ he => (notMem_empty _ he).elim,by simp,fun y _ => ?_⟩
    exact (hf.same y x (by simp [hs'])).trans hx
  | succ k ih =>
    intro s hs f hf r hr h
    let a := (k+1)*(2*varietyCost k)
    let b := fiberCost k (varietyCost k)
    let m := ((a+b)*(k+1)+1)*r
    obtain ⟨A,ha,hc,hu⟩ := uniform_fibers ih hs hf hr h
    have hm : (A.card+b*r)*s.card < m := by
      change A.card ≤ a*r at hc
      rw [hs]
      refine lt_of_le_of_lt (Nat.mul_le_mul_right (k+1) (Nat.add_le_add_right hc _)) ?_
      unfold m
      nlinarith
    obtain ⟨L,hL⟩ := approx_linear_tests K m f
    obtain ⟨B,hb,hcb,hb'⟩ := coord_eqns (card_pos.mp (by omega)) hf L
    refine ⟨A ∪ B,(fun e he => (mem_union.mp he).elim (ha e) (hb e)),card_union_le _ _ |>.trans ?_,?_⟩
    · refine (Nat.add_le_add hc hcb).trans_eq ?_
      change a*r+m = (a+((a+b)*(k+1)+1))*r
      rw [add_mul]
    · intro x hx
      exact capture ha hf hu hm L hL _ (fun e he => hx e (mem_union_left _ he))
        (hb' x (fun e he => hx e (mem_union_right _ he)))

end BGFixed

end
