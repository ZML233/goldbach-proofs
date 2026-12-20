import Conjectures.BenGreen.GowersFixed.Polynomials
import Conjectures.BenGreen.GowersFixed.Subvar

-- SPDX-License-Identifier: Apache-2.0

/-! The codimension bound from counting polynomial solutions on a line. -/
noncomputable section
namespace BGFixed.Line
open Finset Module
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s : Finset ι} {M N m : ℕ}
  {c : Code s} {L : Pencil ι K V W} {H : Pencil ι K V U}
  {S : W →ₗ[K] V} {t : Fin N → K} {A : V →ₗ[K] U} {C : Submodule K V}

lemma dim_count [FiniteDimensional K V]
    (ht : Function.Injective t) (hn : c.wt s + m*(c.wt s+1) = N)
    (hr : ∀ i, finrank K (LinearMap.range (sample c L t i)) ≤
      finrank K (LinearMap.range (L ∅)))
    (hS : ∀ w ∈ LinearMap.range (L ∅), L ∅ (S w) = w)
    (x : V → Finset ι → V) (h₀ : ∀ y, x y ∅ = y - S (L ∅ y))
    (hrec : ∀ y B, B ⊆ s → B.Nonempty → x y B = -S (tailSum L (x y) B))
    (hA : ∀ y, A y = square H (x y) s)
    (hC : Disjoint ((attainable (sample c L t) (sample c H t)).comap A) C) :
    m * finrank K C ≤ c.wt s * finrank K (LinearMap.range (L ∅)) := by
  let F := LinearMap.pi fun i => (sample c L t i).rangeRestrict.comp
    ((ev (t i)).comp (coeffs m (c.wt s) (L ∅) S C))
  have hi : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha
    exact determined ht hn.le hS x h₀ hrec hA hC a
      (fun i => congrArg Subtype.val (congrFun ha i))
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype,finrank_pi_fintype] at he
  have h := he.trans (sum_le_sum (fun i _ => hr i))
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  rw [← hn,add_mul] at h
  omega

omit [DecidableEq ι] in
lemma complement_prob [Fintype K] [Fintype V] {B C : Submodule K V}
    (hC : IsCompl B C) :
    prob (fun v => v ∈ B) = scaleF K (finrank K C) := by
  have hp : 0 < sizeF K := zero_lt_one.trans (sizeF_gt_one K)
  rw [sub_prob_card, Module.card_eq_pow_finrank (K := K),
    Module.card_eq_pow_finrank (K := K) (V := V),Nat.cast_pow,Nat.cast_pow,scaleF,
    div_eq_iff (pow_pos hp _).ne', ← div_eq_inv_mul,eq_div_iff (pow_pos hp _).ne',
    ← pow_add,Submodule.finrank_add_eq_of_isCompl hC]

lemma line_prob [Fintype K] [Fintype V] (hm : 0 < m)
    (ht : Function.Injective t) (hn : c.wt s + m*(c.wt s+1) = N)
    (hr : ∀ i, finrank K (LinearMap.range (sample c L t i)) ≤
      finrank K (LinearMap.range (L ∅)))
    (hS : ∀ w ∈ LinearMap.range (L ∅), L ∅ (S w) = w)
    (x : V → Finset ι → V) (h₀ : ∀ y, x y ∅ = y - S (L ∅ y))
    (hrec : ∀ y B, B ⊆ s → B.Nonempty → x y B = -S (tailSum L (x y) B))
    (hA : ∀ y, A y = square H (x y) s) :
    scaleF K (c.wt s * finrank K (LinearMap.range (L ∅)) / m) ≤
      prob (fun y => A y ∈ attainable (sample c L t) (sample c H t)) := by
  let B := (attainable (sample c L t) (sample c H t)).comap A
  obtain ⟨C,hC⟩ := B.exists_isCompl
  change _ ≤ prob (fun v => v ∈ B)
  rw [complement_prob hC,scale_le,Nat.le_div_iff_mul_le hm,mul_comm]
  exact dim_count ht hn hr hS x h₀ hrec hA hC.disjoint

end BGFixed.Line

end

/-! A positive correlation inequality for simultaneous zeros. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s t : Finset ι}

variable [Fintype ι] [Fintype V]

omit [Fintype ι] [Fintype V] [AddCommGroup V] in
lemma mix_pair {i : ι} (hi : i ∉ t) (x y : ι → V) (a b : V) :
    mix t (update y i b) (update x i a) = update (mix t y x) i b ∧
    mix (insert i t) (update y i b) (update x i a) = update (mix t y x) i a := by
  constructor <;> funext j <;> by_cases he : j = i <;> simp [mix,he,hi]

lemma avg_update_pair (i : ι) (f : (ι → V) → (ι → V) → ℝ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 x, 𝔼 y, 𝔼 a, 𝔼 b, f (update x i a) (update y i b) := by
  rw [← avg_update (fun x => 𝔼 y, f x y) i]
  apply avg_ext
  intro x
  conv_rhs => rw [expect_comm]
  exact avg_ext fun y => (avg_update (f (update x i y)) i).symm

variable [Fintype K] {f : (ι → V) → W} {g : (ι → V) → U}

lemma correlate_mix (hf : Slots K s f) (hg : Slots K s g) (ht : t ⊆ s) :
    prob (fun x => f x = 0) * prob (fun y => g y = 0) ≤
    𝔼 x, 𝔼 y, bit (f x = 0 ∧ g (mix t y x) = 0) := by
  induction t using Finset.induction_on with
  | empty =>
    have he (x y : ι → V) : mix ∅ y x = y := by funext i; simp [mix]
    simp only [prob,bit_and,he,← mul_expect,← expect_mul,le_refl]
  | @insert i t hi ih =>
    have his := ht (mem_insert_self i t)
    refine (ih ((subset_insert i t).trans ht)).trans ?_
    rw [avg_update_pair i,avg_update_pair i (fun x y =>
      bit (f x = 0 ∧ g (mix (insert i t) y x) = 0))]
    apply avg_le
    intro x
    apply avg_le
    intro y
    simp only [(mix_pair hi x y _ _).1,(mix_pair hi x y _ _).2,
      Fintype.expect_const]
    simp only [bit_and,← mul_expect,← expect_mul]
    have h := sub_prob_inf (LinearMap.ker (hf.lin his x))
      (LinearMap.ker (hg.lin his (mix t y x)))
    simp only [prob,Submodule.mem_inf,LinearMap.mem_ker,bit_and] at h
    exact h

lemma correlate_zero (hf : Slots K s f) (hg : Slots K s g) :
    prob (fun x => f x = 0) * prob (fun y => g y = 0) ≤
    prob (fun x => f x = 0 ∧ g x = 0) := by
  have he (x y : ι → V) : g (mix s y x) = g x :=
    hg.same _ _ fun i hi => by simp [mix,hi]
  simpa only [prob,he,Fintype.expect_const] using correlate_mix hf hg (t := s) Subset.rfl

lemma zero_add_prob {b : (ι → V) → W} (hf : Slots K s f) (hb : Slots K s b) :
    prob (fun x => f x = 0) * prob (fun y => b y = 0) ≤
    prob (fun x => f x + b x = 0) :=
  (correlate_zero hf hb).trans (prob_mono fun _ h => by rw [h.1,h.2,add_zero])

omit [Fintype ι] [Fintype V] [Fintype K] in
lemma Slots.sum {J : Type} {a : Finset J} {F : J → (ι → V) → W}
    (h : ∀ j ∈ a, Slots K s (F j)) : Slots K s (∑ j ∈ a, F j) := by
  induction a using Finset.induction_on with
  | empty => rw [sum_empty]; exact Slots.const_zero _
  | @insert j a hj ih =>
    rw [sum_insert hj]
    exact (h _ (mem_insert_self _ _)).plus (ih fun k hk => h _ (mem_insert_of_mem hk))

lemma zero_sum_prob {J : Type} (a : Finset J) {F : J → (ι → V) → W}
    {b : ℕ} (h : ∀ j ∈ a, Slots K s (F j))
    (hp : ∀ j ∈ a, scaleF K b ≤ prob (fun x => F j x = 0)) :
    scaleF K (a.card*b) ≤ prob (fun x => (∑ j ∈ a, F j) x = 0) := by
  induction a using Finset.induction_on with
  | empty => simp [prob,scaleF]
  | @insert j a hj ih =>
    have h' := fun i (hi : i ∈ a) => h i (mem_insert_of_mem hi)
    rw [sum_insert hj,card_insert_of_notMem hj,add_mul,one_mul,add_comm,scale_add]
    exact (mul_le_mul (hp j (mem_insert_self _ _))
      (ih h' (fun i hi => hp _ (mem_insert_of_mem hi)))
      (scale_pos _ _).le (prob_nn _)).trans
        (zero_add_prob (h j (mem_insert_self _ _)) (Slots.sum h'))

end BGFixed

end

/-! Averaging the extracted coefficient over a newly released slot. -/
noncomputable section
namespace BGFixed.Line
open Finset Module
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s : Finset ι} {M N m : ℕ}
  {c : Code s} {L : Pencil ι K V W} {H : Pencil ι K V U}
  {S : W →ₗ[K] V} {t : Fin N → K} {A : V →ₗ[K] U} {C : Submodule K V}

variable [Fintype K] [Fintype ι] [Fintype V] {z : Finset ι} {b : ℕ}

lemma witness_zero {A : Fin N → V →ₗ[K] W} {B : Fin N → V →ₗ[K] ((ι → V) → U)}
    (h : ∀ i v, A i v = 0 → Slots K z (B i v) ∧
      scaleF K b ≤ prob (fun y => B i v y = 0))
    {u : (ι → V) → U} (hu : u ∈ attainable A B) :
    scaleF K (N*b) ≤ prob (fun y => u y = 0) := by
  obtain ⟨v,hv,rfl⟩ := hu
  have he := zero_sum_prob univ (F := fun i => B i (v i))
    (fun i _ => (h i (v i) (hv i)).1) (fun i _ => (h i (v i) (hv i)).2)
  rwa [card_univ,Fintype.card_fin] at he

lemma line_avg {H : Pencil ι K V ((ι → V) → U)} {A : V →ₗ[K] ((ι → V) → U)}
    (hm : 0 < m) (ht : Function.Injective t) (hn : c.wt s + m*(c.wt s+1) = N)
    (hr : ∀ i, finrank K (LinearMap.range (sample c L t i)) ≤
      finrank K (LinearMap.range (L ∅)))
    (hS : ∀ w ∈ LinearMap.range (L ∅), L ∅ (S w) = w)
    (x : V → Finset ι → V) (h₀ : ∀ y, x y ∅ = y - S (L ∅ y))
    (hrec : ∀ y B, B ⊆ s → B.Nonempty → x y B = -S (tailSum L (x y) B))
    (hA : ∀ y, A y = square H (x y) s)
    (hsamp : ∀ i v, sample c L t i v = 0 → Slots K z (sample c H t i v) ∧
      scaleF K b ≤ prob (fun y => sample c H t i v y = 0)) :
    scaleF K (c.wt s * finrank K (LinearMap.range (L ∅)) / m + N*b) ≤
      𝔼 v, prob (fun y => A v y = 0) := by
  rw [scale_add]
  refine (mul_le_mul_of_nonneg_right (line_prob hm ht hn hr hS x h₀ hrec hA)
    (scale_pos _ _).le).trans ?_
  rw [prob,expect_mul]
  apply avg_le
  intro v
  by_cases h : A v ∈ attainable (sample c L t) (sample c H t)
  · rw [bit_true h,one_mul]
    exact witness_zero hsamp h
  · rw [bit_false h,zero_mul]
    exact prob_nn _

end BGFixed.Line

end

/-! The triangular recurrence for the square-free coefficients. -/
noncomputable section
namespace BGFixed.Line
open Finset Module
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s : Finset ι} {M N m : ℕ}
  {c : Code s} {L : Pencil ι K V W} {H : Pencil ι K V U}
  {S : W →ₗ[K] V} {t : Fin N → K} {A : V →ₗ[K] U} {C : Submodule K V}

lemma sub_card {I B : Finset ι} (hi : I ∈ B.powerset.erase ∅) :
    (B \ I).card < B.card := by
  obtain ⟨hne,h⟩ := mem_erase.mp hi
  have hh := mem_powerset.mp h
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have := card_le_card hh
  rw [card_sdiff_of_subset hh]
  omega

def loss (L : Pencil ι K V W) (S : W →ₗ[K] V) (B : Finset ι) : V →ₗ[K] W :=
  if B = ∅ then L ∅ else
  ∑ I ∈ (B.powerset.erase ∅).attach,
    (L I.val).comp ((if B \ I.val = ∅ then LinearMap.id else 0) -
      S.comp (loss L S (B \ I.val)))
termination_by B.card
decreasing_by exact sub_card I.property

def jet (L : Pencil ι K V W) (S : W →ₗ[K] V) (B : Finset ι) : V →ₗ[K] V :=
  (if B = ∅ then LinearMap.id else 0) - S.comp (loss L S B)

lemma jet_init (L : Pencil ι K V W) (S : W →ₗ[K] V) (y : V) :
    jet L S ∅ y = y - S (L ∅ y) := by
  rw [jet,loss]
  simp

lemma loss_next (L : Pencil ι K V W) (S : W →ₗ[K] V) {B : Finset ι} (hb : B.Nonempty)
    (y : V) : loss L S B y = tailSum L (fun I => jet L S I y) B := by
  rw [loss,ite_eq_right hb.ne_empty,LinearMap.sum_apply,tailSum,
    ← sum_attach _ (fun I => L I (jet L S (B \ I) y))]
  rfl

lemma jet_next (L : Pencil ι K V W) (S : W →ₗ[K] V) {B : Finset ι} (hb : B.Nonempty)
    (y : V) : jet L S B y = -S (tailSum L (fun I => jet L S I y) B) := by
  rw [← loss_next L S hb,jet,ite_eq_right hb.ne_empty,zero_sub,LinearMap.neg_apply]
  rfl

def corrected (s : Finset ι) (L : Pencil ι K V W) (H : Pencil ι K V U)
    (S : W →ₗ[K] V) : V →ₗ[K] U :=
  ∑ I ∈ s.powerset, (H I).comp (jet L S (s \ I))

lemma corrected_apply (s : Finset ι) (L : Pencil ι K V W) (H : Pencil ι K V U)
    (S : W →ₗ[K] V) (y : V) :
    corrected s L H S y = square H (fun B => jet L S B y) s := by
  rw [corrected,LinearMap.sum_apply]
  rfl

lemma corrected_sub (s : Finset ι) (L : Pencil ι K V W) (H : Pencil ι K V U)
    (S : W →ₗ[K] V) (y : V) :
    H s y - corrected s L H S y =
      ∑ I ∈ s.powerset, H I (S (loss L S (s \ I) y)) := by
  rw [sub_eq_iff_eq_add,corrected,LinearMap.sum_apply,← sum_add_distrib]
  symm
  rw [sum_eq_single s]
  · rw [show s \ s = ∅ by simp,LinearMap.comp_apply,jet_init,map_sub,loss,ite_eq_left rfl]
    abel
  · intro I hI hn
    have hne : s \ I ≠ ∅ :=
      (sdiff_nonempty.mpr (fun h => hn (Subset.antisymm (mem_powerset.mp hI) h))).ne_empty
    simp [jet,hne]
  · simp

end BGFixed.Line

end

/-! Restricting multilinear maps to a path with distinct exponents. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s t : Finset ι}

variable {f : (ι → V) → W} {i : ι}

@[simp] lemma mix_empty {X : Type} (x y : ι → X) : mix ∅ x y = x := by
  funext j
  simp [mix]

lemma mix_update {X : Type} (hi : i ∈ s) (x y : ι → X) (v : X) :
    mix s x (update y i v) = update (mix s x y) i v := by
  funext j
  by_cases h : j = i <;> simp [mix,h,hi]

lemma mix_update_left {X : Type} (hi : i ∉ s) (x y : ι → X) (v : X) :
    mix s (update x i v) y = update (mix s x y) i v := by
  funext j
  by_cases h : j = i <;> simp [mix,h,hi]

lemma mix_insert {X : Type} (s : Finset ι) (i : ι) (x y : ι → X) :
    mix (insert i s) x y = update (mix s x y) i (y i) := by
  funext j
  by_cases h : j = i <;> simp [mix,h]

lemma Slots.restrict (hf : Slots K s f) (ht : t ⊆ s) (a : ι → V) :
    Slots K t (fun x => f (mix t a x)) := by
  constructor
  · intro x y he
    exact congrArg f (funext fun j => by
      by_cases hj : j ∈ t
      · simp [mix,hj,he j hj]
      · simp [mix,hj])
  · intro x j hj u v
    simp only [mix_update hj]
    exact hf.add _ j (ht hj) _ _
  · intro x j hj u v
    simp only [mix_update hj]
    exact hf.smul _ j (ht hj) _ _

lemma Slots.fix (hf : Slots K s f) (t : Finset ι) (a : ι → V) :
    Slots K (s \ t) (fun x => f (mix t x a)) := by
  constructor
  · intro x y he
    apply hf.same
    intro j hj
    by_cases hj' : j ∈ t
    · simp [mix,hj']
    · simp [mix,hj',he j (mem_sdiff.mpr ⟨hj,hj'⟩)]
  · intro x j hj u v
    obtain ⟨hs,hj⟩ := mem_sdiff.mp hj
    simp only [mix_update_left hj]
    exact hf.add _ j hs _ _
  · intro x j hj u v
    obtain ⟨hs,hj⟩ := mem_sdiff.mp hj
    simp only [mix_update_left hj]
    exact hf.smul _ j hs _ _

open Line
def path (c : Code s) (a x : ι → V) (b : K) : ι → V :=
  fun j => a j + b^(c.w j) • x j

lemma Slots.expand (hf : Slots K t f) (c : Code s) (a x : ι → V) (b : K) :
    f (path c a x b) = ∑ I ∈ t.powerset, b ^ c.wt I • f (mix I a x) := by
  induction t using Finset.induction_on generalizing f with
  | empty =>
    simp only [powerset_empty,sum_singleton,Code.empty,pow_zero,one_smul,mix_empty]
    exact hf.same _ _ fun _ h => False.elim (notMem_empty _ h)
  | @insert i t hi ih =>
    have h₁ := hf.cut i (a i)
    have h₂ := hf.cut i (x i)
    rw [erase_insert hi] at h₁ h₂
    have hsplit : f (path c a x b) = f (update (path c a x b) i (a i)) +
        b^(c.w i) • f (update (path c a x b) i (x i)) := by
      have h := hf.add (path c a x b) i (mem_insert_self _ _) (a i) (b^(c.w i) • x i)
      rw [hf.smul _ i (mem_insert_self _ _)] at h
      have he : update (path c a x b) i (a i + b^(c.w i) • x i) = path c a x b :=
        update_eq_self i _
      rwa [he] at h
    rw [hsplit,ih h₁,ih h₂,smul_sum,sum_powerset_insert hi]
    congr 1
    · refine sum_congr rfl fun I hI => ?_
      have hn : i ∉ I := fun hh => hi (mem_powerset.mp hI hh)
      have he : update (mix I a x) i (a i) = mix I a x := by
        rw [← mix_update_left hn,update_eq_self]
      rw [he]
    · refine sum_congr rfl fun I hI => ?_
      have hn : i ∉ I := fun hh => hi (mem_powerset.mp hI hh)
      simp only [mix_insert,Code.wt,sum_insert hn,pow_add,mul_smul]

end BGFixed

end

/-! Choose the base of a path to have maximal fiber rank. -/
noncomputable section
namespace BGFixed
open Finset Function Line
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s : Finset ι} {i : ι} {A : SystemEq ι K V}

def refineEq (e : Eqn ι K V) (a : ι → V) : SystemEq ι K V :=
  (e.1.powerset.erase ∅).image fun I => (I, fun x => e.2 (mix I a x))

lemma refine_system (ha : Valid s A) {a : ι → V} (hz : van A a) :
    ∃ B : SystemEq ι K V, Valid s B ∧ B.card ≤ A.card*2^s.card ∧
      ∀ x, van B x → ∀ (c : Code s) (u : K), van A (path c a x u) := by
  refine ⟨A.biUnion (fun e => refineEq e a),?_,?_,?_⟩
  · intro e he
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp he
    obtain ⟨I,hI,rfl⟩ := mem_image.mp h
    obtain ⟨hne,hs⟩ := mem_erase.mp hI
    have ht := mem_powerset.mp hs
    exact ⟨nonempty_iff_ne_empty.mpr hne,ht.trans (ha b hb).2.1,
      (ha b hb).2.2.restrict ht a⟩
  · refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun e he => card_image_le.trans ((card_le_card (erase_subset _ _)).trans ?_)
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (card_le_card (ha _ he).2.1)
  · intro x hx c u e he
    rw [(ha e he).2.2.expand c a x u]
    refine sum_eq_zero fun I hI => ?_
    by_cases hi : I = ∅
    · rw [hi,mix_empty,hz e he,smul_zero]
    have hv : e.2 (mix I a x) = 0 :=
      hx (I,fun y => e.2 (mix I a y)) (mem_biUnion.mpr
        ⟨e,he,mem_image.mpr ⟨I,mem_erase.mpr ⟨hi,hI⟩,rfl⟩⟩)
    rw [hv,smul_zero]

def Away (A : SystemEq ι K V) (i : ι) (a : ι → V) :=
  ∀ e ∈ A, i ∉ e.1 → e.2 a = 0

lemma anchor [Fintype ι] [Fintype V] (ha : Valid (insert i s) A) :
    ∃ (a : ι → V) (B : SystemEq ι K V), Valid s B ∧ B.card ≤ A.card*2^s.card ∧
      ∀ x, van B x → ∀ (c : Code s) (u : K), Away A i (path c a x u) ∧
        Module.finrank K (LinearMap.range (localMap ha i (path c a x u))) ≤
        Module.finrank K (LinearMap.range (localMap ha i a)) := by
  let E := A.filter (fun e => i ∉ e.1)
  have hE : Valid s E := by
    intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨hn,hs,hf⟩ := ha e h
    refine ⟨hn,fun j hj => ?_,hf⟩
    exact (mem_insert.mp (hs hj)).resolve_left fun heq => h' (heq ▸ hj)
  have hne : (univ.filter (van E)).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_univ _,hE.zero⟩⟩
  obtain ⟨a,ha',hm⟩ := exists_max_image _ (fun x =>
    Module.finrank K (LinearMap.range (localMap ha i x))) hne
  obtain ⟨B,hb,hc,hd⟩ := refine_system hE (mem_filter.mp ha').2
  refine ⟨a,B,hb,hc.trans (Nat.mul_le_mul_right _ (card_filter_le _ _)),?_⟩
  intro x hx c u
  have he := hd x hx c u
  exact ⟨fun e h hi => he e (mem_filter.mpr ⟨h,hi⟩),
    hm _ (mem_filter.mpr ⟨mem_univ _,he⟩)⟩

end BGFixed

end

/-! Coefficients of the input fibers of a system and of an output map. -/
noncomputable section
namespace BGFixed
open Finset Function Line
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s : Finset ι} {i : ι} {A : SystemEq ι K V}

variable {U : Type} [AddCommGroup U] [Module K U] {t : Finset ι} {f : (ι → V) → U}

def column (hf : Slots K t f) (i : ι) (a x : ι → V) : Pencil ι K V U :=
  fun I => if h : i ∈ t then if I ⊆ t.erase i then hf.lin h (mix I a x) else 0 else 0

lemma column_slots (hf : Slots K t f) (i : ι) (a : ι → V) (I : Finset ι) (v : V) :
    Slots K I (fun x => column hf i a x I v) := by
  by_cases hi : i ∈ t
  · by_cases hI : I ⊆ t.erase i
    · simp only [column,dite_eq_left hi,ite_eq_left hI]
      exact (hf.cut i v).restrict hI a
    · simp only [column,dite_eq_left hi,ite_eq_right hI,LinearMap.zero_apply]
      exact Slots.const_zero _
  · simp only [column,dite_eq_right hi,LinearMap.zero_apply]
    exact Slots.const_zero _

lemma column_value (hf : Slots K t f) (i : ι) (ht : t.erase i ⊆ s) (c : Code s)
    (a x : ι → V) (u : K) :
    value s.powerset c.wt (column hf i a x) u =
      if h : i ∈ t then hf.lin h (path c a x u) else 0 := by
  by_cases h : i ∈ t
  · rw [dite_eq_left h]
    ext v
    rw [value,LinearMap.sum_apply]
    change _ = f (update (path c a x u) i v)
    rw [(hf.cut i v).expand c a x u]
    refine Eq.trans (sum_subset (powerset_mono.mpr ht) ?_).symm ?_
    · intro I _ hn
      simp [column,h,show ¬ I ⊆ t.erase i from fun hi => hn (mem_powerset.mpr hi)]
    · refine sum_congr rfl fun I hI => ?_
      rw [LinearMap.smul_apply,column,dite_eq_left h,ite_eq_left (mem_powerset.mp hI)]
      rfl
  · simp [column,h,value]

def constraint (ha : Valid (insert i s) A) (a x : ι → V) : Pencil ι K V (A → K) :=
  fun I => LinearMap.pi (fun e => column (ha _ e.property).2.2 i a x I)

lemma constraint_zero (ha : Valid (insert i s) A) (a x : ι → V) :
    constraint ha a x ∅ = localMap ha i a := by
  simp [constraint,column,localMap]

lemma constraint_value (ha : Valid (insert i s) A) (c : Code s) (a x : ι → V) (u : K) :
    value s.powerset c.wt (constraint ha a x) u = localMap ha i (path c a x u) := by
  ext v e
  rw [localMap,LinearMap.pi_apply]
  have ht : e.val.1.erase i ⊆ s := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact (mem_insert.mp ((ha _ e.property).2.1 hj)).resolve_left hne
  rw [← column_value (ha _ e.property).2.2 i ht]
  simp only [value,LinearMap.sum_apply,LinearMap.smul_apply]
  rw [Finset.sum_apply]
  rfl

lemma output_value (hi : i ∉ s) (hf : Slots K (insert i s) f) (c : Code s)
    (a x : ι → V) (u : K) (v : V) :
    value s.powerset c.wt (column hf i a x) u v = f (update (path c a x u) i v) := by
  rw [column_value hf i (by rw [erase_insert hi]),dite_eq_left (mem_insert_self _ _)]
  rfl

lemma column_last (hi : i ∉ s) (hf : Slots K (insert i s) f) (a x : ι → V) :
    column hf i a x s (x i) = f x := by
  rw [column,dite_eq_left (mem_insert_self _ _),ite_eq_left (by rw [erase_insert hi])]
  apply hf.same
  intro j hj
  rcases mem_insert.mp hj with rfl|h
  · exact update_self _ _ _
  · have hj' : j ≠ i := fun he => hi (he ▸ h)
    simp [mix,hj',h]

end BGFixed

end

/-! Operations on functions supported on disjoint sets of coordinates. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s t : Finset ι}

variable {i : ι}

lemma Slots.pi {J : Type} {f : (ι → V) → J → W}
    (hf : ∀ j, Slots K s (fun x => f x j)) : Slots K s f := by
  constructor
  · intro x y he
    exact funext fun j => (hf j).same x y he
  · intro x l hl a b
    exact funext fun j => (hf j).add x l hl a b
  · intro x l hl a b
    exact funext fun j => (hf j).smul x l hl a b

lemma Slots.minus {f g : (ι → V) → W} (hf : Slots K s f) (hg : Slots K s g) :
    Slots K s (fun x => f x - g x) := by
  constructor
  · intro x y he
    rw [hf.same _ _ he,hg.same _ _ he]
  · intro x l hl a b
    rw [hf.add _ _ hl,hg.add _ _ hl]
    abel
  · intro x l hl a b
    rw [hf.smul _ _ hl,hg.smul _ _ hl,smul_sub]

lemma Slots.index (K : Type) [Field K] [Module K V] (i : ι) :
    Slots K {i} (fun x : ι → V => x i) := by
  constructor
  · exact fun _ _ he => he i (mem_singleton_self i)
  · intro x j hj a b
    simp [mem_singleton.mp hj]
  · intro x j hj a b
    simp [mem_singleton.mp hj]

lemma Slots.act {F : (ι → V) → U →ₗ[K] W} {g : (ι → V) → U}
    (hF : ∀ u, Slots K s (fun x => F x u)) (hg : Slots K t g) (hd : Disjoint s t) :
    Slots K (s ∪ t) (fun x => F x (g x)) := by
  constructor
  · intro x y he
    rw [hg.same _ _ (fun j hj => he j (mem_union_right _ hj))]
    exact (hF _).same _ _ fun j hj => he j (mem_union_left _ hj)
  · intro x j hj a b
    rcases mem_union.mp hj with h|h
    · simp only [hg.off (disjoint_left.mp hd h)]
      exact (hF _).add _ _ h _ _
    · have he (v) : F (update x j v) = F x :=
        LinearMap.ext fun u => (hF u).off (disjoint_left.mp hd.symm h) _ _
      rw [he,he,he,hg.add _ _ h,map_add]
  · intro x j hj a b
    rcases mem_union.mp hj with h|h
    · simp only [hg.off (disjoint_left.mp hd h)]
      exact (hF _).smul _ _ h _ _
    · have he (v) : F (update x j v) = F x :=
        LinearMap.ext fun u => (hF u).off (disjoint_left.mp hd.symm h) _ _
      rw [he,he,hg.smul _ _ h,map_smul]

lemma Slots.act_split {F : (ι → V) → U →ₗ[K] W} {g : (ι → V) → U}
    (hi : i ∉ s) (ht : t ⊆ s) (hF : ∀ u, Slots K t (fun x => F x u))
    (hg : Slots K (insert i (s \ t)) g) :
    Slots K (insert i s) (fun x => F x (g x)) := by
  have hd : Disjoint t (insert i (s \ t)) := by
    rw [disjoint_insert_right]
    exact ⟨fun h => hi (ht h),sdiff_disjoint.symm⟩
  have he : t ∪ insert i (s \ t) = insert i s := by
    rw [union_insert,union_sdiff_of_subset ht]
  rw [← he]
  exact Slots.act hF hg hd

lemma Slots.coord_sum {J : Type} {a : Finset J} {F : J → (ι → V) → W}
    (h : ∀ j ∈ a, Slots K s (F j)) : Slots K s (fun x => ∑ j ∈ a, F j x) := by
  have he : (fun x => ∑ j ∈ a, F j x) = ∑ j ∈ a, F j :=
    funext fun x => (Finset.sum_apply x a F).symm
  rw [he]
  exact Slots.sum h

lemma Slots.diagonal {F : (ι → V) → (ι → V) → W}
    (hF : Slots K s F) (h : ∀ x, Slots K t (F x)) (hd : Disjoint s t) :
    Slots K (s ∪ t) (fun x => F x x) := by
  constructor
  · intro x y he
    rw [hF.same x y fun i hi => he i (mem_union_left _ hi)]
    exact (h _).same x y fun i hi => he i (mem_union_right _ hi)
  · intro x j hj a b
    rcases mem_union.mp hj with hi|hi
    · simp only [(h _).off (disjoint_left.mp hd hi),hF.add _ _ hi,Pi.add_apply]
    · rw [hF.off (disjoint_left.mp hd.symm hi),hF.off (disjoint_left.mp hd.symm hi),
        hF.off (disjoint_left.mp hd.symm hi),(h x).add _ _ hi]
  · intro x j hj a b
    rcases mem_union.mp hj with hi|hi
    · simp only [(h _).off (disjoint_left.mp hd hi),hF.smul _ _ hi,Pi.smul_apply]
    · rw [hF.off (disjoint_left.mp hd.symm hi),hF.off (disjoint_left.mp hd.symm hi),
        (h x).smul _ _ hi]

end BGFixed

end

/-!
Partition rank with a distinguished output. A summand has a nonempty
scalar side, possibly containing all the input coordinates, and a
vector side containing the output.
-/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s t : Finset ι}

inductive Cost (K : Type) [Field K] [Module K V] [Module K W] :
    Finset ι → ((ι → V) → W) → ℕ → Prop where
  | zero (s : Finset ι) : Cost K s 0 0
  | term {s t : Finset ι} {a : (ι → V) → K} {g : (ι → V) → W} :
      s.Nonempty → Disjoint s t → Slots K s a → Slots K t g →
      Cost K (s ∪ t) (fun x => a x • g x) 1
  | add {s : Finset ι} {f g : (ι → V) → W} {r k : ℕ} :
      Cost K s f r → Cost K s g k → Cost K s (f+g) (r+k)
  | mono {s : Finset ι} {f : (ι → V) → W} {r k : ℕ} :
      Cost K s f r → r ≤ k → Cost K s f k

variable {f g : (ι → V) → W} {r k : ℕ}

lemma Cost.slots (h : Cost K s f r) : Slots K s f := by
  induction h with
  | zero s => exact Slots.const_zero _
  | term _ hd ha hg => exact Slots.times ha hg hd
  | add _ _ ih ih' => exact ih.plus ih'
  | mono _ _ ih => exact ih

lemma Cost.sum {J : Type} (a : Finset J) {F : J → (ι → V) → W}
    (h : ∀ j ∈ a, Cost K s (F j) r) : Cost K s (∑ j ∈ a, F j) (a.card*r) := by
  induction a using Finset.induction_on with
  | empty => rw [card_empty,zero_mul,sum_empty]; exact Cost.zero _
  | @insert j a hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj,add_mul,one_mul,Nat.add_comm]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

lemma Cost.coord_sum {J : Type} (a : Finset J) {F : J → (ι → V) → W}
    (h : ∀ j ∈ a, Cost K s (F j) r) :
    Cost K s (fun x => ∑ j ∈ a, F j x) (a.card*r) := by
  have he : (fun x => ∑ j ∈ a, F j x) = ∑ j ∈ a, F j :=
    funext fun x => (Finset.sum_apply x a F).symm
  rw [he]
  exact Cost.sum a h

lemma Cost.neg (h : Cost K s f r) : Cost K s (-f) r := by
  induction h with
  | zero s => rw [neg_zero]; exact Cost.zero _
  | @term s t a g hn hd ha hg =>
    have he : -(fun x => a x • g x) = fun x => a x • (-g x) := by funext; simp
    rw [he]
    exact Cost.term hn hd ha (hg.post (-LinearMap.id))
  | add _ _ ih ih' => rw [neg_add]; exact ih.add ih'
  | mono _ h ih => exact ih.mono h

lemma Cost.sub (h : Cost K s f r) (h' : Cost K s g k) : Cost K s (f-g) (r+k) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma Cost.bridge (h : Cost K s (f-g) r) (h' : Cost K s g k) : Cost K s f (r+k) := by
  simpa only [sub_add_cancel] using h.add h'

end BGFixed

end

/-! Multilinearity of the correction factors. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s t : Finset ι}

open Line
variable {i : ι} {A : SystemEq ι K V}

lemma constraint_slots (ha : Valid (insert i s) A) (a : ι → V) (I : Finset ι) (v : V) :
    Slots K I (fun x => constraint ha a x I v) := by
  apply Slots.pi
  intro e
  exact column_slots (ha _ e.property).2.2 i a I v

lemma loss_slots (L : (ι → V) → Pencil ι K V W) (S : W →ₗ[K] V)
    (hL : ∀ I v, Slots K I (fun x => L x I v)) (hi : i ∉ s) :
    Slots K (insert i s) (fun x => loss (L x) S s (x i)) ∧
    Slots K (insert i s) (fun x => jet (L x) S s (x i)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hl : Slots K (insert i s) (fun x => loss (L x) S s (x i)) := by
      rcases eq_empty_or_nonempty s with h|h
      · subst s
        have h' := Slots.act (hL ∅) (Slots.index (V := V) K i) (by simp)
        simp only [empty_union] at h'
        have hz (x) : loss (L x) S ∅ = L x ∅ := by rw [loss,ite_eq_left rfl]
        simp only [hz]
        exact h'
      simp only [loss_next _ S h,tailSum]
      apply Slots.coord_sum
      intro I hI
      have hsub : s \ I ⊂ s :=
        ⟨sdiff_subset,fun h' => (sub_card hI).not_ge (card_le_card h')⟩
      have hn : i ∉ s \ I := fun hh => hi (sdiff_subset hh)
      exact Slots.act_split hi (mem_powerset.mp (mem_erase.mp hI).2) (hL I)
        (ih _ hsub hn).2
    refine ⟨hl,?_⟩
    have he : Slots K (insert i s) (fun x : ι → V =>
        ((if s = ∅ then LinearMap.id else 0) : V →ₗ[K] V) (x i)) := by
      by_cases h : s = ∅
      · subst s
        simp only [ite_true, LinearMap.id_apply]
        exact Slots.index K i
      · simp only [ite_eq_right h,LinearMap.zero_apply]
        exact Slots.const_zero _
    exact he.minus (hl.post S)

end BGFixed

end

/-! Treating a subset of the input slots as part of the output. -/
noncomputable section
namespace BGFixed
open Finset Function
open scoped BigOperators Classical

variable {ι K V W U : Type} [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {s t : Finset ι}

variable {z : Finset ι} {f : (ι → V) → W}

def pack (z : Finset ι) (f : (ι → V) → W) (x y : ι → V) : W := f (mix z x y)

lemma Slots.pack_left (h : Slots K (s ∪ z) f) (hd : Disjoint s z) : Slots K s (pack z f) := by
  apply Slots.pi
  intro y
  have he : (s ∪ z) \ z = s := by
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_left.mp hd h⟩⟩
  have hx := h.fix z y
  rw [he] at hx
  exact hx

lemma Slots.pack_right (h : Slots K (s ∪ z) f) (x : ι → V) : Slots K z (pack z f x) :=
  h.restrict subset_union_right x

lemma mix_diag {X : Type} (s : Finset ι) (x : ι → X) : mix s x x = x := by
  funext j
  simp [mix]

lemma mix_coincide {X : Type} {x y : ι → X} (h : ∀ i ∈ s, x i = y i) :
    mix s y x = y := by
  funext j
  by_cases hj : j ∈ s <;> simp [mix,hj,h]

variable {J : Type} [Fintype J]

lemma combine_basis (L : (J → K) →ₗ[K] W) (v : J → K) :
    L v = ∑ j, v j • L (Pi.single j 1) := by
  have he : (∑ j, v j • Pi.single j (1:K)) = v := by
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  simpa only [map_sum,map_smul] using congrArg L he.symm

lemma Cost.contract {a : (ι → V) → J → K} {B : (ι → V) → (J → K) →ₗ[K] W}
    (hs : s.Nonempty) (hd : Disjoint s t) (ha : Slots K s a)
    (hb : ∀ v, Slots K t (fun x => B x v)) :
    Cost K (s ∪ t) (fun x => B x (a x)) (Fintype.card J) := by
  have he : (fun x => B x (a x)) =
      (fun x => ∑ j, a x j • B x (Pi.single j 1)) :=
    funext fun _ => combine_basis _ _
  rw [he]
  have hh := Cost.coord_sum univ (F := fun j x => a x j • B x (Pi.single j 1))
    (fun j _ => Cost.term hs hd (ha.post (LinearMap.proj j)) (hb _))
  rwa [card_univ,mul_one] at hh

end BGFixed

end
