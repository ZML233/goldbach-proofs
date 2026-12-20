import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Intersections
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A finite comparison lemma for nonnegative weights on a simple graph.
The loss in the bilinear test is controlled by the degrees of the two
endpoints. The other edges are controlled by induction on the number of
substitutions. The vertex domain is a product of finite progressions.
-/

namespace GN06.EdgeTransfer
open Finset GN06.Intersections
noncomputable section

variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E]
  {M d : ℕ} {c : V → ℤ} {n : V → ℕ}

def swapSites (u v : V) (x y : V → ℤ) (i : V) :=
  if i = u ∨ i = v then x i else y i

theorem mem_swap {x y : V → ℤ} (hx : x ∈ box M c n) (hy : y ∈ box M c n)
    (u v : V) : swapSites u v x y ∈ box M c n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  unfold swapSites
  split
  · exact Fintype.mem_piFinset.mp hx i
  · exact Fintype.mem_piFinset.mp hy i

/-- Average over fresh values of two coordinates and old values of the rest. -/
theorem resample (M : ℕ) (c : V → ℤ) (n : V → ℕ) (u v : V) (f : (V → ℤ) → ℝ) :
    ∑ y ∈ box M c n, ∑ x ∈ box M c n, f (swapSites u v x y) =
    (box M c n).card * ∑ x ∈ box M c n, f x := by
  let Ω := box M c n
  let h : (V → ℤ) × (V → ℤ) → (V → ℤ) × (V → ℤ) :=
    fun a => (swapSites u v a.1 a.2, swapSites u v a.2 a.1)
  have hm (a) (ha : a ∈ Ω ×ˢ Ω) : h a ∈ Ω ×ˢ Ω := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp ha
    exact mem_product.mpr ⟨mem_swap h₁ h₂ u v, mem_swap h₂ h₁ u v⟩
  have hh (a) (_ : a ∈ Ω ×ˢ Ω) : h (h a) = a := by
    ext i <;> dsimp [h,swapSites] <;> split <;> rfl
  have hc := sum_nbij' (s := Ω ×ˢ Ω) (t := Ω ×ˢ Ω)
    (f := fun a => f (swapSites u v a.2 a.1)) (g := fun a => f a.2)
    h h hm hm hh hh (fun _ _ => rfl)
  rw [sum_product, sum_product] at hc
  simpa only [Ω, sum_const, nsmul_eq_mul] using hc

def Touch (u v : E → V) (i : V) (e : E) : Prop := u e = i ∨ v e = i

instance (u v : E → V) (i : V) (e : E) : Decidable (Touch u v i e) := by
  unfold Touch
  infer_instance

/-- Only degrees excluding the edge currently being changed are counted. -/
structure Simple (T : Finset E) (u v : E → V) (d : ℕ) : Prop where
  unique : ∀ e ∈ T, ∀ f ∈ T, f ≠ e → Touch u v (u e) f → ¬ Touch u v (v e) f
  left : ∀ e ∈ T, ((T.erase e).filter (Touch u v (u e))).card ≤ d
  right : ∀ e ∈ T, ((T.erase e).filter (Touch u v (v e))).card ≤ d

def Local (u v : E → V) (w : E → (V → ℤ) → ℝ) : Prop :=
  ∀ (e : E) (x y : V → ℤ), x (u e) = y (u e) → x (v e) = y (v e) → w e x = w e y

def OnSite (i : V) (f : (V → ℤ) → ℝ) : Prop :=
  ∀ x y, x i = y i → f x = f y

/-- This only tests a single edge against two functions of one variable. -/
def Bilinear (Ω : Finset (V → ℤ)) (i j : V) (w : (V → ℤ) → ℝ) (L ε : ℝ) : Prop :=
  ∀ A B : (V → ℤ) → ℝ, OnSite i A → OnSite j B →
    (∀ x ∈ Ω, 0 ≤ A x ∧ A x ≤ L) → (∀ x ∈ Ω, 0 ≤ B x ∧ B x ≤ L) →
      |∑ x ∈ Ω, w x * (A x * B x)| ≤ ε * Ω.card

def mass (Ω : Finset (V → ℤ)) (H : Finset E) (w : E → (V → ℤ) → ℝ) : ℝ :=
  ∑ x ∈ Ω, ∏ e ∈ H, w e x

variable {T H J : Finset E} {u v : E → V} {e : E}
  {D B ε : ℝ} {w F G : E → (V → ℤ) → ℝ} {Ω : Finset (V → ℤ)}

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem prod_bounds (hD : 1 ≤ D) (h : H.card ≤ d) {x : V → ℤ}
    (hw : ∀ e ∈ H, 0 ≤ w e x ∧ w e x ≤ D) :
    0 ≤ ∏ e ∈ H, w e x ∧ ∏ e ∈ H, w e x ≤ D^d := by
  refine ⟨prod_nonneg fun e he => (hw e he).1,?_⟩
  have hp := prod_le_prod₀ (s := H) (f := fun e => w e x) (g := fun _ => D)
    (fun e he => (hw e he).1) (fun e he => (hw e he).2)
  rw [prod_const] at hp
  exact hp.trans (pow_le_pow_right₀ hD h)

omit [Fintype V] [DecidableEq E] in
theorem Local.on_left (h : Local u v w) {i j : V}
    (hv : ∀ f ∈ H, ¬ Touch u v j f) (y : V → ℤ) :
    OnSite i (fun x => ∏ f ∈ H, w f (swapSites i j x y)) := by
  intro x z hix
  apply prod_congr rfl
  intro f hf
  have hf' := hv f hf
  unfold Touch at hf'
  apply h
  · dsimp only [swapSites]
    split
    · rename_i ha
      rw [ha.resolve_right (fun h' => hf' (Or.inl h'))]
      exact hix
    · rfl
  · dsimp only [swapSites]
    split
    · rename_i ha
      rw [ha.resolve_right (fun h' => hf' (Or.inr h'))]
      exact hix
    · rfl

omit [Fintype V] [DecidableEq E] in
theorem Local.on_right (h : Local u v w) {i j : V}
    (hu : ∀ f ∈ H, ¬ Touch u v i f) (y : V → ℤ) :
    OnSite j (fun x => ∏ f ∈ H, w f (swapSites i j x y)) := by
  have heq : swapSites i j = swapSites j i := by
    funext x z k
    simp only [swapSites, or_comm]
  rw [heq]
  exact h.on_left hu y

omit [Fintype V] [DecidableEq E] in
theorem Local.outside (h : Local u v w) {i j : V}
    (hu : ∀ f ∈ H, ¬ Touch u v i f) (hv : ∀ f ∈ H, ¬ Touch u v j f) (x y : V → ℤ) :
    (∏ f ∈ H, w f (swapSites i j x y)) = ∏ f ∈ H, w f y := by
  apply prod_congr rfl
  intro f hf
  have h₁ := hu f hf
  have h₂ := hv f hf
  simp only [Touch, not_or] at h₁ h₂
  apply h <;> simp only [swapSites, h₁.1, h₁.2, h₂.1, h₂.2, or_self, ↓reduceIte]


/-- Changing one edge only charges the graph induced outside its endpoints. -/
theorem single (hm : (box M c n).Nonempty) (hg : Simple T u v d)
    (he : e ∈ T) (hs : H ⊆ T.erase e) (hD : 1 ≤ D)
    (h0 : ∀ f ∈ H, ∀ x ∈ box M c n, 0 ≤ w f x ∧ w f x ≤ D)
    (hw : Local u v w) (hF : Local u v F)
    (hcut : Bilinear (box M c n) (u e) (v e) (F e) (D^d) ε) :
    ∃ J ⊆ H, |∑ x ∈ box M c n, F e x * ∏ f ∈ H, w f x| ≤ ε * mass (box M c n) J w := by
  let O := box M c n
  let L := H.filter (Touch u v (u e))
  let A := H.filter (fun f => ¬ Touch u v (u e) f)
  let R := A.filter (Touch u v (v e))
  let C := A.filter (fun f => ¬ Touch u v (v e) f)
  have hal : L ⊆ H := filter_subset ..
  have haa : A ⊆ H := filter_subset ..
  have har : R ⊆ H := (filter_subset ..).trans haa
  have hac : C ⊆ H := (filter_subset ..).trans haa
  have hl : L.card ≤ d :=
    (card_le_card (filter_subset_filter _ hs)).trans (hg.left e he)
  have hr : R.card ≤ d :=
    (card_le_card (filter_subset_filter _ (haa.trans hs))).trans (hg.right e he)
  have hnl (f) (hf : f ∈ L) : ¬ Touch u v (v e) f := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp (hs (hal hf))
    exact hg.unique e he f hmem hne (mem_filter.mp hf).2
  have hnr (f) (hf : f ∈ R) : ¬ Touch u v (u e) f :=
    (mem_filter.mp (mem_filter.mp hf).1).2
  have hcl (f) (hf : f ∈ C) : ¬ Touch u v (u e) f :=
    (mem_filter.mp (mem_filter.mp hf).1).2
  have hcr (f) (hf : f ∈ C) : ¬ Touch u v (v e) f := (mem_filter.mp hf).2
  let z := swapSites (u e) (v e)
  let t := fun x => F e x * ∏ f ∈ H, w f x
  have inner (y) (hy : y ∈ O) :
      |∑ x ∈ O, t (z x y)| ≤ ε * O.card * ∏ f ∈ C, w f y := by
    let l := fun x => ∏ f ∈ L, w f (z x y)
    let r := fun x => ∏ f ∈ R, w f (z x y)
    have hlr (x) (hx : x ∈ O) : z x y ∈ O := mem_swap hx hy _ _
    have htest := hcut l r (hw.on_left hnl y) (hw.on_right hnr y)
      (fun x hx => prod_bounds (w := w) hD hl
        (fun f hf => h0 f (hal hf) _ (hlr x hx)))
      (fun x hx => prod_bounds (w := w) hD hr
        (fun f hf => h0 f (har hf) _ (hlr x hx)))
    have hc : 0 ≤ ∏ f ∈ C, w f y :=
      prod_nonneg (fun f hf => (h0 f (hac hf) y hy).1)
    have heq (x) : t (z x y) = F e x * (l x * r x) * ∏ f ∈ C, w f y := by
      have he' : F e (z x y) = F e x := hF _ _ _ (by simp [z,swapSites]) (by simp [z,swapSites])
      have h₁ : (∏ f ∈ H, w f (z x y)) = l x * ∏ f ∈ A, w f (z x y) :=
        (prod_filter_mul_prod_filter_not _ _ _).symm
      have h₂ : (∏ f ∈ A, w f (z x y)) = r x * ∏ f ∈ C, w f (z x y) :=
        (prod_filter_mul_prod_filter_not _ _ _).symm
      have h₃ : (∏ f ∈ C, w f (z x y)) = ∏ f ∈ C, w f y := hw.outside hcl hcr x y
      dsimp only [t]
      rw [he', h₁, h₂, h₃, mul_assoc, mul_assoc]
    simp_rw [heq]
    rw [← sum_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right htest hc
  refine ⟨C,hac,?_⟩
  have hpos : 0 < (O.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hm)
  apply le_of_mul_le_mul_left _ hpos
  change (O.card : ℝ) * |∑ x ∈ O, t x| ≤ O.card * (ε * mass O C w)
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, ← resample M c n (u e) (v e) t]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum inner).trans
  rw [← mul_sum, mass, mul_comm ε, mul_assoc]


def mix (F G : E → (V → ℤ) → ℝ) (I : Finset E) (e : E) :=
  if e ∈ I then F e else G e

omit [DecidableEq V] [Fintype V] in
theorem swap_one {I : Finset E} (he : e ∉ I) (hh : e ∈ H) :
    mass Ω H (mix F G (insert e I)) - mass Ω H (mix F G I) =
      ∑ x ∈ Ω, (F e x - G e x) * ∏ f ∈ H.erase e, mix F G I f x := by
  rw [mass,mass,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_prod_erase _ _ hh, ← mul_prod_erase H (fun f => mix F G I f x) hh]
  have h : (∏ f ∈ H.erase e, mix F G (insert e I) f x) =
      ∏ f ∈ H.erase e, mix F G I f x := by
    apply prod_congr rfl
    intro f hf
    simp only [mix,mem_insert,(mem_erase.mp hf).1,false_or]
  rw [h, ← sub_mul]
  simp only [mix, mem_insert_self, ↓reduceIte, he]

structure Comparison (T : Finset E) (u v : E → V) (d : ℕ) (Ω : Finset (V → ℤ))
    (F G : E → (V → ℤ) → ℝ) (D B ε : ℝ) : Prop where
  simple : Simple T u v d
  nonempty : Ω.Nonempty
  large : 1 ≤ D
  reference : 1 ≤ B
  ordered : B ≤ D
  error : 0 ≤ ε
  small : T.card * ε ≤ 1/2
  f : Local u v F
  g : Local u v G
  true_bound : ∀ e ∈ T, ∀ x ∈ Ω, 0 ≤ F e x ∧ F e x ≤ D
  model_bound : ∀ e ∈ T, ∀ x ∈ Ω, 0 ≤ G e x ∧ G e x ≤ B
  cut : ∀ e ∈ T, Bilinear Ω (u e) (v e) (fun x => F e x - G e x) (D^d) ε

def charge (T : Finset E) (B : ℝ) (Ω : Finset (V → ℤ)) : ℝ :=
  2 * (Ω.card * B ^ T.card)

namespace Comparison

variable {I : Finset E}

omit [Fintype V] in
theorem bounds (h : Comparison T u v d Ω F G D B ε) :
    ∀ f ∈ T, ∀ x ∈ Ω, 0 ≤ mix F G I f x ∧ mix F G I f x ≤ D := by
  intro f hf x hx
  unfold mix
  split
  · exact h.true_bound f hf x hx
  · exact ⟨(h.model_bound f hf x hx).1, (h.model_bound f hf x hx).2.trans h.ordered⟩

omit [Fintype V] in
theorem local_mix (h : Comparison T u v d Ω F G D B ε) : Local u v (mix F G I) := by
  intro e x y hx hy
  unfold mix
  split
  · exact h.f _ _ _ hx hy
  · exact h.g _ _ _ hx hy

omit [Fintype V] in
theorem upper (h : Comparison T u v d Ω F G D B ε) (hi : I ⊆ T) (hh : H ⊆ T)
    (hyp : |mass Ω H (mix F G I) - mass Ω H G| ≤ I.card * ε * charge T B Ω) :
    mass Ω H (mix F G I) ≤ charge T B Ω := by
  have hbase : mass Ω H G ≤ Ω.card * B ^ T.card := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx =>
      (prod_bounds (w := G) h.reference (card_le_card hh)
        (fun e he => h.model_bound e (hh he) x hx)).2
  have hb : 0 ≤ B := zero_le_one.trans h.reference
  have hpr : 0 ≤ charge T B Ω := by unfold charge; positivity
  have hs := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hi)) h.error).trans h.small
  have hh' := (le_abs_self _).trans (hyp.trans (mul_le_mul_of_nonneg_right hs hpr))
  unfold charge at hh' ⊢
  linarith

/-- Inserting an edge in the substituted set does not cost any powers
of D from the nonincident edges. -/
theorem compare (h : Comparison T u v d (box M c n) F G D B ε)
    (hi : I ⊆ T) (hh : H ⊆ T) :
    |mass (box M c n) H (mix F G I) - mass (box M c n) H G| ≤
      I.card * ε * charge T B (box M c n) := by
  let O := box M c n
  induction I using Finset.induction_on generalizing H with
  | empty =>
    have hx : mix F G ∅ = G := by funext e; simp [mix]
    simp [hx]
  | @insert e I he ih =>
    obtain ⟨heT,hiT⟩ := insert_subset_iff.mp hi
    have hp : 0 ≤ ε * charge T B O := by
      have hB := zero_le_one.trans h.reference
      have hε := h.error
      unfold charge
      positivity
    have step : |mass O H (mix F G (insert e I)) - mass O H (mix F G I)| ≤
        ε * charge T B O := by
      by_cases hmem : e ∈ H
      · rw [swap_one he hmem]
        have hs : H.erase e ⊆ T.erase e := erase_subset_erase _ hh
        have hdiff : Local u v (fun a z => F a z - G a z) := by
          intro a x y hx hy
          exact congrArg₂ (· - ·) (h.f a x y hx hy) (h.g a x y hx hy)
        obtain ⟨J,hj,hj'⟩ := single (w := mix F G I) h.nonempty h.simple heT hs h.large
          (fun f hf => h.bounds f (hh (mem_of_mem_erase hf))) h.local_mix hdiff (h.cut e heT)
        have hjT : J ⊆ T := (hj.trans (erase_subset _ _)).trans hh
        exact hj'.trans (mul_le_mul_of_nonneg_left
          (h.upper hiT hjT (ih hiT hjT)) h.error)
      · have heq : mass O H (mix F G (insert e I)) = mass O H (mix F G I) := by
          apply sum_congr rfl
          intro x _
          apply prod_congr rfl
          intro f hf
          have hne : f ≠ e := by rintro rfl; exact hmem hf
          simp [mix,hne]
        rw [heq, sub_self, abs_zero]
        exact hp
    apply (abs_sub_le _ (mass O H (mix F G I)) _).trans
    apply (add_le_add step (ih hiT hh)).trans
    rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, add_comm]

theorem total (h : Comparison T u v d (box M c n) F G D B ε) :
    |mass (box M c n) T F - mass (box M c n) T G| ≤
      T.card * ε * charge T B (box M c n) := by
  have heq : mass (box M c n) T F = mass (box M c n) T (mix F G T) := by
    apply sum_congr rfl
    intro x _
    apply prod_congr rfl
    intro e he
    simp [mix,he]
  rw [heq]
  exact h.compare (Subset.refl T) (Subset.refl T)
end Comparison


/-- Weighted lower bounds become counts of simultaneous successes. -/
theorem Comparison.density (h : Comparison T u v d (box M c n) F G D B ε)
    {R : ℕ} {W : Finset (V → ℤ)}
    (hw : ∀ x ∈ box M c n, (∀ e ∈ T, F e x ≠ 0) → x ∈ W)
    (hmodel : (box M c n).card * D ^ T.card + R * (T.card * ε * charge T B (box M c n))
      ≤ R * mass (box M c n) T G) :
    (box M c n).card ≤ R * W.card := by
  let O := box M c n
  have ha (x) (hx : x ∈ O) (hn : x ∉ W) : (∏ e ∈ T, F e x) = 0 := by
    apply prod_eq_zero_iff.mpr
    by_contra h'
    exact hn (hw x hx fun e he hf => h' ⟨e,he,hf⟩)
  have upper : mass O T F ≤ W.card * D^T.card := by
    have heq : mass O T F = mass (O ∩ W) T F := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hn
      exact ha x hx fun h' => hn (mem_inter.mpr ⟨hx,h'⟩)
    have hp := zero_le_one.trans h.large
    rw [heq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (inter_subset_right (s₁ := O) (s₂ := W))))
      (pow_nonneg hp _))
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx =>
      (prod_bounds (w := F) h.large (le_refl T.card)
        (fun e he => h.true_bound e he x (mem_inter.mp hx).1)).2
  have hsub : mass O T G - mass O T F ≤ T.card * ε * charge T B O := by
    rw [← neg_sub]
    exact (neg_le_abs _).trans h.total
  have hupper := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg R : 0 ≤ (R:ℝ))
  have hdiff := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg R : 0 ≤ (R:ℝ))
  have hD : 0 < D := zero_lt_one.trans_le h.large
  have res : (O.card : ℝ) ≤ ↑(R * W.card) := by
    apply le_of_mul_le_mul_right _ (pow_pos hD T.card)
    rw [Nat.cast_mul]
    dsimp [O] at *
    linarith
  exact Nat.cast_le.mp res

omit [DecidableEq V] in
/-- An extra edge can encode the exclusion of rare boundary pairs.
The target weight vanishes on a small exceptional set, with model 1. -/
theorem bilinear_exception {L : ℝ} {i j : V} {Y : Finset (V → ℤ)}
    (hs : (Ω ∩ Y).card * (L*L) ≤ ε * Ω.card) :
    Bilinear Ω i j (fun x => (if x ∈ Y then (0:ℝ) else 1) - 1) L ε := by
  intro A B _ _ hA hB
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (x) (hx : x ∈ Ω) :
      |((if x ∈ Y then (0:ℝ) else 1) - 1) * (A x * B x)| ≤ if x ∈ Y then L*L else 0 := by
    split
    · have ha := hA x hx
      have hb := hB x hx
      rw [zero_sub, neg_one_mul, abs_neg, abs_of_nonneg (mul_nonneg ha.1 hb.1)]
      exact mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)
    · simp
  apply (sum_le_sum hh).trans
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  exact hs

end
end GN06.EdgeTransfer
