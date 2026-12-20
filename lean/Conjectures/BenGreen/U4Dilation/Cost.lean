import Conjectures.BenGreen.U4Dilation.Incidence
import Conjectures.BenGreen.U4Dilation.MeanFit

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical BigOperators

variable {p n : ℕ} [Fact p.Prime] {P : ℝ}

def tests (U : Submodule (ZMod p) (V p n)) (D : Finset (V p n)) (c : ZMod p)
    (q : U × U) : Finset (Triple (V p n)) :=
  reps D c q.1.val ×ˢ reps D c q.2.val ×ˢ reps D c (q.1.val + q.2.val)

private lemma sum_separate {α β : Type} [Fintype α] [DecidableEq β]
    (T : α → Finset β) (S : Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b)
    (sub : ∀ a, T a ⊆ S) (dis : ∀ a a' b, b ∈ T a → b ∈ T a' → a = a') :
    (∑ a, ∑ b ∈ T a, f b) ≤ ∑ b ∈ S, f b := by
  let R := univ.sigma T
  let g : (Σ _a : α, β) → β := fun x => x.2
  have hi : Set.InjOn g R := by
    rintro ⟨a,b⟩ h ⟨a',b'⟩ h' e
    change b = b' at e
    subst b'
    have he := dis a a' b (mem_sigma.mp h).2 (mem_sigma.mp h').2
    subst a'
    rfl
  have hs : R.image g ⊆ S := by
    intro t ht
    obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp ht
    exact sub a (mem_sigma.mp h).2
  rw [sum_sigma']
  exact sum_le_sum_of_injOn g hi hs (fun _ _ => le_rfl) (fun b _ _ => hf b)

theorem charge (M : V p n → Mat p n) (E : V p n → Finset (V p n))
    {m : V p n} {D : Finset (V p n)} (h : Matches M E m D)
    (U : Submodule (ZMod p) (V p n)) (c : ZMod p) :
    (∑ q : U × U, ∑ t ∈ tests U D c q, price (defectMat M c t)) ≤ spend M E m := by
  let S := (relations c (V p n)).filter fun t => defectMat M c t m ∈ defectErr E c t
  have hv (q : U × U) (t : Triple (V p n)) (ht : t ∈ tests U D c q) :
      (probe c t.1, probe c t.2.1) = (q.1.val, q.2.val) ∧ t ∈ S := by
    obtain ⟨h1, h2, h3⟩ := (show t.1 ∈ reps D c q.1.val ∧ t.2.1 ∈ reps D c q.2.val ∧
        t.2.2 ∈ reps D c (q.1.val + q.2.val) by
      simpa only [tests, mem_product] using ht)
    have e1 := (mem_reps.mp h1).2
    have e2 := (mem_reps.mp h2).2
    have e3 := (mem_reps.mp h3).2
    exact ⟨Prod.ext e1 e2, mem_filter.mpr ⟨(mem_relations c t).mpr (by rw [e1, e2, e3]),
      match_triple M E h h1 h2 h3⟩⟩
  have hsub (q) : tests U D c q ⊆ S := fun t ht => (hv q t ht).2
  have hdis (q q' : U × U) (t : Triple (V p n))
      (h1 : t ∈ tests U D c q) (h2 : t ∈ tests U D c q') : q = q' := by
    have he := (hv q t h1).1.symm.trans (hv q' t h2).1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  calc
    _ ≤ ∑ t ∈ S, price (defectMat M c t) :=
      sum_separate (tests U D c) S (fun t => price (defectMat M c t))
        (fun _ => (price_pos _).le) hsub hdis
    _ ≤ spend M E m :=
      single_le_sum (s := univ) (f := fun a : ZMod p =>
        ∑ t ∈ relations a (V p n) with defectMat M a t m ∈ defectErr E a t,
          price (defectMat M a t))
        (fun _ _ => sum_nonneg fun _ _ => (price_pos _).le) (mem_univ c)

private lemma exp_expect {ι : Type} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    Real.exp (𝔼 i ∈ s, f i) ≤ 𝔼 i ∈ s, Real.exp (f i) := by
  have h := convexOn_exp.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := f)
    (fun _ _ => by positivity) (by simp [hs.card_pos.ne']) (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, ← mul_sum, expect_eq_sum_div_card, div_eq_inv_mul] using h

private lemma exp_tri {ι : Type} (F : ι → Mat p n) {a b d : Finset ι}
    (ha : a.Nonempty) (hb : b.Nonempty) (hd : d.Nonempty) :
    Real.exp (Real.log p * triLoss F a b d) ≤
      𝔼 t ∈ a ×ˢ b ×ˢ d, price (F t.1 + F t.2.1 - F t.2.2) := by
  let f (t : ι × ι × ι) := Real.log p * rk (F t.1 + F t.2.1 - F t.2.2)
  have he : Real.log p * triLoss F a b d = 𝔼 t ∈ a ×ˢ b ×ˢ d, f t := by
    simp only [triLoss, expect_eq_sum_div_card, ← sum_div, f, sum_product, card_product,
      Nat.cast_mul, ← mul_sum]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  refine (exp_expect (ha.product (hb.product hd)) f).trans_eq ?_
  exact expect_congr rfl fun t _ => (Real.rpow_def_of_pos
    (Nat.cast_pos.mpr (Fact.out : p.Prime).pos : (0:ℝ) < p) _).symm

private lemma sum_price {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x)
    {A B : ℝ} (hs : s.Nonempty) (hb : B ≤ A * s.card) :
    B * (𝔼 x ∈ s, f x) ≤ A * (∑ x ∈ s, f x) := by
  rw [expect_eq_sum_div_card, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)]
  exact (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => hf _)).trans_eq (by ring)

def meanTri (M : V p n → Mat p n) (U : Submodule (ZMod p) (V p n))
    (D : Finset (V p n)) (c : ZMod p) : ℝ :=
  𝔼 u : U, 𝔼 v : U, triLoss (sampleMat M c) (reps D c u.val) (reps D c v.val)
    (reps D c (u.val + v.val))

set_option maxHeartbeats 700000 in
theorem mean_cost (M : V p n → Mat p n) (E : V p n → Finset (V p n))
    {m : V p n} {D : Finset (V p n)} (hm : Matches M E m D)
    (U : Submodule (ZMod p) (V p n)) (c : ZMod p) (hP : 2 ≤ P)
    (hu : (Fintype.card (V p n) : ℝ) ≤ P * Fintype.card U)
    (hr : ∀ v : U, (Fintype.card (V p n) : ℝ)^3 ≤ P * (reps D c v.val).card)
    (hs : spend M E m ≤ P^14 * (Fintype.card (V p n) : ℝ)^11) :
    Real.log p * meanTri M U D c ≤ 19 * Real.log P := by
  let N := (Fintype.card (V p n) : ℝ)
  let R (x : U) := reps D c x.val
  let W (q : U × U) := Real.log p * triLoss (sampleMat M c) (R q.1) (R q.2) (R (q.1+q.2))
  have h0 : 0 < P := by linarith
  have hN : 0 < N := by unfold N; positivity
  have hn (x : U) : (R x).Nonempty := by
    by_contra h
    have h1 := hr x
    rw [show reps D c x.val = ∅ from not_nonempty_iff_eq_empty.mp h, card_empty,
      Nat.cast_zero, mul_zero] at h1
    exact (pow_pos hN 3).not_ge h1
  have hw (q : U × U) : N^9 * Real.exp (W q) ≤
      P^3 * ∑ t ∈ tests U D c q, price (defectMat M c t) := by
    have hh : N^9 ≤ P^3 * ((tests U D c q).card : ℝ) := by
      simp only [tests, card_product, Nat.cast_mul]
      have hl := mul_le_mul (hr q.1) (mul_le_mul (hr q.2) (hr (q.1+q.2))
        (by positivity) (by positivity)) (by positivity) (by positivity)
      change N^3 * (N^3 * N^3) ≤ (P * ((R q.1).card : ℝ)) *
        (P * (R q.2).card * (P * (R (q.1 + q.2)).card)) at hl
      change N^9 ≤ P^3 * ((R q.1).card * ((R q.2).card * ((R (q.1+q.2)).card : ℝ)))
      linarith only [hl]
    exact (mul_le_mul_of_nonneg_left
      (exp_tri (sampleMat M c) (hn q.1) (hn q.2) (hn (q.1+q.2))) (pow_pos hN 9).le).trans
      (sum_price _ _ (fun _ => (price_pos _).le)
        ((hn q.1).product ((hn q.2).product (hn (q.1+q.2)))) hh)
  have hsum := sum_le_sum (s := univ) fun q _ => hw q
  rw [← mul_sum, ← mul_sum] at hsum
  have htotal : N^9 * (∑ q, Real.exp (W q)) ≤ P^3 * (P^14 * N^11) :=
    hsum.trans (mul_le_mul_of_nonneg_left ((charge M E hm U c).trans hs) (by positivity))
  have ht : (𝔼 q, Real.exp (W q)) ≤ P^19 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
      div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos hN 9)
    refine htotal.trans ?_
    calc
      _ = P^17 * N^9 * N^2 := by ring
      _ ≤ P^17 * N^9 * (P * (Fintype.card U : ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN.le hu 2) (by positivity)
      _ = _ := by ring
  have he := (exp_expect univ_nonempty W).trans ht
  have ha : (𝔼 q, W q) = Real.log p * meanTri M U D c := by
    simp only [W, R, meanTri, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
      ← sum_div, Fintype.card_prod, Nat.cast_mul, ← mul_sum, Submodule.coe_add]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [ha, ← Real.exp_log h0, ← Real.exp_nat_mul, Real.exp_le_exp] at he
  norm_num at he
  exact he

end
end GreenDilation
