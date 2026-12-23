import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset

variable {r m n d : ℕ}

private theorem frame_prime (p : ↥(Q n)) : p.val.Prime :=
  (mem_filter.mp (mem_filter.mp p.property).1).2.2.1

private theorem frame_chi_self (p : ↥(Q n)) : chi p p = 0 := by
  have : Fact p.val.Prime := ⟨frame_prime p⟩
  unfold chi
  rw [← jacobiSym.legendreSym.to_jacobiSym, (legendreSym.eq_zero_iff _ _).mpr, Int.cast_zero]
  simp

private theorem frame_chi {p q : ↥(Q n)} (hne : p ≠ q) :
    chi p q = ch (a p q) := by
  have : Fact q.val.Prime := ⟨frame_prime q⟩
  have h0 : (p.val : ZMod q.val) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (frame_prime p).dvd_iff_eq (frame_prime q).ne_one]
    exact fun he => hne (Subtype.ext he)
  have hs : (∃ x : ℕ, x < q.val ∧ (x*x) % q.val = p.val % q.val) ↔
      IsSquare (p.val : ZMod q.val) := by
    constructor
    · rintro ⟨x, _, hx⟩
      refine ⟨x, ?_⟩
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
      exact hx.symm
    · rintro ⟨x, hx⟩
      refine ⟨x.val, x.val_lt, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hx.symm
  unfold chi a
  rw [← jacobiSym.legendreSym.to_jacobiSym, if_congr hs rfl rfl]
  by_cases h : IsSquare (p.val : ZMod q.val)
  · rw [ite_eq_left h, (legendreSym.eq_one_iff' _ h0).mpr h]
    norm_num [ch]
  · rw [ite_eq_right h, (legendreSym.eq_neg_one_iff' _).mpr h]
    norm_num [ch]

private theorem frame_chi_prod_left (x : Pick (Q n) m) (s : Finset (Fin m)) (b : ℕ) :
    chi (∏ i ∈ s, (x i).val) b = ∏ i ∈ s, chi (x i) b := by
  induction s using Finset.induction_on with
  | empty => simp [chi, jacobiSym.one_left]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ← ih]
    simp only [chi, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]

private theorem frame_chi_prod_right (a : ℕ) (y : Pick (Q n) m) (s : Finset (Fin m)) :
    chi a (∏ j ∈ s, (y j).val) = ∏ j ∈ s, chi a (y j) := by
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | @insert i s hi ih =>
    have h : (∏ j ∈ s, (y j).val) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j _ => (frame_prime (y j)).ne_zero
    rw [prod_insert hi, prod_insert hi, ← ih]
    simp only [chi, jacobiSym.mul_right' _ (frame_prime (y i)).ne_zero h, Int.cast_mul]

-- Expand in both variables before considering repeated primes.
private theorem frame_bil_prod (x y : Pick (Q n) m) :
    bil x y = ∏ i, ∏ j, chi (x i) (y j) := by
  unfold bil mulPick
  rw [frame_chi_prod_left]
  exact prod_congr rfl fun _ _ => frame_chi_prod_right _ _ _

private theorem frame_bil_zero {x y : Pick (Q n) m} (h : ¬away x y) : bil x y = 0 := by
  unfold away at h
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  rw [frame_bil_prod]
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  rw [hij, frame_chi_self]

private theorem frame_ch_sum (s : Finset (Fin m)) (f : Fin m → Bit) :
    ch (∑ i ∈ s, f i) = ∏ i ∈ s, ch (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ch]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, ch_add, ih]

private theorem frame_bil_ch {x y : Pick (Q n) m} (h : away x y) :
    bil x y = ch (∑ i, ∑ j, (a (x i) (y j) : Bit)) := by
  rw [frame_bil_prod, frame_ch_sum]
  apply prod_congr rfl
  intro i _
  rw [frame_ch_sum]
  exact prod_congr rfl fun j _ => frame_chi (h i j)

private theorem frame_lay {P : Finset ℕ} (x z y : Pick P m) (t : Pick P d) :
    Function.Injective (lay x z y t) ↔
      away x z ∧ away y t ∧ (away x y ∧ away z y) ∧ (away x t ∧ away z t) := by
  simp only [lay, Sum.elim_injective, x.injective, z.injective, y.injective, t.injective,
    true_and, Sum.forall, Sum.elim_inl, Sum.elim_inr, forall_and, away]


private theorem frame_arc (u : Lab r) : arc u u = 0 := by
  simp [arc, CharTwo.add_self_eq_zero]

private def frame_link (u v : Lab r) (p q : ↥(Q n)) : Bit :=
  (a p q : Bit) * arc u v + (a q p : Bit) * arc v u

-- Reversing an edge adds a constant determined by the two labels.
private theorem frame_link_eq {u v : Lab r} {p q : ↥(Q n)}
    (hv : touch u v ≠ 0) (hp : p ≠ q) :
    frame_link u v p q = arc v u + (a p q : Bit) := by
  have ha : (a p q : Bit) + (a q p : Bit) = 1 := by
    rw [← Nat.cast_add, a_pair p.property q.property (fun e => hp (Subtype.ext e)), Nat.cast_one]
  have h : ∀ s t b c : Bit, s + t = 1 → b + c ≠ 0 → s * b + t * c = c + s := by decide
  exact h _ _ _ _ ha hv

private def frame_all {I : Type} [Fintype I] (v : I → Lab r) (p : I → ↥(Q n)) : Bit :=
  ∑ i, (node (v i) + ∑ j, (a (p i) (p j) : Bit) * arc (v i) (v j))

private def frame_head {J : Type} [Fintype J] (u : Lab r) (w : J → Lab r)
    (q : J → ↥(Q n)) (p : ↥(Q n)) : Bit :=
  node u + ∑ j, frame_link u (w j) p (q j)

-- Among vertices of the same label all directed interactions vanish.
private theorem frame_split {I J : Type} [Fintype I] [Fintype J]
    (v : I ⊕ J → Lab r) (u : Lab r) (hu : ∀ i, v (.inl i) = u)
    (p : I → ↥(Q n)) (q : J → ↥(Q n)) :
    ch (frame_all v (Sum.elim p q)) =
      ch (frame_all (fun j => v (.inr j)) q) *
        ch (∑ i, frame_head u (fun j => v (.inr j)) q (p i)) := by
  rw [← ch_add]
  congr 1
  simp only [frame_all, frame_head, frame_link, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, hu, frame_arc, mul_zero, sum_const_zero, zero_add, sum_add_distrib]
  rw [sum_comm (f := fun (j : J) (i : I) => (a (q j) (p i) : Bit) * arc (v (.inr j)) u)]
  ac_rfl

private def frame_fixed (u : Lab r) (w : Fin m ⊕ Fin d → Lab r) (t : Pick (Q n) d)
    (p : ↥(Q n)) : Bit :=
  node u + (∑ j, arc (w (.inl j)) u) + ∑ l, frame_link u (w (.inr l)) p (t l)

private theorem frame_side (u : Lab r) (w : Fin m ⊕ Fin d → Lab r)
    (hw : ∀ j, touch u (w (.inl j)) ≠ 0) (t : Pick (Q n) d)
    {x y : Pick (Q n) m} (h : away x y) :
    ch (∑ i, frame_head u w (Sum.elim y t) (x i)) =
      ch (∑ i, frame_fixed u w t (x i)) * bil x y := by
  rw [frame_bil_ch h, ← ch_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  have he (j : Fin m) : frame_link u (w (.inl j)) (x i) (y j) =
      arc (w (.inl j)) u + (a (x i) (y j) : Bit) := frame_link_eq (hw j) (h i j)
  simp only [frame_head, frame_fixed, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    he, sum_add_distrib]
  ac_rfl

private def frame_weight (t : Pick (Q n) d) (b : Pick (Q n) m → Bit)
    (x : Pick (Q n) m) : ℝ :=
  if away x t then ch (b x) else 0

private theorem frame_bound (t : Pick (Q n) d) (b : Pick (Q n) m → Bit) :
    bounded (frame_weight t b) := by
  intro x
  unfold frame_weight ch
  split_ifs <;> norm_num

-- The two copies of the repeated label share the same weight.
theorem word_factor (v : Layout m d → Lab r) (hv : arranged v) (t : Pick (Q n) d) :
    ∃ f g h : Pick (Q n) m → ℝ, bounded f ∧ bounded g ∧ bounded h ∧
      ∀ x z y : Pick (Q n) m,
        (if Function.Injective (lay x z y t) then word v (fun i => (lay x z y t i).val) else 0) =
          h y * (if away x z then (f x * bil x y) * (g z * bil z y) else 0) := by
  obtain ⟨u, hu, hw⟩ := hv
  let w : Fin m ⊕ Fin d → Lab r := fun j => v (.inr j)
  let b : Pick (Q n) m → Bit := fun x => ∑ i, frame_fixed u w t (x i)
  let c : Pick (Q n) m → Bit := fun y => frame_all w (Sum.elim y t)
  refine ⟨frame_weight t b, frame_weight t b, frame_weight t c,
    frame_bound t b, frame_bound t b, frame_bound t c, ?_⟩
  intro x z y
  simp only [frame_lay]
  by_cases hxz : away x z
  case neg => simp [hxz]
  by_cases hyt : away y t
  case neg => simp [hyt, frame_weight]
  by_cases hxy : away x y
  case neg => simp [hxy, frame_bil_zero hxy]
  by_cases hzy : away z y
  case neg => simp [hzy, frame_bil_zero hzy]
  by_cases hxt : away x t
  case neg => simp [hxt, frame_weight]
  by_cases hzt : away z t
  case neg => simp [hzt, frame_weight]
  simp [hxz, hyt, hxy, hzy, hxt, hzt, frame_weight]
  change ch (frame_all v (Sum.elim (Sum.elim x z) (Sum.elim y t))) = _
  rw [frame_split v u hu, Fintype.sum_sum_type, ch_add]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [frame_side u w hw t hxy, frame_side u w hw t hzy]

end BY
end
