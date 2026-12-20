import Mathlib

open scoped BigOperators
open Finset

namespace HpzC

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def ind (S : Finset G) : G → ℕ := fun x => if x ∈ S then 1 else 0

noncomputable def conv (f g : G → ℕ) : G → ℕ := fun x => ∑ y : G, f y * g (x - y)

noncomputable def auto (f : G → ℕ) (u : G) : ℕ := ∑ x : G, f x * f (x + u)

noncomputable def negEquiv : G ≃ G :=
  ⟨fun x => -x, fun y => -y, by intro x; simp, by intro y; simp⟩

lemma term_ite (S : Finset G) (x : G) (T : Finset G) (y : G) :
    ind S y * ind T (x - y) = if y ∈ S then (if x - y ∈ T then (1:ℕ) else 0) else 0 := by
  unfold ind
  by_cases hy : y ∈ S <;> simp [hy]

lemma sum_ite_mem_S (S : Finset G) (c : G → ℕ) :
    (∑ y : G, if y ∈ S then c y else 0) = ∑ y ∈ S, c y := by
  rw [← Finset.sum_filter]
  congr 1
  ext y
  simp

lemma conv_ind_apply (S T : Finset G) (x : G) :
    conv (ind S) (ind T) x = ∑ a ∈ S, (if x - a ∈ T then (1:ℕ) else 0) := by
  unfold conv
  simp_rw [term_ite]
  rw [sum_ite_mem_S]

lemma sum_ite_add_eq (T : Finset G) (x a : G) :
    (∑ b ∈ T, if a + b = x then (1:ℕ) else 0) = if x - a ∈ T then 1 else 0 := by
  have hb : ∀ b : G, (if a + b = x then (1:ℕ) else 0) = (if b = x - a then (1:ℕ) else 0) := by
    intro b
    by_cases h : b = x - a
    · have h2 : a + b = x := by rw [h]; abel_nf
      simp [h, h2]
    · have h2 : a + b ≠ x := by
        intro hh
        apply h
        rw [← hh]; abel_nf
      simp [h, h2]
  simp_rw [hb]
  exact Finset.sum_ite_eq' T (x - a) (fun _ => (1:ℕ))

lemma R_eq_conv (S T : Finset G) (x : G) :
    ((S ×ˢ T).filter (fun z : G × G => z.1 + z.2 = x)).card = conv (ind S) (ind T) x := by
  rw [conv_ind_apply]
  have hcard : ((S ×ˢ T).filter (fun z : G × G => z.1 + z.2 = x)).card
      = ∑ z ∈ (S ×ˢ T).filter (fun z : G × G => z.1 + z.2 = x), (1:ℕ) := by
    simp
  rw [hcard, Finset.sum_filter, Finset.sum_product]
  simp_rw [sum_ite_add_eq]

lemma sum_ind (S : Finset G) : (∑ x : G, ind S x) = S.card := by
  unfold ind
  have h := Finset.sum_boole (R := ℕ) (fun x : G => x ∈ S) (Finset.univ : Finset G)
  simpa using h

lemma ind_refl (S : Finset G) (c x : G) :
    ind (S.image (fun a => c - a)) x = ind S (c - x) := by
  unfold ind
  have h : x ∈ S.image (fun a => c - a) ↔ c - x ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, hx⟩
      rw [← hx]
      have hca : c - (c - a) = a := by abel_nf
      rw [hca]
      exact ha
    · intro hx
      exact ⟨c - x, hx, by abel_nf⟩
  by_cases hh : c - x ∈ S
  · have hh' : x ∈ S.image (fun a => c - a) := h.mpr hh
    simp [hh, hh']
  · have hh' : x ∉ S.image (fun a => c - a) := fun hc => hh (h.mp hc)
    simp [hh, hh']

lemma eq_of_ind_eq (S T : Finset G) (h : ∀ x : G, ind S x = ind T x) : S = T := by
  ext x
  have hx := h x
  unfold ind at hx
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp [hS, hT] at hx ⊢

lemma ind_eq_one_iff (S : Finset G) (x : G) : ind S x = 1 ↔ x ∈ S := by
  unfold ind
  by_cases hx : x ∈ S <;> simp [hx]

lemma ind_zero_one (S : Finset G) (x : G) : ind S x = 0 ∨ ind S x = 1 := by
  unfold ind
  by_cases hx : x ∈ S <;> simp [hx]

lemma conv_comm (f g : G → ℕ) : conv f g = conv g f := by
  funext x
  unfold conv
  calc (∑ y : G, f y * g (x - y))
      = ∑ z : G, f (x - z) * g z := by
        refine Fintype.sum_equiv (Equiv.subLeft x) (fun y => f y * g (x - y))
          (fun z => f (x - z) * g z) ?_
        intro y
        simp [Equiv.subLeft_apply]
    _ = ∑ z : G, g z * f (x - z) := by
        apply Finset.sum_congr rfl; intro z _; rw [mul_comm]

lemma conv_assoc (f g h : G → ℕ) : conv (conv f g) h = conv f (conv g h) := by
  funext x
  have rhs : conv f (conv g h) x = ∑ z : G, f z * ∑ w : G, g w * h ((x - z) - w) := by
    simp only [conv]
  rw [rhs]
  unfold conv
  calc (∑ y : G, (∑ z : G, f z * g (y - z)) * h (x - y))
      = ∑ y : G, ∑ z : G, f z * g (y - z) * h (x - y) := by
        apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
    _ = ∑ z : G, ∑ y : G, f z * g (y - z) * h (x - y) := Finset.sum_comm
    _ = ∑ z : G, ∑ w : G, f z * g w * h (x - (z + w)) := by
        apply Finset.sum_congr rfl; intro z _
        refine Fintype.sum_equiv (Equiv.subRight z) (fun y => f z * g (y - z) * h (x - y))
          (fun w => f z * g w * h (x - (z + w))) ?_
        intro y
        rw [Equiv.subRight_apply]
        have hh : x - (z + (y - z)) = x - y := by abel_nf
        rw [hh]
    _ = ∑ z : G, ∑ w : G, f z * (g w * h ((x - z) - w)) := by
        apply Finset.sum_congr rfl; intro z _
        apply Finset.sum_congr rfl; intro w _
        have hh : x - (z + w) = (x - z) - w := by abel_nf
        rw [hh]; ring
    _ = ∑ z : G, f z * ∑ w : G, g w * h ((x - z) - w) := by
        apply Finset.sum_congr rfl; intro z _
        rw [Finset.mul_sum]

lemma conv_rotate (f g h : G → ℕ) : conv (conv f g) h = conv (conv g h) f := by
  rw [conv_assoc, conv_comm f (conv g h), conv_assoc]

lemma conv_ind_right (u : G → ℕ) (C : Finset G) (x : G) :
    conv u (ind C) x = ∑ c ∈ C, u (x - c) := by
  have h1 : conv u (ind C) x = ∑ y : G, u y * (if x - y ∈ C then (1:ℕ) else 0) := by
    unfold conv
    apply Finset.sum_congr rfl; intro y _
    unfold ind; rfl
  rw [h1]
  have h2 : (∑ y : G, u y * (if x - y ∈ C then (1:ℕ) else 0))
      = ∑ c : G, u (x - c) * (if c ∈ C then (1:ℕ) else 0) := by
    refine Fintype.sum_equiv (Equiv.subLeft x) (fun y => u y * (if x - y ∈ C then (1:ℕ) else 0))
      (fun c => u (x - c) * (if c ∈ C then (1:ℕ) else 0)) ?_
    intro y
    simp [Equiv.subLeft_apply]
  rw [h2]
  have h3 : (∑ c : G, u (x - c) * (if c ∈ C then (1:ℕ) else 0))
      = ∑ c : G, (if c ∈ C then u (x - c) else 0) := by
    apply Finset.sum_congr rfl; intro c _
    by_cases hc : c ∈ C <;> simp [hc]
  rw [h3, Finset.sum_ite_mem]
  simp

lemma conv_ind_left (C : Finset G) (u : G → ℕ) (x : G) :
    conv (ind C) u x = ∑ c ∈ C, u (x - c) := by
  rw [conv_comm (ind C) u]
  exact conv_ind_right u C x

lemma sum_conv (f g : G → ℕ) :
    (∑ x : G, conv f g x) = (∑ y : G, f y) * (∑ z : G, g z) := by
  unfold conv
  calc (∑ x : G, ∑ y : G, f y * g (x - y))
      = ∑ y : G, ∑ x : G, f y * g (x - y) := Finset.sum_comm
    _ = ∑ y : G, f y * ∑ x : G, g (x - y) := by
        apply Finset.sum_congr rfl; intro y _; rw [Finset.mul_sum]
    _ = ∑ y : G, f y * ∑ z : G, g z := by
        apply Finset.sum_congr rfl; intro y _
        have hh : (∑ x : G, g (x - y)) = ∑ z : G, g z := by
          refine Fintype.sum_equiv (Equiv.subRight y) (fun x => g (x - y)) (fun z => g z) ?_
          intro x
          simp [Equiv.subRight_apply]
        rw [hh]
    _ = (∑ y : G, f y) * (∑ z : G, g z) := by rw [Finset.sum_mul]

lemma sum_conv_ind (S T : Finset G) :
    (∑ x : G, conv (ind S) (ind T) x) = S.card * T.card := by
  rw [sum_conv, sum_ind, sum_ind]

lemma sum_ind_neg (S : Finset G) : (∑ x : G, ind S (-x)) = S.card := by
  have h : (∑ x : G, ind S (-x)) = ∑ x : G, ind S x := by
    refine Fintype.sum_equiv negEquiv (fun x => ind S (-x)) (fun y => ind S y) ?_
    intro x
    simp [negEquiv]
  rw [h, sum_ind]

lemma auto_neg (f : G → ℕ) (u : G) : auto f (-u) = auto f u := by
  unfold auto
  have h1 : ∀ x : G, x + -u = x - u := by intro x; abel_nf
  simp_rw [h1]
  calc (∑ x : G, f x * f (x - u))
      = ∑ y : G, f (y + u) * f y := by
        refine Fintype.sum_equiv (Equiv.subRight u) (fun x => f x * f (x - u))
          (fun y => f (y + u) * f y) ?_
        intro x
        rw [Equiv.subRight_apply]
        have hh : x - u + u = x := by abel_nf
        rw [hh]
    _ = ∑ y : G, f y * f (y + u) := by
        apply Finset.sum_congr rfl; intro y _; rw [mul_comm]

lemma auto_neg_ind (A : Finset G) (u : G) :
    auto (fun x => ind A (-x)) u = auto (ind A) u := by
  unfold auto
  calc (∑ x : G, ind A (-x) * ind A (-(x + u)))
      = ∑ y : G, ind A y * ind A (y - u) := by
        refine Fintype.sum_equiv negEquiv (fun x => ind A (-x) * ind A (-(x + u)))
          (fun y => ind A y * ind A (y - u)) ?_
        intro x
        have hh : -x - u = -(x + u) := by abel_nf
        simp [negEquiv, hh]
    _ = auto (ind A) (-u) := by
        unfold auto
        apply Finset.sum_congr rfl; intro y _
        rw [show y + -u = y - u by abel_nf]
    _ = auto (ind A) u := auto_neg (ind A) u

lemma conv_conv_auto (f g : G → ℕ) (t : G) :
    (∑ x : G, conv f g x * conv f g (x + t))
      = ∑ u : G, auto f u * auto g (t - u) := by
  have hx : ∀ x : G, conv f g x * conv f g (x + t)
      = ∑ y : G, ∑ z : G, f y * f z * (g (x - y) * g (x + t - z)) := by
    intro x
    unfold conv
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro z _
    ring
  simp_rw [hx]
  rw [Finset.sum_comm]
  have h2 : ∀ y : G, (∑ x : G, ∑ z : G, f y * f z * (g (x - y) * g (x + t - z)))
      = ∑ z : G, f y * f z * auto g (y + t - z) := by
    intro y
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    have h3 : (∑ x : G, f y * f z * (g (x - y) * g (x + t - z)))
        = f y * f z * ∑ x : G, g (x - y) * g (x + t - z) := by
      rw [Finset.mul_sum]
    rw [h3]
    congr 1
    have h4 : (∑ x : G, g (x - y) * g (x + t - z))
        = ∑ w : G, g w * g (w + (y + t - z)) := by
      refine Fintype.sum_equiv (Equiv.subRight y) (fun x => g (x - y) * g (x + t - z))
        (fun w => g w * g (w + (y + t - z))) ?_
      intro x
      rw [Equiv.subRight_apply]
      have hh : x - y + (y + t - z) = x + t - z := by abel_nf
      rw [hh]
    rw [h4]
    rfl
  simp_rw [h2]
  have h5 : ∀ y : G, (∑ z : G, f y * f z * auto g (y + t - z))
      = ∑ z : G, f y * f z * auto g (t - (z - y)) := by
    intro y; apply Finset.sum_congr rfl; intro z _; congr 2; abel_nf
  simp_rw [h5]
  calc (∑ y : G, ∑ z : G, f y * f z * auto g (t - (z - y)))
      = ∑ y : G, ∑ u : G, f y * f (y + u) * auto g (t - u) := by
        apply Finset.sum_congr rfl; intro y _
        exact (Fintype.sum_equiv (Equiv.subRight (-y))
          (fun u => f y * f (y + u) * auto g (t - u))
          (fun z => f y * f z * auto g (t - (z - y))) (by
            intro u
            have he : (Equiv.subRight (-y)) u = y + u := by rw [Equiv.subRight_apply]; abel_nf
            rw [he]
            have hh : y + u - y = u := by abel_nf
            rw [hh])).symm
    _ = ∑ u : G, auto f u * auto g (t - u) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        unfold auto
        rw [Finset.sum_mul]

lemma ind_pair_eq (h x : G) :
    ind ({0, h} : Finset G) x = if x = 0 ∨ x = h then (1:ℕ) else 0 := by
  unfold ind
  by_cases hx : x = 0 ∨ x = h <;> simp [hx]

lemma refl_injective (c : G) : Function.Injective (fun a : G => c - a) := by
  intro a1 a2 h
  have h1 : -a1 = -a2 := by
    have h2 : c + -a1 = c + -a2 := by simpa [sub_eq_add_neg] using h
    exact add_left_cancel h2
  have h3 := congrArg Neg.neg h1
  simpa using h3

lemma exists_nsmul_neg (a : G) (m : ℕ) : ∃ k : ℕ, k • a = -(m • a) := by
  let n := addOrderOf a
  have hnpos : 0 < n := addOrderOf_pos a
  have hn : n • a = 0 := addOrderOf_nsmul_eq_zero a
  have hmod : m • a = (m % n) • a := nsmul_eq_mod_nsmul m hn
  by_cases hr : m % n = 0
  · refine ⟨0, ?_⟩
    rw [zero_nsmul, hmod, hr, zero_nsmul, neg_zero]
  · have hrlt : m % n < n := Nat.mod_lt m hnpos
    refine ⟨n - m % n, ?_⟩
    have hsum : (n - m % n) • a + (m % n) • a = 0 := by
      rw [← add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt hrlt), hn]
    have h1 : (n - m % n) • a = -((m % n) • a) := by
      have hh := congrArg (fun z : G => z - (m % n) • a) hsum
      simpa using hh
    rw [hmod, h1]

lemma orbit_neg' (a x : G) (S : Finset G) :
    (∀ k : ℕ, x - k • a ∈ S) → (∀ k : ℕ, x + k • a ∈ S) := by
  intro h k
  obtain ⟨m, hm⟩ := exists_nsmul_neg a k
  have hk : x + k • a = x - m • a := by rw [hm]; abel_nf
  rw [hk]
  exact h m

lemma ind_pair_hsub (h x : G) :
    ind ({0, h} : Finset G) (h - x) = ind ({0, h} : Finset G) x := by
  rw [ind_pair_eq, ind_pair_eq]
  by_cases hx : x = 0 ∨ x = h
  · have hh : h - x = 0 ∨ h - x = h := by
      rcases hx with rfl | rfl
      · right; abel_nf
      · left; abel_nf
    rw [if_pos hx, if_pos hh]
  · have hh : ¬ (h - x = 0 ∨ h - x = h) := by
      intro hcontra
      apply hx
      rcases hcontra with h0 | h1
      · right
        have : x = h - (h - x) := by abel_nf
        rw [h0, sub_zero] at this
        exact this
      · left
        have : x = h - (h - x) := by abel_nf
        rw [h1] at this
        rw [sub_self] at this
        exact this
    rw [if_neg hx, if_neg hh]

lemma sum_ind_pair (C : Finset G) (x h : G) (hne : h ≠ 0) :
    (∑ c ∈ C, ind ({0, h} : Finset G) (x - c)) = ind C x + ind C (x - h) := by
  have hterm : ∀ c : G, ind ({0, h} : Finset G) (x - c)
      = (if c = x then (1:ℕ) else 0) + (if c = x - h then (1:ℕ) else 0) := by
    intro c
    rw [ind_pair_eq]
    by_cases h1 : c = x
    · have hx0 : x - c = 0 := by rw [h1]; abel_nf
      have hne2 : c ≠ x - h := by
        intro he; apply hne
        have h1x : x = x - h := h1.symm.trans he
        have hh := congrArg (fun z => z - x) h1x
        have h4 : -h = 0 := by simpa using hh
        have h5 := congrArg Neg.neg h4
        simpa using h5
      rw [if_pos (Or.inl hx0), if_pos h1, if_neg hne2]
    · by_cases h2 : c = x - h
      · have hxh : x - c = h := by rw [h2]; abel_nf
        rw [if_pos (Or.inr hxh), if_neg h1, if_pos h2]
      · have hx0 : x - c ≠ 0 := by
          intro hh; apply h1; rw [sub_eq_zero] at hh; exact hh.symm
        have hxh : x - c ≠ h := by intro hh; apply h2; rw [← hh]; abel_nf
        rw [if_neg (fun hh => hh.elim hx0 hxh), if_neg h1, if_neg h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have e1 : (∑ c ∈ C, if c = x then (1:ℕ) else 0) = ind C x := by
    unfold ind
    exact Finset.sum_ite_eq' C x (fun _ => (1:ℕ))
  have e2 : (∑ c ∈ C, if c = x - h then (1:ℕ) else 0) = ind C (x - h) := by
    unfold ind
    exact Finset.sum_ite_eq' C (x - h) (fun _ => (1:ℕ))
  rw [e1, e2]

lemma sum_supported_two (f : G → ℕ) (h : G) (hne : h ≠ 0)
    (hf : ∀ x : G, x ≠ 0 → x ≠ h → f x = 0) :
    (∑ x : G, f x) = f 0 + f h := by
  have hsub : ({0, h} : Finset G) ⊆ (Finset.univ : Finset G) := by intro x _; simp
  have hzero : ∀ x ∈ (Finset.univ : Finset G), x ∉ ({0, h} : Finset G) → f x = 0 := by
    intro x _ hx
    have hx0 : x ≠ 0 := by intro h0; apply hx; simp [h0]
    have hxh : x ≠ h := by intro hh; apply hx; simp [hh]
    exact hf x hx0 hxh
  rw [← Finset.sum_subset hsub hzero]
  exact Finset.sum_pair (Ne.symm hne)

lemma auto_pair_zero (h : G) (hne : h ≠ 0) :
    auto (ind ({0, h} : Finset G)) 0 = 2 := by
  unfold auto
  have h1 : ∀ x : G, ind ({0, h} : Finset G) x * ind ({0, h} : Finset G) (x + 0)
      = ind ({0, h} : Finset G) x := by
    intro x
    rw [add_zero]
    unfold ind
    by_cases hx : x ∈ ({0, h} : Finset G) <;> simp [hx]
  simp_rw [h1]
  rw [sum_ind]
  exact Finset.card_pair (Ne.symm hne)

lemma auto_pair_h (h : G) (hne : h ≠ 0) :
    auto (ind ({0, h} : Finset G)) h
      = 1 + ind ({0, h} : Finset G) (h + h) := by
  unfold auto
  have hf : ∀ x : G, x ≠ 0 → x ≠ h →
      ind ({0, h} : Finset G) x * ind ({0, h} : Finset G) (x + h) = 0 := by
    intro x hx0 hxh
    have hx : x ∉ ({0, h} : Finset G) := by simp [hx0, hxh]
    unfold ind
    simp [hx]
  rw [sum_supported_two (fun x => ind ({0, h} : Finset G) x * ind ({0, h} : Finset G) (x + h)) h hne hf]
  have h0 : ind ({0, h} : Finset G) (0 : G) = 1 := by unfold ind; simp
  have hh : ind ({0, h} : Finset G) h = 1 := by unfold ind; simp [hne]
  rw [h0]
  have h0h : (0 : G) + h = h := by abel_nf
  rw [h0h, hh]
  ring

lemma sum_R_shift (A B S : Finset G) (x : G) :
    conv (conv (ind A) (ind B)) (ind S) x
      = ∑ s ∈ S, conv (ind A) (ind B) (x - s) := by
  rw [conv_comm (conv (ind A) (ind B)) (ind S)]
  exact conv_ind_left S (conv (ind A) (ind B)) x

lemma alternate
    (A B C : Finset G) (q : ℕ) (h : G) (hne : h ≠ 0) (hcard : A.card = C.card)
    (hR : ∀ x : G, conv (ind A) (ind B) x = q + ind ({0, h} : Finset G) x)
    (hC : ∀ x : G, conv (ind C) (ind B) x = q + ind ({0, h} : Finset G) x) :
    ∀ x : G, ind A x + ind A (x + h) = ind C x + ind C (x + h) := by
  have hrel : ∀ z : G, ind C z + ind C (z - h) = ind A z + ind A (z - h) := by
    intro z
    have hrot : conv (conv (ind A) (ind B)) (ind C) z
        = conv (conv (ind B) (ind C)) (ind A) z := by
      rw [conv_rotate]
    have e1 : conv (conv (ind A) (ind B)) (ind C) z
        = ∑ c ∈ C, (q + ind ({0, h} : Finset G) (z - c)) := by
      rw [sum_R_shift]
      apply Finset.sum_congr rfl; intro c _
      exact hR (z - c)
    have e2 : conv (conv (ind B) (ind C)) (ind A) z
        = ∑ a ∈ A, (q + ind ({0, h} : Finset G) (z - a)) := by
      rw [conv_comm (conv (ind B) (ind C)) (ind A)]
      rw [conv_ind_left A (conv (ind B) (ind C)) z]
      apply Finset.sum_congr rfl; intro a _
      rw [conv_comm (ind B) (ind C)]
      exact hC (z - a)
    have s1 : (∑ c ∈ C, (q + ind ({0, h} : Finset G) (z - c)))
        = q * C.card + (ind C z + ind C (z - h)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [sum_ind_pair C z h hne]
    have s2 : (∑ a ∈ A, (q + ind ({0, h} : Finset G) (z - a)))
        = q * A.card + (ind A z + ind A (z - h)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [sum_ind_pair A z h hne]
    rw [e1, e2, s1, s2, hcard] at hrot
    exact Nat.add_left_cancel hrot
  intro x
  have hh := hrel (x + h)
  rw [show x + h - h = x by abel_nf] at hh
  omega

lemma alternate_swap
    (A B B' : Finset G) (q : ℕ) (h : G) (hne : h ≠ 0) (hcard : B.card = B'.card)
    (hR : ∀ x : G, conv (ind A) (ind B) x = q + ind ({0, h} : Finset G) x)
    (hB : ∀ x : G, conv (ind A) (ind B') x = q + ind ({0, h} : Finset G) x) :
    ∀ x : G, ind B x + ind B (x + h) = ind B' x + ind B' (x + h) := by
  have hrel : ∀ z : G, ind B' z + ind B' (z - h) = ind B z + ind B (z - h) := by
    intro z
    have hrot : conv (conv (ind B) (ind A)) (ind B') z
        = conv (conv (ind A) (ind B')) (ind B) z := by
      rw [conv_rotate]
    have e1 : conv (conv (ind B) (ind A)) (ind B') z
        = ∑ b' ∈ B', (q + ind ({0, h} : Finset G) (z - b')) := by
      rw [conv_comm (conv (ind B) (ind A)) (ind B')]
      rw [conv_ind_left B' (conv (ind B) (ind A)) z]
      apply Finset.sum_congr rfl; intro b' _
      rw [conv_comm (ind B) (ind A)]
      exact hR (z - b')
    have e2 : conv (conv (ind A) (ind B')) (ind B) z
        = ∑ b ∈ B, (q + ind ({0, h} : Finset G) (z - b)) := by
      rw [conv_comm (conv (ind A) (ind B')) (ind B)]
      rw [conv_ind_left B (conv (ind A) (ind B')) z]
      apply Finset.sum_congr rfl; intro b _
      exact hB (z - b)
    have s1 : (∑ b' ∈ B', (q + ind ({0, h} : Finset G) (z - b')))
        = q * B'.card + (ind B' z + ind B' (z - h)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [sum_ind_pair B' z h hne]
    have s2 : (∑ b ∈ B, (q + ind ({0, h} : Finset G) (z - b)))
        = q * B.card + (ind B z + ind B (z - h)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [sum_ind_pair B z h hne]
    rw [e1, e2, s1, s2, hcard] at hrot
    exact Nat.add_left_cancel hrot
  intro x
  have hh := hrel (x + h)
  rw [show x + h - h = x by abel_nf] at hh
  omega

lemma refl_first (A B : Finset G) (c x : G) :
    conv (ind (A.image (fun a => c - a))) (ind B) x
      = conv (ind B) (fun y => ind A (-y)) (x - c) := by
  rw [conv_comm]
  unfold conv
  apply Finset.sum_congr rfl
  intro y _
  change ind B y * ind (A.image (fun a => c - a)) (x - y)
    = ind B y * ind A (-((x - c) - y))
  rw [ind_refl A c (x - y)]
  have h2 : -((x - c) - y) = c - (x - y) := by abel_nf
  rw [h2]

lemma refl_second (A B : Finset G) (c h x : G) (hA : ∀ a : G, ind A a = ind A (c - a)) :
    conv (ind A) (ind (B.image (fun b => h - c - b))) x
      = conv (ind A) (ind B) (h - x) := by
  unfold conv
  refine Fintype.sum_equiv (Equiv.subLeft c)
    (fun a => ind A a * ind (B.image (fun b => h - c - b)) (x - a))
    (fun a => ind A a * ind B (h - x - a)) ?_
  intro a
  have h1 : ind (B.image (fun b => h - c - b)) (x - a) = ind B (h - c - (x - a)) := ind_refl B (h - c) (x - a)
  have h2 : h - c - (x - a) = h - x - (c - a) := by abel_nf
  rw [Equiv.subLeft_apply, h1, h2, ← hA a]

lemma flip
    (A B : Finset G) (h : G) (q : ℕ) (hne : h ≠ 0)
    (hR : ∀ x : G, conv (ind A) (ind B) x = q + ind ({0, h} : Finset G) x) :
    ∃ d : G, ∀ s : G, conv (ind B) (fun x => ind A (-x)) s
      = q + (if s = d ∨ s = d + h then (1:ℕ) else 0) := by
  have hcardE : ({0, h} : Finset G).card = 2 := Finset.card_pair (Ne.symm hne)
  have hSumR : (∑ x : G, conv (ind A) (ind B) x) = q * Fintype.card G + 2 := by
    calc (∑ x : G, conv (ind A) (ind B) x)
        = ∑ x : G, (q + ind ({0, h} : Finset G) x) := by
          apply Finset.sum_congr rfl; intro x _; exact hR x
      _ = (∑ x : G, q) + ∑ x : G, ind ({0, h} : Finset G) x := Finset.sum_add_distrib
      _ = Fintype.card G * q + 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, sum_ind, hcardE]
      _ = q * Fintype.card G + 2 := by rw [Nat.mul_comm]
  have hcardAB : A.card * B.card = q * Fintype.card G + 2 :=
    (sum_conv_ind A B).symm.trans hSumR
  let D : G → ℕ := fun s => conv (ind B) (fun x => ind A (-x)) s
  have hDsum : (∑ s : G, D s) = q * Fintype.card G + 2 := by
    calc (∑ s : G, D s)
        = (∑ y : G, ind B y) * (∑ z : G, ind A (-z)) := sum_conv (ind B) (fun x => ind A (-x))
      _ = B.card * A.card := by rw [sum_ind, sum_ind_neg]
      _ = A.card * B.card := by rw [Nat.mul_comm]
      _ = q * Fintype.card G + 2 := hcardAB
  have hCR : ∀ t : G, (∑ x : G, conv (ind A) (ind B) x * conv (ind A) (ind B) (x + t))
      = q*q*Fintype.card G + 4*q + auto (ind ({0, h} : Finset G)) t := by
    intro t
    have hterm : ∀ x : G, conv (ind A) (ind B) x * conv (ind A) (ind B) (x + t)
        = q*q + q * ind ({0, h} : Finset G) x + q * ind ({0, h} : Finset G) (x + t)
          + ind ({0, h} : Finset G) x * ind ({0, h} : Finset G) (x + t) := by
      intro x; rw [hR x, hR (x + t)]; ring
    simp_rw [hterm]
    simp_rw [Finset.sum_add_distrib]
    have h1 : (∑ x : G, q*q) = q*q*Fintype.card G := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
    have h2 : (∑ x : G, q * ind ({0, h} : Finset G) x) = 2*q := by
      rw [← Finset.mul_sum, sum_ind, hcardE]; ring
    have h3 : (∑ x : G, q * ind ({0, h} : Finset G) (x + t)) = 2*q := by
      rw [← Finset.mul_sum]
      have ht : (∑ x : G, ind ({0, h} : Finset G) (x + t)) = ({0, h} : Finset G).card := by
        refine (Fintype.sum_equiv (Equiv.subRight (-t))
          (fun x => ind ({0, h} : Finset G) (x + t))
          (fun y => ind ({0, h} : Finset G) y) ?_).trans (sum_ind ({0, h} : Finset G))
        intro x
        have hx : (Equiv.subRight (-t)) x = x + t := by rw [Equiv.subRight_apply]; abel_nf
        rw [hx]
      rw [ht, hcardE]; ring
    have h4 : (∑ x : G, ind ({0, h} : Finset G) x * ind ({0, h} : Finset G) (x + t))
        = auto (ind ({0, h} : Finset G)) t := rfl
    rw [h1, h2, h3, h4]; ring
  have hCR0 : (∑ x : G, conv (ind A) (ind B) x * conv (ind A) (ind B) (x + 0))
      = q*q*Fintype.card G + 4*q + 2 := by
    rw [hCR 0, auto_pair_zero h hne]
  have hCRh : (∑ x : G, conv (ind A) (ind B) x * conv (ind A) (ind B) (x + h))
      = q*q*Fintype.card G + 4*q + (1 + ind ({0, h} : Finset G) (h + h)) := by
    rw [hCR h, auto_pair_h h hne]
  have hCD0 : (∑ s : G, D s * D s) = q*q*Fintype.card G + 4*q + 2 := by
    have hc : (∑ s : G, D s * D (s + 0))
        = ∑ u : G, auto (ind B) u * auto (fun x => ind A (-x)) (0 - u) := by
      have := conv_conv_auto (ind B) (fun x => ind A (-x)) 0
      simpa [D] using this
    have hc' : (∑ s : G, D s * D s)
        = ∑ u : G, auto (ind B) u * auto (fun x => ind A (-x)) (0 - u) := by
      simpa using hc
    have heq : (∑ u : G, auto (ind B) u * auto (fun x => ind A (-x)) (0 - u))
        = ∑ u : G, auto (ind A) u * auto (ind B) (0 - u) := by
      apply Finset.sum_congr rfl; intro u _
      rw [auto_neg_ind A (0 - u)]
      have hu : (0 : G) - u = -u := by abel_nf
      rw [hu, auto_neg (ind A) u, auto_neg (ind B) u, mul_comm]
    have hRsum : (∑ x : G, conv (ind A) (ind B) x * conv (ind A) (ind B) (x + 0))
        = ∑ u : G, auto (ind A) u * auto (ind B) (0 - u) := conv_conv_auto (ind A) (ind B) 0
    calc (∑ s : G, D s * D s)
        = ∑ u : G, auto (ind A) u * auto (ind B) (0 - u) := by rw [hc', heq]
      _ = q*q*Fintype.card G + 4*q + 2 := by rw [← hRsum, hCR0]
  have hCDh : (∑ s : G, D s * D (s + h))
      = q*q*Fintype.card G + 4*q + (1 + ind ({0, h} : Finset G) (h + h)) := by
    have hc : (∑ s : G, D s * D (s + h))
        = ∑ u : G, auto (ind B) u * auto (fun x => ind A (-x)) (h - u) := by
      have := conv_conv_auto (ind B) (fun x => ind A (-x)) h
      simpa [D] using this
    have heq : (∑ u : G, auto (ind B) u * auto (fun x => ind A (-x)) (h - u))
        = ∑ u : G, auto (ind A) u * auto (ind B) (h - u) := by
      refine Fintype.sum_equiv (Equiv.subLeft h)
        (fun u => auto (ind B) u * auto (fun x => ind A (-x)) (h - u))
        (fun v => auto (ind A) v * auto (ind B) (h - v)) ?_
      intro u
      rw [Equiv.subLeft_apply, auto_neg_ind A (h - u)]
      have hh : h - (h - u) = u := by abel_nf
      rw [hh, mul_comm]
    have hRsum : (∑ x : G, conv (ind A) (ind B) x * conv (ind A) (ind B) (x + h))
        = ∑ u : G, auto (ind A) u * auto (ind B) (h - u) := conv_conv_auto (ind A) (ind B) h
    calc (∑ s : G, D s * D (s + h))
        = ∑ u : G, auto (ind A) u * auto (ind B) (h - u) := by rw [hc, heq]
      _ = q*q*Fintype.card G + 4*q + (1 + ind ({0, h} : Finset G) (h + h)) := by rw [← hRsum, hCRh]
  let g : G → ℤ := fun s => (D s : ℤ) - q
  have hgsum : (∑ s : G, g s) = 2 := by
    unfold g
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ s : G, (D s : ℤ)) = ((q * Fintype.card G + 2 : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, hDsum]
    have h2 : (∑ s : G, (q : ℤ)) = (Fintype.card G : ℤ) * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, h2]
    push_cast
    ring
  have hgsq : (∑ s : G, g s * g s) = 2 := by
    unfold g
    have hterm : ∀ s : G, ((D s : ℤ) - q) * ((D s : ℤ) - q)
        = (D s : ℤ) * (D s : ℤ) - 2 * (q : ℤ) * (D s : ℤ) + (q : ℤ) * (q : ℤ) := by
      intro s; ring
    simp_rw [hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ s : G, (D s : ℤ) * (D s : ℤ)) = ((q*q*Fintype.card G + 4*q + 2 : ℕ) : ℤ) := by
      simp_rw [← Nat.cast_mul]
      rw [← Nat.cast_sum, hCD0]
    have h2 : (∑ s : G, 2 * (q : ℤ) * (D s : ℤ))
        = 2 * (q : ℤ) * ((q * Fintype.card G + 2 : ℕ) : ℤ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Nat.cast_sum, hDsum]
    have h3 : (∑ s : G, (q : ℤ) * (q : ℤ)) = (q : ℤ) * (q : ℤ) * (Fintype.card G : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [h1, h2, h3]
    push_cast
    ring
  have hgalt : (∑ s : G, g s * g (s + h))
      = 1 + (ind ({0, h} : Finset G) (h + h) : ℤ) := by
    unfold g
    have hterm : ∀ s : G, ((D s : ℤ) - q) * ((D (s + h) : ℤ) - q)
        = (D s : ℤ) * (D (s + h) : ℤ) - q * (D (s + h) : ℤ) - q * (D s : ℤ)
          + (q : ℤ) * (q : ℤ) := by
      intro s; ring
    simp_rw [hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ s : G, (D s : ℤ) * (D (s + h) : ℤ))
        = ((q*q*Fintype.card G + 4*q + (1 + ind ({0, h} : Finset G) (h + h)) : ℕ) : ℤ) := by
      simp_rw [← Nat.cast_mul]
      rw [← Nat.cast_sum, hCDh]
    have h2 : (∑ s : G, (q : ℤ) * (D (s + h) : ℤ))
        = (q : ℤ) * ((q * Fintype.card G + 2 : ℕ) : ℤ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Nat.cast_sum]
      have hshift : (∑ s : G, D (s + h)) = ∑ s : G, D s := by
        refine Fintype.sum_equiv (Equiv.subRight (-h)) (fun s => D (s + h)) (fun t => D t) ?_
        intro s
        have hs : (Equiv.subRight (-h)) s = s + h := by rw [Equiv.subRight_apply]; abel_nf
        rw [hs]
      rw [hshift, hDsum]
    have h3 : (∑ s : G, (q : ℤ) * (D s : ℤ))
        = (q : ℤ) * ((q * Fintype.card G + 2 : ℕ) : ℤ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Nat.cast_sum, hDsum]
    have h4 : (∑ s : G, (q : ℤ) * (q : ℤ))
        = (q : ℤ) * (q : ℤ) * (Fintype.card G : ℤ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [h1, h2, h3, h4]
    push_cast
    ring
  have hnonneg : ∀ s : G, 0 ≤ g s * (g s - 1) := by
    intro s
    by_cases hle : g s ≤ 0
    · have h1 : g s - 1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos hle h1
    · have h1 : 1 ≤ g s := by omega
      have h2 : 0 ≤ g s - 1 := by omega
      exact mul_nonneg (by omega) h2
  have hsum0 : (∑ s : G, g s * (g s - 1)) = 0 := by
    have hterm : ∀ s : G, g s * (g s - 1) = g s * g s - g s := by intro s; ring
    simp_rw [hterm, Finset.sum_sub_distrib, hgsq, hgsum]
    norm_num
  have hterm0 : ∀ s : G, g s * (g s - 1) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun s _ => hnonneg s)).mp hsum0
    exact fun s => h s (Finset.mem_univ s)
  have hg01 : ∀ s : G, g s = 0 ∨ g s = 1 := by
    intro s
    rcases mul_eq_zero.mp (hterm0 s) with h | h
    · exact Or.inl h
    · right; omega
  let P : Finset G := Finset.univ.filter (fun s => g s = 1)
  have hPind : ∀ s : G, g s = (ind P s : ℤ) := by
    intro s
    rcases hg01 s with h | h
    · have hs : s ∉ P := by simp [P, h]
      rw [h]; unfold ind; simp [hs]
    · have hs : s ∈ P := by simp [P, h]
      rw [h]; unfold ind; simp [hs]
  have hPcard : P.card = 2 := by
    have h1 : (∑ s : G, g s) = ((∑ s : G, ind P s : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro s _; exact hPind s
    rw [hgsum, sum_ind] at h1
    omega
  have hpos : (0 : ℤ) < ∑ s : G, g s * g (s + h) := by
    rw [hgalt]
    have hnn : (0 : ℤ) ≤ (ind ({0, h} : Finset G) (h + h) : ℤ) := by positivity
    omega
  obtain ⟨d, hd⟩ : ∃ d : G, 0 < g d * g (d + h) := by
    by_contra hcon
    push_neg at hcon
    have hle : (∑ s : G, g s * g (s + h)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro s _
      exact hcon s
    omega
  have hgd : g d = 1 := by
    rcases hg01 d with h | h
    · rw [h] at hd; simp at hd
    · exact h
  have hgdh : g (d + h) = 1 := by
    rcases hg01 (d + h) with h | h
    · rw [h] at hd; rw [hgd] at hd; simp at hd
    · exact h
  have hP_eq : P = {d, d + h} := by
    have hsub : ({d, d + h} : Finset G) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [P, hgd]
      · simp [P, hgdh]
    have hcard2 : ({d, d + h} : Finset G).card = 2 := by
      have hdh : d ≠ d + h := by
        intro hh
        apply hne
        have h1 : d + h = d := hh.symm
        have h2 : d + h = d + 0 := by simpa using h1
        exact add_left_cancel h2
      exact Finset.card_pair hdh
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hPcard])).symm
  refine ⟨d, fun s => ?_⟩
  have hgs : g s = (if s = d ∨ s = d + h then (1:ℤ) else 0) := by
    have hmem : s ∈ P ↔ s = d ∨ s = d + h := by rw [hP_eq]; simp
    rw [hPind s]
    unfold ind
    by_cases hc : s = d ∨ s = d + h
    · have hmem' : s ∈ P := hmem.mpr hc
      simp [hmem', hc]
    · have hmem' : s ∉ P := fun hh => hc (hmem.mp hh)
      simp [hmem', hc]
  have hcast : (D s : ℤ) = (q : ℤ) + (if s = d ∨ s = d + h then (1:ℤ) else 0) := by
    unfold g at hgs
    omega
  by_cases hc : s = d ∨ s = d + h
  · rw [if_pos hc] at hcast ⊢
    exact_mod_cast hcast
  · rw [if_neg hc] at hcast ⊢
    simp only [Nat.add_zero]
    have h1 : (D s : ℤ) = (q : ℤ) := by simpa using hcast
    exact_mod_cast h1

end HpzC

open HpzC

theorem Conjectures.Goldbach.Hpz74aCenters : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A B : Finset G) (h : G) (q : ℕ),
      h ≠ 0 →
      let R := fun (S : Finset G) (x : G) => ((S ×ˢ B).filter fun z => z.1 + z.2 = x).card
      (∀ x, R A x = q + if x = 0 ∨ x = h then 1 else 0) →
      let thin := fun S : Finset G => ∀ x : G, ∃ k : ℕ, x + k • (h+h) ∉ S
      (Odd (addOrderOf h) ∨ (thin A ∧ thin B)) →
      ∃ c : G, A.image (fun x => c-x) = A ∧ B.image (fun x => h-c-x) = B) := by
  classical
  intro G _ _ A B h q hne R hR thin hcond
  dsimp only [R] at hR
  dsimp only [thin] at hcond
  have hEif : ∀ x : G, (if x = 0 ∨ x = h then (1:ℕ) else 0) = ind ({0, h} : Finset G) x := by
    intro x; rw [ind_pair_eq]
  have hconv : ∀ x : G, conv (ind A) (ind B) x = q + ind ({0, h} : Finset G) x := by
    intro x
    rw [← R_eq_conv A B x, hR x, hEif x]
  obtain ⟨d, hD⟩ := flip A B h q hne hconv
  let c : G := -d
  let C : Finset G := A.image (fun a => c - a)
  have hC : ∀ x : G, conv (ind C) (ind B) x = q + ind ({0, h} : Finset G) x := by
    intro x
    have h1 : conv (ind C) (ind B) x = conv (ind B) (fun y => ind A (-y)) (x - c) :=
      refl_first A B c x
    rw [h1]
    have hxc : x - c = x + d := by rw [show c = -d from rfl]; abel_nf
    rw [hxc, hD (x + d)]
    congr 1
    have hx0 : (x + d = d) ↔ (x = 0) := by
      constructor
      · intro hh
        have h2 : x + d = 0 + d := by rwa [zero_add]
        exact add_right_cancel h2
      · intro hh; rw [hh]; abel_nf
    have hxh : (x + d = d + h) ↔ (x = h) := by
      constructor
      · intro hh
        have h2 : x + d = h + d := by rw [add_comm h d]; exact hh
        exact add_right_cancel h2
      · intro hh; rw [hh]; abel_nf
    rw [hx0, hxh, ind_pair_eq h x]
  have hCcard : A.card = C.card := by
    unfold C
    exact (Finset.card_image_of_injective A (refl_injective c)).symm
  have halt := alternate A B C q h hne hCcard hconv hC
  let g : G → ℤ := fun x => (ind A x : ℤ) - (ind C x : ℤ)
  have hgalt : ∀ x : G, g x + g (x + h) = 0 := by
    intro x
    have hh := halt x
    have hh' : (ind A x : ℤ) + (ind A (x + h) : ℤ) = (ind C x : ℤ) + (ind C (x + h) : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hh
      simpa using this
    unfold g
    omega
  have hgval : ∀ z : G, g z = -1 ∨ g z = 0 ∨ g z = 1 := by
    intro z
    unfold g
    rcases ind_zero_one A z with h1|h1 <;> rcases ind_zero_one C z with h2|h2
    · right; left; rw [h1,h2]; norm_num
    · left; rw [h1,h2]; norm_num
    · right; right; rw [h1,h2]; norm_num
    · right; left; rw [h1,h2]; norm_num
  have hg_one : ∀ z : G, g z = 1 → ind A z = 1 ∧ ind C z = 0 := by
    intro z hz
    unfold g at hz
    rcases ind_zero_one A z with h1|h1 <;> rcases ind_zero_one C z with h2|h2 <;> rw [h1,h2] at hz
    · norm_num at hz
    · norm_num at hz
    · exact ⟨h1, h2⟩
    · norm_num at hz
  have hg_neg : ∀ z : G, g z = -1 → ind A z = 0 ∧ ind C z = 1 := by
    intro z hz
    unfold g at hz
    rcases ind_zero_one A z with h1|h1 <;> rcases ind_zero_one C z with h2|h2 <;> rw [h1,h2] at hz
    · norm_num at hz
    · exact ⟨h1, h2⟩
    · norm_num at hz
    · norm_num at hz
  have hgzero : ∀ x : G, g x = 0 := by
    intro x
    by_contra hgx
    rcases hcond with hodd | hthin
    · have hiterh : ∀ k : ℕ, g (x + k • h) = (-1:ℤ) ^ k * g x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : x + (k + 1) • h = (x + k • h) + h := by rw [succ_nsmul]; abel_nf
          have hstep2 : g ((x + k • h) + h) = - g (x + k • h) := by
            have := hgalt (x + k • h); linarith
          rw [hstep, hstep2, ih, pow_succ]; ring
      have h1 := hiterh (addOrderOf h)
      rw [addOrderOf_nsmul_eq_zero, add_zero, hodd.neg_one_pow] at h1
      apply hgx
      linarith
    · rcases hthin with ⟨hthinA, hthinB⟩
      have h2h : ∀ z : G, g (z + (h + h)) = g z := by
        intro z
        have h1 := hgalt z
        have h2 := hgalt (z + h)
        have hzz : (z + h) + h = z + (h + h) := by abel_nf
        rw [hzz] at h2
        linarith
      have hiter : ∀ k : ℕ, g (x + k • (h + h)) = g x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : x + (k + 1) • (h + h) = (x + k • (h + h)) + (h + h) := by rw [succ_nsmul]; abel_nf
          rw [hstep, h2h, ih]
      rcases hgval x with hx1 | hx2 | hx3
      · have hfullC : ∀ k : ℕ, x + k • (h + h) ∈ C := by
          intro k
          have hk : g (x + k • (h + h)) = -1 := by rw [hiter k, hx1]
          exact (ind_eq_one_iff C _).mp (hg_neg _ hk).2
        have hfullA : ∀ k : ℕ, (c - x) - k • (h + h) ∈ A := by
          intro k
          have h1 : ind C (x + k • (h + h)) = 1 := (ind_eq_one_iff C _).mpr (hfullC k)
          have h2 : ind A (c - (x + k • (h + h))) = 1 := by
            rw [← ind_refl A c (x + k • (h + h))]; exact h1
          have hmem := (ind_eq_one_iff A _).mp h2
          have heq : c - (x + k • (h + h)) = (c - x) - k • (h + h) := by abel_nf
          rwa [heq] at hmem
        obtain ⟨m, hm⟩ := hthinA (c - x)
        have hfull' : ∀ k : ℕ, (c - x) + k • (h + h) ∈ A := by
          intro k
          obtain ⟨j, hj⟩ := exists_nsmul_neg (h + h) k
          have : (c - x) + k • (h + h) = (c - x) - j • (h + h) := by rw [hj]; abel_nf
          rw [this]
          exact hfullA j
        exact hm (hfull' m)
      · exact hgx hx2
      · have hfull : ∀ k : ℕ, x + k • (h + h) ∈ A := by
          intro k
          have hk : g (x + k • (h + h)) = 1 := by rw [hiter k, hx3]
          exact (ind_eq_one_iff A _).mp (hg_one _ hk).1
        obtain ⟨m, hm⟩ := hthinA x
        exact hm (hfull m)
  have hAC : A = C := by
    apply eq_of_ind_eq
    intro z
    have hz := hgzero z
    unfold g at hz
    rcases ind_zero_one A z with h1|h1 <;> rcases ind_zero_one C z with h2|h2 <;> rw [h1,h2] at hz ⊢ <;> omega
  have hAimg : A.image (fun a => c - a) = A := by
    have hCeq : C = A.image (fun a => c - a) := rfl
    rw [← hCeq]
    exact hAC.symm
  have hApoint : ∀ a : G, ind A a = ind A (c - a) := by
    intro a
    have h := ind_refl A c a
    rw [hAimg] at h
    exact h
  let B' : Finset G := B.image (fun b => h - c - b)
  have hB'R : ∀ x : G, conv (ind A) (ind B') x = q + ind ({0, h} : Finset G) x := by
    intro x
    change conv (ind A) (ind (B.image (fun b => h - c - b))) x = q + ind ({0, h} : Finset G) x
    have h1 := refl_second A B c h x hApoint
    rw [h1, hconv (h - x)]
    congr 1
    exact ind_pair_hsub h x
  have hB'card : B.card = B'.card := by
    unfold B'
    exact (Finset.card_image_of_injective B (refl_injective (h - c))).symm
  let w : G → ℤ := fun x => (ind B x : ℤ) - (ind B' x : ℤ)
  have hwalt : ∀ x : G, w x + w (x + h) = 0 := by
    intro x
    have hh := alternate_swap A B B' q h hne hB'card hconv hB'R x
    have hh' : (ind B x : ℤ) + (ind B (x + h) : ℤ) = (ind B' x : ℤ) + (ind B' (x + h) : ℤ) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) hh
      simpa using this
    unfold w
    omega
  have hwval : ∀ z : G, w z = -1 ∨ w z = 0 ∨ w z = 1 := by
    intro z
    unfold w
    rcases ind_zero_one B z with h1|h1 <;> rcases ind_zero_one B' z with h2|h2
    · right; left; rw [h1,h2]; norm_num
    · left; rw [h1,h2]; norm_num
    · right; right; rw [h1,h2]; norm_num
    · right; left; rw [h1,h2]; norm_num
  have hw_one : ∀ z : G, w z = 1 → ind B z = 1 ∧ ind B' z = 0 := by
    intro z hz
    unfold w at hz
    rcases ind_zero_one B z with h1|h1 <;> rcases ind_zero_one B' z with h2|h2 <;> rw [h1,h2] at hz
    · norm_num at hz
    · norm_num at hz
    · exact ⟨h1, h2⟩
    · norm_num at hz
  have hw_neg : ∀ z : G, w z = -1 → ind B z = 0 ∧ ind B' z = 1 := by
    intro z hz
    unfold w at hz
    rcases ind_zero_one B z with h1|h1 <;> rcases ind_zero_one B' z with h2|h2 <;> rw [h1,h2] at hz
    · norm_num at hz
    · exact ⟨h1, h2⟩
    · norm_num at hz
    · norm_num at hz
  have hwzero : ∀ x : G, w x = 0 := by
    intro x
    by_contra hwx
    rcases hcond with hodd | hthin
    · have hiterh : ∀ k : ℕ, w (x + k • h) = (-1:ℤ) ^ k * w x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : x + (k + 1) • h = (x + k • h) + h := by rw [succ_nsmul]; abel_nf
          have hstep2 : w ((x + k • h) + h) = - w (x + k • h) := by
            have := hwalt (x + k • h); linarith
          rw [hstep, hstep2, ih, pow_succ]; ring
      have h1 := hiterh (addOrderOf h)
      rw [addOrderOf_nsmul_eq_zero, add_zero, hodd.neg_one_pow] at h1
      apply hwx
      linarith
    · rcases hthin with ⟨hthinA, hthinB⟩
      have h2h : ∀ z : G, w (z + (h + h)) = w z := by
        intro z
        have h1 := hwalt z
        have h2 := hwalt (z + h)
        have hzz : (z + h) + h = z + (h + h) := by abel_nf
        rw [hzz] at h2
        linarith
      have hiter : ∀ k : ℕ, w (x + k • (h + h)) = w x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : x + (k + 1) • (h + h) = (x + k • (h + h)) + (h + h) := by rw [succ_nsmul]; abel_nf
          rw [hstep, h2h, ih]
      rcases hwval x with hx1 | hx2 | hx3
      · have hfullB' : ∀ k : ℕ, x + k • (h + h) ∈ B' := by
          intro k
          have hk : w (x + k • (h + h)) = -1 := by rw [hiter k, hx1]
          exact (ind_eq_one_iff B' _).mp (hw_neg _ hk).2
        have hfullB : ∀ k : ℕ, (h - c - x) - k • (h + h) ∈ B := by
          intro k
          have h1 : ind B' (x + k • (h + h)) = 1 := (ind_eq_one_iff B' _).mpr (hfullB' k)
          have h2 : ind B (h - c - (x + k • (h + h))) = 1 := by
            rw [← ind_refl B (h - c) (x + k • (h + h))]; exact h1
          have hmem := (ind_eq_one_iff B _).mp h2
          have heq : h - c - (x + k • (h + h)) = (h - c - x) - k • (h + h) := by abel_nf
          rwa [heq] at hmem
        obtain ⟨m, hm⟩ := hthinB (h - c - x)
        have hfull' : ∀ k : ℕ, (h - c - x) + k • (h + h) ∈ B := by
          intro k
          obtain ⟨j, hj⟩ := exists_nsmul_neg (h + h) k
          have : (h - c - x) + k • (h + h) = (h - c - x) - j • (h + h) := by rw [hj]; abel_nf
          rw [this]
          exact hfullB j
        exact hm (hfull' m)
      · exact hwx hx2
      · have hfullB : ∀ k : ℕ, x + k • (h + h) ∈ B := by
          intro k
          have hk : w (x + k • (h + h)) = 1 := by rw [hiter k, hx3]
          exact (ind_eq_one_iff B _).mp (hw_one _ hk).1
        obtain ⟨m, hm⟩ := hthinB x
        exact hm (hfullB m)
  have hBB' : B = B' := by
    apply eq_of_ind_eq
    intro z
    have hz := hwzero z
    unfold w at hz
    rcases ind_zero_one B z with h1|h1 <;> rcases ind_zero_one B' z with h2|h2 <;> rw [h1,h2] at hz ⊢ <;> omega
  refine ⟨c, hAimg, ?_⟩
  change B' = B
  exact hBB'.symm
