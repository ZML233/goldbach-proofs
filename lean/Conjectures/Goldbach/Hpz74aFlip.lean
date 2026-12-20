import Mathlib

open Finset

namespace HpzFlipAux

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma fiber_sum (S : Finset (G × G)) (a : G × G → G) :
    ∑ x : G, (S.filter (fun z => a z = x)).card = S.card := by
  have h : ∀ x : G, (S.filter (fun z => a z = x)).card = ∑ z ∈ S, (if a z = x then 1 else 0) := by
    intro x
    rw [Finset.card_filter]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq]
  rw [Finset.card_eq_sum_ones]

lemma pair_card (S : Finset (G × G)) (a b : G × G → G) :
    ∑ x : G, (S.filter (fun z => a z = x)).card * (S.filter (fun w => b w = x)).card
      = ((S ×ˢ S).filter (fun p : (G × G) × (G × G) => a p.1 = b p.2)).card := by
  have hinner : ∀ (u v : G),
      ∑ x : G, (if u = x then (1 : ℕ) else 0) * (if v = x then 1 else 0) = if u = v then 1 else 0 := by
    intro u v
    have h1 : ∀ x : G,
        (if u = x then (1 : ℕ) else 0) * (if v = x then 1 else 0)
          = if u = x then (if v = u then 1 else 0) else 0 := by
      intro x
      by_cases h : u = x
      · subst h
        by_cases hv : v = u <;> simp [hv]
      · simp [h]
    simp_rw [h1]
    rw [Fintype.sum_ite_eq]
    by_cases h : u = v
    · subst h
      simp
    · have h' : v ≠ u := fun e => h e.symm
      simp [h, h']
  rw [show ((S ×ˢ S).filter (fun p : (G × G) × (G × G) => a p.1 = b p.2)).card
        = ∑ p ∈ S ×ˢ S, (if a p.1 = b p.2 then 1 else 0) by rw [Finset.card_filter]]
  rw [Finset.sum_product]
  simp_rw [Finset.card_filter, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ => hinner (a z) (b w))

lemma card_swap (A B : Finset G) (t : G) :
    (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter
        (fun p : (G × G) × (G × G) => p.1.2 - p.1.1 = (p.2.2 - p.2.1) + t)).card
      = (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter
        (fun p : (G × G) × (G × G) => p.1.1 + p.1.2 = (p.2.1 + p.2.2) - t)).card := by
  have key : ∀ (a b c d : G), b - a = (d - c) + t → a + d = (c + b) - t := by
    intro a b c d h
    have h2 : t = b - a - (d - c) := by rw [h]; abel
    rw [h2]; abel
  have key2 : ∀ (a b c d : G), a + b = (c + d) - t → d - a = (b - c) + t := by
    intro a b c d h
    have h1 : a + b + t = c + d := by rw [h]; abel
    have h2 : t = (c + d) - a - b := by rw [← h1]; abel
    rw [h2]; abel
  refine Finset.card_nbij' (fun p : (G × G) × (G × G) => ((p.1.1, p.2.2), (p.2.1, p.1.2)))
    (fun p : (G × G) × (G × G) => ((p.1.1, p.2.2), (p.2.1, p.1.2))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [SetLike.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, hx⟩ := hp
    refine ⟨⟨⟨ha1, hb2⟩, ⟨ha2, hb1⟩⟩, ?_⟩
    exact key p.1.1 p.1.2 p.2.1 p.2.2 hx
  · intro p hp
    simp only [SetLike.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, hx⟩ := hp
    refine ⟨⟨⟨ha1, hb2⟩, ⟨ha2, hb1⟩⟩, ?_⟩
    exact key2 p.1.1 p.1.2 p.2.1 p.2.2 hx
  · intro p hp
    simp
  · intro p hp
    simp

lemma card_neg_flip (A B : Finset G) (x : G) :
    ((A.image (fun a => -a) ×ˢ B).filter (fun z : G × G => z.1 + z.2 = x)).card
      = ((A ×ˢ B).filter (fun z : G × G => z.2 - z.1 = x)).card := by
  refine Finset.card_nbij' (fun p : G × G => (-p.1, p.2)) (fun p : G × G => (-p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [SetLike.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    obtain ⟨⟨⟨a, ha, hpa⟩, hb⟩, hx⟩ := hp
    rw [← hpa] at hx ⊢
    refine ⟨⟨?_, hb⟩, ?_⟩
    · simpa using ha
    · rw [← hx]; abel
  · intro p hp
    simp only [SetLike.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    obtain ⟨⟨ha, hb⟩, hx⟩ := hp
    refine ⟨⟨⟨p.1, ha, rfl⟩, hb⟩, ?_⟩
    show -p.1 + p.2 = x
    rw [← hx]; abel
  · intro p hp
    simp
  · intro p hp
    simp

end HpzFlipAux

theorem Conjectures.Goldbach.Hpz74aFlip : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A B : Finset G) (h : G) (q : ℕ),
      h ≠ 0 →
      let R := fun (S : Finset G) (x : G) => ((S ×ˢ B).filter fun z => z.1 + z.2 = x).card
      (∀ x, R A x = q + if x = 0 ∨ x = h then 1 else 0) →
      ∃ c : G, ∀ x, R (A.image (fun a => -a)) x =
        q + if x = c ∨ x = c+h then 1 else 0) := by
  classical
  intro G _ _ A B h q
  dsimp only
  intro hh hR
  let S : Finset (G × G) := A ×ˢ B
  let φ : G × G → G := fun z => z.1 + z.2
  let ψ : G × G → G := fun z => z.2 - z.1
  let f : G → ℕ := fun x => (S.filter (fun z => φ z = x)).card
  let g : G → ℕ := fun x => (S.filter (fun z => ψ z = x)).card
  let e : G → ℤ := fun x => if x = 0 ∨ x = h then 1 else 0
  let d : G → ℤ := fun x => (g x : ℤ) - (q : ℤ)
  have hf : ∀ x : G, f x = q + (if x = 0 ∨ x = h then (1 : ℕ) else 0) := fun x => hR x
  have hg : ∀ x : G,
      ((A.image (fun a => -a) ×ˢ B).filter (fun z : G × G => z.1 + z.2 = x)).card = g x :=
    fun x => HpzFlipAux.card_neg_flip A B x
  have hsum_f : ∑ x : G, f x = q * Fintype.card G + 2 := by
    have hdecomp : ∀ x : G,
        (if x = 0 ∨ x = h then (1 : ℕ) else 0)
          = (if x = 0 then 1 else 0) + (if x = h then 1 else 0) := by
      intro x
      by_cases h0 : x = 0
      · by_cases h1 : x = h
        · exact absurd (h0.symm.trans h1) (Ne.symm hh)
        · rw [h0] at h1 ⊢
          simp [h1]
      · by_cases h1 : x = h
        · rw [h1] at h0 ⊢
          simp [h0]
        · simp [h0, h1]
    have h1 : ∑ x : G, f x
        = ∑ x : G, (q + (if x = 0 then (1 : ℕ) else 0) + (if x = h then (1 : ℕ) else 0)) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hf x, hdecomp x]
      ring
    have hsum_const : ∑ x : G, q = Fintype.card G * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_const]
    simp only [Fintype.sum_ite_eq']
    ring
  have hsum_g : ∑ x : G, g x = q * Fintype.card G + 2 := by
    rw [show ∑ x : G, g x = S.card from HpzFlipAux.fiber_sum S ψ,
      ← show ∑ x : G, f x = S.card from HpzFlipAux.fiber_sum S φ]
    exact hsum_f
  have he_sum : ∑ x : G, e x = 2 := by
    have hdecomp : ∀ x : G,
        e x = (if x = 0 then (1 : ℤ) else 0) + (if x = h then (1 : ℤ) else 0) := by
      intro x
      by_cases h0 : x = 0
      · by_cases h1 : x = h
        · exact absurd (h0.symm.trans h1) (Ne.symm hh)
        · rw [h0] at h1 ⊢
          simp [e, h1]
      · by_cases h1 : x = h
        · rw [h1] at h0 ⊢
          simp [e, h0]
        · simp [e, h0, h1]
    have h1 : ∑ x : G, e x
        = ∑ x : G, ((if x = 0 then (1 : ℤ) else 0) + (if x = h then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hdecomp x]
    rw [h1, Finset.sum_add_distrib]
    simp only [Fintype.sum_ite_eq']
    norm_num
  have hfe : ∀ x : G, (f x : ℤ) = (q : ℤ) + e x := by
    intro x
    rw [hf x]
    by_cases hx : x = 0 ∨ x = h <;> simp [e, hx]
  have hsq_e : ∑ x : G, (e x) ^ 2 = 2 := by
    have h : ∑ x : G, (e x) ^ 2 = ∑ x : G, e x := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x = 0 ∨ x = h <;> simp [e, hx]
    rw [h, he_sum]
  have hsq_f : ∑ x : G, (f x : ℤ) ^ 2
      = (q : ℤ) ^ 2 * (Fintype.card G : ℤ) + 2 * (2 * (q : ℤ) + 1) := by
    have hterm : ∀ x : G, (f x : ℤ) ^ 2 = (q : ℤ) ^ 2 + 2 * (q : ℤ) * e x + (e x) ^ 2 := by
      intro x
      rw [hfe x]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, he_sum, hsq_e]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hgf_nat : ∑ x : G, (g x) ^ 2 = ∑ x : G, (f x) ^ 2 := by
    have h1 : ∑ x : G, (g x) ^ 2
        = ((S ×ˢ S).filter (fun p : (G × G) × (G × G) => ψ p.1 = ψ p.2)).card := by
      have hp := HpzFlipAux.pair_card S ψ ψ
      simp only [g, sq]
      exact hp
    have h2 : ∑ x : G, (f x) ^ 2
        = ((S ×ˢ S).filter (fun p : (G × G) × (G × G) => φ p.1 = φ p.2)).card := by
      have hp := HpzFlipAux.pair_card S φ φ
      simp only [f, sq]
      exact hp
    have hcard_eq : ((S ×ˢ S).filter (fun p : (G × G) × (G × G) => ψ p.1 = ψ p.2)).card
        = ((S ×ˢ S).filter (fun p : (G × G) × (G × G) => φ p.1 = φ p.2)).card := by
      have hc := HpzFlipAux.card_swap A B 0
      simpa [S, ψ, φ] using hc
    rw [h1, h2, hcard_eq]
  have hsq_g : ∑ x : G, (g x : ℤ) ^ 2
      = (q : ℤ) ^ 2 * (Fintype.card G : ℤ) + 2 * (2 * (q : ℤ) + 1) := by
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hgf_nat
    have hgf : ∑ x : G, (g x : ℤ) ^ 2 = ∑ x : G, (f x : ℤ) ^ 2 := by
      simpa [Nat.cast_sum, Nat.cast_pow] using hcast
    rw [hgf, hsq_f]
  have hsum_gZ : ∑ x : G, (g x : ℤ) = (q : ℤ) * (Fintype.card G : ℤ) + 2 := by
    rw [← Nat.cast_sum, hsum_g]
    push_cast
    ring
  have hd_sum : ∑ x : G, d x = 2 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_gZ]
    ring
  have hd_sq : ∑ x : G, (d x) ^ 2 = 2 := by
    have hterm : ∀ x : G, (d x) ^ 2 = (g x : ℤ) ^ 2 - 2 * (q : ℤ) * (g x : ℤ) + (q : ℤ) ^ 2 := by
      intro x
      simp only [d]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_gZ, hsq_g]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hd01 : ∀ x : G, d x = 0 ∨ d x = 1 := by
    have hnn : ∀ a : ℤ, 0 ≤ a * (a - 1) := by
      intro a
      by_cases h : a ≤ 0
      · nlinarith
      · have h1 : 1 ≤ a := by omega
        nlinarith
    have hz : ∑ x : G, d x * (d x - 1) = 0 := by
      have hsplit : ∑ x : G, d x * (d x - 1) = ∑ x : G, (d x) ^ 2 - ∑ x : G, d x := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring
      rw [hsplit, hd_sq, hd_sum]
      norm_num
    intro x
    have hx : d x * (d x - 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn (d y))).1 hz x (Finset.mem_univ x)
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hg01 : ∀ x : G, g x = q ∨ g x = q + 1 := by
    intro x
    rcases hd01 x with h | h
    · left
      have hZ : (g x : ℤ) = (q : ℤ) := by simp only [d] at h; linarith
      exact_mod_cast hZ
    · right
      have hZ : (g x : ℤ) = (q : ℤ) + 1 := by simp only [d] at h; linarith
      exact_mod_cast hZ
  let C : Finset G := Finset.univ.filter (fun x => g x = q + 1)
  have hdC : ∀ x : G, d x = if g x = q + 1 then (1 : ℤ) else 0 := by
    intro x
    rcases hg01 x with h | h
    · have hne : q ≠ q + 1 := by omega
      simp only [d, h]
      simp [hne]
    · have hgx : g x = q + 1 := h
      simp only [d]
      rw [hgx]
      have hqq : (q : ℤ) + 1 - (q : ℤ) = 1 := by ring
      simpa using hqq
  have hCcard : C.card = 2 := by
    have h1 : ∑ x : G, d x = ∑ x : G, (if x ∈ C then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hdC x]
      by_cases hx : x ∈ C
      · have hgx : g x = q + 1 := by simpa [C] using hx
        simp [hx, hgx]
      · have hgx : g x ≠ q + 1 := by simpa [C] using hx
        simp [hx, hgx]
    rw [hd_sum] at h1
    have h2 : ∑ x : G, (if x ∈ C then (1 : ℤ) else 0) = (C.card : ℤ) := by
      simp
    rw [h2] at h1
    have hZ : (C.card : ℤ) = 2 := h1.symm
    exact_mod_cast hZ
  have hpair1 : ∑ x : G, g x * g (x + h)
      = ((S ×ˢ S).filter (fun p : (G × G) × (G × G) => ψ p.1 = ψ p.2 - h)).card := by
    rw [← HpzFlipAux.pair_card S ψ (fun z => ψ z - h)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h1 : g x = (S.filter (fun z => ψ z = x)).card := rfl
    have h2 : g (x + h) = (S.filter (fun z => ψ z - h = x)).card := by
      have hfil : S.filter (fun z => ψ z = x + h) = S.filter (fun z => ψ z - h = x) := by
        apply Finset.filter_congr
        intro z _
        constructor <;> intro hz
        · rw [hz]; abel
        · rw [← hz]; abel
      show (S.filter (fun z => ψ z = x + h)).card = (S.filter (fun z => ψ z - h = x)).card
      rw [hfil]
    rw [h1, h2]
  have hpair2 : ∑ x : G, f x * f (x - h)
      = ((S ×ˢ S).filter (fun p : (G × G) × (G × G) => φ p.1 = φ p.2 + h)).card := by
    rw [← HpzFlipAux.pair_card S φ (fun z => φ z + h)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h1 : f x = (S.filter (fun z => φ z = x)).card := rfl
    have h2 : f (x - h) = (S.filter (fun z => φ z + h = x)).card := by
      have hfil : S.filter (fun z => φ z = x - h) = S.filter (fun z => φ z + h = x) := by
        apply Finset.filter_congr
        intro z _
        constructor <;> intro hz
        · rw [hz]; abel
        · rw [← hz]; abel
      show (S.filter (fun z => φ z = x - h)).card = (S.filter (fun z => φ z + h = x)).card
      rw [hfil]
    rw [h1, h2]
  have hgg : ∑ x : G, g x * g (x + h) = ∑ x : G, f x * f (x - h) := by
    rw [hpair1, hpair2]
    have hc := HpzFlipAux.card_swap A B (-h)
    simpa [S, ψ, φ, sub_eq_add_neg] using hc
  have hggZ : ∑ x : G, (g x : ℤ) * (g (x + h) : ℤ)
      = ∑ x : G, (f x : ℤ) * (f (x - h) : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hgg
    simpa [Nat.cast_sum] using h
  have hshift_add : ∀ F : G → ℤ, ∑ x : G, F (x + h) = ∑ x : G, F x := by
    intro F
    simpa using (Equiv.sum_comp (Equiv.addRight h) F)
  have hshift_sub : ∀ F : G → ℤ, ∑ x : G, F (x - h) = ∑ x : G, F x := by
    intro F
    have h := Equiv.sum_comp (Equiv.addRight (-h)) F
    simpa [sub_eq_add_neg] using h
  have hexp1 : ∑ x : G, (g x : ℤ) * (g (x + h) : ℤ)
      = (q : ℤ) ^ 2 * (Fintype.card G : ℤ) + 4 * (q : ℤ) + ∑ x : G, d x * d (x + h) := by
    have hterm : ∀ x : G, (g x : ℤ) * (g (x + h) : ℤ)
        = (q : ℤ) ^ 2 + (q : ℤ) * d x + (q : ℤ) * d (x + h) + d x * d (x + h) := by
      intro x
      simp only [d]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hshift_add d, hd_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hexp2 : ∑ x : G, (f x : ℤ) * (f (x - h) : ℤ)
      = (q : ℤ) ^ 2 * (Fintype.card G : ℤ) + 4 * (q : ℤ) + ∑ x : G, e x * e (x - h) := by
    have hterm : ∀ x : G, (f x : ℤ) * (f (x - h) : ℤ)
        = (q : ℤ) ^ 2 + (q : ℤ) * e x + (q : ℤ) * e (x - h) + e x * e (x - h) := by
      intro x
      rw [hfe x, hfe (x - h)]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [he_sum, hshift_sub e, he_sum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hT : ∑ x : G, d x * d (x + h) = ∑ x : G, e x * e (x - h) := by
    have h1 := hexp1
    have h2 := hexp2
    have h3 := hggZ
    linarith
  have hT_ge : (1 : ℤ) ≤ ∑ x : G, d x * d (x + h) := by
    rw [hT]
    have hle : ∑ x : G, (if x = h then (1 : ℤ) else 0) ≤ ∑ x : G, e x * e (x - h) := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      by_cases hx : x = h
      · subst hx
        simp [e]
      · rw [if_neg hx]
        exact mul_nonneg (by unfold e; split_ifs <;> simp) (by unfold e; split_ifs <;> simp)
    have hone : ∑ x : G, (if x = h then (1 : ℤ) else 0) = 1 :=
      Fintype.sum_ite_eq' h (fun _ => (1 : ℤ))
    linarith
  have hex : ∃ x : G, d x = 1 ∧ d (x + h) = 1 := by
    by_contra hcon
    have hzero : ∀ x : G, d x * d (x + h) = 0 := by
      intro x
      rcases hd01 x with h1 | h1 <;> rcases hd01 (x + h) with h2 | h2
      · rw [h1, h2]; ring
      · rw [h1, h2]; ring
      · rw [h1, h2]; ring
      · exfalso
        exact hcon ⟨x, h1, h2⟩
    have hsum0 : ∑ x : G, d x * d (x + h) = 0 := Finset.sum_eq_zero (fun x _ => hzero x)
    linarith
  obtain ⟨c, hdc, hdch⟩ := hex
  have hgc : g c = q + 1 := by
    have hZ : (g c : ℤ) = (q : ℤ) + 1 := by simp only [d] at hdc; linarith
    exact_mod_cast hZ
  have hgch : g (c + h) = q + 1 := by
    have hZ : (g (c + h) : ℤ) = (q : ℤ) + 1 := by simp only [d] at hdch; linarith
    exact_mod_cast hZ
  have hcC : c ∈ C := by simp [C, hgc]
  have hchC : c + h ∈ C := by simp [C, hgch]
  have hne : c ≠ c + h := by
    intro hce
    have h0 : c + h = c + 0 := by simpa using hce.symm
    exact hh (add_left_cancel h0)
  have hpair : ({c, c + h} : Finset G) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hcC
    · exact hchC
  have hCeq : C = {c, c + h} := by
    have hle : C.card ≤ ({c, c + h} : Finset G).card := by
      rw [hCcard, Finset.card_pair hne]
    exact (Finset.eq_of_subset_of_card_le hpair hle).symm
  have hfinal : ∀ x : G, g x = q + (if x = c ∨ x = c + h then 1 else 0) := by
    intro x
    have hCiff : (x = c ∨ x = c + h) ↔ g x = q + 1 := by
      have hmem : x ∈ C ↔ x = c ∨ x = c + h := by
        rw [hCeq]
        simp
      rw [← hmem]
      simp [C]
    by_cases hxc : x = c ∨ x = c + h
    · have hx : g x = q + 1 := hCiff.mp hxc
      rw [if_pos hxc]
      exact hx
    · have hx : g x ≠ q + 1 := fun e => hxc (hCiff.mpr e)
      rcases hg01 x with h | h
      · rw [if_neg hxc, h]
        simp
      · exact absurd h hx
  refine ⟨c, fun x => ?_⟩
  rw [hg x]
  exact hfinal x
