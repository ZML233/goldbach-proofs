import Mathlib

namespace ClosurePackSupportAux

private def splice {A I : Type*} (p : A → Bool) (g h : A → I) : A → I :=
  fun a => if p a then h a else g a

private lemma mean_close {B : Type*} [Fintype B] [Nonempty B] {f g : B → ℝ} {ε : ℝ}
    (h : ∀ b : B, |f b - g b| ≤ ε) :
    |(∑ b : B, f b) / (Fintype.card B : ℝ) - (∑ b : B, g b) / (Fintype.card B : ℝ)| ≤ ε := by
  have hpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ b : B, (f b - g b)|
      ≤ ∑ b : B, |f b - g b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : B, ε := Finset.sum_le_sum fun b _ => h b
    _ = ε * Fintype.card B := by simp [mul_comm]

private lemma splice_step {A I B : Type*} [Fintype B] [Nonempty B]
    (F : (A → I) → ℝ) (f : B → (A → I)) (σ : Equiv.Perm B) (p : A → Bool) (b₀ : B) {ε : ℝ}
    (hstep : ∀ b : B,
      |(F (splice p (f b) (splice p (f b₀) (f (σ b)))) +
        F (splice p (splice p (f b₀) (f (σ b))) (f b))) -
       (F (f b) + F (splice p (f b₀) (f (σ b))))| ≤ ε) :
    |(∑ b : B, F (splice p (f b) (f (σ b)))) / (Fintype.card B : ℝ) -
     (∑ b : B, F (f b)) / (Fintype.card B : ℝ)| ≤ ε := by
  let h : B → (A → I) := fun b => splice p (f b₀) (f b)
  have h1 : ∀ b : B, splice p (f b) (h (σ b)) = splice p (f b) (f (σ b)) := fun b => by
    funext a; simp only [splice, h]; cases p a <;> rfl
  have h2 : ∀ b : B, splice p (h (σ b)) (f b) = h b := fun b => by
    funext a; simp only [splice, h]; cases p a <;> rfl
  have hbound : ∀ b : B,
      |(F (splice p (f b) (f (σ b))) + F (h b)) - (F (f b) + F (h (σ b)))| ≤ ε := fun b => by
    have := hstep b
    rwa [h1 b, h2 b] at this
  have hmean := mean_close hbound
  have hperm : ∑ b : B, F (h (σ b)) = ∑ b : B, F (h b) := Equiv.sum_comp σ (fun b => F (h b))
  have hpos : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (∑ b : B, (F (splice p (f b) (f (σ b))) + F (h b))) / (Fintype.card B : ℝ) -
      (∑ b : B, (F (f b) + F (h (σ b)))) / (Fintype.card B : ℝ) =
      (∑ b : B, F (splice p (f b) (f (σ b)))) / (Fintype.card B : ℝ) -
      (∑ b : B, F (f b)) / (Fintype.card B : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hperm]
    ring
  rwa [heq] at hmean

end ClosurePackSupportAux

theorem Conjectures.Bsd.ClosurePackSupport : (by classical exact ∀ {A I : Type*} [Fintype A] [Nonempty A] (f : A → I), ∃ S : Finset (A → I), S.card ≤ 2 * (Fintype.card A + 1) * Fintype.card A + 1 ∧ f ∈ S ∧ (∀ a : A, (fun _ : A => f a) ∈ S) ∧ ∀ (F : (A → I) → ℝ) (ε : ℝ), (∀ σ : Equiv.Perm A, (fun a : A => f (σ a)) ∈ S → |F (fun a : A => f (σ a)) - F f| ≤ ε) → (∀ (p : A → Bool) (g h : A → I), g ∈ S → h ∈ S → (fun a : A => if p a then h a else g a) ∈ S → (fun a : A => if p a then g a else h a) ∈ S → |(F (fun a : A => if p a then h a else g a) + F (fun a : A => if p a then g a else h a)) - (F g + F h)| ≤ ε) → |F f - (∑ a : A, F (fun _ : A => f a)) / (Fintype.card A : ℝ)| ≤ ((Nat.clog 2 (Fintype.card A) : ℝ) + 1) * ε) := by
  classical
  intro A I _ _ f
  let n : ℕ := Fintype.card A
  have hn_pos : 0 < n := Fintype.card_pos
  haveI : NeZero n := ⟨hn_pos.ne'⟩
  let e : A ≃ Fin n := Fintype.equivFin A
  let K : ℕ := Nat.clog 2 n
  let row (k : ℕ) (i : Fin n) (a : A) : I := f (e.symm (i + Fin.ofNat n ((e a).val % 2 ^ k)))
  let mask (k : ℕ) (a : A) : Bool := decide ((e a).val / 2 ^ k % 2 = 1)
  let σstep (k : ℕ) : Equiv.Perm (Fin n) := Equiv.addRight (Fin.ofNat n (2 ^ k))
  let b₀ : Fin n := ⟨0, hn_pos⟩
  let hfn (k : ℕ) (i : Fin n) : A → I := ClosurePackSupportAux.splice (mask k) (row k b₀) (row k i)
  have hrow_next : ∀ (k : ℕ) (i : Fin n),
      row (k + 1) i = ClosurePackSupportAux.splice (mask k) (row k i) (row k (σstep k i)) := by
    intro k i
    funext a
    simp only [row, ClosurePackSupportAux.splice, mask, σstep, Equiv.coe_addRight]
    have hmod : (e a).val % 2 ^ (k + 1) = (e a).val % 2 ^ k + 2 ^ k * ((e a).val / 2 ^ k % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hbit : (e a).val / 2 ^ k % 2 = 0 ∨ (e a).val / 2 ^ k % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hbit with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hmod, h0, mul_zero, add_zero]
    · simp only [h1, decide_true, ↓reduceIte]
      rw [hmod, h1, mul_one]
      congr 2
      apply Fin.ext
      simp [Fin.val_add, Nat.add_assoc, Nat.add_comm]
  let J : Finset (ℕ × Fin n) := Finset.range (K + 1) ×ˢ Finset.univ
  let S : Finset (A → I) := insert f (J.image (fun x => row x.1 x.2) ∪ J.image (fun x => hfn x.1 x.2))
  have hK_le : K ≤ n := by
    rw [Nat.clog_le_iff_le_pow one_lt_two]
    exact le_of_lt (Nat.lt_two_pow_self (n := n))
  have hScard : S.card ≤ 2 * (n + 1) * n + 1 := by
    have hJcard : J.card = (K + 1) * n := by simp [J, Finset.card_product]
    calc S.card
        ≤ (J.image (fun x => row x.1 x.2) ∪ J.image (fun x => hfn x.1 x.2)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (J.image (fun x => row x.1 x.2)).card + (J.image (fun x => hfn x.1 x.2)).card + 1 := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ J.card + J.card + 1 := by
          gcongr <;> exact Finset.card_image_le
      _ = 2 * (K + 1) * n + 1 := by rw [hJcard]; ring
      _ ≤ 2 * (n + 1) * n + 1 := by nlinarith
  have hrow_mem : ∀ (k : ℕ), k ≤ K → ∀ (i : Fin n), row k i ∈ S := fun k hk i =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(k, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_univ _⟩, rfl⟩))
  have hhfn_mem : ∀ (k : ℕ), k ≤ K → ∀ (i : Fin n), hfn k i ∈ S := fun k hk i =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(k, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_univ _⟩, rfl⟩))
  refine ⟨S, hScard, Finset.mem_insert_self f _, ?_, ?_⟩
  · intro a
    have hconst : (fun _ : A => f a) = row 0 (e a) := by
      funext x
      simp [row, Nat.mod_one]
    rw [hconst]
    exact hrow_mem 0 (Nat.zero_le K) (e a)
  · intro F ε hperm hsplice
    let avgC : ℝ := (∑ a : A, F (fun _ : A => f a)) / (n : ℝ)
    have hind : ∀ k : ℕ, k ≤ K →
        |(∑ i : Fin n, F (row k i)) / (n : ℝ) - avgC| ≤ (k : ℝ) * ε := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : ∑ i : Fin n, F (row 0 i) = ∑ a : A, F (fun _ : A => f a) := by
          rw [← Equiv.sum_comp e (fun i : Fin n => F (row 0 i))]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1; funext x; simp [row, Nat.mod_one]
        simp [avgC, h0]
      | succ k ih =>
        intro hk1
        have hk : k ≤ K := Nat.le_of_succ_le hk1
        have hstep := ClosurePackSupportAux.splice_step F (row k) (σstep k) (mask k) b₀ (ε := ε) (by
          intro i
          have hgS : row k i ∈ S := hrow_mem k hk i
          have hhS : hfn k (σstep k i) ∈ S := hhfn_mem k hk (σstep k i)
          have hs1 : ClosurePackSupportAux.splice (mask k) (row k i) (hfn k (σstep k i)) = row (k + 1) i := by
            rw [hrow_next k i]
            funext a; simp only [ClosurePackSupportAux.splice, hfn]; cases mask k a <;> rfl
          have hs2 : ClosurePackSupportAux.splice (mask k) (hfn k (σstep k i)) (row k i) = hfn k i := by
            funext a; simp only [ClosurePackSupportAux.splice, hfn]; cases mask k a <;> rfl
          have hs1S : (fun a => if mask k a then hfn k (σstep k i) a else row k i a) ∈ S := by
            change ClosurePackSupportAux.splice (mask k) (row k i) (hfn k (σstep k i)) ∈ S
            rw [hs1]; exact hrow_mem (k + 1) hk1 i
          have hs2S : (fun a => if mask k a then row k i a else hfn k (σstep k i) a) ∈ S := by
            change ClosurePackSupportAux.splice (mask k) (hfn k (σstep k i)) (row k i) ∈ S
            rw [hs2]; exact hhfn_mem k hk i
          exact hsplice (mask k) (row k i) (hfn k (σstep k i)) hgS hhS hs1S hs2S)
        have hnext_sum : (∑ i : Fin n, F (ClosurePackSupportAux.splice (mask k) (row k i) (row k (σstep k i)))) =
            ∑ i : Fin n, F (row (k + 1) i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← hrow_next k i]
        rw [hnext_sum, Fintype.card_fin] at hstep
        have hih := ih hk
        have htri : |(∑ i : Fin n, F (row (k + 1) i)) / (n : ℝ) - avgC| ≤
            |(∑ i : Fin n, F (row (k + 1) i)) / (n : ℝ) - (∑ i : Fin n, F (row k i)) / (n : ℝ)| +
            |(∑ i : Fin n, F (row k i)) / (n : ℝ) - avgC| := abs_sub_le _ _ _
        push_cast
        linarith
    have hK_bound := hind K le_rfl
    have hrot : |(∑ i : Fin n, F (row K i)) / (n : ℝ) - F f| ≤ ε := by
      have hconst_avg : (∑ _ : Fin n, F f) / (n : ℝ) = F f := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]
      rw [← hconst_avg]
      have hmc := ClosurePackSupportAux.mean_close (B := Fin n) (f := fun i => F (row K i))
        (g := fun _ => F f) (ε := ε) (by
          intro i
          let σ : Equiv.Perm A := e.trans ((Equiv.addLeft i).trans e.symm)
          have hrowK : row K i = fun a => f (σ a) := by
            funext a
            simp only [row, σ, Equiv.trans_apply, Equiv.coe_addLeft]
            have hlt : (e a).val < 2 ^ K := lt_of_lt_of_le (e a).isLt (Nat.le_pow_clog one_lt_two n)
            rw [Nat.mod_eq_of_lt hlt]
            congr 2
            apply Fin.ext
            simp [Fin.val_add, Nat.mod_eq_of_lt (e a).isLt]
          rw [hrowK]
          exact hperm σ (hrowK ▸ hrow_mem K le_rfl i))
      simpa only [Fintype.card_fin] using hmc
    have htri : |F f - avgC| ≤
        |F f - (∑ i : Fin n, F (row K i)) / (n : ℝ)| +
        |(∑ i : Fin n, F (row K i)) / (n : ℝ) - avgC| := abs_sub_le _ _ _
    rw [abs_sub_comm] at hrot
    linarith
