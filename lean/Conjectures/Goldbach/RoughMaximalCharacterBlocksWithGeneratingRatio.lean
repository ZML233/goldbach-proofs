import Mathlib
namespace RatioBlocks
open Finset DirichletCharacter
open scoped ComplexConjugate
variable {p : ℕ} [hp : Fact p.Prime]

-- Two applications of character orthogonality. In the generator variable,
-- remove complete periods before majorizing by all characters.
lemma normOne (χ : DirichletCharacter ℂ p) {x : ZMod p} (hx : x ≠ 0) : ‖χ x‖ = 1 :=
  χ.unit_norm_eq_one (Units.mk0 x hx)

lemma conjugate (χ : DirichletCharacter ℂ p) {x : ZMod p} (hx : x ≠ 0) :
    conj (χ x) = χ x⁻¹ := by
  apply mul_left_cancel₀ (a:=χ x)
  · exact norm_ne_zero_iff.mp (by rw [normOne χ hx]; norm_num)
  rw [Complex.mul_conj,← Complex.sq_norm,normOne χ hx,← map_mul,mul_inv_cancel₀ hx,map_one]
  norm_num

lemma faithful {χ : DirichletCharacter ℂ p} (hχ : orderOf χ = p-1)
    {x : ZMod p} (hx : x ≠ 0) (hx' : x ≠ 1) : χ x ≠ 1 := by
  intro h
  obtain ⟨ρ,hρ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hx'
  let g : Fin (orderOf χ) → DirichletCharacter ℂ p := fun i => χ ^ i.val
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨?_,?_⟩
    · intro i j e
      exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt e)
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_prime hp.out,hχ]
  obtain ⟨i,rfl⟩ := hg.2 ρ
  apply hρ
  unfold g
  by_cases h0 : i.val = 0
  · rw [h0,pow_zero,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  rw [MulChar.pow_apply' _ h0,h,one_pow]

lemma energy {ι : Type*} (S : Finset ι) (f : ι → ZMod p) (v : ι → ℂ)
    (hn : ∀ i ∈ S, f i ≠ 0) (hi : Set.InjOn f S) :
    (∑ χ : DirichletCharacter ℂ p, ‖∑ i ∈ S, v i * χ (f i)‖^2) =
      ((p:ℝ)-1) * ∑ i ∈ S, ‖v i‖^2 := by
  have hh : (↑(p.totient) : ℂ) = p - 1 := by
    rw [Nat.totient_prime hp.out,Nat.cast_sub hp.out.one_le,Nat.cast_one]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,
    Complex.ofReal_one,Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hii => ?_
  rw [sum_comm]
  have e (j) (hjj : j ∈ S) :
      (∑ χ : DirichletCharacter ℂ p, v i * χ (f i) * (conj (v j) * conj (χ (f j)))) =
      v i * conj (v j) * (if f j = f i then (p:ℂ)-1 else 0) := by
    rw [← hh,← sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr (hn j hjj)),mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [conjugate _ (hn j hjj)]
    ring
  rw [sum_eq_single_of_mem i hii]
  · rw [e _ hii,if_pos rfl]; ring
  · intro j hj hji
    rw [e _ hj,if_neg (fun he => hji (hi hj hii he)),mul_zero]

lemma geometric (U : Finset (DirichletCharacter ℂ p)) (hu : ∀ ω ∈ U, orderOf ω = p-1)
    {x : ZMod p} (hx : x ≠ 0) (hx' : x ≠ 1) (s l : ℕ) :
    (∑ ω ∈ U, ‖∑ j ∈ range l, (ω x)^(s+j)‖^2) ≤ ((p:ℝ)-1)*l := by
  let r := l % orderOf x
  have hd : 0 < orderOf x := Nat.pos_of_dvd_of_pos
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)) (Nat.sub_pos_of_lt hp.out.one_lt)
  have hr : r < orderOf x := Nat.mod_lt _ hd
  calc
    _ = ∑ ω ∈ U, ‖∑ j ∈ range r, (1:ℂ) * ω (x^j)‖^2 := by
      refine sum_congr rfl fun ω hω => ?_
      have he : ω x ≠ 1 := faithful (hu ω hω) hx hx'
      have h : ω x ^ r = ω x ^ l := by
        rw [← map_pow,← map_pow,pow_mod_orderOf x l]
      simp only [pow_add,← mul_sum,one_mul,map_pow]
      rw [norm_mul,norm_pow,normOne ω hx,one_pow,one_mul,geom_sum_eq he,geom_sum_eq he,h]
    _ ≤ ∑ ω : DirichletCharacter ℂ p, ‖∑ j ∈ range r, (1:ℂ) * ω (x^j)‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ((p:ℝ)-1)*r := by
      have hi : Set.InjOn (fun j : ℕ => x^j) (range r) :=
        fun _ h _ h' e => pow_injOn_Iio_orderOf ((mem_range.mp h).trans hr)
          ((mem_range.mp h').trans hr) e
      simpa using energy (range r) (fun j => x^j) (fun _ => 1) (fun j _ => pow_ne_zero j hx) hi
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_le ..))
      (sub_nonneg.mpr (by exact_mod_cast hp.out.one_le))

lemma block (U : Finset (DirichletCharacter ℂ p)) (hu : ∀ ω ∈ U, orderOf ω = p-1)
    (A : Finset (ZMod p)) (ha : ∀ x ∈ A, x ≠ 0 ∧ x ≠ 1) (a : ZMod p → ℂ)
    (s l : ℕ) :
    (∑ ω ∈ U, ∑ ρ : DirichletCharacter ℂ p,
      ‖∑ j ∈ range l, ∑ x ∈ A, a x * ρ x * (ω x)^(s+j)‖^2) ≤
      (p-1:ℝ)^2 * (∑ x ∈ A, ‖a x‖^2) * l := by
  let Z := fun ω : DirichletCharacter ℂ p => fun x => ∑ j ∈ range l, (ω x)^(s+j)
  have he (ω : DirichletCharacter ℂ p) :
      (∑ ρ : DirichletCharacter ℂ p,
        ‖∑ j ∈ range l, ∑ x ∈ A, a x * ρ x * (ω x)^(s+j)‖^2) =
      ((p:ℝ)-1) * ∑ x ∈ A, ‖a x * Z ω x‖^2 := by
    rw [← energy A id (fun x => a x * Z ω x) (fun x h => (ha x h).1) (Set.injOn_id _)]
    refine sum_congr rfl fun ρ _ => ?_
    rw [sum_comm]
    congr 2
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    unfold Z
    dsimp only [id]
    ring
  simp_rw [he,norm_mul,mul_pow]
  rw [← mul_sum,sum_comm]
  have h (x : ZMod p) (hx : x ∈ A) :
      (∑ ω ∈ U, ‖a x‖^2 * ‖Z ω x‖^2) ≤ ‖a x‖^2 * (((p:ℝ)-1)*l) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geometric U hu (ha x hx).1 (ha x hx).2 s l) (sq_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum h)
    (show 0 ≤ (p:ℝ)-1 from sub_nonneg.mpr (by exact_mod_cast hp.out.one_le)))
  rw [← sum_mul]
  exact le_of_eq (by ring)

lemma maximal {ι : Type*} (I : Finset ι) (F : ι → ℕ → ℂ) (E : ℝ)
    (bound : ∀ s l : ℕ,
      (∑ i ∈ I, ‖∑ j ∈ range l, F i (s+j)‖^2) ≤ E*l)
    (b s : ℕ) (K : ι → ℕ) (hK : ∀ i, K i ≤ 2^b) :
    (∑ i ∈ I, ‖∑ j ∈ range (K i), F i (s+j)‖^2) ≤ ((b:ℝ)+1)^2 * E * 2^b := by
  let H (i) (s l : ℕ) := ∑ j ∈ range l, F i (s+j)
  induction b generalizing s K with
  | zero =>
    apply le_trans (b:=∑ i ∈ I, ‖H i s 1‖^2)
    · apply sum_le_sum
      intro i _
      have hk := hK i
      have hi : K i = 0 ∨ K i = 1 := by simp at hk; omega
      rcases hi with h|h
      · simp [h,sq_nonneg]
      rw [h]
    simpa [H] using bound s 1
  | succ b ih =>
    let N := 2^b
    let P := fun i => if K i ≤ N then K i else 0
    let Q := fun i => K i - N
    let d := (b:ℝ)+1
    have hd : 0 < d := by unfold d; positivity
    have pl (i) : P i ≤ N := by unfold P; split <;> [assumption; exact Nat.zero_le _]
    have ql (i) : Q i ≤ N := by
      have hi := hK i
      rw [pow_succ] at hi
      unfold Q N; omega
    have one (i : ι) :
        d*‖H i s (K i)‖^2 ≤
        (d+1) * (d*‖H i s N‖^2 + (‖H i s (P i)‖^2 + ‖H i (s+N) (Q i)‖^2)) := by
      by_cases h : K i ≤ N
      · rw [show P i = K i from ite_eq_left h]
        nlinarith [show 0 ≤ (d+1)*(d*‖H i s N‖^2) by positivity,
          show 0 ≤ (d+1)*‖H i (s+N) (Q i)‖^2 by positivity,sq_nonneg ‖H i s (K i)‖]
      have he : H i s (K i) = H i s N + H i (s+N) (Q i) := by
        conv_lhs => rw [show K i = N + Q i from (Nat.add_sub_of_le (le_of_not_ge h)).symm]
        simp only [H,sum_range_add,Nat.add_assoc]
      rw [he,show P i = 0 from ite_eq_right h,show H i s 0 = 0 by simp [H],norm_zero]
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (H i s N) (H i (s+N) (Q i))) 2) hd.le
      linarith only [hh,sq_nonneg (d*‖H i s N‖ - ‖H i (s+N) (Q i)‖)]
    have h := sum_le_sum (s:=I) (fun i _ => one i)
    rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib] at h
    have hN : (∑ i ∈ I, ‖H i s N‖^2) ≤ E*2^b := by
      simpa [H,N] using bound s N
    have hN' := hN.trans (show E*2^b ≤ E*2^b*2 by
      have hnn : 0 ≤ E*2^b := le_trans (sum_nonneg fun i _ => sq_nonneg _) hN
      linarith)
    have hP := ih s P pl
    have hQ := ih (s+N) Q ql
    rw [Nat.cast_succ,pow_succ]
    apply (mul_le_mul_iff_right₀ hd).mp
    refine le_trans h ?_
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hN' hd.le) (add_le_add hP hQ)) (by positivity))
    exact le_of_eq (by unfold d; ring)

end RatioBlocks

theorem Conjectures.Goldbach.RoughMaximalCharacterBlocksWithGeneratingRatio : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (b : ℕ) (a : ZMod p → ℂ),
    ∀ K : DirichletCharacter ℂ p → DirichletCharacter ℂ p → ℕ,
    (∀ ω ρ, K ω ρ ≤ 2^b) →
    let U := (Finset.univ : Finset (DirichletCharacter ℂ p)).filter
      (fun ω => orderOf ω = p-1)
    let A := (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ x ≠ 1)
    (∑ ω ∈ U, ∑ ρ : DirichletCharacter ℂ p,
      ‖∑ j ∈ Finset.range (K ω ρ), ∑ x ∈ A,
        a x * ρ x * (ω x)^j‖^2) ≤
      ((p:ℝ)-1)^2 * ((b:ℝ)+1)^2 * 2^b * ∑ x ∈ A, ‖a x‖^2) := by
  classical
  intro p hp b a K hk U A
  let D := DirichletCharacter ℂ p
  let V := U ×ˢ (Finset.univ : Finset D)
  let F (z : D × D) (j : ℕ) := ∑ x ∈ A, a x * z.2 x * (z.1 x)^j
  let E := ((p:ℝ)-1)^2 * ∑ x ∈ A, ‖a x‖^2
  have h (s l : ℕ) :
      (∑ z ∈ V, ‖∑ j ∈ Finset.range l, F z (s+j)‖^2) ≤ E*l := by
    rw [Finset.sum_product]
    exact RatioBlocks.block U (fun _ h => (Finset.mem_filter.mp h).2)
      A (fun _ h => (Finset.mem_filter.mp h).2) a s l
  have hm := RatioBlocks.maximal V F E h b 0 (fun z => K z.1 z.2) (fun z => hk _ _)
  rw [Finset.sum_product] at hm
  simp only [F,Nat.zero_add] at hm
  exact hm.trans_eq (by unfold E; ring)
