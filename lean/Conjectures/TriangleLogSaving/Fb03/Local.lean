import Conjectures.TriangleLogSaving.Fb03.CutBase

noncomputable section
namespace Rect
open Finset
open scoped Classical BigOperators

variable {p n a : ℕ}

private theorem local_nonempty (hp : p.Prime) : (reduced p).Nonempty :=
  ⟨1, mem_filter.mpr ⟨mem_range.mpr hp.one_lt, Nat.coprime_one_left _⟩⟩

private theorem local_card (hp : p.Prime) : ((reduced p).card : ℝ) = (p:ℝ) - 1 := by
  have hc : (reduced p).card = p - 1 := by
    rw [← Nat.totient_prime hp, Nat.totient_eq_card_coprime]
    exact congrArg card (filter_congr (fun _ _ => Nat.coprime_comm))
  rw [hc, Nat.cast_sub hp.one_lt.le, Nat.cast_one]

private theorem local_atom (hp : p.Prime) (n a b : ℕ) :
    atom p n a b = loc p n a b := by
  simp [atom, (Nat.prime_iff.mp hp).squarefree, hp.primeFactors]

private theorem local_unit (n a b : ℕ) : atom 1 n a b = 1 := by
  simp [atom]

private theorem local_sum (s : Finset ℕ) (n : ℕ) (x y : ℝ) :
    (∑ b ∈ s, if n = b then x else y) =
      (s.card:ℝ)*y + (if n ∈ s then x-y else 0) := by
  calc
    _ = ∑ b ∈ s, (y + (if n = b then x-y else 0)) := by
      refine sum_congr rfl (fun b _ => ?_)
      split <;> ring
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq]

-- Multiplication by a reduced residue permutes the reduced residue system.
private theorem local_perm (hp : p.Prime) (ha : a ∈ reduced p) (f : ℕ → ℝ) :
    (∑ b ∈ reduced p, f ((a*b) % p)) = ∑ b ∈ reduced p, f b := by
  let u := fun b => (a*b) % p
  have hca : Nat.Coprime a p := (mem_filter.mp ha).2
  have hi : Set.InjOn u (reduced p : Set ℕ) := by
    intro b hb c hc h
    have he : b ≡ c [MOD p] := Nat.ModEq.cancel_left_of_coprime hca.symm h
    exact he.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hb).1)
      (mem_range.mp (mem_filter.mp hc).1)
  have he : (reduced p).image u = reduced p := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hi).ge
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hcb : Nat.Coprime b p := (mem_filter.mp hb).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
    change Nat.gcd ((a*b) % p) p = 1
    rw [← Nat.gcd_rec]
    exact (hca.mul_left hcb).symm
  exact (sum_image (f := f) hi).symm.trans (congrArg (fun s => ∑ b ∈ s, f b) he)

private theorem local_avg (hp : p.Prime) (hn : n ∈ range p) (ha : a ∈ reduced p)
    (f : ℝ → ℝ) :
    (𝔼 b ∈ reduced p, f (loc p n a b)) =
      (((p:ℝ)-1) * f (1/((p:ℝ)-1)) +
        (if n = 0 then 0 else f (-1) - f (1/((p:ℝ)-1)))) / ((p:ℝ)-1) := by
  have hn' : n < p := mem_range.mp hn
  have hmem : n ∈ reduced p ↔ n ≠ 0 := by
    refine ⟨fun h he => ?_, fun h =>
      mem_filter.mpr ⟨hn, (Nat.coprime_of_lt_prime h hn' hp).symm⟩⟩
    subst n
    exact hp.ne_one ((Nat.coprime_zero_left _).mp (mem_filter.mp h).2)
  rw [expect_eq_sum_div_card, local_card hp]
  let g := fun b : ℕ => if n = b then f (-1) else f (1/((p:ℝ)-1))
  congr 1
  calc
    _ = ∑ b ∈ reduced p, g ((a*b) % p) := by
      refine sum_congr rfl (fun b _ => ?_)
      simp only [g, loc, Nat.mod_eq_of_lt hn', apply_ite f]
    _ = ∑ b ∈ reduced p, g b := local_perm hp ha g
    _ = _ := by
      unfold g
      rw [local_sum, local_card hp]
      simp only [hmem, ne_eq, ite_not]

private theorem local_pos (hp : p.Prime) : 0 < (p:ℝ)-1 :=
  sub_pos.mpr (by exact_mod_cast hp.one_lt)

private theorem local_signed (hp : p.Prime) (hn : n ∈ range p) (ha : a ∈ reduced p) :
    |𝔼 b ∈ reduced p, loc p n a b| =
      if n = 0 then 1/((p:ℝ)-1) else (1/((p:ℝ)-1))^2 := by
  have h := local_pos hp
  have he := local_avg hp hn ha (fun x => x)
  rw [he, mul_one_div_cancel h.ne']
  by_cases h0 : n = 0
  · rw [ite_eq_left h0, ite_eq_left h0, add_zero, abs_of_pos (by positivity)]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hh : ∀ c : ℝ, (1 + (-1 - 1/c))/c = -(1/c)^2 := fun c => by ring
    rw [hh, abs_neg, abs_of_nonneg (sq_nonneg _)]

private theorem local_abs (hp : p.Prime) (hn : n ∈ range p) (ha : a ∈ reduced p) :
    (𝔼 b ∈ reduced p, |loc p n b a|) ≤ 2 / ((p:ℝ)-1) := by
  have h := local_pos hp
  have he : ∀ b, loc p n b a = loc p n a b := by
    intro b
    rw [loc, loc, Nat.mul_comm b]
  simp_rw [he]
  rw [local_avg hp hn ha abs, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 1/((p:ℝ)-1)),
    mul_one_div_cancel h.ne']
  apply div_le_div_of_nonneg_right _ h.le
  split
  · norm_num
  · linarith [show 0 < 1/((p:ℝ)-1) by positivity]

private theorem local_single (hp : p.Prime) :
    mass p 1 = 2/((p:ℝ)*((p:ℝ)-1)) := by
  have h := local_pos hp
  have hne := local_nonempty hp
  simp only [mass, gram, Nat.lcm_one_right, local_atom hp, local_unit, mul_one]
  calc
    _ = 𝔼 n ∈ range p, (if n = 0 then 1/((p:ℝ)-1) else (1/((p:ℝ)-1))^2) := by
      refine expect_congr rfl (fun n hn => ?_)
      rw [← expect_const hne (if n = 0 then 1/((p:ℝ)-1) else (1/((p:ℝ)-1))^2)]
      refine expect_congr rfl (fun a ha => ?_)
      rw [expect_const hne, local_signed hp hn ha]
    _ = _ := by
      rw [expect_eq_sum_div_card]
      simp_rw [@eq_comm ℕ _ 0]
      rw [local_sum, card_range, ite_eq_left (mem_range.mpr hp.pos)]
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
      field_simp
      ring

private theorem local_symm (hp : p.Prime) : mass 1 p = mass p 1 := by
  simp only [mass, gram, Nat.lcm_one_left, Nat.lcm_one_right, local_atom hp, local_unit,
    mul_one, one_mul]
  exact expect_congr rfl (fun n _ => expect_comm _ _ _)

-- After the triangle inequality, the two row variables separate for each column.
private theorem local_double (hp : p.Prime) :
    mass p p ≤ (2/((p:ℝ)-1))^2 := by
  simp only [mass, gram, Nat.lcm_self, local_atom hp]
  refine expect_le ⟨0, mem_range.mpr hp.pos⟩ (fun n hn => ?_)
  calc
    _ ≤ 𝔼 a ∈ reduced p, 𝔼 b ∈ reduced p, 𝔼 m ∈ reduced p,
          |loc p n a m| * |loc p n b m| := by
      refine expect_le_expect (fun a _ => expect_le_expect (fun b _ => ?_))
      simp_rw [← abs_mul]
      exact abs_expect_le _ _
    _ = 𝔼 a ∈ reduced p, 𝔼 m ∈ reduced p, 𝔼 b ∈ reduced p,
          |loc p n a m| * |loc p n b m| :=
      expect_congr rfl (fun a _ => expect_comm _ _ _)
    _ = 𝔼 m ∈ reduced p, 𝔼 a ∈ reduced p, 𝔼 b ∈ reduced p,
          |loc p n a m| * |loc p n b m| := expect_comm _ _ _
    _ ≤ _ := by
      refine expect_le (local_nonempty hp) (fun m hm => ?_)
      rw [← expect_mul_expect, ← sq]
      exact pow_le_pow_left₀ (expect_nonneg (fun _ _ => abs_nonneg _))
        (local_abs hp hn hm) _

theorem mass_prime {p : ℕ} (hp : p.Prime) : mass p 1 ≤ 16/(p:ℝ)^2 ∧
    mass 1 p ≤ 16/(p:ℝ)^2 ∧ mass p p ≤ 16/(p:ℝ)^2 := by
  have h := local_pos hp
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have h1 : mass p 1 ≤ 16/(p:ℝ)^2 := by
    rw [local_single hp]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr h2)]
  refine ⟨h1, (local_symm hp).le.trans h1, (local_double hp).trans ?_⟩
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ 3*(p:ℝ) - 2)]

end Rect
end
