import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach
namespace TernaryFacesProof

private def code (x : Finset ℕ) : ℕ := ∑ i ∈ x, 3^i

private def weight (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range k, f i * 3^i

private theorem weight_succ (k : ℕ) (f : ℕ → ℕ) :
    weight (k+1) f = weight k f + f k * 3^k := by
  simp [weight, Finset.sum_range_succ]

private theorem weight_bound (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < k → f i < 3) :
    weight k f < 3^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have h0 := ih (fun i hi => hf i (by omega))
    have h1 : f k * 3^k ≤ 2 * 3^k := Nat.mul_le_mul_right _ (by have hh := hf k (by omega); omega)
    rw [weight_succ, pow_succ, Nat.mul_comm (3^k) 3]
    omega

private theorem top_digit (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < k → f i < 3) :
    weight (k+1) f / 3^k = f k := by
  have hp : 0 < (3:ℕ)^k := Nat.pow_pos (by decide)
  rw [weight_succ, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (weight_bound k f hf), Nat.zero_add]

private theorem weight_unique (k : ℕ) (f g : ℕ → ℕ) (hf : ∀ i, i < k → f i < 3)
    (hg : ∀ i, i < k → g i < 3) (h : weight k f = weight k g) :
    ∀ i, i < k → f i = g i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have hfl : ∀ i, i < k → f i < 3 := fun i hi => hf i (by omega)
    have hgl : ∀ i, i < k → g i < 3 := fun i hi => hg i (by omega)
    have hd : f k = g k := by
      have hh := congrArg (fun n : ℕ => n / 3^k) h
      change weight (k+1) f / 3^k = weight (k+1) g / 3^k at hh
      simpa only [top_digit k f hfl, top_digit k g hgl] using hh
    have hl : weight k f = weight k g := by
      rw [weight_succ, weight_succ, hd] at h
      exact Nat.add_right_cancel h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih hfl hgl hl i hlt
    · exact hd

private theorem weight_exists (k n : ℕ) (hn : n < 3^k) :
    ∃ f : ℕ → ℕ, (∀ i, i < k → f i < 3) ∧ weight k f = n := by
  induction k generalizing n with
  | zero =>
    have h0 : n = 0 := by simp at hn; omega
    subst n
    exact ⟨fun _ => 0, fun i hi => by omega, by simp [weight]⟩
  | succ k ih =>
    have hp : 0 < (3:ℕ)^k := Nat.pow_pos (by decide)
    obtain ⟨f, hf, hw⟩ := ih (n % 3^k) (Nat.mod_lt _ hp)
    have hd : n / 3^k < 3 := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm 3 (3^k)]
      simpa only [pow_succ] using hn
    let g : ℕ → ℕ := fun i => if i = k then n / 3^k else f i
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · simpa [g, hik] using hd
      · simpa [g, hik] using hf i (by omega)
    · have hg : weight k g = weight k f := by
        unfold weight
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i ≠ k := ne_of_lt (mem_range.mp hi)
        simp [g, hik]
      rw [weight_succ, hg, hw]
      simpa [g] using Nat.mod_add_div' n (3^k)

private def digit (a b : Finset ℕ) (i : ℕ) : ℕ :=
  (if i ∈ a then 1 else 0) + (if i ∈ b then 1 else 0)

private theorem digit_lt (a b : Finset ℕ) (i : ℕ) : digit a b i < 3 := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [digit, ha, hb]

private theorem digit_two (a b : Finset ℕ) (i : ℕ) :
    digit a b i = 2 ↔ i ∈ a ∩ b := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [digit, ha, hb, mem_inter]

private theorem digit_pos (a b : Finset ℕ) (i : ℕ) :
    0 < digit a b i ↔ i ∈ a ∪ b := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [digit, ha, hb, mem_union]

private theorem filtered_code {k : ℕ} {a : Finset ℕ} (ha : a ⊆ range k) :
    (∑ i ∈ range k, if i ∈ a then (3:ℕ)^i else 0) = code a := by
  rw [← Finset.sum_filter]
  have h : (range k).filter (fun i => i ∈ a) = a := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨ha hi, hi⟩⟩
  rw [h, code]

private theorem weight_digit {k : ℕ} {a b : Finset ℕ} (ha : a ⊆ range k)
    (hb : b ⊆ range k) : weight k (digit a b) = code a + code b := by
  have h (x : Finset ℕ) (i : ℕ) :
      (if i ∈ x then 1 else 0) * (3:ℕ)^i = if i ∈ x then 3^i else 0 := by
    by_cases hi : i ∈ x <;> simp [hi]
  simp only [weight, digit, Nat.add_mul, h, Finset.sum_add_distrib, filtered_code ha, filtered_code hb]

private theorem code_eq_decode {k : ℕ} {a b c d : Finset ℕ} (ha : a ⊆ range k)
    (hb : b ⊆ range k) (hc : c ⊆ range k) (hd : d ⊆ range k)
    (h : code a + code b = code c + code d) :
    a ∩ b = c ∩ d ∧ a ∪ b = c ∪ d := by
  have hh : weight k (digit a b) = weight k (digit c d) := by
    simpa only [weight_digit ha hb, weight_digit hc hd] using h
  have hu := weight_unique k (digit a b) (digit c d) (fun i _ => digit_lt a b i)
    (fun i _ => digit_lt c d i) hh
  constructor
  · ext i
    by_cases hi : i < k
    · rw [← digit_two, ← digit_two, hu i hi]
    · simp [mem_inter, show i ∉ a from fun h => hi (mem_range.mp (ha h)),
        show i ∉ c from fun h => hi (mem_range.mp (hc h))]
  · ext i
    by_cases hi : i < k
    · rw [← digit_pos, ← digit_pos, hu i hi]
    · simp [mem_union, show i ∉ a from fun h => hi (mem_range.mp (ha h)),
        show i ∉ b from fun h => hi (mem_range.mp (hb h)),
        show i ∉ c from fun h => hi (mem_range.mp (hc h)),
        show i ∉ d from fun h => hi (mem_range.mp (hd h))]

private theorem code_decode_eq (a b : Finset ℕ) :
    code (a ∩ b) + code (a ∪ b) = code a + code b := by
  unfold code
  rw [Nat.add_comm]
  exact Finset.sum_union_inter

private theorem code_exists {k n : ℕ} (hn : n < 3^k) :
    ∃ a b : Finset ℕ, a ⊆ range k ∧ b ⊆ range k ∧ a ⊆ b ∧ code a + code b = n := by
  obtain ⟨f, hf, hw⟩ := weight_exists k n hn
  let a := (range k).filter (fun i => f i = 2)
  let b := (range k).filter (fun i => 0 < f i)
  have ha : a ⊆ range k := filter_subset _ _
  have hb : b ⊆ range k := filter_subset _ _
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · intro i hi
    have h := mem_filter.mp hi
    exact mem_filter.mpr ⟨h.1, by omega⟩
  · rw [← weight_digit ha hb, ← hw]
    unfold weight
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := hf i (mem_range.mp hi)
    have h : f i = 0 ∨ f i = 1 ∨ f i = 2 := by omega
    rcases h with h|h|h <;> simp [digit, a, b, hi, h]

private lemma opposite_eq {a b x y : Finset ℕ} (hi : x ∩ y = a) (hu : x ∪ y = b) :
    a ∪ (b \ x) = y := by
  rw [← hi, ← hu]
  ext i
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

private lemma opposite_inter {a b x : Finset ℕ} (hax : a ⊆ x) :
    x ∩ (a ∪ (b \ x)) = a := by
  ext i
  simp only [mem_inter, mem_union, mem_sdiff]
  constructor
  · tauto
  · intro hi
    exact ⟨hax hi, Or.inl hi⟩

private lemma opposite_union {a b x : Finset ℕ} (hax : a ⊆ x) (hxb : x ⊆ b) :
    x ∪ (a ∪ (b \ x)) = b := by
  ext i
  simp only [mem_union, mem_sdiff]
  constructor
  · rintro (hi | hi | ⟨hi, _⟩)
    · exact hxb hi
    · exact hxb (hax hi)
    · exact hi
  · intro hi
    by_cases hx : i ∈ x
    · exact Or.inl hx
    · exact Or.inr (Or.inr ⟨hi, hx⟩)

end TernaryFacesProof

open TernaryFacesProof in
theorem Hpj18mTernaryFaces : (by
  classical
  exact
    ∀ k : ℕ,
    let V := (Finset.range k).powerset
    let Q := (V ×ˢ V).filter (fun z => z.1 ⊆ z.2)
    let face := fun z : Finset ℕ × Finset ℕ => V.filter (fun x => z.1 ⊆ x ∧ x ⊆ z.2)

    let c := fun x : Finset ℕ => ∑ i ∈ x, (3 : ℕ)^i
    let s := fun z : Finset ℕ × Finset ℕ => c z.1 + c z.2
    Q.image s = Finset.range (3^k) ∧ Set.InjOn s (↑Q : Set (Finset ℕ × Finset ℕ)) ∧
      ∀ E F : Finset (Finset ℕ), E ⊆ V → F ⊆ V → ∀ z ∈ Q,
        (((V \ E) ×ˢ (V \ F)).filter (fun p => s p = s z)).card =
          ((face z).filter (fun x => x ∉ E ∧ (z.1 ∪ (z.2 \ x)) ∉ F)).card) := by
  classical
  intro k
  dsimp only
  constructor
  · ext n
    simp only [mem_image, mem_filter, mem_product, mem_powerset, mem_range]
    constructor
    · rintro ⟨⟨a,b⟩, ⟨⟨ha,hb⟩,_⟩, he⟩
      change code a + code b = n at he
      rw [← he, ← weight_digit ha hb]
      exact weight_bound k (digit a b) (fun i _ => digit_lt a b i)
    · intro hn
      obtain ⟨a, b, ha, hb, hab, he⟩ := code_exists hn
      exact ⟨(a,b), ⟨⟨ha,hb⟩,hab⟩, he⟩
  constructor
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    simp only [Finset.mem_coe, mem_filter, mem_product, mem_powerset] at hab hcd
    obtain ⟨⟨ha,hb⟩,hab⟩ := hab
    obtain ⟨⟨hc,hd⟩,hcd⟩ := hcd
    have ⟨hi, hu⟩ := code_eq_decode ha hb hc hd h
    exact Prod.ext
      (by simpa only [Finset.inter_eq_left.mpr hab, Finset.inter_eq_left.mpr hcd] using hi)
      (by simpa only [Finset.union_eq_right.mpr hab, Finset.union_eq_right.mpr hcd] using hu)
  · rintro E F _ _ ⟨a,b⟩ hz
    simp only [mem_filter, mem_product, mem_powerset] at hz
    obtain ⟨⟨ha,hb⟩,hab⟩ := hz
    have decomp {x y : Finset ℕ} (hx : x ⊆ range k) (hy : y ⊆ range k)
        (he : code x + code y = code a + code b) :
        x ∩ y = a ∧ x ∪ y = b := by
      simpa only [Finset.inter_eq_left.mpr hab, Finset.union_eq_right.mpr hab] using
        code_eq_decode hx hy ha hb he
    refine Finset.card_nbij' Prod.fst (fun x => (x, a ∪ (b \ x))) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ hp
      simp only [Finset.mem_coe, mem_filter, mem_product, mem_sdiff, mem_powerset] at hp ⊢
      obtain ⟨⟨⟨hx,hxn⟩,⟨hy,hyn⟩⟩,he⟩ := hp
      have ⟨hi, hu⟩ := decomp hx hy he
      refine ⟨⟨hx, ?_, ?_⟩, hxn, ?_⟩
      · rw [← hi]
        exact Finset.inter_subset_left
      · rw [← hu]
        exact Finset.subset_union_left
      · simpa only [opposite_eq hi hu] using hyn
    · intro x hx
      simp only [Finset.mem_coe, mem_filter, mem_product, mem_sdiff, mem_powerset] at hx ⊢
      obtain ⟨⟨hx, hax, hxb⟩, hxn, hyn⟩ := hx
      have hy : a ∪ (b \ x) ⊆ b := union_subset hab sdiff_subset
      refine ⟨⟨⟨hx,hxn⟩,⟨hy.trans hb,hyn⟩⟩, ?_⟩
      change code x + code (a ∪ (b \ x)) = code a + code b
      rw [← code_decode_eq x (a ∪ (b \ x)), opposite_inter hax, opposite_union hax hxb]
    · rintro ⟨x,y⟩ hp
      simp only [Finset.mem_coe, mem_filter, mem_product, mem_sdiff, mem_powerset] at hp
      obtain ⟨⟨⟨hx,_⟩,⟨hy,_⟩⟩,he⟩ := hp
      have ⟨hi, hu⟩ := decomp hx hy he
      exact Prod.ext rfl (opposite_eq hi hu)
    · intro x _
      rfl

end Conjectures.Goldbach

