import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A046Divisors
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A047Swap

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Sample.Queries
/-! # Query sites for a fixed rational exterior list

Distinct queries of one divisor are distinct integer sites. A collision
between two divisors identifies their ratio, with only k² possible ratios.
-/

noncomputable section
open Finset ArrayChowla.Divisors
noncomputable section
namespace ArrayChowla.Sample

def offset (d : ℕ) (s : ℚ) : ℤ := ⌊(d:ℚ)*s⌋

def Clears (J : Finset ℚ) (d : ℕ) : Prop :=
  ∀ s ∈ J, (offset d s : ℚ) = d*s

def queries (J : Finset ℚ) (i d : ℕ) : Finset ℤ :=
  J.image (fun s => (i:ℤ) + offset d s)

def sites (H : ℕ) : Finset ℤ :=
  (range (3*H)).image (fun j : ℕ => (j:ℤ) - H)

def eligible (A : Finset ℕ) (D H : ℕ) (U : ℝ) (n : ℕ) : Finset ℤ :=
  (sites H).filter fun j => U ≤ wPlus A D ((n:ℤ) + j)

def divisors (A : Finset ℕ) (n : ℕ) : Finset ℕ :=
  A.filter (· ∣ n)

def kept (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) : Finset ℕ :=
  (divisors A n).filter fun d => ∀ s ∈ J, U ≤ wPlus A D ((n:ℤ) + offset d s)

variable {J : Finset ℚ} {A R : Finset ℕ} {d i H Q D : ℕ} {U : ℝ}

theorem Clears.of_dvd (h : Clears J D) (hd : D ∣ d) : Clears J d := by
  obtain ⟨a,rfl⟩ := hd
  intro s hs
  have e : ((D*a:ℕ):ℚ)*s = (((a:ℤ) * offset D s : ℤ):ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, h s hs, Nat.cast_mul]
    ring
  unfold offset
  rw [e, Int.floor_intCast]

theorem queries_card (h : Clears J d) (hd : 0 < d) (i : ℕ) :
    (queries J i d).card = J.card := by
  refine card_image_of_injOn fun s hs t ht he => ?_
  have eq : offset d s = offset d t := add_left_cancel he
  apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by positivity)
  rw [← h s hs, ← h t ht, eq]

theorem overlap_bound (hJ : 0 ∉ J) (hd : Clears J d)
    (hr : ∀ e ∈ R, Clears J e) (i : ℕ) :
    (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))).card ≤ J.card^2 := by
  let ratio := fun st : ℚ × ℚ => ⌊(d:ℚ) * st.1 / st.2⌋₊
  have sub : (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))) ⊆
      (J ×ˢ J).image ratio := by
    intro e he
    obtain ⟨her,hx⟩ := mem_filter.mp he
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hx
    obtain ⟨s,hs,es⟩ := mem_image.mp hx
    obtain ⟨t,ht,et⟩ := mem_image.mp hx'
    refine mem_image.mpr ⟨(s,t), mem_product.mpr ⟨hs,ht⟩, ?_⟩
    have ht0 : t ≠ 0 := fun h => hJ (h ▸ ht)
    have eq : offset d s = offset e t := add_left_cancel (es.trans et.symm)
    dsimp only [ratio]
    rw [← hd s hs, eq, hr e her t ht, mul_div_cancel_right₀ _ ht0, Nat.floor_natCast]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product, sq]))

theorem queries_subset (h : Clears J d)
    (hsize : ∀ s ∈ J, |(d:ℚ) * s| ≤ H) (hi : i < H) :
    queries J i d ⊆ sites H := by
  intro j hj
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
  have he := hsize s hs
  rw [← h s hs] at he
  have ho : |offset d s| ≤ (H:ℤ) := by exact_mod_cast he
  obtain ⟨lo,up⟩ := abs_le.mp ho
  refine mem_image.mpr ⟨((i:ℤ) + offset d s + H).toNat,
    mem_range.mpr ?_, ?_⟩ <;> omega

theorem kept_subset (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) :
    kept A D J U n ⊆ A := (filter_subset _ _).trans (filter_subset _ _)

theorem divisors_card (A : Finset ℕ) (n : ℕ) :
    ((divisors A n).card:ℝ) = w A n := by
  simp only [divisors, w_nat, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem kept_card_le (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (n : ℕ) :
    ((kept A D J U n).card:ℝ) ≤ w A n := by
  rw [← divisors_card]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem sites_card (H : ℕ) : (sites H).card = 3*H := by
  rw [sites, card_image_of_injective, card_range]
  intro a b h
  dsimp at h
  omega

theorem kept_eligible {n : ℕ} (hd : d ∈ kept A D J U (n+i)) (hc : Clears J d)
    (hsize : ∀ s ∈ J, |(d:ℚ) * s| ≤ H) (hi : i < H) :
    queries J i d ⊆ eligible A D H U n := by
  intro j hj
  refine mem_filter.mpr ⟨queries_subset hc hsize hi hj, ?_⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
  simpa only [Int.natCast_add, add_assoc] using (mem_filter.mp hd).2 s hs

theorem kept_of_eligible {n : ℕ} {M : Finset ℤ} (hd : d ∈ divisors A (n+i))
    (hM : M ⊆ eligible A D H U n) (hq : queries J i d ⊆ M) :
    d ∈ kept A D J U (n+i) := by
  refine mem_filter.mpr ⟨hd, fun s hs => ?_⟩
  have h : (i:ℤ) + offset d s ∈ queries J i d := mem_image.mpr ⟨s, hs, rfl⟩
  simpa only [Int.natCast_add, add_assoc] using (mem_filter.mp (hM (hq h))).2

theorem eligible_card_le (hQ : 0 < Q) (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hD : 0 < D) (hd : ∀ d ∈ A, D ∣ d) (hU : 0 < U) (hH : 2*Q ≤ H) (n : ℕ) :
    ((eligible A D H U n).card:ℝ) ≤ (3*D+1:ℝ) * H * mass A / U := by
  rw [le_div_iff₀ hU]
  calc
    _ = ∑ _j ∈ eligible A D H U n, U := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ eligible A D H U n, wPlus A D ((n:ℤ) + j) :=
      sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ sites H, wPlus A D ((n:ℤ) + j) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => wPlus_nonneg ..
    _ = ∑ j ∈ range (3*H), wPlus A D ((n:ℤ)-H+j) := by
      rw [sites, sum_image]
      · exact sum_congr rfl fun _ _ => congrArg _ (by omega)
      · intro a _ b _ he
        dsimp at he
        omega
    _ ≤ _ := by
      apply (sum_wPlus_le _ _ _ _ hQ ha hD hd).trans
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
      have e : 2*(Q:ℝ) ≤ H := by exact_mod_cast hH
      push_cast
      linarith only [e]

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Word
/-! # A sparse description for a fixed exterior prediction

Only complete sets of sampled sites contribute to a word. Thus the decoder
needs the sampled sites and their signs, and does not need the full list of
eligible sites. The error guarantee holds for every pair of input integers.
-/

noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Divisors
noncomputable section
namespace ArrayChowla.Sample

structure Setup (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (Q H : ℕ) : Prop where
  hQ : 0 < Q
  hH : 2*Q ≤ H
  hD : 0 < D
  hJ : 0 ∉ J
  hk : J.Nonempty
  hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  hd : ∀ d ∈ A, D ∣ d
  hm : 0 < mass A
  hc : Clears J D
  hs : ∀ d ∈ A, ∀ s ∈ J, |(d:ℚ)*s| ≤ H

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H : ℕ} {U V θ : ℝ}
  {g : Obs} {X n i : ℕ}

theorem Setup.pos (h : Setup A D J Q H) : 0 < H := by have := h.hQ; have := h.hH; omega

theorem Setup.divpos (h : Setup A D J Q H) {d : ℕ} (hd : d ∈ A) : 0 < d :=
  h.hQ.trans_le (h.hA d hd).1

theorem Setup.clear (h : Setup A D J Q H) {d : ℕ} (hd : d ∈ A) : Clears J d :=
  h.hc.of_dvd (h.hd d hd)

def value (g : Obs) (X m d : ℕ) : ℝ := L d * g X (m / d)

theorem abs_value (hg : UnitBound g) (X m d : ℕ) : |value g X m d| ≤ 1 := by
  rw [value, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_L _)).trans (hg X _)

def clean (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (g : Obs) : Obs :=
  fun X m => (∑ d ∈ kept A D J U m, value g X m d) / w A m

theorem unit_clean (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ)
    (hg : UnitBound g) : UnitBound (clean A D J U g) :=
  fun X m => abs_average_le (kept_card_le ..) fun d _ => abs_value hg X m d

def word (A : Finset ℕ) (J : Finset ℚ) (θ : ℝ) (g : Obs) (X n : ℕ)
    (M : Finset ℤ) (i : ℕ) : ℝ :=
  clip ((∑ d ∈ divisors A (n+i), value g X (n+i) d * probe θ J.card (queries J i d) M)
      / w A (n+i:ℕ))

theorem abs_word (A : Finset ℕ) (J : Finset ℚ) (θ : ℝ) (g : Obs)
    (X n : ℕ) (M : Finset ℤ) (i : ℕ) : |word A J θ g X n M i| ≤ 1 := abs_clip _

theorem word_eq {M : Finset ℤ} (hM : M ⊆ eligible A D H U n)
    (J : Finset ℚ) (θ : ℝ) (g : Obs) (X i : ℕ) :
    word A J θ g X n M i =
      clip ((∑ d ∈ kept A D J U (n+i), value g X (n+i) d * probe θ J.card (queries J i d) M)
        / w A (n+i:ℕ)) := by
  unfold word
  congr 2
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hk
  have hn : ¬ queries J i d ⊆ M := fun he => hk (kept_of_eligible hd hM he)
  simp only [probe, hit, ite_eq_right hn, zero_div, mul_zero]

theorem avg_word_le (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1)
    (hi : i < H) (hw : U ≤ w A (n+i:ℕ)) (X : ℕ) :
    avg θ (eligible A D H U n) (fun M =>
      (clean A D J U g X (n+i) - word A J θ g X n M i)^2) ≤
      (J.card:ℝ)^2 / (U * θ^J.card) := by
  let R := kept A D J U (n+i)
  have sub : R ⊆ A := kept_subset ..
  have hq : ∀ d ∈ R, queries J i d ⊆ eligible A D H U n :=
    fun _ hd => kept_eligible hd (h.clear (sub hd)) (h.hs _ (sub hd)) hi
  have hk : ∀ d ∈ R, (queries J i d).card = J.card :=
    fun _ hd => queries_card (h.clear (sub hd)) (h.divpos (sub hd)) i
  have hd : ∀ d ∈ R,
      (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))).card ≤ J.card^2 :=
    fun _ hd => overlap_bound h.hJ (h.clear (sub hd)) (fun _ he => h.clear (sub he)) i
  refine le_trans (le_of_eq ?_) (avg_clipped_le hθ hθ'.le hq hk hd
    (fun d _ => abs_value hg X (n+i) d) (kept_card_le ..) hU hw)
  apply sum_congr rfl
  intro M hM
  dsimp only [clean, R]
  rw [word_eq (mem_powerset.mp hM)]

def cost (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V θ : ℝ)
    (g : Obs) (H X n : ℕ) (M : Finset ℤ) : ℝ :=
  ∑ i ∈ range H, W A U V (n+i:ℕ) *
      (clean A D J U g X (n+i) - word A J θ g X n M i)^2

theorem avg_cost (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) (X n : ℕ) :
    avg θ (eligible A D H U n) (cost A D J U V θ g H X n) ≤
      2*H * ((J.card:ℝ)^2 / (U * θ^J.card)) := by
  unfold cost
  rw [avg_sum _ _ _ (fun i M => W A U V (n+i:ℕ) *
      (clean A D J U g X (n+i) - word A J θ g X n M i)^2)]
  have hw : (∑ i ∈ range H, W A U V (n+i:ℕ)) ≤ 2*H := by
    simp only [Int.natCast_add]
    refine (sum_W_le A U V n H h.hQ h.hA h.hm).trans ?_
    have hc : 2*(Q:ℝ) ≤ H := by exact_mod_cast h.hH
    linarith only [hc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [avg_mul]
  by_cases hi' : U ≤ w A (n+i:ℕ)
  · exact mul_le_mul_of_nonneg_left (avg_word_le h hg hU hθ hθ' (mem_range.mp hi) hi' X)
      (W_nonneg ..)
  · rw [W, ite_eq_right (fun he => hi' he.1), zero_mul, zero_mul]

def slots (A : Finset ℕ) (D H : ℕ) (U θ : ℝ) : ℕ :=
  ⌊2 * ((3*D+1:ℝ) * H * mass A / U * θ)⌋₊

theorem sparse_choice (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) (X n : ℕ) :
    ∃ M ⊆ sites H, M.card ≤ slots A D H U θ ∧
      cost A D J U V θ g H X n M ≤ 4*H * ((J.card:ℝ)^2 / (U * θ^J.card)) := by
  have hK := card_pos.mpr h.hk
  have hM := h.hm
  have hH := h.pos
  obtain ⟨M,hm,hc,hs⟩ := exists_mask hθ hθ' _ (fun M _ =>
    sum_nonneg fun i _ => mul_nonneg (W_nonneg ..) (sq_nonneg _)) (by positivity)
    (by positivity) (avg_cost h hg hU hθ hθ' V X n)
    (mul_le_mul_of_nonneg_right (eligible_card_le h.hQ h.hA h.hD h.hd hU h.hH n) hθ.le)
  exact ⟨M, hm.trans (filter_subset _ _), Nat.le_floor hs, hc.trans_eq (by ring)⟩

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Public
/-! # Public data for a finite exterior prediction

At fixed d one residue and one cut in the list of centers suffice for each
residue or time test. The sign tests use ordinary integer sites, including
negative offsets. This argument works exactly on the finite integer grid.
-/

noncomputable section
open Filter Finset ArrayChowla.Law
noncomputable section
namespace ArrayChowla.Sample

def signAt {K : ℕ} (code : ℕ → ℕ → Fin K) (X n : ℕ) (j : ℤ) : Fin K :=
  code X ((n:ℤ) + j).toNat

def PublicAt {K : ℕ} (code : ℕ → ℕ → Fin K) (J : Finset ℚ) (g : Obs) (r : ℕ) : Prop :=
  ∀ H d : ℕ, 0 < d → d ≤ H → Clears J d →
    ∃ N : ℕ, ∃ label : ℕ → ℕ → Fin ((H+1)^r),
      ∀ X n Y m i : ℕ, N ≤ X → N ≤ Y → i < H → d ∣ n+i → d ∣ m+i →
        label X n = label Y m →
        (∀ j ∈ queries J i d, signAt code X n j = signAt code Y m j) →
          g X ((n+i)/d) = g Y ((m+i)/d)

def Public (J : Finset ℚ) (g : Obs) (r : ℕ) : Prop :=
  ∃ K : ℕ, ∃ code : ℕ → ℕ → Fin K, PublicAt code J g r

variable {J : Finset ℚ} {g : Obs}

private theorem cut_mem {H i : ℕ} {P : ℕ → Prop} [DecidablePred P] (hi : i < H)
    (h : ∀ i j, i ≤ j → P j → P i) :
    P i ↔ i < ((range H).filter P).card := by
  constructor
  · intro hp
    have sub : range (i+1) ⊆ (range H).filter P := fun j hj =>
      mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hi),
        h j i (Nat.le_of_lt_succ (mem_range.mp hj)) hp⟩
    simpa only [card_range, Nat.succ_le_iff] using card_le_card sub
  · contrapose!
    intro hp
    have sub : (range H).filter P ⊆ range i := by
      intro j hj
      exact mem_range.mpr (lt_of_not_ge fun he => hp (h i j he (mem_filter.mp hj).2))
    simpa using card_le_card sub

private theorem threshold_public (J : Finset ℚ) (a b : ℕ) (c : ℤ) :
    Public J (fun X n => if (a:ℤ)*n ≤ (b:ℤ)*X+c then 1 else 0) 1 := by
  refine ⟨1, fun _ _ => 0, ?_⟩
  intro H d _ _ _
  let P := fun (X n i : ℕ) => (a:ℤ)*((n+i)/d : ℕ) ≤ (b:ℤ)*X+c
  have down (X n i j : ℕ) (h : i ≤ j) (hp : P X n j) : P X n i := by
    apply le_trans _ hp
    exact mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.add_le_add_left h n))) (by omega)
  let C := fun X n => ((range H).filter (P X n)).card
  have hc (X n : ℕ) : C X n < (H+1)^1 := by
    rw [pow_one]
    exact Nat.lt_succ_of_le ((card_filter_le ..).trans_eq (card_range H))
  refine ⟨0, fun X n => ⟨C X n, hc X n⟩, ?_⟩
  intro X n Y m i _ _ hi _ _ he _
  have e : C X n = C Y m := congrArg Fin.val he
  have e' : P X n i ↔ P Y m i :=
    (cut_mem hi (down X n)).trans ((iff_of_eq (congrArg (i < ·) e)).trans
      (cut_mem hi (down Y m)).symm)
  exact if_congr e' rfl rfl

private theorem residue_public (J : Finset ℚ) (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
    Public J (fun _ n => F (n % q)) (q+1) := by
  refine ⟨1, fun _ _ => 0, ?_⟩
  intro H d hd hdH _
  have hb : d*q ≤ (H+1)^(q+1) := by
    have hq' : q ≤ (H+1)^q := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ, Nat.mul_comm d]
    exact Nat.mul_le_mul hq' (by omega)
  refine ⟨0, fun _ n => ⟨n % (d*q), (Nat.mod_lt _ (Nat.mul_pos hd hq)).trans_le hb⟩, ?_⟩
  intro _ n _ m i _ _ _ _ _ he _
  have e : n % (d*q) = m % (d*q) := congrArg Fin.val he
  apply congrArg F
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    ← Nat.mod_add_mod, e, Nat.mod_add_mod]

private theorem nat_mul_toNat (d : ℕ) (u : ℤ) :
    ((d : ℤ) * u).toNat = d * u.toNat := by
  rcases le_total 0 u with hu | hu
  · rw [Int.toNat_mul (Int.natCast_nonneg _) hu, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos hu, Nat.mul_zero,
        Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hu)]


private theorem sign_expand {d i n a : ℕ} {c : ℤ} {y : ℕ → ℝ}
    (hd' : ∀ n, y (d*n) = L d * y n) (ha' : ∀ n, y (a*n) = L a * y n)
    (hc : (c:ℚ)/a ∈ J) (ha : 0 < a) (h : Clears J d) (hd : d ∣ n+i) :
    L d * y ((a:ℤ) * ((n+i)/d : ℕ) + c).toNat =
      L a * y ((n:ℤ) + ((i:ℤ) + offset d ((c:ℚ)/a))).toNat := by
  have e : (d:ℤ)*c = (a:ℤ)*offset d ((c:ℚ)/a) := by
    have hq : (d:ℚ)*c = (a:ℚ)*(offset d ((c:ℚ)/a):ℚ) := by
      rw [h _ hc, mul_left_comm, mul_div_cancel₀ _ (by positivity : (a:ℚ) ≠ 0)]
    exact_mod_cast hq
  have eq : (d:ℤ) * ((a:ℤ)*((n+i)/d : ℕ) + c) =
      (a:ℤ) * ((n:ℤ) + (i + offset d ((c:ℚ)/a))) := by
    rw [mul_add, mul_left_comm (d:ℤ), ← Int.natCast_mul, Nat.mul_div_cancel' hd,
      Int.natCast_add, e]
    ring
  rw [← hd', ← ha', ← nat_mul_toNat, ← nat_mul_toNat, eq]

theorem public_of_reads (hg : Reads J g) : ∃ r, Public J g r := by
  induction hg with
  | const a =>
    refine ⟨0, 1, fun _ _ => 0, fun _ _ _ _ _ => ⟨0, fun _ _ => ⟨0, by simp⟩, ?_⟩⟩
    intros
    rfl
  | residue q hq F => exact ⟨_, residue_public J q hq F⟩
  | threshold a b c => exact ⟨_, threshold_public J a b c⟩
  | sign y hy a c ha hc =>
    classical
    let S := hy.finite.toFinset
    have mem (X n : ℕ) : y X n ∈ S :=
      (hy.finite.mem_toFinset).mpr ⟨(X,n),rfl⟩
    let code := fun X n => S.equivFin ⟨y X n,mem X n⟩
    refine ⟨0,S.card,code, fun H d hd _ hs => ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hy.scale d hd).and (hy.scale a ha))
    refine ⟨N,fun _ _ => ⟨0, by simp⟩,?_⟩
    intro X n Y m i hX hY _ hn hm _ he
    have hL : L d ≠ 0 := Int.cast_ne_zero.mpr (ArithmeticFunction.liouville_ne_zero hd.ne')
    apply mul_left_cancel₀ hL
    rw [sign_expand (hN X hX).1 (hN X hX).2 hc ha hs hn,
      sign_expand (hN Y hY).1 (hN Y hY).2 hc ha hs hm]
    exact congrArg (L a * ·) (congrArg Subtype.val
      (S.equivFin.injective (he _ (mem_image.mpr ⟨_,hc,rfl⟩))))
  | map _ F ih =>
    obtain ⟨r,K,c,hr⟩ := ih
    refine ⟨r,K,c, fun H d hd hH hc => ?_⟩
    obtain ⟨N,p,hp⟩ := hr H d hd hH hc
    exact ⟨N,p, fun X n Y m i hx hy hi hn hm he hs =>
      congrArg F (hp X n Y m i hx hy hi hn hm he hs)⟩
  | map₂ _ _ F ih ig =>
    obtain ⟨r,K,c,hr⟩ := ih
    obtain ⟨s,K',c',hs⟩ := ig
    let w := Fintype.equivFin (Fin K × Fin K')
    refine ⟨r+s, _, fun X n => w (c X n, c' X n), fun H d hd hH hc => ?_⟩
    obtain ⟨N,p,hp⟩ := hr H d hd hH hc
    obtain ⟨N',q,hq⟩ := hs H d hd hH hc
    let e : (Fin ((H+1)^r) × Fin ((H+1)^s)) ≃ Fin ((H+1)^(r+s)) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add])
    refine ⟨max N N',fun X n => e (p X n, q X n), ?_⟩
    intro X n Y m i hx hy hi hn hm he hsign
    have h₁ := congrArg Prod.fst (e.injective he)
    have h₂ := congrArg Prod.snd (e.injective he)
    exact congrArg₂ F
      (hp X n Y m i (max_le_iff.mp hx).1 (max_le_iff.mp hy).1 hi hn hm h₁
        fun j hj => congrArg Prod.fst (w.injective (hsign j hj)))
      (hq X n Y m i (max_le_iff.mp hx).2 (max_le_iff.mp hy).2 hi hn hm h₂
        fun j hj => congrArg Prod.snd (w.injective (hsign j hj)))

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Error
/-! # Approximation error in the ordinary cutoff law

The loss from missing a required site is charged to the discarded term
itself. For all other terms we compare the fixed predictor on the shorter
initial segment to the signed dilation of a high-accuracy predictor.
-/

noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Divisors
noncomputable section
namespace ArrayChowla.Sample

def miss (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (d : ℕ) (z : ℤ) : ℝ :=
  if (U ≤ w A z ∧ w A z ≤ V) ∧ (∀ s ∈ J, U ≤ wPlus A D (z + offset d s))
    then 0 else 1

def discarded (u : Cut) (b : ℕ) (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) : ℝ :=
  ∑ d ∈ A, I u b (fun _ n => miss A D J U V d ((d:ℤ)*n))

private def charge (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (f g : Obs)
    (d : ℕ) : Obs :=
  fun X n => if d ∣ n then
    (f X n - value g X n d)^2 + miss A D J U V d n else 0

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H B b : ℕ}
  {U V δ ε : ℝ} {f g : Obs} {u : Cut}

theorem bdd_W (A : Finset ℕ) (U V : ℝ) : Bdd fun _ n => W A U V n := by
  refine ⟨A.card / mass A, fun X n => ?_⟩
  rw [abs_of_nonneg (W_nonneg ..)]
  exact (W_le ..).trans (div_le_div_of_nonneg_right (w_le_card ..) (mass_nonneg _))

private theorem bdd_miss (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (d : ℕ) :
    Bdd fun _ n => miss A D J U V d n := by
  refine ⟨1, fun _ _ => ?_⟩
  dsimp only [miss]
  split <;> simp

private theorem bdd_charge (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ)
    (hf : UnitBound f) (hg : UnitBound g) (d : ℕ) :
    Bdd (charge A D J U V f g d) := by
  have hv : UnitBound (fun X n => value g X n d) := fun X n => abs_value hg X n d
  obtain ⟨C, hc⟩ := (hf.bdd.sub hv.bdd).sq.add (bdd_miss A D J U V d)
  refine ⟨max C 0, fun X n => ?_⟩
  unfold charge
  split
  · exact (hc X n).trans (le_max_left ..)
  · rw [abs_zero]; exact le_max_right ..

private theorem charge_nonneg (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ)
    (f g : Obs) (d X n : ℕ) : 0 ≤ charge A D J U V f g d X n := by
  unfold charge miss
  split
  · exact add_nonneg (sq_nonneg _) (by split <;> simp)
  · exact le_rfl

private theorem mean_error (T : Finset ℕ) (x : ℝ) (v : ℕ → ℝ)
    (w : ℝ) (hc : (T.card:ℝ) = w) (hw : 0 < w) :
    w * (x - (∑ d ∈ T, v d) / w)^2 ≤ ∑ d ∈ T, (x - v d)^2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun d => x - v d)
  simp only [one_mul, one_pow, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, mul_one] at e
  rw [show x - (∑ d ∈ T, v d) / w = (w*x - ∑ d ∈ T, v d) / w by field_simp,
    div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left e hw.le]

private theorem error_point (h : Setup A D J Q H) (hf : UnitBound f)
    (hU : 0 < U) (V : ℝ) (g : Obs) (X n : ℕ) :
    W A U V n * (f X n - clean A D J U g X n)^2 ≤
      (mass A)⁻¹ * ∑ d ∈ A, charge A D J U V f g d X n := by
  unfold W
  split
  next hn =>
    let T := divisors A n
    let v := fun d => if ∀ s ∈ J, U ≤ wPlus A D ((n:ℤ) + offset d s)
      then value g X n d else 0
    have he : clean A D J U g X n = (∑ d ∈ T, v d) / w A n := by
      simp only [clean, kept, sum_filter, v, T]
    rw [he, div_eq_mul_inv, mul_comm (w A n), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.hm.le)
    apply (mean_error T (f X n) v _ (divisors_card A n) (hU.trans_le hn.1)).trans
    dsimp only [T, divisors, charge]
    rw [← sum_filter]
    apply sum_le_sum
    intro d _
    simp only [v, miss, hn, true_and]
    split
    · simp
    next =>
      have hsq : (f X n)^2 ≤ 1 := by
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hf X n) 2
      rw [sub_zero]
      exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))
  next =>
    rw [zero_mul]
    exact mul_nonneg (inv_nonneg.mpr h.hm.le)
      (sum_nonneg fun d _ => charge_nonneg ..)

private theorem I_charge (h : Setup A D J Q H) (hf : Fit u B f δ)
    (hg : Fit u b g ε) (hB : 2*Q*b ≤ B)
    (U V : ℝ) (d : ℕ) (hd : d ∈ A) :
    I u (Q*b) (charge A D J U V f g d) ≤
      2*(δ+ε) + I u b (fun _ n => miss A D J U V d ((d:ℤ)*n)) := by
  have hp := h.divpos hd
  have hdb := (Nat.mul_le_mul_right b (h.hA d hd).2.le).trans hB
  let M : Obs := fun _ n => miss A D J U V d ((d:ℤ)*n)
  let F : Obs := fun X n => L d * f X (d*n)
  have hF : Fit u b F δ := (hf.restrict hdb).dilate hp
  have hm : Bdd M := by
    simpa only [Int.natCast_mul] using
      (bdd_miss A D J U V d).comp (fun n => d*n)
  refine (I_prefix u (Nat.mul_le_mul_right b (h.hA d hd).1)
    (bdd_charge A D J U V hf.bound hg.bound d) (charge_nonneg A D J U V f g d)).trans ?_
  change I u (d*b) (fun X n => if d ∣ n then
    (f X n - value g X n d)^2 + miss A D J U V d n else 0) ≤ _
  rw [I_dilate u b (fun X n => (f X n - value g X n d)^2 + miss A D J U V d n) hp]
  have e (X n : ℕ) : (f X (d*n) - value g X (d*n) d)^2 = (F X n - g X n)^2 := by
    rw [value, Nat.mul_div_cancel_left _ hp]
    have eq : L d * (f X (d*n) - L d * g X n) = F X n - g X n := by
      rw [mul_sub, ← mul_assoc, ← sq, L_sq hp, one_mul]
    rw [← eq, mul_pow, L_sq hp, one_mul]
  simp only [e, Int.natCast_mul]
  rw [I_add u b (hF.bound.bdd.sub hg.bound.bdd).sq hm]
  exact add_le_add_left (hF.sqerr_le hg) _

theorem card_le_mass (h : Setup A D J Q H) :
    (A.card:ℝ) ≤ 2*Q*mass A := by
  rw [mass, mul_sum]
  calc
    _ = ∑ _d ∈ A, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hp : 0 < (d:ℝ) := by exact_mod_cast h.divpos hd
      rw [← div_eq_mul_inv, one_le_div hp]
      exact_mod_cast (h.hA _ hd).2.le

theorem clean_error (h : Setup A D J Q H) (hf : Fit u B f δ)
    (hg : Fit u b g ε) (hB : 2*Q*b ≤ B) (hU : 0 < U) (V : ℝ) :
    I u (Q*b) (fun X n => W A U V n * (f X n - clean A D J U g X n)^2) ≤
      4*Q*(δ+ε) + discarded u b A D J U V / mass A := by
  have hc (d : ℕ) (_ : d ∈ A) := bdd_charge A D J U V hf.bound hg.bound d
  have he := (bdd_W A U V).mul
    (hf.bound.bdd.sub (unit_clean A D J U hg.bound).bdd).sq
  apply (I_mono u (Q*b) he ((bdd_const _).mul (bdd_sum A _ hc))
    (error_point h hf.bound hU V g)).trans
  rw [I_const_mul _ _ _ (bdd_sum A _ hc), I_sum _ _ _ _ hc]
  calc
    _ ≤ (mass A)⁻¹ * ∑ d ∈ A, (2*(δ+ε) +
        I u b (fun _ n => miss A D J U V d ((d:ℤ)*n))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (I_charge h hf hg hB U V))
        (inv_nonneg.mpr h.hm.le)
    _ = (mass A)⁻¹ * (A.card * (2*(δ+ε)) + discarded u b A D J U V) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, discarded]
    _ ≤ (mass A)⁻¹ * ((2*Q*mass A) * (2*(δ+ε)) + discarded u b A D J U V) := by
      have hr : 0 ≤ 2*(δ+ε) := mul_nonneg (by norm_num) (add_nonneg hf.nonneg hg.nonneg)
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (card_le_mass h) hr) _) (inv_nonneg.mpr h.hm.le)
    _ = _ := by
      have hm := h.hm
      field_simp
      ring

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Record
/-! # Counting possible descriptions

The public label records a residue and the fixed predictor's tests per
divisor. A list of bounded length records all sampled sites and their finite codes.
-/

noncomputable section
open Filter Finset ArrayChowla.Law ArrayChowla.Divisors
noncomputable section
namespace ArrayChowla.Sample

private abbrev ListCode (K H N : ℕ) := Fin N → Option (↥(sites H) × Fin K)

private theorem listCode_card {H K N : ℕ} (hk : K ≤ H) :
    Fintype.card (ListCode K H N) ≤ (9*H+1)^(2*N) := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, sites_card, Fintype.card_fin, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

variable {K : ℕ} {code : ℕ → ℕ → Fin K}

private def Listed {H N : ℕ} (a : ℤ → Fin K) (M : Finset ℤ) (l : ListCode K H N) : Prop :=
  ∀ j ∈ M, ∃ t : Fin N, ∃ p : ↥(sites H) × Fin K,
    l t = some p ∧ p.1.val = j ∧ p.2 = a j

private def Honest {H N : ℕ} (a : ℤ → Fin K) (M : Finset ℤ) (l : ListCode K H N) : Prop :=
  ∀ (t : Fin N) p, l t = some p → p.1.val ∈ M ∧ p.2 = a p.1.val

private theorem exists_list {M : Finset ℤ} {H N : ℕ} (hM : M ⊆ sites H)
    (hN : M.card ≤ N) (a : ℤ → Fin K) :
    ∃ l : ListCode K H N, Listed a M l ∧ Honest a M l := by
  let entry : M → ↥(sites H) × Fin K :=
    fun j => (⟨j.val,hM j.property⟩, a j.val)
  let l : ListCode K H N := fun t => if ht : t.val < M.card then
    some (entry (M.equivFin.symm ⟨t.val,ht⟩)) else none
  refine ⟨l, ?_, ?_⟩
  · intro j hj
    let z : M := ⟨j,hj⟩
    let t := M.equivFin z
    refine ⟨⟨t.val,t.isLt.trans_le hN⟩, entry z, ?_,rfl,rfl⟩
    dsimp only [l]
    rw [dite_eq_left t.isLt]
    exact congrArg (fun j => some (entry j)) (M.equivFin.symm_apply_apply z)
  · intro t p he
    unfold l at he
    split at he
    next ht =>
      have e := Option.some.inj he
      subst p
      exact ⟨(M.equivFin.symm ⟨t.val,ht⟩).property, rfl⟩
    next => contradiction


private theorem list_subset {H N : ℕ} {a b : ℤ → Fin K}
    {l : ListCode K H N} {M M' : Finset ℤ} (h : Listed a M l) (h' : Honest b M' l) :
    ∀ j ∈ M, j ∈ M' ∧ a j = b j := by
  intro j hj
  obtain ⟨t,p,hp,hj',hs⟩ := h j hj
  obtain ⟨ha,hb⟩ := h' t p hp
  exact ⟨hj' ▸ ha, hs.symm.trans (hb.trans (congrArg b hj'))⟩

private abbrev Table (A : Finset ℕ) (H r : ℕ) :=
  ↥A → Fin (H+1) × Fin ((H+1)^r)

private theorem table_card (A : Finset ℕ) (H r : ℕ) :
    Fintype.card (Table A H r) = (H+1)^((r+1)*A.card) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, pow_mul, pow_succ']

private theorem small_range {κ α : Type*} [Fintype κ]
    (p : ℕ → ℕ → κ) (f : ℕ → ℕ → α)
    (h : ∀ X n Y m, p X n = p Y m → f X n = f Y m) :
    ∃ B : Finset α, (∀ X n, f X n ∈ B) ∧ (∀ a ∈ B, ∃ X n, f X n = a) ∧
      B.card ≤ Fintype.card κ := by
  classical
  have rep (j : κ) : ∃ y : ℕ × ℕ, (∃ X n, p X n = j) → p y.1 y.2 = j := by
    by_cases hj : ∃ X n, p X n = j
    · obtain ⟨X,n,e⟩ := hj
      exact ⟨(X,n), fun _ => e⟩
    exact ⟨(0,0), fun he => (hj he).elim⟩
  choose y hy using rep
  refine ⟨univ.image (fun j => f (y j).1 (y j).2), ?_, ?_, card_image_le.trans_eq card_univ⟩
  · intro X n
    exact mem_image.mpr ⟨p X n, mem_univ _, h _ _ X n (hy _ ⟨X,n,rfl⟩)⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact ⟨_,_,rfl⟩


variable {A : Finset ℕ} {J : Finset ℚ} {D Q H N r : ℕ}
    {g : Obs} {θ U V : ℝ}

private theorem table_exists (h : Setup A D J Q H) (hp : PublicAt code J g r) :
    ∃ T : ℕ, ∃ p : ℕ → ℕ → Table A H r, ∀ X n Y m, T ≤ X → T ≤ Y → p X n = p Y m →
      ∀ i < H, divisors A (n+i) = divisors A (m+i) ∧
      ∀ d ∈ divisors A (n+i), (∀ j ∈ queries J i d, signAt code X n j = signAt code Y m j) →
        value g X (n+i) d = value g Y (m+i) d := by
  have le (d : A) : d.val ≤ H := (h.hA _ d.property).2.le.trans h.hH
  choose N l hl using fun d : A =>
    hp H d.val (h.divpos d.property) (le d) (h.clear d.property)
  let p : ℕ → ℕ → Table A H r := fun X n d =>
    (⟨n % d.val, (Nat.mod_lt _ (h.divpos d.property)).trans_le ((le d).trans (Nat.le_succ _))⟩,
      l d X n)
  let T := ∑ d : A, N d
  have hT (d : A) : N d ≤ T := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ d)
  refine ⟨T,p, ?_⟩
  intro X n Y m hX hY he i hi
  have e (d : ℕ) (hd : d ∈ A) : d ∣ n+i ↔ d ∣ m+i := by
    have ep : n % d = m % d :=
      congrArg (fun z => z.1.val) (congrFun he ⟨d,hd⟩)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      ← Nat.mod_add_mod, ep, Nat.mod_add_mod]
  refine ⟨filter_congr e, ?_⟩
  intro d hd hj
  obtain ⟨hdA,hdn⟩ := mem_filter.mp hd
  have ee := hl ⟨d,hdA⟩ X n Y m i ((hT _).trans hX) ((hT _).trans hY) hi hdn ((e d hdA).mp hdn)
    (congrArg Prod.snd (congrFun he ⟨d,hdA⟩)) hj
  exact congrArg (L d * ·) ee

private theorem word_range (h : Setup A D J Q H) (hp : PublicAt code J g r) (hk : K ≤ H) (θ : ℝ)
    (M : ℕ → ℕ → Finset ℤ) (hM : ∀ X n, M X n ⊆ sites H ∧ (M X n).card ≤ N) :
    ∃ T : ℕ, ∃ B : Finset (Fin H → ℝ),
      (∀ X n, (fun i : Fin H => word A J θ g (max T X) n (M (max T X) n) i) ∈ B) ∧
      (∀ v ∈ B, ∀ i, |v i| ≤ 1) ∧
      B.card ≤ (H+1)^((r+1)*(2*Q)) * (9*H+1)^(2*N) := by
  obtain ⟨T,p,hp'⟩ := table_exists h hp
  choose l hl hh using fun X n => exists_list (hM X n).1 (hM X n).2 (signAt code X n)
  let P := fun X n => (p X n, l X n)
  let f := fun X n (i : Fin H) => word A J θ g X n (M X n) i
  have hc (X n Y m : ℕ) (hx : T ≤ X) (hy : T ≤ Y) (he : P X n = P Y m) : f X n = f Y m := by
    have el : l X n = l Y m := congrArg Prod.snd he
    have hs := list_subset (hl X n) (el.symm ▸ hh Y m)
    have hs' := list_subset (hl Y m) (el ▸ hh X n)
    have eM : M X n = M Y m :=
      Subset.antisymm (fun j hj => (hs j hj).1) (fun j hj => (hs' j hj).1)
    funext i
    obtain ⟨e,ev⟩ := hp' X n Y m hx hy (congrArg Prod.fst he) i i.isLt
    dsimp only [f, word]
    rw [← divisors_card, ← divisors_card, ← e, ← eM]
    congr 2
    refine sum_congr rfl fun d hd => ?_
    by_cases eq : queries J i d ⊆ M X n
    · rw [ev d hd (fun j hj => (hs j (eq hj)).2)]
    · simp only [probe, hit, ite_eq_right eq, zero_div, mul_zero]
  obtain ⟨B,hB,hv,hc'⟩ := small_range (fun X => P (max T X))
    (fun X => f (max T X)) (fun X n Y m => hc _ _ _ _ (le_max_left ..) (le_max_left ..))
  refine ⟨T,B,hB,?_,hc'.trans ?_⟩
  · intro v hmem i
    obtain ⟨X,n,rfl⟩ := hv _ hmem
    exact abs_word ..
  · have ha : A ⊆ range (2*Q) := fun _ hd => mem_range.mpr (h.hA _ hd).2
    rw [Fintype.card_prod, table_card]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _
      ((card_le_card ha).trans_eq (card_range _)))) (listCode_card hk)

/-- The code length is uniform in the input stage. The pointwise error
bound holds at all sites once the stage reaches the dilation thresholds. -/
theorem sparse_dictionary (h : Setup A D J Q H) (hg : UnitBound g)
    (hp : PublicAt code J g r) (hk : K ≤ H)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) :
    ∃ B : Finset (Fin H → ℝ), ∃ a : ℕ → ℕ → Fin H → ℝ,
      (∀ X n, a X n ∈ B) ∧ (∀ v ∈ B, ∀ i, |v i| ≤ 1) ∧
      B.card ≤ (H+1)^((r+1)*(2*Q)) * (9*H+1)^(2*slots A D H U θ) ∧
      ∀ᶠ X in atTop, ∀ n, (∑ i : Fin H, W A U V (n+i:ℕ) *
        (clean A D J U g X (n+i) - a X n i)^2) ≤
          4*H * ((J.card:ℝ)^2 / (U * θ^J.card)) := by
  choose M hM hN he using sparse_choice h hg hU hθ hθ' V
  obtain ⟨T,B,hB,hv,hc⟩ := word_range h hp hk θ M (fun X n => ⟨hM X n,hN X n⟩)
  refine ⟨B,fun X n i => word A J θ g (max T X) n (M (max T X) n) i,hB,hv,hc,?_⟩
  filter_upwards [eventually_ge_atTop T] with X hX n
  rw [max_eq_right hX]
  have e := he X n
  unfold cost at e
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Start
/-! # A finite-parameter version of the initial dictionary theorem -/

noncomputable section
open Filter Finset ArrayChowla.Law ArrayChowla.Divisors
noncomputable section
namespace ArrayChowla.Sample

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H B b r : ℕ}
    {f g : Obs} {θ U V δ ε η : ℝ} {u : Cut}

def risk (u : Cut) (b H : ℕ) (f : Obs) (W₀ : ℕ → ℝ)
    (a : ℕ → ℕ → Fin H → ℝ) : ℝ :=
  I u b (fun X n => ∑ i : Fin H, W₀ (n+i) * (f X (n+i) - a X n i)^2)

private theorem risk_le (u : Cut) (b : ℕ) (hf : UnitBound f) (hg : UnitBound g)
    (A : Finset ℕ) (U V : ℝ) (a : ℕ → ℕ → Fin H → ℝ)
    (ha : ∀ X n i, |a X n i| ≤ 1) (e : ℝ)
    (he : ∀ᶠ X in atTop, ∀ n, (∑ i : Fin H, W A U V (n+i:ℕ) * (g X (n+i) - a X n i)^2) ≤ e) :
    risk u b H f (fun n => W A U V n) a ≤
      2*H * I u b (fun X n => W A U V n * (f X n - g X n)^2) + b * (2*e) := by
  let E : Obs := fun X n => W A U V n * (f X n - g X n)^2
  let T := fun (i : Fin H) (X n : ℕ) => E X (n+i)
  let Z := fun (i : Fin H) (X n : ℕ) => W A U V (n+i:ℕ) * (f X (n+i) - a X n i)^2
  have hE : Bdd E := (bdd_W A U V).mul (hf.bdd.sub hg.bdd).sq
  have hT (i : Fin H) (_ : i ∈ univ) : Bdd (T i) := hE.comp (· + i.val)
  have hZ (i : Fin H) (_ : i ∈ univ) : Bdd (Z i) :=
    ((bdd_W A U V).comp (· + i.val)).mul
      ((hf.bdd.comp (· + i.val)).sub ⟨1, fun X n => ha X n i⟩).sq
  refine (I_eventually_le u b (bdd_sum univ Z hZ)
      (((bdd_const 2).mul (bdd_sum univ T hT)).add (bdd_const (2*e))) ?_).trans_eq ?_
  · filter_upwards [he] with X heX n
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left (heX n) (by norm_num : (0:ℝ) ≤ 2)) _)
    dsimp only [Z,T,E]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hs (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
      nlinarith only [sq_nonneg (x + z - 2*y)]
    apply (mul_le_mul_of_nonneg_left (hs _ (g X (n+i)) _) (W_nonneg ..)).trans_eq
    ring
  · rw [I_add _ _ ((bdd_const 2).mul (bdd_sum univ T hT)) (bdd_const _),
      I_const_mul _ _ _ (bdd_sum univ T hT), I_const, I_sum _ _ _ _ hT]
    have eT (i : Fin H) : I u b (T i) = I u b E := I_shift _ _ hE i.val
    simp only [eT, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, E]
    ring

/-- The chosen dictionary works against every sufficiently accurate fit,
even if the fit on the larger initialSegment was chosen after the dictionary. -/
theorem finite_start {K : ℕ} {code : ℕ → ℕ → Fin K} (h : Setup A D J Q H) (hg : Fit u b g ε) (hp : PublicAt code J g r) (hk : K ≤ H)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) :
    ∃ book : Finset (Fin H → ℝ), ∃ a : ℕ → ℕ → Fin H → ℝ,
      (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
      book.card ≤ (H+1)^((r+1)*(2*Q)) * (9*H+1)^(2*slots A D H U θ) ∧
      ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2*Q*b ≤ B →
        risk u (Q*b) H f (fun n => W A U V n) a ≤
          2*H*(4*Q*(δ+ε) + discarded u b A D J U V / mass A) +
          Q*b * (8*H * ((J.card:ℝ)^2 / (U * θ^J.card))) := by
  obtain ⟨book,a,hm,hw,hc,he⟩ := sparse_dictionary h hg.bound hp hk hU hθ hθ' V
  refine ⟨book,a,hm,hw,hc,?_⟩
  intro f δ B hf hB
  refine (risk_le u (Q*b) hf.bound (unit_clean A D J U hg.bound) A U V a
    (fun X n => hw _ (hm X n)) _ he).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (clean_error h hf hg hB hU V) (by positivity))
    (le_of_eq (by push_cast; ring))

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Scale
/-! # Scales for the initial word count -/

noncomputable section
open Filter Real Finset ArrayChowla.Divisors
noncomputable section
namespace ArrayChowla.Sample

def growth (t : ℝ) (Q : ℕ) : ℝ := exp (t * log (log Q)^2)

def allowance (Q : ℕ) : ℝ := (log Q)^(1/5:ℝ) * log (log Q)

theorem growth_pos (t : ℝ) (Q : ℕ) : 0 < growth t Q := exp_pos _

theorem growth_neg (t : ℝ) (Q : ℕ) : growth (-t) Q = (growth t Q)⁻¹ := by
  rw [growth, growth, neg_mul, exp_neg]

theorem growth_add (t s : ℝ) (Q : ℕ) : growth (t+s) Q = growth t Q * growth s Q := by
  rw [growth, growth, growth, add_mul, exp_add]

theorem growth_mul (t : ℝ) (Q k : ℕ) : growth ((k:ℝ)*t) Q = (growth t Q)^k := by
  rw [growth, growth, mul_assoc, exp_nat_mul]

theorem log_atTop : Tendsto (fun Q : ℕ => log Q) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem iterLog_atTop : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

theorem growth_eventually {t : ℝ} (ht : 0 < t) (C : ℝ) :
    ∀ᶠ Q : ℕ in atTop, C ≤ growth t Q := by
  exact ((tendsto_exp_atTop.comp (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp iterLog_atTop).const_mul_atTop
    ht))).eventually_ge_atTop C

theorem mask_eventually {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, growth (-t) Q < 1 := by
  filter_upwards [iterLog_atTop.eventually_gt_atTop 0] with Q hQ
  rw [growth, exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (by positivity)

theorem log_le_growth {t C : ℝ} (ht : 0 < t) (hc : 0 < C) :
    ∀ᶠ Q : ℕ in atTop, C * log Q ≤ growth t Q := by
  filter_upwards [iterLog_atTop.eventually_ge_atTop 1, log_atTop.eventually_gt_atTop 0,
    iterLog_atTop.eventually_ge_atTop (log C),
    (iterLog_atTop.const_mul_atTop ht).eventually_ge_atTop 2] with Q hu hL hC hm
  rw [growth, ← log_le_iff_le_exp (mul_pos hc hL), log_mul hc.ne' hL.ne']
  nlinarith only [hC, mul_le_mul_of_nonneg_right hm (zero_le_one.trans hu)]

private theorem allowance_small :
    ∀ᶠ Q : ℕ in atTop, allowance Q ≤ log Q / 4 := by
  have small := isLittleO_log_rpow_atTop (show (0:ℝ) < 4/5 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (show (0:ℝ) < 1/4 by norm_num))] with Q hL h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at h
  unfold allowance
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.rpow_pos_of_pos hL _).le).trans_eq
  rw [mul_left_comm, ← Real.rpow_add hL]
  norm_num
  ring

theorem growth_le_allowance {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, log (growth t Q) ≤ allowance Q := by
  have small := isLittleO_log_rpow_atTop (show (0:ℝ) < 1/5 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0, iterLog_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (inv_pos.mpr ht))] with Q hL hu hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at hs
  rw [growth, log_exp, allowance, sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu.le
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) ht.le).trans_eq
  rw [mul_inv_cancel_left₀ ht.ne']

/-- The public label is negligible after multiplication by the cap. -/
theorem public_eventually {t C : ℝ} (ht : 0 < t) (hc : 0 < C) :
    ∀ᶠ Q : ℕ in atTop, ∀ B : ℝ, 0 < B → log B ≤ 2*allowance Q →
      C * log Q * B * growth t Q ≤ Q := by
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually_ge_atTop (8*log C), allowance_small,
    growth_le_allowance ht, eventually_gt_atTop (0:ℕ),
    log_atTop.eventually (Real.isLittleO_log_id_atTop.bound
      (show (0:ℝ) < 1/8 by norm_num))] with Q hL hC ha hg hQ₀ hl
  intro B hB hb
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast hQ₀
  have hpos := growth_pos t Q
  apply (Real.log_le_log_iff (by positivity) hQ).mp
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (by positivity) hB.ne',
    Real.log_mul hc.ne' hL.ne']
  rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hL] at hl
  linarith only [hC,ha,hg,hb,hl,le_abs_self (log (log Q))]

private theorem mass_le_two {A : Finset ℕ} {D J Q H} (h : Setup A D J Q H) :
    mass A ≤ 2 := by
  have sub : A ⊆ range (2*Q) := fun d hd => mem_range.mpr (h.hA d hd).2
  have hc : (A.card:ℝ) ≤ 2*Q := by exact_mod_cast (card_le_card sub).trans_eq (card_range _)
  have hp : (0:ℝ) < Q := by exact_mod_cast h.hQ
  apply (sum_le_card_nsmul A (fun d : ℕ => (d:ℝ)⁻¹) ((Q:ℝ)⁻¹) (fun d hd =>
    by simpa only [one_div] using one_div_le_one_div_of_le hp (Nat.cast_le.mpr (h.hA d hd).1))).trans
  rw [nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hp]
  exact hc

theorem cap_eventually {t : ℝ} (ht : 0 < t) :
    ∀ᶠ Q : ℕ in atTop, ∀ A D J H, Setup A D J Q H →
      log (1 / mass A) ≤ allowance Q →
      1 ≤ growth t Q / mass A ∧ log (growth t Q / mass A) ≤ 2*allowance Q := by
  filter_upwards [growth_le_allowance ht, growth_eventually ht 2] with Q hL hG
  intro A D J H h hm
  refine ⟨(one_le_div h.hm).mpr ((mass_le_two h).trans hG), ?_⟩
  rw [log_div one_ne_zero h.hm.ne', log_one] at hm
  rw [log_div (growth_pos ..).ne' h.hm.ne']
  linarith only [hm,hL]

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Budget
/-! # Logarithmic size of the initial dictionary -/

noncomputable section
open Filter Real Finset ArrayChowla.Divisors
noncomputable section
namespace ArrayChowla.Sample

variable {Q N s r : ℕ} {t l τ c : ℝ}

private theorem log_coords (hQ : 10 ≤ Q) :
    log (9*(Q:ℝ)^2+1) ≤ 3 * log Q := by
  have hq : 10 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have h : 0 < (Q:ℝ) := by linarith
  calc
    _ ≤ log ((Q:ℝ)^3) := by
      apply log_le_log (by positivity)
      nlinarith only [show 1 ≤ (Q:ℝ)^2 by nlinarith, mul_le_mul_of_nonneg_right hq (sq_nonneg (Q:ℝ))]
    _ = _ := by rw [Real.log_pow]; norm_num

private theorem log_count (hQ : 10 ≤ Q) (hN : 0 < N)
    (hb : N ≤ (Q^2+1)^((r+1)*(2*Q)) * (9*Q^2+1)^s) :
    log (2*(N:ℝ)) ≤ 9*((r:ℝ)+1)*Q * log Q + (s:ℝ) * 3 * log Q := by
  have h : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hL := Real.log_nonneg hq
  have hi : 2*N ≤ (9*Q^2+1)^(1+(r+1)*(2*Q)+s) := by
    rw [pow_add, pow_add, pow_one, mul_assoc]
    exact Nat.mul_le_mul (by nlinarith)
      (hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
  have he : (2*(N:ℝ)) ≤ (9*(Q:ℝ)^2+1)^(1+(r+1)*(2*Q)+s) := by exact_mod_cast hi
  apply (Real.log_le_log (by positivity) he).trans
  rw [log_pow]
  apply (mul_le_mul_of_nonneg_left (log_coords hQ) (Nat.cast_nonneg _)).trans
  push_cast
  have hc : 1 ≤ ((r:ℝ)+1)*Q := (le_mul_of_one_le_left h.le (by simp)).trans' hq
  linarith only [mul_le_mul_of_nonneg_right hc hL]

private theorem table_half (Q r : ℕ) {B : ℝ} (hB : 0 < B)
    (hc : 18*((r:ℝ)+1)*log Q*B*growth c Q ≤ Q) :
    9*((r:ℝ)+1)*Q * log Q ≤ (Q:ℝ)^2 / B * growth (-c) Q / 2 := by
  have hG := growth_pos c Q
  rw [growth_neg]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg Q)]

private theorem mask_half (Q D : ℕ) (A : Finset ℕ) (hm : 0 < mass A) (hL : 0 ≤ log Q)
    (hc : 24*(3*(D:ℝ)+1)*log Q ≤ growth (τ+l-t-c) Q) :
    (slots A D (Q^2) (growth l Q) (growth (-τ) Q):ℝ) * 6 * log Q ≤
      (Q:ℝ)^2 / (growth t Q / mass A) * growth (-c) Q / 2 := by
  have ht := growth_pos t Q
  have hl := growth_pos l Q
  have hτ := growth_pos τ Q
  have hτ' := growth_pos (-τ) Q
  have hG := growth_pos c Q
  unfold slots
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity)) (by norm_num : (0:ℝ) ≤ 6)) hL).trans
  rw [show τ+l-t-c = τ+l+(-t)+(-c) by ring, growth_add, growth_add, growth_add,
    growth_neg, growth_neg] at hc
  rw [growth_neg, growth_neg, Nat.cast_pow]
  field_simp at hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (Q:ℝ))]


theorem budget_eventually (r D : ℕ) (hc : 0 < c)
    (hgap : 0 < τ+l-t-c) :
    ∀ᶠ Q : ℕ in atTop, ∀ (A : Finset ℕ) (N : ℕ),
      0 < mass A → log (growth t Q / mass A) ≤ 2*allowance Q → 0 < N →
      N ≤ (Q^2+1)^((r+1)*(2*Q)) *
        (9*Q^2+1)^(2*slots A D (Q^2) (growth l Q) (growth (-τ) Q)) →
      log (2*(N:ℝ)) ≤ (Q:ℝ)^2 / (growth t Q / mass A) * growth (-c) Q := by
  filter_upwards [eventually_ge_atTop 10, log_atTop.eventually_ge_atTop 0,
    public_eventually hc (show (0:ℝ) < 18*((r:ℝ)+1) by positivity),
    log_le_growth hgap (show (0:ℝ) < 24*(3*(D:ℝ)+1) by positivity)] with Q hQ hL hp hs
  intro A N hm hB hN hn
  apply (log_count hQ hN hn).trans
  have e := table_half Q r (div_pos (growth_pos t Q) hm) (hp _ (div_pos (growth_pos t Q) hm) hB)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [e, mask_half Q D A hm hL hs]

theorem accuracy_eventually (k b : ℕ) {ε : ℝ} (hε : 0 < ε) (hgap : 0 < l-k*τ) :
    ∀ᶠ Q : ℕ in atTop, 8*b * ((k:ℝ)^2 / (growth l Q * growth (-τ) Q ^ k)) ≤ ε := by
  filter_upwards [growth_eventually hgap (8*b*(k:ℝ)^2/ε)] with Q hQ
  rw [← growth_mul, ← growth_add, mul_neg, ← sub_eq_add_neg, ← mul_div_assoc,
    div_le_iff₀ (growth_pos ..), mul_comm ε]
  exact (div_le_iff₀ hε).mp hQ

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Choice
/-! # Fixing the lower predictor and balancing the exponents -/

noncomputable section
open Filter Real Finset ArrayChowla.Divisors ArrayChowla.Law
noncomputable section
namespace ArrayChowla.Sample

variable {ε β : ℝ} {k : ℕ}

theorem exists_fixed (u : Cut) (b : ℕ) (hε : 0 < ε) :
    ∃ (g : Obs) (J : Finset ℚ) (r D : ℕ), Fit u b g (ε/32) ∧
      Public J g r ∧ 0 ∉ J ∧ J.Nonempty ∧ 0 < D ∧ Clears J D := by
  obtain ⟨g,hg⟩ := exists_fit u b (show 0 < ε/32 by positivity)
  obtain ⟨K,hK,hread⟩ := hg.ext
  let J := insert (1:ℚ) K
  have hJ : 0 ∉ J := by simpa [J] using disjoint_singleton_right.mp hK
  obtain ⟨r,hr⟩ := public_of_reads (hread.mono (subset_insert (1:ℚ) K))
  let D := ∏ s ∈ J, s.den
  have hD : 0 < D := prod_pos fun s _ => s.den_pos
  refine ⟨g,J,r,D,hg,hr,hJ,insert_nonempty ..,hD,?_⟩
  intro s hs
  obtain ⟨a,ha⟩ := dvd_prod_of_mem Rat.den hs
  have e : (D:ℚ)*s = (((a:ℤ) * s.num : ℤ):ℚ) := by
    rw [show D = s.den*a from ha, Nat.cast_mul, mul_comm (s.den:ℚ), mul_assoc,
      Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
  unfold offset
  rw [e, Int.floor_intCast]

theorem sites_eventually (J : Finset ℚ) :
    ∀ᶠ Q : ℕ in atTop, ∀ d : ℕ, d < 2*Q → ∀ s ∈ J, |(d:ℚ)*s| ≤ ((Q^2:ℕ):ℚ) := by
  have hs : ∀ᶠ Q : ℕ in atTop, ∀ s ∈ J, 2*|s| ≤ (Q:ℚ) :=
    J.eventually_all.mpr fun s _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hs] with Q h
  intro d hd s hsj
  have he : (d:ℚ) ≤ 2*Q := by exact_mod_cast hd.le
  rw [abs_mul, Nat.abs_cast, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right he (abs_nonneg s)).trans
  linarith only [mul_le_mul_of_nonneg_left (h s hsj) (Nat.cast_nonneg Q)]

theorem exponents (hβ : 0 < β) (hk : 0 < k) :
    ∃ γ τ c : ℝ, 0 < γ ∧ γ < β ∧ 0 < τ ∧ 0 < c ∧
      0 < τ + (β-γ) - (β+γ) - c ∧ 0 < β-γ-k*τ := by
  let τ := β / (4*k)
  have ht : 0 < τ := by unfold τ; positivity
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have e : (k:ℝ)*τ = β/4 := by unfold τ; field_simp
  have h₂ := mul_le_mul_of_nonneg_right h₁ ht.le
  refine ⟨τ/8,τ,τ/4,by positivity,?_,ht,by positivity,?_,?_⟩ <;>
    linarith only [ht,hβ,e,h₂]

def tolerance (ε : ℝ) (b : ℕ) : ℝ := ε / (8 * (b+1))

theorem tolerance_pos (hε : 0 < ε) (b : ℕ) : 0 < tolerance ε b := by
  unfold tolerance
  positivity

private theorem tolerance_mul (hε : 0 < ε) (b : ℕ) : tolerance ε b * b ≤ ε/8 := by
  apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (tolerance_pos hε b).le).trans_eq
  unfold tolerance
  field_simp

theorem finish_numeric {δ x μ y : ℝ} {b Q H : ℕ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hm : 0 < μ) (he : 8*(b:ℝ) * y ≤ ε/2)
    (hx : x ≤ tolerance ε b * b * Q * μ) :
    2*H*(4*Q*(δ+ε/32) + x / μ) + Q*b * (8*H*y) ≤
      (16*δ+ε) * Q * H := by
  have hQ := Nat.cast_nonneg (α := ℝ) Q
  have hH := Nat.cast_nonneg (α := ℝ) H
  have hs := ((div_le_iff₀ hm).mpr hx).trans
    (mul_le_mul_of_nonneg_right (tolerance_mul hε b) hQ)
  have hQH := mul_nonneg hQ hH
  linarith only [mul_le_mul_of_nonneg_right hs hH, mul_le_mul_of_nonneg_right he hQH,
    mul_nonneg hδ hQH]

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Initial
/-! # Initial short dictionary from divisor choices

The tolerance η controls the mass lost by truncation. The exponent c is
independent of η and of the precision of the later fit. The ordinary law
uses mass 1/X on each integer, so the unnormalized block error carries QH.
-/

noncomputable section
open Filter Real Finset ArrayChowla.Divisors ArrayChowla.Law
noncomputable section
namespace ArrayChowla.Sample

/-- The divisor estimate needed at a fixed exterior list. -/
def Supply : Prop :=
  ∀ (J : Finset ℚ) (D : ℕ), Clears J D → 0 < D →
    ∃ β : ℝ, 0 < β ∧ ∀ γ : ℝ, 0 < γ → γ < β → ∀ η : ℝ, 0 < η →
      ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
        (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ (∀ d ∈ A, D ∣ d) ∧
        0 < mass A ∧ log (1 / mass A) ≤ allowance Q ∧
        (∀ u b, discarded u b A D J (growth (β-γ) Q) (growth (β+γ) Q) ≤
          η*b*Q*mass A) ∧
        (∀ u b, I u b (fun _ n => w A n / mass A -
          W A (growth (β-γ) Q) (growth (β+γ) Q) n) ≤ η*b)

/-- The contents of an initial dictionary certificate at one scale. -/
def Initial (u : Cut) (b : ℕ) (ε c η : ℝ) (Q : ℕ) : Prop :=
  ∃ (A : Finset ℕ) (U V : ℝ) (book : Finset (Fin (Q^2) → ℝ))
      (a : ℕ → ℕ → Fin (Q^2) → ℝ),
    0 < Q ∧ (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ 0 < mass A ∧ 0 < U ∧ 0 < V ∧
    1 ≤ V / mass A ∧ log (V / mass A) ≤ 2*allowance Q ∧
    (∀ u' b', I u' b' (fun _ n => w A n / mass A - W A U V n) ≤ η*b') ∧
    (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
    log (2*(book.card:ℝ)) ≤ (Q:ℝ)^2 / (V / mass A) * growth (-c) Q ∧
    ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2*Q*b ≤ B →
      risk u (Q*b) (Q^2) f (fun n => W A U V n) a ≤
        (16*δ+ε) * Q * (Q:ℝ)^2


/-- The first saving in the number of words, with the entire second half of
the sampling argument uniform in the discarded-mass tolerance. -/
theorem initial_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q := by
  obtain ⟨g,J,r,D,hg,⟨K,code,hp⟩,hJ,hk,hD,hc⟩ := exists_fixed u b hε
  obtain ⟨β,hβ,ha⟩ := hs J D hc hD
  obtain ⟨γ,τ,c,hγ,hγ',hτ,hc',hsize,herror⟩ := exponents hβ (card_pos.mpr hk)
  refine ⟨c,hc',?_⟩
  intro η hη
  let ξ := min η (tolerance ε b)
  have hξ : 0 < ξ := lt_min hη (tolerance_pos hε b)
  filter_upwards [eventually_ge_atTop K, ha γ hγ hγ' ξ hξ, sites_eventually J, eventually_ge_atTop 2,
    mask_eventually hτ, cap_eventually (add_pos hβ hγ),
    budget_eventually r D hc' hsize,
    accuracy_eventually J.card b (half_pos hε) herror] with Q hK hA hsites hQ hθ hcap hbook herr
  obtain ⟨A,hr,hd,hm,hM,hbad,hlost⟩ := hA
  have h : Setup A D J Q (Q^2) :=
    ⟨by omega, by nlinarith, hD,hJ,hk,hr,hd,hm,hc, fun d had => hsites d (hr d had).2⟩
  obtain ⟨hV,hB⟩ := hcap A D J _ h hM
  obtain ⟨book,a,hmemb,hw,hnum,hrisk⟩ := finite_start h hg hp (hK.trans (by nlinarith))
    (growth_pos (β-γ) Q) (growth_pos _ _) hθ (growth (β+γ) Q)
  refine ⟨A, growth (β-γ) Q, growth (β+γ) Q, book, a, h.hQ, hr, hm, growth_pos ..,
    growth_pos .., hV, hB, ?_, hmemb, hw, hbook A book.card hm hB
      (card_pos.mpr ⟨_,hmemb 0 0⟩) hnum, ?_⟩
  · intro u' b'
    exact (hlost u' b').trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
  · intro f δ B hf hB'
    have he : discarded u b A D J (growth (β-γ) Q) (growth (β+γ) Q) ≤
        tolerance ε b * b * Q * mass A :=
      (hbad u b).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hm.le)
    rw [← Nat.cast_pow]
    exact (hrisk hf hB').trans (finish_numeric (H := Q^2) hε hf.nonneg hm herr he)

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Limit
/-! # Vanishing discarded mass and exact ordinary normalization -/

noncomputable section
open Filter Real Finset ArrayChowla.Divisors ArrayChowla.Law
open scoped Topology
noncomputable section
namespace ArrayChowla.Sample

/-- A vanishing sequence of tolerances for all sufficiently large Q,
keeping one fixed exponent in the logarithmic bound. -/
theorem vanishing {u : Cut} {b : ℕ} {ε c : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q) :
    ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q := by
  classical
  let tol := fun j : ℕ => 1 / ((j:ℝ)+1)
  let P := fun Q j : ℕ => Initial u b ε c (tol j) Q
  let r := fun Q => Nat.findGreatest (P Q) Q
  have he (j : ℕ) : ∀ᶠ Q in atTop, P Q j := h (tol j) (by unfold tol; positivity)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, he j] with Q hj hh
    exact Nat.le_findGreatest (P := P Q) hj hh
  refine ⟨fun Q => tol (r Q), fun _ => by unfold tol; positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr, ?_⟩
  filter_upwards [he 0] with Q hh
  exact Nat.findGreatest_spec (P := P Q) (Nat.zero_le _) hh

/-- A version of the initial dictionary assertion with a single o(1) term. -/
theorem vanishing_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q := by
  obtain ⟨c,hc,h⟩ := initial_of_supply hs u b hε
  exact ⟨c,hc,vanishing h⟩

variable {A : Finset ℕ} {Q : ℕ} {U V η : ℝ}

theorem I_weight (u : Cut) (b : ℕ) (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A)
    (he : I u b (fun _ n => w A n / mass A - W A U V n) ≤ η*b) :
    (1-η)*b ≤ I u b (fun _ n => W A U V n) ∧
      I u b (fun _ n => W A U V n) ≤ b := by
  have hw : Bdd fun _ n : ℕ => w A n := bdd_w A Nat.cast
  have heq : I u b (fun _ n => w A n * (mass A)⁻¹) = b := by
    rw [I_mul_const u b hw, I_w u b A (fun d hd => hQ.trans_le (ha d hd).1),
      mul_inv_cancel_right₀ hm.ne']
  simp only [div_eq_mul_inv] at he
  rw [I_sub _ _ (hw.mul (bdd_const _)) (bdd_W ..), heq] at he
  refine ⟨by linarith only [he], ?_⟩
  exact (I_mono _ _ (bdd_W ..) (hw.mul (bdd_const (mass A)⁻¹)) (fun X n => by
    simpa only [div_eq_mul_inv] using W_le A U V n)).trans_eq heq

theorem weight_period_mean (u : Cut) (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A)
    (he : I u 1 (fun _ n => w A n / mass A - W A U V n) ≤ η*1) :
    (1-η)*(2*Q).factorial ≤ ∑ n ∈ range (2*Q).factorial, W A U V n ∧
      (∑ n ∈ range (2*Q).factorial, W A U V n) ≤ (2*Q).factorial := by
  obtain ⟨hl,hr⟩ := I_weight u 1 hQ ha hm (η := η) (by simpa using he)
  have hp : ∀ x : ℕ, W A U V (x+(2*Q).factorial:ℕ) = W A U V x :=
    fun x => W_modEq hQ ha _ _ (by show _ % _ = _ % _; simp)
  have eq := I_period_mul u 1 _ (bdd_W A U V) hp
  rw [Nat.cast_one, one_mul] at eq
  rw [Nat.cast_one, mul_one] at hl
  rw [Nat.cast_one] at hr
  rw [← eq, mul_comm (1-η)]
  exact ⟨mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _),
    mul_le_of_le_one_right (Nat.cast_nonneg _) hr⟩

end ArrayChowla.Sample
end
end

-- Chowla.Sample.SeedScale
/-! # The two numerical bounds needed at the start of iteration -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample

def rho₀ (Q : ℕ) : ℝ := exp (-((log (log Q))^(19/10 : ℝ)))

def cap₀ (Q : ℕ) : ℝ := exp (exp (log (log Q) / 4))

theorem stage_cap_eventually :
    ∀ᶠ Q : ℕ in atTop, 2 * allowance Q ≤ exp (log (log Q) / 4) := by
  have small := isLittleO_log_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (show (0:ℝ) < 1/2 by norm_num))] with Q hL hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at hs
  have hl := (le_abs_self _).trans hs
  have e : exp (log (log Q) / 4) = (log Q)^(1/4:ℝ) := by
    rw [Real.rpow_def_of_pos hL]
    congr 1
    ring
  rw [e, show (1/4:ℝ) = 1/5 + 1/20 by norm_num, Real.rpow_add hL, allowance]
  linarith only [mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hL (1/5)).le]

theorem stage_budget_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Q : ℕ in atTop, growth (-c) Q ≤ rho₀ Q := by
  have hpow : Tendsto (fun Q : ℕ => (log (log Q)) ^ (1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).comp iterLog_atTop
  filter_upwards [iterLog_atTop.eventually_gt_atTop 0,
    (hpow.const_mul_atTop hc).eventually_ge_atTop 1] with Q hu he
  rw [growth, rho₀, exp_le_exp, neg_mul, neg_le_neg_iff]
  have e : log (log Q)^2 = (log (log Q))^(19/10:ℝ) * log (log Q)^(1/10:ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hu (19/10)).le]

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Schedule
/-! # Numerical schedule for the paired prime stages

Stage j starts at j = 0 and consumes the slots j k through (j+1) k − 1.
The upper envelopes for slot ranges are deterministic. They include the
constant in the elementary prime supply estimate.
-/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule

def u (Q : ℕ) : ℝ := log (log Q)
def m (Q : ℕ) : ℕ := ⌈100 * u Q⌉₊
def h (Q : ℕ) : ℕ := ⌈100 * log (u Q)⌉₊
def k (Q : ℕ) : ℕ := ⌈5 * log (u Q)⌉₊
def n (Q : ℕ) : ℕ := m Q * k Q

def v (Q i : ℕ) : ℝ :=
  if i < h Q * k Q then log (u Q)^10 else (n Q:ℝ)^6

def E (Q i : ℕ) : ℝ := u Q + 2 + ∑ t ∈ range i, 40 * v Q t

def X (Q i : ℕ) : ℝ := exp (exp (E Q i))

def cmp (Q j : ℕ) : ℝ :=
  if j < h Q then exp (5 * u Q) else exp (100 * (n Q:ℝ)^7)

def R (Q j : ℕ) : ℝ := (cmp Q j)^(k Q)

def B (Q : ℕ) (B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | j+1 => B Q B₀ j * (R Q j)^2

def g (Q j : ℕ) : ℝ := (u Q)^(19/10:ℝ) * (13/10:ℝ)^j
def rho (Q j : ℕ) : ℝ := exp (-(g Q j))
def theta (Q j : ℕ) : ℝ := exp (-(g Q j)/2)
def beta (Q : ℕ) : ℝ := ((2:ℝ)^(k Q))⁻¹
def L (Q : ℕ) : ℝ := (1 + 1/(n Q:ℝ)^2)^(k Q+1)

def early (Q : ℕ) : ℝ := 1 / (log (u Q))^2
def late (Q : ℕ) : ℝ := 1 / (u Q * log (u Q))
def slack (Q j : ℕ) : ℝ := if j < h Q then early Q else late Q

def e (Q : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => √(ε/128)
  | j+1 => L Q * (e Q ε j + 2 * √(√(exp (8 * k Q / v Q (j * k Q)) - 1))) +
      2 * √(beta Q) + √(√(8 * (L Q * beta Q * rho Q j * R Q j / theta Q j)))

theorem rho_zero (Q : ℕ) : rho Q 0 = rho₀ Q := by simp [rho,g,u,rho₀]
theorem B_zero (Q : ℕ) (B₀ : ℝ) : B Q B₀ 0 = B₀ := rfl
theorem B_succ (Q : ℕ) (B₀ : ℝ) (j : ℕ) :
    B Q B₀ (j+1) = B Q B₀ j * (R Q j)^2 := rfl
theorem g_succ (Q j : ℕ) : g Q (j+1) = g Q j * (13/10) := by
  rw [g, g, pow_succ, mul_assoc]

theorem E_succ (Q i : ℕ) : E Q (i+1) = E Q i + 40 * v Q i := by
  simp only [E, sum_range_succ, add_assoc]

theorem X_pos (Q i : ℕ) : 0 < X Q i := exp_pos _
theorem X_gt_one (Q i : ℕ) : 1 < X Q i := one_lt_exp_iff.mpr (exp_pos _)
theorem log_X (Q i : ℕ) : log (X Q i) = exp (E Q i) := log_exp _
theorem v_nonneg (Q i : ℕ) : 0 ≤ v Q i := by unfold v; split <;> positivity
theorem E_mono (Q : ℕ) : Monotone (E Q) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [E_succ]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (v_nonneg ..))

theorem X_mono (Q : ℕ) : Monotone (X Q) := fun _ _ h =>
  exp_le_exp.mpr (exp_le_exp.mpr (E_mono Q h))

theorem cmp_pos (Q j : ℕ) : 0 < cmp Q j := by unfold cmp; split <;> exact exp_pos _
theorem R_pos (Q j : ℕ) : 0 < R Q j := pow_pos (cmp_pos ..) _
theorem B_pos (Q : ℕ) {B₀ : ℝ} (hb : 0 < B₀) (j : ℕ) : 0 < B Q B₀ j := by
  induction j with
  | zero => exact hb
  | succ j ih => exact mul_pos ih (pow_pos (R_pos ..) _)
theorem rho_pos (Q j : ℕ) : 0 < rho Q j := exp_pos _
theorem theta_pos (Q j : ℕ) : 0 < theta Q j := exp_pos _
theorem beta_pos (Q : ℕ) : 0 < beta Q := by unfold beta; positivity
theorem L_ge_one (Q : ℕ) : 1 ≤ L Q := one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem u_atTop : Tendsto u atTop atTop := iterLog_atTop
theorem log_u_atTop : Tendsto (fun Q => log (u Q)) atTop atTop :=
  Real.tendsto_log_atTop.comp u_atTop

end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Sample.Ranges
/-! # Deterministic slot ranges -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule

structure Ranges (Q : ℕ) : Prop where
  hQ : 2 ≤ Q
  hn : 2 ≤ n Q
  hk : 1 ≤ k Q
  hv : ∀ i, 1 ≤ v Q i
  base : (2*(Q:ℝ))^2 ≤ X Q 0
  large : (200:ℝ)^4 ≤ X Q 0
  wide : 4096*(n Q:ℝ)^4 ≤ X Q 0
  next : ∀ i, X Q i * ((X Q i)^4)^(Real.exp (34*v Q i)) ≤ X Q (i+1)
  cap : ∀ j < m Q, 256*(n Q:ℝ)^2*Real.log (X Q ((j+1)*k Q)) ≤ cmp Q j

theorem X_next {Q i : ℕ} (hv : 1 ≤ v Q i) :
    X Q i * ((X Q i)^4)^(exp (34*v Q i)) ≤ X Q (i+1) := by
  have he : 0 < X Q i := X_pos ..
  have h₁ : 1 ≤ exp (34 * v Q i) := Real.one_le_exp (by linarith)
  have h₂ : 5 ≤ exp (6 * v Q i) := by linarith only [hv, add_one_le_exp (6*v Q i)]
  rw [← Real.log_le_log_iff (by positivity) (X_pos ..),
    Real.log_mul he.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_pow, Nat.cast_ofNat, log_X, log_X, E_succ, Real.exp_add,
    show 40*v Q i = 34*v Q i + 6*v Q i by ring, Real.exp_add]
  have hs : 1 + 4 * exp (34*v Q i) ≤ exp (34*v Q i) * exp (6*v Q i) := by
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (34*v Q i)).le]
  linarith only [mul_le_mul_of_nonneg_left hs (Real.exp_pos (E Q i)).le]

end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Sample.Large
/-! # Two elementary asymptotic comparisons for all stages -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule

/-- A fixed collection of inequalities from which all later uniform estimates
will follow. The scales may be chosen without using a rate of convergence for
the initial predictor. -/
structure Large (Q : ℕ) : Prop where
  hQ : 20000 ≤ Q
  hu : 100 ≤ u Q
  hw : 100 ≤ log (u Q)
  small : 1000000 * log (u Q)^12 ≤ u Q
  tiny : 1000000 * u Q^20 ≤ exp (u Q/4)

theorem large : ∀ᶠ Q : ℕ in atTop, Large Q := by
  have he : Tendsto (fun Q => exp (u Q/4)) atTop atTop :=
    tendsto_exp_atTop.comp (u_atTop.atTop_div_const (by norm_num : (0:ℝ) < 4))
  filter_upwards [eventually_ge_atTop 20000, u_atTop.eventually_ge_atTop 100,
    log_u_atTop.eventually_ge_atTop 100,
    u_atTop.eventually ((Real.isLittleO_pow_log_id_atTop (n := 12)).bound
      (show (0:ℝ) < 1/1000000 by norm_num)),
    he.eventually ((Real.isLittleO_pow_log_id_atTop (n := 20)).bound
      (show (0:ℝ) < 1/(1000000*4^20) by norm_num))] with Q hQ hu hw hs ht
  have hp : 0 < u Q := by linarith only [hu]
  refine ⟨hQ,hu,hw,?_,?_⟩
  · rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hp] at hs
    linarith only [hs, le_abs_self (log (u Q)^12)]
  · rw [Real.norm_eq_abs, log_exp, id, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at ht
    linarith only [ht, le_abs_self ((u Q/4)^20)]

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem uq : 0 < u Q := by linarith only [a.hu]
theorem wq : 0 < log (u Q) := by linarith only [a.hw]
theorem u1 : 1 ≤ u Q := by linarith only [a.hu]
theorem w1 : 1 ≤ log (u Q) := by linarith only [a.hw]
theorem q2 : 2 ≤ Q := by have := a.hQ; omega
theorem q1 : 1 < (Q:ℝ) := by exact_mod_cast a.q2
theorem logQ : 0 < log Q := Real.log_pos a.q1
theorem exp_u : exp (u Q) = log Q := exp_log a.logQ
theorem exp_w : exp (log (u Q)) = u Q := exp_log a.uq

theorem small_pow {i : ℕ} (hi : i ≤ 12) :
    1000000 * log (u Q)^i ≤ u Q :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.w1 hi) (by norm_num)).trans a.small

theorem small₁ : 1000000 * log (u Q) ≤ u Q := by
  simpa only [pow_one] using a.small_pow (show 1 ≤ 12 by decide)

theorem tiny_pow {i : ℕ} (hi : i ≤ 20) :
    1000000 * u Q^i ≤ exp (u Q/4) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.u1 hi) (by norm_num)).trans a.tiny

theorem tiny_log {i : ℕ} (hi : i ≤ 20) : 1000000 * u Q^i ≤ log Q := by
  rw [← a.exp_u]
  exact (a.tiny_pow hi).trans (exp_le_exp.mpr (by linarith only [a.hu]))

omit a in theorem mlo (Q : ℕ) : 100*u Q ≤ m Q := Nat.le_ceil _
omit a in theorem hlo (Q : ℕ) : 100*log (u Q) ≤ h Q := Nat.le_ceil _
omit a in theorem klo (Q : ℕ) : 5*log (u Q) ≤ k Q := Nat.le_ceil _
theorem mhi : (m Q:ℝ) ≤ 101*u Q := by
  unfold m
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) a.uq.le),a.hu]
theorem hhi : (h Q:ℝ) ≤ 101*log (u Q) := by
  unfold h
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) a.wq.le),a.hw]
theorem khi : (k Q:ℝ) ≤ 6*log (u Q) := by
  unfold k
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) a.wq.le),a.hw]

theorem m_pos : 1 ≤ m Q := by
  have t : (1:ℝ) ≤ m Q := by linarith only [mlo Q,a.hu]
  exact_mod_cast t
theorem k_pos : 1 ≤ k Q := by
  have t : (1:ℝ) ≤ k Q := by linarith only [klo Q,a.hw]
  exact_mod_cast t
theorem hm : h Q ≤ m Q := by
  have t : (h Q:ℝ) ≤ m Q := by linarith only [a.hhi,a.small₁,a.hw,mlo Q]
  exact_mod_cast t
theorem nlo : u Q ≤ (n Q:ℝ) := by
  rw [n,Nat.cast_mul]
  have hk : (1:ℝ) ≤ k Q := by exact_mod_cast a.k_pos
  exact (show u Q ≤ (m Q:ℝ) by linarith only [mlo Q,a.hu]).trans
    (le_mul_of_one_le_right (by positivity) hk)
theorem nhi : (n Q:ℝ) ≤ u Q^2 := by
  rw [n,Nat.cast_mul]
  have hu := a.uq
  have t : 606*log (u Q) ≤ u Q := by linarith only [a.small₁,a.hw]
  apply (mul_le_mul a.mhi a.khi (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left t hu.le]
theorem n2 : 2 ≤ n Q := by
  have t : (2:ℝ) ≤ n Q := by linarith only [a.nlo,a.hu]
  exact_mod_cast t
theorem n1 : 1 ≤ (n Q:ℝ) := a.u1.trans a.nlo
theorem nq : 0 < (n Q:ℝ) := a.uq.trans_le a.nlo
theorem n_le : 8*(n Q:ℝ) ≤ Q := by
  linarith only [a.tiny_log (show 2 ≤ 20 by decide),a.nhi,
    Real.log_le_sub_one_of_pos (show 0 < (Q:ℝ) by linarith only [a.q1]),a.nq]
theorem k_le : (k Q:ℝ) ≤ n Q := by
  linarith only [a.khi,a.small₁,a.hw,a.nlo]
theorem v_lo (i : ℕ) : 1 ≤ v Q i := by
  unfold v
  split
  · exact one_le_pow₀ a.w1
  · exact one_le_pow₀ a.n1
theorem v_hi (i : ℕ) : v Q i ≤ (n Q:ℝ)^6 := by
  unfold v
  split
  · have t : log (u Q)^10 ≤ u Q := by
      linarith only [a.small_pow (show 10 ≤ 12 by decide),a.hu]
    exact (t.trans a.nlo).trans (le_self_pow₀ a.n1 (by decide))
  · exact le_rfl

end Large
end ArrayChowla.Sample.Schedule
end
end
