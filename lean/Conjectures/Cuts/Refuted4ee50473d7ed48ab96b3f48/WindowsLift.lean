import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.WindowsExceptions
import Mathlib.Tactic.LinearCombination

/-!
Choose a top coordinate instead of testing a sparse sequence of multiples.
A lower coordinate at level i is the quotient of the top coordinate by
2^(L-i). Every lower coordinate has exactly that many possible lifts.
-/

namespace Drift.Windows

open Finset
open scoped Classical

noncomputable section

def topSet (M L : ℕ) := Ico (M*2^L) (2*M*2^L)

def scale (M i : ℕ) := 2 * (M * 2^i)

def point (L i : ℕ) (d : ℤ) (T : ℕ) := (((T / 2^(L-i) : ℕ) : ℤ) + d).toNat

def excluded (M L H Q E i : ℕ) (d : ℤ) :=
  (topSet M L).filter fun T => point L i d T ∈ bad (scale M i) H Q E

variable {M L H Q E i T : ℕ} {d : ℤ}

theorem scale_id (M : ℕ) (hi : i ≤ L) :
    scale M i * 2^(L-i) = 2 * (M * 2^L) := by
  rw [scale, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

theorem level_range (hi : i ≤ L) (ht : T ∈ topSet M L) :
    M * 2^i ≤ T / 2^(L-i) ∧ T / 2^(L-i) < 2 * (M * 2^i) := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp ht
  have hp : 0 < 2^(L-i) := by positivity
  rw [Nat.le_div_iff_mul_le hp, Nat.div_lt_iff_lt_mul hp,
    show M * 2^i * 2^(L-i) = M * 2^L by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi],
    ← scale, scale_id M hi]
  exact ⟨h1, by rwa [← mul_assoc]⟩

theorem point_spec (hi : i ≤ L) (hd : d.natAbs ≤ M/4) (ht : T ∈ topSet M L) :
    point L i d T ∈ zone (scale M i) ∧ 0 ≤ ((T / 2^(L-i) : ℕ) : ℤ) + d := by
  have := level_range hi ht
  have hm : M ≤ M * 2^i := Nat.le_mul_of_pos_right M (by positivity)
  unfold point zone scale
  rw [mem_Icc]
  omega

theorem excluded_count (H Q E : ℕ) (hi : i ≤ L) (hd : d.natAbs ≤ M/4) :
    (excluded M L H Q E i d).card ≤ (bad (scale M i) H Q E).card * 2^(L-i) := by
  let s := 2^(L-i)
  let f (T : ℕ) := (point L i d T, T % s)
  have hs : 0 < s := by unfold s; positivity
  have h := card_le_card_of_injOn (s := excluded M L H Q E i d)
    (t := (bad (scale M i) H Q E) ×ˢ range s) f
  rw [card_product, card_range] at h
  apply h
  · intro T ht
    exact mem_product.mpr ⟨(mem_filter.mp ht).2, mem_range.mpr (Nat.mod_lt T hs)⟩
  · intro a ha b hb he
    have ha' := (point_spec hi hd (mem_filter.mp ha).1).2
    have hb' := (point_spec hi hd (mem_filter.mp hb).1).2
    have h1 : point L i d a = point L i d b := congrArg Prod.fst he
    have h2 : a % s = b % s := congrArg Prod.snd he
    have h3 : a / s = b / s := by unfold point at h1; unfold s; omega
    exact (Nat.mod_add_div a s).symm.trans ((congrArg₂ (·+·) h2
      (congrArg (s*·) h3)).trans (Nat.mod_add_div b s))

def total (K B : ℝ) (M L H Q : ℕ) : ℝ :=
  2 * K * (Q:ℝ)^2 * H * (M * 2^L) * B^6

theorem excluded_cost {K B : ℝ} (hc : Bound K) (hi : i ≤ L) (hd : d.natAbs ≤ M/4)
    (hM : 1000 ≤ M) (hH : 0 < H) (hs : 100*H ≤ M)
    (hQ : 0 < Q) (hq : Q ≤ M) (he : E^2 ≤ M)
    (h1 : 1 ≤ B) (hB : Real.log (4*(scale M L:ℝ)+2) ≤ B) :
    ((excluded M L H Q E i d).card:ℝ)*(E:ℝ)^2 ≤ total K B M L H Q := by
  have hmi : M ≤ scale M i := by
    have := Nat.le_mul_of_pos_right M (show 0 < 2^i by positivity)
    unfold scale
    omega
  have hil : scale M i ≤ scale M L := by
    unfold scale
    gcongr
  have hbi : Real.log (4*(scale M i:ℝ)+2) ≤ B :=
    (Real.log_le_log (by positivity) (by gcongr)).trans hB
  have h := hc (scale M i) H Q E (hM.trans hmi) hH (by omega) hQ (hq.trans hmi)
    (he.trans hmi) B h1 hbi
  have ha := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (2:ℝ)^(L-i) by positivity)
  have hb : (scale M i:ℝ) * 2^(L-i) = 2*((M:ℝ)*2^L) := by
    exact_mod_cast scale_id M hi
  calc
    _ ≤ (((bad (scale M i) H Q E).card * 2^(L-i) : ℕ):ℝ) * (E:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (excluded_count H Q E hi hd)) (sq_nonneg _)
    _ = (2:ℝ)^(L-i) * (((bad (scale M i) H Q E).card:ℝ)*(E:ℝ)^2) := by
      push_cast
      ring
    _ ≤ _ := ha.trans_eq (by
      unfold total
      linear_combination K * (Q:ℝ)^2 * H * B^6 * hb)

theorem family_of_budget {K B : ℝ} (hc : Bound K) (hK : 0 < K)
    (hM : 1000 ≤ M) (hH : 0 < H) (hs : 100*H ≤ M)
    (hQ : 0 < Q) (hq : Q ≤ M) (he : E^2 ≤ M)
    (h1 : 1 ≤ B) (hB : Real.log (4*(scale M L:ℝ)+2) ≤ B)
    (budget : ((L:ℝ)+1) * (L:ℝ)^2 * 2*K*(Q:ℝ)^2*H*B^6 < (E:ℝ)^2) :
    Family M L H Q E := by
  intro D hD
  let A (i : ℕ) := (D i).biUnion (excluded M L H Q E i)
  let U := (range (L+1)).biUnion A
  have hA (i : ℕ) (hi : i ∈ range (L+1)) :
      ((A i).card:ℝ)*(E:ℝ)^2 ≤ (L:ℝ)^2 * total K B M L H Q := by
    have hi' : i ≤ L := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨hsize,hd⟩ := hD i hi'
    have h := cost_union (D i) (excluded M L H Q E i) (sq_nonneg (E:ℝ))
      (fun d h => excluded_cost hc hi' (hd d h) hM hH hs hQ hq he h1 hB)
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by unfold total; positivity))
  have hu := cost_union (range (L+1)) A (sq_nonneg (E:ℝ)) hA
  have ht : (topSet M L).card = M*2^L := by
    rw [topSet, Nat.card_Ico, mul_assoc]
    omega
  have hlt : U.card < (topSet M L).card := by
    rw [ht]
    by_contra! hnot
    have hm : (0:ℝ) < (M:ℝ)*2^L := by positivity
    have hu' : ((M:ℝ)*2^L)*(E:ℝ)^2 ≤
        ((range (L+1)).card:ℝ) * ((L:ℝ)^2 * total K B M L H Q) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnot : (M:ℝ)*2^L ≤ U.card)
        (sq_nonneg (E:ℝ))).trans hu
    rw [card_range] at hu'
    unfold total at hu'
    push_cast at hu'
    linarith only [hu', mul_lt_mul_of_pos_left budget hm]
  obtain ⟨T,htT,havoid⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨T,htT,?_⟩
  intro i hi d hd
  apply good_of_avoid (point_spec hi ((hD i hi).2 d hd) htT).1
  exact fun hbad => havoid (mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),
    mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨htT,hbad⟩⟩⟩)

end
end Drift.Windows
