import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Far
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Thin
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Aggregate

namespace SubCompress
open Hat SubRectSelected Finset
open scoped Classical
noncomputable section

section
variable {F : Type} [Field F] [Fintype F]

lemma grid_symm (c : ℝ) (I J : Set ℝ) :
    pair (F := F) c I J = pair c J I := by
  funext κ n s h
  unfold pair Hat.D
  rw [add_comm]

lemma grid_add (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g t : Multiset ℕ → ℝ) :
    Hat.D κ n s h f (fun m => g m + t m) = Hat.D κ n s h f g + Hat.D κ n s h f t := by
  have hm : model κ n (fun m => g m + t m) = model κ n g + model κ n t := by
    unfold model
    simp only [mul_add, sum_add_distrib]
  have hr : emp κ n s h f (fun m => g m + t m) = emp κ n s h f g + emp κ n s h f t := by
    unfold emp
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    dsimp only
    rw [ite_add_ite, zero_add]
    exact if_congr Iff.rfl (mul_add _ _ _) rfl
  have hl : emp κ n s h (fun m => g m + t m) f = emp κ n s h g f + emp κ n s h t f := by
    unfold emp
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    dsimp only
    rw [ite_add_ite, add_mul, zero_add]
  unfold Hat.D dir
  rw [hr, hl, hm]
  ring

lemma grid_split (c : ℝ) (I J : Set ℝ) (p κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    pair c I J κ n s h =
      pair c I (J ∩ Set.Iio p) κ n s h + pair c I (J ∩ Set.Ici p) κ n s h := by
  have hs : B c J n = fun m => B c (J ∩ Set.Iio p) n m + B c (J ∩ Set.Ici p) n m := by
    funext m
    unfold B raw
    rw [← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases ht : mass n m U < p
    · simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ht, not_le.mpr ht,
        and_true, and_false, ↓reduceIte, add_zero]
    · simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ht, le_of_not_gt ht,
        and_true, and_false, ↓reduceIte, zero_add]
  unfold pair
  rw [hs, grid_add]

private lemma grid_empty (c : ℝ) (I : Set ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    pair c I ∅ κ n s h = 0 := by
  have he := grid_split c I ∅ 0 κ n s h
  simp only [Set.empty_inter] at he
  linarith only [he]

lemma grid_adj (c : ℝ) (J : Set ℝ) (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    pair c (Set.Ico a d) J κ n s h =
      pair c (Set.Ico a b) J κ n s h + pair c (Set.Ico b d) J κ n s h := by
  have h₁ : Set.Ico a d ∩ Set.Iio b = Set.Ico a b := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2.trans_le hbd⟩, hx.2⟩⟩
  have h₂ : Set.Ico a d ∩ Set.Ici b = Set.Ico b d := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hab.trans hx.1, hx.2⟩, hx.1⟩⟩
  rw [grid_symm c (Set.Ico a d) J, grid_split c J (Set.Ico a d) b, h₁, h₂,
    grid_symm c J (Set.Ico a b), grid_symm c J (Set.Ico b d)]

private lemma grid_sum (c : ℝ) (J : Set ℝ) (M : ℕ) (x : ℕ → ℝ)
    (h₀ : x 0 = 6/25) (hM : x M = 1/3) (hmono : Monotone x)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    pair c low J κ n s h =
      ∑ i : Fin M, pair c (Set.Ico (x i.val) (x (i.val+1))) J κ n s h := by
  let A := fun i : ℕ => pair c (Set.Ico (x 0) (x i)) J κ n s h
  have step (i : ℕ) : pair c (Set.Ico (x i) (x (i+1))) J κ n s h = A (i+1) - A i := by
    dsimp only [A]
    rw [grid_adj c J (x 0) (x i) (x (i+1)) (hmono (Nat.zero_le _))
      (hmono (Nat.le_succ _)), add_sub_cancel_left]
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun i => A (i+1) - A i), sum_range_sub]
  dsimp only [A]
  unfold low
  rw [h₀, hM, Set.Ico_self, grid_symm c ∅ J, grid_empty, sub_zero]

end

set_option maxHeartbeats 1300000 in
private lemma grid_row (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (J : Set ℝ) (hj : Inside J)
    (a b Δ : ℝ) (ha : 6/25 ≤ a) (hb : b ≤ 1/3) (hab : b = a + Δ)
    (hΔ : 0 < Δ) (hsmall : Δ ≤ 1/100) :
    ∃ (P : ℝ → ℕ → Fˣ → Polynomial F → ℝ) (K : Set ℝ) (z : ℝ),
      Inside K ∧ (∀ t ∈ K, z ≤ t ∧ t ≤ z + 5*Δ) ∧
      pair (F := F) c (Set.Ico a b) J =
        (fun κ n s h => P κ n s h + pair c (Set.Ico a b) K κ n s h) ∧ Vanish P := by
  let I := Set.Ico a b
  let p := a - Δ
  let q := if b ≤ 1/3 - Δ then (1-b)/2 - Δ else p
  let r := (1-a)/2 + Δ
  let J₁ := J ∩ Set.Iio p
  let A := J ∩ Set.Ici p
  let J₂ := A ∩ Set.Iio q
  let C := A ∩ Set.Ici q
  let K := C ∩ Set.Iio r
  let J₃ := C ∩ Set.Ici r
  have hi : Inside I := fun t ht =>
    ⟨ha.trans ht.1, ht.2.le.trans (hb.trans (by norm_num))⟩
  have hi₁ : Inside J₁ := fun t ht => hj t ht.1
  have hi₂ : Inside J₂ := fun t ht => hj t ht.1.1
  have hi₃ : Inside J₃ := fun t ht => hj t ht.1.1.1
  have hk : Inside K := fun t ht => hj t ht.1.1.1
  have hab' : a < b := by linarith
  have hI : ∀ t ∈ I, a ≤ t ∧ t ≤ b := fun _ ht => ⟨ht.1, ht.2.le⟩
  have v₁ : Vanish (F := F) (pair c I J₁) := by
    rw [grid_symm]
    refine far₁ F h2 c hc J₁ I hi₁ hi (a - Δ/2) a b
      (by linarith) (by linarith) hab' (by linarith) (by linarith) ?_ hI
    intro t ht
    have ht' : t < a - Δ := ht.2
    linarith
  have v₂ : Vanish (F := F) (pair c I J₂) := by
    by_cases he : b ≤ 1/3 - Δ
    · have hq : q = (1-b)/2 - Δ := ite_eq_left he
      refine far₁ F h2 c hc I J₂ hi hi₂ (b + Δ/8) p q
        (by linarith) (by unfold p; linarith) (by unfold p; linarith)
        (by linarith) (by unfold p; linarith) ?_ ?_
      · intro t ht
        exact (hI t ht).2.trans_lt (by linarith)
      · exact fun t ht => ⟨ht.1.2, le_of_lt ht.2⟩
    · have hq : q = p := ite_eq_right he
      have hJ₂ : J₂ = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
        (not_lt.mpr (show p ≤ t from ht.1.2)) (hq ▸ (show t < q from ht.2))
      rw [hJ₂]
      intro ε hε
      refine ⟨1, one_pos, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
      rw [grid_empty, abs_zero]
      exact hε.le
  have v₃ : Vanish (F := F) (pair c I J₃) := by
    rw [grid_symm]
    refine far₂ F h2 c hc J₃ I hi₃ hi ((1+a)/4 - Δ/4) a b
      (by linarith) (by linarith) hab' (by linarith) (by linarith) (by linarith) ?_ hI
    intro t ht
    have ht' : (1-a)/2 + Δ ≤ t := ht.2
    linarith
  let P := fun κ n (s : Fˣ) (h : Polynomial F) =>
    pair c I J₁ κ n s h + pair c I J₂ κ n s h + pair c I J₃ κ n s h
  refine ⟨P, K, q, hk, ?_, ?_, van_add (van_add v₁ v₂) v₃⟩
  · intro t ht
    have ht' : t < r := ht.2
    have hr : r ≤ q + 5 * Δ := by
      unfold r q p
      split <;> linarith
    exact ⟨ht.1.2, ht'.le.trans hr⟩
  · funext κ n s h
    change pair c I J κ n s h = _
    rw [grid_split c I J p, grid_split c I A q, grid_split c I C r]
    change pair c I J₁ κ n s h + (pair c I J₂ κ n s h +
        (pair c I K κ n s h + pair c I J₃ κ n s h)) =
      (pair c I J₁ κ n s h + pair c I J₂ κ n s h + pair c I J₃ κ n s h) +
        pair c I K κ n s h
    ring

set_option maxHeartbeats 1000000 in
lemma grid (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (J : Set ℝ) (hj : Inside J) :
    Vanish (F := F) (pair c low J) := by
  obtain ⟨C, hC, hthin⟩ := thin F h2 c hc
  apply van_grid C hC
  intro M hM
  let Δ : ℝ := (1/3 - 6/25) / M
  let x := fun j : ℕ => (6/25:ℝ) + j*Δ
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM
  have hpos : (0:ℝ) < M := by linarith
  have hΔ : 0 < Δ := div_pos (by norm_num) hpos
  have hsmall : Δ ≤ 1/100 := (div_le_iff₀ hpos).mpr (by linarith)
  have hδ : 5*Δ ≤ 1/(M:ℝ) := by
    unfold Δ
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hpos]
    norm_num
  have hx₀ : x 0 = 6/25 := by simp [x]
  have hxM : x M = 1/3 := by
    unfold x Δ
    field_simp
    ring
  have hmono : Monotone x := by
    intro i j hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hΔ.le)
  have hx (i : ℕ) : x (i+1) = x i + Δ := by
    unfold x
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have ha (i : Fin M) : 6/25 ≤ x i.val := hx₀.symm.le.trans (hmono (Nat.zero_le i.val))
  have hb (i : Fin M) : x (i.val+1) ≤ 1/3 := (hmono (show i.val+1 ≤ M from i.isLt)).trans_eq hxM
  let I := fun i : Fin M => Set.Ico (x i.val) (x (i.val+1))
  have hi (i : Fin M) : Inside (I i) := fun _ ht =>
    ⟨(ha i).trans ht.1, ht.2.le.trans ((hb i).trans (by norm_num))⟩
  choose P K z hk hz hsplit hv using
    fun i : Fin M => grid_row F h2 c hc J hj (x i.val) (x (i.val+1)) Δ
      (ha i) (hb i) (hx i.val) hΔ hsmall
  refine ⟨P, fun i => pair c (I i) (K i), ?_, hv, ?_⟩
  · funext κ n s h
    rw [grid_sum c J M x hx₀ hxM hmono]
    exact sum_congr rfl fun i _ => by rw [hsplit i]
  · intro i ε hε
    have hI : ∀ t ∈ I i, x i.val ≤ t ∧ t ≤ x i.val + 1/(M:ℝ) := by
      intro t ht
      refine ⟨ht.1, ht.2.le.trans ?_⟩
      rw [hx]
      exact add_le_add le_rfl (by linarith)
    have hK : ∀ t ∈ K i, z i ≤ t ∧ t ≤ z i + 1/(M:ℝ) := fun t ht =>
      ⟨(hz i t ht).1, (hz i t ht).2.trans (add_le_add le_rfl hδ)⟩
    have he := hthin (I i) (K i) (x i.val) (z i) (1/(M:ℝ)) (hi i) (hk i)
      (one_div_pos.mpr hpos) hI hK ε hε
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at he
    exact he

end
end SubCompress
