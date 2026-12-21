import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.RowDefs
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Triple
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.FarPeel
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.FarSwap
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.SwitchBind
import Conjectures.TwinPrimes.OddtwinHalfOddPeeling.Model

namespace SubRow

open Hat SubRectSelected Finset
open scoped Classical
noncomputable section

private lemma center_bd (t : ℝ) (ht : 6/25 ≤ t ∧ t ≤ 1/2) :
    |center t| ≤ 1 := by
  unfold center
  split <;> rw [abs_le] <;> constructor <;> linarith only [ht.1, ht.2]

private lemma row_interval (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2698)
    (t : ℝ) (ht : t ∈ Hat.box i) : 1/3 ≤ t ∧ t ≤ 3/8 := by
  have hl : (2400:ℝ) ≤ i := by exact_mod_cast hi
  have hu : (i:ℝ) ≤ 2698 := by exact_mod_cast hi'
  unfold Hat.box at ht
  constructor <;> linarith only [hl, hu, ht.1, ht.2]

private lemma row_eq_B (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2698) :
    boxRow i = SubCompress.B 1 (Hat.box i) := by
  funext n m
  unfold boxRow SubCompress.B raw
  refine sum_congr rfl fun U _ => ?_
  split
  next h =>
    have h' := (row_interval i hi hi' _ h).1
    rw [SubCompress.w, ite_eq_right (not_lt.mpr h')]
  · rfl

private lemma row_model_small (I : Set ℝ) (f : ℝ → ℝ)
    (hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 1/2) (hf : ∀ t ∈ I, |f t| ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (raw I f n)| ≤ ε := by
  have hI' : ∀ t ∈ I, 1/5 ≤ t ∧ t ≤ 21/40 := fun t ht =>
    ⟨le_trans (by norm_num : (1:ℝ)/5 ≤ 6/25) (hI t ht).1, (hI t ht).2.trans (by norm_num)⟩
  obtain ⟨k, hk, H⟩ := OddtwinHalfOddPeelingProof.model_bound_wide I f hI' hf hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn
  have he : raw I f n = OddtwinHalfOddPeelingProof.mark n I f := by
    funext m
    unfold raw OddtwinHalfOddPeelingProof.mark
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [he]
  exact hn

private lemma row_model_product (F : Type) [Field F] [Fintype F]
    (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2698) (I : Set ℝ)
    (hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 1/2) :
    Vanish (F := F) (fun κ n _ _ => model κ n (marks I n) * model κ n (boxRow i n)) := by
  have hb : ∀ t ∈ Hat.box i, 6/25 ≤ t ∧ t ≤ 1/2 := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := row_interval i hi hi' t ht
    constructor <;> linarith only [h₁,h₂]
  intro ε hε
  obtain ⟨u, hu, H⟩ := row_model_small I center hI (fun t ht => center_bd t (hI t ht)) ε hε
  obtain ⟨v, hv, G⟩ := row_model_small (Hat.box i) (fun _ => 1) hb (by simp) 1 one_pos
  refine ⟨min u v, lt_min hu hv, fun κ hκ hκk => ?_⟩
  obtain ⟨ha,hb'⟩ := le_min_iff.mp hκk
  filter_upwards [H κ hκ ha, G κ hκ hb'] with n hm hx s h hh
  rw [abs_mul]
  exact (mul_le_mul hm hx (abs_nonneg _) hε.le).trans_eq (mul_one _)

private lemma emp_diff (F : Type) [Field F] [Fintype F] (κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) (f g b : Multiset ℕ → ℝ) :
    emp κ n s h (fun m => f m - g m) b = emp κ n s h f b - emp κ n s h g b ∧
    emp κ n s h b (fun m => f m - g m) = emp κ n s h b f - emp κ n s h b g := by
  unfold emp
  constructor
  · rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [ite_sub_ite, sub_self, sub_mul]
  · rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [ite_sub_ite, sub_self, mul_sub]

private def terminalWt (I : Set ℝ) (t : ℝ) : ℝ :=
  if t ≤ 19/40 then 0 else selWt I t

private lemma selected_diff (I : Set ℝ) (n : ℕ) :
    sel (selWt I) (19/40) n =
      fun m => sel (selWt I) (1/2) n m - sel (terminalWt I) (1/2) n m := by
  funext m
  unfold sel
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : mass n m U ≤ 19/40
  · have h' : mass n m U ≤ 1/2 := h.trans (by norm_num)
    simp only [terminalWt, ite_eq_left h, ite_eq_left h', mul_zero, sub_zero]
  · simp only [terminalWt, ite_eq_right h, sub_self]

private lemma terminal_vanish (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2698) (I : Set ℝ) (hp : ∀ t, |selWt I t| ≤ 1) :
    Vanish (F := F) (fun κ n s h =>
      D κ n s h (boxRow i n) (sel (terminalWt I) (1/2) n) +
      model κ n (boxRow i n) * model κ n (sel (terminalWt I) (1/2) n)) := by
  have hs : ∀ t ∈ Hat.box i, 6/25 ≤ t ∧ t ≤ 9/20 := by
    intro t ht
    obtain ⟨ha,hb⟩ := row_interval i hi hi' t ht
    constructor <;> linarith only [ha,hb]
  have hw : ∀ t, |terminalWt I t| ≤ 1 := by
    intro t
    unfold terminalWt
    split
    · norm_num
    · exact hp t
  have hw0 : ∀ t, t < 19/40 → terminalWt I t = 0 :=
    fun _ ht => ite_eq_left ht.le
  refine Hat.van_add (SubRectSelected.switch F h2 _ (fun _ => 1) _ hs (by simp) hw hw0) ?_
  intro ε hε
  obtain ⟨k,hk,H⟩ := SubRectSelected.model_small _ (fun _ => 1) _ hs (by simp) hw hw0
    (min ε 1) (lt_min hε one_pos)
  refine ⟨k,hk,fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn s h hh
  rw [abs_mul]
  exact (mul_le_mul (hn.1.trans (min_le_left _ _)) (hn.2.1.trans (min_le_right _ _))
    (abs_nonneg _) hε.le).trans_eq (mul_one _)

set_option maxHeartbeats 1200000 in
lemma switched (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2698) (I : Set ℝ)
    (d : ℝ) (hd : 0 < d) (h4 : 4*d < 1+1/3)
    (hde : d+2*(((i:ℝ)+1)/7200)<1)
    (hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 1/2)
    (hm : ∀ n : ℕ, 0<n → ∀ m : Multiset ℕ, m.sum=n →
      (∀ j∈m, d ≤ (j:ℝ)/n) → marks I n m = sel (selWt I) (1/2) n m) :
    Vanish (F := F) (row i I) := by
  have hb := row_interval i hi hi'
  have hin : SubCompress.Inside (Hat.box i) := by
    intro t ht
    constructor <;> linarith only [(hb t ht).1, (hb t ht).2]
  have he : 1/3 < ((i:ℝ)+1)/7200 := by
    have hl : (2400:ℝ) ≤ i := by exact_mod_cast hi
    linarith only [hl]
  have hp : ∀ t, |selWt I t| ≤ 1 := by
    intro t
    unfold selWt
    split
    next ht => exact center_bd t (hI t ht)
    next => norm_num
  let z := sel (selWt I) (1/2)
  let r := fun n m => marks I n m - z n m
  have hr : ∀ n m, |r n m| ≤ 6*(8:ℝ)^m.card := by
    intro n m
    refine (abs_sub _ _).trans ?_
    have hu := raw_bound I center (fun t ht => center_bd t (hI t ht)) n m
    have hv := sel_bound (selWt I) hp (1/2) n m
    have hw : (2:ℝ)^m.card ≤ (8:ℝ)^m.card :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    unfold marks z
    linarith only [hu,hv,hw,abs_nonneg (raw I center n m)]
  have hz : Vanish (F := F) (fun κ n s h => emp κ n s h (r n) (boxRow i n)) := by
    rw [row_eq_B i hi hi']
    exact SubCompress.peel_rect F h2 1 one_pos _ hin d (1/3) _ hd (by norm_num) he hde h4
      (fun t ht => ⟨(hb t ht).1, ht.2.le⟩) r hr
      (fun n hn m hs hmin => sub_eq_zero.mpr (hm n hn m hs hmin))
  have hz' := Hat.van_flip F h2 r (boxRow i) hz
  have hl : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (sel (selWt I) (19/40) n) (boxRow i n)) := by
    rw [row_eq_B i hi hi']
    exact SubCompress.swap_rect F h2 1 one_pos _ hin _ hp
  have hl' := Hat.van_flip F h2 _ _ hl
  have hv := van_add (van_mul (1/2) (van_add (van_add hz hz') (van_add hl hl')))
    (van_add (terminal_vanish F h2 i hi hi' I hp) (van_mul (-1) (row_model_product F i hi hi' I hI)))
  intro ε hε
  obtain ⟨k,hk,H⟩ := hv ε hε
  refine ⟨k,hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn s h hh
  have hh' := hn s h hh
  obtain ⟨ha,hb'⟩ := emp_diff F κ n s h (marks I n) (z n) (boxRow i n)
  obtain ⟨hl₁,hl₂⟩ := emp_diff F κ n s h (z n) (sel (terminalWt I) (1/2) n) (boxRow i n)
  unfold r at hh'
  rw [ha,hb',selected_diff,hl₁,hl₂] at hh'
  unfold row
  unfold D dir at hh' ⊢
  rw [abs_le] at hh' ⊢
  constructor <;> linarith only [hh']

lemma full (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (i : ℕ) (hi : 2400 ≤ i) (hi' : i ≤ 2698) :
    Hat.Vanish (F:=F) (row i total) := by
  refine switched F h2 i hi hi' total (2501/10000)
    (by norm_num) (by norm_num) ?_ (fun _ ht => ht) ?_
  · have hu : (i:ℝ) ≤ 2698 := by exact_mod_cast hi'
    linarith only [hu]
  · intro n hn m hm hmin
    exact triple n hn m hm fun j hj =>
      lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 2501/10000) (hmin j hj)

end
end SubRow
