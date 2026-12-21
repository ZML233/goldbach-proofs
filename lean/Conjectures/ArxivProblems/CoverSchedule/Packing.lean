import Mathlib
import Conjectures.ArxivProblems.CoverSchedule.Core

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {K H : Fam n} {p t b q a : ℝ} {E T : Pt n} {w : Pt n → ℝ}

lemma capacity_empty (H : Fam n) (w : Pt n → ℝ) : capacity H w ∅ = total H w := by
  simp [capacity,total]

lemma pack_capacity (hp : pack H w b) (T : Pt n) : capacity H w T ≤ b ^ T.card := by
  by_cases h : T = ∅
  · rw [h,capacity_empty,card_empty,pow_zero]
    exact hp.2.1
  exact hp.2.2 T h

lemma pow_linear_bound (ha : 0 ≤ a) (h : 2*(d:ℝ)*a ≤ 1) :
    (1+a)^d ≤ 1 + 2*(d:ℝ)*a := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast at h ⊢
    have h0 : 2*(d:ℝ)*a ≤ 1 := by linarith
    have h1 := ih h0
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show (1+a)^d ≤ 2 by linarith) ha]

lemma pow_double_bound (ha : 0 ≤ a) (h : 2*(d:ℝ)*a ≤ 1) :
    (1+a)^d ≤ 2 := by linarith [pow_linear_bound ha h]

lemma pack_inter' (hp : pack H w b) (_hb : 0 < b) (ha : 0 < a) (hT : T ⊆ E) :
    (∑ F ∈ H with T ⊆ F, w F / a ^ (F ∩ E).card) ≤
      capacity H w T / a ^ T.card + (b/a)^T.card * ((1+b/a)^(E \ T).card - 1) := by
  let I := fun F : Pt n => (F ∩ E) \ T
  let g := fun U : Pt n => capacity H w (T ∪ U) / a ^ (T ∪ U).card
  have hn : ∀ U : Pt n, 0 ≤ g U := fun U => div_nonneg
    (sum_nonneg fun _ hf => hp.1 _ (mem_filter.mp hf).1) (pow_nonneg ha.le _)
  have hI : ∀ F ∈ H.filter (T ⊆ ·), I F ∈ (E \ T).powerset := by
    intro F _
    exact mem_powerset.mpr (fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2,(mem_sdiff.mp hx).2⟩)
  have hu : ∀ F : Pt n, T ⊆ F → T ∪ I F = F ∩ E := by
    intro F hf
    exact union_sdiff_of_subset (subset_inter hf hT)
  apply le_trans (b:=∑ U ∈ (E \ T).powerset, g U)
  · apply coverSum I hI (fun U _ => hn U)
    intro U _
    unfold g capacity
    apply le_trans (b:=∑ F ∈ H.filter (T ⊆ ·) with I F = U, w F / a ^ (T ∪ U).card)
    · apply le_of_eq
      refine sum_congr ?_ ?_
      · ext F; simp
      intro F hf
      obtain ⟨hf,hfu⟩ := mem_filter.mp hf
      rw [← hfu,hu F (mem_filter.mp hf).2]
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg ha.le _)
    apply sum_le_sum_of_subset_of_nonneg
    · intro F hf
      obtain ⟨hf,hfu⟩ := mem_filter.mp hf
      obtain ⟨hf,htf⟩ := mem_filter.mp hf
      rw [← hfu,hu F htf]
      exact mem_filter.mpr ⟨hf,inter_subset_left⟩
    exact fun F hf _ => hp.1 F (mem_filter.mp hf).1
  have h0 : (∅ : Pt n) ∈ (E \ T).powerset := mem_powerset.mpr (empty_subset _)
  rw [← add_sum_erase _ g h0]
  have hg0 : g ∅ = capacity H w T / a ^ T.card := by simp [g]
  rw [hg0]
  apply add_le_add_right
  have hs : (1+b/a)^(E \ T).card - 1 =
      ∑ U ∈ (E \ T).powerset.erase ∅, (b/a)^U.card := by
    rw [← sumPow,← add_sum_erase _ _ h0,card_empty,pow_zero]
    ring
  rw [hs,mul_sum]
  apply sum_le_sum
  intro U hu
  have ds : Disjoint T U := by
    have hsub := mem_powerset.mp (mem_of_mem_erase hu)
    exact disjoint_left.mpr fun _ ht hx => (mem_sdiff.mp (hsub hx)).2 ht
  unfold g
  apply le_trans (div_le_div_of_nonneg_right (pack_capacity hp (T ∪ U)) (pow_nonneg ha.le _))
  rw [← div_pow,card_union_of_disjoint ds,pow_add]

lemma pack_inter (hp : pack H w b) (hb : 0 < b) (ha : 0 < a) (hT : T ⊆ E) :
    (∑ F ∈ H with T ⊆ F, w F / a ^ (F ∩ E).card) ≤
      (b/a)^T.card * (1+b/a)^(E \ T).card := by
  apply (pack_inter' hp hb ha hT).trans
  have h := div_le_div_of_nonneg_right (pack_capacity hp T) (pow_nonneg ha.le T.card)
  rw [← div_pow] at h
  linarith

lemma pack_inter_empty (hp : pack H w b) (hb : 0 < b) (ha : 0 < a) (E : Pt n) :
    (∑ F ∈ H, w F / a ^ (F ∩ E).card) ≤ total H w + ((1+b/a)^E.card - 1) := by
  simpa [capacity_empty] using pack_inter' hp hb ha (empty_subset E)

lemma saturated_pack (H : Fam n) (hb : 0 < b) :
    ∃ w : Pt n → ℝ, pack H w b ∧
      ∀ E ∈ H, ∃ T ⊆ E, capacity H w T = b ^ T.card := by
  induction H using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ⟨by simp, by simp [total], ?_⟩, by simp⟩
    intro T _
    simpa [capacity] using (pow_pos hb T.card).le
  | @insert E H he ih =>
    obtain ⟨w,hp,hfull⟩ := ih
    let s := fun T : Pt n => b ^ T.card - capacity H w T
    obtain ⟨U,hU,hu⟩ := exists_min_image E.powerset s
      ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    have hn : 0 ≤ s U := sub_nonneg.mpr (pack_capacity hp U)
    let v := fun F : Pt n => if F = E then s U else w F
    have hcap (T : Pt n) : capacity (insert E H) v T =
        (if T ⊆ E then s U else 0) + capacity H w T := by
      simp only [capacity, sum_filter, sum_insert he]
      have h0 : v E = s U := by simp [v]
      rw [h0]
      congr 1
      apply sum_congr rfl
      intro F hf
      simp [v,show F ≠ E from fun h => he (h ▸ hf)]
    have hle (T : Pt n) : capacity (insert E H) v T ≤ b ^ T.card := by
      rw [hcap]
      by_cases a : T ⊆ E
      · rw [ite_eq_left a]
        exact (le_sub_iff_add_le.mp (hu T (mem_powerset.mpr a)))
      rw [ite_eq_right a,zero_add]
      exact pack_capacity hp T
    refine ⟨v,⟨?_,?_,fun T _ => hle T⟩,?_⟩
    · intro F hf
      unfold v
      split
      · exact hn
      · exact hp.1 _ ((mem_insert.mp hf).resolve_left (by assumption))
    · simpa [capacity_empty] using hle ∅
    · intro F hf
      rcases mem_insert.mp hf with rfl|hf
      · refine ⟨U,mem_powerset.mp hU,?_⟩
        rw [hcap,ite_eq_left (mem_powerset.mp hU)]
        exact sub_add_cancel _ _
      obtain ⟨T,ht,hs⟩ := hfull F hf
      refine ⟨T,ht,le_antisymm (hle _) ?_⟩
      rw [hcap,hs]
      exact le_add_of_nonneg_left (by split <;> first | exact hn | exact le_rfl)

lemma pack_cover_cost {G : Fam n} (hd : 1 ≤ d) (hq : 0 < q)
    (hr : rankLE H d) (hp : pack H w (2*(d:ℝ)*q)) (he : ∅ ∉ G)
    (hs : ∀ T ∈ G, capacity H w T = (2*(d:ℝ)*q)^T.card) :
    cost q G ≤ total H w := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  let c := 1 / (2*(d:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hq' : c * (2*(d:ℝ)*q) = q := by unfold c; field_simp
  calc
    cost q G = ∑ T ∈ G, c^T.card * capacity H w T := by
      apply sum_congr rfl
      intro T ht
      rw [hs T ht,← mul_pow,hq']
    _ ≤ total H w := by
      simp only [capacity,sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      apply sum_le_sum
      intro E hE
      have hsub : G.filter (· ⊆ E) ⊆ E.powerset.erase ∅ := by
        intro T ht
        obtain ⟨ht,htE⟩ := mem_filter.mp ht
        exact mem_erase.mpr ⟨fun a => he (a ▸ ht),mem_powerset.mpr htE⟩
      rw [← sum_filter,← sum_mul]
      have hl : 2*(E.card:ℝ)*c ≤ 1 := by
        rw [show c = 1 / (2*(d:ℝ)) by rfl,← mul_div_assoc,mul_one]
        exact (div_le_one (by positivity)).mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hr E hE) (by norm_num))
      have hs0 := pow_double_bound hc.le hl
      rw [← sumPow,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset E)),card_empty,pow_zero] at hs0
      apply mul_le_of_le_one_left (hp.1 E hE)
      apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => pow_nonneg hc.le T.card))
      linarith

theorem get_pack {n d : ℕ} {H : Fam n} {q : ℝ} (hd : 1 ≤ d) (hq : 0 < q)
    (hr : rankLE H d) (he : ∅ ∉ H) :
    ∃ w : Pt n → ℝ, pack H w (2*(d:ℝ)*q) ∧ min 1 (tau q H) ≤ total H w := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨w,hp,hs⟩ := saturated_pack H (show 0 < 2*(d:ℝ)*q by positivity)
  refine ⟨w,hp,?_⟩
  by_cases h1 : 1 ≤ total H w
  · exact min_le_of_left_le h1
  let G : Fam n := univ.filter fun T => capacity H w T = (2*(d:ℝ)*q)^T.card
  have hg : ∅ ∉ G := by
    intro h
    have h0 := (mem_filter.mp h).2
    rw [capacity_empty,card_empty,pow_zero] at h0
    exact h1 h0.ge
  have hcov : cover H G := by
    refine ⟨hg,?_⟩
    intro E hE
    by_cases h0 : E = ∅
    · exact (he (h0 ▸ hE)).elim
    obtain ⟨T,ht,hs⟩ := hs E hE
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,hs⟩,ht⟩
  apply min_le_of_right_le
  apply le_trans _ (pack_cover_cost hd hq hr hp hg (fun _ h => (mem_filter.mp h).2))
  unfold tau
  refine csInf_le ?_ ⟨G,hcov,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨A,_,rfl⟩
  exact sum_nonneg fun _ _ => pow_nonneg hq.le _


def packScore (H : Fam n) (w : Pt n → ℝ) (a : ℝ) (X : Pt n) : ℝ :=
  ∑ E ∈ H with E ⊆ X, w E / a ^ E.card

lemma packScore_sum (A H : Fam n) (f w : Pt n → ℝ) (a : ℝ) :
    (∑ X ∈ A, f X * packScore H w a X) =
      ∑ E ∈ H, w E / a ^ E.card * ∑ X ∈ A with E ⊆ X, f X := by
  simp only [packScore,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

lemma pack_pair_prob (h : Domain K) (ht : 0 < t) (E F : Pt n) :
    prob K t (fun X => E ⊆ X ∧ F ⊆ X) ≤
      rho t ^ (F \ E).card * prob K t (fun X => E ⊆ X) := by
  rw [force h t E]
  have h0 : prob K t (fun X => E ⊆ X) = rho t ^ E.card * prob K t (link K E) := by
    simpa using force h t E (fun _ => True)
  rw [h0,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rho_pos ht).le _)
  apply le_trans _ (force_le h ht (F \ E) (h.linklow E))
  apply pmono ht
  intro X _ ha
  exact ⟨fun x hx => (mem_union.mp (ha.2 (mem_sdiff.mp hx).1)).resolve_right
    (mem_sdiff.mp hx).2,ha.1⟩

lemma pack_prob_sum (K : Fam n) (t : ℝ) (P : Ev n) [DecidablePred P] :
    (∑ X ∈ K with P X, wt K t X) = prob K t P := by
  unfold prob
  refine sum_congr ?_ (fun _ _ => rfl)
  ext; simp

lemma pack_first (law : Law K p t) (hr : rankLE H d) (hk : H ⊆ K) (hp : pack H w b) :
    total H w ≤ 256 ^ d * ∑ X ∈ K, wt K t X * packScore H w (rho t) X := by
  rw [packScore_sum,mul_sum]
  apply sum_le_sum
  intro E hE
  have hlow := law.link_lb (hk hE)
  have h0 : prob K t (fun X => E ⊆ X) = rho t ^ E.card * prob K t (link K E) := by
    simpa using force law.toDomain t E (fun _ => True)
  rw [pack_prob_sum]
  rw [h0,← mul_assoc (w E / _),div_mul_cancel₀ _ (pow_pos (rho_pos law.tp) E.card).ne',
      mul_left_comm]
  apply le_mul_of_one_le_right (hp.1 E hE)
  exact hlow.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (hr E hE)) (pn _ law.tp _))

lemma pack_score_cond (h : Domain K) (ht : 0 < t)
    (hp : pack H w b) (hb : 0 < b) (E : Pt n) :
    (∑ X ∈ K with E ⊆ X, wt K t X * packScore H w (rho t) X) ≤
      (total H w + ((1 + b / rho t)^E.card - 1)) * prob K t (fun X => E ⊆ X) := by
  rw [packScore_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pack_inter_empty hp hb (rho_pos ht) E) (pn _ ht _))
  rw [sum_mul]
  apply sum_le_sum
  intro F hF
  rw [filter_filter,pack_prob_sum]
  have hr := rho_pos ht
  apply le_trans (mul_le_mul_of_nonneg_left (pack_pair_prob h ht E F)
    (div_nonneg (hp.1 F hF) (pow_nonneg hr.le _)))
  rw [← mul_assoc]
  have hc : F.card = (F \ E).card + (F ∩ E).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_inter.mp hy).2)),union_parts]
  rw [hc,pow_add]
  have hρ : rho t ^ (F \ E).card ≠ 0 := (pow_pos hr _).ne'
  have hρ' : rho t ^ (F ∩ E).card ≠ 0 := (pow_pos hr _).ne'
  exact le_of_eq (by field_simp)


lemma pack_second (h : Domain K) (ht : 0 < t)
    (hr : rankLE H d) (hp : pack H w b) (hb : 0 < b) (hs : 2*(d:ℝ)*b ≤ rho t) :
    (∑ X ∈ K, wt K t X * packScore H w (rho t) X * packScore H w (rho t) X) ≤
      2 * ∑ X ∈ K, wt K t X * packScore H w (rho t) X := by
  rw [packScore_sum K H (fun X => wt K t X * packScore H w (rho t) X),
    packScore_sum,mul_sum]
  apply sum_le_sum
  intro E hE
  rw [mul_left_comm,pack_prob_sum]
  have ha := rho_pos ht
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (hp.1 E hE) (pow_nonneg ha.le _))
  have h0 : 2*(E.card:ℝ)*(b/rho t) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_one ha).mpr
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hr E hE) (by norm_num)) hb.le
  have hu := pow_double_bound (div_nonneg hb.le ha.le) h0
  apply (pack_score_cond h ht hp hb E).trans
  exact mul_le_mul_of_nonneg_right (by linarith [hp.2.1]) (pn _ ht _)

lemma pack_second_to_hit (ht : 0 < t)
    (hs : (∑ X ∈ K, wt K t X * packScore H w (rho t) X * packScore H w (rho t) X) ≤
      2 * ∑ X ∈ K, wt K t X * packScore H w (rho t) X) :
    (∑ X ∈ K, wt K t X * packScore H w (rho t) X) ≤ 2 * prob K t (hit H) := by
  have h : 4 * (∑ X ∈ K, wt K t X * packScore H w (rho t) X) ≤
      (∑ X ∈ K, wt K t X * packScore H w (rho t) X * packScore H w (rho t) X) +
      4 * prob K t (hit H) := by
    simp only [prob,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro X _
    by_cases hx : hit H X
    · rw [ite_eq_left hx]
      nlinarith [mul_nonneg (wn (K:=K) ht X)
        (sq_nonneg (packScore H w (rho t) X - 2))]
    · have hf : H.filter (· ⊆ X) = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun E hm => hx ⟨E,mem_filter.mp hm⟩)
      simp [packScore,hf,hx]
  linarith

theorem pack_terminal {n d : ℕ} {K H : Fam n} {p t b : ℝ} {w : Pt n → ℝ}
    (law : Law K p t) (hd : 1 ≤ d) (hr : rankLE H d) (hk : H ⊆ K)
    (hp : pack H w b) (hb : 0 < b) (hs : 2*(d:ℝ)*b ≤ rho t) :
    total H w ≤ (2 * 256 ^ d) * prob K t (hit H) := by
  have h2 := pack_second law.toDomain law.tp hr hp hb hs
  have h1 := pack_second_to_hit law.tp h2
  have hc : (0:ℝ) ≤ 256 ^ d := by
    exact le_trans (by norm_num : (0:ℝ) ≤ 256 ^ 1) (pow_le_pow_right₀ (by norm_num) hd)
  apply (pack_first law hr hk hp).trans
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hc


end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

namespace Budget

-- Reading the stages in reverse order, the divisor doubles every two steps.
def size (I h i : ℕ) := (h-1) / 2^((I-1-i)/2) + 1

lemma ceil_le_mul (m : ℕ) {n : ℕ} (hn : 0 < n) :
    m ≤ ((m+n-1)/n)*n := by
  have a := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self ((m+n-1)/n))
  rw [Nat.succ_mul] at a
  omega

lemma size_bounds (I h i : ℕ) (hh : 1 ≤ h) :
    1 ≤ size I h i ∧ size I h i ≤ h ∧
    h ≤ size I h i * 2^((I-1-i)/2) := by
  let g : ℕ := 2^((I-1-i)/2)
  have e := (Nat.div_lt_iff_lt_mul (show 0 < g by unfold g; positivity)).mp
    (Nat.lt_succ_self ((h-1)/g))
  change 1 ≤ (h-1)/g+1 ∧ (h-1)/g+1 ≤ h ∧ h ≤ ((h-1)/g+1)*g
  have v := Nat.div_le_self (h-1) g
  change h-1 < ((h-1)/g+1)*g at e
  exact ⟨Nat.succ_pos _,(Nat.succ_le_succ v).trans (by omega),by omega⟩

lemma half_sum (I h : ℕ) : ∑ i ∈ range I, h / 2^(i/2) ≤ 4*h := by
  induction I using Nat.strong_induction_on generalizing h with
  | ind I ih =>
    match I with
    | 0 => simp
    | 1 => simp; omega
    | I+2 =>
      rw [Nat.add_comm I 2, sum_range_add]
      have a : (∑ i ∈ range I, h / 2^((2+i)/2)) = ∑ i ∈ range I, h / 2 / 2^(i/2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [show (2+i)/2 = i/2+1 by omega, pow_succ', Nat.div_div_eq_div_mul]
      rw [a]
      have e := ih I (by omega) (h/2)
      norm_num [sum_range_succ]
      omega

lemma size_sum (I h : ℕ) : ∑ i ∈ range I, size I h i ≤ 4*h+I := by
  unfold size
  rw [sum_add_distrib, sum_range_reflect (fun j => (h-1) / 2^(j/2)) I]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  have e := half_sum I (h-1)
  omega

lemma double_sum (I : ℕ) :
    ∑ i ∈ range I, 2^i * 2^((I-1-i)/2) ≤ 2 * (2:ℕ)^I := by
  induction I using Nat.strong_induction_on with
  | ind I ih =>
    match I with
    | 0 => simp
    | 1 => simp
    | I+2 =>
      rw [sum_range_succ,sum_range_succ]
      have a : (∑ i ∈ range I, (2:ℕ)^i * 2^((I+2-1-i)/2)) =
          2 * ∑ i ∈ range I, (2:ℕ)^i * 2^((I-1-i)/2) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have ii := mem_range.mp hi
        rw [show (I+2-1-i)/2 = (I-1-i)/2+1 by omega, pow_succ']
        ring
      rw [a, show (I+2-1-I)/2 = 0 by omega, show (I+2-1-(I+1))/2 = 0 by omega,
        pow_zero, mul_one, mul_one, pow_succ 2 (I+1), pow_succ 2 I]
      have e := ih I (by omega)
      omega

lemma price_sum {I h d : ℕ} (hh : 1 ≤ h) (hi : 2^I ≤ 16*d) :
    ∑ i ∈ range I, (2^i+size I h i-1)/size I h i ≤ 32*((d+h-1)/h)+I := by
  apply le_of_mul_le_mul_right _ (show 0 < h from hh)
  rw [sum_mul, add_mul, mul_assoc 32]
  calc
    _ ≤ ∑ i ∈ range I, (2^i * 2^((I-1-i)/2) + h) := by
      refine sum_le_sum fun i _ => ?_
      let l := size I h i
      have b := size_bounds I h i hh
      have q : (2^i+l-1)/l ≤ 2^i/l+1 := by
        apply Nat.le_of_lt_succ
        have bl : 0 < l := b.1
        rw [Nat.div_lt_iff_lt_mul bl, Nat.succ_mul]
        have a := (Nat.div_lt_iff_lt_mul bl).mp (Nat.lt_succ_self (2^i/l))
        change 2^i < (2^i/l+1)*l at a
        omega
      refine (Nat.mul_le_mul_right h q).trans ?_
      rw [add_mul,one_mul]
      apply Nat.add_le_add_right
      refine (Nat.mul_le_mul_left _ b.2.2).trans ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
      have e := double_sum I
      have a := ceil_le_mul d hh
      omega

lemma cubic (k : ℕ) (hk : 3 ≤ k) :
    (58+13*k)^2*(k+9) ≤ 260*68*2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    rw [pow_succ 2 k, ←mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    nlinarith [Nat.zero_le (k^2),Nat.zero_le (k^3)]

lemma room {k h d : ℕ} (hh : 1 ≤ h) (hk : 2^k ≤ d) :
    (35*h+6+13*(k+4)-100*h)*(k+9) ≤ 68*((d+h-1)/h) := by
  apply le_of_mul_le_mul_right _ (show 0 < h from hh)
  rw [mul_assoc 68]
  refine le_trans ?_ (Nat.mul_le_mul_left 68 (hk.trans (ceil_le_mul d hh)))
  let m := 35*h+6+13*(k+4)-100*h
  change m*(k+9)*h ≤ 68*2^k
  by_cases hz : m = 0
  · simp [hz]
  have a : m+65*h = 58+13*k := by unfold m at *; omega
  by_cases h3 : 3 ≤ k
  · have sq : 260*(m*h) ≤ (58+13*k)^2 := by
      rw [←a]
      nlinarith [sq_nonneg ((m:ℤ)-65*h)]
    apply le_of_mul_le_mul_left _ (show 0 < (260:ℕ) by decide)
    calc
      _ = 260*(m*h)*(k+9) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ sq).trans (by
        rw [←mul_assoc 260 68]; exact cubic k h3)
  · have h1 : h = 1 := by omega
    subst h
    interval_cases k <;> norm_num at * <;> omega

lemma surplus {k h d : ℕ} (hh : 1 ≤ h) (hk : 2^k ≤ d) (hu : d < 2^(k+1)) :
    DD d ^ (35*h+6+13*(k+4)) ≤
      DD d ^ (100*h) * (2:ℝ) ^ (68*((d+h-1)/h)) := by
  have pk : 0 < (2:ℕ)^k := by positivity
  have hp := DD_ge (d:=d) (pk.trans_le hk)
  have hd : DD d ≤ (2:ℝ)^(k+9) := by
    unfold DD
    rw [show k+9 = k+1+8 by omega, pow_add, mul_comm]
    norm_num
    exact_mod_cast hu.le
  let m := 35*h+6+13*(k+4)-100*h
  calc
    _ ≤ DD d ^ (100*h+m) :=
      pow_le_pow_right₀ (by linarith) (by unfold m;omega)
    _ = DD d ^ (100*h) * DD d ^ m := pow_add _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
      refine (pow_le_pow_left₀ (by linarith) hd m).trans ?_
      rw [← pow_mul, mul_comm (k+9)]
      exact pow_le_pow_right₀ (by norm_num) (room hh hk)

lemma gather (d h I : ℕ) (l : ℕ → ℕ) :
    (32*(d:ℝ)) * DD d ^ (3*h+4) *
      (∏ i ∈ range I, DD d ^ (8*l i+5) * (2:ℝ)^((2^i+l i-1)/l i)) ≤
    DD d ^ (3*h+5+8*(∑ i ∈ range I, l i)+5*I) *
      (2:ℝ)^(∑ i ∈ range I, (2^i+l i-1)/l i) := by
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,sum_add_distrib,
    ←mul_sum,sum_const,card_range,smul_eq_mul,mul_comm I 5]
  have d32 : 32 * (d:ℝ) ≤ DD d := by unfold DD; gcongr; norm_num
  have dn : 0 ≤ DD d := by unfold DD; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d32
    (pow_nonneg dn _)) (by positivity)).trans ?_
  rw [←mul_assoc, ←pow_succ', ←pow_add]
  exact le_of_eq (by rw [show 3*h+4+1+(8*(∑ i ∈ range I, l i)+5*I) =
    3*h+5+8*(∑ i ∈ range I, l i)+5*I by omega])

lemma consolidate {d h k : ℕ} (hh : 1 ≤ h) (hk : 2^k ≤ d) (hu : d < 2^(k+1)) :
    let I := k+4
    DD d ^ (3*h+5+8*(∑ i ∈ range I, size I h i)+5*I) *
      (2:ℝ)^(∑ i ∈ range I, (2^i+size I h i-1)/size I h i) ≤
        (2:ℝ)^(100*((d+h-1)/h)) * DD d ^ (100*h) := by
  intro I
  let A := 3*h+5+8*(∑ i ∈ range I, size I h i)+5*I
  let c := (d+h-1)/h
  have hi : 2^I ≤ 16*d := by
    unfold I
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 16 hk
  have pd : 1 ≤ d := (show 0 < (2:ℕ)^k by positivity).trans_le hk
  have dp := DD_ge pd
  have dn : 1 ≤ DD d := by linarith
  have pc : (2:ℝ)^I ≤ DD d := by
    unfold DD
    exact_mod_cast (hi.trans (by omega : 16*d ≤ 256*d))
  have e : A+1 ≤ 35*h+6+13*(k+4) := by
    have s := size_sum I h
    change A+1 ≤ 35*h+6+13*I
    unfold A; omega
  calc
    _ ≤ DD d ^ A * (2:ℝ)^(32*c+I) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (price_sum hh hi)) (by positivity)
    _ = DD d ^ A * (2:ℝ)^I * (2:ℝ)^(32*c) := by
      rw [pow_add];ring
    _ ≤ DD d ^ (A+1) * (2:ℝ)^(32*c) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pc (by positivity))
        (by positivity)
    _ ≤ (DD d ^ (100*h) * (2:ℝ)^(68*c)) * (2:ℝ)^(32*c) :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ dn e).trans (surplus hh hk hu))
        (by positivity)
    _ = _ := by
      rw [mul_assoc,←pow_add,show 68*c+32*c = 100*c by omega,mul_comm]

end Budget

theorem schedule_budget {d h : ℕ} (hh : 1 ≤ h) (hd : h ≤ d) :
    ∃ (I : ℕ) (l : ℕ → ℕ), 8*d+1 < 2^I ∧
      (∀ i < I, 2^i ≤ 8*d ∧ 1 ≤ l i ∧ l i ≤ h) ∧
      (32*(d:ℝ)) * DD d ^ (3*h+4) *
        (∏ i ∈ Finset.range I, DD d ^ (8*l i+5) * (2:ℝ)^((2^i+l i-1)/l i)) ≤
      64 * (2048:ℝ)^4 * 2^(100*((d+h-1)/h)) * DD d ^ (100*h) := by
  let k := Nat.log 2 d
  have hk : 2^k ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hu : d < 2^(k+1) := Nat.lt_pow_succ_log_self (by norm_num) d
  let I := k+4
  refine ⟨I, Budget.size I h, ?_, ?_, ?_⟩
  · unfold I
    rw [pow_add]
    rw [pow_succ] at hu
    omega
  · intro i hi
    have a := Budget.size_bounds I h i hh
    refine ⟨?_,a.1,a.2.1⟩
    have e : i ≤ k+3 := by unfold I at hi; omega
    refine (Nat.pow_le_pow_right (by norm_num : 0 < 2) e).trans ?_
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 8 hk
  · refine ((Budget.gather d h I (Budget.size I h)).trans (Budget.consolidate hh hk hu)).trans ?_
    rw [mul_assoc (64*(2048:ℝ)^4)]
    have dn : 0 ≤ DD d := by unfold DD; positivity
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {H : Fam n} {b a c : ℝ} {E T : Pt n} {w : Pt n → ℝ}
variable {Ω : Type} {A : Avg Ω} {B : Ω → Pt n}

def rawW (w : Pt n → ℝ) (a : ℝ) (X E : Pt n) : ℝ :=
  ind (E ⊆ X) * (w E / a ^ E.card)

def overLoss (H : Fam n) (u : Pt n → ℝ) (c : ℝ) : ℝ :=
  ∑ E ∈ H, ∑ T ∈ E.powerset.erase ∅, u E * capacity H u T / c ^ T.card

lemma rawW_nn (hp : pack H w b) (ha : 0 < a) (X : Pt n) (hE : E ∈ H) :
    0 ≤ rawW w a X E :=
  mul_nonneg (ind_nn _) (div_nonneg (hp.1 _ hE) (pow_nonneg ha.le _))

lemma rawW_avg (H : Fam n) (w : Pt n → ℝ) (ha : 0 < a)
    (hB : ∀ S : Pt n, A (fun i => ind (S ⊆ B i)) = a ^ S.card) :
    A (fun i => total H (rawW w a (B i))) = total H w := by
  unfold total rawW
  rw [A.sum]
  refine sum_congr rfl fun E _ => ?_
  rw [A.mul',hB]
  field_simp

lemma rawW_pair (w : Pt n → ℝ) (ha : 0 < a)
    (hB : ∀ S : Pt n, A (fun i => ind (S ⊆ B i)) = a ^ S.card) (E F : Pt n) :
    A (fun i => rawW w a (B i) E * rawW w a (B i) F) =
      w E * (w F / a ^ (F ∩ E).card) := by
  have he : ∀ i, rawW w a (B i) E * rawW w a (B i) F =
      ind (F ∪ E ⊆ B i) * ((w E * w F) / a ^ (F.card + E.card)) := by
    intro i
    rw [union_subset_iff,ind_mul,pow_add]
    unfold rawW
    ring
  simp_rw [he]
  rw [A.mul',hB,← card_union_add_card_inter F E,pow_add]
  field_simp

lemma rawW_pair_sum (G : Fam n) (w : Pt n → ℝ) (ha : 0 < a)
    (hB : ∀ S : Pt n, A (fun i => ind (S ⊆ B i)) = a ^ S.card) (E : Pt n) :
    A (fun i => rawW w a (B i) E * ∑ F ∈ G, rawW w a (B i) F) =
      w E * ∑ F ∈ G, w F / a ^ (F ∩ E).card := by
  simp only [mul_sum]
  rw [A.sum]
  exact sum_congr rfl fun F _ => rawW_pair w ha hB E F

lemma clip_ratio (hd : 1 ≤ d) (_ha : 0 < a) (_hb : 0 < b)
    (hs : DD d * b / a ≤ (1 / DD d)^4) :
    2 * (d:ℝ) * (b/a) ≤ 1/1000 := by
  have hD := DD_ge hd
  have hi : 1 / DD d ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) hD
  have h := hs.trans (pow_le_pow_left₀ (one_div_nonneg.mpr (by linarith)) hi 4)
  rw [mul_div_assoc] at h
  unfold DD at h
  linarith

lemma clip_pow (hd : 1 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (hs : DD d * b / a ≤ (1 / DD d)^4) (hE : E.card ≤ d) :
    (1 + b/a)^E.card ≤ 1 + 1/1000 := by
  have h := clip_ratio hd ha hb hs
  have h0 := div_nonneg hb.le ha.le
  have h1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show (E.card:ℝ) ≤ d by exact_mod_cast hE) (by norm_num : (0:ℝ) ≤ 2)) h0).trans h
  exact (pow_linear_bound h0 (h1.trans (by norm_num))).trans (by linarith)

lemma rawW_variance (hd : 1 ≤ d) (hr : rankLE H d) (hp : pack H w b)
    (hb : 0 < b) (ha : 0 < a) (hs : DD d * b / a ≤ (1 / DD d)^4)
    (hB : ∀ S : Pt n, A (fun i => ind (S ⊆ B i)) = a ^ S.card) :
    A (fun i => (total H (rawW w a (B i)) - total H w)^2) ≤ total H w / 1000 := by
  let V := fun i => total H (rawW w a (B i))
  have h2 : A (fun i => V i * V i) ≤ total H w * (total H w + 1/1000) := by
    change A (fun i => (∑ E ∈ H, rawW w a (B i) E) * V i) ≤
      (∑ E ∈ H, w E) * (total H w + 1/1000)
    simp only [sum_mul]
    rw [A.sum]
    apply sum_le_sum
    intro E hE
    unfold V total
    rw [rawW_pair_sum H w ha hB]
    apply mul_le_mul_of_nonneg_left _ (hp.1 _ hE)
    exact (pack_inter_empty hp hb ha E).trans (add_le_add_right (by
      linarith [clip_pow hd ha hb hs (hr E hE)]) _)
  have h1 : A V = total H w := rawW_avg H w ha hB
  change A (fun i => (V i - total H w)^2) ≤ _
  have hid (i : Ω) : (V i - total H w)^2 =
      V i * V i - (2 * total H w) * V i + total H w ^ 2 := by ring
  simp_rw [hid]
  rw [A.add,A.sub,A.mul (2*total H w),h1,A.const]
  linarith

lemma clip_sum_price (hd : 1 ≤ d) (hE : E.card ≤ d) :
    (∑ T ∈ E.powerset.erase ∅, (1/DD d)^T.card) ≤ 1/128 := by
  have hD := DD_ge hd
  have hp : 0 < DD d := by linarith
  have hn : 0 ≤ 1 / DD d := by positivity
  have h0 : 2 * (E.card:ℝ) * (1/DD d) ≤ 1/128 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
    unfold DD
    linarith [show (E.card:ℝ) ≤ d by exact_mod_cast hE]
  have h1 := pow_linear_bound hn (h0.trans (by norm_num))
  rw [← sumPow,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset E)),card_empty,pow_zero] at h1
  linarith

lemma rawW_over (hd : 1 ≤ d) (hr : rankLE H d) (hp : pack H w b)
    (hb : 0 < b) (ha : 0 < a) (hs : DD d * b / a ≤ (1 / DD d)^4)
    (hB : ∀ S : Pt n, A (fun i => ind (S ⊆ B i)) = a ^ S.card) :
    A (fun i => overLoss H (rawW w a (B i)) (DD d * b / a)) ≤ total H w / 64 := by
  have hD : 0 < DD d := lt_of_lt_of_le (by norm_num) (DD_ge hd)
  unfold overLoss total
  rw [A.sum,Finset.sum_div]
  apply sum_le_sum
  intro E hE
  have hw := hp.1 E hE
  rw [A.sum]
  apply le_trans (b:=∑ T ∈ E.powerset.erase ∅, (2 * w E) * (1/DD d)^T.card)
  · apply sum_le_sum
    intro T hT
    have ht := mem_powerset.mp (mem_of_mem_erase hT)
    rw [A.div]
    unfold capacity
    rw [rawW_pair_sum _ w ha hB]
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pack_inter hp hb ha ht) hw) (by positivity))
    have h0 : (1 + b / a)^(E \ T).card ≤ 2 :=
      (clip_pow hd ha hb hs ((card_le_card sdiff_subset).trans (hr E hE))).trans (by norm_num)
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (b/a)^T.card)) hw) (by positivity))
    rw [show DD d * b / a = DD d * (b/a) by ring,mul_pow,div_pow (1:ℝ),one_pow]
    exact le_of_eq (by field_simp)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (clip_sum_price hd (hr E hE))
    (by positivity : 0 ≤ 2 * w E)).trans (by linarith)


lemma clip_capacity {G : Fam n} (hGH : G ⊆ H)
    (hn : ∀ E ∈ H, 0 ≤ w E) (T : Pt n) :
    capacity G w T ≤ capacity H w T := by
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hGH)
    (fun E hE _ => hn E (mem_filter.mp hE).1)

lemma clip_over (H : Fam n) (w : Pt n → ℝ) (hc : 0 < c) (hn : ∀ E ∈ H, 0 ≤ w E) :
    ∃ G : Fam n, (∀ E ∈ G, E ∈ H ∧ 0 < w E) ∧
      (∀ T : Pt n, T ≠ ∅ → capacity G w T ≤ c ^ T.card) ∧
      total H w ≤ total G w + overLoss H w c := by
  let P := fun E : Pt n => 0 < w E ∧
      ∀ T ∈ E.powerset.erase ∅, capacity H w T ≤ c ^ T.card
  let G := H.filter P
  refine ⟨G,fun _ h => ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩,?_,?_⟩
  · intro T ht
    by_cases h : (G.filter (T ⊆ ·)).Nonempty
    · obtain ⟨E,hE⟩ := h
      obtain ⟨hE,sub⟩ := mem_filter.mp hE
      exact (clip_capacity (filter_subset P H) hn T).trans
        ((mem_filter.mp hE).2.2 T (mem_erase.mpr ⟨ht,mem_powerset.mpr sub⟩))
    · rw [capacity,not_nonempty_iff_eq_empty.mp h,sum_empty]
      exact pow_nonneg hc.le _
  unfold total overLoss G
  rw [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro E hE
  have hw := hn E hE
  have hp (T : Pt n) (_ : T ∈ E.powerset.erase ∅) :
      0 ≤ w E * capacity H w T / c ^ T.card :=
    div_nonneg (mul_nonneg hw (sum_nonneg (fun F hF => hn F (mem_filter.mp hF).1)))
      (pow_nonneg hc.le _)
  by_cases h : P E
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (sum_nonneg hp)
  rw [ite_eq_right h,zero_add]
  by_cases ha : 0 < w E
  · have h0 : ¬ ∀ T ∈ E.powerset.erase ∅, capacity H w T ≤ c ^ T.card :=
      fun h' => h ⟨ha,h'⟩
    push Not at h0
    obtain ⟨T,ht,hh⟩ := h0
    exact le_trans ((le_div_iff₀ (pow_pos hc T.card)).mpr
      (mul_le_mul_of_nonneg_left hh.le hw)) (single_le_sum hp ht)
  exact (le_of_not_gt ha).trans (sum_nonneg hp)

lemma clip_scale (G : Fam n) (w : Pt n → ℝ)
    (hn : ∀ E ∈ G, 0 ≤ w E) (hl : ∀ T : Pt n, T ≠ ∅ → capacity G w T ≤ c ^ T.card)
    {x W : ℝ} (hx : total G w ≤ x) (hW : W ≤ 1) :
    ∃ v : Pt n → ℝ, pack G v c ∧ total G w ≤ total G v + (x/32 + 8*(x-W)^2) := by
  have h0 : 0 ≤ total G w := sum_nonneg hn
  by_cases hu : total G w ≤ 1
  · refine ⟨w,⟨hn,hu,hl⟩, le_add_of_nonneg_right ?_⟩
    have := h0.trans hx
    positivity
  have ht : 1 < total G w := lt_of_not_ge hu
  have ht0 : 0 < total G w := by linarith
  let v := fun E => w E / total G w
  have ht1 : total G v = 1 := by
    unfold total v
    rw [← Finset.sum_div]
    exact div_self ht0.ne'
  refine ⟨v,⟨fun E hE => div_nonneg (hn _ hE) ht0.le,ht1.le,?_⟩,?_⟩
  · intro T ht
    apply le_trans _ (hl T ht)
    apply sum_le_sum
    intro E hE
    exact div_le_self (hn E (mem_filter.mp hE).1) (by linarith)
  rw [ht1]
  nlinarith [sq_nonneg (4*(x-W)-1/4)]

lemma clip_bad (Bad : Pt n → Prop) (hp : pack H w c) :
    ∃ G : Fam n, G ⊆ H ∧ pack G w c ∧ (∀ E ∈ G, ∀ T ⊆ E, ¬ Bad T) ∧
      total H w ≤ total G w + ∑ T : Pt n, ind (Bad T) * c ^ T.card := by
  let good := fun E : Pt n => ∀ T ⊆ E, ¬ Bad T
  let G := H.filter good
  have hg : G ⊆ H := filter_subset _ _
  have htot : total G w ≤ total H w :=
    sum_le_sum_of_subset_of_nonneg hg (fun E hE _ => hp.1 E hE)
  refine ⟨G,hg,⟨fun _ hE => hp.1 _ (hg hE),htot.trans hp.2.1,
    fun T ht => (clip_capacity hg hp.1 T).trans (hp.2.2 T ht)⟩,
    fun _ hE => (mem_filter.mp hE).2,?_⟩
  apply le_trans _ (add_le_add_right (sum_le_sum (s:=univ) (fun T _ =>
    mul_le_mul_of_nonneg_left (pack_capacity hp T) (ind_nn (Bad T)))) (total G w))
  unfold total capacity G
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=univ),← sum_add_distrib]
  apply sum_le_sum
  intro E hE
  have he := hp.1 E hE
  have hn (T : Pt n) (_ : T ∈ univ) :
      0 ≤ ind (Bad T) * (if T ⊆ E then w E else 0) :=
    mul_nonneg (ind_nn _) (by split <;> first | exact he | exact le_rfl)
  by_cases h : good E
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (sum_nonneg hn)
  rw [ite_eq_right h,zero_add]
  unfold good at h
  push Not at h
  obtain ⟨T,ht,hb⟩ := h
  simpa only [ind_of hb,ite_eq_left ht,one_mul] using single_le_sum hn (mem_univ T)


lemma clip_point (hp : pack H w b) (ha : 0 < a) (hc : 0 < c)
    (Bad : Pt n → Pt n → Prop) (X : Pt n) :
    ∃ (G : Fam n) (v : Pt n → ℝ), (G ⊆ restrictH H X ∧ pack G v c ∧
      ∀ E ∈ G, ∀ T ⊆ E, ¬ Bad X T) ∧
      total H (rawW w a X) ≤ total G v + overLoss H (rawW w a X) c +
        total H (rawW w a X)/32 + 8*(total H (rawW w a X) - total H w)^2 +
        ∑ T : Pt n, ind (Bad X T) * c ^ T.card := by
  let u := rawW w a X
  have hn : ∀ E ∈ H, 0 ≤ u E := fun _ hE => rawW_nn hp ha X hE
  obtain ⟨J,hJ,hk,hl⟩ := clip_over H u hc hn
  have hj : J ⊆ H := fun E hE => (hJ E hE).1
  have hW : total J u ≤ total H u :=
    sum_le_sum_of_subset_of_nonneg hj (fun E hE _ => hn E hE)
  obtain ⟨v,hv,hv'⟩ := clip_scale J u (fun E hE => (hJ E hE).2.le) hk hW hp.2.1
  obtain ⟨G,hG,hp',hgood,hg'⟩ := clip_bad (Bad X) hv
  refine ⟨G,v,⟨?_,hp',hgood⟩,?_⟩
  · intro E hE
    obtain ⟨ha',hb'⟩ := hJ E (hG hE)
    refine mem_filter.mpr ⟨ha',?_⟩
    by_contra h
    simp [u,rawW,ind_not h] at hb'
  · unfold u at hl hv'
    linarith

theorem clip_pack {n d : ℕ} {H : Fam n} {w : Pt n → ℝ} {b a : ℝ}
    (hd : 1 ≤ d) (hr : rankLE H d) (_he : ∅ ∉ H) (hp : pack H w b)
    (hb : 0 < b) (ha : 0 < a) (_hau : a ≤ 1)
    (hs : DD d * b / a ≤ (1 / DD d)^4) {Ω : Type} (A : Avg Ω) (B : Ω → Pt n)
    (hB : ∀ S : Pt n, A (fun i => ind (S ⊆ B i)) = a ^ S.card)
    (Bad : Pt n → Pt n → Prop)
    (hc : A (fun i => ∑ T : Pt n, ind (Bad (B i) T) * (DD d * b / a)^T.card) ≤ total H w / 100) :
    ∃ (F : Pt n → Fam n) (w' : Pt n → Pt n → ℝ),
      (∀ X, F X ⊆ restrictH H X ∧ pack (F X) (w' X) (DD d * b / a) ∧
        ∀ E ∈ F X, ∀ T ⊆ E, ¬ Bad X T) ∧
      (9/10:ℝ) * total H w ≤ A (fun i => total (F (B i)) (w' (B i))) := by
  have hD : 0 < DD d := lt_of_lt_of_le (by norm_num) (DD_ge hd)
  have hc' : 0 < DD d * b / a := by positivity
  choose F v hF hl using clip_point hp ha hc' Bad
  refine ⟨F,v,hF,?_⟩
  have h := A.mono (fun i _ => hl (B i))
  rw [A.add,A.add,A.add,A.add,A.mul (8:ℝ),A.div,rawW_avg H w ha hB] at h
  have hn : 0 ≤ total H w := sum_nonneg hp.1
  have h1 := rawW_variance hd hr hp hb ha hs hB
  have h2 := rawW_over hd hr hp hb ha hs hB
  linarith


end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

def StepProp : Prop := ∀ {n d N l : ℕ} {K H : Fam n} {p t b : ℝ} {w : Pt n → ℝ},
  Law K p t → Stage d N l → rankLE H d → H ⊆ K → ∅ ∉ H → pack H w b → 0 < b →
  DD d * b / eta d N l ≤ rho (p/8) * (1/DD d)^(3*l+4) →
  0 < total H w → prob K t (hit H) ≤ rare N * total H w →
  ∃ (F : Fam n) (g : Pt n → ℝ), F ⊆ H ∧ pack F g (DD d * b / eta d N l) ∧
    0 < total F g ∧ prob K t (hit F) ≤ rare N ^ 2 * total F g

variable {n d h I : ℕ} {K H : Fam n} {p t q : ℝ}

def schedulePrice (d : ℕ) (q : ℝ) (l : ℕ → ℕ) (i : ℕ) : ℝ :=
  (2*(d:ℝ)*q) * ∏ j ∈ range i, DD d ^ (8*l j+5) * (2:ℝ)^((2^j+l j-1)/l j)

lemma price_step (d : ℕ) (q : ℝ) (l : ℕ → ℕ) (i : ℕ) :
    schedulePrice d q l (i+1) = DD d * schedulePrice d q l i / eta d (2^i) (l i) := by
  have e : eta d (2^i) (l i) =
      1 / (DD d ^ (8*l i+4) * (2:ℝ)^((2^i+l i-1)/l i)) := by
    unfold eta beta theta
    rw [← pow_mul,show 4*(2*l i) = 8*l i by omega,← mul_assoc,← pow_add,
      one_div_pow,one_div_pow,one_div_mul_one_div]
  rw [e,div_div_eq_mul_div,div_one]
  unfold schedulePrice
  rw [prod_range_succ,show 8*l i+5 = 8*l i+4+1 from rfl,pow_succ' (DD d) (8*l i+4)]
  ring

lemma price_pos (hd : 1 ≤ d) (hq : 0 < q) (l : ℕ → ℕ) (i : ℕ) :
    0 < schedulePrice d q l i := by
  have hD : 0 < DD d := lt_of_lt_of_le (by norm_num) (DD_ge hd)
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  unfold schedulePrice
  exact mul_pos (by positivity) (prod_pos fun _ _ => by positivity)

lemma price_mono (hd : 1 ≤ d) (hq : 0 < q) (l : ℕ → ℕ) :
    Monotone (schedulePrice d q l) := by
  apply monotone_nat_of_le_succ
  intro i
  have hD : 1 ≤ DD d := le_trans (by norm_num) (DD_ge hd)
  have h0 := (price_pos hd hq l i).le
  unfold schedulePrice at h0 ⊢
  rw [prod_range_succ,← mul_assoc]
  exact le_mul_of_one_le_right h0
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (one_le_pow₀ (by norm_num)))

lemma price_bound (law : Law K p t) (hq : 0 < q) (hh : 1 ≤ h) (hd : h ≤ d)
    (hs : 64 * (2048:ℝ)^4 * 2^(100*((d+h-1)/h)) * DD d^(100*h) * q ≤ p) :
    ∃ (J : ℕ) (l : ℕ → ℕ), 8*d+1 < 2^J ∧
      (∀ i < J, Stage d (2^i) (l i) ∧ DD d * schedulePrice d q l i / eta d (2^i) (l i)
        ≤ rho (p/8) * (1/DD d)^(3*l i+4)) ∧
      2*(d:ℝ)*schedulePrice d q l J ≤ rho t := by
  obtain ⟨J,l,hJ,hl,hb⟩ := schedule_budget hh hd
  have h0 := hh.trans hd
  have h1 : 1 ≤ DD d := le_trans (by norm_num) (DD_ge h0)
  have hD : 0 < DD d := by linarith
  have hb' : schedulePrice d q l J * DD d ^ (3*h+4) ≤ p/16 := by
    have h2 := (mul_le_mul_of_nonneg_right hb hq.le).trans hs
    unfold schedulePrice
    linarith only [h2]
  refine ⟨J,l,hJ,?_,?_⟩
  · intro i hi
    obtain ⟨hn,ht,hu⟩ := hl i hi
    refine ⟨⟨h0,one_le_pow₀ (by decide),hn,ht,hu.trans hd⟩,?_⟩
    rw [← price_step,one_div_pow,← div_eq_mul_one_div]
    apply (le_div_iff₀ (pow_pos hD _)).mpr
    have h2 := rho_low law.sp (by linarith [law.pu])
    apply le_trans _ (hb'.trans (show p/16 ≤ rho (p/8) by linarith))
    exact mul_le_mul (price_mono h0 hq l hi)
      (pow_le_pow_right₀ h1 (show 3*l i+4 ≤ 3*h+4 by omega))
      (pow_nonneg hD.le _) (price_pos h0 hq l J).le
  · have h2 : 2*(d:ℝ) ≤ DD d ^ (3*h+4) := by
      apply le_trans (b:=DD d)
      · unfold DD; linarith [Nat.cast_nonneg (α:=ℝ) d]
      simpa using pow_le_pow_right₀ h1 (by omega : 1 ≤ 3*h+4)
    rw [mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_left h2 (price_pos h0 hq l J).le)
    apply hb'.trans
    linarith [law.pp,law.tl,rho_low law.tp (law.tu.trans law.pu)]

lemma rare_square (i : ℕ) : rare (2^(i+1)) = rare (2^i) ^ 2 := by
  unfold rare
  rw [pow_succ, pow_mul]

lemma schedule_reach (step : StepProp) (law : Law K p t)
    (hd : 1 ≤ d) (hq : 0 < q) (hr : rankLE H d) (hk : H ⊆ K) (he : ∅ ∉ H)
    (hbad : 2 * prob K t (hit H) < min 1 (tau q H))
    {l : ℕ → ℕ} (hl : ∀ i < I, Stage d (2^i) (l i) ∧
      DD d * schedulePrice d q l i / eta d (2^i) (l i)
        ≤ rho (p/8) * (1/DD d)^(3*l i+4)) :
    ∃ (F : Fam n) (g : Pt n → ℝ), F ⊆ H ∧ pack F g (schedulePrice d q l I) ∧
      0 < total F g ∧ prob K t (hit F) ≤ rare (2^I) * total F g := by
  induction I with
  | zero =>
    obtain ⟨w,hp,hu⟩ := get_pack hd hq hr he
    refine ⟨H,w,Subset.rfl,by simpa [schedulePrice] using hp,?_,?_⟩
    · linarith [pn K law.tp (hit H)]
    · norm_num [rare]
      linarith
  | succ i ih =>
    obtain ⟨G,w,hG,hp,hu,hv⟩ := ih (fun j hj => hl j (by omega))
    obtain ⟨st,hb⟩ := hl i (Nat.lt_succ_self i)
    obtain ⟨F,g,hF,ha,hb,hc⟩ := step law st
      (fun E h => hr E (hG h)) (hG.trans hk) (fun h => he (hG h))
      hp (price_pos hd hq l i) hb hu hv
    rw [price_step,rare_square]
    exact ⟨F,g,hF.trans hG,ha,hb,hc⟩

lemma rare_terminal (hl : 8*d+1 < (2:ℕ)^I) :
    (2 * (256:ℝ)^d) * rare (2^I) < 1 := by
  unfold rare
  rw [one_div_pow,← div_eq_mul_one_div]
  apply (div_lt_one (by positivity)).mpr
  rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul,← pow_succ']
  exact pow_lt_pow_right₀ (by norm_num) hl

theorem close_internal (step : StepProp) (law : Law K p t) (hq : 0 < q)
    (hh : 1 ≤ h) (hd : h ≤ d)
    (hs : 64 * (2048:ℝ)^4 * 2^(100*((d+h-1)/h)) * DD d^(100*h) * q ≤ p)
    (hk : H ⊆ K) (he : ∅ ∉ H) (hr : rankLE H d) :
    min 1 (tau q H) ≤ 2 * prob K t (hit H) := by
  by_contra! hbad
  obtain ⟨J,l,hJ,hl,hb⟩ := price_bound law hq hh hd hs
  obtain ⟨F,g,hF,hp,hu,hv⟩ := schedule_reach step law (hh.trans hd) hq hr hk he hbad hl
  have hm := pack_terminal law (hh.trans hd) (fun E h => hr E (hF h)) (hF.trans hk)
    hp (price_pos (hh.trans hd) hq l J) hb
  have hc := hm.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [← mul_assoc] at hc
  exact (not_lt_of_ge hc) (mul_lt_of_lt_one_left hu (rare_terminal hJ))

lemma bridge_mass (z : ℝ) (D : Fam n) :
    (∑ X ∈ D, rho z ^ X.card * (1 - rho z) ^ (n-X.card)) =
      Z D z * Real.exp (-z) ^ n := by
  unfold Z
  rw [sum_mul]
  apply sum_congr rfl
  intro X _
  have hx : X.card ≤ n := by simpa using card_le_univ X
  have e : rho z = rate z * Real.exp (-z) := by
    unfold rate rho
    rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have e' : 1 - rho z = Real.exp (-z) := by simp [rho]
  rw [e', e, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hx]

theorem close_schedule (step : StepProp) : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let mass := fun (x : ℝ) (X : Finset (Fin n)) => x ^ X.card * (1-x) ^ (n-X.card)
let rho := fun z : ℝ => 1 - Real.exp (-z)
let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
  sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
let rankLE := fun (H : Finset (Finset (Fin n))) (r : ℕ) => ∀ E ∈ H, E.card ≤ r
let down := fun D : Finset (Finset (Fin n)) => D.Nonempty ∧ ∀ X ∈ D, ∀ Y ⊆ X, Y ∈ D
∀ (K : Finset (Finset (Fin n))) (p q t : ℝ), down K → 0 < q → 0 < p → p ≤ 1 → p/2 < t → t ≤ p →
let mu := fun (z : ℝ) (D : Finset (Finset (Fin n))) =>
  (∑ X ∈ D, mass (rho z) X) / (∑ X ∈ K, mass (rho z) X)
let bound := fun H : Finset (Finset (Fin n)) =>
  min 1 (tau q H) ≤ 2 * mu t (K.filter (hit H))
(∀ D ⊆ K, down D → mu t D ≤ mu (p/8) D ^ 2) →
∀ d h : ℕ, 1 ≤ h → h ≤ d →
64 * (2048:ℝ)^4 * 2^(100*((d+h-1)/h)) * (256*(d:ℝ))^(100*h) * q ≤ p →
∀ H ⊆ K, ∅ ∉ H → rankLE H d → bound H) := by
  intro n U S hit' mass rho' tau' rankLE' down K p q t hK hq hp hp1 ht ht1 mu' bound hcmp
    d h hh hd hs H hk he hr
  have hmu (z : ℝ) (P : Ev n) : mu' z (K.filter P) = prob K z P := by
    change (∑ X ∈ K.filter P, rho z ^ X.card * (1 - rho z) ^ (n-X.card)) /
      (∑ X ∈ K, rho z ^ X.card * (1 - rho z) ^ (n-X.card)) = _
    rw [bridge_mass, bridge_mass, mul_div_mul_right _ _ (pow_ne_zero n (Real.exp_pos _).ne')]
    unfold prob wt
    rw [← sum_div]
    rfl
  have dom : Domain K := by
    obtain ⟨X,hx⟩ := hK.1
    exact ⟨hK.2 X hx ∅ (empty_subset _), fun _ _ h y => hK.2 _ y _ h⟩
  have law : Law K p t := by
    refine ⟨dom,hp,hp1,ht,ht1,?_⟩
    intro P hP
    by_cases hD : (K.filter P).Nonempty
    · have dd : down (K.filter P) := by
        refine ⟨hD, ?_⟩
        intro X hx Y hy
        obtain ⟨a,b⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨dom.down hy a,hP hy b⟩
      have hh := hcmp (K.filter P) (filter_subset _ _) dd
      rw [hmu,hmu] at hh
      exact hh
    · have e : prob K t P = 0 := by
        unfold prob
        rw [not_nonempty_iff_eq_empty.mp hD,sum_empty]
      rw [e]
      exact sq_nonneg _
  have hτ : tau' q H = tau q H := by
    unfold tau' tau
    apply congrArg sInf
    ext x
    constructor
    · rintro ⟨G,_,h0,hG,hx⟩
      exact ⟨G,⟨h0,hG⟩,hx⟩
    · rintro ⟨G,⟨h0,hG⟩,hx⟩
      exact ⟨G,mem_powerset.mpr (fun X _ => mem_powerset.mpr (subset_univ _)),h0,hG,hx⟩
  unfold bound
  rw [hτ,hmu]
  exact close_internal step law hq hh hd hs hk he hr


end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {n d N l i m : ℕ}

private lemma block_pay_nn (h : Stage d N l) (q : Bool) (f : Pt n → Pt n → ℝ)
    (hf : ∀ M B, 0 ≤ f M B) (J : Pt n) (Z : Hist n) :
    0 ≤ pay q d l m f J Z :=
  mul_nonneg (pow_nonneg h.gp.le _) (hf _ _)

private lemma block_fixed (step : PayStep) (h : Stage d N l) (hi : i < m) (hm : m ≤ 2*l)
    (q : Bool) (f : Pt n → Pt n → ℝ) (hf : ∀ M B, 0 ≤ f M B)
    (J R : Pt n) (a : Hist n → ℝ) (ha : ∀ Z, 0 ≤ a Z) (hk : Known i a) :
    (1 - theta d ^ (m-i)) ^ R.card *
      rolls n h (fun Z => a Z * pay q d l m f (R ∪ J) Z) ≤
        rolls n h (fun Z => a Z * pay q d l m f J Z) := by
  have hth : 0 ≤ 1 - theta d ^ (m-i) := sub_nonneg.mpr (pow_le_one₀ h.tp.le h.tu)
  induction R using Finset.induction_on with
  | empty => simp
  | @insert v R hv ih =>
    rw [card_insert_of_notMem hv,pow_succ,mul_assoc,insert_union]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hth _)
    by_cases hx : v ∈ R ∪ J
    · rw [insert_eq_of_mem hx]
      exact mul_le_of_le_one_left ((rolls n h).nonneg
        fun Z _ => mul_nonneg (ha Z) (block_pay_nn h q f hf _ Z))
        (sub_le_self _ (pow_nonneg h.tp.le _))
    exact step hi hm q f hf (R ∪ J) v hx a ha hk h

private lemma block_many (step : PayStep) (h : Stage d N l) (hi : i < m) (hm : m ≤ 2*l)
    (q : Bool) (f : Pt n → Pt n → ℝ) (hf : ∀ M B, 0 ≤ f M B)
    (J R : Hist n → Pt n) (hJ : Known i J) (hR : Known i R)
    (hcard : ∀ Z, (R Z).card ≤ 16*d^2) :
    (1 - 16*(d:ℝ)^2 * theta d ^ (m-i)) *
      rolls n h (fun Z => pay q d l m f (R Z ∪ J Z) Z) ≤
        rolls n h (fun Z => pay q d l m f (J Z) Z) := by
  let X : Hist n → Pt n × {S : Pt n // S.card ≤ 16*d^2} :=
    fun Z => (J Z,⟨R Z,hcard Z⟩)
  have hX : Known i X := by
    intro Z W a
    exact Prod.ext (hJ a) (Subtype.ext (hR a))
  rw [(rolls n h).fiber X, (rolls n h).fiber X (fun Z => pay q d l m f (J Z) Z),mul_sum]
  apply sum_le_sum
  rintro ⟨A,⟨B,hB⟩⟩ _
  let a : Hist n → ℝ := fun Z => ind (X Z = (A,⟨B,hB⟩))
  have ha : ∀ Z, 0 ≤ a Z := fun _ => ind_nn _
  have hk : Known i a := by
    intro Z W hz
    unfold a
    rw [hX hz]
  have hth : 0 ≤ theta d ^ (m-i) := pow_nonneg h.tp.le _
  have hth' : theta d ^ (m-i) ≤ 1 := pow_le_one₀ h.tp.le h.tu
  have hc : 1 - 16*(d:ℝ)^2 * theta d ^ (m-i) ≤ (1 - theta d ^ (m-i)) ^ B.card := by
    have hb : (B.card:ℝ) ≤ 16*(d:ℝ)^2 := by exact_mod_cast hB
    rw [sub_eq_add_neg,sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) B.card)
    linarith [mul_le_mul_of_nonneg_right hb hth]
  have hfiber (Z : Hist n) (e : X Z = (A,⟨B,hB⟩)) : J Z = A ∧ R Z = B :=
    ⟨congrArg Prod.fst e,congrArg (fun Q => Q.2.val) e⟩
  calc
    _ = (1 - 16*(d:ℝ)^2 * theta d ^ (m-i)) *
        rolls n h (fun Z => a Z * pay q d l m f (B ∪ A) Z) := by
      congr 1
      apply Avg.congr
      intro Z _
      apply ind_move
      intro e
      rw [(hfiber Z e).1,(hfiber Z e).2]
    _ ≤ rolls n h (fun Z => a Z * pay q d l m f A Z) := by
      refine le_trans ?_ (block_fixed step h hi hm q f hf A B a ha hk)
      exact mul_le_mul_of_nonneg_right hc ((rolls n h).nonneg
        fun Z _ => mul_nonneg (ha Z) (block_pay_nn h q f hf _ Z))
    _ = _ := by
      apply Avg.congr
      intro Z _
      apply ind_move
      intro e
      rw [(hfiber Z e).1]

private def block_fee (d : ℕ) (T U : Pt n) : ℝ :=
  16*(d:ℝ)^2 * theta d ^ (2*T.card-(2*U.card+1))

private lemma block_fee_nn (h : Stage d N l) (T U : Pt n) : 0 ≤ block_fee d T U :=
  mul_nonneg (by positivity) (pow_nonneg h.tp.le _)

private lemma block_budget (h : Stage d N l) (T : Pt n) (ht : T.card < l) :
    (∑ U ∈ T.powerset with U ⊂ T, block_fee d T U) ≤ 1/2 := by
  have hsum : (∑ U ∈ T.powerset with U ⊂ T, theta d ^ (2*T.card-(2*U.card+1))) ≤
      (1+theta d)^T.card - 1 := by
    have hx : T ∈ T.powerset := mem_powerset.mpr (Subset.refl _)
    have hpow := sum_pow_mul_eq_add_pow 1 (theta d) T
    simp only [one_pow,one_mul] at hpow
    rw [← add_sum_erase _ _ hx,Nat.sub_self,pow_zero] at hpow
    rw [← hpow,add_sub_cancel_left]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=T.powerset.filter (fun U => U ⊂ T)) ?_ ?_)
    · apply sum_le_sum
      intro U hu
      have := card_lt_card (mem_filter.mp hu).2
      exact pow_le_pow_of_le_one h.tp.le h.tu (by omega)
    · intro U hu
      exact mem_erase.mpr ⟨(Finset.ssubset_iff_subset_ne.mp (mem_filter.mp hu).2).2,(mem_filter.mp hu).1⟩
    · exact fun _ _ _ => pow_nonneg h.tp.le _
  have D := h.dp
  have hD : (1:ℝ) ≤ d := by exact_mod_cast h.hd
  have hsm : 2*(d:ℝ)*theta d ≤ 1 := by
    have hv : theta d ≤ 1/DD d := by
      simpa [theta] using pow_le_pow_of_le_one h.turn.1.le h.turn.2 (by decide : 1 ≤ 4)
    apply (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 2*(d:ℝ))).trans
    field_simp
    unfold DD
    linarith
  have hsum' : (1+theta d)^T.card - 1 ≤ 2*(d:ℝ)*theta d := by
    have hh := pow_le_pow_right₀ (le_add_of_nonneg_right h.tp.le : 1 ≤ 1+theta d)
      (ht.le.trans h.hld)
    linarith [pow_linear_bound h.tp.le hsm]
  unfold block_fee
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum.trans hsum') (by positivity : (0:ℝ) ≤ 16*(d:ℝ)^2)).trans ?_
  unfold theta
  field_simp
  unfold DD
  norm_num
  linarith [show (0:ℝ) ≤ (d:ℝ)^3 by positivity, mul_le_mul_of_nonneg_right hD (show (0:ℝ) ≤ (d:ℝ)^3 by positivity)]

theorem pay_all (step : PayStep) {n d N l : ℕ} (h : Stage d N l) (q : Bool)
    (f : Pt n → Pt n → ℝ) (hf : ∀ M B, 0 ≤ f M B)
    (C : Hist n → Pt n → Pt n) (hC : ∀ Z U, (C Z U).card ≤ 16*d^2)
    (hK : ∀ U, Known (2*U.card+1) (fun Z => C Z U)) (T : Pt n) (ht : T.card < l) :
    rolls n h (fun Z => pay q d l (2*T.card) f
      (((T.powerset.filter (fun U => U ⊂ T)).biUnion (C Z)) \ T) Z) ≤
      2 * rolls n h (fun Z => f (live (2*T.card) Z) (seenB q l Z)) := by
  let P := T.powerset.filter (fun U => U ⊂ T)
  let J : Fam n → Hist n → Pt n := fun A Z => A.biUnion (C Z) \ T
  let V : Fam n → ℝ := fun A => rolls n h (fun Z => pay q d l (2*T.card) f (J A Z) Z)
  let cost : Fam n → ℝ := fun A => ∑ U ∈ A, block_fee d T U
  have vnn (A : Fam n) : 0 ≤ V A :=
    (rolls n h).nonneg (fun Z _ => block_pay_nn h q f hf _ Z)
  have cnn (A : Fam n) : 0 ≤ cost A := sum_nonneg (fun U _ => block_fee_nn h T U)
  have csm (A : Fam n) (ha : A ⊆ P) : cost A ≤ 1/2 :=
    (sum_le_sum_of_subset_of_nonneg ha (fun U _ _ => block_fee_nn h T U)).trans
      (block_budget h T ht)
  have key (A : Fam n) (ha : A ⊆ P) : (1 - cost A) * V A ≤ V ∅ := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hem : A = ∅
      · subst A
        simp [cost]
      obtain ⟨U,hu,hmax⟩ := exists_max_image A Finset.card (nonempty_iff_ne_empty.mpr hem)
      have hlt := card_lt_card (mem_filter.mp (ha hu)).2
      let B := A.erase U
      let R : Hist n → Pt n := fun Z => C Z U \ T
      have hb : B ⊆ P := (erase_subset U A).trans ha
      have hcut : B ⊂ A := erase_ssubset hu
      have hJ : Known (2*U.card+1) (J B) := by
        intro Z W hz
        have heq : B.biUnion (C Z) = B.biUnion (C W) := by
          apply biUnion_congr rfl
          intro S hs
          have hle := hmax S (mem_erase.mp hs).2
          exact hK S (hz.cut (by omega))
        unfold J
        rw [heq]
      have hR : Known (2*U.card+1) R := by
        intro Z W hz
        have e : C Z U = C W U := hK U hz
        unfold R
        rw [e]
      have hr : ∀ Z, (R Z).card ≤ 16*d^2 :=
        fun Z => (card_le_card sdiff_subset).trans (hC Z U)
      have hsplit (Z : Hist n) : J A Z = R Z ∪ J B Z := by
        unfold J R B
        rw [← union_sdiff_distrib, ← biUnion_insert,insert_erase hu]
      have hstep : (1 - block_fee d T U) * V A ≤ V B := by
        unfold V
        simp_rw [hsplit]
        exact block_many step h (show 2*U.card+1 < 2*T.card by omega) (by omega)
          q f hf (J B) R hJ hR hr
      have heq : cost A = block_fee d T U + cost B := (add_sum_erase _ _ hu).symm
      refine le_trans ?_ (ih B hcut hb)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hstep
        (show 0 ≤ 1 - cost B by linarith [csm B hb]))
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (vnn A)
      rw [heq]
      linarith [mul_nonneg (cnn B) (block_fee_nn h T U)]
  have h0 : V ∅ = rolls n h (fun Z => f (live (2*T.card) Z) (seenB q l Z)) := by
    simp [V, J, pay]
  change V P ≤ _
  rw [← h0]
  have hhalf : (1/2:ℝ) * V P ≤ V ∅ :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [csm P (Subset.refl P)] :
      (1/2:ℝ) ≤ 1 - cost P) (vnn P)) (key P (Subset.refl P))
  linarith

end
end SC21
