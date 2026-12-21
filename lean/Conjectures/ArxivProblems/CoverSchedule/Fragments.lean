import Mathlib
import Conjectures.ArxivProblems.CoverSchedule.Core

namespace SC21
open Finset
open scoped Classical
noncomputable section

variable {n d l N : ℕ} {K H : Fam n} {p t W : ℝ}

def localCost {n : ℕ} (K G : Fam n) (p t : ℝ) (d N : ℕ) (T : Pt n) : ℝ :=
  ind (¬ heavy K G p d N T) * ((129/128:ℝ)^2 * rho t ^ T.card * charge K G p T ^ 2 +
    (1/DD d)^(30*d) * prob K t (piv G T))

private lemma label_pow_bound {a : ℝ} (ha : 0 ≤ a) (h : 2*(d:ℝ)*a ≤ 1) :
    (1+a)^d ≤ 1 + 2*(d:ℝ)*a := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast at h ⊢
    have h0 : 2*(d:ℝ)*a ≤ 1 := by linarith
    have h1 := ih h0
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show (1+a)^d ≤ 2 by linarith) ha]

private lemma label_rate (hd : 1 ≤ d) :
    (1+1/DD d)^d ≤ 1+1/128 := by
  have D : 0 < DD d := by linarith [DD_ge hd]
  have h : 2*(d:ℝ)*(1/DD d) = 1/128 := by
    field_simp
    unfold DD
    ring
  rw [← h]
  exact label_pow_bound (by positivity) (by rw [h]; norm_num)

theorem tag_count {n d l : ℕ} {E : Pt n} (hd : 1 ≤ d) (_hl : 1 ≤ l) (he : E.card ≤ d) :
    ((E.powerset.filter (fun T => T.card < l)).card : ℝ) *
      (2 * DD d ^ (2*l) * zeta d l) ≤ 1/64 := by
  have D : 0 < DD d := by linarith [DD_ge hd]
  have ha : 0 < 1/DD d := by positivity
  have ha1 : 1/DD d ≤ 1 := (div_le_one D).mpr (by linarith [DD_ge hd])
  have hid : 2 * DD d ^ (2*l) * zeta d l = 2 * (1/DD d)^l := by
    unfold zeta
    rw [show 3*l = 2*l+l by omega, pow_add]
    field_simp
    rw [← mul_pow, mul_one_div, div_self D.ne', one_pow]
  rw [hid]
  let B := E.powerset.filter (fun T => T.card < l)
  calc
    _ = ∑ _T ∈ B, 2 * (1/DD d)^l := by simp [B]
    _ ≤ ∑ T ∈ B, (2 * (1/DD d)) * (1/DD d)^T.card := by
      apply sum_le_sum
      intro T hT
      have ht : T.card < l := (mem_filter.mp hT).2
      rw [mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha1 ht) (by norm_num)
    _ ≤ ∑ T ∈ E.powerset, (2 * (1/DD d)) * (1/DD d)^T.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (2 * (1/DD d)) * (1+1/DD d)^E.card := by rw [← mul_sum,sumPow]
    _ ≤ (2 * (1/DD d)) * 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (pow_le_pow_right₀ (by linarith : 1 ≤ 1+1/DD d) he).trans
        ((label_rate hd).trans (by norm_num))
    _ ≤ 1/64 := by
      have a := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
        (by norm_num : (0:ℝ) < 256) (DD_ge hd))
      linarith

private lemma label_count_sum (hr : rankLE H d) (G : ℕ → Fam n)
    (hG : ∀ m, G m ⊆ H) (X : Pt n) (A : Fam n)
    (hA : ∀ T ∈ A, T = ∅ ∨ piv (G T.card) T X) {a : ℝ} (ha : 0 ≤ a) :
    (∑ T ∈ A, a ^ T.card) ≤ (1+a)^d := by
  have hmap : ∀ T ∈ A, T.card ∈ range (d+1) := by
    intro T hT
    apply mem_range.mpr
    rcases hA T hT with rfl | h
    · simp
    obtain ⟨E,hE,hs⟩ := h.1
    exact Nat.lt_succ_of_le ((card_le_card (h.2 E hE hs)).trans (hr E (hG _ hE)))
  rw [add_comm,add_pow]
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro m _
  obtain ⟨E,he,hex⟩ : ∃ E : Pt n, E.card ≤ d ∧ ∀ T, piv (G m) T X → T ⊆ E := by
    by_cases h : hit (G m) X
    · obtain ⟨E,hE,hs⟩ := h
      exact ⟨E,hr E (hG _ hE),fun _ h => h.2 E hE hs⟩
    exact ⟨∅,by simp,fun _ h' => (h h'.1).elim⟩
  have hsub : A.filter (fun T => T.card = m) ⊆ E.powersetCard m := by
    intro T hT
    obtain ⟨hT,hc⟩ := mem_filter.mp hT
    refine mem_powersetCard.mpr ⟨?_,hc⟩
    rcases hA T hT with rfl | h
    · exact empty_subset _
    rw [hc] at h
    exact hex _ h
  calc
    _ ≤ ∑ T ∈ E.powersetCard m, a ^ T.card :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg ha _)
    _ = ∑ _T ∈ E.powersetCard m, a ^ m :=
      sum_congr rfl (fun _ h => congrArg (a ^ ·) (mem_powersetCard.mp h).2)
    _ ≤ a^m * 1^(d-m) * ↑(d.choose m) := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, one_pow, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose m he) (by positivity)

private lemma label_piv_sum (hr : rankLE H d) (G : ℕ → Fam n) (hG : ∀ m, G m ⊆ H)
    {z a : ℝ} (hz : 0 < z) (ha : 0 ≤ a) :
    (∑ T ∈ (univ : Fam n).erase ∅, a ^ T.card * prob K z (piv (G T.card) T)) ≤
      ((1+a)^d - 1) * prob K z (hit H) := by
  simp only [prob, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro X _
  let A := (univ : Fam n).erase ∅
  let B := A.filter (fun T => piv (G T.card) T X)
  have hB : ∅ ∉ B := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hbound : (∑ T ∈ B, a ^ T.card) ≤ (1+a)^d - 1 := by
    have h := label_count_sum hr G hG X (insert ∅ B) (by
      intro T hT
      rcases mem_insert.mp hT with he | ht
      · exact Or.inl he
      · exact Or.inr (mem_filter.mp ht).2) ha
    rw [sum_insert hB, card_empty, pow_zero] at h
    linarith
  have hrewrite :
      (∑ T ∈ A, a ^ T.card * (if piv (G T.card) T X then wt K z X else 0)) =
        (∑ T ∈ B, a ^ T.card) * wt K z X := by
    simp [B, sum_mul, sum_filter]
  rw [hrewrite]
  by_cases h : hit H X
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right hbound (wn hz X)
  have hzero : B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨E,hE,hs⟩ := (mem_filter.mp hT).2.1
    exact h ⟨E,hG _ hE,hs⟩
  simp [hzero,h]

private lemma label_piv_all (hr : rankLE H d) (G : ℕ → Fam n) (hG : ∀ m, G m ⊆ H)
    {z : ℝ} (hz : 0 < z) :
    (∑ T : Pt n, prob K z (piv (G T.card) T)) ≤ 2^d * prob K z (hit H) := by
  have a := label_piv_sum (K:=K) hr G hG hz (show (0:ℝ) ≤ 1 by norm_num)
  norm_num only [one_pow,one_mul,show (1:ℝ)+1=2 by norm_num] at a
  have b : prob K z (piv (G (∅ : Pt n).card) ∅) ≤ prob K z (hit H) := by
    apply pmono hz
    intro X _ h
    obtain ⟨E,hE,hs⟩ := h.1
    exact ⟨E,hG _ hE,hs⟩
  rw [← add_sum_erase _ _ (mem_univ (∅ : Pt n))]
  linarith

private lemma label_small_sum (law : Law K p t) (hd : 1 ≤ d)
    (hr : rankLE H d) (hP : prob K t (hit H) ≤ rare N * W)
    (G : ℕ → Fam n) (hG : ∀ m, G m ⊆ H) :
    (∑ T ∈ (univ : Fam n).erase ∅, (1/DD d) ^ T.card * prob K (p/8) (piv (G T.card) T)) ≤
      (1/128:ℝ) * (rare N * W) := by
  have D : 0 < DD d := by linarith [DD_ge hd]
  apply (label_piv_sum hr G hG law.sp (by positivity)).trans
  exact mul_le_mul (by linarith [label_rate hd]) ((law.rise (hit_up H)).trans hP)
    (pn K law.sp _) (by norm_num)

private lemma label_heavy_one {U : Fam n} {T : Pt n} {b : ℝ} (law : Law K p t)
    (hd : 1 ≤ d) (hb : 0 < b) (hbs : b ≤ rho (p/8) * (1/DD d)^(3*l+4)) :
    rare N * (ind (T.card < l ∧ heavy K U p d N T) * b ^ T.card) ≤
      zeta d l * ((1/DD d) ^ T.card * prob K (p/8) (piv U T)) := by
  have D : 0 < DD d := by linarith [DD_ge hd]
  have ha : 0 < 1/DD d := by positivity
  have ha1 : 1/DD d ≤ 1 := (div_le_one D).mpr (by linarith [DD_ge hd])
  have hz : 0 < zeta d l := pow_pos ha _
  have hδ : 0 < delta d := pow_pos ha _
  have hs := rho_pos law.sp
  have hu : 0 < rare N := by unfold rare; positivity
  have hprob := pn K law.sp (piv U T)
  by_cases h : T.card < l ∧ heavy K U p d N T
  · rw [ind_of h,one_mul]
    have hm : 1 ≤ T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h.2.1)
    have hscale : b ≤ zeta d l * ((1/DD d) * (rho (p/8) * delta d)) := by
      apply hbs.trans
      calc
        _ ≤ rho (p/8) * (1/DD d)^(3*l+3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha1 (by omega)) hs.le
        _ = _ := by unfold zeta delta; rw [pow_add]; ring
    have hzn : zeta d l ^ T.card ≤ zeta d l := by
      simpa using pow_le_pow_of_le_one hz.le (pow_le_one₀ ha.le ha1) hm
    have hrho : rare N * delta d ^ T.card * rho (p/8) ^ T.card ≤
        prob K (p/8) (piv U T) := by
      exact (lt_div_iff₀ (pow_pos hs _)).mp h.2.2 |>.le
    calc
      _ ≤ rare N * (zeta d l * (1/DD d * (rho (p/8) * delta d))) ^ T.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hscale _) hu.le
      _ = zeta d l ^ T.card * ((1/DD d) ^ T.card *
          (rare N * delta d ^ T.card * rho (p/8) ^ T.card)) := by
        simp only [mul_pow]; ring
      _ ≤ _ := by gcongr
  rw [ind_not h,zero_mul,mul_zero]
  positivity

theorem sum_heavy (law : Law K p t) (hd : 1 ≤ d) (_hl : 1 ≤ l) (_hld : l ≤ d)
    (_hN : 1 ≤ N) (_hNd : N ≤ 8*d) (hW : 0 < W) (_hW1 : W ≤ 1)
    (hr : rankLE H d) (hP : prob K t (hit H) ≤ rare N * W)
    (G : ℕ → Fam n) (hG : ∀ m, G m ⊆ H)
    {b : ℝ} (hb : 0 < b) (hbs : b ≤ rho (p/8) * (1/DD d)^(3*l+4)) :
    (∑ T : Pt n, ind (T.card < l ∧ heavy K (G T.card) p d N T) * b ^ T.card) ≤
      zeta d l * (W/100) := by
  have hu : 0 < rare N := by unfold rare; positivity
  have D : 0 < DD d := by linarith [DD_ge hd]
  have hz : 0 < zeta d l := by unfold zeta; positivity
  rw [← add_sum_erase _ _ (mem_univ (∅ : Pt n))]
  have h0 : ¬ ((∅ : Pt n).card < l ∧ heavy K (G (∅ : Pt n).card) p d N ∅) :=
    fun h => h.2.1 rfl
  rw [ind_not h0,zero_mul,zero_add]
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sum]
  calc
    _ ≤ ∑ T ∈ (univ : Fam n).erase ∅, zeta d l *
        ((1/DD d)^T.card * prob K (p/8) (piv (G T.card) T)) :=
      sum_le_sum (fun _ _ => label_heavy_one law hd hb hbs)
    _ ≤ zeta d l * ((1/128:ℝ) * (rare N * W)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (label_small_sum law hd hr hP G hG) hz.le
    _ ≤ _ := by linarith [mul_pos hz (mul_pos hu hW)]

private def labelLight (K U : Fam n) (p t : ℝ) (d N : ℕ) (T : Pt n) : ℝ :=
  ind (¬heavy K U p d N T) * (rho t ^ T.card * charge K U p T ^ 2)

private lemma label_light_one {U : Fam n} {T : Pt n} (law : Law K p t)
    (hd : 1 ≤ d) (hT : T ≠ ∅) :
    labelLight K U p t d N T ≤ rare N *
      ((1/DD d)^T.card * prob K (p/8) (piv U T)) := by
  have D : 0 < DD d := by linarith [DD_ge hd]
  have ha : 0 < 1/DD d := by positivity
  have hδ : 0 < delta d := pow_pos ha _
  have hs := rho_pos law.sp
  have ht := rho_pos law.tp
  have hu : 0 < rare N := by unfold rare; positivity
  have hprob := pn K law.sp (piv U T)
  have hc : 0 ≤ charge K U p T := div_nonneg hprob (pow_pos hs _).le
  unfold labelLight
  by_cases h : heavy K U p d N T
  · rw [ind_not (not_not.mpr h),zero_mul]
    positivity
  rw [ind_of h,one_mul]
  have hch : charge K U p T ≤ rare N * delta d ^ T.card :=
    le_of_not_gt (fun h' => h ⟨hT,h'⟩)
  have hrt : rho t * delta d ≤ 1/DD d * rho (p/8) := by
    unfold delta
    field_simp
    exact law.rcompare.trans (mul_le_mul_of_nonneg_right (by linarith [DD_ge hd]) hs.le)
  calc
    _ ≤ rho t ^ T.card * ((rare N * delta d ^ T.card) * charge K U p T) := by
      rw [sq]
      gcongr
    _ = rare N * ((rho t * delta d)^T.card * charge K U p T) := by rw [mul_pow]; ring
    _ ≤ rare N * ((1/DD d * rho (p/8))^T.card * charge K U p T) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_assoc, charge, mul_div_cancel₀ _ (pow_pos hs _).ne']

private lemma label_root {U : Fam n} (law : Law K p t) (hN : 1 ≤ N)
    (hW : 0 < W) (hW1 : W ≤ 1) (hU : U ⊆ H)
    (hP : prob K t (hit H) ≤ rare N * W) :
    labelLight K U p t d N ∅ ≤ (3/5:ℝ)^2 * rare N ^ 2 * W := by
  have hu : 0 < rare N := by unfold rare; positivity
  have hu' : rare N ≤ 1/2 := by
    simpa [rare] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hN
  have ht : prob K t (hit H) ≤ 1/2 :=
    hP.trans ((mul_le_of_le_one_right hu.le hW1).trans hu')
  have hc : lower (fun X => ¬ hit H X) := fun _ _ hs h b => h (hit_up H hs b)
  have a := law.sq hc
  rw [pc law.toDomain law.tp, pc law.toDomain law.sp] at a
  have b := pn K law.sp (hit H)
  have c := (law.rise (hit_up H)).trans ht
  have hs : prob K (p/8) (hit H) ≤ 1/3 := by nlinarith
  have hs' : prob K (p/8) (hit H) ≤ 3/5 * (rare N * W) := by nlinarith
  have hsub : prob K (p/8) (piv U ∅) ≤ prob K (p/8) (hit H) := by
    apply pmono law.sp
    intro X _ hx
    obtain ⟨E,hE,hx⟩ := hx.1
    exact ⟨E,hU hE,hx⟩
  have h0 : ¬ heavy K U p d N ∅ := fun h => h.1 rfl
  unfold labelLight charge
  rw [ind_of h0,card_empty,pow_zero,pow_zero,div_one,one_mul,one_mul]
  calc
    _ ≤ (3/5 * (rare N * W))^2 :=
      pow_le_pow_left₀ (pn K law.sp _) (hsub.trans hs') _
    _ = (3/5:ℝ)^2 * rare N ^ 2 * W * W := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hW1

private lemma label_excess (hd : 1 ≤ d) (hNd : N ≤ 8*d) :
    (1/DD d)^(30*d) * 2^d ≤ (1/1024:ℝ) * rare N := by
  have D : 0 < DD d := by linarith [DD_ge hd]
  have h : 1/DD d ≤ 1/2 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [DD_ge hd])
  have hbase : (1/DD d)^30 * 2 ≤ (1/1024:ℝ)*(1/2)^8 := by
    calc
      _ ≤ ((1:ℝ)/2)^30 * 2 := by gcongr
      _ ≤ _ := by norm_num
  have hcoef : ((1:ℝ)/1024)^d ≤ 1/1024 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/1024) (by norm_num) hd
  rw [pow_mul, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hbase d).trans ?_
  rw [mul_pow, ← pow_mul,rare]
  exact mul_le_mul hcoef (pow_le_pow_of_le_one (by norm_num) (by norm_num) hNd)
    (by positivity) (by norm_num)

private lemma label_light_sum (law : Law K p t) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hW : 0 < W) (hW1 : W ≤ 1) (hr : rankLE H d)
    (hP : prob K t (hit H) ≤ rare N * W) (G : ℕ → Fam n) (hG : ∀ m, G m ⊆ H) :
    (∑ T : Pt n, labelLight K (G T.card) p t d N T) ≤
      ((3/5:ℝ)^2 + 1/128) * rare N ^ 2 * W := by
  have hu : 0 < rare N := by unfold rare; positivity
  have hrest : (∑ T ∈ (univ : Fam n).erase ∅, labelLight K (G T.card) p t d N T) ≤
      rare N * ((1/128:ℝ) * (rare N * W)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (label_small_sum law hd hr hP G hG) hu.le)
    rw [mul_sum]
    exact sum_le_sum (fun _ hT => label_light_one law hd (mem_erase.mp hT).1)
  rw [← add_sum_erase _ _ (mem_univ (∅ : Pt n))]
  exact (add_le_add (label_root law hN hW hW1 (hG _) hP) hrest).trans_eq (by ring)

private lemma label_local_le (law : Law K p t) (hd : 1 ≤ d) (U : Fam n) (T : Pt n) :
    ind (T.card < l) * localCost K U p t d N T ≤
      (129/128:ℝ)^2 * labelLight K U p t d N T +
      (1/DD d)^(30*d) * prob K t (piv U T) := by
  have D : 0 < DD d := by linarith [DD_ge hd]
  have ht := rho_pos law.tp
  have ht' := pn K law.tp (piv U T)
  have hi := ind_nn (¬heavy K U p d N T)
  have hlocal : 0 ≤ localCost K U p t d N T := by unfold localCost; positivity
  apply (mul_le_of_le_one_left hlocal (ind_le _)).trans
  unfold localCost labelLight
  rw [mul_add]
  apply add_le_add
  · exact le_of_eq (by ring)
  · exact mul_le_of_le_one_left (by positivity) (ind_le _)

theorem sum_localCost (law : Law K p t) (hd : 1 ≤ d) (_hl : 1 ≤ l) (_hld : l ≤ d)
    (hN : 1 ≤ N) (hNd : N ≤ 8*d) (hW : 0 < W) (hW1 : W ≤ 1)
    (hr : rankLE H d) (hP : prob K t (hit H) ≤ rare N * W)
    (G : ℕ → Fam n) (hG : ∀ m, G m ⊆ H) :
    (∑ T : Pt n, ind (T.card < l) * localCost K (G T.card) p t d N T) ≤
      (2/5:ℝ) * rare N ^ 2 * W := by
  have hu : 0 < rare N := by unfold rare; positivity
  have D : 0 < DD d := by linarith [DD_ge hd]
  have he : (1/DD d)^(30*d) * (∑ T : Pt n, prob K t (piv (G T.card) T)) ≤
      (1/1024:ℝ) * rare N ^ 2 * W := by
    calc
      _ ≤ (1/DD d)^(30*d) * (2^d * prob K t (hit H)) :=
        mul_le_mul_of_nonneg_left (label_piv_all hr G hG law.tp) (by positivity)
      _ = (1/DD d)^(30*d) * 2^d * prob K t (hit H) := by ring
      _ ≤ (1/1024:ℝ) * rare N * (rare N * W) :=
        mul_le_mul (label_excess hd hNd) hP (pn K law.tp _) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum (s:=univ) (fun T _ => label_local_le law hd (G T.card) T)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h := label_light_sum law hd hN hW hW1 hr hP G hG
  apply (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ (129/128)^2)) he).trans
  linarith [mul_pos (pow_pos hu 2) hW]

end
end SC21

namespace SC21.Local
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {K H : Fam n} {p t z : ℝ} {T X Y V W S : Pt n}

def ok (K H : Fam n) (T : Pt n) : Ev n := fun X =>
  link K T X ∧ ∀ W ∈ H, W ⊆ X ∪ T → T ⊆ W
def good (K H : Fam n) (T : Pt n) : Ev n := fun X => ok K H T X ∧ hit H (X ∪ T)
def frags (K H : Fam n) (T X : Pt n) : Fam n :=
  univ.filter fun S => S ≠ ∅ ∧ Disjoint S (X ∪ T) ∧ good K H T (X ∪ S) ∧
    ∀ W ∈ H, W ⊆ (X ∪ S) ∪ T → S ⊆ W

def xi (p : ℝ) (d : ℕ) := rate (p/8) / DD d
def score (K H : Fam n) (T : Pt n) (p : ℝ) (d : ℕ) (X : Pt n) : ℝ :=
  ∑ S ∈ frags K H T X, xi p d ^ S.card
def bad (K H : Fam n) (T : Pt n) (p : ℝ) (d : ℕ) : Ev n := fun X =>
  ok K H T X ∧ ¬ hit H (X ∪ T) ∧ score K H T p d X < 1
def high (K H : Fam n) (T : Pt n) (p : ℝ) (d : ℕ) : Ev n := fun Y =>
  ok K H T Y ∧ ∀ X ⊆ Y, ¬bad K H T p d X

lemma mf : S ∈ frags K H T X ↔
    S ≠ ∅ ∧ Disjoint S (X ∪ T) ∧ good K H T (X ∪ S) ∧
    ∀ W ∈ H, W ⊆ (X ∪ S) ∪ T → S ⊆ W := by
  simp only [frags,mem_filter,mem_univ,true_and]

lemma ok_lower (h : Domain K) (H : Fam n) (T : Pt n) : lower (ok K H T) :=
  fun _ _ xy a => ⟨h.linklow T xy a.1,fun W hw w =>
    a.2 W hw (w.trans (union_subset_union xy (Subset.refl _)))⟩

lemma high_lower (h : Domain K) (H : Fam n) (T : Pt n) (p : ℝ) (d : ℕ) :
    lower (high K H T p d) :=
  fun _ _ xy a => ⟨ok_lower h H T xy a.1,fun Z z => a.2 Z (z.trans xy)⟩

lemma piv_t (a : piv H T Y) : T ⊆ Y := by
  obtain ⟨W,hw,w⟩ := a.1
  exact (a.2 W hw w).trans w

lemma piv_ok (a : piv H T Y) (y : Y ∈ K) : ok K H T Y := by
  unfold ok link
  rw [union_eq_left.mpr (piv_t a)]
  exact ⟨y,a.2⟩

lemma ok_piv (a : ok K H T Y) (b : hit H Y) : piv H T Y :=
  ⟨b,fun W hw w => a.2 W hw (w.trans subset_union_left)⟩

lemma charge_eq (h : Law K p t) (H : Fam n) (T : Pt n) :
    charge K H p T = prob K (p/8) (good K H T) := by
  have e : prob K (p/8) (piv H T) =
      prob K (p/8) (fun X => T ⊆ X ∧ piv H T X) :=
    pcongr fun _ _ => (and_iff_right_of_imp piv_t).symm
  unfold charge
  rw [e, force h.toDomain, mul_div_cancel_left₀ _ (pow_pos (rho_pos h.sp) _).ne']
  apply pcongr
  intro X _
  unfold good ok piv
  tauto

lemma frag_card (r : rankLE H d) (s : S ∈ frags K H T X) : S.card ≤ d := by
  obtain ⟨_,_,⟨_,W,hw,w⟩,a⟩ := mf.mp s
  exact (card_le_card (a W hw w)).trans (r W hw)

lemma frag_of (h : Domain K) (o : ok K H T Y) (a : ¬hit H (X ∪ T)) (xy : X ⊆ Y)
    (hw : W ∈ H) (w : W ⊆ Y) : ∃ S ∈ frags K H T X, S ⊆ W := by
  let U := W \ (X ∪ T)
  let F := U.powerset.filter fun S => hit H ((X ∪ S) ∪ T)
  have u : U ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),W,hw,?_⟩
    intro v hv
    simp only [U,mem_union,mem_sdiff]
    tauto
  obtain ⟨S,hs,minS⟩ := exists_min_image F Finset.card ⟨_,u⟩
  obtain ⟨us,b⟩ := mem_filter.mp hs
  have su : S ⊆ U := mem_powerset.mp us
  have sw := su.trans (sdiff_subset : U ⊆ W)
  refine ⟨S,mf.mpr ⟨?_,(left_disj W (X ∪ T)).mono_left su,
    ⟨ok_lower h H T (union_subset xy (sw.trans w)) o,b⟩,?_⟩,sw⟩
  · rintro rfl
    exact a (by simpa using b)
  · intro V hv v
    have g : S ∩ V ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans su),V,hv,?_⟩
      intro i hi
      have h0 := v hi
      simp only [mem_union,mem_inter] at h0 ⊢
      tauto
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (minS _ g))

lemma frag_piv (o : ok K H T Y) (ty : T ⊆ Y)
    (xy : X ⊆ Y) (s : S ∈ frags K H T X) (sy : S ⊆ Y) : piv H T Y :=
  ok_piv o (hit_up H (union_subset (union_subset xy sy) ty) (mf.mp s).2.2.1.2)

lemma exp_cap (W : Pt n) (hd : 1 ≤ d) (hr : W.card ≤ d) :
    ∑ S ∈ W.powerset.erase ∅, (1 / DD d)^S.card ≤ 1/128 := by
  have dp : 0 < DD d := by linarith [DD_ge hd]
  have h1 : (1+1/DD d)^W.card ≤ Real.exp (1/256) := by
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (show 1+1/DD d ≤ Real.exp (1/DD d) by linarith [Real.add_one_le_exp (1/DD d)])
        W.card) ?_
    rw [←Real.exp_nat_mul,Real.exp_le_exp,←div_eq_mul_one_div,div_le_iff₀ dp]
    unfold DD
    linarith [Nat.cast_le (α:=ℝ) |>.mpr hr]
  have h2 : Real.exp (1/256) ≤ 129/128 := by
    have a := Real.add_one_le_exp (-(1/256))
    rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at a
    linarith
  have e := sum_erase_add W.powerset (fun S => (1/DD d)^S.card)
    (mem_powerset.mpr (empty_subset W))
  rw [sumPow,card_empty,pow_zero] at e
  linarith

def must (H : Fam n) (T S : Pt n) : Ev n := fun Z =>
  S ≠ ∅ ∧ ∀ W ∈ H, W ⊆ Z ∪ T → S ⊆ W

lemma frag_sum_fixed (h : Law K p t) (hd : 1 ≤ d) (H : Fam n) (T S : Pt n) :
    (∑ X ∈ K with S ∈ frags K H T X, wt K (p/8) X * xi p d ^ S.card) ≤
    ∑ Z ∈ K with good K H T Z ∧ must H T S Z, wt K (p/8) Z * (1/DD d)^S.card := by
  have dp : 0 < DD d := by linarith [DD_ge hd]
  let F := K.filter fun X => S ∈ frags K H T X
  have dis (X : Pt n) (x : X ∈ F) : Disjoint X S :=
    ((mf.mp (mem_filter.mp x).2).2.1.mono_right subset_union_left).symm
  let f := fun Z => wt K (p/8) Z * (1/DD d)^S.card
  calc
    _ = ∑ X ∈ F, f (X ∪ S) := by
      refine sum_congr rfl fun X x => ?_
      unfold f xi
      rw [wunion _ _ (dis X x),div_eq_mul_one_div (rate _),mul_pow,mul_assoc]
    _ = ∑ Z ∈ F.image (fun X => X ∪ S), f Z := by
      refine (sum_image ?_).symm
      intro X hx Y hy e
      change X ∪ S = Y ∪ S at e
      have eq := congrArg (fun Z => Z \ S) e
      simpa only [outside_union (dis X hx) (Subset.refl S),
        outside_union (dis Y hy) (Subset.refl S)] using eq
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · refine image_subset_iff.mpr ?_
        intro X hx
        obtain ⟨ne,_,g,a⟩ := mf.mp (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨h.toDomain.lmem g.1.1,g,ne,a⟩
      · intro Z _ _
        exact mul_nonneg (wn h.sp _) (by positivity)

lemma score_bound (h : Law K p t) (hd : 1 ≤ d) (r : rankLE H d) (T : Pt n) :
    ∑ X ∈ K, wt K (p/8) X * score K H T p d X ≤
      (1/128) * prob K (p/8) (good K H T) := by
  have dp : 0 < DD d := by linarith [DD_ge hd]
  calc
    _ = ∑ S : Pt n, ∑ X ∈ K with S ∈ frags K H T X, wt K (p/8) X * xi p d ^ S.card := by
      simp only [score,mul_sum,sum_filter]
      rw [sum_comm (s:=univ)]
      refine sum_congr rfl fun X _ => ?_
      rw [←sum_filter]
      rw [show univ.filter (fun S => S ∈ frags K H T X) = frags K H T X by ext; simp]
    _ ≤ ∑ S : Pt n, ∑ Z ∈ K with good K H T Z ∧ must H T S Z,
        wt K (p/8) Z * (1/DD d)^S.card :=
      sum_le_sum fun S _ => frag_sum_fixed h hd H T S
    _ ≤ _ := by
      simp_rw [←filter_filter]
      simp only [sum_filter (must H T _)]
      rw [sum_comm,prob,mul_sum]
      refine sum_le_sum fun Z hz => ?_
      obtain ⟨W,hw,w⟩ := (mem_filter.mp hz).2.2
      rw [←sum_filter,←mul_sum,mul_comm (1/128:ℝ)]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (exp_cap W hd (r W hw))) (wn h.sp _)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro S hs
      have a := (mem_filter.mp hs).2
      exact mem_erase.mpr ⟨a.1,mem_powerset.mpr (a.2 W hw w)⟩

lemma high_bound (h : Law K p t) (hd : 1 ≤ d) (r : rankLE H d) (T : Pt n) :
    prob K t (fun Y => T ⊆ Y ∧ high K H T p d Y) ≤
      (129/128:ℝ)^2 * rho t ^ T.card * charge K H p T ^ 2 := by
  have dp : 0 < DD d := by linarith [DD_ge hd]
  have xp : 0 < xi p d := div_pos (rate_pos h.sp) dp
  have a : prob K (p/8) (high K H T p d) ≤
      129/128 * prob K (p/8) (good K H T) := by
    have c := score_bound h hd r T
    calc
      _ ≤ prob K (p/8) (good K H T) + ∑ X ∈ K, wt K (p/8) X * score K H T p d X := by
        simp only [prob,sum_filter,←sum_add_distrib]
        refine sum_le_sum fun X _ => ?_
        have w := wn (K:=K) h.sp X
        have b : 0 ≤ wt K (p/8) X * score K H T p d X :=
          mul_nonneg w (sum_nonneg fun _ _ => pow_nonneg xp.le _)
        by_cases hh : high K H T p d X
        · rw [ite_eq_left hh]
          by_cases g : good K H T X
          · rw [ite_eq_left g];exact le_add_of_nonneg_right b
          rw [ite_eq_right g,zero_add]
          apply le_mul_of_one_le_right w
          exact le_of_not_gt fun e => hh.2 X (Subset.refl _)
            ⟨hh.1,fun q => g ⟨hh.1,q⟩,e⟩
        · rw [ite_eq_right hh]
          exact add_nonneg (by split; exact w; exact le_rfl) b
      _ ≤ _ := by linarith
  have lo := high_lower h.toDomain H T p d
  refine (force_le h.toDomain h.tp T lo).trans ?_
  rw [charge_eq h,mul_assoc,mul_left_comm ((129/128:ℝ)^2),←mul_pow]
  exact mul_le_mul_of_nonneg_left ((h.sq lo).trans
    (pow_le_pow_left₀ (pn K h.sp _) a _)) (pow_nonneg (rho_pos h.tp).le _)

end
end SC21.Local

namespace SC21.Local
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {K H : Fam n} {p t z : ℝ} {T X Y V W S B U R : Pt n}
variable {P : Ev n}
variable {Ω : Type}

def anchored (P : Ev n) (B : Pt n) : Ev n := fun Y => P Y ∧ B ⊆ Y

lemma add_anchor (h : Domain K) (hz : 0 < z) (lo : lower P) (dv : Disjoint V B) :
    prob K z (fun Y => anchored P B Y ∧ V ⊆ Y) ≤
      rho z ^ V.card * prob K z (anchored P B) := by
  rw [pcongr (P:=fun Y => anchored P B Y ∧ V ⊆ Y)
    (Q:=fun Y => V ⊆ Y ∧ anchored P B Y) (fun _ _ => and_comm),force h z V]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (rho_pos hz).le _)
  apply pmono hz
  rintro Y _ ⟨_,a,b⟩
  exact ⟨lo subset_union_left a,fun v hv =>
    (mem_union.mp (b hv)).resolve_right (disjoint_left.mp dv.symm hv)⟩

lemma next_frag (h : Domain K) (b : bad K H T p d X) (o : ok K H T Y)
    (ay : (X ∪ T) ∪ S ⊆ Y) (le : S.card + V.card ≤ 16*d^2)
    (m : miss H T Y R d) :
    ∃ U ∈ (frags K H T X).filter (fun U => Disjoint U (((X ∪ T) ∪ S) ∪ V)),
      U ⊆ Y ∧ U ⊆ R := by
  let C := R ∩ (S ∪ V)
  have c : C.card ≤ 16*d^2 :=
    (card_le_card inter_subset_right).trans ((card_union_le S V).trans le)
  have a : ¬∀ W ∈ H, W ⊆ Y → W ⊆ R → ∃ v ∈ W, v ∉ T ∧ v ∈ C :=
    fun e => m ⟨C,inter_subset_left,c,e⟩
  push Not at a
  obtain ⟨W,hw,wy,wr,u⟩ := a
  have xy : X ⊆ Y := subset_union_left.trans (subset_union_left.trans ay)
  obtain ⟨U,hu,uw⟩ := frag_of h o b.2.1 xy hw wy
  refine ⟨U,mem_filter.mpr ⟨hu,?_⟩,uw.trans wy,uw.trans wr⟩
  rw [disjoint_left]
  intro v hv w
  have nu := disjoint_left.mp (mf.mp hu).2.1 hv
  apply u v (uw hv) (fun vt => nu (mem_union_right _ vt))
  exact mem_inter.mpr ⟨wr (uw hv),by
    rw [union_assoc] at w
    exact (mem_union.mp w).resolve_left nu⟩

def further (H : Fam n) (T : Pt n) (d : ℕ) (P : Ev n) (V R : Pt n) : Ev n :=
  fun Y => P Y ∧ V ⊆ Y ∧ V ⊆ R ∧ miss H T Y R d

lemma tail_start (h : Law K p t) (hd : 1 ≤ d) (H : Fam n) (T : Pt n) (lo : lower P)
    (dv : Disjoint V B) (A : Avg Ω) (R : Ω → Pt n)
    (hR : ∀ S : Pt n, A (fun i => ind (S ⊆ R i)) ≤ theta d ^ S.card) :
    A (fun i => prob K t (further H T d (anchored P B) V (R i))) ≤
      (theta d * rho t)^V.card * prob K t (anchored P B) := by
  have dp : 0 < DD d := by linarith [DD_ge hd]
  let q := prob K t (fun Y => anchored P B Y ∧ V ⊆ Y)
  calc
    _ ≤ A (fun i => ind (V ⊆ R i) * q) := by
      refine A.mono fun i _ => ?_
      by_cases a : V ⊆ R i
      · rw [ind_of a,one_mul]
        exact pmono h.tp fun _ _ g => ⟨g.1,g.2.1⟩
      · simp [ind,prob,further,a]
    _ ≤ theta d ^ V.card * (rho t ^ V.card * prob K t (anchored P B)) := by
      rw [A.mul']
      exact mul_le_mul (hR V) (add_anchor h.toDomain h.tp lo dv) (pn K h.tp _)
        (by unfold theta; positivity)
    _ = _ := by rw [mul_pow,mul_assoc]

-- Choose further disjoint fragments until their union would be a small hitting set.
lemma tail_ind (h : Law K p t) (hd : 1 ≤ d) (r : rankLE H d)
    (b : bad K H T p d X) (lo : lower P) (po : ∀ Y, P Y → ok K H T Y)
    (A : Avg Ω) (R : Ω → Pt n)
    (hR : ∀ S : Pt n, A (fun i => ind (S ⊆ R i)) ≤ theta d ^ S.card)
    (S : Pt n) (k : ℕ) (V : Pt n) (dv : Disjoint V ((X ∪ T) ∪ S))
    (bound : S.card + V.card + k*d ≤ 16*d^2) :
    A (fun i => prob K t (further H T d (anchored P ((X ∪ T) ∪ S)) V (R i))) ≤
      (∑ U ∈ frags K H T X, (theta d * rho t)^U.card)^k *
      ((theta d * rho t)^V.card * prob K t (anchored P ((X ∪ T) ∪ S))) := by
  induction k generalizing V with
  | zero =>
    rw [pow_zero,one_mul]
    exact tail_start h hd H T lo dv A R hR
  | succ k ih =>
    let B := (X ∪ T) ∪ S
    let F := frags K H T X
    let G := F.filter fun U => Disjoint U (B ∪ V)
    let Q := anchored P B
    let a := theta d * rho t
    have dp : 0 < DD d := by linarith [DD_ge hd]
    have an : 0 ≤ a := mul_nonneg (by unfold theta; positivity) (rho_pos h.tp).le
    let M := (∑ U ∈ F, a^U.card)^k * (a^V.card * prob K t Q)
    have mn : 0 ≤ M := mul_nonneg
      (pow_nonneg (sum_nonneg fun _ _ => pow_nonneg an _) _)
      (mul_nonneg (pow_nonneg an _) (pn K h.tp _))
    calc
      _ ≤ A (fun i => ∑ U ∈ G, prob K t (further H T d Q (V ∪ U) (R i))) := by
        refine A.mono fun i _ => pcover h.tp G
          (fun U => further H T d Q (V ∪ U) (R i)) ?_
        rintro Y _ ⟨hy,vy,vr,m⟩
        obtain ⟨U,hu,uy,ur⟩ := next_frag h.toDomain b (po Y hy.1) hy.2
          (show S.card + V.card ≤ 16*d^2 by omega) m
        exact ⟨U,hu,hy,union_subset vy uy,union_subset vr ur,m⟩
      _ ≤ ∑ U ∈ G, a^U.card * M := by
        rw [A.sum]
        refine sum_le_sum fun U hu => ?_
        obtain ⟨uf,du⟩ := mem_filter.mp hu
        have ub : Disjoint U B := du.mono_right subset_union_left
        have vu : Disjoint V U := (du.mono_right subset_union_right).symm
        have bc : S.card + (V ∪ U).card + k*d ≤ 16*d^2 := by
          have cu := frag_card r uf
          rw [card_union_of_disjoint vu]
          rw [Nat.succ_mul] at bound
          omega
        refine (ih (V ∪ U) (disjoint_union_left.mpr ⟨dv,ub⟩) bc).trans_eq ?_
        rw [card_union_of_disjoint vu,pow_add]
        unfold M a F Q B
        ring
      _ ≤ ∑ U ∈ F, a^U.card * M := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => mul_nonneg (pow_nonneg an _) mn)
      _ = _ := by
        rw [←sum_mul,pow_succ']
        unfold M a F Q B
        ring

lemma tail_score (h : Law K p t) (hd : 1 ≤ d) (b : bad K H T p d X) :
    ∑ U ∈ frags K H T X, (theta d * rho t)^U.card ≤ (1 / DD d)^2 := by
  have dp : 0 < DD d := by linarith [DD_ge hd]
  have xp : 0 < xi p d := div_pos (rate_pos h.sp) dp
  have a : theta d * rho t ≤ (1 / DD d)^2 * xi p d := by
    have e : rho t ≤ DD d * rate (p/8) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (DD_ge hd) (rate_pos h.sp).le)
      linarith [rho_le t,h.tu,rate_low (p/8),h.pp]
    unfold theta xi
    field_simp
    nlinarith
  have u : (1 / DD d)^2 ≤ 1 := by
    exact pow_le_one₀ (by positivity) (one_div_le_one_div_of_le (by norm_num)
      (show 1 ≤ DD d by linarith [DD_ge hd]) |>.trans (by norm_num))
  calc
    _ ≤ ∑ U ∈ frags K H T X, (1/DD d)^2 * xi p d ^ U.card := by
      refine sum_le_sum fun U hu => ?_
      have up : 1 ≤ U.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mf.mp hu).1)
      refine (pow_le_pow_left₀
        (mul_nonneg (by unfold theta; positivity) (rho_pos h.tp).le) a U.card).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one (by positivity) u up).trans_eq (pow_one _)) (pow_nonneg xp.le _)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_of_le_one_right (by positivity) b.2.2.le

lemma tail_fixed (h : Law K p t) (hd : 1 ≤ d) (r : rankLE H d)
    (b : bad K H T p d X) (lo : lower P) (po : ∀ Y, P Y → ok K H T Y)
    (A : Avg Ω) (R : Ω → Pt n)
    (hR : ∀ S : Pt n, A (fun i => ind (S ⊆ R i)) ≤ theta d ^ S.card)
    (s : S ∈ frags K H T X) :
    A (fun i => prob K t (fun Y => anchored P ((X ∪ T) ∪ S) Y ∧ miss H T Y (R i) d)) ≤
      (1 / DD d)^(30*d) * prob K t (anchored P ((X ∪ T) ∪ S)) := by
  have c : S.card + (∅ : Pt n).card + 15*d*d ≤ 16*d^2 := by
    rw [card_empty]
    nlinarith [frag_card r s]
  have e := tail_ind h hd r b lo po A R hR S (15*d) ∅ (by simp) c
  unfold further at e
  simp only [empty_subset,true_and,card_empty,pow_zero,one_mul] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (pn K h.tp _))
  have dp : 0 < DD d := by linarith [DD_ge hd]
  have v := pow_le_pow_left₀
    (sum_nonneg (fun _ _ => pow_nonneg (mul_nonneg (by unfold theta; positivity)
      (rho_pos h.tp).le) _)) (tail_score h hd b) (15*d)
  rw [←pow_mul,show 2 * (15*d) = 30*d by omega] at v
  exact v

end
end SC21.Local

namespace SC21
open Finset
open scoped Classical
noncomputable section

namespace Local

variable {n d : ℕ} {K H : Fam n} {p t z c : ℝ} {T X : Pt n}
variable {P Q U : Ev n}
variable {Ω : Type} {A : Avg Ω} {R : Ω → Pt n}

def estimate (K H : Fam n) (T : Pt n) (t : ℝ) (d : ℕ)
    (A : Avg Ω) (R : Ω → Pt n) (P : Ev n) : Prop :=
  A (fun i => prob K t (fun Y => P Y ∧ miss H T Y (R i) d)) ≤
      (1 / DD d)^(30*d) * prob K t P

lemma estimate.transfer (a : estimate K H T t d A R P)
    (e : ∀ Y ∈ K, P Y ↔ Q Y) : estimate K H T t d A R Q := by
  have k : ∀ i, prob K t (fun Y => P Y ∧ miss H T Y (R i) d) =
      prob K t (fun Y => Q Y ∧ miss H T Y (R i) d) :=
    fun i => pcongr (fun Y hy => and_congr_left' (e Y hy))
  unfold estimate at a ⊢
  simp_rw [k,pcongr (z:=t) e] at a
  exact a

lemma pjoin (K : Fam n) (t : ℝ) (e : ∀ Y, U Y ↔ P Y ∨ Q Y)
    (dis : ∀ Y, P Y → Q Y → False) : prob K t U = prob K t P + prob K t Q := by
  simp only [prob,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun Y _ => ?_
  by_cases h : P Y
  · simp [e Y,h,show ¬ Q Y from dis Y h]
  · simp [e Y,h]

lemma estimate.join (a : estimate K H T t d A R P) (b : estimate K H T t d A R Q)
    (e : ∀ Y, U Y ↔ P Y ∨ Q Y) (dis : ∀ Y, P Y → Q Y → False) :
    estimate K H T t d A R U := by
  have k (i : Ω) : prob K t (fun Y => U Y ∧ miss H T Y (R i) d) =
      prob K t (fun Y => P Y ∧ miss H T Y (R i) d) +
      prob K t (fun Y => Q Y ∧ miss H T Y (R i) d) := by
    refine pjoin K t (fun Y => ?_) (fun Y x y => dis Y x.1 y.1)
    rw [e Y,or_and_right]
  unfold estimate at *
  simp_rw [k,A.add,pjoin K t e dis,mul_add]
  exact add_le_add a b

-- Split into the first contained member of a finite family. Excluding the
-- earlier members preserves the downward restriction available at each step.
lemma first_member (F : Fam n) (Q : Ev n)
    (a : ∀ S ∈ F, ∀ D : Ev n, lower D →
      estimate K H T t d A R (fun Y => D Y ∧ Q Y ∧ S ⊆ Y))
    (D : Ev n) (lo : lower D) :
    estimate K H T t d A R (fun Y => D Y ∧ Q Y ∧ hit F Y) := by
  induction F using Finset.induction_on generalizing D with
  | empty =>
    simpa [estimate,hit,prob] using le_of_eq (A.const 0)
  | @insert S F _ ih =>
    have b := a S (mem_insert_self _ _) D lo
    have c := ih (fun V hv => a V (mem_insert_of_mem hv))
      (fun Y => D Y ∧ ¬S ⊆ Y)
      (fun _ _ xy u => ⟨lo xy u.1,fun e => u.2 (e.trans xy)⟩)
    refine b.join c (fun Y => ?_) (fun _ y z => z.1.2 y.2.2)
    simp only [hit,exists_mem_insert]
    tauto

lemma fixed_bad (h : Law K p t) (hd : 1 ≤ d) (r : rankLE H d)
    (b : bad K H T p d X) (A : Avg Ω) (R : Ω → Pt n)
    (hR : ∀ S : Pt n, A (fun i => ind (S ⊆ R i)) ≤ theta d ^ S.card)
    (D : Ev n) (lo : lower D) :
    estimate K H T t d A R (fun Y => D Y ∧ piv H T Y ∧ X ⊆ Y) := by
  let Q := fun Y => ok K H T Y ∧ X ∪ T ⊆ Y
  have e : estimate K H T t d A R
      (fun Y => D Y ∧ Q Y ∧ hit (frags K H T X) Y) := by
    refine first_member _ Q ?_ D lo
    intro S hs P pl
    have l : lower (fun Y => P Y ∧ ok K H T Y) :=
      fun _ _ xy y => ⟨pl xy y.1,ok_lower h.toDomain H T xy y.2⟩
    have q : estimate K H T t d A R
        (anchored (fun Y => P Y ∧ ok K H T Y) ((X ∪ T) ∪ S)) :=
      tail_fixed h hd r b l (fun _ v => v.2) A R hR hs
    refine q.transfer fun Y _ => ?_
    simp only [anchored,Q,union_subset_iff]
    tauto
  refine e.transfer fun Y hy => ?_
  constructor
  · rintro ⟨dy,⟨o,u⟩,S,hs,sy⟩
    have xt := union_subset_iff.mp u
    exact ⟨dy,frag_piv o xt.2 xt.1 hs sy,xt.1⟩
  · rintro ⟨dy,pv,xy⟩
    have o := piv_ok pv hy
    obtain ⟨W,hw,wy⟩ := pv.1
    obtain ⟨S,hs,sw⟩ := frag_of h.toDomain o b.2.1 xy hw wy
    exact ⟨dy,⟨o,union_subset xy (piv_t pv)⟩,S,hs,sw.trans wy⟩

end Local

open Local in
theorem local_bound {n d : ℕ} {K H : Fam n} {p t : ℝ}
    (law : Law K p t) (hd : 1 ≤ d) (hr : rankLE H d) (T : Pt n)
    {Ω : Type} (A : Avg Ω) (R : Ω → Pt n)
    (hR : ∀ S : Pt n, A (fun i => ind (S ⊆ R i)) ≤ theta d ^ S.card) :
    A (fun i => prob K t (fun Y => piv H T Y ∧ miss H T Y (R i) d)) ≤
      (129/128:ℝ)^2 * rho t ^ T.card * charge K H p T ^ 2 +
        (1/DD d)^(30*d) * prob K t (piv H T) := by
  let F : Fam n := univ.filter (bad K H T p d)
  let Q : Ev n := fun Y => True ∧ piv H T Y ∧ hit F Y
  let U : Ev n := fun Y => T ⊆ Y ∧ high K H T p d Y
  have lo : estimate K H T t d A R Q := first_member F (piv H T)
    (fun X hx => fixed_bad law hd hr (mem_filter.mp hx).2 A R hR)
    (fun _ => True) (fun _ _ _ _ => trivial)
  calc
    _ ≤ A (fun i => prob K t U + prob K t (fun Y => Q Y ∧ miss H T Y (R i) d)) := by
      refine A.mono fun i _ => por law.tp ?_
      rintro Y hy ⟨v,m⟩
      by_cases e : hit F Y
      · exact Or.inr ⟨⟨trivial,v,e⟩,m⟩
      · exact Or.inl ⟨piv_t v,piv_ok v hy,
          fun X xy b => e ⟨X,mem_filter.mpr ⟨mem_univ _,b⟩,xy⟩⟩
    _ ≤ _ := by
      rw [A.add,A.const]
      have dp : 0 < DD d := by linarith [DD_ge hd]
      exact add_le_add (high_bound law hd hr T) (lo.trans
        (mul_le_mul_of_nonneg_left (pmono law.tp (fun _ _ v => v.2.1)) (by positivity)))

end
end SC21

namespace SC21
open Finset
open scoped Classical
noncomputable section

def lightBill {n d N l : ℕ} (h : Stage d N l) (K H : Fam n) (p : ℝ) (Y : Pt n) :=
  ∑ T : Pt n, ind (T.card < l) * rolls n h (fun Z => rolls n h (fun W =>
    ind (lightEvent K H p d N T Y (live (2*T.card) Z) (layer (2*T.card) false W))))

private lemma light_fixed {n d N l : ℕ} {K H : Fam n} {p t : ℝ}
    (law : Law K p t) (h : Stage d N l) (hr : rankLE H d)
    (M T : Pt n) (ht : T.card < l) :
    mu law.toDomain law.tp (fun Y => rolls n h (fun W =>
      ind (lightEvent K H p d N T Y M (layer (2*T.card) false W)))) ≤
      localCost K (restrictH H M) p t d N T := by
  let G := restrictH H M
  have rg : rankLE G d := fun _ e => hr _ (mem_filter.mp e).1
  have f (W : Hist n) :
      mu law.toDomain law.tp (fun Y => ind (lightEvent K H p d N T Y M
        (layer (2*T.card) false W))) =
        ind (¬heavy K G p d N T) * prob K t (fun Y =>
          piv G T Y ∧ miss G T Y (layer (2*T.card) false W) d) := by
    rw [←mu_prob law.toDomain law.tp,←Avg.mul]
    exact Avg.congr _ fun Y _ => ind_mul _ _
  rw [Avg.comm]
  simp_rw [f,Avg.mul]
  exact mul_le_mul_of_nonneg_left
    (local_bound law h.hd rg T (rolls n h) (layer (2*T.card) false)
      (fun S => (roll_layer_prob h (show 2*T.card < 2*l by omega) S).le))
    (ind_nn _)

theorem light_avg {n d N l : ℕ} {K H : Fam n} {p t W : ℝ} (law : Law K p t)
    (h : Stage d N l) (hr : rankLE H d) (hW : 0 < W) (hW1 : W ≤ 1)
    (hP : prob K t (hit H) ≤ rare N * W) :
    mu law.toDomain law.tp (lightBill h K H p) ≤ (2/5:ℝ) * rare N ^ 2 * W := by
  let G := fun (Z : Hist n) (m : ℕ) => restrictH H (live (2*m) Z)
  have g (Z : Hist n) (m : ℕ) : G Z m ⊆ H := filter_subset _ _
  calc
    _ ≤ rolls n h (fun Z => ∑ T : Pt n, ind (T.card < l) *
        localCost K (G Z T.card) p t d N T) := by
      unfold lightBill
      rw [Avg.sum,Avg.sum]
      refine sum_le_sum fun T _ => ?_
      rw [Avg.mul,Avg.mul]
      refine ind_guard fun ht => ?_
      rw [Avg.comm]
      exact Avg.mono _ fun Z _ => light_fixed law h hr (live (2*T.card) Z) T ht
    _ ≤ _ := Avg.le_const _ fun Z _ =>
      sum_localCost law h.hd h.hl h.hld h.hN h.hNd hW hW1 hr hP (G Z) (g Z)

end
end SC21
