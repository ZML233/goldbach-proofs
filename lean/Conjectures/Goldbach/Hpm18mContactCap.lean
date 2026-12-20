import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpm18mContactCapAux

private def P (R : Finset ℤ) (x : ℤ) : ℤ :=
  ∏ y ∈ R, (x - y)

private def Q (R : Finset ℤ) (t z x : ℤ) : ℤ :=
  ∏ y ∈ (insert t R).erase z, (x - y)

private lemma P_ne_zero_of_notMem {R : Finset ℤ} {x : ℤ} (hx : x ∉ R) : P R x ≠ 0 := by
  unfold P
  refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
  intro h0
  exact hx ((sub_eq_zero.mp h0) ▸ hy)

private lemma Q_self_ne_zero {R : Finset ℤ} {t z : ℤ} : Q R t z z ≠ 0 := by
  unfold Q
  refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
  have hne : y ≠ z := (Finset.mem_erase.mp hy).1
  exact sub_ne_zero.mpr hne.symm

private lemma P_insert {R : Finset ℤ} {a x : ℤ} (ha : a ∉ R) :
    P (insert a R) x = (x - a) * P R x := by
  unfold P
  exact Finset.prod_insert ha

private lemma P_eq_mul_erase {R : Finset ℤ} {r x : ℤ} (hr : r ∈ R) :
    P R x = (x - r) * P (R.erase r) x := by
  conv_lhs => rw [← Finset.insert_erase hr]
  exact P_insert (Finset.notMem_erase r R)

private lemma Q_eq_mul_P_erase {R : Finset ℤ} {t r x : ℤ} (ht : t ∉ R) (hr : r ∈ R) :
    Q R t r x = (x - t) * P (R.erase r) x := by
  have hne : t ≠ r := fun h => ht (h ▸ hr)
  have hset : (insert t R).erase r = insert t (R.erase r) := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hyne, rfl | hyR⟩
      · left; rfl
      · right; exact ⟨hyne, hyR⟩
    · rintro (rfl | ⟨hyne, hyR⟩)
      · exact ⟨hne, Or.inl rfl⟩
      · exact ⟨hyne, Or.inr hyR⟩
  unfold Q
  rw [hset]
  have htnot : t ∉ R.erase r := fun h => ht (Finset.mem_of_mem_erase h)
  exact Finset.prod_insert htnot

private lemma Q_t_eq_P {R : Finset ℤ} {t x : ℤ} (ht : t ∉ R) : Q R t t x = P R x := by
  unfold Q P
  rw [Finset.erase_insert ht]

private lemma exists_valid_R :
    ∀ (d : ℕ) (S : Finset ℤ) (t : ℤ), t ∈ S → d < S.card →
      ∃ R : Finset ℤ, R ⊆ S.erase t ∧ R.card = d ∧ ∀ x ∈ S, 0 ≤ P R x * P R t := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S t htS hd
    match d with
    | 0 =>
      refine ⟨∅, Finset.empty_subset _, Finset.card_empty, fun x _ => ?_⟩
      simp [P]
    | 1 =>
      have hSne : S.Nonempty := ⟨t, htS⟩
      by_cases htmin : t = S.min' hSne
      · set a := S.max' hSne
        have haS : a ∈ S := Finset.max'_mem S hSne
        have hlt_ta : t < a := by
          have hcard2 : 2 ≤ S.card := by omega
          have hex : ∃ y ∈ S, y ≠ t := by
            by_contra hall
            have hsub : S ⊆ {t} := by
              intro y hy
              by_contra hne
              exact hall ⟨y, hy, Finset.mem_singleton.not.mp hne⟩
            have hle := Finset.card_le_card hsub
            simp at hle
            omega
          rcases hex with ⟨y, hyS, hyne⟩
          have hle1 : t ≤ y := htmin ▸ Finset.min'_le S y hyS
          have hle2 : y ≤ a := Finset.le_max' S y hyS
          omega
        refine ⟨{a}, ?_, Finset.card_singleton a, ?_⟩
        · intro y hy
          have hya : y = a := Finset.mem_singleton.mp hy
          subst hya
          exact Finset.mem_erase.mpr ⟨by omega, haS⟩
        · intro x hx
          have hxa : x ≤ a := Finset.le_max' S x hx
          simp only [P, Finset.prod_singleton]
          nlinarith
      · set a := S.min' hSne
        have haS : a ∈ S := Finset.min'_mem S hSne
        have hlt_at : a < t := by
          have hle : a ≤ t := Finset.min'_le S t htS
          omega
        refine ⟨{a}, ?_, Finset.card_singleton a, ?_⟩
        · intro y hy
          have hya : y = a := Finset.mem_singleton.mp hy
          subst hya
          exact Finset.mem_erase.mpr ⟨by omega, haS⟩
        · intro x hx
          have hax : a ≤ x := Finset.min'_le S x hx
          simp only [P, Finset.prod_singleton]
          nlinarith
    | d' + 2 =>
      set S' := S.erase t
      set Spos := S'.filter (fun x => t < x)
      set Sneg := S'.filter (fun x => x < t)
      have hS'_part : Spos.card + Sneg.card = S'.card := by
        have hdisj : Disjoint Spos Sneg := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hunion : Spos ∪ Sneg = S' := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Spos, Sneg]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have hne : x ≠ t := (Finset.mem_erase.mp hx).1
            by_cases hgt : t < x
            · left; exact ⟨hx, hgt⟩
            · right; exact ⟨hx, by omega⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem htS
      by_cases hbig : 2 ≤ Spos.card ∨ 2 ≤ Sneg.card
      · have hex_adj : ∃ a b : ℤ, a ∈ S' ∧ b ∈ S' ∧ a < b ∧ ∀ x ∈ S, ¬ (a < x ∧ x < b) := by
          rcases hbig with hpos2 | hneg2
          · have hne1 : Spos.Nonempty := Finset.card_pos.mp (by omega)
            set a := Spos.min' hne1
            have ha_mem : a ∈ Spos := Finset.min'_mem Spos hne1
            have haS' : a ∈ S' := (Finset.mem_filter.mp ha_mem).1
            have hta : t < a := (Finset.mem_filter.mp ha_mem).2
            set Spos' := Spos.erase a
            have hne2 : Spos'.Nonempty := by
              have hc : Spos'.card = Spos.card - 1 := Finset.card_erase_of_mem ha_mem
              exact Finset.card_pos.mp (by omega)
            set b := Spos'.min' hne2
            have hb_mem : b ∈ Spos' := Finset.min'_mem Spos' hne2
            have hb_ne : b ≠ a := (Finset.mem_erase.mp hb_mem).1
            have hb_pos : b ∈ Spos := (Finset.mem_erase.mp hb_mem).2
            have hbS' : b ∈ S' := (Finset.mem_filter.mp hb_pos).1
            have hab : a < b := by
              have hle : a ≤ b := Finset.min'_le Spos b hb_pos
              omega
            refine ⟨a, b, haS', hbS', hab, ?_⟩
            intro x hxS ⟨hax, hxb⟩
            have htx : t < x := by omega
            have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨by omega, hxS⟩
            have hx_pos : x ∈ Spos := Finset.mem_filter.mpr ⟨hxS', htx⟩
            have hx_pos' : x ∈ Spos' := Finset.mem_erase.mpr ⟨by omega, hx_pos⟩
            have hbx : b ≤ x := Finset.min'_le Spos' x hx_pos'
            omega
          · have hne1 : Sneg.Nonempty := Finset.card_pos.mp (by omega)
            set a := Sneg.min' hne1
            have ha_mem : a ∈ Sneg := Finset.min'_mem Sneg hne1
            have haS' : a ∈ S' := (Finset.mem_filter.mp ha_mem).1
            set Sneg' := Sneg.erase a
            have hne2 : Sneg'.Nonempty := by
              have hc : Sneg'.card = Sneg.card - 1 := Finset.card_erase_of_mem ha_mem
              exact Finset.card_pos.mp (by omega)
            set b := Sneg'.min' hne2
            have hb_mem : b ∈ Sneg' := Finset.min'_mem Sneg' hne2
            have hb_ne : b ≠ a := (Finset.mem_erase.mp hb_mem).1
            have hb_neg : b ∈ Sneg := (Finset.mem_erase.mp hb_mem).2
            have hbS' : b ∈ S' := (Finset.mem_filter.mp hb_neg).1
            have hbt : b < t := (Finset.mem_filter.mp hb_neg).2
            have hab : a < b := by
              have hle : a ≤ b := Finset.min'_le Sneg b hb_neg
              omega
            refine ⟨a, b, haS', hbS', hab, ?_⟩
            intro x hxS ⟨hax, hxb⟩
            have hxt : x < t := by omega
            have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨by omega, hxS⟩
            have hx_neg : x ∈ Sneg := Finset.mem_filter.mpr ⟨hxS', hxt⟩
            have hx_neg' : x ∈ Sneg' := Finset.mem_erase.mpr ⟨by omega, hx_neg⟩
            have hbx : b ≤ x := Finset.min'_le Sneg' x hx_neg'
            omega
        rcases hex_adj with ⟨a, b, haS', hbS', hab, hadj⟩
        have haS : a ∈ S := Finset.mem_of_mem_erase haS'
        have hbS : b ∈ S := Finset.mem_of_mem_erase hbS'
        have hat : a ≠ t := (Finset.mem_erase.mp haS').1
        have hbt : b ≠ t := (Finset.mem_erase.mp hbS').1
        set S2 := (S.erase a).erase b
        have htS2 : t ∈ S2 := Finset.mem_erase.mpr ⟨hbt.symm, Finset.mem_erase.mpr ⟨hat.symm, htS⟩⟩
        have hS2card : S2.card = S.card - 2 := by
          have h1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
          have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨by omega, hbS⟩
          have h2 : S2.card = (S.erase a).card - 1 := Finset.card_erase_of_mem hb_er
          omega
        rcases ih d' (by omega) S2 t htS2 (by omega) with ⟨R0, hR0sub, hR0card, hR0sign⟩
        have ha_not_R0 : a ∉ R0 := by
          intro hmem
          have := Finset.mem_of_mem_erase (hR0sub hmem)
          have := (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1
          exact this rfl
        have hb_not_R0 : b ∉ R0 := by
          intro hmem
          have := Finset.mem_of_mem_erase (hR0sub hmem)
          exact (Finset.mem_erase.mp this).1 rfl
        have ha_not_ins : a ∉ insert b R0 := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨by omega, ha_not_R0⟩
        refine ⟨insert a (insert b R0), ?_, ?_, ?_⟩
        · intro y hy
          simp only [Finset.mem_insert] at hy
          rcases hy with rfl | rfl | hyR0
          · exact haS'
          · exact hbS'
          · have hyS2t := hR0sub hyR0
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyS2t).1,
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyS2t))⟩
        · rw [Finset.card_insert_of_notMem ha_not_ins, Finset.card_insert_of_notMem hb_not_R0, hR0card]
        · intro x hxS
          rw [P_insert ha_not_ins, P_insert hb_not_R0, P_insert ha_not_ins, P_insert hb_not_R0]
          have hpair_x : 0 ≤ (x - a) * (x - b) := by
            have hnot := hadj x hxS
            by_cases hxa : x ≤ a
            · nlinarith
            · have hbx : b ≤ x := by omega
              nlinarith
          have hpair_t : 0 ≤ (t - a) * (t - b) := by
            have hnot := hadj t htS
            by_cases hta : t ≤ a
            · nlinarith
            · have hbt' : b ≤ t := by omega
              nlinarith
          by_cases hxab : x = a ∨ x = b
          · rcases hxab with rfl | rfl <;> simp
          · push Not at hxab
            have hxS2 : x ∈ S2 :=
              Finset.mem_erase.mpr ⟨hxab.2, Finset.mem_erase.mpr ⟨hxab.1, hxS⟩⟩
            have hR0x := hR0sign x hxS2
            have heq :
                (x - a) * ((x - b) * P R0 x) * ((t - a) * ((t - b) * P R0 t)) =
                  ((x - a) * (x - b)) * ((t - a) * (t - b)) * (P R0 x * P R0 t) := by ring
            rw [heq]
            exact mul_nonneg (mul_nonneg hpair_x hpair_t) hR0x
      · have hS'card2 : S'.card = 2 := by omega
        have hd'0 : d' = 0 := by omega
        subst hd'0
        refine ⟨S', Finset.Subset.refl _, hS'card2, ?_⟩
        intro x hxS
        by_cases hxt : x = t
        · subst hxt
          exact mul_self_nonneg _
        · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxt, hxS⟩
          have hP0 : P S' x = 0 := Finset.prod_eq_zero hxS' (sub_self x)
          simp [hP0]

private lemma lagrange_power_identity (A : Finset ℤ) (k : ℕ) (hk : k < A.card) (x : ℝ) :
    ∑ z ∈ A, (z : ℝ) ^ k *
      (((∏ y ∈ A.erase z, (x - (y : ℝ))) / (∏ y ∈ A.erase z, ((z : ℝ) - (y : ℝ))))) =
    x ^ k := by
  classical
  have hinj : Set.InjOn (fun z : ℤ => (z : ℝ)) A := Int.cast_injective.injOn
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ k).degree < A.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hk
  have hpoly := Lagrange.eq_interpolate (v := fun z : ℤ => (z : ℝ)) (s := A)
    (f := (Polynomial.X : Polynomial ℝ) ^ k) hinj hdeg
  have heval := congrArg (Polynomial.evalRingHom x) hpoly
  simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
    Lagrange.interpolate_apply, map_sum, map_mul, Polynomial.eval_C] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [Lagrange.basis, Polynomial.eval_prod]
  have hdiv : ∀ y ∈ A.erase z,
      Polynomial.eval x (Lagrange.basisDivisor (z : ℝ) (y : ℝ)) =
        (x - (y : ℝ)) / ((z : ℝ) - (y : ℝ)) := by
    intro y _
    simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]
  rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib]

private lemma moment_eq_poly_P (S R : Finset ℤ) (d : ℕ) (hRcard : R.card = d)
    (u w : ℤ → ℝ)
    (hmom : ∀ k : ℕ, k ≤ d → ∑ x ∈ S, u x * (x : ℝ) ^ k = ∑ x ∈ S, w x * (x : ℝ) ^ k) :
    ∑ x ∈ S, u x * (P R x : ℝ) = ∑ x ∈ S, w x * (P R x : ℝ) := by
  classical
  let f : Polynomial ℝ := ∏ y ∈ R, (Polynomial.X - Polynomial.C (y : ℝ))
  have hfeval : ∀ x : ℤ, f.eval (x : ℝ) = (P R x : ℝ) := by
    intro x
    simp [f, P, Polynomial.eval_prod]
  have hdeg : f.natDegree ≤ d := by
    calc f.natDegree
        ≤ ∑ y ∈ R, (Polynomial.X - Polynomial.C (y : ℝ)).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _y ∈ R, 1 := Finset.sum_le_sum
          (f := fun y : ℤ => (Polynomial.X - Polynomial.C (y : ℝ)).natDegree)
          fun y _ => by rw [Polynomial.natDegree_X_sub_C]
      _ = d := by simp [hRcard]
  have hexpand : ∀ (g : ℤ → ℝ),
      ∑ x ∈ S, g x * (P R x : ℝ) =
        ∑ k ∈ Finset.range (d + 1), f.coeff k * ∑ x ∈ S, g x * (x : ℝ) ^ k := by
    intro g
    have h1 : ∑ x ∈ S, g x * (P R x : ℝ) =
        ∑ x ∈ S, ∑ k ∈ Finset.range (d + 1), f.coeff k * (g x * (x : ℝ) ^ k) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hfeval x, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
  rw [hexpand u, hexpand w]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hmom k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma pivot_exchange_exists_valid (S R : Finset ℤ) (t r : ℤ)
    (htS : t ∈ S) (hRsub : R ⊆ S.erase t)
    (hvalid : ∀ x ∈ S, 0 ≤ P R x * P R t)
    (hrR : r ∈ R)
    (hneg : ∃ s ∈ S \ insert t R,
      (Q R t r s : ℝ) / (Q R t r r : ℝ) < 0) :
    ∃ s ∈ S \ insert t R,
      (∀ x ∈ S, 0 ≤ P (insert s (R.erase r)) x * P (insert s (R.erase r)) t) ∧
      0 < (P (insert s (R.erase r)) r : ℝ) / (P (insert s (R.erase r)) t : ℝ) := by
  classical
  have htnotR : t ∉ R := fun h => (Finset.mem_erase.mp (hRsub h)).1 rfl
  have hrt_ne : r ≠ t := (Finset.mem_erase.mp (hRsub hrR)).1
  have hPt_ne : (P R t : ℝ) ≠ 0 := by exact_mod_cast P_ne_zero_of_notMem htnotR
  have hQr_ne : (Q R t r r : ℝ) ≠ 0 := by exact_mod_cast Q_self_ne_zero (R := R) (t := t) (z := r)
  set U := S \ insert t R
  have hP_pos_U : ∀ x ∈ U, 0 < (P R x : ℝ) / (P R t : ℝ) := by
    intro x hxU
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxU).1
    have hxnot : x ∉ insert t R := (Finset.mem_sdiff.mp hxU).2
    have hxnotR : x ∉ R := fun h => hxnot (Finset.mem_insert_of_mem h)
    have hPx_ne : (P R x : ℝ) ≠ 0 := by exact_mod_cast P_ne_zero_of_notMem hxnotR
    have hge : 0 ≤ (P R x : ℝ) * (P R t : ℝ) := by exact_mod_cast hvalid x hxS
    have hpos : 0 < (P R x : ℝ) * (P R t : ℝ) := lt_of_le_of_ne hge (Ne.symm (mul_ne_zero hPx_ne hPt_ne))
    have hsq : 0 < (P R t : ℝ) ^ 2 := sq_pos_of_ne_zero hPt_ne
    have hdiv : 0 < ((P R x : ℝ) * (P R t : ℝ)) / (P R t : ℝ) ^ 2 := div_pos hpos hsq
    have heq : ((P R x : ℝ) * (P R t : ℝ)) / (P R t : ℝ) ^ 2 = (P R x : ℝ) / (P R t : ℝ) := by
      field_simp [hPt_ne]
    linarith
  have hL_rel : ∀ x ∈ U,
      ((Q R t r x : ℝ) / (Q R t r r : ℝ)) * ((x : ℝ) - (r : ℝ)) =
        ((x : ℝ) - (t : ℝ)) * ((P R x : ℝ) / (P R t : ℝ)) * ((P R t : ℝ) / (Q R t r r : ℝ)) := by
    intro x _
    have h1 : (Q R t r x : ℝ) = ((x : ℝ) - (t : ℝ)) * (P (R.erase r) x : ℝ) := by
      have := Q_eq_mul_P_erase (R := R) (t := t) (r := r) (x := x) htnotR hrR
      exact_mod_cast this
    have h2 : (P R x : ℝ) = ((x : ℝ) - (r : ℝ)) * (P (R.erase r) x : ℝ) := by
      have := P_eq_mul_erase (R := R) (r := r) (x := x) hrR
      exact_mod_cast this
    rw [h1, h2]
    field_simp [hQr_ne, hPt_ne]
  have hswap_valid : ∀ s ∈ U,
      (Q R t r s : ℝ) / (Q R t r r : ℝ) < 0 →
      (∀ x ∈ U.erase s,
        0 < (((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ))) / (((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)))) →
      (∀ x ∈ S, 0 ≤ P (insert s (R.erase r)) x * P (insert s (R.erase r)) t) ∧
      0 < (P (insert s (R.erase r)) r : ℝ) / (P (insert s (R.erase r)) t : ℝ) := by
    intro s hsU hLs_neg hratio_pos
    have hsnot : s ∉ insert t R := (Finset.mem_sdiff.mp hsU).2
    have hst_ne : s ≠ t := fun h => hsnot (Finset.mem_insert.mpr (Or.inl h))
    have hsnotR : s ∉ R := fun h => hsnot (Finset.mem_insert_of_mem h)
    have hsnotEr : s ∉ R.erase r := fun h => hsnotR (Finset.mem_of_mem_erase h)
    have hsr_ne : s ≠ r := fun h => hsnotR (h ▸ hrR)
    have htnotR' : t ∉ insert s (R.erase r) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨hst_ne.symm, fun h => htnotR h.2⟩
    have hPt'_ne : (P (insert s (R.erase r)) t : ℝ) ≠ 0 := by
      exact_mod_cast P_ne_zero_of_notMem htnotR'
    have hP'_r_pos : 0 < (P (insert s (R.erase r)) r : ℝ) / (P (insert s (R.erase r)) t : ℝ) := by
      have hrel : (P (insert s (R.erase r)) r : ℝ) / (P (insert s (R.erase r)) t : ℝ) =
          -((P R s : ℝ) / (P R t : ℝ)) / ((Q R t r s : ℝ) / (Q R t r r : ℝ)) := by
        have hp1 : (P (insert s (R.erase r)) r : ℝ) = ((r : ℝ) - (s : ℝ)) * (P (R.erase r) r : ℝ) := by
          exact_mod_cast P_insert (R := R.erase r) (a := s) (x := r) hsnotEr
        have hp2 : (P (insert s (R.erase r)) t : ℝ) = ((t : ℝ) - (s : ℝ)) * (P (R.erase r) t : ℝ) := by
          exact_mod_cast P_insert (R := R.erase r) (a := s) (x := t) hsnotEr
        have hp3 : (P R s : ℝ) = ((s : ℝ) - (r : ℝ)) * (P (R.erase r) s : ℝ) := by
          exact_mod_cast P_eq_mul_erase (R := R) (r := r) (x := s) hrR
        have hp4 : (P R t : ℝ) = ((t : ℝ) - (r : ℝ)) * (P (R.erase r) t : ℝ) := by
          exact_mod_cast P_eq_mul_erase (R := R) (r := r) (x := t) hrR
        have hq1 : (Q R t r s : ℝ) = ((s : ℝ) - (t : ℝ)) * (P (R.erase r) s : ℝ) := by
          exact_mod_cast Q_eq_mul_P_erase (R := R) (t := t) (r := r) (x := s) htnotR hrR
        have hq2 : (Q R t r r : ℝ) = ((r : ℝ) - (t : ℝ)) * (P (R.erase r) r : ℝ) := by
          exact_mod_cast Q_eq_mul_P_erase (R := R) (t := t) (r := r) (x := r) htnotR hrR
        have hPs_ne : (P (R.erase r) s : ℝ) ≠ 0 := by
          exact_mod_cast P_ne_zero_of_notMem hsnotEr
        have hPt0_ne : (P (R.erase r) t : ℝ) ≠ 0 := by
          exact_mod_cast P_ne_zero_of_notMem (fun h => htnotR (Finset.mem_of_mem_erase h))
        have hPr0_ne : (P (R.erase r) r : ℝ) ≠ 0 := by
          exact_mod_cast P_ne_zero_of_notMem (Finset.notMem_erase r R)
        have hts_ne : (t : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hst_ne.symm)
        have hst_ne' : (s : ℝ) - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hst_ne)
        have htr_ne : (t : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hrt_ne.symm)
        have hrt_ne' : (r : ℝ) - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hrt_ne)
        rw [hp1, hp2, hp3, hp4, hq1, hq2]
        field_simp [hPs_ne, hPt0_ne, hPr0_ne, hts_ne, hst_ne', htr_ne, hrt_ne']
        ring
      rw [hrel]
      have hnum_neg : -((P R s : ℝ) / (P R t : ℝ)) < 0 := neg_lt_zero.mpr (hP_pos_U s hsU)
      exact div_pos_of_neg_of_neg hnum_neg hLs_neg
    refine ⟨?_, hP'_r_pos⟩
    intro x hxS
    by_cases hxR' : x ∈ insert s (R.erase r)
    · have h0 : P (insert s (R.erase r)) x = 0 := Finset.prod_eq_zero hxR' (sub_self x)
      simp [h0]
    · by_cases hxt : x = t
      · subst hxt; exact mul_self_nonneg _
      · by_cases hxr : x = r
        · subst hxr
          have hmul : 0 < (P (insert s (R.erase x)) x : ℝ) * (P (insert s (R.erase x)) t : ℝ) := by
            have hsq : 0 < (P (insert s (R.erase x)) t : ℝ) ^ 2 := sq_pos_of_ne_zero hPt'_ne
            have h1 := mul_pos hP'_r_pos hsq
            have heq : ((P (insert s (R.erase x)) x : ℝ) / (P (insert s (R.erase x)) t : ℝ)) *
                (P (insert s (R.erase x)) t : ℝ) ^ 2 =
                (P (insert s (R.erase x)) x : ℝ) * (P (insert s (R.erase x)) t : ℝ) := by
              field_simp [hPt'_ne]
            linarith
          exact_mod_cast le_of_lt hmul
        · have hxU : x ∈ U := by
            refine Finset.mem_sdiff.mpr ⟨hxS, ?_⟩
            simp only [Finset.mem_insert, not_or]
            refine ⟨hxt, fun hxR => hxR' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxr, hxR⟩))⟩
          have hxs : x ≠ s := fun h => hxR' (Finset.mem_insert.mpr (Or.inl h))
          have hxUer : x ∈ U.erase s := Finset.mem_erase.mpr ⟨hxs, hxU⟩
          have hrat := hratio_pos x hxUer
          have hrel_x :
              (P (insert s (R.erase r)) x : ℝ) * (P (insert s (R.erase r)) t : ℝ) =
                ((P R x : ℝ) * (P R t : ℝ)) *
                  ((((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ))) /
                    (((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)))) := by
            have hp1 : (P (insert s (R.erase r)) x : ℝ) = ((x : ℝ) - (s : ℝ)) * (P (R.erase r) x : ℝ) := by
              exact_mod_cast P_insert (R := R.erase r) (a := s) (x := x) hsnotEr
            have hp2 : (P (insert s (R.erase r)) t : ℝ) = ((t : ℝ) - (s : ℝ)) * (P (R.erase r) t : ℝ) := by
              exact_mod_cast P_insert (R := R.erase r) (a := s) (x := t) hsnotEr
            have hp3 : (P R x : ℝ) = ((x : ℝ) - (r : ℝ)) * (P (R.erase r) x : ℝ) := by
              exact_mod_cast P_eq_mul_erase (R := R) (r := r) (x := x) hrR
            have hp4 : (P R t : ℝ) = ((t : ℝ) - (r : ℝ)) * (P (R.erase r) t : ℝ) := by
              exact_mod_cast P_eq_mul_erase (R := R) (r := r) (x := t) hrR
            have hxr_ne : (x : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxr)
            have htr_ne : (t : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hrt_ne.symm)
            rw [hp1, hp2, hp3, hp4]
            field_simp [hxr_ne, htr_ne]
          have hPxPt_pos : 0 < (P R x : ℝ) * (P R t : ℝ) := by
            have hsq : 0 < (P R t : ℝ) ^ 2 := sq_pos_of_ne_zero hPt_ne
            have h1 := mul_pos (hP_pos_U x hxU) hsq
            have heq : ((P R x : ℝ) / (P R t : ℝ)) * (P R t : ℝ) ^ 2 =
                (P R x : ℝ) * (P R t : ℝ) := by field_simp [hPt_ne]
            linarith
          have hpos : 0 < (P (insert s (R.erase r)) x : ℝ) * (P (insert s (R.erase r)) t : ℝ) := by
            rw [hrel_x]
            exact mul_pos hPxPt_pos hrat
          exact_mod_cast le_of_lt hpos
  set K : ℝ := (P R t : ℝ) / (Q R t r r : ℝ)
  have hK_ne : K ≠ 0 := div_ne_zero hPt_ne hQr_ne
  have hL_sign : ∀ x ∈ U,
      ((Q R t r x : ℝ) / (Q R t r r : ℝ) < 0) ↔
        (((x : ℝ) - (t : ℝ)) / ((x : ℝ) - (r : ℝ)) * K < 0) := by
    intro x hxU
    have hxnot : x ∉ insert t R := (Finset.mem_sdiff.mp hxU).2
    have hxr : x ≠ r := fun h => hxnot (Finset.mem_insert_of_mem (h ▸ hrR))
    have hxr_ne : (x : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxr)
    have heq : (Q R t r x : ℝ) / (Q R t r r : ℝ) =
        ((P R x : ℝ) / (P R t : ℝ)) * (((x : ℝ) - (t : ℝ)) / ((x : ℝ) - (r : ℝ)) * K) := by
      have h := hL_rel x hxU
      dsimp only [K] at h ⊢
      field_simp [hxr_ne, hPt_ne, hQr_ne] at h ⊢
      linarith
    rw [heq]
    have hpos := hP_pos_U x hxU
    constructor
    · intro h
      by_contra hge
      push Not at hge
      linarith [mul_nonneg (le_of_lt hpos) hge]
    · intro h
      exact mul_neg_of_pos_of_neg hpos h
  rcases hneg with ⟨s0, hs0U, hLs0⟩
  have hLs0' := (hL_sign s0 hs0U).mp hLs0
  rcases lt_or_gt_of_ne hrt_ne with hrt | htr
  · rcases lt_or_gt_of_ne hK_ne with hKneg | hKpos
    · set U1 := U.filter (fun x => x < r)
      set U3 := U.filter (fun x => t < x)
      by_cases hU1 : U1.Nonempty
      · set s := U1.max' hU1
        have hs_mem : s ∈ U1 := Finset.max'_mem U1 hU1
        have hsU : s ∈ U := (Finset.mem_filter.mp hs_mem).1
        have hsr : s < r := (Finset.mem_filter.mp hs_mem).2
        have hLs : (Q R t r s : ℝ) / (Q R t r r : ℝ) < 0 := by
          rw [hL_sign s hsU]
          have hfrac : 0 < ((s : ℝ) - (t : ℝ)) / ((s : ℝ) - (r : ℝ)) :=
            div_pos_of_neg_of_neg (by exact_mod_cast (show s - t < 0 by omega))
              (by exact_mod_cast (show s - r < 0 by omega))
          exact mul_neg_of_pos_of_neg hfrac hKneg
        refine ⟨s, hsU, hswap_valid s hsU hLs ?_⟩
        intro x hx
        have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
        have hxU : x ∈ U := (Finset.mem_erase.mp hx).2
        have hxnot : x ∉ insert t R := (Finset.mem_sdiff.mp hxU).2
        have hxr : x ≠ r := fun h => hxnot (Finset.mem_insert_of_mem (h ▸ hrR))
        have hpos_t : 0 < ((t : ℝ) - (s : ℝ)) := by exact_mod_cast (show 0 < t - s by omega)
        have hpos_tr : 0 < ((t : ℝ) - (r : ℝ)) := by exact_mod_cast (show 0 < t - r by omega)
        by_cases hxr_lt : x < r
        · have hxU1 : x ∈ U1 := Finset.mem_filter.mpr ⟨hxU, hxr_lt⟩
          have hxs_le : x ≤ s := Finset.le_max' U1 x hxU1
          have hxs_lt : x < s := by omega
          have h1 : ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) < 0 :=
            mul_neg_of_neg_of_pos (by exact_mod_cast (show x - s < 0 by omega)) hpos_t
          have h2 : ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) < 0 :=
            mul_neg_of_neg_of_pos (by exact_mod_cast (show x - r < 0 by omega)) hpos_tr
          exact div_pos_of_neg_of_neg h1 h2
        · have hrx : r < x := by omega
          have h1 : 0 < ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) :=
            mul_pos (by exact_mod_cast (show 0 < x - s by omega)) hpos_t
          have h2 : 0 < ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) :=
            mul_pos (by exact_mod_cast (show 0 < x - r by omega)) hpos_tr
          exact div_pos h1 h2
      · have hU1_empty : ∀ x ∈ U, r < x := by
          intro x hxU
          have hxnot : x ∉ insert t R := (Finset.mem_sdiff.mp hxU).2
          have hxr : x ≠ r := fun h => hxnot (Finset.mem_insert_of_mem (h ▸ hrR))
          by_contra hle
          exact hU1 ⟨x, Finset.mem_filter.mpr ⟨hxU, by omega⟩⟩
        have hU3 : U3.Nonempty := by
          refine ⟨s0, Finset.mem_filter.mpr ⟨hs0U, ?_⟩⟩
          have hr_s0 : r < s0 := hU1_empty s0 hs0U
          have hs0not : s0 ∉ insert t R := (Finset.mem_sdiff.mp hs0U).2
          have hs0t : s0 ≠ t := fun h => hs0not (Finset.mem_insert.mpr (Or.inl h))
          by_contra hle
          have hfrac_neg : ((s0 : ℝ) - (t : ℝ)) / ((s0 : ℝ) - (r : ℝ)) < 0 :=
            div_neg_of_neg_of_pos (by exact_mod_cast (show s0 - t < 0 by omega))
              (by exact_mod_cast (show 0 < s0 - r by omega))
          linarith [mul_pos_of_neg_of_neg hfrac_neg hKneg]
        set s := U3.max' hU3
        have hs_mem : s ∈ U3 := Finset.max'_mem U3 hU3
        have hsU : s ∈ U := (Finset.mem_filter.mp hs_mem).1
        have hts : t < s := (Finset.mem_filter.mp hs_mem).2
        have hLs : (Q R t r s : ℝ) / (Q R t r r : ℝ) < 0 := by
          rw [hL_sign s hsU]
          have hfrac : 0 < ((s : ℝ) - (t : ℝ)) / ((s : ℝ) - (r : ℝ)) :=
            div_pos (by exact_mod_cast (show 0 < s - t by omega))
              (by exact_mod_cast (show 0 < s - r by omega))
          exact mul_neg_of_pos_of_neg hfrac hKneg
        refine ⟨s, hsU, hswap_valid s hsU hLs ?_⟩
        intro x hx
        have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
        have hxU : x ∈ U := (Finset.mem_erase.mp hx).2
        have hrx : r < x := hU1_empty x hxU
        have hxs_lt : x < s := by
          by_cases htx : t < x
          · have hxU3 : x ∈ U3 := Finset.mem_filter.mpr ⟨hxU, htx⟩
            have hle := Finset.le_max' U3 x hxU3
            omega
          · omega
        have h1 : 0 < ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) :=
          mul_pos_of_neg_of_neg (by exact_mod_cast (show x - s < 0 by omega))
            (by exact_mod_cast (show t - s < 0 by omega))
        have h2 : 0 < ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) :=
          mul_pos (by exact_mod_cast (show 0 < x - r by omega))
            (by exact_mod_cast (show 0 < t - r by omega))
        exact div_pos h1 h2
    · set U2 := U.filter (fun x => r < x ∧ x < t)
      have hU2 : U2.Nonempty := by
        refine ⟨s0, Finset.mem_filter.mpr ⟨hs0U, ?_⟩⟩
        have hs0not : s0 ∉ insert t R := (Finset.mem_sdiff.mp hs0U).2
        have hs0r : s0 ≠ r := fun h => hs0not (Finset.mem_insert_of_mem (h ▸ hrR))
        have hs0t : s0 ≠ t := fun h => hs0not (Finset.mem_insert.mpr (Or.inl h))
        by_contra hnot
        by_cases hlt : s0 < r
        · have hfrac : 0 < ((s0 : ℝ) - (t : ℝ)) / ((s0 : ℝ) - (r : ℝ)) :=
            div_pos_of_neg_of_neg (by exact_mod_cast (show s0 - t < 0 by omega))
              (by exact_mod_cast (show s0 - r < 0 by omega))
          linarith [mul_pos hfrac hKpos]
        · have hgt : t < s0 := by omega
          have hfrac : 0 < ((s0 : ℝ) - (t : ℝ)) / ((s0 : ℝ) - (r : ℝ)) :=
            div_pos (by exact_mod_cast (show 0 < s0 - t by omega))
              (by exact_mod_cast (show 0 < s0 - r by omega))
          linarith [mul_pos hfrac hKpos]
      set s := U2.min' hU2
      have hs_mem : s ∈ U2 := Finset.min'_mem U2 hU2
      have hsU : s ∈ U := (Finset.mem_filter.mp hs_mem).1
      have hrs : r < s := (Finset.mem_filter.mp hs_mem).2.1
      have hst : s < t := (Finset.mem_filter.mp hs_mem).2.2
      have hLs : (Q R t r s : ℝ) / (Q R t r r : ℝ) < 0 := by
        rw [hL_sign s hsU]
        have hfrac : ((s : ℝ) - (t : ℝ)) / ((s : ℝ) - (r : ℝ)) < 0 :=
          div_neg_of_neg_of_pos (by exact_mod_cast (show s - t < 0 by omega))
            (by exact_mod_cast (show 0 < s - r by omega))
        exact mul_neg_of_neg_of_pos hfrac hKpos
      refine ⟨s, hsU, hswap_valid s hsU hLs ?_⟩
      intro x hx
      have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
      have hxU : x ∈ U := (Finset.mem_erase.mp hx).2
      have hxnot : x ∉ insert t R := (Finset.mem_sdiff.mp hxU).2
      have hxr : x ≠ r := fun h => hxnot (Finset.mem_insert_of_mem (h ▸ hrR))
      have hpos_ts : 0 < ((t : ℝ) - (s : ℝ)) := by exact_mod_cast (show 0 < t - s by omega)
      have hpos_tr : 0 < ((t : ℝ) - (r : ℝ)) := by exact_mod_cast (show 0 < t - r by omega)
      by_cases hxr_lt : x < r
      · have h1 : ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) < 0 :=
          mul_neg_of_neg_of_pos (by exact_mod_cast (show x - s < 0 by omega)) hpos_ts
        have h2 : ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) < 0 :=
          mul_neg_of_neg_of_pos (by exact_mod_cast (show x - r < 0 by omega)) hpos_tr
        exact div_pos_of_neg_of_neg h1 h2
      · have hsx : s < x := by
          by_cases hxt : x < t
          · have hxU2 : x ∈ U2 := Finset.mem_filter.mpr ⟨hxU, ⟨by omega, hxt⟩⟩
            have hle := Finset.min'_le U2 x hxU2
            omega
          · omega
        have h1 : 0 < ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) :=
          mul_pos (by exact_mod_cast (show 0 < x - s by omega)) hpos_ts
        have h2 : 0 < ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) :=
          mul_pos (by exact_mod_cast (show 0 < x - r by omega)) hpos_tr
        exact div_pos h1 h2
  · rcases lt_or_gt_of_ne hK_ne with hKneg | hKpos
    · set U1 := U.filter (fun x => r < x)
      set U3 := U.filter (fun x => x < t)
      by_cases hU1 : U1.Nonempty
      · set s := U1.min' hU1
        have hs_mem : s ∈ U1 := Finset.min'_mem U1 hU1
        have hsU : s ∈ U := (Finset.mem_filter.mp hs_mem).1
        have hrs : r < s := (Finset.mem_filter.mp hs_mem).2
        have hLs : (Q R t r s : ℝ) / (Q R t r r : ℝ) < 0 := by
          rw [hL_sign s hsU]
          have hfrac : 0 < ((s : ℝ) - (t : ℝ)) / ((s : ℝ) - (r : ℝ)) :=
            div_pos (by exact_mod_cast (show 0 < s - t by omega))
              (by exact_mod_cast (show 0 < s - r by omega))
          exact mul_neg_of_pos_of_neg hfrac hKneg
        refine ⟨s, hsU, hswap_valid s hsU hLs ?_⟩
        intro x hx
        have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
        have hxU : x ∈ U := (Finset.mem_erase.mp hx).2
        have hxnot : x ∉ insert t R := (Finset.mem_sdiff.mp hxU).2
        have hxr : x ≠ r := fun h => hxnot (Finset.mem_insert_of_mem (h ▸ hrR))
        have hneg_ts : ((t : ℝ) - (s : ℝ)) < 0 := by exact_mod_cast (show t - s < 0 by omega)
        have hneg_tr : ((t : ℝ) - (r : ℝ)) < 0 := by exact_mod_cast (show t - r < 0 by omega)
        by_cases hrx_lt : r < x
        · have hxU1 : x ∈ U1 := Finset.mem_filter.mpr ⟨hxU, hrx_lt⟩
          have hsx_le : s ≤ x := Finset.min'_le U1 x hxU1
          have hsx_lt : s < x := by omega
          have h1 : ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) < 0 :=
            mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < x - s by omega)) hneg_ts
          have h2 : ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) < 0 :=
            mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < x - r by omega)) hneg_tr
          exact div_pos_of_neg_of_neg h1 h2
        · have hxr_lt : x < r := by omega
          have h1 : 0 < ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) :=
            mul_pos_of_neg_of_neg (by exact_mod_cast (show x - s < 0 by omega)) hneg_ts
          have h2 : 0 < ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) :=
            mul_pos_of_neg_of_neg (by exact_mod_cast (show x - r < 0 by omega)) hneg_tr
          exact div_pos h1 h2
      · have hU1_empty : ∀ x ∈ U, x < r := by
          intro x hxU
          have hxnot : x ∉ insert t R := (Finset.mem_sdiff.mp hxU).2
          have hxr : x ≠ r := fun h => hxnot (Finset.mem_insert_of_mem (h ▸ hrR))
          by_contra hle
          exact hU1 ⟨x, Finset.mem_filter.mpr ⟨hxU, by omega⟩⟩
        have hU3 : U3.Nonempty := by
          refine ⟨s0, Finset.mem_filter.mpr ⟨hs0U, ?_⟩⟩
          have hs0_r : s0 < r := hU1_empty s0 hs0U
          have hs0not : s0 ∉ insert t R := (Finset.mem_sdiff.mp hs0U).2
          have hs0t : s0 ≠ t := fun h => hs0not (Finset.mem_insert.mpr (Or.inl h))
          by_contra hle
          have hfrac_neg : ((s0 : ℝ) - (t : ℝ)) / ((s0 : ℝ) - (r : ℝ)) < 0 :=
            div_neg_of_pos_of_neg (by exact_mod_cast (show 0 < s0 - t by omega))
              (by exact_mod_cast (show s0 - r < 0 by omega))
          linarith [mul_pos_of_neg_of_neg hfrac_neg hKneg]
        set s := U3.min' hU3
        have hs_mem : s ∈ U3 := Finset.min'_mem U3 hU3
        have hsU : s ∈ U := (Finset.mem_filter.mp hs_mem).1
        have hst : s < t := (Finset.mem_filter.mp hs_mem).2
        have hLs : (Q R t r s : ℝ) / (Q R t r r : ℝ) < 0 := by
          rw [hL_sign s hsU]
          have hfrac : 0 < ((s : ℝ) - (t : ℝ)) / ((s : ℝ) - (r : ℝ)) :=
            div_pos_of_neg_of_neg (by exact_mod_cast (show s - t < 0 by omega))
              (by exact_mod_cast (show s - r < 0 by omega))
          exact mul_neg_of_pos_of_neg hfrac hKneg
        refine ⟨s, hsU, hswap_valid s hsU hLs ?_⟩
        intro x hx
        have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
        have hxU : x ∈ U := (Finset.mem_erase.mp hx).2
        have hxr : x < r := hU1_empty x hxU
        have hsx_lt : s < x := by
          by_cases hxt : x < t
          · have hxU3 : x ∈ U3 := Finset.mem_filter.mpr ⟨hxU, hxt⟩
            have hle := Finset.min'_le U3 x hxU3
            omega
          · omega
        have h1 : 0 < ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) :=
          mul_pos (by exact_mod_cast (show 0 < x - s by omega))
            (by exact_mod_cast (show 0 < t - s by omega))
        have h2 : 0 < ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) :=
          mul_pos_of_neg_of_neg (by exact_mod_cast (show x - r < 0 by omega))
            (by exact_mod_cast (show t - r < 0 by omega))
        exact div_pos h1 h2
    · set U2 := U.filter (fun x => t < x ∧ x < r)
      have hU2 : U2.Nonempty := by
        refine ⟨s0, Finset.mem_filter.mpr ⟨hs0U, ?_⟩⟩
        have hs0not : s0 ∉ insert t R := (Finset.mem_sdiff.mp hs0U).2
        have hs0r : s0 ≠ r := fun h => hs0not (Finset.mem_insert_of_mem (h ▸ hrR))
        have hs0t : s0 ≠ t := fun h => hs0not (Finset.mem_insert.mpr (Or.inl h))
        by_contra hnot
        by_cases hgt : r < s0
        · have hfrac : 0 < ((s0 : ℝ) - (t : ℝ)) / ((s0 : ℝ) - (r : ℝ)) :=
            div_pos (by exact_mod_cast (show 0 < s0 - t by omega))
              (by exact_mod_cast (show 0 < s0 - r by omega))
          linarith [mul_pos hfrac hKpos]
        · have hlt : s0 < t := by omega
          have hfrac : 0 < ((s0 : ℝ) - (t : ℝ)) / ((s0 : ℝ) - (r : ℝ)) :=
            div_pos_of_neg_of_neg (by exact_mod_cast (show s0 - t < 0 by omega))
              (by exact_mod_cast (show s0 - r < 0 by omega))
          linarith [mul_pos hfrac hKpos]
      set s := U2.max' hU2
      have hs_mem : s ∈ U2 := Finset.max'_mem U2 hU2
      have hsU : s ∈ U := (Finset.mem_filter.mp hs_mem).1
      have hts : t < s := (Finset.mem_filter.mp hs_mem).2.1
      have hsr : s < r := (Finset.mem_filter.mp hs_mem).2.2
      have hLs : (Q R t r s : ℝ) / (Q R t r r : ℝ) < 0 := by
        rw [hL_sign s hsU]
        have hfrac : ((s : ℝ) - (t : ℝ)) / ((s : ℝ) - (r : ℝ)) < 0 :=
          div_neg_of_pos_of_neg (by exact_mod_cast (show 0 < s - t by omega))
            (by exact_mod_cast (show s - r < 0 by omega))
        exact mul_neg_of_neg_of_pos hfrac hKpos
      refine ⟨s, hsU, hswap_valid s hsU hLs ?_⟩
      intro x hx
      have hxs : x ≠ s := (Finset.mem_erase.mp hx).1
      have hxU : x ∈ U := (Finset.mem_erase.mp hx).2
      have hxnot : x ∉ insert t R := (Finset.mem_sdiff.mp hxU).2
      have hxr : x ≠ r := fun h => hxnot (Finset.mem_insert_of_mem (h ▸ hrR))
      have hneg_ts : ((t : ℝ) - (s : ℝ)) < 0 := by exact_mod_cast (show t - s < 0 by omega)
      have hneg_tr : ((t : ℝ) - (r : ℝ)) < 0 := by exact_mod_cast (show t - r < 0 by omega)
      by_cases hrx_lt : r < x
      · have h1 : ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < x - s by omega)) hneg_ts
        have h2 : ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < x - r by omega)) hneg_tr
        exact div_pos_of_neg_of_neg h1 h2
      · have hxs_lt : x < s := by
          by_cases htx : t < x
          · have hxU2 : x ∈ U2 := Finset.mem_filter.mpr ⟨hxU, ⟨htx, by omega⟩⟩
            have hle := Finset.le_max' U2 x hxU2
            omega
          · omega
        have h1 : 0 < ((x : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) :=
          mul_pos_of_neg_of_neg (by exact_mod_cast (show x - s < 0 by omega)) hneg_ts
        have h2 : 0 < ((x : ℝ) - (r : ℝ)) * ((t : ℝ) - (r : ℝ)) :=
          mul_pos_of_neg_of_neg (by exact_mod_cast (show x - r < 0 by omega)) hneg_tr
        exact div_pos h1 h2

end Hpm18mContactCapAux

theorem Conjectures.Goldbach.Hpm18mContactCap : (by
  classical
  exact
    ∀ (S : Finset ℤ) (t : ℤ), t ∈ S →
    let P := fun (R : Finset ℤ) (x : ℤ) => ∏ y ∈ R, (x-y)

    ∀ (w : ℤ → ℝ) (d : ℕ), (∀ x ∈ S, 0 ≤ w x) → d < S.card →
    let ok := fun v : ℤ → ℝ => (∀ x ∈ S, 0 ≤ v x) ∧
      ∀ k : ℕ, k ≤ d → ∑ x ∈ S, v x * (x : ℝ)^k = ∑ x ∈ S, w x * (x : ℝ)^k
    ∃ R : Finset ℤ, R ⊆ S.erase t ∧ R.card = d ∧
      (∀ x ∈ S, 0 ≤ P R x * P R t) ∧
      ∃ v : ℤ → ℝ, ok v ∧ (∀ x ∈ S, x ∉ insert t R → v x = 0) ∧
        v t = (∑ x ∈ S, w x * (P R x : ℝ)) / (P R t : ℝ) ∧
        ∀ u : ℤ → ℝ, ok u → u t ≤ v t) := by
  classical
  intro S t htS P w d hw hd ok
  let Phi : Finset ℤ → ℝ := fun R => (∑ x ∈ S, w x * (P R x : ℝ)) / (P R t : ℝ)
  let Valid : Finset (Finset ℤ) :=
    ((S.erase t).powersetCard d).filter (fun R => ∀ x ∈ S, 0 ≤ P R x * P R t)
  have hValid_ne : Valid.Nonempty := by
    rcases Hpm18mContactCapAux.exists_valid_R d S t htS hd with ⟨R0, hsub, hcard, hsign⟩
    exact ⟨R0, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hsign⟩⟩
  rcases Finset.exists_min_image Valid Phi hValid_ne with ⟨R, hRmem, hRmin⟩
  have hRsub : R ⊆ S.erase t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hRmem).1).1
  have hRcard : R.card = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hRmem).1).2
  have hRsign : ∀ x ∈ S, 0 ≤ P R x * P R t := (Finset.mem_filter.mp hRmem).2
  have htnotR : t ∉ R := fun h => (Finset.mem_erase.mp (hRsub h)).1 rfl
  have hPt_ne : (P R t : ℝ) ≠ 0 := by exact_mod_cast Hpm18mContactCapAux.P_ne_zero_of_notMem htnotR
  let v : ℤ → ℝ := fun z =>
    if z ∈ insert t R then
      (∑ x ∈ S, w x * (Hpm18mContactCapAux.Q R t z x : ℝ)) /
        (Hpm18mContactCapAux.Q R t z z : ℝ)
    else 0
  have hvt : v t = (∑ x ∈ S, w x * (P R x : ℝ)) / (P R t : ℝ) := by
    simp only [v, Finset.mem_insert_self, ↓reduceIte]
    have hq : ∀ x : ℤ, Hpm18mContactCapAux.Q R t t x = P R x := fun x =>
      Hpm18mContactCapAux.Q_t_eq_P htnotR
    simp [hq]
  have hv_nonneg : ∀ z ∈ S, 0 ≤ v z := by
    intro z hzS
    by_cases hzins : z ∈ insert t R
    · by_cases hzt : z = t
      · subst hzt
        rw [hvt]
        have hsum_nn : 0 ≤ ∑ x ∈ S, w x * ((P R x : ℝ) / (P R z : ℝ)) := by
          refine Finset.sum_nonneg fun x hx => ?_
          have hmul_nn : 0 ≤ (P R x : ℝ) * (P R z : ℝ) := by exact_mod_cast hRsign x hx
          have hdiv_nn : 0 ≤ (P R x : ℝ) / (P R z : ℝ) := by
            have hsq : 0 < (P R z : ℝ) ^ 2 := sq_pos_of_ne_zero hPt_ne
            have h1 : 0 ≤ ((P R x : ℝ) * (P R z : ℝ)) / (P R z : ℝ) ^ 2 :=
              div_nonneg hmul_nn (le_of_lt hsq)
            have heq : ((P R x : ℝ) * (P R z : ℝ)) / (P R z : ℝ) ^ 2 =
                (P R x : ℝ) / (P R z : ℝ) := by field_simp [hPt_ne]
            linarith
          exact mul_nonneg (hw x hx) hdiv_nn
        have heq : (∑ x ∈ S, w x * (P R x : ℝ)) / (P R z : ℝ) =
            ∑ x ∈ S, w x * ((P R x : ℝ) / (P R z : ℝ)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [heq]
        exact hsum_nn
      · have hzR : z ∈ R := by
          rcases Finset.mem_insert.mp hzins with rfl | h
          · exact False.elim (hzt rfl)
          · exact h
        by_contra hv_lt
        push Not at hv_lt
        have hQz_ne : (Hpm18mContactCapAux.Q R t z z : ℝ) ≠ 0 := by
          exact_mod_cast Hpm18mContactCapAux.Q_self_ne_zero (R := R) (t := t) (z := z)
        have hv_rew : v z =
            ∑ x ∈ S, w x * ((Hpm18mContactCapAux.Q R t z x : ℝ) /
              (Hpm18mContactCapAux.Q R t z z : ℝ)) := by
          simp only [v, hzins, ↓reduceIte, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        have hneg_ex : ∃ s ∈ S \ insert t R,
            (Hpm18mContactCapAux.Q R t z s : ℝ) / (Hpm18mContactCapAux.Q R t z z : ℝ) < 0 := by
          by_contra hall
          push Not at hall
          have hge0 : 0 ≤ v z := by
            rw [hv_rew]
            refine Finset.sum_nonneg fun x hxS => ?_
            by_cases hxins : x ∈ insert t R
            · by_cases hxz : x = z
              · subst hxz
                rw [div_self hQz_ne, mul_one]
                exact hw x hxS
              · have hxmem : x ∈ (insert t R).erase z := Finset.mem_erase.mpr ⟨hxz, hxins⟩
                have hQ0 : Hpm18mContactCapAux.Q R t z x = 0 :=
                  Finset.prod_eq_zero hxmem (sub_self x)
                simp [hQ0]
            · exact mul_nonneg (hw x hxS) (hall x (Finset.mem_sdiff.mpr ⟨hxS, hxins⟩))
          linarith
        rcases Hpm18mContactCapAux.pivot_exchange_exists_valid S R t z htS hRsub hRsign hzR hneg_ex with
          ⟨s, hsU, hR'sign, hP'z_pos⟩
        set R' := insert s (R.erase z)
        have hsS : s ∈ S := (Finset.mem_sdiff.mp hsU).1
        have hsnot : s ∉ insert t R := (Finset.mem_sdiff.mp hsU).2
        have hst_ne : s ≠ t := fun h => hsnot (Finset.mem_insert.mpr (Or.inl h))
        have hsnotR : s ∉ R := fun h => hsnot (Finset.mem_insert_of_mem h)
        have hsnotEr : s ∉ R.erase z := fun h => hsnotR (Finset.mem_of_mem_erase h)
        have hR'sub : R' ⊆ S.erase t := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyEr
          · exact Finset.mem_erase.mpr ⟨hst_ne, hsS⟩
          · exact hRsub (Finset.mem_of_mem_erase hyEr)
        have hR'card : R'.card = d := by
          rw [Finset.card_insert_of_notMem hsnotEr, Finset.card_erase_of_mem hzR, hRcard]
          have hpos : 0 < d := by
            rw [← hRcard]
            exact Finset.card_pos.mpr ⟨z, hzR⟩
          omega
        have hR'mem : R' ∈ Valid :=
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hR'sub, hR'card⟩, hR'sign⟩
        have htnotR' : t ∉ R' := fun h => (Finset.mem_erase.mp (hR'sub h)).1 rfl
        have hPt'_ne : (P R' t : ℝ) ≠ 0 := by
          exact_mod_cast Hpm18mContactCapAux.P_ne_zero_of_notMem htnotR'
        have hdiff_id : ∀ x : ℤ,
            (P R' x : ℝ) / (P R' t : ℝ) - (P R x : ℝ) / (P R t : ℝ) =
              ((P R' z : ℝ) / (P R' t : ℝ)) *
                ((Hpm18mContactCapAux.Q R t z x : ℝ) / (Hpm18mContactCapAux.Q R t z z : ℝ)) := by
          intro x
          have hp1 : (P R' x : ℝ) = ((x : ℝ) - (s : ℝ)) * (Hpm18mContactCapAux.P (R.erase z) x : ℝ) := by
            exact_mod_cast Hpm18mContactCapAux.P_insert (R := R.erase z) (a := s) (x := x) hsnotEr
          have hp2 : (P R' t : ℝ) = ((t : ℝ) - (s : ℝ)) * (Hpm18mContactCapAux.P (R.erase z) t : ℝ) := by
            exact_mod_cast Hpm18mContactCapAux.P_insert (R := R.erase z) (a := s) (x := t) hsnotEr
          have hp3 : (P R' z : ℝ) = ((z : ℝ) - (s : ℝ)) * (Hpm18mContactCapAux.P (R.erase z) z : ℝ) := by
            exact_mod_cast Hpm18mContactCapAux.P_insert (R := R.erase z) (a := s) (x := z) hsnotEr
          have hp4 : (P R x : ℝ) = ((x : ℝ) - (z : ℝ)) * (Hpm18mContactCapAux.P (R.erase z) x : ℝ) := by
            exact_mod_cast Hpm18mContactCapAux.P_eq_mul_erase (R := R) (r := z) (x := x) hzR
          have hp5 : (P R t : ℝ) = ((t : ℝ) - (z : ℝ)) * (Hpm18mContactCapAux.P (R.erase z) t : ℝ) := by
            exact_mod_cast Hpm18mContactCapAux.P_eq_mul_erase (R := R) (r := z) (x := t) hzR
          have hq1 : (Hpm18mContactCapAux.Q R t z x : ℝ) =
              ((x : ℝ) - (t : ℝ)) * (Hpm18mContactCapAux.P (R.erase z) x : ℝ) := by
            exact_mod_cast Hpm18mContactCapAux.Q_eq_mul_P_erase (R := R) (t := t) (r := z) (x := x) htnotR hzR
          have hq2 : (Hpm18mContactCapAux.Q R t z z : ℝ) =
              ((z : ℝ) - (t : ℝ)) * (Hpm18mContactCapAux.P (R.erase z) z : ℝ) := by
            exact_mod_cast Hpm18mContactCapAux.Q_eq_mul_P_erase (R := R) (t := t) (r := z) (x := z) htnotR hzR
          have hPt0_ne : (Hpm18mContactCapAux.P (R.erase z) t : ℝ) ≠ 0 := by
            exact_mod_cast Hpm18mContactCapAux.P_ne_zero_of_notMem (fun h => htnotR (Finset.mem_of_mem_erase h))
          have hPz0_ne : (Hpm18mContactCapAux.P (R.erase z) z : ℝ) ≠ 0 := by
            exact_mod_cast Hpm18mContactCapAux.P_ne_zero_of_notMem (Finset.notMem_erase z R)
          have hts_ne : (t : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hst_ne.symm)
          have htz_ne : (t : ℝ) - (z : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hzt)
          have hzt_ne : (z : ℝ) - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hzt)
          rw [hp1, hp2, hp3, hp4, hp5, hq1, hq2]
          field_simp [hPt0_ne, hPz0_ne, hts_ne, htz_ne, hzt_ne]
          ring
        have hPhi_diff : Phi R' - Phi R = ((P R' z : ℝ) / (P R' t : ℝ)) * v z := by
          dsimp only [Phi]
          rw [hv_rew, Finset.mul_sum]
          have h1 : (∑ x ∈ S, w x * (P R' x : ℝ)) / (P R' t : ℝ) -
              (∑ x ∈ S, w x * (P R x : ℝ)) / (P R t : ℝ) =
              ∑ x ∈ S, w x * ((P R' x : ℝ) / (P R' t : ℝ) - (P R x : ℝ) / (P R t : ℝ)) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [h1]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hdiff_id x]
          ring
        have hPhi_lt : Phi R' < Phi R := by
          have hneg_prod : ((P R' z : ℝ) / (P R' t : ℝ)) * v z < 0 :=
            mul_neg_of_pos_of_neg hP'z_pos hv_lt
          linarith
        linarith [hRmin R' hR'mem]
    · simp only [v, hzins, ↓reduceIte]
      exact le_refl 0
  have hv_mom : ∀ k : ℕ, k ≤ d → ∑ z ∈ S, v z * (z : ℝ) ^ k = ∑ x ∈ S, w x * (x : ℝ) ^ k := by
    intro k hk
    have hins_sub : insert t R ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzR
      · exact htS
      · exact Finset.mem_of_mem_erase (hRsub hzR)
    have htrunc : ∑ z ∈ S, v z * (z : ℝ) ^ k = ∑ z ∈ insert t R, v z * (z : ℝ) ^ k := by
      symm
      refine Finset.sum_subset hins_sub ?_
      intro z _ hznot
      simp only [v, hznot, ↓reduceIte, zero_mul]
    rw [htrunc]
    have hcard_ins : (insert t R).card = d + 1 := by
      rw [Finset.card_insert_of_notMem htnotR, hRcard]
    have h1 : ∑ z ∈ insert t R, v z * (z : ℝ) ^ k =
        ∑ z ∈ insert t R, ∑ x ∈ S,
          w x * ((z : ℝ) ^ k *
            ((∏ y ∈ (insert t R).erase z, ((x : ℝ) - (y : ℝ))) /
              (∏ y ∈ (insert t R).erase z, ((z : ℝ) - (y : ℝ))))) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [v, hz, ↓reduceIte, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hq1 : (Hpm18mContactCapAux.Q R t z x : ℝ) =
          ∏ y ∈ (insert t R).erase z, ((x : ℝ) - (y : ℝ)) := by
        simp [Hpm18mContactCapAux.Q]
      have hq2 : (Hpm18mContactCapAux.Q R t z z : ℝ) =
          ∏ y ∈ (insert t R).erase z, ((z : ℝ) - (y : ℝ)) := by
        simp [Hpm18mContactCapAux.Q]
      rw [hq1, hq2]
      ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum,
      Hpm18mContactCapAux.lagrange_power_identity (insert t R) k (by omega) (x : ℝ)]
  refine ⟨R, hRsub, hRcard, hRsign, v, ⟨hv_nonneg, hv_mom⟩, ?_, hvt, ?_⟩
  · intro x _ hxnot
    simp only [v, hxnot, ↓reduceIte]
  · intro u hu
    have hmom_P : ∑ x ∈ S, u x * (P R x : ℝ) = ∑ x ∈ S, w x * (P R x : ℝ) :=
      Hpm18mContactCapAux.moment_eq_poly_P S R d hRcard u w hu.2
    rw [hvt, ← hmom_P]
    have hrew : (∑ x ∈ S, u x * (P R x : ℝ)) / (P R t : ℝ) =
        ∑ x ∈ S, u x * ((P R x : ℝ) / (P R t : ℝ)) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrew]
    have hterm_nn : ∀ x ∈ S, 0 ≤ u x * ((P R x : ℝ) / (P R t : ℝ)) := by
      intro x hx
      have hmul_nn : 0 ≤ (P R x : ℝ) * (P R t : ℝ) := by exact_mod_cast hRsign x hx
      have hdiv_nn : 0 ≤ (P R x : ℝ) / (P R t : ℝ) := by
        have hsq : 0 < (P R t : ℝ) ^ 2 := sq_pos_of_ne_zero hPt_ne
        have h1 : 0 ≤ ((P R x : ℝ) * (P R t : ℝ)) / (P R t : ℝ) ^ 2 :=
          div_nonneg hmul_nn (le_of_lt hsq)
        have heq : ((P R x : ℝ) * (P R t : ℝ)) / (P R t : ℝ) ^ 2 =
            (P R x : ℝ) / (P R t : ℝ) := by field_simp [hPt_ne]
        linarith
      exact mul_nonneg (hu.1 x hx) hdiv_nn
    have hsingle := Finset.single_le_sum (f := fun x => u x * ((P R x : ℝ) / (P R t : ℝ)))
      hterm_nn htS
    rwa [div_self hPt_ne, mul_one] at hsingle
