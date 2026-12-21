import Mathlib

open Polynomial Finset

namespace OddTailLifts
noncomputable section

def V {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : Polynomial F :=
  ∑ i : Fin n, C (x i) * X ^ (i : ℕ)

def read {F : Type} [Field F] (n : ℕ) (P : Polynomial F) (i : Fin n) : F :=
  P.coeff i

lemma low {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    (V x).coeff i = x i := by
  simp [V, Fin.val_inj]

lemma high {F : Type} [Field F] {n i : ℕ} (x : Fin n → F) (h : n ≤ i) :
    (V x).coeff i = 0 := by
  rw [V, finsetSum_coeff]
  exact sum_eq_zero fun j _ => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

lemma inj {F : Type} [Field F] {n : ℕ} :
    Function.Injective (V : (Fin n → F) → Polynomial F) := by
  intro x y e
  funext i
  rw [← low x i, ← low y i, e]

def M {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : Polynomial F :=
  X ^ n + V x

lemma minj {F : Type} [Field F] {n : ℕ} :
    Function.Injective (M : (Fin n → F) → Polynomial F) :=
  fun _ _ h => inj (add_left_cancel h)

lemma spec {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    (M x).Monic ∧ (M x).natDegree = n := by
  have hl : (M x).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [M, coeff_add, high x hi.le, coeff_X_pow, ite_eq_right hi.ne', add_zero]
  have ht : (M x).coeff n = 1 := by
    rw [M, coeff_add, high x le_rfl, coeff_X_pow, ite_eq_left rfl, add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hl ht,
    natDegree_eq_of_le_of_coeff_ne_zero hl (ht.symm ▸ one_ne_zero)⟩

lemma recover {F : Type} [Field F] {n : ℕ} {P : Polynomial F} (hp : P.Monic)
    (hn : P.natDegree = n) : M (read n P) = P := by
  ext i
  rw [M, coeff_add, coeff_X_pow]
  rcases lt_trichotomy i n with h | rfl | h
  · rw [ite_eq_right h.ne, zero_add]
    exact low _ ⟨i, h⟩
  · rw [ite_eq_left rfl, high _ le_rfl, add_zero, ← hn, hp.coeff_natDegree]
  · rw [ite_eq_right h.ne', high _ h.le, zero_add, coeff_eq_zero_of_natDegree_lt (by omega)]

lemma lo {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (hn : 0 < n) :
    (V x).natDegree < n := by
  by_cases he : V x = 0
  · simpa [he]
  exact (natDegree_lt_iff_degree_lt he).mpr ((degree_lt_iff_coeff_zero _ _).mpr fun _ => high _)

lemma recV {F : Type} [Field F] {n : ℕ} {P : Polynomial F} (h : P.natDegree < n) :
    V (read n P) = P := by
  ext i
  by_cases hi : i < n
  · exact low _ ⟨i, hi⟩
  rw [high _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma count {F : Type} [Field F] [Fintype F] {n m : ℕ} {g : Polynomial F}
    (hm : 1 ≤ m) (hn : m ≤ n) (hg : g.Monic) (hd : g.natDegree = m)
    (P : Polynomial F → Prop) [DecidablePred P]
    (hp : ∀ a b, P (a + g * b) ↔ P a) :
    ((univ : Finset (Fin n → F)).filter fun x => P (M x)).card =
      ((univ : Finset (Fin m → F)).filter fun x => P (V x)).card * Fintype.card F ^ (n - m) := by
  classical
  let D := (Fin m → F) × (Fin (n - m) → F)
  let H := fun u : D => V u.1 + g * M u.2
  let f := fun u : D => read n (H u)
  have he (u : D) : M (f u) = H u := by
    have hs := hg.mul (spec u.2).1
    have ht : (g * M u.2).natDegree = n := by
      rw [hg.natDegree_mul (spec u.2).1, hd, (spec _).2]
      omega
    have hr := degree_lt_degree (show (V u.1).natDegree < (g * M u.2).natDegree by
      rw [ht]
      exact (lo _ hm).trans_le hn)
    exact recover (hs.add_of_right hr) ((natDegree_add_eq_right_of_degree_lt hr).trans ht)
  have hdiv (u : D) : H u /ₘ g = M u.2 ∧ H u %ₘ g = V u.1 :=
    div_modByMonic_unique _ _ hg ⟨rfl, degree_lt_degree (by rw [hd]; exact lo _ hm)⟩
  have hi : Function.Injective f := by
    intro u v e
    have eq : H u = H v := by rw [← he, ← he, e]
    apply Prod.ext
    · exact inj (by rw [← (hdiv u).2, ← (hdiv v).2, eq])
    exact minj (by rw [← (hdiv u).1, ← (hdiv v).1, eq])
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, by simp [D, ← pow_add, Nat.add_sub_of_le hn]⟩
  let E := Equiv.ofBijective f hb
  rw [card_filter, ← E.sum_comp, card_filter]
  change (∑ u : (Fin m → F) × (Fin (n - m) → F), if P (M (f u)) then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [he, H, hp, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    ← sum_mul, mul_comm (Fintype.card F ^ (n - m))]

lemma natDegree_pos_of_irreducible {F : Type} [Field F] {P : Polynomial F}
    (hP : Irreducible P) : 0 < P.natDegree := by
  by_contra h0
  have hdeg : P.natDegree = 0 := by omega
  have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hc0 : P.coeff 0 ≠ 0 := fun hc => hP.ne_zero (by rw [hC, hc, C_0])
  exact hP.not_isUnit (hC ▸ isUnit_C.mpr hc0.isUnit)

lemma card_le_natDegree_prod {F : Type} [Field F] :
    ∀ s : Multiset (Polynomial F), (∀ P ∈ s, Irreducible P) → s.card ≤ s.prod.natDegree := by
  intro s hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons P t ih =>
    have hP : Irreducible P := hs P (Multiset.mem_cons_self P t)
    have ht : ∀ Q ∈ t, Irreducible Q := fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)
    have ht_ne : t.prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 => (ht 0 h0).ne_zero rfl
    have hdeg : (P * t.prod).natDegree = P.natDegree + t.prod.natDegree :=
      natDegree_mul hP.ne_zero ht_ne
    have hPpos : 0 < P.natDegree := natDegree_pos_of_irreducible hP
    rw [Multiset.card_cons, Multiset.prod_cons, hdeg]
    have iht := ih ht
    omega

open Classical in
lemma square_congruence_card_le {F : Type} [Field F] [Fintype F] {m : ℕ}
    {g B a : Polynomial F} (hm : 1 ≤ m) (hg : g.Monic) (hgs : Squarefree g)
    (hd : g.natDegree = m) (hBg : IsCoprime B g) :
    ((Finset.univ : Finset (Fin m → F)).filter (fun x => g ∣ (V x) ^ 2 * B - a)).card ≤ 2 ^ m := by
  let s := UniqueFactorizationMonoid.normalizedFactors g
  have hnodup : s.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg.ne_zero).mp hgs
  let Fg : Finset (Polynomial F) := s.toFinset
  have hFg_irr : ∀ P ∈ Fg, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have hFg_dvd : ∀ P ∈ Fg, P ∣ g := fun P hP =>
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
  have hprod_assoc : Associated s.prod g :=
    UniqueFactorizationMonoid.prod_normalizedFactors hg.ne_zero
  have hval : Fg.val = s := Multiset.dedup_eq_self.mpr hnodup
  have hprod_eq : ∏ P ∈ Fg, P = s.prod := by
    rw [Finset.prod_eq_multiset_prod, hval, Multiset.map_id']
  have hFg_card : Fg.card ≤ m := by
    have h1 : Fg.card = s.card := Multiset.toFinset_card_of_nodup hnodup
    have h2 : s.card ≤ s.prod.natDegree := card_le_natDegree_prod s fun P hP =>
      UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
    have h3 : s.prod.natDegree ≤ g.natDegree := natDegree_le_of_dvd hprod_assoc.dvd hg.ne_zero
    omega
  have hg_dvd_of_all : ∀ H : Polynomial F, (∀ P ∈ Fg, P ∣ H) → g ∣ H := by
    intro H hH
    have hpair : (Fg : Set (Polynomial F)).Pairwise (Function.onFun IsCoprime id) := by
      intro P hP Q hQ hne
      have hPirr := hFg_irr P hP
      have hQirr := hFg_irr Q hQ
      change IsCoprime P Q
      rw [hPirr.coprime_iff_not_dvd]
      intro hPQ
      apply hne
      rcases hPQ with ⟨u, hu⟩
      have hu_unit : IsUnit u := by
        rcases hQirr.isUnit_or_isUnit hu with hPu | hUu
        · exact absurd hPu hPirr.not_isUnit
        · exact hUu
      have hassoc : Associated P Q := ⟨hu_unit.unit, by rw [hu, IsUnit.unit_spec]⟩
      have hnP : normalize P = P :=
        UniqueFactorizationMonoid.normalize_normalized_factor P (Multiset.mem_toFinset.mp hP)
      have hnQ : normalize Q = Q :=
        UniqueFactorizationMonoid.normalize_normalized_factor Q (Multiset.mem_toFinset.mp hQ)
      rw [← hnP, ← hnQ]
      exact normalize_eq_normalize_iff_associated.mpr hassoc
    have hprod_dvd : (∏ P ∈ Fg, P) ∣ H := Finset.prod_dvd_of_coprime hpair hH
    rw [hprod_eq] at hprod_dvd
    exact hprod_assoc.symm.dvd.trans hprod_dvd
  have hmax (P : Fg) : (Ideal.span {P.1}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (hFg_irr P.1 P.2)
  let _fieldP (P : Fg) : Field (Polynomial F ⧸ Ideal.span {P.1}) :=
    Ideal.Quotient.field (Ideal.span {P.1})
  let π (P : Fg) : Polynomial F →+* (Polynomial F ⧸ Ideal.span {P.1}) :=
    Ideal.Quotient.mk (Ideal.span {P.1})
  let QP (P : Fg) : Polynomial (Polynomial F ⧸ Ideal.span {P.1}) :=
    C (π P B) * X ^ 2 - C (π P a)
  have hπB (P : Fg) : π P B ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    exact (hFg_irr P.1 P.2).not_isUnit (hBg.isUnit_of_dvd' h0 (hFg_dvd P.1 P.2))
  have hQP_ne (P : Fg) : QP P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial (Polynomial F ⧸ Ideal.span {P.1}) => f.coeff 2) h0
    simp only [QP, coeff_sub, coeff_C_mul_X_pow, ↓reduceIte, coeff_C, OfNat.ofNat_ne_zero,
      sub_zero, coeff_zero] at hc
    exact hπB P hc
  have hQP_deg (P : Fg) : (QP P).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_C_mul_X_pow_le _ 2
    · simp
  have hQP_roots (P : Fg) : (QP P).roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hQP_deg P))
  let S := (Finset.univ : Finset (Fin m → F)).filter (fun x => g ∣ (V x) ^ 2 * B - a)
  let T := Π P : Fg, {r : Polynomial F ⧸ Ideal.span {P.1} // r ∈ (QP P).roots.toFinset}
  let Φ : S → T := fun x P =>
    ⟨π P (V x.1), by
      rw [Multiset.mem_toFinset, mem_roots (hQP_ne P), IsRoot.def]
      have hx := (mem_filter.mp x.2).2
      have hPx : P.1 ∣ (V x.1) ^ 2 * B - a := (hFg_dvd P.1 P.2).trans hx
      have h0 : π P ((V x.1) ^ 2 * B - a) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hPx)
      simp only [QP, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      rw [map_sub, map_mul, map_pow] at h0
      linear_combination h0⟩
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have hdiff : ∀ P ∈ Fg, P ∣ V x.1 - V y.1 := by
      intro P hP
      have hPe : (Φ x ⟨P, hP⟩).1 = (Φ y ⟨P, hP⟩).1 := congrArg Subtype.val (congrFun hxy ⟨P, hP⟩)
      change π ⟨P, hP⟩ (V x.1) = π ⟨P, hP⟩ (V y.1) at hPe
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hPe
      exact hPe
    have hg_div : g ∣ V x.1 - V y.1 := hg_dvd_of_all _ hdiff
    have hV0 : V x.1 - V y.1 = 0 := by
      by_contra hne
      have hdeg1 : g.natDegree ≤ (V x.1 - V y.1).natDegree := natDegree_le_of_dvd hg_div hne
      have hdeg2 : (V x.1 - V y.1).natDegree < m :=
        (natDegree_sub_le _ _).trans_lt (max_lt (lo x.1 hm) (lo y.1 hm))
      omega
    exact Subtype.ext (inj (sub_eq_zero.mp hV0))
  have hcard_le : S.card ≤ Fintype.card T := by
    rw [← Fintype.card_coe S]
    exact Fintype.card_le_of_injective Φ hΦ_inj
  have hT_card : Fintype.card T ≤ 2 ^ m := by
    rw [Fintype.card_pi]
    calc
      ∏ P : Fg, Fintype.card {r : Polynomial F ⧸ Ideal.span {P.1} // r ∈ (QP P).roots.toFinset} =
          ∏ P : Fg, (QP P).roots.toFinset.card := by
        refine Finset.prod_congr rfl fun P _ => Fintype.card_coe _
      _ ≤ ∏ _P : Fg, 2 := Finset.prod_le_prod fun P _ => hQP_roots P
      _ = 2 ^ Fg.card := by simp
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hFg_card
  exact hcard_le.trans hT_card

end
end OddTailLifts

theorem Conjectures.TwinPrimes.OddmarkSquareTailLifts : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let W := fun (g a Y : Polynomial F) =>
        (if g ∣ Y-a then (1 : ℝ) else 0) -
        (if IsCoprime Y g then (1 : ℝ) else 0) /
          (((Finset.univ : Finset (Fin g.natDegree → F)).filter
             (fun x => IsCoprime (mkV _ x) g)).card : ℝ)
      let layer := fun (N k : ℕ) (g a : Polynomial F) =>
        ∑ r : Fin k → F, ∑ b : Fin (N-2*k) → F,
          (mu (mkM _ b) : ℝ) * W g a ((mkM _ r)^2 * mkM _ b)
      ∀ (N m : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        ∀ k : ℕ, m ≤ k → 2*k ≤ N → N < m+2*k →
          |layer N k g a| ≤ 2 * (2:ℝ)^m * q^(N-m-k)) := by
  classical
  intro F _ _ _hodd q mkV mkM mu W layer N m g a hm _hmN hgm hgs hgdeg ha k hmk h2kN _hNlt
  have hmkV : ∀ j : ℕ, mkV j = OddTailLifts.V := fun _ => rfl
  have hmkM : ∀ j : ℕ, mkM j = OddTailLifts.M := fun _ => rfl
  let N' := N - 2 * k
  let phi : ℝ := ((Finset.univ : Finset (Fin g.natDegree → F)).filter
    (fun x => IsCoprime (mkV g.natDegree x) g)).card
  have hphi_pos : 0 < phi := by
    dsimp only [phi]
    rw [hmkV]
    have hp : (1 : Polynomial F).natDegree < g.natDegree := by
      rw [natDegree_one]
      omega
    apply Nat.cast_pos.mpr
    refine Finset.card_pos.mpr ⟨OddTailLifts.read g.natDegree 1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [OddTailLifts.recV hp]
    exact isCoprime_one_left
  have lift (y : Polynomial F) (hy : g ∣ y - a) : IsCoprime y g := by
    obtain ⟨c, hc⟩ := hy
    rw [sub_eq_iff_eq_add'.mp hc]
    exact ha.add_mul_left_left _
  have hfiber : ∀ b : Fin N' → F,
      |∑ r : Fin k → F, W g a ((mkM k r) ^ 2 * mkM N' b)| ≤
        2 * (2 : ℝ) ^ m * q ^ (k - m) := by
    intro b
    let B := mkM N' b
    by_cases hBg : IsCoprime B g
    · have hcop_iff : ∀ R : Polynomial F, IsCoprime (R ^ 2 * B) g ↔ IsCoprime R g := by
        intro R
        rw [IsCoprime.mul_left_iff, and_iff_left hBg, IsCoprime.pow_left_iff (by norm_num)]
      have hres_inv : ∀ x y : Polynomial F,
          (g ∣ (x + g * y) ^ 2 * B - a) ↔ (g ∣ x ^ 2 * B - a) := by
        intro x y
        have hdiff : (x + g * y) ^ 2 * B - a = (x ^ 2 * B - a) + g * (2 * x * y * B + g * y ^ 2 * B) := by
          ring
        rw [hdiff]
        exact ⟨fun h => (dvd_add_left (dvd_mul_right g _)).mp h,
          fun h => dvd_add h (dvd_mul_right g _)⟩
      have hcop_inv : ∀ x y : Polynomial F,
          IsCoprime (x + g * y) g ↔ IsCoprime x g := by
        intro x y
        constructor
        · intro h
          simpa using h.add_mul_left_left (-y)
        · exact fun h => h.add_mul_left_left y
      have hsum_split : (∑ r : Fin k → F, W g a ((mkM k r) ^ 2 * B)) =
          ((Finset.univ : Finset (Fin k → F)).filter
            (fun r => g ∣ (mkM k r) ^ 2 * B - a)).card -
          (((Finset.univ : Finset (Fin k → F)).filter
            (fun r => IsCoprime (mkM k r) g)).card : ℝ) / phi := by
        have h1 : ∀ r : Fin k → F, W g a ((mkM k r) ^ 2 * B) =
            (if g ∣ (mkM k r) ^ 2 * B - a then (1 : ℝ) else 0) -
            (if IsCoprime (mkM k r) g then (1 : ℝ) else 0) / phi := by
          intro r
          simp only [W, hcop_iff, phi]
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        simp only [Finset.sum_boole]
      have hcnt1 := OddTailLifts.count (n := k) (m := m) (by omega) hmk hgm hgdeg
        (fun R => g ∣ R ^ 2 * B - a) hres_inv
      have hcnt2 := OddTailLifts.count (n := k) (m := m) (by omega) hmk hgm hgdeg
        (fun R => IsCoprime R g) hcop_inv
      have hcnt1R : (((Finset.univ : Finset (Fin k → F)).filter
            (fun r => g ∣ (mkM k r) ^ 2 * B - a)).card : ℝ) =
          (((Finset.univ : Finset (Fin m → F)).filter
            (fun x => g ∣ (mkV m x) ^ 2 * B - a)).card : ℝ) * q ^ (k - m) := by
        rw [hmkM, hmkV]
        have := congrArg (Nat.cast : ℕ → ℝ) hcnt1
        simpa only [Nat.cast_mul, Nat.cast_pow, q] using this
      have hcnt2R : (((Finset.univ : Finset (Fin k → F)).filter
            (fun r => IsCoprime (mkM k r) g)).card : ℝ) = phi * q ^ (k - m) := by
        rw [hmkM]
        have hphi_eq : phi = ((Finset.univ : Finset (Fin m → F)).filter
            (fun x => IsCoprime (OddTailLifts.V x) g)).card := by
          dsimp only [phi]
          rw [hmkV, hgdeg]
        rw [hphi_eq]
        have := congrArg (Nat.cast : ℕ → ℝ) hcnt2
        simpa only [Nat.cast_mul, Nat.cast_pow, q] using this
      rw [hsum_split, hcnt1R, hcnt2R, mul_div_cancel_left₀ _ hphi_pos.ne']
      let c_res : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
        (fun x => g ∣ (mkV m x) ^ 2 * B - a)).card
      have hc_nonneg : 0 ≤ c_res := Nat.cast_nonneg _
      have hc_le : c_res ≤ (2 : ℝ) ^ m := by
        dsimp only [c_res]
        rw [hmkV]
        have hle := OddTailLifts.square_congruence_card_le (a := a) (by omega) hgm hgs hgdeg hBg
        exact_mod_cast hle
      have hq_nonneg : 0 ≤ q ^ (k - m) := by positivity
      calc
        |c_res * q ^ (k - m) - q ^ (k - m)| = |(c_res - 1) * q ^ (k - m)| := by ring_nf
        _ = |c_res - 1| * q ^ (k - m) := by rw [abs_mul, abs_of_nonneg hq_nonneg]
        _ ≤ (2 * (2 : ℝ) ^ m) * q ^ (k - m) := by
          refine mul_le_mul_of_nonneg_right ?_ hq_nonneg
          have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          rw [abs_le]
          constructor <;> linarith
        _ = 2 * (2 : ℝ) ^ m * q ^ (k - m) := by ring
    · have hW0 : ∀ r : Fin k → F, W g a ((mkM k r) ^ 2 * B) = 0 := by
        intro r
        have hs : ¬ IsCoprime ((mkM k r) ^ 2 * B) g := fun hh => hBg hh.of_mul_left_right
        have hd : ¬ g ∣ (mkM k r) ^ 2 * B - a := mt (lift _) hs
        simp [W, hd, hs]
      rw [Finset.sum_eq_zero fun r _ => hW0 r, abs_zero]
      have hq0 : 0 ≤ q := by positivity
      positivity
  have hmu : ∀ f : Polynomial F, |(mu f : ℝ)| ≤ 1 := by
    intro f
    dsimp only [mu, UniqueFactorizationMonoid.moebius]
    by_cases hsf : Squarefree f
    · simp [hsf]
    · simp [hsf]
  have hlayer_swap : layer N k g a =
      ∑ b : Fin N' → F, (mu (mkM N' b) : ℝ) * ∑ r : Fin k → F, W g a ((mkM k r) ^ 2 * mkM N' b) := by
    dsimp only [layer]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hlayer_swap]
  have hq0 : 0 ≤ q := by positivity
  calc
    |∑ b : Fin N' → F, (mu (mkM N' b) : ℝ) *
        ∑ r : Fin k → F, W g a ((mkM k r) ^ 2 * mkM N' b)|
      ≤ ∑ b : Fin N' → F, |(mu (mkM N' b) : ℝ) *
          ∑ r : Fin k → F, W g a ((mkM k r) ^ 2 * mkM N' b)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : Fin N' → F, |(mu (mkM N' b) : ℝ)| *
          |∑ r : Fin k → F, W g a ((mkM k r) ^ 2 * mkM N' b)| := by
        refine Finset.sum_congr rfl fun b _ => abs_mul _ _
    _ ≤ ∑ _b : Fin N' → F, 1 * (2 * (2 : ℝ) ^ m * q ^ (k - m)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul (hmu _) (hfiber b) (abs_nonneg _) zero_le_one
    _ = q ^ N' * (2 * (2 : ℝ) ^ m * q ^ (k - m)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          one_mul, Nat.cast_pow]
    _ = 2 * (2 : ℝ) ^ m * (q ^ N' * q ^ (k - m)) := by ring
    _ = 2 * (2 : ℝ) ^ m * q ^ (N - m - k) := by
        rw [← pow_add]
        congr 2
        dsimp only [N']
        omega
