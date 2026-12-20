import Mathlib

private lemma sum_zmod_pow_eq_zero {p e : ℕ} [Fact p.Prime] (he : e < p - 1) :
    (∑ a : ZMod p, a ^ e) = 0 := by
  have hp : p.Prime := Fact.out
  by_cases h0 : e = 0
  · subst h0
    simp
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hge_ne : (g : ZMod p) ^ e ≠ 1 := by
      intro heq
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg]
        simp [Nat.totient_prime hp]
      have hunit : g ^ e = 1 := Units.ext (by simpa using heq)
      have hdvd : p - 1 ∣ e := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hunit
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
      omega
    have hmul : (g : ZMod p) ^ e * (∑ a : ZMod p, a ^ e) = ∑ a : ZMod p, a ^ e := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g)) _ _ ?_
      intro a
      simp [mul_pow]
    have hsub : ((g : ZMod p) ^ e - 1) * (∑ a : ZMod p, a ^ e) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hge_ne)

private lemma sum_monomial_eq_zero {p m : ℕ} [Fact p.Prime]
    (s : Fin m →₀ ℕ) (hdeg : s.sum (fun _ e => e) < m * (p - 1)) :
    (∑ x : Fin m → ZMod p, MvPolynomial.eval x (MvPolynomial.monomial s (1 : ZMod p))) = 0 := by
  have hex : ∃ i : Fin m, s i < p - 1 := by
    by_contra hall
    push Not at hall
    have hle : m * (p - 1) ≤ ∑ i : Fin m, s i := by
      calc m * (p - 1) = ∑ _i : Fin m, (p - 1) := by simp
        _ ≤ ∑ i : Fin m, s i := Finset.sum_le_sum (fun i _ => hall i)
    have heq : s.sum (fun _ e => e) = ∑ i : Fin m, s i := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hfact :
      (∑ x : Fin m → ZMod p, MvPolynomial.eval x (MvPolynomial.monomial s (1 : ZMod p))) =
      ∏ i : Fin m, ∑ a : ZMod p, a ^ s i := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hfact]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (sum_zmod_pow_eq_zero hi₀)

private lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a t)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma totalDegree_prod_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma chevalley_warning_zero {p m r : ℕ} [Fact p.Prime]
    (f : Fin r → MvPolynomial (Fin m) (ZMod p))
    (hdeg : (∑ j : Fin r, (f j).totalDegree) < m) :
    (∑ x : Fin m → ZMod p, ∏ j : Fin r, (1 - (MvPolynomial.eval x (f j)) ^ (p - 1))) = 0 := by
  let Q : MvPolynomial (Fin m) (ZMod p) := ∏ j : Fin r, (1 - (f j) ^ (p - 1))
  have hQdeg : Q.totalDegree < m * (p - 1) := by
    have hp_pos : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
    have h1 : Q.totalDegree ≤ ∑ j : Fin r, (1 - (f j) ^ (p - 1)).totalDegree :=
      totalDegree_prod_le _ _
    have h2 : ∑ j : Fin r, (1 - (f j) ^ (p - 1)).totalDegree ≤
        ∑ j : Fin r, (p - 1) * (f j).totalDegree := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc (1 - (f j) ^ (p - 1)).totalDegree
          ≤ max (1 : MvPolynomial (Fin m) (ZMod p)).totalDegree ((f j) ^ (p - 1)).totalDegree :=
            MvPolynomial.totalDegree_sub _ _
        _ = ((f j) ^ (p - 1)).totalDegree := by simp
        _ ≤ (p - 1) * (f j).totalDegree := MvPolynomial.totalDegree_pow _ _
    have h3 : ∑ j : Fin r, (p - 1) * (f j).totalDegree =
        (p - 1) * ∑ j : Fin r, (f j).totalDegree := by rw [← Finset.mul_sum]
    have h4 : (p - 1) * ∑ j : Fin r, (f j).totalDegree < (p - 1) * m :=
      Nat.mul_lt_mul_of_pos_left hdeg hp_pos
    rw [mul_comm] at h4 ⊢
    exact lt_of_le_of_lt (h1.trans (h2.trans (le_of_eq h3))) (by rwa [mul_comm] at h4)
  have heval : ∀ x : Fin m → ZMod p,
      (∏ j : Fin r, (1 - (MvPolynomial.eval x (f j)) ^ (p - 1))) = MvPolynomial.eval x Q := by
    intro x
    simp [Q, map_prod, map_sub, map_pow]
  simp_rw [heval]
  have hdecomp : Q = ∑ s ∈ Q.support, MvPolynomial.monomial s (Q.coeff s) :=
    MvPolynomial.as_sum Q
  rw [hdecomp]
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hsdeg : s.sum (fun _ e => e) < m * (p - 1) := by
    have hle : s.sum (fun _ e => e) ≤ Q.totalDegree := by
      unfold MvPolynomial.totalDegree
      exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
    omega
  have hscale :
      (∑ x : Fin m → ZMod p, MvPolynomial.eval x (MvPolynomial.monomial s (Q.coeff s))) =
      Q.coeff s * ∑ x : Fin m → ZMod p, MvPolynomial.eval x (MvPolynomial.monomial s (1 : ZMod p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [MvPolynomial.eval_monomial]
  rw [hscale, sum_monomial_eq_zero s hsdeg, mul_zero]

private lemma exists_nonsquare_zmod {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∃ u : ZMod p, ¬ IsSquare u := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (fun a : ZMod p => a * a) := by
    intro u
    obtain ⟨a, ha⟩ := hall u
    exact ⟨a, ha.symm⟩
  have hinj : Function.Injective (fun a : ZMod p => a * a) :=
    Finite.injective_iff_surjective.mpr hsurj
  have h1 : (1 : ZMod p) * 1 = (-1 : ZMod p) * (-1) := by ring
  have heq : (1 : ZMod p) = -1 := hinj h1
  have h2 : (2 : ZMod p) = 0 := by linear_combination heq
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

theorem Conjectures.Goldbach.Hpz71aChecks : (by
  classical
  exact
    ∀ (p r : ℕ), Nat.Prime p → 2 < p →
      let b := 2*r*(p-1)
      (∀ (k : ℕ) (v : Fin k → Fin k → Fin r → ZMod p),
        ∃ S : Finset (Fin k), k ≤ S.card + b ∧ ∀ j, (∑ i ∈ S, ∑ h ∈ S, v i h j) = 0) ∧
      ∃ v : Fin b → Fin b → Fin r → ZMod p, ∀ S : Finset (Fin b),
        (∀ j, (∑ i ∈ S, ∑ h ∈ S, v i h j) = 0) → S = ∅) := by
  classical
  intro p r hp hp2 b
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro k v
    let valid : Finset (Fin k) → Prop := fun S => ∀ j : Fin r, (∑ i ∈ S, ∑ h ∈ S, v i h j) = 0
    let V := (Finset.univ : Finset (Finset (Fin k))).filter valid
    have hVne : V.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by simp⟩⟩
    obtain ⟨S, hSV, hSmax⟩ := Finset.exists_max_image V Finset.card hVne
    have hSval : valid S := (Finset.mem_filter.mp hSV).2
    refine ⟨S, ?_, hSval⟩
    by_contra hlt
    push Not at hlt
    let T : Finset (Fin k) := Finset.univ \ S
    have hTcard : T.card = k - S.card := by
      simp [T, Finset.card_sdiff]
    let m : ℕ := T.card
    have hm_gt : b < m := by omega
    let eT : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let f : Fin r → MvPolynomial (Fin m) (ZMod p) := fun j =>
      (∑ i ∈ S, ∑ h : Fin m,
        MvPolynomial.C (v i (eT h).1 j + v (eT h).1 i j) * (MvPolynomial.X h) ^ (p - 1)) +
      (∑ i : Fin m, ∑ h : Fin m,
        MvPolynomial.C (v (eT i).1 (eT h).1 j) * (MvPolynomial.X i) ^ (p - 1) * (MvPolynomial.X h) ^ (p - 1))
    have hdeg_le : ∀ j : Fin r, (f j).totalDegree ≤ 2 * (p - 1) := by
      intro j
      dsimp only [f]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine totalDegree_sum_le _ _ _ fun i _ => ?_
        refine totalDegree_sum_le _ _ _ fun h _ => ?_
        calc (MvPolynomial.C (v i (eT h).1 j + v (eT h).1 i j) * (MvPolynomial.X h) ^ (p - 1)).totalDegree
            ≤ (MvPolynomial.C _).totalDegree + ((MvPolynomial.X h) ^ (p - 1)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + (p - 1) * (MvPolynomial.X (R := ZMod p) h).totalDegree := by
              gcongr
              · rw [MvPolynomial.totalDegree_C]
              · exact MvPolynomial.totalDegree_pow _ _
          _ ≤ 2 * (p - 1) := by
              rw [MvPolynomial.totalDegree_X]
              omega
      · refine totalDegree_sum_le _ _ _ fun i _ => ?_
        refine totalDegree_sum_le _ _ _ fun h _ => ?_
        calc (MvPolynomial.C (v (eT i).1 (eT h).1 j) * (MvPolynomial.X i) ^ (p - 1) * (MvPolynomial.X h) ^ (p - 1)).totalDegree
            ≤ (MvPolynomial.C (v (eT i).1 (eT h).1 j) * (MvPolynomial.X i) ^ (p - 1)).totalDegree +
                ((MvPolynomial.X h) ^ (p - 1)).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ ((MvPolynomial.C _).totalDegree + ((MvPolynomial.X i) ^ (p - 1)).totalDegree) +
                ((MvPolynomial.X h) ^ (p - 1)).totalDegree := by
              gcongr; exact MvPolynomial.totalDegree_mul _ _
          _ ≤ (0 + (p - 1) * (MvPolynomial.X (R := ZMod p) i).totalDegree) +
                (p - 1) * (MvPolynomial.X (R := ZMod p) h).totalDegree := by
              gcongr
              · rw [MvPolynomial.totalDegree_C]
              · exact MvPolynomial.totalDegree_pow _ _
              · exact MvPolynomial.totalDegree_pow _ _
          _ ≤ 2 * (p - 1) := by
              rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
              omega
    have hsum_deg_lt : (∑ j : Fin r, (f j).totalDegree) < m := by
      have hle : (∑ j : Fin r, (f j).totalDegree) ≤ b := by
        calc (∑ j : Fin r, (f j).totalDegree)
            ≤ ∑ _j : Fin r, (2 * (p - 1)) := Finset.sum_le_sum (fun j _ => hdeg_le j)
          _ = b := by simp [b]; ring
      omega
    have hcw := chevalley_warning_zero f hsum_deg_lt
    let zeros := (Finset.univ : Finset (Fin m → ZMod p)).filter
      (fun x => ∀ j : Fin r, MvPolynomial.eval x (f j) = 0)
    have hsum_zeros : (zeros.card : ZMod p) = 0 := by
      rw [← hcw]
      have hterm : ∀ x : Fin m → ZMod p,
          (∏ j : Fin r, (1 - (MvPolynomial.eval x (f j)) ^ (p - 1))) =
          if ∀ j : Fin r, MvPolynomial.eval x (f j) = 0 then (1 : ZMod p) else 0 := by
        intro x
        by_cases hall : ∀ j : Fin r, MvPolynomial.eval x (f j) = 0
        · simp [hall, zero_pow (by omega : p - 1 ≠ 0)]
        · push Not at hall
          obtain ⟨j, hj⟩ := hall
          simp only [show ¬ ∀ j : Fin r, MvPolynomial.eval x (f j) = 0 by
            intro h; exact hj (h j), ↓reduceIte]
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [ZMod.pow_card_sub_one_eq_one hj, sub_self]
      simp_rw [hterm]
      simp [zeros]
    have h0_mem : (0 : Fin m → ZMod p) ∈ zeros := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      simp [f, zero_pow (by omega : p - 1 ≠ 0)]
    have hcard_ge : 1 ≤ zeros.card := Finset.one_le_card.mpr ⟨0, h0_mem⟩
    have hcard_ne_one : zeros.card ≠ 1 := by
      intro h1
      rw [h1] at hsum_zeros
      simp at hsum_zeros
    have hcard_gt_one : 1 < zeros.card := by omega
    obtain ⟨x, hx_mem, hx_ne⟩ := Finset.exists_mem_ne hcard_gt_one (0 : Fin m → ZMod p)
    have hx_zero : ∀ j : Fin r, MvPolynomial.eval x (f j) = 0 := (Finset.mem_filter.mp hx_mem).2
    let A : Finset (Fin k) := ((Finset.univ : Finset (Fin m)).filter (fun h => x h ≠ 0)).image
      (fun h => (eT h).1)
    have hAT : A ⊆ T := by
      intro a ha
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp ha
      exact (eT h).2
    have hdisj : Disjoint S A := by
      rw [Finset.disjoint_left]
      intro a haS haA
      exact (Finset.mem_sdiff.mp (hAT haA)).2 haS
    have hAne : A.Nonempty := by
      have : ∃ h : Fin m, x h ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx_ne (funext hall)
      obtain ⟨h, hh⟩ := this
      exact ⟨(eT h).1, Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩⟩
    let U := S ∪ A
    have hUval : valid U := by
      intro j
      have hSA_eq : ∀ g : Fin k → ZMod p, (∑ a ∈ A, g a) =
          ∑ h : Fin m, x h ^ (p - 1) * g (eT h).1 := by
        intro g
        dsimp only [A]
        rw [Finset.sum_image (fun h1 _ h2 _ heq => eT.injective (Subtype.ext heq))]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (fun h => x h ≠ 0)]
        have hpart1 : ∑ h ∈ Finset.univ.filter (fun h => x h ≠ 0), x h ^ (p - 1) * g (eT h).1 =
            ∑ h ∈ Finset.univ.filter (fun h => x h ≠ 0), g (eT h).1 := by
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [ZMod.pow_card_sub_one_eq_one (Finset.mem_filter.mp hh).2, one_mul]
        have hpart2 : ∑ h ∈ Finset.univ.filter (fun h => ¬ x h ≠ 0), x h ^ (p - 1) * g (eT h).1 = 0 := by
          refine Finset.sum_eq_zero fun h hh => ?_
          have hz : x h = 0 := not_not.mp (Finset.mem_filter.mp hh).2
          simp [hz, zero_pow (by omega : p - 1 ≠ 0)]
        rw [hpart1, hpart2, add_zero]
      have hsplit : ∑ i ∈ U, ∑ h ∈ U, v i h j =
          (∑ i ∈ S, ∑ h ∈ S, v i h j) +
          (∑ i ∈ S, ∑ h ∈ A, (v i h j + v h i j)) +
          (∑ i ∈ A, ∑ h ∈ A, v i h j) := by
        dsimp only [U]
        rw [Finset.sum_union hdisj]
        simp_rw [Finset.sum_union hdisj]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hswap : ∑ i ∈ A, ∑ h ∈ S, v i h j = ∑ i ∈ S, ∑ h ∈ A, v h i j := Finset.sum_comm
        rw [hswap]
        simp_rw [Finset.sum_add_distrib]
        ring
      rw [hsplit, hSval j, zero_add]
      have hterm1 : ∑ i ∈ S, ∑ h ∈ A, (v i h j + v h i j) =
          ∑ i ∈ S, ∑ h : Fin m, (v i (eT h).1 j + v (eT h).1 i j) * x h ^ (p - 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hSA_eq]
        refine Finset.sum_congr rfl fun h _ => by ring
      have hterm2 : ∑ i ∈ A, ∑ h ∈ A, v i h j =
          ∑ i : Fin m, ∑ h : Fin m, v (eT i).1 (eT h).1 j * x i ^ (p - 1) * x h ^ (p - 1) := by
        rw [hSA_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hSA_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      rw [hterm1, hterm2]
      have heval_fj := hx_zero j
      simpa [f, map_add, map_sum, map_mul, map_pow] using heval_fj
    have hUmem : U ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUval⟩
    have hle_card : U.card ≤ S.card := hSmax U hUmem
    have hUcard : U.card = S.card + A.card := Finset.card_union_of_disjoint hdisj
    have hApos : 0 < A.card := Finset.card_pos.mpr hAne
    omega
  · obtain ⟨u, hu⟩ := exists_nonsquare_zmod hp2
    have hb_card : Fintype.card (Fin r × Fin 2 × Fin (p - 1)) = b := by
      simp [b]; ring
    let e : Fin b ≃ Fin r × Fin 2 × Fin (p - 1) := (Fintype.equivFinOfCardEq hb_card).symm
    let v : Fin b → Fin b → Fin r → ZMod p := fun i h j =>
      if (e i).1 = j ∧ (e h).1 = j then
        if (e i).2.1 = 0 ∧ (e h).2.1 = 0 then 1
        else if (e i).2.1 = 1 ∧ (e h).2.1 = 1 then -u
        else 0
      else 0
    refine ⟨v, fun S hS => ?_⟩
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hiS
    let j := (e i).1
    let a : ℕ := (S.filter (fun x => (e x).1 = j ∧ (e x).2.1 = 0)).card
    let c : ℕ := (S.filter (fun x => (e x).1 = j ∧ (e x).2.1 = 1)).card
    have hcheck : (∑ x ∈ S, ∑ y ∈ S, v x y j) = (a : ZMod p) ^ 2 - u * (c : ZMod p) ^ 2 := by
      let A0 := S.filter (fun x => (e x).1 = j ∧ (e x).2.1 = 0)
      let A1 := S.filter (fun x => (e x).1 = j ∧ (e x).2.1 = 1)
      have hsum_v : ∑ x ∈ S, ∑ y ∈ S, v x y j =
          (∑ x ∈ A0, ∑ y ∈ A0, (1 : ZMod p)) + (∑ x ∈ A1, ∑ y ∈ A1, (-u : ZMod p)) := by
        have h1 : ∀ x ∈ S, ∑ y ∈ S, v x y j =
            (if (e x).1 = j ∧ (e x).2.1 = 0 then (a : ZMod p) else 0) +
            (if (e x).1 = j ∧ (e x).2.1 = 1 then -((c : ZMod p) * u) else 0) := by
          intro x _
          by_cases h0 : (e x).1 = j ∧ (e x).2.1 = 0
          · have h1f : ¬ ((e x).1 = j ∧ (e x).2.1 = 1) := by
              intro h; rw [h0.2] at h; exact absurd h.2 (by decide)
            rw [ite_eq_left h0, ite_eq_right h1f, add_zero]
            have hy_eq : ∀ y ∈ S, v x y j = if (e y).1 = j ∧ (e y).2.1 = 0 then 1 else 0 := by
              intro y _
              simp only [v, h0.1, h0.2, true_and]
              by_cases hjy : (e y).1 = j
              · by_cases h0y : (e y).2.1 = 0
                · simp [hjy, h0y]
                · simp [hjy, h0y]
              · simp [hjy]
            rw [Finset.sum_congr rfl hy_eq, ← Finset.sum_filter]
            simp [a]
          · by_cases h1 : (e x).1 = j ∧ (e x).2.1 = 1
            · rw [ite_eq_right h0, ite_eq_left h1, zero_add]
              have hy_eq : ∀ y ∈ S, v x y j = if (e y).1 = j ∧ (e y).2.1 = 1 then -u else 0 := by
                intro y _
                simp only [v, h1.1, h1.2, true_and]
                by_cases hjy : (e y).1 = j
                · by_cases h1y : (e y).2.1 = 1
                  · simp [hjy, h1y]
                  · simp [hjy, h1y]
                · simp [hjy]
              rw [Finset.sum_congr rfl hy_eq, ← Finset.sum_filter]
              simp [c]
            · simp only [h0, h1, ↓reduceIte, add_zero]
              refine Finset.sum_eq_zero fun y _ => ?_
              have hx2 : (e x).1 ≠ j := by
                intro heq
                rcases Fin.eq_zero_or_eq_succ (e x).2.1 with hb0 | ⟨t, ht⟩
                · exact h0 ⟨heq, hb0⟩
                · exact h1 ⟨heq, by rw [ht, Fin.eq_zero t]; rfl⟩
              simp [v, hx2]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          simp [A0, a]
        · rw [← Finset.sum_filter]
          simp [A1, c]
      rw [hsum_v]
      simp [A0, A1, a, c, sq]
      ring
    have heq0 : (a : ZMod p) ^ 2 - u * (c : ZMod p) ^ 2 = 0 := by rw [← hcheck, hS j]
    have hc0 : (c : ZMod p) = 0 := by
      by_contra hne
      apply hu
      refine ⟨(a : ZMod p) * (c : ZMod p)⁻¹, ?_⟩
      have hsq : u * (c : ZMod p) ^ 2 = (a : ZMod p) ^ 2 := sub_eq_zero.mp heq0 |>.symm
      field_simp
      linear_combination hsq
    have ha0 : (a : ZMod p) = 0 := by
      rw [hc0] at heq0
      simp at heq0
      exact heq0
    have ha_le : a ≤ p - 1 := by
      have hsub : S.filter (fun x => (e x).1 = j ∧ (e x).2.1 = 0) ⊆
          (Finset.univ : Finset (Fin (p - 1))).image (fun t => e.symm (j, 0, t)) := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_image.mpr ⟨(e x).2.2, Finset.mem_univ _, ?_⟩
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext hx'.1.symm (Prod.ext hx'.2.symm rfl)
      calc a ≤ ((Finset.univ : Finset (Fin (p - 1))).image (fun t => e.symm (j, 0, t))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (p - 1))).card := Finset.card_image_le
        _ = p - 1 := by simp
    have hc_le : c ≤ p - 1 := by
      have hsub : S.filter (fun x => (e x).1 = j ∧ (e x).2.1 = 1) ⊆
          (Finset.univ : Finset (Fin (p - 1))).image (fun t => e.symm (j, 1, t)) := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_image.mpr ⟨(e x).2.2, Finset.mem_univ _, ?_⟩
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext hx'.1.symm (Prod.ext hx'.2.symm rfl)
      calc c ≤ ((Finset.univ : Finset (Fin (p - 1))).image (fun t => e.symm (j, 1, t))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (p - 1))).card := Finset.card_image_le
        _ = p - 1 := by simp
    have ha_eq : a = 0 := by
      have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
      exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    have hc_eq : c = 0 := by
      have hdvd : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp hc0
      exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    rcases Fin.eq_zero_or_eq_succ (e i).2.1 with h0 | ⟨t, ht⟩
    · have hmem : i ∈ S.filter (fun x => (e x).1 = j ∧ (e x).2.1 = 0) :=
        Finset.mem_filter.mpr ⟨hiS, rfl, h0⟩
      have hpos : 0 < a := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · have ht0 : t = 0 := Fin.eq_zero t
      have h1 : (e i).2.1 = 1 := by rw [ht, ht0]; rfl
      have hmem : i ∈ S.filter (fun x => (e x).1 = j ∧ (e x).2.1 = 1) :=
        Finset.mem_filter.mpr ⟨hiS, rfl, h1⟩
      have hpos : 0 < c := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
