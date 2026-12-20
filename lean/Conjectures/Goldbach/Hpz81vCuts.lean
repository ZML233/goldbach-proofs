import Mathlib

theorem Conjectures.Goldbach.Hpz81vCuts : (by
  classical
  exact
    ∀ (u v k : ℕ),
    let R := fun x : Fin u → Fin v → ℤ => fun i => ∑ j, x i j
    let C := fun x : Fin u → Fin v → ℤ => fun j => ∑ i, x i j
    let L := fun x : Fin u → Fin v → ℤ => ∑ i, |R x i|
    let D := fun x : Fin u → Fin v → ℤ => L x + ∑ j, |C x j|
    ∀ x : Fin u → Fin v → ℤ, (∀ i j, |x i j| ≤ (k : ℤ)) →
    (∃ (a : Fin u → ℕ) (b : Fin v → ℕ), ∀ i j,
      (0 < x i j → a i < b j) ∧ (x i j < 0 → b j < a i)) →
    (∑ j, ((∑ i, max (x i j) 0)^2 + (∑ i, max (-x i j) 0)^2)) ≤
      (k : ℤ) * ((u : ℤ) * D x - L x)) := by
  classical
  intro u v k
  dsimp only
  intro x hxcap hab
  rcases hab with ⟨a, b, hab⟩
  set R : Fin u → ℤ := fun i => ∑ j : Fin v, x i j
  set C : Fin v → ℤ := fun j => ∑ i : Fin u, x i j
  set L : ℤ := ∑ i : Fin u, |R i|
  set D : ℤ := L + ∑ j : Fin v, |C j|
  -- Strict total order on rows breaking ties in a by index
  let lt : Fin u → Fin u → Prop := fun i r => a i < a r ∨ (a i = a r ∧ i.val < r.val)
  have hlt_irr : ∀ i, ¬ lt i i := by
    intro i h; dsimp only [lt] at h; omega
  have hlt_asym : ∀ i r, lt i r → ¬ lt r i := by
    intro i r h1 h2; dsimp only [lt] at h1 h2; omega
  have hlt_tri : ∀ i r, lt i r ∨ i = r ∨ lt r i := by
    intro i r
    rcases lt_trichotomy (a i) (a r) with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy i.val r.val with h4 | h5 | h6
      · exact Or.inl (Or.inr ⟨h2, h4⟩)
      · exact Or.inr (Or.inl (Fin.ext h5))
      · exact Or.inr (Or.inr (Or.inr ⟨h2.symm, h6⟩))
    · exact Or.inr (Or.inr (Or.inl h3))
  have hlt_le_a : ∀ i r, lt i r → a i ≤ a r := by
    intro i r h; dsimp only [lt] at h; omega
  -- Quadratic order inequality for bounded nonnegative weights on any finite linear order
  have hsq_order : ∀ (S : Finset (Fin u)) (ord : Fin u → Fin u → Prop),
      (∀ i, ¬ ord i i) →
      (∀ i r, ord i r → ¬ ord r i) →
      (∀ i r, ord i r ∨ i = r ∨ ord r i) →
      ∀ (c : Fin u → ℤ), (∀ i ∈ S, 0 ≤ c i ∧ c i ≤ (k : ℤ)) →
      (∑ i ∈ S, c i) ^ 2 ≤
        (k : ℤ) * ∑ i ∈ S, c i * (1 + 2 * ((S.filter (fun r => ord i r)).card : ℤ)) := by
    intro S ord hirr hasym htri c hc
    have hexp : (∑ i ∈ S, c i) ^ 2 =
        (∑ i ∈ S, (c i) ^ 2) +
        (∑ i ∈ S, ∑ r ∈ S, if ord i r then c i * c r else 0) +
        (∑ i ∈ S, ∑ r ∈ S, if ord r i then c i * c r else 0) := by
      have hsq : (∑ i ∈ S, c i) ^ 2 = ∑ i ∈ S, ∑ r ∈ S, c i * c r := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have hdiag : (∑ i ∈ S, (c i) ^ 2) = ∑ i ∈ S, ∑ r ∈ S, if i = r then c i * c r else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_ite_eq S i (fun r => c i * c r)]
        simp [hi, sq]
      rw [hsq, hdiag]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      rcases htri i r with h1 | rfl | h3
      · have h2 : i ≠ r := fun heq => hirr i (heq ▸ h1)
        have h3' : ¬ ord r i := hasym i r h1
        simp [h1, h2, h3']
      · simp [hirr i]
      · have h1' : ¬ ord i r := hasym r i h3
        have h2 : i ≠ r := fun heq => hirr r (heq ▸ h3)
        simp [h1', h2, h3]
    have hsym : (∑ i ∈ S, ∑ r ∈ S, if ord r i then c i * c r else 0) =
        ∑ i ∈ S, ∑ r ∈ S, if ord i r then c i * c r else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      by_cases h : ord i r <;> simp [h, mul_comm]
    rw [hexp, hsym, Finset.mul_sum]
    have hcomb : (∑ i ∈ S, (c i) ^ 2) +
        (∑ i ∈ S, ∑ r ∈ S, if ord i r then c i * c r else 0) +
        (∑ i ∈ S, ∑ r ∈ S, if ord i r then c i * c r else 0) =
        ∑ i ∈ S, c i * (c i + 2 * ∑ r ∈ S.filter (fun r => ord i r), c r) := by
      have h1 : ∀ i ∈ S, (∑ r ∈ S, if ord i r then c i * c r else 0) =
          c i * ∑ r ∈ S.filter (fun r => ord i r), c r := by
        intro i _
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_congr rfl h1]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcomb]
    refine Finset.sum_le_sum fun i hi => ?_
    have hsum_le : ∑ r ∈ S.filter (fun r => ord i r), c r ≤
        ((S.filter (fun r => ord i r)).card : ℤ) * (k : ℤ) := by
      calc ∑ r ∈ S.filter (fun r => ord i r), c r
          ≤ ∑ _r ∈ S.filter (fun r => ord i r), (k : ℤ) :=
            Finset.sum_le_sum fun r hr => (hc r (Finset.mem_filter.mp hr).1).2
        _ = ((S.filter (fun r => ord i r)).card : ℤ) * (k : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hci0 : 0 ≤ c i := (hc i hi).1
    have hcik : c i ≤ (k : ℤ) := (hc i hi).2
    nlinarith
  -- Cuts just before and just after row r
  let Fbef : Fin u → ℤ := fun r =>
    (∑ i ∈ Finset.univ.filter (fun i => lt i r),
      ∑ j ∈ Finset.univ.filter (fun j => a r < b j), max (x i j) 0) +
    (∑ i ∈ Finset.univ.filter (fun i => ¬ lt i r),
      ∑ j ∈ Finset.univ.filter (fun j => b j ≤ a r), max (-x i j) 0)
  let Faft : Fin u → ℤ := fun r =>
    (∑ i ∈ Finset.univ.filter (fun i => ¬ lt r i),
      ∑ j ∈ Finset.univ.filter (fun j => a r < b j), max (x i j) 0) +
    (∑ i ∈ Finset.univ.filter (fun i => lt r i),
      ∑ j ∈ Finset.univ.filter (fun j => b j ≤ a r), max (-x i j) 0)
  -- Per-row cut bound: Fbef r + Faft r ≤ D - |R r|
  have hcut_bound : ∀ r : Fin u, Fbef r + Faft r ≤ D - |R r| := by
    intro r
    set Ilt := Finset.univ.filter (fun i : Fin u => lt i r)
    set Ige := Finset.univ.filter (fun i : Fin u => ¬ lt i r)
    set Ile := Finset.univ.filter (fun i : Fin u => ¬ lt r i)
    set Igt := Finset.univ.filter (fun i : Fin u => lt r i)
    set Jle := Finset.univ.filter (fun j : Fin v => b j ≤ a r)
    set Jgt := Finset.univ.filter (fun j : Fin v => a r < b j)
    have hJsplit : ∀ f : Fin v → ℤ, (∑ j : Fin v, f j) = (∑ j ∈ Jle, f j) + ∑ j ∈ Jgt, f j := by
      intro f
      have hd : Disjoint Jle Jgt := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hu : Jle ∪ Jgt = Finset.univ := by
        ext j; simp only [Jle, Jgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; omega
      rw [← Finset.sum_union hd, hu]
    have hIsplit1 : ∀ f : Fin u → ℤ, (∑ i : Fin u, f i) = (∑ i ∈ Ilt, f i) + ∑ i ∈ Ige, f i := by
      intro f
      have hd : Disjoint Ilt Ige := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : Ilt ∪ Ige = Finset.univ := by
        ext i; simp only [Ilt, Ige, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact em _
      rw [← Finset.sum_union hd, hu]
    have hIsplit2 : ∀ f : Fin u → ℤ, (∑ i : Fin u, f i) = (∑ i ∈ Ile, f i) + ∑ i ∈ Igt, f i := by
      intro f
      have hd : Disjoint Ile Igt := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hu : Ile ∪ Igt = Finset.univ := by
        ext i; simp only [Ile, Igt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact (em _).symm
      rw [← Finset.sum_union hd, hu]
    have hFbef_eq : Fbef r = (∑ i ∈ Ilt, R i) - ∑ j ∈ Jle, C j := by
      have h1 : (∑ i ∈ Ilt, R i) = (∑ i ∈ Ilt, ∑ j ∈ Jle, x i j) + ∑ i ∈ Ilt, ∑ j ∈ Jgt, x i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hJsplit (x i)
      have h2 : (∑ j ∈ Jle, C j) = (∑ i ∈ Ilt, ∑ j ∈ Jle, x i j) + ∑ i ∈ Ige, ∑ j ∈ Jle, x i j := by
        have hc : (∑ j ∈ Jle, C j) = (∑ j ∈ Jle, ∑ i ∈ Ilt, x i j) + ∑ j ∈ Jle, ∑ i ∈ Ige, x i j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hIsplit1 (fun i => x i j)
        rw [hc, Finset.sum_comm (s := Jle) (t := Ilt), Finset.sum_comm (s := Jle) (t := Ige)]
      have hpos : ∑ i ∈ Ilt, ∑ j ∈ Jgt, x i j = ∑ i ∈ Ilt, ∑ j ∈ Jgt, max (x i j) 0 := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hlt_ir : lt i r := (Finset.mem_filter.mp hi).2
        have hai : a i ≤ a r := hlt_le_a i r hlt_ir
        have hbj : a r < b j := (Finset.mem_filter.mp hj).2
        have hge0 : 0 ≤ x i j := by
          by_contra hneg
          have := (hab i j).2 (by omega)
          omega
        exact (max_eq_left hge0).symm
      have hneg : -(∑ i ∈ Ige, ∑ j ∈ Jle, x i j) = ∑ i ∈ Ige, ∑ j ∈ Jle, max (-x i j) 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnlt : ¬ lt i r := (Finset.mem_filter.mp hi).2
        have har : a r ≤ a i := by
          rcases hlt_tri i r with h | rfl | h
          · exact absurd h hnlt
          · exact le_rfl
          · exact hlt_le_a r i h
        have hbj : b j ≤ a r := (Finset.mem_filter.mp hj).2
        have hle0 : x i j ≤ 0 := by
          by_contra hpos'
          have := (hab i j).1 (by omega)
          omega
        exact (max_eq_left (by omega : 0 ≤ -x i j)).symm
      dsimp only [Fbef]
      linarith
    have hFaft_eq : Faft r = -(∑ i ∈ Igt, R i) + ∑ j ∈ Jgt, C j := by
      have h1 : (∑ i ∈ Igt, R i) = (∑ i ∈ Igt, ∑ j ∈ Jle, x i j) + ∑ i ∈ Igt, ∑ j ∈ Jgt, x i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hJsplit (x i)
      have h2 : (∑ j ∈ Jgt, C j) = (∑ i ∈ Ile, ∑ j ∈ Jgt, x i j) + ∑ i ∈ Igt, ∑ j ∈ Jgt, x i j := by
        have hc : (∑ j ∈ Jgt, C j) = (∑ j ∈ Jgt, ∑ i ∈ Ile, x i j) + ∑ j ∈ Jgt, ∑ i ∈ Igt, x i j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => hIsplit2 (fun i => x i j)
        rw [hc, Finset.sum_comm (s := Jgt) (t := Ile), Finset.sum_comm (s := Jgt) (t := Igt)]
      have hpos : ∑ i ∈ Ile, ∑ j ∈ Jgt, x i j = ∑ i ∈ Ile, ∑ j ∈ Jgt, max (x i j) 0 := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hnlt : ¬ lt r i := (Finset.mem_filter.mp hi).2
        have hai : a i ≤ a r := by
          rcases hlt_tri i r with h | rfl | h
          · exact hlt_le_a i r h
          · exact le_rfl
          · exact absurd h hnlt
        have hbj : a r < b j := (Finset.mem_filter.mp hj).2
        have hge0 : 0 ≤ x i j := by
          by_contra hneg
          have := (hab i j).2 (by omega)
          omega
        exact (max_eq_left hge0).symm
      have hneg : -(∑ i ∈ Igt, ∑ j ∈ Jle, x i j) = ∑ i ∈ Igt, ∑ j ∈ Jle, max (-x i j) 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt_ri : lt r i := (Finset.mem_filter.mp hi).2
        have har : a r ≤ a i := hlt_le_a r i hlt_ri
        have hbj : b j ≤ a r := (Finset.mem_filter.mp hj).2
        have hle0 : x i j ≤ 0 := by
          by_contra hpos'
          have := (hab i j).1 (by omega)
          omega
        exact (max_eq_left (by omega : 0 ≤ -x i j)).symm
      dsimp only [Faft]
      linarith
    have hR_le : (∑ i ∈ Ilt, R i) - ∑ i ∈ Igt, R i ≤ L - |R r| := by
      have h1 : (∑ i ∈ Ilt, R i) ≤ ∑ i ∈ Ilt, |R i| :=
        Finset.sum_le_sum fun i _ => le_abs_self _
      have h2 : -(∑ i ∈ Igt, R i) ≤ ∑ i ∈ Igt, |R i| := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun i _ => neg_le_abs _
      have hd : Disjoint Ilt Igt := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hlt_asym i r (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hu : Ilt ∪ Igt = Finset.univ.erase r := by
        ext i
        simp only [Ilt, Igt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true]
        constructor
        · rintro (h | h) <;> intro heq <;> subst heq <;> exact hlt_irr i h
        · intro hne
          rcases hlt_tri i r with h1 | h2 | h3
          · exact Or.inl h1
          · exact absurd h2 hne
          · exact Or.inr h3
      have hsum_er : (∑ i ∈ Ilt, |R i|) + ∑ i ∈ Igt, |R i| = L - |R r| := by
        rw [← Finset.sum_union hd, hu]
        have he := Finset.add_sum_erase Finset.univ (fun i => |R i|) (Finset.mem_univ r)
        dsimp only [L]
        linarith
      linarith
    have hC_le : (∑ j ∈ Jgt, C j) - ∑ j ∈ Jle, C j ≤ ∑ j : Fin v, |C j| := by
      have h1 : (∑ j ∈ Jgt, C j) ≤ ∑ j ∈ Jgt, |C j| :=
        Finset.sum_le_sum fun j _ => le_abs_self _
      have h2 : -(∑ j ∈ Jle, C j) ≤ ∑ j ∈ Jle, |C j| := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ => neg_le_abs _
      have h3 := hJsplit (fun j => |C j|)
      linarith
    dsimp only [D]
    linarith
  -- Sum cut bounds over all rows r
  have htotal_cut : (∑ r : Fin u, (Fbef r + Faft r)) ≤ (u : ℤ) * D - L := by
    calc (∑ r : Fin u, (Fbef r + Faft r))
        ≤ ∑ r : Fin u, (D - |R r|) := Finset.sum_le_sum fun r _ => hcut_bound r
      _ = (∑ _r : Fin u, D) - ∑ r : Fin u, |R r| := Finset.sum_sub_distrib _ _
      _ = (u : ℤ) * D - L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Swap sums to express ∑ r, (Fbef r + Faft r) by column j
  have hswap_total : (∑ r : Fin u, (Fbef r + Faft r)) =
      ∑ j : Fin v,
        ((∑ i ∈ Finset.univ.filter (fun i => a i < b j),
            max (x i j) 0 * (1 + 2 * (((Finset.univ.filter (fun r => a r < b j)).filter
              (fun r => lt i r)).card : ℤ))) +
         (∑ i ∈ Finset.univ.filter (fun i => b j ≤ a i),
            max (-x i j) 0 * (1 + 2 * (((Finset.univ.filter (fun r => b j ≤ a r)).filter
              (fun r => lt r i)).card : ℤ)))) := by
    have hpos_part :
        (∑ r : Fin u,
          ((∑ i ∈ Finset.univ.filter (fun i => lt i r),
              ∑ j ∈ Finset.univ.filter (fun j => a r < b j), max (x i j) 0) +
           (∑ i ∈ Finset.univ.filter (fun i => ¬ lt r i),
              ∑ j ∈ Finset.univ.filter (fun j => a r < b j), max (x i j) 0))) =
        ∑ j : Fin v, ∑ i ∈ Finset.univ.filter (fun i => a i < b j),
          max (x i j) 0 * (1 + 2 * (((Finset.univ.filter (fun r => a r < b j)).filter
            (fun r => lt i r)).card : ℤ)) := by
      have hrew : ∀ r : Fin u,
          (∑ i ∈ Finset.univ.filter (fun i => lt i r),
              ∑ j ∈ Finset.univ.filter (fun j => a r < b j), max (x i j) 0) +
          (∑ i ∈ Finset.univ.filter (fun i => ¬ lt r i),
              ∑ j ∈ Finset.univ.filter (fun j => a r < b j), max (x i j) 0) =
          ∑ j : Fin v, ∑ i : Fin u,
            max (x i j) 0 *
              ((if lt i r ∧ a r < b j then (1 : ℤ) else 0) +
               (if ¬ lt r i ∧ a r < b j then (1 : ℤ) else 0)) := by
        intro r
        have hL : (∑ i ∈ Finset.univ.filter (fun i => lt i r),
              ∑ j ∈ Finset.univ.filter (fun j => a r < b j), max (x i j) 0) +
            (∑ i ∈ Finset.univ.filter (fun i => ¬ lt r i),
              ∑ j ∈ Finset.univ.filter (fun j => a r < b j), max (x i j) 0) =
            ∑ i : Fin u, ∑ j : Fin v,
              max (x i j) 0 *
                ((if lt i r ∧ a r < b j then (1 : ℤ) else 0) +
                 (if ¬ lt r i ∧ a r < b j then (1 : ℤ) else 0)) := by
          simp_rw [Finset.sum_filter]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hp1 : (if lt i r then ∑ j : Fin v, if a r < b j then max (x i j) 0 else 0 else 0) =
              ∑ j : Fin v, if lt i r ∧ a r < b j then max (x i j) 0 else 0 := by
            by_cases h1 : lt i r <;> simp [h1]
          have hp2 : (if ¬ lt r i then ∑ j : Fin v, if a r < b j then max (x i j) 0 else 0 else 0) =
              ∑ j : Fin v, if ¬ lt r i ∧ a r < b j then max (x i j) 0 else 0 := by
            by_cases h2 : lt r i <;> simp [h2]
          rw [hp1, hp2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : lt i r <;> by_cases h2 : lt r i <;> by_cases h3 : a r < b j <;>
            simp only [h1, h2, h3, and_self, and_true, and_false,
              not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
        rw [hL, Finset.sum_comm]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have hsub : ∀ i : Fin u, ¬ a i < b j →
          ∑ r : Fin u, max (x i j) 0 *
            ((if lt i r ∧ a r < b j then (1 : ℤ) else 0) +
             (if ¬ lt r i ∧ a r < b j then (1 : ℤ) else 0)) = 0 := by
        intro i hi
        refine Finset.sum_eq_zero fun r _ => ?_
        have hle0 : x i j ≤ 0 := by
          by_contra hpos
          exact hi ((hab i j).1 (by omega))
        rw [max_eq_right hle0, zero_mul]
      rw [← Finset.sum_subset (Finset.filter_subset _ Finset.univ)
        (fun i _ hi => hsub i (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hai : a i < b j := (Finset.mem_filter.mp hi).2
      rw [← Finset.mul_sum]
      congr 1
      have hcnt : ∑ r : Fin u,
          ((if lt i r ∧ a r < b j then (1 : ℤ) else 0) +
           (if ¬ lt r i ∧ a r < b j then (1 : ℤ) else 0)) =
          1 + 2 * (((Finset.univ.filter (fun r => a r < b j)).filter (fun r => lt i r)).card : ℤ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hat_i : (if lt i i ∧ a i < b j then (1 : ℤ) else 0) +
            (if ¬ lt i i ∧ a i < b j then (1 : ℤ) else 0) = 1 := by
          simp [hlt_irr i, hai]
        rw [hat_i]
        congr 1
        have hrest : ∑ r ∈ Finset.univ.erase i,
            ((if lt i r ∧ a r < b j then (1 : ℤ) else 0) +
             (if ¬ lt r i ∧ a r < b j then (1 : ℤ) else 0)) =
            ∑ r ∈ Finset.univ.erase i, if lt i r ∧ a r < b j then (2 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : r ≠ i := (Finset.mem_erase.mp hr).1
          rcases hlt_tri i r with h1 | h2 | h3
          · have h2' : ¬ lt r i := hlt_asym i r h1
            by_cases h3' : a r < b j <;> simp [h1, h2', h3']
          · exact absurd h2.symm hne
          · have h1' : ¬ lt i r := hlt_asym r i h3
            simp [h1', h3]
        rw [hrest, ← Finset.sum_filter]
        have hf_eq : (Finset.univ.erase i).filter (fun r => lt i r ∧ a r < b j) =
            (Finset.univ.filter (fun r => a r < b j)).filter (fun r => lt i r) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
          · rintro ⟨h2, h1⟩; exact ⟨fun heq => hlt_irr i (heq ▸ h1), h1, h2⟩
        rw [hf_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact hcnt
    have hneg_part :
        (∑ r : Fin u,
          ((∑ i ∈ Finset.univ.filter (fun i => ¬ lt i r),
              ∑ j ∈ Finset.univ.filter (fun j => b j ≤ a r), max (-x i j) 0) +
           (∑ i ∈ Finset.univ.filter (fun i => lt r i),
              ∑ j ∈ Finset.univ.filter (fun j => b j ≤ a r), max (-x i j) 0))) =
        ∑ j : Fin v, ∑ i ∈ Finset.univ.filter (fun i => b j ≤ a i),
          max (-x i j) 0 * (1 + 2 * (((Finset.univ.filter (fun r => b j ≤ a r)).filter
            (fun r => lt r i)).card : ℤ)) := by
      have hrew : ∀ r : Fin u,
          (∑ i ∈ Finset.univ.filter (fun i => ¬ lt i r),
              ∑ j ∈ Finset.univ.filter (fun j => b j ≤ a r), max (-x i j) 0) +
          (∑ i ∈ Finset.univ.filter (fun i => lt r i),
              ∑ j ∈ Finset.univ.filter (fun j => b j ≤ a r), max (-x i j) 0) =
          ∑ j : Fin v, ∑ i : Fin u,
            max (-x i j) 0 *
              ((if ¬ lt i r ∧ b j ≤ a r then (1 : ℤ) else 0) +
               (if lt r i ∧ b j ≤ a r then (1 : ℤ) else 0)) := by
        intro r
        have hL : (∑ i ∈ Finset.univ.filter (fun i => ¬ lt i r),
              ∑ j ∈ Finset.univ.filter (fun j => b j ≤ a r), max (-x i j) 0) +
            (∑ i ∈ Finset.univ.filter (fun i => lt r i),
              ∑ j ∈ Finset.univ.filter (fun j => b j ≤ a r), max (-x i j) 0) =
            ∑ i : Fin u, ∑ j : Fin v,
              max (-x i j) 0 *
                ((if ¬ lt i r ∧ b j ≤ a r then (1 : ℤ) else 0) +
                 (if lt r i ∧ b j ≤ a r then (1 : ℤ) else 0)) := by
          simp_rw [Finset.sum_filter]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hp1 : (if ¬ lt i r then ∑ j : Fin v, if b j ≤ a r then max (-x i j) 0 else 0 else 0) =
              ∑ j : Fin v, if ¬ lt i r ∧ b j ≤ a r then max (-x i j) 0 else 0 := by
            by_cases h1 : lt i r <;> simp [h1]
          have hp2 : (if lt r i then ∑ j : Fin v, if b j ≤ a r then max (-x i j) 0 else 0 else 0) =
              ∑ j : Fin v, if lt r i ∧ b j ≤ a r then max (-x i j) 0 else 0 := by
            by_cases h2 : lt r i <;> simp [h2]
          rw [hp1, hp2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : lt i r <;> by_cases h2 : lt r i <;> by_cases h3 : b j ≤ a r <;>
            simp only [h1, h2, h3, and_self, and_true, and_false,
              not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
        rw [hL, Finset.sum_comm]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have hsub : ∀ i : Fin u, ¬ b j ≤ a i →
          ∑ r : Fin u, max (-x i j) 0 *
            ((if ¬ lt i r ∧ b j ≤ a r then (1 : ℤ) else 0) +
             (if lt r i ∧ b j ≤ a r then (1 : ℤ) else 0)) = 0 := by
        intro i hi
        refine Finset.sum_eq_zero fun r _ => ?_
        have hge0 : 0 ≤ x i j := by
          by_contra hneg
          have := (hab i j).2 (by omega)
          omega
        rw [max_eq_right (by omega : -x i j ≤ 0), zero_mul]
      rw [← Finset.sum_subset (Finset.filter_subset _ Finset.univ)
        (fun i _ hi => hsub i (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hai : b j ≤ a i := (Finset.mem_filter.mp hi).2
      rw [← Finset.mul_sum]
      congr 1
      have hcnt : ∑ r : Fin u,
          ((if ¬ lt i r ∧ b j ≤ a r then (1 : ℤ) else 0) +
           (if lt r i ∧ b j ≤ a r then (1 : ℤ) else 0)) =
          1 + 2 * (((Finset.univ.filter (fun r => b j ≤ a r)).filter (fun r => lt r i)).card : ℤ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hat_i : (if ¬ lt i i ∧ b j ≤ a i then (1 : ℤ) else 0) +
            (if lt i i ∧ b j ≤ a i then (1 : ℤ) else 0) = 1 := by
          simp [hlt_irr i, hai]
        rw [hat_i]
        congr 1
        have hrest : ∑ r ∈ Finset.univ.erase i,
            ((if ¬ lt i r ∧ b j ≤ a r then (1 : ℤ) else 0) +
             (if lt r i ∧ b j ≤ a r then (1 : ℤ) else 0)) =
            ∑ r ∈ Finset.univ.erase i, if lt r i ∧ b j ≤ a r then (2 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : r ≠ i := (Finset.mem_erase.mp hr).1
          rcases hlt_tri i r with h1 | h2 | h3
          · have h2' : ¬ lt r i := hlt_asym i r h1
            simp [h1, h2']
          · exact absurd h2.symm hne
          · have h1' : ¬ lt i r := hlt_asym r i h3
            by_cases h3' : b j ≤ a r <;> simp [h1', h3, h3']
        rw [hrest, ← Finset.sum_filter]
        have hf_eq : (Finset.univ.erase i).filter (fun r => lt r i ∧ b j ≤ a r) =
            (Finset.univ.filter (fun r => b j ≤ a r)).filter (fun r => lt r i) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
          · rintro ⟨h2, h1⟩; exact ⟨fun heq => hlt_irr i (heq ▸ h1), h1, h2⟩
        rw [hf_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact hcnt
    conv_rhs => rw [Finset.sum_add_distrib]
    rw [← hpos_part, ← hneg_part, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Fbef, Faft]
    ring
  -- Combine per-column quadratic bounds with total cut bound
  have hcol_bound : ∀ j : Fin v,
      (∑ i : Fin u, max (x i j) 0) ^ 2 + (∑ i : Fin u, max (-x i j) 0) ^ 2 ≤
        (k : ℤ) *
          ((∑ i ∈ Finset.univ.filter (fun i => a i < b j),
              max (x i j) 0 * (1 + 2 * (((Finset.univ.filter (fun r => a r < b j)).filter
                (fun r => lt i r)).card : ℤ))) +
           (∑ i ∈ Finset.univ.filter (fun i => b j ≤ a i),
              max (-x i j) 0 * (1 + 2 * (((Finset.univ.filter (fun r => b j ≤ a r)).filter
                (fun r => lt r i)).card : ℤ)))) := by
    intro j
    have hsum_pos : (∑ i : Fin u, max (x i j) 0) =
        ∑ i ∈ Finset.univ.filter (fun i => a i < b j), max (x i j) 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi => ?_).symm
      have hnot : ¬ a i < b j := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hle0 : x i j ≤ 0 := by
        by_contra hpos
        exact hnot ((hab i j).1 (by omega))
      exact max_eq_right hle0
    have hsum_neg : (∑ i : Fin u, max (-x i j) 0) =
        ∑ i ∈ Finset.univ.filter (fun i => b j ≤ a i), max (-x i j) 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi => ?_).symm
      have hnot : ¬ b j ≤ a i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hge0 : 0 ≤ x i j := by
        by_contra hneg
        have := (hab i j).2 (by omega)
        omega
      exact max_eq_right (by omega : -x i j ≤ 0)
    have hb1 := hsq_order (Finset.univ.filter (fun i => a i < b j)) lt
      hlt_irr hlt_asym hlt_tri (fun i => max (x i j) 0) (fun i _ => by
        have := hxcap i j
        have h1 := abs_le.mp this
        constructor <;> omega)
    have hb2 := hsq_order (Finset.univ.filter (fun i => b j ≤ a i)) (fun i r => lt r i)
      hlt_irr (fun i r h => hlt_asym r i h)
      (fun i r => by rcases hlt_tri i r with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h)
      (fun i => max (-x i j) 0) (fun i _ => by
        have := hxcap i j
        have h1 := abs_le.mp this
        constructor <;> omega)
    rw [hsum_pos, hsum_neg, mul_add]
    convert add_le_add hb1 hb2 using 2
    · congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 5; ext r; simp
    · congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 5; ext r; simp
  have h1 : (∑ j : Fin v, ((∑ i : Fin u, max (x i j) 0) ^ 2 + (∑ i : Fin u, max (-x i j) 0) ^ 2)) ≤
      (k : ℤ) * ∑ r : Fin u, (Fbef r + Faft r) := by
    rw [hswap_total, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hcol_bound j
  have h2 : (k : ℤ) * ∑ r : Fin u, (Fbef r + Faft r) ≤ (k : ℤ) * ((u : ℤ) * D - L) :=
    mul_le_mul_of_nonneg_left htotal_cut (Int.natCast_nonneg k)
  exact le_trans h1 h2
