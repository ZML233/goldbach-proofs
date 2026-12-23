import Mathlib

namespace Conjectures.CenterManuscripts.PlaneLinearAssemblyAux

abbrev Biv := List (ℤ × ℕ × ℕ)
abbrev Pt := ℚ × ℚ

private noncomputable def bivPoly (l : Biv) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

private noncomputable def bivPolyQ (l : Biv) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (bivPoly l)

private def bivZ (l : Biv) : Set Pt :=
  {u : Pt | MvPolynomial.aeval ![u.1, u.2] (bivPoly l) = 0}

private def coeffSum (l : Biv) (k : ℕ × ℕ) : ℤ :=
  l.foldr (fun t acc => if t.2 = k then t.1 + acc else acc) 0

private def isZeroBiv (l : Biv) : Bool :=
  l.all (fun t => coeffSum l t.2 == 0)

private def mulBiv (a b : Biv) : Biv :=
  a.flatMap (fun t => b.map (fun s => (t.1 * s.1, t.2.1 + s.2.1, t.2.2 + s.2.2)))

private noncomputable def monKey (k : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k.1 + Finsupp.single 1 k.2

private theorem monKey_inj : Function.Injective monKey := by
  intro a b hab
  have h0 : monKey a 0 = monKey b 0 := congrArg (fun f => f 0) hab
  have h1 : monKey a 1 = monKey b 1 := congrArg (fun f => f 1) hab
  simp only [monKey, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
  exact Prod.ext h0 h1

private theorem term_eq_monomial (t : ℤ × ℕ × ℕ) :
    (MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
      MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial (monKey t.2) t.1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
  rfl

private theorem coeff_bivPoly (l : Biv) (k : ℕ × ℕ) :
    (bivPoly l).coeff (monKey k) = coeffSum l k := by
  induction l with
  | nil => simp [bivPoly, coeffSum]
  | cons t s ih =>
    have hstep : bivPoly (t :: s) = MvPolynomial.monomial (monKey t.2) t.1 + bivPoly s := by
      dsimp [bivPoly]; rw [List.map_cons, List.sum_cons, term_eq_monomial]
    rw [hstep, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, ih]
    dsimp [coeffSum]
    by_cases htk : t.2 = k
    · simp [htk]
    · have hne : monKey t.2 ≠ monKey k := fun h => htk (monKey_inj h)
      simp [htk, hne]

private theorem isZeroBiv_iff (l : Biv) : isZeroBiv l = true ↔ bivPoly l = 0 := by
  constructor
  · intro h
    apply MvPolynomial.ext
    intro m
    let k : ℕ × ℕ := (m 0, m 1)
    have hmk : monKey k = m := by
      ext i; fin_cases i <;> simp [monKey, k]
    rw [← hmk, coeff_bivPoly, MvPolynomial.coeff_zero]
    by_cases hex : ∃ t ∈ l, t.2 = k
    · obtain ⟨t, ht, htk⟩ := hex
      have h1 := List.all_eq_true.mp h t ht
      rw [htk] at h1
      simpa using h1
    · clear h
      induction l with
      | nil => rfl
      | cons t s ih =>
        simp only [coeffSum, List.foldr_cons]
        have hne : t.2 ≠ k := fun h => hex ⟨t, List.mem_cons_self .., h⟩
        rw [if_neg hne]
        exact ih (fun ⟨u, hu, huk⟩ => hex ⟨u, List.mem_cons_of_mem t hu, huk⟩)
  · intro h
    rw [isZeroBiv, List.all_eq_true]
    intro t _
    have hc : (bivPoly l).coeff (monKey t.2) = 0 := by simp [h]
    rw [coeff_bivPoly] at hc
    simp [hc]

private theorem bivPolyQ_eq_zero_iff (l : Biv) : bivPolyQ l = 0 ↔ bivPoly l = 0 := by
  constructor
  · intro h
    have hinj := MvPolynomial.map_injective (σ := Fin 2) (Int.castRingHom ℚ) Int.cast_injective
    apply hinj
    simpa [bivPolyQ] using h
  · intro h
    simp [bivPolyQ, h]

private theorem bivPoly_append (a b : Biv) : bivPoly (a ++ b) = bivPoly a + bivPoly b := by
  simp [bivPoly]

private theorem bivPoly_mulBiv (a b : Biv) : bivPoly (mulBiv a b) = bivPoly a * bivPoly b := by
  induction a with
  | nil => simp [mulBiv, bivPoly]
  | cons t s ih =>
    have h1 : mulBiv (t :: s) b =
        (b.map (fun u => (t.1 * u.1, t.2.1 + u.2.1, t.2.2 + u.2.2))) ++ mulBiv s b := rfl
    rw [h1, bivPoly_append, ih]
    have hcons : bivPoly (t :: s) =
        MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 + bivPoly s := by
      simp [bivPoly]
    rw [hcons, add_mul]
    congr 1
    clear ih h1 hcons
    induction b with
    | nil => simp [bivPoly]
    | cons u r ihr =>
      have hterm : bivPoly ((t.1 * u.1, t.2.1 + u.2.1, t.2.2 + u.2.2) ::
          r.map (fun v => (t.1 * v.1, t.2.1 + v.2.1, t.2.2 + v.2.2))) =
          MvPolynomial.C (t.1 * u.1) * MvPolynomial.X 0 ^ (t.2.1 + u.2.1) *
            MvPolynomial.X 1 ^ (t.2.2 + u.2.2) +
          bivPoly (r.map (fun v => (t.1 * v.1, t.2.1 + v.2.1, t.2.2 + v.2.2))) := by
        simp [bivPoly]
      have hucons : bivPoly (u :: r) =
          MvPolynomial.C u.1 * MvPolynomial.X 0 ^ u.2.1 * MvPolynomial.X 1 ^ u.2.2 + bivPoly r := by
        simp [bivPoly]
      simp only [List.map_cons]
      rw [hterm, hucons, mul_add, ihr]
      congr 1
      simp only [map_mul, pow_add]
      ring

private theorem bivZ_mulBiv (a b : Biv) : bivZ (mulBiv a b) = bivZ a ∪ bivZ b := by
  ext u
  simp only [bivZ, Set.mem_setOf_eq, Set.mem_union, bivPoly_mulBiv, map_mul, mul_eq_zero]

private theorem primrec_toNat : Primrec Int.toNat := by
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode (α := ℤ)) (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then 2 * n / 2 else 0) = n
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2 else 0) = 0
    split <;> omega

private theorem primrec_negToNat : Primrec (fun z : ℤ => (-z).toNat) := by
  refine (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode (α := ℤ)) (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 0) (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then 0 else (2 * n / 2) + 1) = (-(n : ℤ)).toNat
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then 0 else (2 * n + 1) / 2 + 1) = n + 1
    split <;> omega

private theorem primrec_diffInt : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  apply Primrec₂.encode_iff.mp
  refine (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd Primrec.fst)) (Primrec.const 1))).to₂.of_eq ?_
  intro a b
  cases he : (a : ℤ) - b with
  | ofNat n =>
    change (a : ℤ) - b = n at he
    change 2 * (a - b) + (2 * (b - a) - 1) = 2 * n
    omega
  | negSucc n =>
    change 2 * (a - b) + (2 * (b - a) - 1) = 2 * n + 1
    omega

private theorem primrec_intAdd : Primrec₂ (fun x y : ℤ => x + y) := by
  refine (primrec_diffInt.comp
    (Primrec.nat_add.comp (primrec_toNat.comp Primrec.fst) (primrec_toNat.comp Primrec.snd))
    (Primrec.nat_add.comp (primrec_negToNat.comp Primrec.fst) (primrec_negToNat.comp Primrec.snd))).to₂.of_eq ?_
  intro x y
  omega

private theorem primrec_intMul : Primrec₂ (fun x y : ℤ => x * y) := by
  refine (primrec_diffInt.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_toNat.comp Primrec.fst) (primrec_toNat.comp Primrec.snd))
      (Primrec.nat_mul.comp (primrec_negToNat.comp Primrec.fst) (primrec_negToNat.comp Primrec.snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_toNat.comp Primrec.fst) (primrec_negToNat.comp Primrec.snd))
      (Primrec.nat_mul.comp (primrec_negToNat.comp Primrec.fst) (primrec_toNat.comp Primrec.snd)))).to₂.of_eq ?_
  intro x y
  push_cast
  have hx : (x.toNat : ℤ) - (-x).toNat = x := by omega
  have hy : (y.toNat : ℤ) - (-y).toNat = y := by omega
  linear_combination y * hx + ((x.toNat : ℤ) - (-x).toNat) * hy

private theorem primrec_coeffSum : Primrec₂ coeffSum := by
  have hstep : Primrec (fun p : (Biv × (ℕ × ℕ)) × ((ℤ × ℕ × ℕ) × ℤ) =>
      if p.2.1.2 = p.1.2 then p.2.1.1 + p.2.2 else p.2.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (primrec_intAdd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const (0 : ℤ)) hstep.to₂

private theorem primrec_isZeroBiv : Primrec isZeroBiv := by
  refine Primrec.list_all Primrec.id ?_
  have h1 : Primrec (fun p : Biv × (ℤ × ℕ × ℕ) => coeffSum p.1 p.2.2 == 0) :=
    Primrec.beq.comp
      (primrec_coeffSum.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.const (0 : ℤ))
  exact h1.to₂

private theorem primrec_mulBiv : Primrec₂ mulBiv := by
  have hterm : Primrec₂ (fun t s : ℤ × ℕ × ℕ => (t.1 * s.1, t.2.1 + s.2.1, t.2.2 + s.2.2)) :=
    ((primrec_intMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂
  have hinner : Primrec (fun p : (Biv × Biv) × (ℤ × ℕ × ℕ) =>
      p.1.2.map (fun s => (p.2.1 * s.1, p.2.2.1 + s.2.1, p.2.2.2 + s.2.2))) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (hterm.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.list_flatMap Primrec.fst hinner.to₂

private theorem aeval_bivPoly_eq_bivPolyQ (l : Biv) (u : Pt) :
    MvPolynomial.aeval ![u.1, u.2] (bivPoly l) = MvPolynomial.aeval ![u.1, u.2] (bivPolyQ l) := by
  dsimp [bivPolyQ]
  have h := MvPolynomial.aeval_map_algebraMap (R := ℤ) (A := ℚ) (B := ℚ) ![u.1, u.2] (bivPoly l)
  simpa using h.symm

end Conjectures.CenterManuscripts.PlaneLinearAssemblyAux

theorem Conjectures.CenterManuscripts.PlaneLinearAssembly : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); (∃ f : List (ℤ × ℕ × ℕ) → ℚ × List (List (ℤ × ℕ × ℕ)), Computable f ∧ ∀ l, q l ≠ 0 → (f l).1 ≠ 0 ∧ q l = MvPolynomial.C (f l).1 * (((f l).2.map q).prod) ∧ (∀ b ∈ (f l).2, Irreducible (q b)) ∧ (((f l).2.map (fun b => (poly b).totalDegree)).sum = (poly l).totalDegree)) → (∃ L : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec L ∧ ∀ l, Irreducible (q l) → ∃ v ∈ L l, ((Z l).Infinite ↔ (Z v).Nonempty) ∧ ((Z v).Nonempty ↔ (Z v).Infinite) ∧ 3 * (poly v).totalDegree ≤ 16 * (poly l).totalDegree) → ∃ L : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable L ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (L l)).Nonempty) ∧ ((Z (L l)).Nonempty ↔ (Z (L l)).Infinite) ∧ (0 < D → 3 * (poly (L l)).totalDegree ≤ 16 * D))) := by
  classical
  dsimp only
  open Conjectures.CenterManuscripts.PlaneLinearAssemblyAux in
  rintro ⟨fac, hfac_comp, hfac_spec⟩ ⟨L0, hL0_rec, hL0_spec⟩
  let pieces : Biv → List Biv := fun l => (fac l).2
  have hpieces_comp : Computable pieces := Computable.snd.comp hfac_comp
  let step : Biv → ℕ × Biv → Part Biv := fun l w =>
    (L0 ((pieces l).getD w.1 [])).map (mulBiv w.2)
  have hstep_rec : Partrec₂ step := by
    have hidx : Computable (fun t : Biv × (ℕ × Biv) => (pieces t.1).getD t.2.1 []) :=
      (Primrec.list_getD ([] : Biv)).to_comp.comp
        (hpieces_comp.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have hm : Computable₂ (fun t : Biv × (ℕ × Biv) => fun v : Biv => mulBiv t.2.2 v) :=
      (primrec_mulBiv.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂
    exact (hL0_rec.comp hidx).map hm
  let oneBiv : Biv := [(1, 0, 0)]
  let run : Biv → ℕ → Part Biv := fun l =>
    Nat.rec (motive := fun _ => Part Biv) (Part.some oneBiv)
      (fun j old => old.bind fun acc => step l (j, acc))
  let steps : Biv → ℕ := fun l => cond (isZeroBiv l) 0 (pieces l).length
  have hsteps_comp : Computable steps :=
    Computable.cond primrec_isZeroBiv.to_comp (Computable.const 0)
      (Computable.list_length.comp hpieces_comp)
  let runAll : Biv → Part Biv := fun l =>
    (run l (steps l)).map (fun acc => cond (isZeroBiv l) ([] : Biv) acc)
  have hrunAll_rec : Partrec runAll := by
    have hbase : Partrec (fun l => run l (steps l)) :=
      Partrec.nat_rec hsteps_comp (Partrec.const' (Part.some oneBiv)) hstep_rec
    have hpost : Computable₂ (fun l acc => cond (isZeroBiv l) ([] : Biv) acc) :=
      (Computable.cond (primrec_isZeroBiv.to_comp.comp Computable.fst)
        (Computable.const ([] : Biv)) Computable.snd).to₂
    exact hbase.map hpost
  have hZ_union : ∀ l : Biv, bivPolyQ l ≠ 0 →
      bivZ l = ⋃ b ∈ (pieces l).toFinset, bivZ b := by
    intro l hqne
    obtain ⟨hcne, hqeq, _, _⟩ := hfac_spec l hqne
    change bivPolyQ l = MvPolynomial.C (fac l).1 * ((pieces l).map bivPolyQ).prod at hqeq
    ext u
    simp only [bivZ, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_toFinset, exists_prop]
    rw [aeval_bivPoly_eq_bivPolyQ, hqeq, map_mul, MvPolynomial.aeval_C,
      mul_eq_zero, or_iff_right (by simpa using hcne), map_list_prod,
      List.prod_eq_zero_iff, List.map_map, List.mem_map]
    simp only [Function.comp_apply, ← aeval_bivPoly_eq_bivPolyQ]
  have hZ_inf_iff : ∀ l : Biv, bivPolyQ l ≠ 0 →
      ((bivZ l).Infinite ↔ ∃ b ∈ pieces l, (bivZ b).Infinite) := by
    intro l hqne
    rw [hZ_union l hqne]
    constructor
    · intro hinf
      by_contra hnot
      push_neg at hnot
      apply hinf
      refine (pieces l).toFinset.finite_toSet.biUnion fun b hb => ?_
      exact hnot b (List.mem_toFinset.mp hb)
    · rintro ⟨b, hb, hbinf⟩
      exact hbinf.mono (Set.subset_biUnion_of_mem (List.mem_toFinset.mpr hb))
  have hone_poly : bivPoly oneBiv = 1 := by simp [oneBiv, bivPoly]
  have hone_Z : bivZ oneBiv = ∅ := by
    ext u; simp [bivZ, hone_poly]
  have hinv : ∀ (l : Biv), bivPolyQ l ≠ 0 →
      ∀ j ≤ (pieces l).length,
        ∃ acc ∈ run l j,
          ((∃ b ∈ (pieces l).take j, (bivZ b).Infinite) ↔ (bivZ acc).Nonempty) ∧
          ((bivZ acc).Nonempty ↔ (bivZ acc).Infinite) ∧
          3 * (bivPoly acc).totalDegree ≤
            16 * (((pieces l).take j).map (fun b => (bivPoly b).totalDegree)).sum := by
    intro l hqne j hj
    have hirr_all := (hfac_spec l hqne).2.2.1
    induction j with
    | zero =>
      refine ⟨oneBiv, Part.mem_some _, ?_, ?_, ?_⟩
      · simp [hone_Z]
      · simp [hone_Z]
      · simp [hone_poly]
    | succ j ih =>
      have hlt : j < (pieces l).length := hj
      obtain ⟨acc, hacc, hiff, hni, hdeg⟩ := ih (Nat.le_of_lt hlt)
      have hb_mem : (pieces l)[j] ∈ pieces l := List.getElem_mem hlt
      obtain ⟨v, hv_mem, hv_inf, hv_ni, hv_deg⟩ := hL0_spec (pieces l)[j] (hirr_all _ hb_mem)
      change (bivZ (pieces l)[j]).Infinite ↔ (bivZ v).Nonempty at hv_inf
      change (bivZ v).Nonempty ↔ (bivZ v).Infinite at hv_ni
      have hget : (pieces l).getD j [] = (pieces l)[j] := by
        simp [List.getD_eq_getElem?_getD, hlt]
      refine ⟨mulBiv acc v, ?_, ?_, ?_, ?_⟩
      · change mulBiv acc v ∈ (run l j).bind (fun w => step l (j, w))
        apply Part.mem_bind hacc
        change mulBiv acc v ∈ (L0 ((pieces l).getD j [])).map (mulBiv acc)
        rw [hget]
        exact Part.mem_map _ hv_mem
      · rw [List.take_succ_eq_append_getElem hlt, bivZ_mulBiv, Set.union_nonempty]
        change (∃ b ∈ (pieces l).take j ++ [(pieces l)[j]], (bivZ b).Infinite) ↔
          (bivZ acc).Nonempty ∨ (bivZ v).Nonempty
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
        rw [hiff, hv_inf]
      · rw [bivZ_mulBiv, Set.union_nonempty, Set.infinite_union]
        exact or_congr hni hv_ni
      · rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, bivPoly_mulBiv]
        have hdmul := MvPolynomial.totalDegree_mul (bivPoly acc) (bivPoly v)
        change 3 * (bivPoly v).totalDegree ≤ 16 * (bivPoly (pieces l)[j]).totalDegree at hv_deg
        omega
  have htot : ∀ l : Biv, ∃ out ∈ runAll l,
      ((bivZ l).Infinite ↔ (bivZ out).Nonempty) ∧
      ((bivZ out).Nonempty ↔ (bivZ out).Infinite) ∧
      (0 < (bivPoly l).totalDegree → 3 * (bivPoly out).totalDegree ≤ 16 * (bivPoly l).totalDegree) := by
    intro l
    by_cases hz : isZeroBiv l = true
    · have hsteps0 : steps l = 0 := by simp [steps, hz]
      have hmem : ([] : Biv) ∈ runAll l := by
        dsimp [runAll]
        rw [hsteps0]
        change ([] : Biv) ∈ (Part.some oneBiv).map (fun acc => cond (isZeroBiv l) ([] : Biv) acc)
        simpa [hz] using Part.mem_map (fun acc => cond (isZeroBiv l) ([] : Biv) acc) (Part.mem_some oneBiv)
      have hpoly0 : bivPoly l = 0 := (isZeroBiv_iff l).mp hz
      have hZl : bivZ l = Set.univ := by ext u; simp [bivZ, hpoly0]
      have hZnil : bivZ [] = Set.univ := by ext u; simp [bivZ, bivPoly]
      refine ⟨[], hmem, ?_, ?_, ?_⟩
      · simp [hZl, hZnil, Set.infinite_univ]
      · simp [hZnil, Set.infinite_univ]
      · simp [hpoly0]
    · have hz_f : isZeroBiv l = false := Bool.eq_false_iff.mpr hz
      have hsteps_len : steps l = (pieces l).length := by simp [steps, hz_f]
      have hqne : bivPolyQ l ≠ 0 := by
        intro hq0
        exact hz ((isZeroBiv_iff l).mpr ((bivPolyQ_eq_zero_iff l).mp hq0))
      obtain ⟨acc, hacc, hiff, hni, hdeg⟩ := hinv l hqne (pieces l).length le_rfl
      have hmem : acc ∈ runAll l := by
        dsimp [runAll]
        rw [hsteps_len]
        simpa [hz_f] using Part.mem_map (fun x => cond (isZeroBiv l) ([] : Biv) x) hacc
      rw [List.take_length] at hiff hdeg
      have hsum_deg := (hfac_spec l hqne).2.2.2
      change ((pieces l).map (fun b => (bivPoly b).totalDegree)).sum = (bivPoly l).totalDegree at hsum_deg
      rw [hsum_deg] at hdeg
      refine ⟨acc, hmem, ?_, hni, fun _ => hdeg⟩
      rw [hZ_inf_iff l hqne]
      exact hiff
  choose L hL_mem hL_spec using htot
  refine ⟨L, hrunAll_rec.of_eq_tot hL_mem, ?_⟩
  intro l
  exact hL_spec l
