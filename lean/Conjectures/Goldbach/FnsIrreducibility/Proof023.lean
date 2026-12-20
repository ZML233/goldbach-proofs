import Conjectures.Goldbach.FctCube25.PSum
import Conjectures.Goldbach.FnsIrreducibility.Proof021
import Conjectures.Goldbach.FnsIrreducibility.Proof022

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   CheapFinite with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee credit e val_two not_common f val_three)

def cheapGain (y : ℤ) (p : Nat.Primes) : ℝ :=
  3/10 * y.natAbs.factorization p.val - 1 * (if p.val = 2 then 1 else 0)
    - (11/8) * (if p.val = 3 then 1 else 0)

theorem sum_cheap (y : ℤ) :
    HasPrimeSum (cheapGain y) (3*Real.log y.natAbs/10 - 1*Real.log 2 - (11/8)*Real.log 3) := by
  rw [show 3*Real.log y.natAbs/10 = 3/10 * Real.log y.natAbs by ring]
  exact (((HasPrimeSum.factorization y.natAbs).const_mul (3/10)).sub
    (HasPrimeSum.two.const_mul (1))).sub (HasPrimeSum.three.const_mul (11/8))

private lemma eight_estimate (y : ℤ) (p : Nat.Primes) (C : ℝ)
    (H : Fin 4 → ℝ) (hs : ∑ i, H i = 3 * f p) :
    Fintype.card (Fin 4 × Bool) * cheapGain y p ≤
      4/5 * (bonus y p + 3 * (y.natAbs.factorization p.val : ℝ)) -
        ∑ i, rootLoss y p C (H i) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, cheapGain, bonus, e]
  push_cast
  by_cases h2 : p.val = 2
  · have h3 : p.val ≠ 3 := by omega
    by_cases hd : 2 ∣ y.natAbs <;> norm_num [rootLoss, h2, hd] <;> linarith
  by_cases h3 : p.val = 3
  · simp only [f, ite_eq_left h3, mul_one] at hs
    have ht : ∑ i, rootLoss y p C (H i) = 11 := by
      by_cases hc : C = 0
      · simp only [rootLoss, ite_eq_right h2, ite_eq_left h3, threeLoss, ite_eq_left hc,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, hs]
        norm_num
      · norm_num [rootLoss, h2, h3, threeLoss, hc]
    rw [ht]
    simp [h3]
    linarith
  simp [rootLoss, h2,h3]
  linarith

namespace Cover

variable {x y z : ℤ} (r : Cover y z)

theorem rootVal (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∑ i, padVal (σ (r.a i) / σ (r.b i))) = 3 * f p := by
  let t : Fin 4 → PadicAlgCl p.val := fun i => σ (r.a i) / σ (r.b i)
  have he : (∏ i, -(t i)^2) = (3:PadicAlgCl p.val)^6 := by
    have hu := congrArg σ (r.split 0)
    simp only [map_prod, zero_sub, map_neg, map_pow, map_div₀, map_add, map_one, map_mul, map_ofNat, map_zero] at hu
    change (∏ i, -(t i)^2) = _ at hu
    rw [hu]
    norm_num
  have hv := (val_three p).pow 6
  rw [← he] at hv
  have ht (i : Fin 4) : t i ≠ 0 := by
    have hne := Finset.prod_ne_zero_iff.mp hv.ne i (Finset.mem_univ _)
    intro e
    simp [e] at hne
  have aux (s : Finset (Fin 4)) :
      VExact p.val (∏ i ∈ s, -(t i)^2) (2 * ∑ i ∈ s, padVal (t i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]; exact VExact.one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add]
      simpa only [Nat.cast_ofNat] using ((vExact_padVal (ht i)).pow 2).neg.mul ih
  have eq := (aux Finset.univ).unique hv
  change (∑ i, padVal (t i)) = _
  norm_num only [Nat.cast_ofNat] at eq
  linarith

theorem totalVal (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∑ i : Fin 4 × Bool, padVal (σ (r.aa i) / σ (r.bb i))) = 6*f p := by
  have neg (a b : PadicAlgCl p.val) : padVal (-a/b) = padVal (a/b) := by
    rw [neg_div]
    simp only [padVal, norm_neg]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, aa, bb, Bool.false_eq_true, ↓reduceIte, map_neg, neg,
    Finset.sum_add_distrib, rootVal]
  ring

private lemma product_one (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∏ i, (1 - (σ (r.a i) / σ (r.b i))^2)) =
      64 * (y : PadicAlgCl p.val)^3 / (z : PadicAlgCl p.val) := by
  have he := congrArg σ (r.split 1)
  simpa only [sub_self, zero_mul, zero_add, one_pow, mul_one, ratio, map_prod, map_sub,
    map_one, map_pow, map_div₀, map_mul, map_intCast, map_ofNat] using he

private lemma pad_neg {p : Nat.Primes} (a b : PadicAlgCl p.val) :
    Shape.hex.padMin (-a) b = Shape.hex.padMin a b := by
  simp only [Shape.padMin, padVal, norm_neg]

theorem atCheapStrong (h : Frame x y z) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p ∧
          -(z.natAbs.factorization p.val : ℝ)/2 ≤ padVal (σ (r.aa i) / σ (r.bb i))) ∧
        Fintype.card (Fin 4 × Bool) * cheapGain y p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  let a : Fin 4 → PadicAlgCl p.val := fun i => σ (r.a i)
  let b : Fin 4 → PadicAlgCl p.val := fun i => σ (r.b i)

  have pairs (i : Fin 4) : CheapPair y z p (a i) (b i) := by
    apply cheapPair h p
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i)
    · simpa only [a, b, map_mul, map_pow, map_intCast] using congrArg σ (r.scale i)
    · simpa only [a, b, map_mul, map_pow, map_intCast, map_sub, map_neg, map_ofNat] using
        congrArg σ (r.scaled h i)
  unfold CheapPair at pairs
  choose d e hd he hf hh hg using pairs
  let D : Fin 4 × Bool → ℝ := fun i => if i.2 then d i.1 else e i.1
  refine ⟨D, ?_, ?_⟩
  · rintro ⟨i, u⟩
    cases u
    · simp only [aa, bb, D, Bool.false_eq_true, ↓reduceIte, map_neg]
      refine ⟨he i, (pad_neg (p := p) (a i) (b i)).trans_le (hf i), ?_⟩
      simpa only [neg_div, padVal, norm_neg, a, b] using hh i
    · exact ⟨hd i, hf i, hh i⟩

  have hcredit := credit_sum h p (fun i => a i / b i) (r.product_one p σ)
  let loss := fun (i : Fin 4) => rootLoss y p (z.natAbs.factorization p.val) (padVal (a i/b i))
  calc
    _ ≤ 4/5 * (bonus y p + 3 * (y.natAbs.factorization p.val : ℝ)) - (∑ i, loss i) :=
      eight_estimate y p _ (fun i => padVal (a i/b i)) (r.rootVal p σ)
    _ ≤ 4/5 * (∑ i, credit y p (a i / b i)) - (∑ i, loss i) := by
      linarith only [hcredit]
    _ = ∑ i, (4/5 * credit y p (a i / b i) - loss i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ ∑ i, (d i + e i + 2 * Shape.hex.padMin (a i) (b i)) :=
      Finset.sum_le_sum (fun i _ => hg i)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fintype.sum_bool]
      simp only [D, aa, bb, Bool.false_eq_true, ↓reduceIte, map_neg, a, b, pad_neg (p := p)]
      ring

theorem atCheap (h : Frame x y z) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p) ∧
        Fintype.card (Fin 4 × Bool) * cheapGain y p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  obtain ⟨d,hd,hs⟩ := r.atCheapStrong h p σ
  exact ⟨d,fun i => ⟨(hd i).1,(hd i).2.1⟩,hs⟩

end Cover

end CubeprimeHeight
end
end

/- CheapScale -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee f sum_fee)

def tightGain (y : ℤ) (p : Nat.Primes) : ℝ := cheapGain y p - f p / 48

def tightFee (z : ℤ) (p : Nat.Primes) : ℝ :=
  fee p + (z.natAbs.factorization p.val : ℝ) / 72

theorem sum_tight (y : ℤ) :
    HasPrimeSum (tightGain y)
      (3*Real.log y.natAbs/10 - 1*Real.log 2 - (11/8)*Real.log 3 - Real.log 3/48) :=
  (sum_cheap y).sub (HasPrimeSum.three.div_const 48)

theorem sum_tightFee (z : ℤ) :
    HasPrimeSum (tightFee z) (Real.log 2/2 + Real.log z.natAbs/72) :=
  sum_fee.add ((HasPrimeSum.factorization z.natAbs).div_const 72)

private theorem scale_min {p : ℕ} [Fact p.Prime] {a b u : PadicAlgCl p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u^24 = b/a) :
    u ≠ 0 ∧ Shape.hex.padMin (u*a) (u*b) = Shape.hex.padMin a b - padVal (a/b) / 36 := by
  have hn : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hu
    exact div_ne_zero hb ha hu.symm
  have va := vExact_padVal ha
  have vb := vExact_padVal hb
  have vu := vExact_padVal hn
  have he := (vu.pow 24).padVal
  rw [hu, (vb.div va).padVal, Nat.cast_ofNat] at he
  refine ⟨hn,?_⟩
  rw [Shape.padMin, Shape.padMin, (vu.mul va).padVal, (vu.mul vb).padVal,
    (va.div vb).padVal, min_add_add_left]
  norm_num only [Shape.n, Nat.cast_ofNat]
  linarith only [he]

namespace Cover

variable {x y z : ℤ} (r : Cover y z)

theorem atTight (h : Frame x y z) (u : Fin 4 × Bool → Qbar)
    (hu : ∀ i, u i ^ 24 = r.bb i / r.aa i) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (u i * r.aa i) / σ (u i * r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) ≤ tightFee z p) ∧
        Fintype.card (Fin 4 × Bool) * tightGain y p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i))) := by
  intro p σ
  obtain ⟨d,hd,hs⟩ := r.atCheapStrong h p σ
  have shifted (i : Fin 4 × Bool) : σ (u i) ≠ 0 ∧
      Shape.hex.padMin (σ (u i * r.aa i)) (σ (u i * r.bb i)) =
        Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) - padVal (σ (r.aa i) / σ (r.bb i)) / 36 := by
    rw [map_mul, map_mul]
    apply scale_min
    · apply (map_ne_zero_iff σ σ.injective).mpr
      have hn : r.a i.1 ≠ 0 := by
        intro h0
        have hsc := r.scale i.1
        rw [h0,zero_pow (by decide),zero_mul] at hsc
        exact (base_nonzero h).2 hsc.symm
      unfold aa
      split <;> simp [hn]
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i.1)
    · rw [← map_pow,hu,map_div₀]
  refine ⟨d,?_,?_⟩
  · intro i
    obtain ⟨hl,hf,hv⟩ := hd i
    obtain ⟨hne,he⟩ := shifted i
    rw [he,map_mul,map_mul,mul_div_mul_left _ _ hne]
    refine ⟨hl,?_⟩
    unfold tightFee
    linarith only [hf,hv]
  · simp_rw [fun i => (shifted i).2, ← add_sub_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, r.totalVal]
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hs ⊢
    push_cast at hs ⊢
    unfold tightGain
    linarith only [hs]

end Cover
end CubeprimeHeight
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Frame23 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal

structure Frame23 (x y z : ℤ) : Prop where
  hx : 0 < x.natAbs
  hy : 0 < y.natAbs
  hz : 0 < z.natAbs
  xy : x.natAbs.Coprime y.natAbs
  xz : x.natAbs.Coprime z.natAbs
  yz : y.natAbs.Coprime z.natAbs
  eqn : x^2 + y^3 = z
  full : Full 11 z.natAbs

theorem normalize23 {x y A : ℕ} (h : PrimitiveSum A (x^2) (y^3)) (ha : Full 11 A) :
    ∃ b c : ℤ, b.natAbs = y ∧ c.natAbs = A ∧ Frame23 x b c := by
  have hx := Nat.pos_of_ne_zero (show x ≠ 0 from fun e => by
    have := h.b_pos
    simp [e] at this)
  have hy := Nat.pos_of_ne_zero (show y ≠ 0 from fun e => by
    have := h.c_pos
    simp [e] at this)
  have xy : x.Coprime y := Nat.Coprime.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
    (dvd_pow_self _ (by decide : 3 ≠ 0)) h.bc
  have xa : x.Coprime A := Nat.Coprime.of_dvd_left (dvd_pow_self _ (by decide)) h.ab.symm
  have ya : y.Coprime A := Nat.Coprime.of_dvd_left (dvd_pow_self _ (by decide)) h.ac.symm
  have mk (b c : ℤ) (hb : b.natAbs = y) (hc : c.natAbs = A)
      (he : (x:ℤ)^2+b^3=c) : Frame23 x b c := by
    refine ⟨hx, hb.symm ▸ hy, hc.symm ▸ h.a_pos, ?_, ?_, ?_, he, ?_⟩
    · rwa [hb]
    · rwa [hc]
    · rwa [hb,hc]
    · rwa [hc]
  rcases h.eqn with e|e|e
  · exact ⟨y,A,rfl,rfl,mk _ _ rfl rfl (by exact_mod_cast e.symm)⟩
  · refine ⟨-(y:ℤ), A, Int.natAbs_neg _, rfl, mk _ _ (Int.natAbs_neg _) rfl ?_⟩
    have t : (x:ℤ)^2 = A + (y:ℤ)^3 := by exact_mod_cast e
    rw [t]
    ring
  · refine ⟨-(y:ℤ), -(A:ℤ), Int.natAbs_neg _, Int.natAbs_neg _,
      mk _ _ (Int.natAbs_neg _) (Int.natAbs_neg _) ?_⟩
    have t : (y:ℤ)^3 = A + (x:ℤ)^2 := by exact_mod_cast e
    rw [show (-(y:ℤ))^3 = -((y:ℤ)^3) by ring, t]
    ring

end CubeprimeHeight

noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (split_quartic regular regular_inv)

variable {x y z : ℤ}

theorem base_nonzero23 (h : Frame23 x y z) : (y:Qbar) ≠ 0 ∧ (z:Qbar) ≠ 0 := by
  constructor
  · exact_mod_cast Int.natAbs_pos.mp h.hy
  · exact_mod_cast Int.natAbs_pos.mp h.hz

theorem cover_exists23 (h : Frame23 x y z) : Nonempty (Cover y z) := by
  obtain ⟨T,ht⟩ := split_quartic (ratio y z)
  have nz (i : Fin 4) : T i ≠ 0 := by
    intro e
    have f := ht 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e,sub_zero])] at f
    norm_num at f
  choose t et using (fun i => IsAlgClosed.exists_pow_nat_eq (T i) (by decide : 0 < 2))
  have nt (i : Fin 4) : t i ≠ 0 := by
    intro e
    apply nz i
    rw [← et, e, zero_pow (by decide : 2 ≠ 0)]
  choose b eb using (fun i => IsAlgClosed.exists_pow_nat_eq
    ((z:Qbar) / (t i)^6) (by decide : 0 < 8))
  have hz := (base_nonzero23 h).2
  have nb (i : Fin 4) : b i ≠ 0 := by
    intro e
    have g := eb i
    rw [e, zero_pow (by decide : 8 ≠ 0)] at g
    exact div_ne_zero hz (pow_ne_zero _ (nt i)) g.symm
  refine ⟨⟨fun i => t i * b i, b, nb, fun i => ?_, fun u => ?_⟩⟩
  · rw [mul_pow, mul_assoc, ← pow_add, show 6+2 = 8 by rfl, eb,
      mul_div_cancel₀ _ (pow_ne_zero _ (nt i))]
  · simp only [mul_div_cancel_right₀ _ (nb _), et]
    exact ht u

namespace Cover
variable (r : Cover y z)

lemma scaled23 (h : Frame23 x y z) (i : Fin 4) :
    ((r.a i)^2 - (r.b i)^2) * ((r.a i)^2 - 9*(r.b i)^2)^3 =
      -64 * (y:Qbar)^3 := by
  let a := r.a i
  let b := r.b i
  have hn : b ≠ 0 := r.nb i
  have hz := (base_nonzero23 h).2
  have h1 : (a^2 - b^2) * (a^2 - 9*b^2)^3 +
      ratio y z * (a^6*b^2) = 0 := by
    calc
      _ = (((a/b)^2 - 1) * ((a/b)^2 - 9)^3 + ratio y z * ((a/b)^2)^3) * b^8 := by
        field_simp
      _ = 0 := by rw [show ((a/b)^2 - 1) * ((a/b)^2 - 9)^3 +
        ratio y z * ((a/b)^2)^3 = 0 from r.is_root i, zero_mul]
  rw [show a^6*b^2 = (z:Qbar) from r.scale i, ratio,
      div_mul_cancel₀ _ hz] at h1
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h1

end Cover

namespace Cover

variable {x y z : ℤ}

lemma envelope23 (r : Cover y z) (h : Frame23 x y z) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      ∀ i t, t^2 = (r.a i / r.b i)^2 → t ∈ R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset 2 ((r.a i / r.b i)^2)
  have cs : S.card ≤ 8 := by
    have hc : S.card ≤ (Finset.univ : Finset (Fin 4)).card * 2 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
        (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    exact hc.trans (by simp)
  have mem (t : Qbar) : t ∈ S ↔ ∃ i, t^2 = (r.a i / r.b i)^2 := by
    simp [S, Polynomial.mem_nthRootsFinset (by decide : 0 < 2)]
  have zero (t : Qbar) : t ∈ S ↔
      (t^2 - 1) * (t^2 - 9)^3 + ratio y z * (t^2)^3 = 0 := by
    rw [mem, ← r.split, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, sub_eq_zero]
  have stable (t : Qbar) (ht : t ∈ S) (σ : Qbar →+* Qbar) : σ t ∈ S := by
    rw [zero] at ht ⊢
    simpa [ratio, map_div₀, map_ofNat] using congrArg σ ht
  have nr : ratio y z ≠ 0 := by
    obtain ⟨hy,hz⟩ := base_nonzero23 h
    unfold ratio
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) hz
  have safe (t : Qbar) (ht : t ∈ S) : regular t := by
    have e := (zero t).mp ht
    refine ⟨?_,?_,?_⟩ <;> intro he <;> rw [he] at e <;> norm_num at e
    · exact nr e
    · exact nr e
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · have hcard : (S.image Inv.inv).card ≤ 8 := Finset.card_image_le.trans cs
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add cs hcard)
  · intro t ht σ
    simp only [Finset.mem_union, Finset.mem_image] at ht ⊢
    rcases ht with ht | ⟨u,hu,rfl⟩
    · exact ⟨fun _ => .inl (stable t ht σ), fun _ => .inr ⟨σ t,stable t ht σ,rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨σ u,stable u hu σ,rfl⟩, fun _ => .inl (stable u hu σ)⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with a | b
    · exact safe _ a
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp b
      exact regular_inv (safe _ hu)
  · exact fun i t he => Finset.mem_union_left _ ((mem t).mpr ⟨i,he⟩)

end Cover

end CubeprimeHeight
end

noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price (fee credit e val_two not_common)

private lemma product_value (p : Nat.Primes) (t : Fin 4 → PadicAlgCl p.val)
    (s : Finset (Fin 4)) (hne : (∏ i ∈ s, (1 - (t i)^2)) ≠ 0) :
    VExact p.val (∏ i ∈ s, (1 - (t i)^2)) (∑ i ∈ s, padVal ((t i)^2 - 1)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact VExact.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hne ⊢
    rw [Finset.sum_insert hi]
    obtain ⟨hne₁, hne₂⟩ := mul_ne_zero_iff.mp hne
    have hn : (t i)^2 - 1 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hne₁).symm
    have hv := (vExact_padVal hn).neg
    rw [neg_sub] at hv
    exact hv.mul (ih hne₂)

theorem credit_sum23 {x y z : ℤ} (h : Frame23 x y z) (p : Nat.Primes)
    (t : Fin 4 → PadicAlgCl p.val)
    (he : (∏ i, (1 - (t i)^2)) = 64 * (y : PadicAlgCl p.val)^3 /
      (z : PadicAlgCl p.val)) :
    bonus y p + 3 * (y.natAbs.factorization p.val : ℝ) ≤ ∑ i, credit y p (t i) := by
  by_cases hp : p.val ∣ y.natAbs
  · have hpz := not_common p h.yz hp
    have hY := (DegreeSix.int_exact p (X := y) rfl h.hy).val
    have hZ := (DegreeSix.int_exact p (X := z) rfl h.hz).val
    rw [Nat.factorization_eq_zero_of_not_dvd hpz, Nat.cast_zero] at hZ
    have h64 : VExact p.val (64 : PadicAlgCl p.val) (6 * e p) := by
      convert (val_two p).pow 6 using 1
      norm_num
    have hv := (h64.mul (hY.pow 3)).div hZ
    rw [← he] at hv
    have hv' := (product_value p t Finset.univ hv.ne).unique hv
    simp only [bonus,credit,ite_eq_left hp]
    rw [hv', Nat.cast_ofNat, sub_zero]
  · simp [credit, bonus, hp, Nat.factorization_eq_zero_of_not_dvd hp]

end CubeprimeHeight
end
end

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Pole23 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
noncomputable section
namespace CubeprimeHeight
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open CubeTwentyFive.Price

def deficit (C : ℝ) := max (18-C) 0

def poleSlope (p : Nat.Primes) (C : ℝ) : ℝ :=
  if p.val = 2 then 0 else (7*f p + deficit C/3) / (2*C+3*f p)

def poleLoss (p : Nat.Primes) (C h : ℝ) : ℝ :=
  2*e p + 11/4*f p + deficit C/12 + poleSlope p C*(h-3*f p/4)

private theorem slope_mul {p : Nat.Primes} {C h a : ℝ} (hC : 11 ≤ C)
    (hp : p.val ≠ 2) (ha : h-3*f p/4 = (2*C+3*f p)*a) :
    poleSlope p C*(h-3*f p/4) = (7*f p + deficit C/3)*a := by
  have hn : 2*C+3*f p ≠ 0 := by linarith [f_nonneg p]
  rw [poleSlope,ite_eq_right hp,ha,← mul_assoc,div_mul_cancel₀ _ hn]

theorem pole {p : Nat.Primes} {t : PadicAlgCl p.val}
    {h d r w C : ℝ}
    (ht : VExact p.val t h)
    (hd : VExact p.val (t^2-1) d) (hr : VExact p.val (t^2-9) r)
    (hw : VExact p.val ((t^2)^2+18*t^2-27) w)
    (hC : 11 ≤ C)
    (hA : d + 3*r = 6*e p-C+6*h) (hX : 2*w = 6*e p-C+6*h)
    {L : PadicAlgCl p.val} {l : ℝ} (hl : JExact L l (l-1))
    (eq : (t^2-1)*(t^2-9)^3 = L*(t^2)^3) :
    let c := (2/3 : ℝ) * (min h 0 + (C-6*h)/8)
    ∃ g : ℝ, Shape.hex.Local p 4 t g ∧ Shape.hex.Local p 4 (-t) g ∧
      c ≤ fee p ∧ -C/2 ≤ h ∧ -poleLoss p C h ≤ g+g+2*c := by
  intro c
  have hT : VExact p.val (t^2) (2*h) := by simpa only [Nat.cast_ofNat] using ht.pow 2
  have E := e_nonneg p
  have F := f_nonneg p
  have EF := ef_le p
  have hfee : fee p = e p / 2 := by unfold fee e; split <;> norm_num
  have alt : (h < 0 ∧ d = 2*h ∧ r = 2*h) ∨
      (f p < h ∧ d = 0 ∧ r = 2*f p) := by
    rcases lt_or_ge h 0 with h0 | h0
    · exact .inl ⟨h0,hd.unique (hT.sub_of_lt VExact.one.bound (by linarith)),
        hr.unique (hT.sub_of_lt (val_nine p).bound (by linarith))⟩
    have d0 : 0 ≤ d := hd.bound_iff.mp
      ((hT.bound.sub_min VExact.one.bound).mono (le_min (by linarith) le_rfl))
    have r0 : 0 ≤ r := hr.bound_iff.mp
      ((hT.bound.sub_min (val_nine p).bound).mono (le_min (by linarith) (by linarith)))
    have hf : f p < h := by linarith
    have rd := hd.unique (hT.sub_of_ne VExact.one (by linarith))
    have rr := hr.unique (hT.sub_of_ne (val_nine p) (by linarith))
    exact .inr ⟨hf,rd.trans (min_eq_right (by linarith)),rr.trans (min_eq_right (by linarith))⟩
  have hj := jet_plain hT hd hr hw hl eq
    (by rcases alt with ⟨_,h1,_⟩|⟨_,h1,_⟩ <;> linarith)
    (by rcases alt with ⟨_,_,h1⟩|⟨_,_,h1⟩ <;> linarith)
  let v := if h < 0 then (0:ℝ) else f p
  have hv : 0 ≤ v := by unfold v; split <;> linarith
  have hk : JExact (t^2) (2*h) (2*h-(1+v)) := by
    apply hj.mono
    rcases alt with ⟨hh,h1,h2⟩|⟨hh,h1,h2⟩ <;> unfold v <;> split <;> linarith
  have jt : JExact t h (h-((1+v)+e p)) := by
    have hh := hk.of_pow (DegreeSix.two p)
    rw [Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    rw [← sub_sub]
    exact hh
  suffices ∃ g : ℝ, g ≤ -(f p / 2) ∧
      g ≤ f p/2 - f p - (1+v+e p) + |h|/3 ∧ c ≤ e p/2 ∧
      -C/2 ≤ h ∧ -poleLoss p C h ≤ g+g+2*c by
    obtain ⟨g,hg,hg',hc,hlo,hpay⟩ := this
    have pay : g ≤ min (-Shape.hex.vd p.val)
        (Shape.hex.vd p.val - Shape.hex.wild p.val - (1+v+e p) + |h|/Shape.hex.n) := by
      change g ≤ min (-(f p/2)) (f p/2 - f p - (1+v+e p) + |h|/((3:ℕ):ℝ))
      rw [Nat.cast_ofNat]
      exact le_min hg hg'
    exact ⟨g,.inactive jt (by linarith) pay,.inactive jt.neg (by linarith) pay,
      hc.trans_eq hfee.symm,hlo,hpay⟩
  rcases alt with ⟨h0,hd',hr'⟩ | ⟨h0,hd',hr'⟩
  · have hc : c = e p/2 := by
      unfold c
      rw [min_eq_left h0.le]
      linarith
    rw [abs_of_neg h0, hc,show v = 0 from ite_eq_left h0]
    refine ⟨-3*e p/2-f p/2, by linarith, by linarith, le_rfl, by linarith, ?_⟩

    unfold poleLoss
    by_cases hp : p.val = 2
    · rw [poleSlope,ite_eq_left hp]
      linarith [show 0 ≤ deficit C from le_max_right _ _]
    · have he : e p = 0 := by simp [e,hp]
      rw [slope_mul (a := -1/4) hC hp (by linarith)]
      linarith
  · have hc : c = (e p-f p)/2 := by
      unfold c
      rw [min_eq_right (by linarith)]
      linarith
    rw [abs_of_pos (by linarith : 0 < h), hc,show v = f p from ite_eq_right (by linarith)]
    have hlt : 18-C ≤ deficit C := le_max_left _ _
    have hl : 0 ≤ deficit C := le_max_right _ _
    have hu : deficit C ≤ 7 := max_le (by linarith) (by norm_num)
    refine ⟨-4*e p/3-7*f p/6-deficit C/18, by linarith, by linarith, by linarith,
      by linarith, ?_⟩
    unfold poleLoss
    by_cases hp : p.val = 2
    · rw [poleSlope,ite_eq_left hp,show e p = 1 by simp [e,hp],show f p = 0 by simp [f,hp]]
      linarith
    · have he : e p = 0 := by simp [e,hp]
      rw [slope_mul (a := 1/12) hC hp (by linarith)]
      linarith

end CubeprimeHeight
end
end
