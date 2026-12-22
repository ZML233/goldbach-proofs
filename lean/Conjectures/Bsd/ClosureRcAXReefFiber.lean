import Mathlib

section BsdReefFiber

open scoped Classical
open Polynomial

private lemma degree_ne_zero_of_coeff_ne_zero {F : Type*} [Field F] {p : Polynomial F} {d : ℕ}
    (hd : 0 < d) (hc : p.coeff d ≠ 0) : p.degree ≠ 0 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc (Polynomial.coeff_zero d)
  rw [Polynomial.degree_eq_natDegree hp0]
  intro hdeg
  have hnat : p.natDegree = 0 := by exact_mod_cast hdeg
  exact hc (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

private lemma nsmul_neg_eq {A : Type*} [AddCommGroup A] (n : ℕ) (x : A) :
    n • (-x) = -(n • x) := by
  have h : n • (-x) + n • x = 0 := by
    rw [← nsmul_add]
    have hx : -x + x = 0 := by abel
    rw [hx, nsmul_zero]
  calc
    n • (-x) = (n • (-x) + n • x) - n • x := by abel
    _ = 0 - n • x := by rw [h]
    _ = -(n • x) := by abel

private lemma coeff_mul_of_natDegree_le {F : Type*} [Field F] {f g : Polynomial F} {a b : ℕ}
    (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  by_cases hfa : f.natDegree < a
  · have hf0 : f.coeff a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hfa
    have hfg : (f * g).natDegree < a + b :=
      lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hfg, hf0, zero_mul]
  · by_cases hgb : g.natDegree < b
    · have hg0 : g.coeff b = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgb
      have hfg : (f * g).natDegree < a + b :=
        lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hfg, hg0, mul_zero]
    · have hfa_eq : f.natDegree = a := by omega
      have hgb_eq : g.natDegree = b := by omega
      rw [← hfa_eq, ← hgb_eq, Polynomial.coeff_mul_degree_add_degree,
          Polynomial.leadingCoeff, Polynomial.leadingCoeff]

private lemma natDegree_and_leadingCoeff_of_le {F : Type*} [Field F] {p : Polynomial F}
    {d : ℕ} {c : F} (hc : c ≠ 0) (hle : p.natDegree ≤ d) (hcoeff : p.coeff d = c) :
    p.natDegree = d ∧ p.leadingCoeff = c := by
  have hge : d ≤ p.natDegree := by
    by_contra hlt
    push_neg at hlt
    exact hc (hcoeff ▸ Polynomial.coeff_eq_zero_of_natDegree_lt hlt)
  have hd : p.natDegree = d := le_antisymm hle hge
  exact ⟨hd, by rw [Polynomial.leadingCoeff, hd, hcoeff]⟩

private lemma deg_add {F : Type*} [Field F] {p q : Polynomial F} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p + q).natDegree ≤ d :=
  (Polynomial.natDegree_add_le p q).trans (max_le hp hq)

private lemma deg_sub {F : Type*} [Field F] {p q : Polynomial F} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p - q).natDegree ≤ d :=
  (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)

private lemma deg_mul {F : Type*} [Field F] {p q : Polynomial F} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) : (p * q).natDegree ≤ a + b :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)

private lemma deg_C_mul {F : Type*} [Field F] (c : F) {p : Polynomial F} {d : ℕ}
    (hp : p.natDegree ≤ d) : (C c * p).natDegree ≤ d :=
  (Polynomial.natDegree_C_mul_le c p).trans hp

private lemma deg_sq {F : Type*} [Field F] {p : Polynomial F} {d : ℕ}
    (hp : p.natDegree ≤ d) : (p ^ 2).natDegree ≤ d + d := by
  rw [sq]
  exact deg_mul hp hp

private lemma deg_X_mul {F : Type*} [Field F] {p : Polynomial F} {d : ℕ}
    (hp : p.natDegree ≤ d) : (X * p).natDegree ≤ 1 + d :=
  deg_mul Polynomial.natDegree_X_le hp

private lemma exists_quad_roots {F : Type*} [Field F] [IsAlgClosed F] (u v : F) :
    ∃ x₁ x₂ : F, x₁ * x₂ = u ∧ x₁ + x₂ = v := by
  let q : Polynomial F := X ^ 2 - C v * X + C u
  have hq2 : q.coeff 2 ≠ 0 := by
    have : q.coeff 2 = 1 := by simp [q]
    rw [this]
    exact one_ne_zero
  obtain ⟨x₁, hx₁⟩ := IsAlgClosed.exists_root q (degree_ne_zero_of_coeff_ne_zero (by omega) hq2)
  have hev : x₁ ^ 2 - v * x₁ + u = 0 := by simpa [q, Polynomial.IsRoot] using hx₁
  refine ⟨x₁, v - x₁, ?_, by ring⟩
  linear_combination -hev

private lemma exists_some_of_x {F : Type*} [Field F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (x : F) :
    ∃ (y : F) (h : E.toAffine.Nonsingular x y),
      (WeierstrassCurve.Affine.Point.some x y h : E.toAffine.Point).xRep = ![x, 1] := by
  let c₁ : F := E.a₁ * x + E.a₃
  let c₀ : F := x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
  let p : Polynomial F := X ^ 2 + C c₁ * X - C c₀
  have hp2 : p.coeff 2 ≠ 0 := by
    have : p.coeff 2 = 1 := by simp [p]
    rw [this]
    exact one_ne_zero
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p (degree_ne_zero_of_coeff_ne_zero (by omega) hp2)
  have hev : y ^ 2 + (E.a₁ * x + E.a₃) * y - (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) = 0 := by
    simpa [p, c₁, c₀, Polynomial.IsRoot] using hy
  have heq : E.toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
    linear_combination hev
  let P : E.toAffine.Point := WeierstrassCurve.Affine.Point.mk (W' := E.toAffine) heq
  have hPx : P.xRep = ![x, 1] := by
    simp [P, WeierstrassCurve.Affine.Point.mk]
  cases hP : P with
  | zero =>
    rw [hP, ← WeierstrassCurve.Affine.Point.zero_def] at hPx
    have h01 := congr_fun hPx 1
    simp at h01
  | some x' y' hns =>
    rw [hP] at hPx
    have hx' : x' = x := by
      have h00 := congr_fun hPx 0
      simpa using h00
    subst hx'
    exact ⟨y', hns, by simp⟩

private lemma exists_point_of_x {F : Type*} [Field F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (x : F) :
    ∃ P : E.toAffine.Point, P.xRep = ![x, 1] := by
  obtain ⟨y, h, hP⟩ := exists_some_of_x E x
  exact ⟨WeierstrassCurve.Affine.Point.some x y h, hP⟩

private lemma eval_addSubMap_eq {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (s₀ s₁ s₂ : F) :
    (fun i : Fin 3 => MvPolynomial.eval ![s₀, s₁, s₂] (E.addSubMap i)) =
      ![s₀ ^ 2 - E.b₄ * s₀ * s₂ - E.b₆ * s₁ * s₂ - E.b₈ * s₂ ^ 2,
        2 * s₀ * s₁ + E.b₂ * s₀ * s₂ + E.b₄ * s₁ * s₂ + E.b₆ * s₂ ^ 2,
        s₁ ^ 2 - 4 * s₀ * s₂] := by
  have hnonzero : ∀ t : F, t ≠ 0 →
      (fun i : Fin 3 => MvPolynomial.eval ![s₀, s₁, t] (E.addSubMap i)) =
        ![s₀ ^ 2 - E.b₄ * s₀ * t - E.b₆ * s₁ * t - E.b₈ * t ^ 2,
          2 * s₀ * s₁ + E.b₂ * s₀ * t + E.b₄ * s₁ * t + E.b₆ * t ^ 2,
          s₁ ^ 2 - 4 * s₀ * t] := by
    intro t ht
    obtain ⟨x₁, x₂, hmul, hadd⟩ := exists_quad_roots (s₀ / t) (s₁ / t)
    obtain ⟨y₁, h₁, _⟩ := exists_some_of_x E x₁
    obtain ⟨y₂, h₂, _⟩ := exists_some_of_x E x₂
    let P₁ : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x₁ y₁ h₁
    let P₂ : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
    have hvec : (![s₀, s₁, t] : Fin 3 → F) = t • (P₁.sym2x P₂) := by
      ext j
      fin_cases j
      · simp [P₁, P₂, WeierstrassCurve.Affine.Point.sym2x_some_some, hmul, mul_div_cancel₀ _ ht]
      · simp [P₁, P₂, WeierstrassCurve.Affine.Point.sym2x_some_some, hadd, mul_div_cancel₀ _ ht]
      · simp [P₁, P₂, WeierstrassCurve.Affine.Point.sym2x_some_some]
    have hss := WeierstrassCurve.Affine.Point.addSubMap_sym2x_some_some (W := E.toAffine) h₁ h₂
    ext i
    rw [hvec, (E.isHomogeneous_addSubMap i).eval_smul]
    have hi := congr_fun hss i
    dsimp only [P₁, P₂]
    change t ^ 2 *
      MvPolynomial.eval
        ((WeierstrassCurve.Affine.Point.some x₁ y₁ h₁).sym2x
          (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂))
        (E.toAffine.addSubMap i) = _
    rw [hi]
    fin_cases i
    · simp only [Matrix.cons_val_zero]
      change t ^ 2 * ((x₁ * x₂) ^ 2 - E.b₄ * (x₁ * x₂) - E.b₆ * (x₁ + x₂) - E.b₈) =
        s₀ ^ 2 - E.b₄ * s₀ * t - E.b₆ * s₁ * t - E.b₈ * t ^ 2
      rw [hmul, hadd]
      field_simp [ht]
    · simp only [Matrix.cons_val_one, Matrix.head_cons]
      change t ^ 2 * (2 * (x₁ + x₂) * (x₁ * x₂) + E.b₂ * (x₁ * x₂) + E.b₄ * (x₁ + x₂) + E.b₆) =
        2 * s₀ * s₁ + E.b₂ * s₀ * t + E.b₄ * s₁ * t + E.b₆ * t ^ 2
      rw [hmul, hadd]
      field_simp [ht]
    · have hsub_sq : (x₁ - x₂) ^ 2 = (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) := by ring
      change t ^ 2 * (x₁ - x₂) ^ 2 = s₁ ^ 2 - 4 * s₀ * t
      rw [hsub_sq, hmul, hadd]
      field_simp [ht]
  by_cases hs₂ : s₂ ≠ 0
  · exact hnonzero s₂ hs₂
  · push_neg at hs₂
    subst hs₂
    ext i
    let liftMap : MvPolynomial (Fin 3) F →+* Polynomial F :=
      (MvPolynomial.aeval ![Polynomial.C s₀, Polynomial.C s₁, Polynomial.X]).toRingHom
    have hlift_eval : ∀ (q : MvPolynomial (Fin 3) F) (t : F),
        (liftMap q).eval t = MvPolynomial.eval ![s₀, s₁, t] q := by
      intro q t
      let f₁ : MvPolynomial (Fin 3) F →+* F := (Polynomial.evalRingHom t).comp liftMap
      let f₂ : MvPolynomial (Fin 3) F →+* F := MvPolynomial.eval ![s₀, s₁, t]
      have hf : f₁ = f₂ := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [f₁, f₂, liftMap]
        · intro j; fin_cases j <;> simp [f₁, f₂, liftMap]
      exact RingHom.congr_fun hf q
    let rhsPoly : Fin 3 → Polynomial F :=
      ![C s₀ ^ 2 - C E.b₄ * C s₀ * X - C E.b₆ * C s₁ * X - C E.b₈ * X ^ 2,
        C 2 * C s₀ * C s₁ + C E.b₂ * C s₀ * X + C E.b₄ * C s₁ * X + C E.b₆ * X ^ 2,
        C s₁ ^ 2 - C 4 * C s₀ * X]
    let D : Polynomial F := liftMap (E.addSubMap i) - rhsPoly i
    have hD_root : ∀ t : F, t ≠ 0 → D.IsRoot t := by
      intro t ht
      rw [Polynomial.IsRoot, Polynomial.eval_sub, hlift_eval]
      have hti := congr_fun (hnonzero t ht) i
      rw [hti]
      fin_cases i <;> simp [rhsPoly] <;> ring
    have hinf : ({t : F | D.IsRoot t}).Infinite := by
      refine Set.Infinite.mono ?_ (Set.infinite_univ.diff (Set.finite_singleton (0 : F)))
      intro t ht
      exact hD_root t (by simpa using ht.2)
    have hD0 : D = 0 := Polynomial.eq_zero_of_infinite_isRoot D hinf
    have hev0 : D.eval 0 = 0 := by simp [hD0]
    rw [Polynomial.eval_sub, hlift_eval] at hev0
    have heq0 : MvPolynomial.eval ![s₀, s₁, 0] (E.addSubMap i) = (rhsPoly i).eval 0 :=
      sub_eq_zero.mp hev0
    rw [heq0]
    fin_cases i <;> simp [rhsPoly]

private noncomputable def mulPoly {F : Type*} [Field F] (E : WeierstrassCurve F) :
    ℕ → Polynomial F × Polynomial F
  | 0 => (1, 0)
  | 1 => (X, 1)
  | n + 2 =>
    if (n + 2) % 2 = 0 then
      let k := (n + 2) / 2
      let Pk := mulPoly E k
      let s₀ := Pk.1 ^ 2
      let s₁ := C 2 * Pk.1 * Pk.2
      let s₂ := Pk.2 ^ 2
      (s₀ ^ 2 - C E.b₄ * s₀ * s₂ - C E.b₆ * s₁ * s₂ - C E.b₈ * s₂ ^ 2,
       C 2 * s₀ * s₁ + C E.b₂ * s₀ * s₂ + C E.b₄ * s₁ * s₂ + C E.b₆ * s₂ ^ 2)
    else
      let k := (n + 2) / 2
      let Pk1 := mulPoly E (k + 1)
      let Pk := mulPoly E k
      let s₀ := Pk1.1 * Pk.1
      let s₁ := Pk1.1 * Pk.2 + Pk1.2 * Pk.1
      let s₂ := Pk1.2 * Pk.2
      let Bm := s₁ ^ 2 - C 4 * s₀ * s₂
      let Am :=
        (C 2 * s₀ * s₁ + C E.b₂ * s₀ * s₂ + C E.b₄ * s₁ * s₂ + C E.b₆ * s₂ ^ 2) - X * Bm
      (Am, Bm)
termination_by n => n
decreasing_by all_goals omega

private lemma mulPoly_zero {F : Type*} [Field F] (E : WeierstrassCurve F) :
    mulPoly E 0 = (1, 0) := by
  rw [mulPoly]

private lemma mulPoly_one {F : Type*} [Field F] (E : WeierstrassCurve F) :
    mulPoly E 1 = (X, 1) := by
  rw [mulPoly]

private lemma mulPoly_add_two_even {F : Type*} [Field F] (E : WeierstrassCurve F)
    (n : ℕ) (hm : (n + 2) % 2 = 0) :
    mulPoly E (n + 2) =
      let k := (n + 2) / 2
      let Pk := mulPoly E k
      let s₀ := Pk.1 ^ 2
      let s₁ := C 2 * Pk.1 * Pk.2
      let s₂ := Pk.2 ^ 2
      (s₀ ^ 2 - C E.b₄ * s₀ * s₂ - C E.b₆ * s₁ * s₂ - C E.b₈ * s₂ ^ 2,
       C 2 * s₀ * s₁ + C E.b₂ * s₀ * s₂ + C E.b₄ * s₁ * s₂ + C E.b₆ * s₂ ^ 2) := by
  rw [mulPoly, if_pos hm]

private lemma mulPoly_add_two_odd {F : Type*} [Field F] (E : WeierstrassCurve F)
    (n : ℕ) (hm : ¬ (n + 2) % 2 = 0) :
    mulPoly E (n + 2) =
      let k := (n + 2) / 2
      let Pk1 := mulPoly E (k + 1)
      let Pk := mulPoly E k
      let s₀ := Pk1.1 * Pk.1
      let s₁ := Pk1.1 * Pk.2 + Pk1.2 * Pk.1
      let s₂ := Pk1.2 * Pk.2
      let Bm := s₁ ^ 2 - C 4 * s₀ * s₂
      let Am :=
        (C 2 * s₀ * s₁ + C E.b₂ * s₀ * s₂ + C E.b₄ * s₁ * s₂ + C E.b₆ * s₂ ^ 2) - X * Bm
      (Am, Bm) := by
  rw [mulPoly, if_neg hm]

private lemma xRep_nsmul_mulPoly {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (n : ℕ) (P : E.toAffine.Point) (x : F)
    (hP : P.xRep = ![x, 1]) :
    ∃ t : F, t ≠ 0 ∧ t • (n • P).xRep = ![(mulPoly E n).1.eval x, (mulPoly E n).2.eval x] := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      refine ⟨1, one_ne_zero, ?_⟩
      ext i
      fin_cases i <;> simp [mulPoly_zero]
    | 1 =>
      refine ⟨1, one_ne_zero, ?_⟩
      ext i
      fin_cases i <;> simp [mulPoly_one, hP]
    | n + 2 =>
      by_cases hm : (n + 2) % 2 = 0
      · let k := (n + 2) / 2
        have hk_lt : k < n + 2 := by omega
        have hk_add : k + k = n + 2 := by omega
        obtain ⟨tk, htk0, htk⟩ := ih k hk_lt
        let Q₁ := k • P
        have hQ₁0 : tk * Q₁.xRep 0 = (mulPoly E k).1.eval x := by
          simpa [Q₁] using congr_fun htk 0
        have hQ₁1 : tk * Q₁.xRep 1 = (mulPoly E k).2.eval x := by
          simpa [Q₁] using congr_fun htk 1
        let s₀ := (mulPoly E k).1.eval x ^ 2
        let s₁ := 2 * (mulPoly E k).1.eval x * (mulPoly E k).2.eval x
        let s₂ := (mulPoly E k).2.eval x ^ 2
        have hsym : (tk ^ 2) • (Q₁.sym2x Q₁) = ![s₀, s₁, s₂] := by
          ext j
          fin_cases j
          · rw [Pi.smul_apply, WeierstrassCurve.Affine.Point.sym2x_eq]
            change tk ^ 2 * (Q₁.xRep 0 * Q₁.xRep 0) = s₀
            simp only [s₀, ← hQ₁0]
            ring
          · rw [Pi.smul_apply, WeierstrassCurve.Affine.Point.sym2x_eq]
            change tk ^ 2 * (Q₁.xRep 0 * Q₁.xRep 1 + Q₁.xRep 1 * Q₁.xRep 0) = s₁
            simp only [s₁, ← hQ₁0, ← hQ₁1]
            ring
          · rw [Pi.smul_apply, WeierstrassCurve.Affine.Point.sym2x_eq]
            change tk ^ 2 * (Q₁.xRep 1 * Q₁.xRep 1) = s₂
            simp only [s₂, ← hQ₁1]
            ring
        obtain ⟨t₀, ht₀0, ht₀⟩ :=
          WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x (W := E.toAffine) Q₁ Q₁
        have hQadd : Q₁ + Q₁ = (n + 2) • P := by
          dsimp [Q₁]
          rw [← add_nsmul, hk_add]
        have hQsub : Q₁ - Q₁ = 0 := sub_self Q₁
        rw [hQadd, hQsub] at ht₀
        have heval := eval_addSubMap_eq E s₀ s₁ s₂
        refine ⟨tk ^ 4 * t₀, mul_ne_zero (pow_ne_zero 4 htk0) ht₀0, ?_⟩
        have hstep : ∀ i : Fin 3,
            (tk ^ 4 * t₀) * (((n + 2) • P).sym2x 0 i) =
              MvPolynomial.eval ![s₀, s₁, s₂] (E.addSubMap i) := by
          intro i
          rw [← hsym, (E.isHomogeneous_addSubMap i).eval_smul]
          have hi := congr_fun ht₀ i
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          rw [mul_assoc]
          change tk ^ 4 * (t₀ * (((n + 2) • P).sym2x 0 i)) =
            (tk ^ 2) ^ 2 * MvPolynomial.eval (Q₁.sym2x Q₁) (E.toAffine.addSubMap i)
          rw [hi]
          ring
        rw [mulPoly_add_two_even E n hm]
        ext j
        fin_cases j
        · have h0 := hstep 0
          rw [congr_fun heval 0] at h0
          simp only [WeierstrassCurve.Affine.Point.sym2x_eq,
            WeierstrassCurve.Affine.Point.xRep_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, mul_one] at h0
          change (tk ^ 4 * t₀) * ((n + 2) • P).xRep 0 =
            (((mulPoly E k).1 ^ 2) ^ 2 -
              C E.b₄ * ((mulPoly E k).1 ^ 2) * ((mulPoly E k).2 ^ 2) -
              C E.b₆ * (C 2 * (mulPoly E k).1 * (mulPoly E k).2) * ((mulPoly E k).2 ^ 2) -
              C E.b₈ * ((mulPoly E k).2 ^ 2) ^ 2).eval x
          rw [h0]
          simp only [s₀, s₁, s₂, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
        · have h1 := hstep 1
          rw [congr_fun heval 1] at h1
          simp only [WeierstrassCurve.Affine.Point.sym2x_eq,
            WeierstrassCurve.Affine.Point.xRep_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, mul_zero, mul_one, zero_add] at h1
          change (tk ^ 4 * t₀) * ((n + 2) • P).xRep 1 =
            (C 2 * ((mulPoly E k).1 ^ 2) * (C 2 * (mulPoly E k).1 * (mulPoly E k).2) +
              C E.b₂ * ((mulPoly E k).1 ^ 2) * ((mulPoly E k).2 ^ 2) +
              C E.b₄ * (C 2 * (mulPoly E k).1 * (mulPoly E k).2) * ((mulPoly E k).2 ^ 2) +
              C E.b₆ * ((mulPoly E k).2 ^ 2) ^ 2).eval x
          rw [h1]
          simp only [s₀, s₁, s₂, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
      · let k := (n + 2) / 2
        have hk1_lt : k + 1 < n + 2 := by omega
        have hk_lt : k < n + 2 := by omega
        have hk_add : (k + 1) + k = n + 2 := by omega
        obtain ⟨tk1, htk10, htk1⟩ := ih (k + 1) hk1_lt
        obtain ⟨tk, htk0, htk⟩ := ih k hk_lt
        let Q₁ := (k + 1) • P
        let Q₂ := k • P
        have hQ₁0 : tk1 * Q₁.xRep 0 = (mulPoly E (k + 1)).1.eval x := by
          simpa [Q₁] using congr_fun htk1 0
        have hQ₁1 : tk1 * Q₁.xRep 1 = (mulPoly E (k + 1)).2.eval x := by
          simpa [Q₁] using congr_fun htk1 1
        have hQ₂0 : tk * Q₂.xRep 0 = (mulPoly E k).1.eval x := by
          simpa [Q₂] using congr_fun htk 0
        have hQ₂1 : tk * Q₂.xRep 1 = (mulPoly E k).2.eval x := by
          simpa [Q₂] using congr_fun htk 1
        let s₀ := (mulPoly E (k + 1)).1.eval x * (mulPoly E k).1.eval x
        let s₁ := (mulPoly E (k + 1)).1.eval x * (mulPoly E k).2.eval x +
                  (mulPoly E (k + 1)).2.eval x * (mulPoly E k).1.eval x
        let s₂ := (mulPoly E (k + 1)).2.eval x * (mulPoly E k).2.eval x
        have hsym : (tk1 * tk) • (Q₁.sym2x Q₂) = ![s₀, s₁, s₂] := by
          ext j
          fin_cases j
          · rw [Pi.smul_apply, WeierstrassCurve.Affine.Point.sym2x_eq]
            change (tk1 * tk) * (Q₁.xRep 0 * Q₂.xRep 0) = s₀
            simp only [s₀, ← hQ₁0, ← hQ₂0]
            ring
          · rw [Pi.smul_apply, WeierstrassCurve.Affine.Point.sym2x_eq]
            change (tk1 * tk) * (Q₁.xRep 0 * Q₂.xRep 1 + Q₁.xRep 1 * Q₂.xRep 0) = s₁
            simp only [s₁, ← hQ₁0, ← hQ₁1, ← hQ₂0, ← hQ₂1]
            ring
          · rw [Pi.smul_apply, WeierstrassCurve.Affine.Point.sym2x_eq]
            change (tk1 * tk) * (Q₁.xRep 1 * Q₂.xRep 1) = s₂
            simp only [s₂, ← hQ₁1, ← hQ₂1]
            ring
        obtain ⟨t₀, ht₀0, ht₀⟩ :=
          WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x (W := E.toAffine) Q₁ Q₂
        have hQadd : Q₁ + Q₂ = (n + 2) • P := by
          dsimp [Q₁, Q₂]
          rw [← add_nsmul, hk_add]
        have hQsub : Q₁ - Q₂ = P := by
          dsimp [Q₁, Q₂]
          rw [add_nsmul, one_nsmul]
          abel
        rw [hQadd, hQsub] at ht₀
        have heval := eval_addSubMap_eq E s₀ s₁ s₂
        let t := (tk1 * tk) ^ 2 * t₀
        have ht_ne : t ≠ 0 := mul_ne_zero (pow_ne_zero 2 (mul_ne_zero htk10 htk0)) ht₀0
        refine ⟨t, ht_ne, ?_⟩
        have hstep : ∀ i : Fin 3,
            t * (((n + 2) • P).sym2x P i) =
              MvPolynomial.eval ![s₀, s₁, s₂] (E.addSubMap i) := by
          intro i
          rw [← hsym, (E.isHomogeneous_addSubMap i).eval_smul]
          have hi := congr_fun ht₀ i
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          dsimp only [t]
          rw [mul_assoc]
          change (tk1 * tk) ^ 2 * (t₀ * (((n + 2) • P).sym2x P i)) =
            (tk1 * tk) ^ 2 * MvPolynomial.eval (Q₁.sym2x Q₂) (E.toAffine.addSubMap i)
          rw [hi]
        have h1 := hstep 1
        rw [congr_fun heval 1] at h1
        have h2 := hstep 2
        rw [congr_fun heval 2] at h2
        have hsym1 : (((n + 2) • P).sym2x P) 1 = ((n + 2) • P).xRep 0 + ((n + 2) • P).xRep 1 * x := by
          simp [WeierstrassCurve.Affine.Point.sym2x_eq, hP]
        have hsym2 : (((n + 2) • P).sym2x P) 2 = ((n + 2) • P).xRep 1 := by
          rw [WeierstrassCurve.Affine.Point.sym2x_eq]
          change ((n + 2) • P).xRep 1 * P.xRep 1 = ((n + 2) • P).xRep 1
          rw [hP]
          simp
        rw [hsym1] at h1
        rw [hsym2] at h2
        rw [mulPoly_add_two_odd E n hm]
        ext j
        fin_cases j
        · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          simp only [k, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          change t * ((n + 2) • P).xRep 0 =
            (2 * s₀ * s₁ + E.b₂ * s₀ * s₂ + E.b₄ * s₁ * s₂ + E.b₆ * s₂ ^ 2) -
              x * (s₁ ^ 2 - 4 * s₀ * s₂)
          have h2' : s₁ ^ 2 - 4 * s₀ * s₂ = t * ((n + 2) • P).xRep 1 := by
            simpa using h2.symm
          have h1' : 2 * s₀ * s₁ + E.b₂ * s₀ * s₂ + E.b₄ * s₁ * s₂ + E.b₆ * s₂ ^ 2 =
              t * (((n + 2) • P).xRep 0 + ((n + 2) • P).xRep 1 * x) := by
            simpa using h1.symm
          rw [h1', h2']
          ring
        · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.head_cons]
          simp only [k, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_C]
          change t * ((n + 2) • P).xRep 1 = s₁ ^ 2 - 4 * s₀ * s₂
          exact h2

private lemma mulPoly_not_both_zero {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (n : ℕ) (x : F) :
    ¬ ((mulPoly E n).1.eval x = 0 ∧ (mulPoly E n).2.eval x = 0) := by
  rintro ⟨hA, hB⟩
  obtain ⟨P, hP⟩ := exists_point_of_x E x
  obtain ⟨t, ht0, ht⟩ := xRep_nsmul_mulPoly E n P x hP
  rw [hA, hB] at ht
  have hzero : (n • P).xRep = 0 := by
    ext i
    have hi := congr_fun ht i
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply] at hi ⊢ <;>
      exact (mul_eq_zero.mp hi).resolve_left ht0
  exact WeierstrassCurve.Affine.Point.xRep_ne_zero (n • P) hzero

private lemma mulPoly_deg_lead {F : Type*} [Field F] [CharZero F] (E : WeierstrassCurve F)
    (n : ℕ) (hn : 1 ≤ n) :
    (mulPoly E n).1.natDegree = n ^ 2 ∧
    (mulPoly E n).1.leadingCoeff = 1 ∧
    (mulPoly E n).2.natDegree = n ^ 2 - 1 ∧
    (mulPoly E n).2.leadingCoeff = (n ^ 2 : F) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 =>
      simp [mulPoly_one, Polynomial.leadingCoeff]
    | n + 2 =>
      by_cases hm : (n + 2) % 2 = 0
      · let k := (n + 2) / 2
        have hk_ge : 1 ≤ k := by omega
        have hk_lt : k < n + 2 := by omega
        have hm_eq : n + 2 = 2 * k := by omega
        have hk2_ge : 1 ≤ k ^ 2 := by nlinarith
        obtain ⟨hAd, hAl, hBd, hBl⟩ := ih k hk_lt hk_ge
        let Ak := (mulPoly E k).1
        let Bk := (mulPoly E k).2
        have hAc : Ak.coeff (k ^ 2) = 1 := by
          rw [← hAd, ← Polynomial.leadingCoeff, hAl]
        have hBc : Bk.coeff (k ^ 2 - 1) = (k ^ 2 : F) := by
          rw [← hBd, ← Polynomial.leadingCoeff, hBl]
        have hAle : Ak.natDegree ≤ k ^ 2 := le_of_eq hAd
        have hBle : Bk.natDegree ≤ k ^ 2 - 1 := le_of_eq hBd
        let s₀ := Ak ^ 2
        let s₁ := C 2 * Ak * Bk
        let s₂ := Bk ^ 2
        have hs₀_le : s₀.natDegree ≤ 2 * k ^ 2 :=
          (deg_sq hAle).trans (by omega)
        have hs₀_c : s₀.coeff (2 * k ^ 2) = 1 := by
          have hidx : 2 * k ^ 2 = k ^ 2 + k ^ 2 := by omega
          rw [hidx]
          dsimp [s₀]
          rw [sq, coeff_mul_of_natDegree_le hAle hAle, hAc, mul_one]
        have hs₁_le : s₁.natDegree ≤ 2 * k ^ 2 - 1 :=
          (deg_mul (deg_C_mul 2 hAle) hBle).trans (by omega)
        have hs₁_c : s₁.coeff (2 * k ^ 2 - 1) = 2 * (k ^ 2 : F) := by
          have hidx : 2 * k ^ 2 - 1 = k ^ 2 + (k ^ 2 - 1) := by omega
          rw [hidx]
          dsimp [s₁]
          rw [coeff_mul_of_natDegree_le (deg_C_mul 2 hAle) hBle, Polynomial.coeff_C_mul, hAc, hBc]
          ring
        have hs₂_le : s₂.natDegree ≤ 2 * (k ^ 2 - 1) :=
          (deg_sq hBle).trans (by omega)
        let Am := s₀ ^ 2 - C E.b₄ * s₀ * s₂ - C E.b₆ * s₁ * s₂ - C E.b₈ * s₂ ^ 2
        let Bm := C 2 * s₀ * s₁ + C E.b₂ * s₀ * s₂ + C E.b₄ * s₁ * s₂ + C E.b₆ * s₂ ^ 2
        have hd_m2 : (n + 2) ^ 2 = 4 * k ^ 2 := by rw [hm_eq]; ring
        have hAm_t1 : (s₀ ^ 2).natDegree ≤ 4 * k ^ 2 :=
          (deg_sq hs₀_le).trans (by omega)
        have hAm_t2 : (C E.b₄ * s₀ * s₂).natDegree ≤ 4 * k ^ 2 - 2 :=
          (deg_mul (deg_C_mul E.b₄ hs₀_le) hs₂_le).trans (by omega)
        have hAm_t3 : (C E.b₆ * s₁ * s₂).natDegree ≤ 4 * k ^ 2 - 3 :=
          (deg_mul (deg_C_mul E.b₆ hs₁_le) hs₂_le).trans (by omega)
        have hAm_t4 : (C E.b₈ * s₂ ^ 2).natDegree ≤ 4 * (k ^ 2 - 1) :=
          (deg_C_mul E.b₈ (deg_sq hs₂_le)).trans (by omega)
        have hAm_le : Am.natDegree ≤ (n + 2) ^ 2 := by
          rw [hd_m2]
          exact deg_sub (deg_sub (deg_sub hAm_t1 (hAm_t2.trans (by omega)))
            (hAm_t3.trans (by omega))) (hAm_t4.trans (by omega))
        have hAm_c : Am.coeff ((n + 2) ^ 2) = 1 := by
          rw [hd_m2]
          simp only [Am, Polynomial.coeff_sub]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hAm_t2 (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hAm_t3 (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hAm_t4 (by omega))]
          have hidx : 4 * k ^ 2 = 2 * k ^ 2 + 2 * k ^ 2 := by omega
          rw [hidx, sq, coeff_mul_of_natDegree_le hs₀_le hs₀_le, hs₀_c]
          ring
        have hBm_t1 : (C 2 * s₀ * s₁).natDegree ≤ 4 * k ^ 2 - 1 :=
          (deg_mul (deg_C_mul 2 hs₀_le) hs₁_le).trans (by omega)
        have hBm_t2 : (C E.b₂ * s₀ * s₂).natDegree ≤ 4 * k ^ 2 - 2 :=
          (deg_mul (deg_C_mul E.b₂ hs₀_le) hs₂_le).trans (by omega)
        have hBm_t3 : (C E.b₄ * s₁ * s₂).natDegree ≤ 4 * k ^ 2 - 3 :=
          (deg_mul (deg_C_mul E.b₄ hs₁_le) hs₂_le).trans (by omega)
        have hBm_t4 : (C E.b₆ * s₂ ^ 2).natDegree ≤ 4 * (k ^ 2 - 1) :=
          (deg_C_mul E.b₆ (deg_sq hs₂_le)).trans (by omega)
        have hBm_le : Bm.natDegree ≤ (n + 2) ^ 2 - 1 := by
          rw [hd_m2]
          exact deg_add (deg_add (deg_add hBm_t1 (hBm_t2.trans (by omega)))
            (hBm_t3.trans (by omega))) (hBm_t4.trans (by omega))
        have hBm_c : Bm.coeff ((n + 2) ^ 2 - 1) = ((n + 2 : ℕ) : F) ^ 2 := by
          rw [hd_m2]
          simp only [Bm, Polynomial.coeff_add]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBm_t2 (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBm_t3 (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBm_t4 (by omega))]
          have hidx : 4 * k ^ 2 - 1 = 2 * k ^ 2 + (2 * k ^ 2 - 1) := by omega
          rw [hidx, coeff_mul_of_natDegree_le (deg_C_mul 2 hs₀_le) hs₁_le,
              Polynomial.coeff_C_mul, hs₀_c, hs₁_c, hm_eq]
          push_cast
          ring
        have hAm_res := natDegree_and_leadingCoeff_of_le one_ne_zero hAm_le hAm_c
        have hBm_ne : ((n + 2 : ℕ) : F) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (by exact_mod_cast (show n + 2 ≠ 0 by omega))
        have hBm_res := natDegree_and_leadingCoeff_of_le hBm_ne hBm_le hBm_c
        have heq_mp : mulPoly E (n + 2) = (Am, Bm) := mulPoly_add_two_even E n hm
        rw [heq_mp]
        exact ⟨hAm_res.1, hAm_res.2, hBm_res.1, hBm_res.2⟩
      · let k := (n + 2) / 2
        have hk_ge : 1 ≤ k := by omega
        have hk_lt : k < n + 2 := by omega
        have hk1_lt : k + 1 < n + 2 := by omega
        have hm_eq : n + 2 = 2 * k + 1 := by omega
        have hk2_ge : 1 ≤ k ^ 2 := by nlinarith
        obtain ⟨hAd1, hAl1, hBd1, hBl1⟩ := ih (k + 1) hk1_lt (by omega)
        obtain ⟨hAd, hAl, hBd, hBl⟩ := ih k hk_lt hk_ge
        let Ak1 := (mulPoly E (k + 1)).1
        let Bk1 := (mulPoly E (k + 1)).2
        let Ak := (mulPoly E k).1
        let Bk := (mulPoly E k).2
        have hAc1 : Ak1.coeff ((k + 1) ^ 2) = 1 := by
          rw [← hAd1, ← Polynomial.leadingCoeff, hAl1]
        have hBc1 : Bk1.coeff ((k + 1) ^ 2 - 1) = ((k + 1) ^ 2 : F) := by
          rw [← hBd1, ← Polynomial.leadingCoeff, hBl1]
          push_cast
          rfl
        have hAc : Ak.coeff (k ^ 2) = 1 := by
          rw [← hAd, ← Polynomial.leadingCoeff, hAl]
        have hBc : Bk.coeff (k ^ 2 - 1) = (k ^ 2 : F) := by
          rw [← hBd, ← Polynomial.leadingCoeff, hBl]
        have hAle1 : Ak1.natDegree ≤ (k + 1) ^ 2 := le_of_eq hAd1
        have hBle1 : Bk1.natDegree ≤ (k + 1) ^ 2 - 1 := le_of_eq hBd1
        have hAle : Ak.natDegree ≤ k ^ 2 := le_of_eq hAd
        have hBle : Bk.natDegree ≤ k ^ 2 - 1 := le_of_eq hBd
        let D := 2 * k ^ 2 + 2 * k
        have hD_ge : 4 ≤ D := by dsimp [D]; omega
        let s₀ := Ak1 * Ak
        let s₁ := Ak1 * Bk + Bk1 * Ak
        let s₂ := Bk1 * Bk
        have hs₀_le : s₀.natDegree ≤ D + 1 := by
          have hEq : (k + 1) ^ 2 + k ^ 2 = D + 1 := by dsimp [D]; ring
          exact (deg_mul hAle1 hAle).trans (le_of_eq hEq)
        have hs₀_c : s₀.coeff (D + 1) = 1 := by
          have hidx : D + 1 = (k + 1) ^ 2 + k ^ 2 := by dsimp [D]; ring
          rw [hidx]
          dsimp [s₀]
          rw [coeff_mul_of_natDegree_le hAle1 hAle, hAc1, hAc, mul_one]
        have hs₁a_le : (Ak1 * Bk).natDegree ≤ D := by
          have hEq : (k + 1) ^ 2 + (k ^ 2 - 1) = D := by
            have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
            dsimp [D]; omega
          exact (deg_mul hAle1 hBle).trans (le_of_eq hEq)
        have hs₁b_le : (Bk1 * Ak).natDegree ≤ D := by
          have hEq : ((k + 1) ^ 2 - 1) + k ^ 2 = D := by
            have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
            dsimp [D]; omega
          exact (deg_mul hBle1 hAle).trans (le_of_eq hEq)
        have hs₁_le : s₁.natDegree ≤ D := deg_add hs₁a_le hs₁b_le
        have hs₁_c : s₁.coeff D = (k ^ 2 : F) + ((k + 1) ^ 2 : F) := by
          simp only [s₁, Polynomial.coeff_add]
          have hidx1 : D = (k + 1) ^ 2 + (k ^ 2 - 1) := by
            have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
            dsimp [D]; omega
          have hidx2 : D = ((k + 1) ^ 2 - 1) + k ^ 2 := by
            have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
            dsimp [D]; omega
          have hc1 : (Ak1 * Bk).coeff D = (k ^ 2 : F) := by
            rw [hidx1, coeff_mul_of_natDegree_le hAle1 hBle, hAc1, hBc, one_mul]
          have hc2 : (Bk1 * Ak).coeff D = ((k + 1) ^ 2 : F) := by
            rw [hidx2, coeff_mul_of_natDegree_le hBle1 hAle, hBc1, hAc, mul_one]
          rw [hc1, hc2]
        have hs₂_le : s₂.natDegree ≤ D - 1 := by
          have hEq : ((k + 1) ^ 2 - 1) + (k ^ 2 - 1) = D - 1 := by
            have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
            dsimp [D]; omega
          exact (deg_mul hBle1 hBle).trans (le_of_eq hEq)
        have hs₂_c : s₂.coeff (D - 1) = ((k + 1) ^ 2 : F) * (k ^ 2 : F) := by
          have hidx : D - 1 = ((k + 1) ^ 2 - 1) + (k ^ 2 - 1) := by
            have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
            dsimp [D]; omega
          rw [hidx]
          dsimp [s₂]
          rw [coeff_mul_of_natDegree_le hBle1 hBle, hBc1, hBc]
        let Bm := s₁ ^ 2 - C 4 * s₀ * s₂
        let φ₁ := C 2 * s₀ * s₁ + C E.b₂ * s₀ * s₂ + C E.b₄ * s₁ * s₂ + C E.b₆ * s₂ ^ 2
        let Am := φ₁ - X * Bm
        have hd_m2 : (n + 2) ^ 2 = 2 * D + 1 := by
          rw [hm_eq]; dsimp [D]; ring
        have hd_m2_sub : (n + 2) ^ 2 - 1 = 2 * D := by omega
        have hBm_t1 : (s₁ ^ 2).natDegree ≤ 2 * D :=
          (deg_sq hs₁_le).trans (by omega)
        have hBm_t2 : (C 4 * s₀ * s₂).natDegree ≤ 2 * D :=
          (deg_mul (deg_C_mul 4 hs₀_le) hs₂_le).trans (by omega)
        have hBm_le : Bm.natDegree ≤ (n + 2) ^ 2 - 1 := by
          rw [hd_m2_sub]
          exact deg_sub hBm_t1 hBm_t2
        have hBm_c : Bm.coeff ((n + 2) ^ 2 - 1) = ((n + 2 : ℕ) : F) ^ 2 := by
          rw [hd_m2_sub]
          simp only [Bm, Polynomial.coeff_sub]
          have hc1 : (s₁ ^ 2).coeff (2 * D) = ((k ^ 2 : F) + ((k + 1) ^ 2 : F)) ^ 2 := by
            have hidx : 2 * D = D + D := by omega
            rw [hidx, sq s₁, coeff_mul_of_natDegree_le hs₁_le hs₁_le, hs₁_c]
            ring
          have hc2 : (C 4 * s₀ * s₂).coeff (2 * D) = 4 * (((k + 1) ^ 2 : F) * (k ^ 2 : F)) := by
            have hidx : 2 * D = (D + 1) + (D - 1) := by omega
            rw [hidx, coeff_mul_of_natDegree_le (deg_C_mul 4 hs₀_le) hs₂_le,
                Polynomial.coeff_C_mul, hs₀_c, hs₂_c]
            ring
          rw [hc1, hc2, hm_eq]
          push_cast
          ring
        have hφ_t1 : (C 2 * s₀ * s₁).natDegree ≤ 2 * D + 1 :=
          (deg_mul (deg_C_mul 2 hs₀_le) hs₁_le).trans (by omega)
        have hφ_t2 : (C E.b₂ * s₀ * s₂).natDegree ≤ 2 * D :=
          (deg_mul (deg_C_mul E.b₂ hs₀_le) hs₂_le).trans (by omega)
        have hφ_t3 : (C E.b₄ * s₁ * s₂).natDegree ≤ 2 * D - 1 :=
          (deg_mul (deg_C_mul E.b₄ hs₁_le) hs₂_le).trans (by omega)
        have hφ_t4 : (C E.b₆ * s₂ ^ 2).natDegree ≤ 2 * D - 2 :=
          (deg_C_mul E.b₆ (deg_sq hs₂_le)).trans (by omega)
        have hφ_le : φ₁.natDegree ≤ 2 * D + 1 :=
          deg_add (deg_add (deg_add hφ_t1 (hφ_t2.trans (by omega)))
            (hφ_t3.trans (by omega))) (hφ_t4.trans (by omega))
        have hXBm_le : (X * Bm).natDegree ≤ 2 * D + 1 :=
          (deg_X_mul hBm_le).trans (by omega)
        have hAm_le : Am.natDegree ≤ (n + 2) ^ 2 := by
          rw [hd_m2]
          exact deg_sub hφ_le hXBm_le
        have hAm_c : Am.coeff ((n + 2) ^ 2) = 1 := by
          rw [hd_m2]
          simp only [Am, φ₁, Polynomial.coeff_sub, Polynomial.coeff_add]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hφ_t2 (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hφ_t3 (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hφ_t4 (by omega))]
          have hc1 : (C 2 * s₀ * s₁).coeff (2 * D + 1) =
              2 * ((k ^ 2 : F) + ((k + 1) ^ 2 : F)) := by
            have hidx : 2 * D + 1 = (D + 1) + D := by omega
            rw [hidx, coeff_mul_of_natDegree_le (deg_C_mul 2 hs₀_le) hs₁_le,
                Polynomial.coeff_C_mul, hs₀_c, hs₁_c]
            ring
          have hc2 : (X * Bm).coeff (2 * D + 1) = ((n + 2 : ℕ) : F) ^ 2 := by
            rw [Polynomial.coeff_X_mul, ← hd_m2_sub, hBm_c]
          rw [hc1, hc2, hm_eq]
          push_cast
          ring
        have hAm_res := natDegree_and_leadingCoeff_of_le one_ne_zero hAm_le hAm_c
        have hBm_ne : ((n + 2 : ℕ) : F) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (by exact_mod_cast (show n + 2 ≠ 0 by omega))
        have hBm_res := natDegree_and_leadingCoeff_of_le hBm_ne hBm_le hBm_c
        have heq_mp : mulPoly E (n + 2) = (Am, Bm) := mulPoly_add_two_odd E n hm
        rw [heq_mp]
        exact ⟨hAm_res.1, hAm_res.2, hBm_res.1, hBm_res.2⟩

private lemma nsmul_xRep_of_eval_eq {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] {n : ℕ} {P : E.toAffine.Point} {x xQ : F}
    (hP : P.xRep = ![x, 1])
    (hev : (mulPoly E n).1.eval x = xQ * (mulPoly E n).2.eval x) :
    (n • P).xRep = ![xQ, 1] := by
  have hBne : (mulPoly E n).2.eval x ≠ 0 := by
    intro hB0
    have hA0 : (mulPoly E n).1.eval x = 0 := by rw [hev, hB0, mul_zero]
    exact mulPoly_not_both_zero E n x ⟨hA0, hB0⟩
  obtain ⟨t, ht0, ht⟩ := xRep_nsmul_mulPoly E n P x hP
  have ht0_idx := congr_fun ht 0
  have ht1_idx := congr_fun ht 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at ht0_idx ht1_idx
  cases hR : n • P with
  | zero =>
    rw [hR, ← WeierstrassCurve.Affine.Point.zero_def] at ht1_idx
    simp at ht1_idx
    exact False.elim (hBne ht1_idx.symm)
  | some x' y' hns =>
    rw [hR] at ht0_idx ht1_idx
    simp only [WeierstrassCurve.Affine.Point.xRep_some, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_one] at ht0_idx ht1_idx
    have hx' : x' = xQ := by
      apply mul_left_cancel₀ ht0
      rw [ht0_idx, hev, ← ht1_idx, mul_comm]
    simp [hx']

private lemma nsmul_surjective {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] {n : ℕ} (hn : n ≠ 0)
    (Q : E.toAffine.Point) : ∃ P : E.toAffine.Point, n • P = Q := by
  cases Q with
  | zero =>
    exact ⟨0, nsmul_zero n⟩
  | some xQ yQ hQ =>
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    obtain ⟨hAd, hAl, hBd, _⟩ := mulPoly_deg_lead E n hn1
    let A := (mulPoly E n).1
    let B := (mulPoly E n).2
    let F_xQ : Polynomial F := A - C xQ * B
    have hFc : F_xQ.coeff (n ^ 2) = 1 := by
      simp only [F_xQ, Polynomial.coeff_sub]
      have hAc : A.coeff (n ^ 2) = 1 := by rw [← hAd, ← Polynomial.leadingCoeff, hAl]
      have hCB : (C xQ * B).natDegree < n ^ 2 := by
        have h1 : (C xQ * B).natDegree ≤ n ^ 2 - 1 := deg_C_mul xQ (le_of_eq hBd)
        have : 1 ≤ n ^ 2 := by nlinarith
        omega
      rw [hAc, Polynomial.coeff_eq_zero_of_natDegree_lt hCB, sub_zero]
    have hn2_pos : 0 < n ^ 2 := by positivity
    obtain ⟨x, hx⟩ :=
      IsAlgClosed.exists_root F_xQ (degree_ne_zero_of_coeff_ne_zero hn2_pos (hFc ▸ one_ne_zero))
    have hev : A.eval x = xQ * B.eval x := by
      have : F_xQ.eval x = 0 := hx
      simp only [F_xQ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at this
      exact sub_eq_zero.mp this
    obtain ⟨P, hP⟩ := exists_point_of_x E x
    have hxRep : (n • P).xRep = (WeierstrassCurve.Affine.Point.some xQ yQ hQ).xRep := by
      rw [WeierstrassCurve.Affine.Point.xRep_some]
      exact nsmul_xRep_of_eval_eq E hP hev
    rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxRep with hpos | hneg
    · exact ⟨P, hpos⟩
    · refine ⟨-P, ?_⟩
      rw [nsmul_neg_eq, hneg, neg_neg]

private lemma fiber_card_eq {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] {n : ℕ} (hn : n ≠ 0)
    (Q₁ Q₂ : E.toAffine.Point) :
    Nat.card {P : E.toAffine.Point // n • P = Q₁} =
      Nat.card {P : E.toAffine.Point // n • P = Q₂} := by
  obtain ⟨P₀, hP₀⟩ := nsmul_surjective E hn (Q₂ - Q₁)
  apply Nat.card_congr
  refine
    { toFun := fun ⟨P, hP⟩ => ⟨P + P₀, by rw [nsmul_add, hP, hP₀]; abel⟩
      invFun := fun ⟨P', hP'⟩ => ⟨P' - P₀, by rw [nsmul_sub, hP', hP₀]; abel⟩
      left_inv := fun ⟨P, _⟩ => Subtype.ext (by abel)
      right_inv := fun ⟨P', _⟩ => Subtype.ext (by abel) }

private lemma wronskian_ne_zero {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) {n : ℕ} (hn : 2 ≤ n) :
    (mulPoly E n).1.derivative * (mulPoly E n).2 -
      (mulPoly E n).1 * (mulPoly E n).2.derivative ≠ 0 := by
  obtain ⟨hAd, hAl, hBd, hBl⟩ := mulPoly_deg_lead E n (by omega)
  let A := (mulPoly E n).1
  let B := (mulPoly E n).2
  let d := n ^ 2
  have hd4 : 4 ≤ d := by dsimp [d]; nlinarith
  have hAc : A.coeff d = 1 := by
    dsimp [d]
    rw [← hAd, ← Polynomial.leadingCoeff, hAl]
  have hBc : B.coeff (d - 1) = (d : F) := by
    dsimp [d]
    rw [← hBd, ← Polynomial.leadingCoeff, hBl]
    push_cast
    rfl
  have hAd' : A.natDegree = d := hAd
  have hBd' : B.natDegree = d - 1 := hBd
  have hA'_le : A.derivative.natDegree ≤ d - 1 :=
    (Polynomial.natDegree_derivative_le A).trans (by rw [hAd'])
  have hB'_le : B.derivative.natDegree ≤ d - 2 :=
    (Polynomial.natDegree_derivative_le B).trans (by rw [hBd']; omega)
  have hsub1 : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hsub2 : ((d - 2 : ℕ) : F) = (d : F) - 2 := by
    rw [Nat.cast_sub (show 2 ≤ d by omega), Nat.cast_ofNat]
  have hA'_c : A.derivative.coeff (d - 1) = (d : F) := by
    rw [Polynomial.coeff_derivative]
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1, hAc]
    try rw [hsub1]
    ring
  have hB'_c : B.derivative.coeff (d - 2) = (d : F) * ((d - 1 : ℕ) : F) := by
    rw [Polynomial.coeff_derivative]
    have hd2 : d - 2 + 1 = d - 1 := by omega
    rw [hd2, hBc]
    try rw [hsub1]
    try rw [hsub2]
    ring
  let W := A.derivative * B - A * B.derivative
  have hWc : W.coeff ((d - 1) + (d - 1)) = (d : F) := by
    simp only [W, Polynomial.coeff_sub]
    have hc1 : (A.derivative * B).coeff ((d - 1) + (d - 1)) = (d : F) * (d : F) := by
      rw [coeff_mul_of_natDegree_le hA'_le (le_of_eq hBd'), hA'_c, hBc]
    have hidx : (d - 1) + (d - 1) = d + (d - 2) := by omega
    have hc2 : (A * B.derivative).coeff ((d - 1) + (d - 1)) =
        (d : F) * ((d - 1 : ℕ) : F) := by
      rw [hidx, coeff_mul_of_natDegree_le (le_of_eq hAd') hB'_le, hAc, hB'_c, one_mul]
    rw [hc1, hc2, hsub1]
    ring
  intro hW0
  have hW0' : W = 0 := hW0
  have hd_ne : (d : F) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [hW0', Polynomial.coeff_zero] at hWc
  exact hd_ne hWc.symm

private lemma twoTorsionPoly_ne_zero {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) : E.twoTorsionPolynomial.toPoly ≠ 0 := by
  intro h0
  let p : Polynomial F := C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆
  have hinf : ({x : F | p.IsRoot x}).Infinite := by
    have huniv : {x : F | p.IsRoot x} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Polynomial.IsRoot]
      have hev := E.eval_toPoly_twoTorsionPolynomial x
      rw [h0, Polynomial.eval_zero] at hev
      simpa [p] using hev.symm
    rw [huniv]
    exact Set.infinite_univ
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have hc3 : p.coeff 3 = 4 := by simp [p]
  rw [hp0, Polynomial.coeff_zero] at hc3
  exact (by norm_num : (4 : F) ≠ 0) hc3.symm

private lemma regular_fiber_card {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] {n : ℕ} (hn : 2 ≤ n) :
    ∃ Q₀ : E.toAffine.Point, Nat.card {P : E.toAffine.Point // n • P = Q₀} = n ^ 2 := by
  let A := (mulPoly E n).1
  let B := (mulPoly E n).2
  let W := A.derivative * B - A * B.derivative
  have hW0 : W ≠ 0 := wronskian_ne_zero E hn
  let T₂ := E.twoTorsionPolynomial.toPoly
  have hT₂0 : T₂ ≠ 0 := twoTorsionPoly_ne_zero E
  let Bad : Finset F :=
    T₂.roots.toFinset ∪ W.roots.toFinset.image (fun z => A.eval z / B.eval z)
  obtain ⟨xQ, hxQ_mem⟩ :=
    (Set.infinite_univ.diff Bad.finite_toSet).nonempty
  have hxQ : xQ ∉ Bad := by
    intro hmem
    exact hxQ_mem.2 (by simpa using hmem)
  have hxQ_T₂ : T₂.eval xQ ≠ 0 := by
    intro hroot
    apply hxQ
    apply Finset.mem_union_left
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hT₂0]
    exact hroot
  obtain ⟨yQ, hnsQ, _⟩ := exists_some_of_x E xQ
  let Q₀ : E.toAffine.Point := WeierstrassCurve.Affine.Point.some xQ yQ hnsQ
  have hQ₀_ne_zero : Q₀ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hnsQ
  have hQ₀_ne_neg : Q₀ ≠ -Q₀ := by
    intro hneg
    have hadd : Q₀ + Q₀ = 0 := add_eq_zero_iff_eq_neg.mpr hneg
    have hroot :=
      WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self (W := E.toAffine)
        hnsQ hadd
    exact hxQ_T₂ hroot
  obtain ⟨hAd, hAl, hBd, _⟩ := mulPoly_deg_lead E n (by omega)
  let F_xQ : Polynomial F := A - C xQ * B
  have hCB_lt : (C xQ * B).natDegree < n ^ 2 := by
    have h1 : (C xQ * B).natDegree ≤ n ^ 2 - 1 := deg_C_mul xQ (le_of_eq hBd)
    have : 4 ≤ n ^ 2 := by nlinarith
    omega
  have hFc : F_xQ.coeff (n ^ 2) = 1 := by
    simp only [F_xQ, Polynomial.coeff_sub]
    have hAc : A.coeff (n ^ 2) = 1 := by rw [← hAd, ← Polynomial.leadingCoeff, hAl]
    rw [hAc, Polynomial.coeff_eq_zero_of_natDegree_lt hCB_lt, sub_zero]
  have hFle : F_xQ.natDegree ≤ n ^ 2 :=
    deg_sub (le_of_eq hAd) (le_of_lt hCB_lt)
  have hFd : F_xQ.natDegree = n ^ 2 :=
    (natDegree_and_leadingCoeff_of_le one_ne_zero hFle hFc).1
  have hF0 : F_xQ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hFc
    exact one_ne_zero hFc.symm
  have hsep : F_xQ.Separable := by
    rw [Polynomial.Separable,
        Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F F_xQ F_xQ.derivative]
    have halg : algebraMap F F = RingHom.id F := by
      ext c
      simp [Algebra.algebraMap_eq_smul_one]
    intro z
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, halg, Polynomial.map_id]
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨hz0, hz'0⟩
    have hAz : A.eval z = xQ * B.eval z := by
      simp only [F_xQ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hz0
      exact sub_eq_zero.mp hz0
    have hBz : B.eval z ≠ 0 := by
      intro hB0
      have hA0 : A.eval z = 0 := by rw [hAz, hB0, mul_zero]
      exact mulPoly_not_both_zero E n z ⟨hA0, hB0⟩
    have hxQ_eq : xQ = A.eval z / B.eval z := (eq_div_iff hBz).mpr hAz.symm
    have hA'z : A.derivative.eval z = xQ * B.derivative.eval z := by
      have hder : F_xQ.derivative = A.derivative - C xQ * B.derivative := by
        simp [F_xQ]
      rw [hder] at hz'0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hz'0
      exact sub_eq_zero.mp hz'0
    have hWz : W.eval z = 0 := by
      dsimp [W]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hAz, hA'z]
      ring
    have hzW : z ∈ W.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hW0]
      exact hWz
    apply hxQ
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨z, hzW, hxQ_eq.symm⟩
  let R : Finset F := F_xQ.roots.toFinset
  have hR_card : R.card = n ^ 2 := by
    dsimp [R]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree, hFd]
  refine ⟨Q₀, ?_⟩
  have hbij : ∃ f : {P : E.toAffine.Point // n • P = Q₀} → ↥R, Function.Bijective f := by
    refine ⟨fun ⟨P, hP⟩ => ⟨P.xRep 0, ?_⟩, ?_, ?_⟩
    · cases P with
      | zero =>
        rw [← WeierstrassCurve.Affine.Point.zero_def, nsmul_zero] at hP
        exact False.elim (hQ₀_ne_zero hP.symm)
      | some x y hns =>
        simp only [WeierstrassCurve.Affine.Point.xRep_some, Matrix.cons_val_zero]
        obtain ⟨t, ht0, ht⟩ :=
          xRep_nsmul_mulPoly E n (WeierstrassCurve.Affine.Point.some x y hns) x (by simp)
        rw [hP] at ht
        have ht0_idx := congr_fun ht 0
        have ht1_idx := congr_fun ht 1
        simp only [Q₀, WeierstrassCurve.Affine.Point.xRep_some, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one] at ht0_idx ht1_idx
        dsimp only [R]
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot]
        simp only [F_xQ, A, B, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          ← ht0_idx, ← ht1_idx]
        ring
    · rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hfeq
      have hx0 : P₁.xRep 0 = P₂.xRep 0 := Subtype.mk.inj hfeq
      have hP₁_ne : P₁ ≠ 0 := by
        rintro rfl
        rw [nsmul_zero] at hP₁
        exact hQ₀_ne_zero hP₁.symm
      have hP₂_ne : P₂ ≠ 0 := by
        rintro rfl
        rw [nsmul_zero] at hP₂
        exact hQ₀_ne_zero hP₂.symm
      have hx1 : P₁.xRep 1 = P₂.xRep 1 := by
        cases P₁ with
        | zero => exact False.elim (hP₁_ne rfl)
        | some _ _ _ =>
          cases P₂ with
          | zero => exact False.elim (hP₂_ne rfl)
          | some _ _ _ => simp
      have hxRep : P₁.xRep = P₂.xRep := by
        ext i
        fin_cases i
        · exact hx0
        · exact hx1
      rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxRep with hEq | hNeg
      · exact Subtype.ext hEq
      · exfalso
        apply hQ₀_ne_neg
        calc
          Q₀ = n • P₁ := hP₁.symm
          _ = n • (-P₂) := by rw [hNeg]
          _ = -(n • P₂) := by rw [nsmul_neg_eq]
          _ = -Q₀ := by rw [hP₂]
    · rintro ⟨x, hxR⟩
      have hev : A.eval x = xQ * B.eval x := by
        have hroot : F_xQ.eval x = 0 := by
          have hxR' : x ∈ F_xQ.roots := Multiset.mem_toFinset.mp hxR
          exact (Polynomial.mem_roots hF0).mp hxR'
        simp only [F_xQ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hroot
        exact sub_eq_zero.mp hroot
      obtain ⟨P, hP⟩ := exists_point_of_x E x
      have hxRep : (n • P).xRep = Q₀.xRep := by
        simp only [Q₀, WeierstrassCurve.Affine.Point.xRep_some]
        exact nsmul_xRep_of_eval_eq E hP hev
      rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxRep with hpos | hneg
      · refine ⟨⟨P, hpos⟩, Subtype.ext ?_⟩
        simpa using congr_fun hP 0
      · refine ⟨⟨-P, by rw [nsmul_neg_eq, hneg, neg_neg]⟩, Subtype.ext ?_⟩
        simpa [WeierstrassCurve.Affine.Point.xRep_neg] using congr_fun hP 0
  obtain ⟨f, hf⟩ := hbij
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe, hR_card]

end BsdReefFiber

theorem Conjectures.Bsd.ClosureRcAXReefFiber : (by classical exact (∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (E : WeierstrassCurve F) [E.IsElliptic] (n : ℕ), n ≠ 0 → ∀ Q : E.toAffine.Point, Nat.card {P : E.toAffine.Point // n • P = Q} = n ^ 2)) := by
  classical
  intro F _ _ _ E _ n hn Q
  by_cases hn1 : n = 1
  · subst hn1
    have hbij : {P : E.toAffine.Point // (1 : ℕ) • P = Q} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨Q, one_nsmul Q⟩
        left_inv := fun ⟨P, hP⟩ => Subtype.ext (by simpa [one_nsmul] using hP.symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card]
    simp
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨Q₀, hQ₀⟩ := regular_fiber_card E hn2
    rw [fiber_card_eq E hn Q Q₀, hQ₀]
