import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.CuspBase

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU

noncomputable section
namespace FruitG1Affine.RowLattice

variable {F : Type} [Field F]

def herm (h : F[X]) (e : Rt h) : Matrix (Fin 2) (Fin 2) F[X] :=
  !![mkM _ e.val.2.1, mkV _ e.val.2.2; 0, h / mkM _ e.val.2.1]

def orbit (L h : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) :
    Set (Rt h × Rt h × Matrix (Fin 2) (Fin 2) F[X]) :=
  {t | t.2.2.det = 1 ∧ L ∣ t.2.2 1 0 ∧
    (herm h t.1).adjugate * t.2.2 * herm h t.2.1 = B}

variable {h L : F[X]} {B : Matrix (Fin 2) (Fin 2) F[X]}

def diag (h : F[X]) (e : Rt h) := mkM _ e.val.2.1

def rem (h : F[X]) (e : Rt h) := mkV _ e.val.2.2

lemma data (hh : h ≠ 0) (e : Rt h) :
    (diag h e).Monic ∧ diag h e * (h / diag h e) = h ∧
      h / diag h e ≠ 0 ∧ rem h e ∈ degreeLT F (h / diag h e).natDegree :=
  e_props h hh e

lemma encode (hh : h ≠ 0) {a b : F[X]} (ha : a.Monic) (hd : a ∣ h)
    (hb : b ∈ degreeLT F (h/a).natDegree) :
    ∃ e : Rt h, diag h e = a ∧ rem h e = b := by
  have hr := Nat.lt_succ_of_le (natDegree_le_of_dvd hd hh)
  have he := mkM_toV _ a (monic_sub_LT a ha)
  have hmul : a * (h/a) = h := EuclideanDomain.mul_div_cancel' ha.ne_zero hd
  have hn : h/a ≠ 0 := fun hz => hh (by rw [← hmul,hz,mul_zero])
  have hl : (h/a).natDegree = h.natDegree - a.natDegree := by
    have ht := natDegree_mul ha.ne_zero hn
    rw [hmul] at ht
    omega
  let e : Rt h := ⟨⟨⟨a.natDegree,hr⟩,toV a.natDegree a,toV (h.natDegree-a.natDegree) b⟩,
    by change mkM _ (toV a.natDegree a) ∣ h; rwa [he]⟩
  exact ⟨e,he,mkV_toV _ b (by rw [← hl]; exact hb)⟩

theorem herm_det (hh : h ≠ 0) (e : Rt h) : (herm h e).det = h := by
  rw [herm,Matrix.det_fin_two_of,mul_zero,sub_zero]
  exact (data hh e).2.1

theorem herm_map (h : F[X]) (e : Rt h) :
    (herm h e).map (algebraMap F[X] (RatFunc F)) = Bt h e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm,Bt]

theorem lower_left (h : F[X]) (e' e : Rt h) (g : Matrix (Fin 2) (Fin 2) F[X]) :
    ((herm h e').adjugate * g * herm h e) 1 0 = diag h e' * g 1 0 * diag h e := by
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [herm,diag,Matrix.adjugate_fin_two]

theorem orbit_spec (hh : h ≠ 0) {t : Rt h × Rt h × Matrix (Fin 2) (Fin 2) F[X]}
    (ht : t ∈ orbit L h B) : B.det = h^2 ∧ L ∣ B 1 0 := by
  obtain ⟨hg,hd,he⟩ := ht
  rw [← he,lower_left,Matrix.det_mul,Matrix.det_mul,Matrix.det_adjugate,hg,
    herm_det hh,herm_det hh]
  exact ⟨by simp [sq],dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _⟩

lemma smul_cancel (hh : h ≠ 0) {M N : Matrix (Fin 2) (Fin 2) F[X]}
    (he : h • M = h • N) : M = N := by
  refine Matrix.ext fun i j => ?_
  exact mul_left_cancel₀ hh (congrFun (congrFun he i) j)

lemma orbit_mul (hh : h ≠ 0) {t : Rt h × Rt h × Matrix (Fin 2) (Fin 2) F[X]}
    (ht : t ∈ orbit L h B) :
    herm h t.1 * B = h • (t.2.2 * herm h t.2.1) := by
  rw [← ht.2.2,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_adjugate,herm_det hh,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul]

lemma orbit_inj (hh : h ≠ 0) (L : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) :
    Set.InjOn Prod.fst (orbit L h B) := by
  intro t ht u hu he
  have ht' := orbit_mul hh ht
  rw [he,orbit_mul hh hu] at ht'
  have hprod := (smul_cancel hh ht').symm
  have hs (g : Matrix (Fin 2) (Fin 2) F[X]) : g.adjugate.adjugate = g := by
    simp [Matrix.adjugate_adjugate']
  have huq := herm_unique t.2.2.adjugate u.2.2.adjugate
    (diag h t.2.1) (rem h t.2.1) (h / diag h t.2.1)
    (diag h u.2.1) (rem h u.2.1) (h / diag h u.2.1)
    (by rw [Matrix.det_adjugate,ht.1,one_pow]) (by rw [Matrix.det_adjugate,hu.1,one_pow])
    (data hh _).1 (data hh _).1 (data hh _).2.2.1
    (data hh _).2.2.2 (data hh _).2.2.2 (by rw [hs,hs]; exact hprod)
  have hg := congrArg Matrix.adjugate huq.1
  rw [hs,hs] at hg
  exact Prod.ext he (Prod.ext (e_ext h _ _ huq.2.1 huq.2.2) hg)

theorem orbit_finite [Fintype F] (hh : h ≠ 0) (L : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) :
    (orbit L h B).Finite :=
  Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) (orbit_inj hh L B) (Set.finite_univ)

end FruitG1Affine.RowLattice
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU

noncomputable section
namespace FruitG1Affine.RowLattice

variable {F : Type} [Field F]

variable {h L : F[X]} {B : Matrix (Fin 2) (Fin 2) F[X]}

/-- A row shear makes the lower left entry nonzero, including for triangular input. -/
lemma shear (hh : h ≠ 0) (hb : B.det = h) :
    ∃ U : Matrix (Fin 2) (Fin 2) F[X], U.det = 1 ∧ (U * B) 1 0 ≠ 0 := by
  by_cases hz : B 1 0 = 0
  · rw [Matrix.det_fin_two,hz,mul_zero,sub_zero] at hb
    have ht : B 0 0 ≠ 0 := fun he => hh (by rw [← hb,he,zero_mul])
    refine ⟨!![1,0;1,1],by simp [Matrix.det_fin_two_of],?_⟩
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    change 1 * B 0 0 + 1 * B 1 0 ≠ 0
    rwa [hz,mul_zero,add_zero,one_mul]
  · exact ⟨1,Matrix.det_one,by rwa [Matrix.one_mul]⟩

lemma decompose_aux (hh : h ≠ 0) (hb : B.det = h) (hc : B 1 0 ≠ 0) :
    ∃ (e : Rt h) (g : Matrix (Fin 2) (Fin 2) F[X]), g.det = 1 ∧ g * herm h e = B := by
  have hd : -B 1 0 ∣ B 1 1 * B 0 0 - h := by
    rw [← hb,Matrix.det_fin_two]
    exact ⟨-B 0 1,by ring⟩
  obtain ⟨g,a,b,ha,hdv,hr,hg,_,h₀,h₁,h₂⟩ :=
    herm_exists 1 h (-B 1 0) (B 1 1) (B 0 0) hh (neg_ne_zero.mpr hc)
      (one_dvd _) isCoprime_one_left hd
  rw [neg_neg] at h₁
  obtain ⟨e,he,hr'⟩ := encode hh ha hdv hr
  have heq : herm h e = !![a,b;0,h/a] := by
    change !![diag h e,rem h e;0,h/diag h e] = _
    rw [he,hr']
  have hg' : g.adjugate.det = 1 := by rw [Matrix.det_adjugate,hg,one_pow]
  refine ⟨e,g.adjugate,hg',?_⟩
  have he' : (g.adjugate * herm h e).det = B.det := by
    rw [Matrix.det_mul,hg',herm_det hh,hb,one_mul]
  rw [heq,Matrix.det_fin_two,Matrix.det_fin_two,h₀,h₁,h₂] at he'
  have h₃ := mul_right_cancel₀ hc (sub_right_inj.mp he')
  rw [heq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact h₃
  · exact h₁
  · exact h₂

theorem decompose (hh : h ≠ 0) (hb : B.det = h) :
    ∃ (e : Rt h) (g : Matrix (Fin 2) (Fin 2) F[X]), g.det = 1 ∧ g * herm h e = B := by
  obtain ⟨U,hu,hc⟩ := shear hh hb
  have ht : (U*B).det = h := by rw [Matrix.det_mul,hu,one_mul,hb]
  obtain ⟨e,g,hg,he⟩ := decompose_aux hh ht hc
  refine ⟨e,U.adjugate * g,by rw [Matrix.det_mul,Matrix.det_adjugate,hu,hg,one_pow,mul_one],?_⟩
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,Matrix.adjugate_mul,hu,one_smul,Matrix.one_mul]

def fits (h : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) (e : Rt h) : Prop :=
  ∀ i j, h ∣ (herm h e * B) i j

lemma of_fits (hh : h ≠ 0) (hc : IsCoprime L h) (hb : B.det = h^2) (hl : L ∣ B 1 0)
    {e' : Rt h} (hfit : fits h B e') :
    ∃ (e : Rt h) (g : Matrix (Fin 2) (Fin 2) F[X]), (e',e,g) ∈ orbit L h B := by
  unfold fits at hfit
  choose f hf using hfit
  let N : Matrix (Fin 2) (Fin 2) F[X] := Matrix.of f
  have hs : herm h e' * B = h • N := by
    refine Matrix.ext fun i j => ?_
    exact hf i j
  have hn : N.det = h := by
    have hd := congrArg Matrix.det hs
    rw [Matrix.det_mul,herm_det hh,hb,Matrix.det_smul,Fintype.card_fin,mul_comm h] at hd
    exact mul_left_cancel₀ (pow_ne_zero 2 hh) hd.symm
  obtain ⟨e,g,hg,he⟩ := decompose hh hn
  have heq : (herm h e').adjugate * g * herm h e = B := by
    apply smul_cancel hh
    rw [Matrix.mul_assoc,he,← Matrix.mul_smul,← hs,← Matrix.mul_assoc,
      Matrix.adjugate_mul,herm_det hh,Matrix.smul_mul,Matrix.one_mul]
  refine ⟨e,g,hg,?_,heq⟩
  rw [← heq,lower_left] at hl
  exact (hc.of_isCoprime_of_dvd_right e'.property).dvd_of_dvd_mul_left
    ((hc.of_isCoprime_of_dvd_right e.property).dvd_of_dvd_mul_right hl)

theorem card_fits (hh : h ≠ 0) (hc : IsCoprime L h) (hb : B.det = h^2) (hl : L ∣ B 1 0) :
    Nat.card (orbit L h B) = Nat.card {e : Rt h // fits h B e} := by
  let f : orbit L h B → {e : Rt h // fits h B e} := fun t => ⟨t.val.1,by
    intro i j
    rw [orbit_mul hh t.property]
    exact dvd_mul_right _ _⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · exact fun t u he => Subtype.ext (orbit_inj hh L B t.property u.property
      (congrArg Subtype.val he))
  · intro e'
    obtain ⟨e,g,ht⟩ := of_fits hh hc hb hl e'.property
    exact ⟨⟨(e'.val,e,g),ht⟩,rfl⟩

end FruitG1Affine.RowLattice
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU

noncomputable section
namespace FruitG1Affine.RowLattice

variable {F : Type} [Field F]

variable {h L : F[X]} {B : Matrix (Fin 2) (Fin 2) F[X]}

/-- Divide the determinant root and the lower row by their joint monic gcd. -/
structure Bottom (h : F[X]) (B : Matrix (Fin 2) (Fin 2) F[X]) where
  A : F[X]
  H : F[X]
  c : Fin 2 → F[X]
  monic : A.Monic
  scale : h = A * H
  row : ∀ j, B 1 j = A * c j
  prim : ∃ t x y : F[X], H*t + c 0*x + c 1*y = 1

lemma make_bottom (hh : h ≠ 0) (B : Matrix (Fin 2) (Fin 2) F[X]) :
    Nonempty (Bottom h B) := by
  let G := gcd (B 1 0) (B 1 1)
  let A := gcd h G
  have hd : A ∣ h := gcd_dvd_left _ _
  have hn : A ≠ 0 := ne_zero_of_dvd_ne_zero hh hd
  have hm : A.Monic := by
    unfold A
    rw [← normalize_gcd h G]
    exact monic_normalize hn
  have hd' : ∀ j, A ∣ B 1 j := by
    intro j
    apply (gcd_dvd_right h G).trans
    fin_cases j
    · exact gcd_dvd_left _ _
    · exact gcd_dvd_right _ _
  obtain ⟨H,he⟩ := hd
  choose c hc using hd'
  refine ⟨A,H,c,hm,he,hc,?_⟩
  obtain ⟨x,y,hxy⟩ := exists_gcd_eq_mul_add_mul (B 1 0) (B 1 1)
  obtain ⟨t,w,htw⟩ := exists_gcd_eq_mul_add_mul h G
  change G = _ at hxy
  change A = _ at htw
  refine ⟨t,x*w,y*w,?_⟩
  apply mul_left_cancel₀ hn
  linear_combination -htw - w*hxy - t*he - x*w*hc 0 - y*w*hc 1

namespace Bottom

variable (p : Bottom h B) {D a : F[X]} {e : Rt h}

lemma nonzero (hh : h ≠ 0) : p.H ≠ 0 := fun hz => hh (by rw [p.scale,hz,mul_zero])

lemma divides (hd : D ∣ h) (hb : ∀ j, D ∣ B 1 j) : D ∣ p.A := by
  obtain ⟨t,x,y,he⟩ := p.prim
  have heq : p.A = h*t + B 1 0*x + B 1 1*y := by
    conv_rhs => rw [p.scale,p.row 0,p.row 1]
    linear_combination -p.A * he
  rw [heq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hd t) (dvd_mul_of_dvd_left (hb 0) x))
    (dvd_mul_of_dvd_left (hb 1) y)

lemma diag_dvd (hh : h ≠ 0) (he : fits h B e) : diag h e ∣ p.A := by
  apply p.divides (show diag h e ∣ h from e.property)
  intro j
  have h₁ : h ∣ h / diag h e * B 1 j := by
    have := he 1 j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at this
    change h ∣ 0 * B 0 j + h / diag h e * B 1 j at this
    rwa [zero_mul,zero_add] at this
  apply (mul_dvd_mul_iff_left (data hh e).2.2.1).mp
  rw [mul_comm _ (diag h e),(data hh e).2.1]
  exact h₁

/-- The lower row is automatic. The upper row gives two simultaneous congruences. -/
lemma fits_iff (hh : h ≠ 0) (hd : diag h e * D = p.A) :
    fits h B e ↔ ∀ j, D * p.H ∣ B 0 j + D * rem h e * p.c j := by
  have ha := (data hh e).1.ne_zero
  have ht : diag h e * (D*p.H) = h := by rw [← mul_assoc,hd,← p.scale]
  have heq (j : Fin 2) : (herm h e * B) 0 j =
      diag h e * (B 0 j + D * rem h e * p.c j) := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,p.row j,← hd]
    change diag h e * B 0 j + rem h e * (diag h e * D * p.c j) = _
    ring
  constructor
  · intro hf j
    apply (mul_dvd_mul_iff_left ha).mp
    rw [ht,← heq]
    exact hf 0 j
  · intro hf i j
    fin_cases i
    · change h ∣ (herm h e * B) 0 j
      rw [heq]
      have hx := (mul_dvd_mul_iff_left ha).mpr (hf j)
      rw [ht] at hx
      exact hx
    · change h ∣ (herm h e * B) 1 j
      rw [Matrix.mul_apply,Fin.sum_univ_two,p.row j,← hd]
      change h ∣ 0 * B 0 j + (h / diag h e) * (diag h e * D * p.c j)
      refine ⟨D * p.c j,?_⟩
      linear_combination D * p.c j * (data hh e).2.1

def label (e : Rt h) : F[X] := p.A / diag h e

lemma label_mul (hh : h ≠ 0) (he : fits h B e) : diag h e * p.label e = p.A :=
  EuclideanDomain.mul_div_cancel' (data hh e).1.ne_zero (p.diag_dvd hh he)

lemma label_mem (hh : h ≠ 0) (he : fits h B e) :
    p.label e ∈ (monicDivisors h).filter (fun D => ∀ i j, D ∣ B i j) := by
  have hd := p.label_mul hh he
  have hm : (p.label e).Monic := (data hh e).1.of_mul_monic_left (hd.symm ▸ p.monic)
  have ht : p.label e ∣ p.A := ⟨diag h e,by rw [mul_comm,hd]⟩
  refine mem_filter.mpr ⟨(mem_monicDivisors_iff hh).mpr ⟨hm,ht.trans ⟨p.H,p.scale⟩⟩,?_⟩
  intro i j
  fin_cases i
  · have hx := (dvd_mul_right (p.label e) p.H).trans ((p.fits_iff hh hd).mp he j)
    have ht' : p.label e ∣ p.label e * rem h e * p.c j :=
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (dvd_add_left ht').mp hx
  · exact ht.trans ⟨p.c j,p.row j⟩

/-- After cancelling D the determinant implies compatibility. The primitive
lower row makes the resulting residue class modulo H unique. -/
lemma residue (hh : h ≠ 0) (hb : B.det = h^2) (hd : D ≠ 0)
    (ha : a * D = p.A) (ht : ∀ j, D ∣ B 0 j) :
    ∃ r ∈ degreeLT F p.H.natDegree, ∀ b : F[X],
      (∀ j, D * p.H ∣ B 0 j + D * b * p.c j) ↔ p.H ∣ b-r := by
  obtain ⟨t,x,y,hprim⟩ := p.prim
  choose u hu using ht
  have hdet : u 0 * p.c 1 - u 1 * p.c 0 = p.H * (a*p.H) := by
    apply mul_left_cancel₀ (mul_ne_zero hd p.monic.ne_zero)
    rw [Matrix.det_fin_two,hu 0,hu 1,p.row 0,p.row 1] at hb
    conv_rhs at hb => rw [p.scale]
    linear_combination hb - p.A*p.H^2*ha
  let z := -(u 0*x + u 1*y)
  have hz (j : Fin 2) : p.H ∣ u j + z*p.c j := by
    fin_cases j
    · refine ⟨u 0*t + a*p.H*y,?_⟩
      change u 0 + z * p.c 0 = _
      unfold z
      linear_combination -(u 0)*hprim + y*hdet
    · refine ⟨u 1*t - a*p.H*x,?_⟩
      change u 1 + z * p.c 1 = _
      unfold z
      linear_combination -(u 1)*hprim - x*hdet
  have heq (b : F[X]) :
      (∀ j, D * p.H ∣ B 0 j + D * b * p.c j) ↔ p.H ∣ b-z := by
    have hs (j : Fin 2) :
        D * p.H ∣ B 0 j + D * b * p.c j ↔ p.H ∣ u j + b*p.c j := by
      rw [hu j,mul_assoc,← mul_add,mul_dvd_mul_iff_left hd]
    simp only [hs]
    constructor
    · intro hf
      have hx := dvd_add (dvd_add (dvd_mul_of_dvd_left (hf 0) x)
        (dvd_mul_of_dvd_left (hf 1) y)) (dvd_mul_right p.H (b*t))
      convert hx using 1
      unfold z
      linear_combination -b*hprim
    · intro hf j
      convert dvd_add (hz j) (dvd_mul_of_dvd_left hf (p.c j)) using 1
      ring
  refine ⟨z % p.H,?_,?_⟩
  · rw [mem_degreeLT,← degree_eq_natDegree (p.nonzero hh)]
    exact EuclideanDomain.mod_lt _ (p.nonzero hh)
  · intro b
    have hm : p.H ∣ z - z % p.H :=
      ⟨z / p.H,sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod z p.H).symm⟩
    rw [heq,show b - z % p.H = b-z+(z-z % p.H) by ring,dvd_add_left hm]

end Bottom

end FruitG1Affine.RowLattice
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU

noncomputable section
namespace FruitG1Affine.RowLattice

variable {F : Type} [Field F]

variable {h L : F[X]} {B : Matrix (Fin 2) (Fin 2) F[X]}

lemma reps {H D r : F[X]} (hn : H ≠ 0) (hr : r ∈ V F H.natDegree)
    (b : F[X]) :
    b ∈ V F (H.natDegree + D.natDegree) ∧ H ∣ b-r ↔
      ∃ x : V F D.natDegree, b = r + H*x.val := by
  have hr' : r ∈ V F (H.natDegree + D.natDegree) := LT_mono (Nat.le_add_right _ _) hr
  constructor
  · rintro ⟨hb,x,hx⟩
    have hs := (V F _).sub_mem hb hr'
    rw [hx] at hs
    have ht : x ∈ V F D.natDegree := by
      by_cases hx₀ : x = 0
      · rw [hx₀]
        exact Submodule.zero_mem _
      rw [mem_degreeLT,degree_eq_natDegree (mul_ne_zero hn hx₀),natDegree_mul hn hx₀,
        Nat.cast_lt] at hs
      rw [mem_degreeLT,degree_eq_natDegree hx₀,Nat.cast_lt]
      omega
    exact ⟨⟨x,ht⟩,sub_eq_iff_eq_add'.mp hx⟩
  · rintro ⟨x,rfl⟩
    have hm : H ∈ V F (H.natDegree+1) := by
      rw [mem_degreeLT,degree_eq_natDegree hn,Nat.cast_lt]
      omega
    exact ⟨(V F _).add_mem hr' (mul_mem_LT _ _ _ _ hm x.property),
      by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩

variable [Fintype F]

namespace Bottom

variable (p : Bottom h B)

set_option maxHeartbeats 1200000 in
/-- In the fiber marked D the upper right entry runs through a single
residue class modulo H inside the box of degree strictly below deg (H D). -/
theorem fiber_card (hh : h ≠ 0) (hb : B.det = h^2)
    {D : F[X]} (hD : D ∈ (monicDivisors h).filter (fun D => ∀ i j, D ∣ B i j)) :
    (((univ : Finset (Rt h)).filter (fits h B)).filter (fun e => p.label e = D)).card =
      Fintype.card F ^ D.natDegree := by
  obtain ⟨hd,ht⟩ := mem_filter.mp hD
  obtain ⟨hm,hdiv⟩ := (mem_monicDivisors_iff hh).mp hd
  obtain ⟨a,ha⟩ := p.divides hdiv (ht 1)
  have he : a * D = p.A := by rw [mul_comm,← ha]
  have ham : a.Monic := hm.of_mul_monic_right (by rw [he]; exact p.monic)
  have hh' : a * (p.H * D) = h := by rw [mul_comm p.H,← mul_assoc,he,← p.scale]
  have had : a ∣ h := ⟨_,hh'.symm⟩
  have hdeg : (h / a).natDegree = p.H.natDegree + D.natDegree := by
    have heq : h / a = p.H*D := mul_left_cancel₀ ham.ne_zero
      ((EuclideanDomain.mul_div_cancel' ham.ne_zero had).trans hh'.symm)
    rw [heq,natDegree_mul (p.nonzero hh) hm.ne_zero]
  obtain ⟨r,hr,hres⟩ := p.residue hh hb hm.ne_zero he (ht 0)
  have enc (x : V F D.natDegree) :
      ∃ e : Rt h, diag h e = a ∧ rem h e = r + p.H*x.val := by
    refine encode hh ham had ?_
    rw [hdeg]
    exact ((reps (D := D) (p.nonzero hh) hr _).mpr ⟨x,rfl⟩).1
  choose f hf₁ hf₂ using enc
  rw [← card_V F D.natDegree,← card_univ]
  symm
  refine card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x _
    have hd' : diag h (f x) * D = p.A := by rw [hf₁,he]
    have hf : fits h B (f x) := by
      rw [p.fits_iff hh hd',hres,hf₂,add_sub_cancel_left]
      exact dvd_mul_right _ _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,?_⟩
    exact mul_left_cancel₀ (data hh _).1.ne_zero ((p.label_mul hh hf).trans hd'.symm)
  · intro x _ y _ hxy
    have heq := congrArg (rem h) hxy
    rw [hf₂,hf₂] at heq
    exact Subtype.ext (mul_left_cancel₀ (p.nonzero hh) (add_left_cancel heq))
  · intro e he'
    obtain ⟨ht',hl⟩ := mem_filter.mp he'
    have hf := (mem_filter.mp ht').2
    have hd' := p.label_mul hh hf
    rw [hl] at hd'
    have ha' : diag h e = a := mul_right_cancel₀ hm.ne_zero (hd'.trans he.symm)
    have hr' := (data hh e).2.2.2
    rw [ha',hdeg] at hr'
    have hx := (hres _).mp ((p.fits_iff hh hd').mp hf)
    obtain ⟨x,hx⟩ := (reps (D := D) (p.nonzero hh) hr _).mp ⟨hr',hx⟩
    exact ⟨x,mem_univ _,e_ext h _ _ ((hf₁ x).trans ha'.symm) ((hf₂ x).trans hx.symm)⟩

end Bottom

theorem orbit_card (hh : h ≠ 0) (_hL : L.Monic) (hc : IsCoprime L h)
    (hb : B.det = h^2) (hl : L ∣ B 1 0) :
    Nat.card (orbit L h B) =
      ∑ D ∈ (monicDivisors h).filter (fun D => ∀ i j, D ∣ B i j),
        Fintype.card F ^ D.natDegree := by
  obtain ⟨p⟩ := make_bottom hh B
  rw [card_fits hh hc hb hl,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hmap : ∀ e ∈ (univ : Finset (Rt h)).filter (fits h B),
      p.label e ∈ (monicDivisors h).filter (fun D => ∀ i j, D ∣ B i j) :=
    fun e he => p.label_mem hh (mem_filter.mp he).2
  have hsum := sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hsum
  exact hsum.symm.trans (sum_congr rfl fun _ hD => p.fiber_card hh hb hD)

theorem orbit_weight (hh : h ≠ 0) (hL : L.Monic) (hc : IsCoprime L h)
    (hb : B.det = h^2) (hl : L ∣ B 1 0) (w : ℂ) :
    (Nat.card (orbit L h B) : ℂ) * w =
      ∑ D ∈ monicDivisors h,
        if ∀ i j, D ∣ B i j then (Fintype.card F : ℂ)^D.natDegree * w else 0 := by
  rw [orbit_card hh hL hc hb hl,Nat.cast_sum,sum_mul,sum_filter]
  simp only [Nat.cast_pow]

end FruitG1Affine.RowLattice
end
end
