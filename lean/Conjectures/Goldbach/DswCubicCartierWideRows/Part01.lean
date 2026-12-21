import Conjectures.Goldbach.DswCubicCartierWideRows.Part00
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

section
/- Affine -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {P E D Q I : K[X]} {m k : ℕ}

omit [CharP K 3] [Fintype K] in
theorem wr_scale (hi : derivative I = 0) (E D L : K[X]) :
    wr (E*I*D) L = I * wr (E*D) L := by
  simp only [wr,derivative_mul,hi]
  ring

omit [CharP K 3] [Fintype K] in
theorem critical_scale (hi : derivative I = 0) (c : K) (C₀ E D P X₀ x : K[X]) :
    critical c (C₀+C c*E*X₀) (E*I) D P x = I * critical c C₀ E D P (X₀+I*x) := by
  rw [critical,critical,wr_scale hi]
  congr 3
  ring

omit [CharP K 3] [Fintype K] in
theorem divide_iff (hi : I ≠ 0) (A : K[X]) (f : K[X] → Prop) :
    (∃ Y, I*A = Q^3*Y ∧ (∃ Z, Y = I*Z ∧ f Z)) ↔ (∃ Z, A = Q^3*Z ∧ f Z) := by
  constructor
  · rintro ⟨_,h,Z,rfl,hf⟩
    rw [mul_left_comm (Q^3)] at h
    exact ⟨Z,mul_left_cancel₀ hi h,hf⟩
  · rintro ⟨Z,h,hf⟩
    exact ⟨I*Z,by rw [h,mul_left_comm],Z,rfl,hf⟩

theorem affine_transfer (hi : I ≠ 0) (hI : derivative I = 0)
    (hp : P.Monic) (hs : Squarefree P) (hb : IsCoprime (E*I*D) P)
    (hq : Q.Monic) (hq0 : 0 < Q.natDegree) (hh : Q.natDegree < P.natDegree)
    (hcq : IsCoprime (E*I*D) Q) (hpq : IsCoprime P Q)
    (he : E ≠ 0) (hd : D ≠ 0) {c : K} (hc : c ≠ 0)
    (hm : 2*P.natDegree+D.natDegree < m) (hm' : 3*Q.natDegree < m)
    (hk : k+3*Q.natDegree = m+P.natDegree) (C₀ X₀ : K[X]) :
    ∃ L₀ : K[X], (∀ L ∈ targets (E*I) L₀ k, E*I ∣ Q^3*L - (C₀+C c*E*X₀)*P ∧
      (Q^3*L-(C₀+C c*E*X₀)*P).natDegree < (E*I).natDegree+P.natDegree+m) ∧
      ∀ f : K[X] → Prop,
      ((targets (E*I) L₀ k).filter fun L => f (wr (E*D) L)).card =
        ((V K m).filter fun x => ∃ Y, critical c C₀ E D P (X₀+I*x) = Q^3*Y ∧ f Y).card *
          Fintype.card K ^ (P.natDegree-Q.natDegree) := by
  obtain ⟨L₀,hL,hf⟩ := exact_transfer hp hs hb hq hq0 hh hcq hpq (mul_ne_zero he hi)
    hd hc hm hm' hk (C₀+C c*E*X₀)
  refine ⟨L₀,hL,fun f => ?_⟩
  have H := hf (fun Y => ∃ Z, Y = I*Z ∧ f Z)
  have hh1 : ((targets (E*I) L₀ k).filter fun L => f (wr (E*D) L)) =
      ((targets (E*I) L₀ k).filter fun L => ∃ Z, wr (E*I*D) L = I*Z ∧ f Z) := by
    ext L
    simp only [mem_filter,wr_scale hI,mul_right_inj' hi,exists_eq_left']
  rw [hh1]
  refine H.trans ?_
  apply congrArg (fun S : Finset K[X] => S.card * Fintype.card K ^ (P.natDegree-Q.natDegree))
  ext x
  simp only [mem_filter,critical_scale hI,divide_iff hi]
end
end CubicRows
end

section
/- UnitPower -/
namespace CubicRows
noncomputable section
open Polynomial
open scoped Classical

/-- The multiplicative group of a reduced residue ring has invertible cubing. -/
theorem cube_units {K : Type*} [Field K] [Fintype K] [CharP K 3]
    {E : K[X]} (he : E.Monic) (hs : Squarefree E) :
    Function.Surjective (fun z : (AdjoinRoot E)ˣ => z ^ 3) := by
  let : Finite (AdjoinRoot E) := Finite.of_equiv _ (AdjoinRoot.powerBasisAux' he).equivFun.symm.toEquiv
  apply Finite.injective_iff_surjective.mp
  intro x y h
  apply Units.ext
  apply (cubePerm he hs).injective
  exact congrArg Units.val h

variable {H S : Type*} [CommGroup H] [CommGroup S]

def twist (G : Type*) [CommGroup G] : G →* G where
  toFun x := (x^3)⁻¹
  map_one' := by simp
  map_mul' := by intro x y;rw [mul_pow,mul_inv]

def vertical {T : Type*} [CommGroup T] (χ : H × S →* T) :=
  ∃ h : H, χ (h,1) ≠ 1

theorem vertical_ne {T : Type*} [CommGroup T] {χ : H × S →* T}
    (h : vertical χ) : χ ≠ 1 := by
  obtain ⟨z,hz⟩ := h
  intro he
  exact hz (by rw [he];rfl)

theorem vertical_twist {T : Type*} [CommGroup T] {χ : H × S →* T}
    (hH : Function.Surjective (fun z : H => z^3))
    (h : vertical χ) : vertical (χ.comp (twist _)) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := hH z
  refine ⟨w,?_⟩
  change χ ((w^3)⁻¹, ((1:S)^3)⁻¹) ≠ 1
  change w^3 = z at hw
  rw [hw,one_pow]
  change χ ((z,(1:S))⁻¹) ≠ 1
  rwa [map_inv,inv_ne_one]

end
end CubicRows
end

section
/- Seeds -/
namespace CubicRows
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
variable {K : Type*} [Field K] {E F A B : K[X]} {u : ℕ}

def asUnit (h : IsCoprime A E) : (AdjoinRoot E)ˣ :=
  ((h.map (mk E)).isUnit_of_dvd (by rw [mk_self];exact dvd_zero _)).unit

def seed (hf : IsCoprime F E) (ha : IsCoprime A E) := asUnit hf / asUnit ha

theorem seed_inj (hf : IsCoprime F E) (ha : IsCoprime A E) (hb : IsCoprime B E)
    (hA : A.Monic) (hB : B.Monic) (hu : A.natDegree = B.natDegree)
    (he : A.natDegree ≤ E.natDegree) (hm : E.Monic)
    (h : seed hf ha = seed hf hb) : A = B := by
  have heq : asUnit ha = asUnit hb := by
    unfold seed at h
    rw [div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel h)
  have hd : E ∣ A-B := mk_eq_mk.mp (congrArg Units.val heq)
  have h₁ : A.degree = B.degree := by
    rw [degree_eq_natDegree hA.ne_zero,degree_eq_natDegree hB.ne_zero,hu]
  have h₂ : A.degree ≤ E.degree := by
    rw [degree_eq_natDegree hA.ne_zero,degree_eq_natDegree hm.ne_zero]
    exact WithBot.coe_le_coe.mpr he
  have hlt := (degree_sub_lt_left h₁ hA.ne_zero (hA.trans hB.symm)).trans_le h₂
  by_contra hh
  exact hlt.not_ge (degree_le_of_dvd hd (sub_ne_zero.mpr hh))

/-- The E-component of the short class supplied by affine_transfer. -/
theorem seed_residue {c : K} {A₀ C₀ I P Q L J : K[X]}
    (hf : IsCoprime F E) (hj : IsCoprime J E) (hp : IsCoprime P E) (hq : IsCoprime Q E)
    (hr : J*C₀ = C c*E*A₀+F) (x : K[X])
    (hL : E*I ∣ Q^3*L-(C₀+C c*E*x)*P) :
    mk E L = ((seed hf hj * asUnit hp * twist _ (asUnit hq) : (AdjoinRoot E)ˣ) : AdjoinRoot E) := by
  have hE := (dvd_mul_right E I).trans hL
  have h₁ : mk E Q ^ 3 * mk E L = mk E C₀ * mk E P := by
    have h₂ := mk_eq_mk.mpr hE
    simpa only [map_mul,map_add,map_pow,mk_self,mul_zero,zero_mul,add_zero] using h₂
  have h₂ : mk E J * mk E C₀ = mk E F := by
    simpa only [map_mul,map_add,mk_self,mul_zero,zero_mul,zero_add] using congrArg (mk E) hr
  apply (asUnit hj * asUnit hq ^ 3).isUnit.mul_right_inj.mp
  rw [←Units.val_mul]
  have heq : asUnit hj * asUnit hq ^ 3 * (seed hf hj * asUnit hp * twist _ (asUnit hq)) =
      asUnit hf * asUnit hp := by
    change _ * (asUnit hf / asUnit hj * asUnit hp * (asUnit hq ^ 3)⁻¹) = _
    simp only [div_eq_mul_inv]
    calc
      _ = asUnit hf * asUnit hp * ((asUnit hj * (asUnit hj)⁻¹) * (asUnit hq ^ 3 * (asUnit hq ^ 3)⁻¹)) := by ac_rfl
      _ = _ := by simp
  rw [heq]
  change mk E J * mk E Q ^ 3 * mk E L = mk E F * mk E P
  rw [mul_assoc,h₁,←mul_assoc,h₂]

end
end CubicRows
end

section
/- Upper -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical

/-- The properties of high used here are high_mul and high_eq
from the published FfsumOdd.JetCells file. -/
structure Upper (K S : Type*) [Field K] [CommGroup S] (j : ℕ) where
  digit : K[X] → S
  mul : ∀ {A B}, A.Monic → B.Monic → digit (A*B) = digit A * digit B
  agree : ∀ {A B : K[X]}, A.Monic → B.Monic → A.natDegree = B.natDegree →
    j ≤ A.natDegree → (digit A = digit B ↔ (A-B).degree < ↑(A.natDegree-j))

variable {K S : Type*} [Field K] [CommGroup S] {j k m h : ℕ} {E I Q P L T : K[X]}

theorem upper_cube (u : Upper K S j) (hq : Q.Monic) :
    u.digit (Q^3) = u.digit Q ^ 3 := by
  rw [pow_succ,u.mul (hq.pow 2) hq,pow_two,u.mul hq hq,pow_succ,pow_two]

theorem leading_match {A B : K[X]} (hm : B.Monic)
    (hd : (A-B).natDegree < B.natDegree) : A.Monic ∧ A.natDegree = B.natDegree := by
  have h : A = B+(A-B) := (add_sub_cancel _ _).symm
  conv_lhs => rw [h]
  exact ⟨hm.add_of_left (degree_lt_degree hd),
    (congrArg natDegree h).trans (natDegree_add_eq_left_of_natDegree_lt hd)⟩

theorem upper_match (u : Upper K S j) (hq : Q.Monic) (hp : P.Monic) (ht : T.Monic)
    (hh : T.natDegree+P.natDegree = h+3*Q.natDegree) (hj : j ≤ h)
    (hd : (Q^3*L-T*P).natDegree < h+3*Q.natDegree-j) :
    L.Monic ∧ L.natDegree = h ∧ u.digit L = u.digit T * u.digit P * twist _ (u.digit Q) := by
  have ha : (T*P).natDegree = h+3*Q.natDegree := (natDegree_mul ht.ne_zero hp.ne_zero).trans hh
  obtain ⟨hL,hg⟩ := leading_match (ht.mul hp) (A := Q^3*L) (by omega)
  have hl := (hq.pow 3).of_mul_monic_left hL
  have hu := (u.agree hL (ht.mul hp) hg (by omega)).mpr
    (lt_of_le_of_lt degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (show (Q^3*L-T*P).natDegree < (Q^3*L).natDegree-j by omega)))
  rw [u.mul (hq.pow 3) hl,upper_cube u hq,u.mul ht hp] at hu
  rw [natDegree_mul (pow_ne_zero 3 hq.ne_zero) hl.ne_zero,natDegree_pow] at hg
  refine ⟨hl,by omega,?_⟩
  rw [←hu,mul_comm (u.digit Q ^ 3),mul_assoc]
  change u.digit L = u.digit L * (u.digit Q ^ 3 * (u.digit Q ^ 3)⁻¹)
  simp

end
end CubicRows
end

section
/- Cells -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K S : Type*} [Field K] [Fintype K] [CommGroup S] {j k m h : ℕ} {E I L T : K[X]}

theorem memM {A : K[X]} : A ∈ M K h ↔ A.Monic ∧ A.natDegree = h := by
  constructor
  · intro hx
    obtain ⟨x,hv,rfl⟩ := mem_image.mp hx
    have hh := V_small hv
    have ht : x.degree < (X^h : K[X]).degree := by rwa [degree_X_pow]
    refine ⟨(monic_X_pow _).add_of_left ht,?_⟩
    rw [natDegree,degree_add_eq_left_of_degree_lt ht,degree_X_pow]
    rfl
  · rintro ⟨hm,rfl⟩; exact M_mem hm

theorem memV {A : K[X]} : A ∈ V K k ↔ A.degree < k := ⟨V_small,V_mem _⟩

theorem targets_iff (he : E ≠ 0) :
    L ∈ targets E T k ↔ E ∣ L-T ∧ (L-T).degree < ↑(E.natDegree+k) := by
  constructor
  · intro hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    rw [add_sub_cancel_left]
    refine ⟨dvd_mul_right _ _,?_⟩
    by_cases h : z = 0
    · simp [h]
    rw [←natDegree_lt_iff_degree_lt (mul_ne_zero he h),natDegree_mul he h]
    exact Nat.add_lt_add_left ((natDegree_lt_iff_degree_lt h).mpr (V_small hz)) _
  · rintro ⟨⟨z,hz⟩,hl⟩
    refine mem_image.mpr ⟨z,V_mem z ?_,by rw [←hz,add_sub_cancel]⟩
    by_cases h : z = 0
    · simp [h]
    rw [hz,←natDegree_lt_iff_degree_lt (mul_ne_zero he h),natDegree_mul he h] at hl
    exact (natDegree_lt_iff_degree_lt h).mp (Nat.lt_of_add_lt_add_left hl)

def cell (u : Upper K S j) (E I : K[X]) (h : ℕ)
    (z : AdjoinRoot E) (w : AdjoinRoot I) (s : S) :=
  (M K h).filter fun L => mk E L = z ∧ mk I L = w ∧ u.digit L = s

theorem cell_info (u : Upper K S j) {z : AdjoinRoot E} {w : AdjoinRoot I} {s : S} :
    L ∈ cell u E I h z w s ↔ L.Monic ∧ L.natDegree = h ∧
      mk E L = z ∧ mk I L = w ∧ u.digit L = s := by
  rw [cell,mem_filter,memM,and_assoc]

theorem cell_eq (u : Upper K S j) (he : E ≠ 0) (hi : I ≠ 0) (hc : IsCoprime E I)
    (hh : h = E.natDegree+I.natDegree+k+j) {z : AdjoinRoot E} {w : AdjoinRoot I} {s : S}
    (ht : T ∈ cell u E I h z w s) : cell u E I h z w s = targets (E*I) T k := by
  obtain ⟨hm,hd,rfl,rfl,rfl⟩ := (cell_info u).mp ht
  ext L
  rw [cell_info,targets_iff (mul_ne_zero he hi),natDegree_mul he hi,mk_eq_mk,mk_eq_mk]
  constructor
  · rintro ⟨hL,hL',hE,hI,hu⟩
    have ht := (u.agree hL hm (hL'.trans hd.symm) (by omega)).mp hu
    rw [show L.natDegree-j = E.natDegree+I.natDegree+k by omega] at ht
    exact ⟨hc.mul_dvd hE hI,ht⟩
  · rintro ⟨hdiv,hl⟩
    have hlt : (L-T).degree < T.degree := by
      rw [degree_eq_natDegree hm.ne_zero]
      exact hl.trans_le (WithBot.coe_le_coe.mpr (show E.natDegree+I.natDegree+k ≤ T.natDegree by omega))
    have hL : L.Monic := by
      have heq := hm.add_of_left hlt
      rwa [add_sub_cancel] at heq
    have hL' : L.natDegree = T.natDegree := by
      have heq := degree_add_eq_left_of_degree_lt hlt
      rw [add_sub_cancel] at heq
      exact natDegree_eq_natDegree heq
    refine ⟨hL,hL'.trans hd,(dvd_mul_right _ _).trans hdiv,(dvd_mul_left _ _).trans hdiv,
      (u.agree hL hm hL' (by omega)).mpr ?_⟩
    rwa [show L.natDegree-j = E.natDegree+I.natDegree+k by omega]
end
end CubicRows
end

section
/- Labels -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical

variable {K S : Type*} [Field K] [Fintype K] [CommGroup S] {j k m h : ℕ}
  {E I F J D Q P L T A₀ C₀ : K[X]} {c : K}

abbrev Tag (E I : K[X]) (S : Type*) := (AdjoinRoot E)ˣ × (AdjoinRoot I)ˣ × S

def key (u : Upper K S j) (hp : IsCoprime P (E*I)) : Tag E I S :=
  (asUnit hp.of_mul_right_left,asUnit hp.of_mul_right_right,u.digit P)

def piece (u : Upper K S j) (E I : K[X]) (h : ℕ)
    (w : AdjoinRoot I × S) (z : Tag E I S) :=
  cell u E I h z.1.val (w.1*z.2.1.val) (w.2*z.2.2)

omit [Fintype K] in
theorem low_match (hp : IsCoprime P I) (hq : IsCoprime Q I)
    (hl : I ∣ Q^3*L-T*P) :
    mk I L = mk I T * ((asUnit hp * twist _ (asUnit hq) : (AdjoinRoot I)ˣ) : AdjoinRoot I) := by
  have hu := mk_eq_mk.mpr hl
  rw [map_mul,map_pow,map_mul] at hu
  apply (asUnit hq ^ 3).isUnit.mul_right_inj.mp
  rw [mul_left_comm,← Units.val_mul]
  have h : asUnit hq ^ 3 * (asUnit hp * twist _ (asUnit hq)) = asUnit hp := by
    rw [mul_left_comm]
    exact (congrArg (asUnit hp * ·) (mul_inv_cancel (asUnit hq^3))).trans (mul_one _)
  rw [h]
  exact hu

theorem labeled (u : Upper K S j) (hf : IsCoprime F E) (hj : IsCoprime J E)
    (hr : J*C₀ = C c*E*A₀+F) (hp : IsCoprime P (E*I)) (hq : IsCoprime Q (E*I))
    (hp' : P.Monic) (hq' : Q.Monic) (X₀ : K[X])
    (ht : (C₀+C c*E*X₀).Monic)
    (hh : (C₀+C c*E*X₀).natDegree+P.natDegree = h+3*Q.natDegree) (hjh : j ≤ h)
    (hd : (Q^3*L-(C₀+C c*E*X₀)*P).natDegree < h+3*Q.natDegree-j)
    (hl : E*I ∣ Q^3*L-(C₀+C c*E*X₀)*P) :
    L ∈ piece u E I h (mk I (C₀+C c*E*X₀),u.digit (C₀+C c*E*X₀))
      ((seed hf hj,1) * key u hp * twist _ (key u hq)) := by
  obtain ⟨hm,hg,hu⟩ := upper_match u hq' hp' ht hh hjh hd
  unfold piece
  rw [cell_info]
  refine ⟨hm,hg,seed_residue hf hj hp.of_mul_right_left hq.of_mul_right_left hr X₀ hl,?_,?_⟩
  · simp only [Prod.fst_mul,Prod.snd_mul,one_mul,key]
    exact
      low_match hp.of_mul_right_right hq.of_mul_right_right ((dvd_mul_left _ _).trans hl)
  · simp only [Prod.snd_mul,one_mul,key]
    rw [mul_assoc (u.digit _)] at hu
    exact hu
end
end CubicRows
end

section
/- Factors -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CommGroup S] {j k m h : ℕ}
  {E I D P Q : K[X]}

def primes (K : Type*) [Field K] [Fintype K] (d : ℕ) :=
  (M K d).filter Irreducible

def eligible (E I : K[X]) (d : ℕ) := (primes K d).filter fun p => IsCoprime p (E*I)

def rayOf (u : Upper K S j) (E I P : K[X]) : Tag E I S :=
  if h : IsCoprime P (E*I) then key u h else 1

omit [Fintype K] in
theorem ray_mul (u : Upper K S j) (hp : P.Monic) (hq : Q.Monic)
    (h₁ : IsCoprime P (E*I)) (h₂ : IsCoprime Q (E*I)) :
    rayOf u E I (P*Q) = rayOf u E I P * rayOf u E I Q := by
  rw [rayOf,rayOf,rayOf,dite_eq_left (h₁.mul_left h₂),dite_eq_left h₁,dite_eq_left h₂]
  exact Prod.ext (Units.ext (map_mul (mk E) P Q))
    (Prod.ext (Units.ext (map_mul (mk I) P Q)) (u.mul hp hq))

theorem prime_mem {p : K[X]} {d : ℕ} :
    p ∈ primes K d ↔ p.Monic ∧ Irreducible p ∧ p.natDegree = d := by
  rw [primes,mem_filter,memM]
  tauto

omit [Fintype K] in
theorem separated (hp : P.Monic) (hq : Q.Monic)
    (hi : Irreducible P) (hi' : Irreducible Q) (he : P.natDegree ≠ Q.natDegree) :
    IsCoprime P Q := by
  apply hi.coprime_iff_not_dvd.mpr
  exact fun hd => he (congrArg natDegree (eq_of_monic_of_associated hp hq (hi.associated_of_dvd hi' hd)))

variable [Fintype ι] [Fintype τ]

def draws (E I : K[X]) (d : ι → ℕ) := Fintype.piFinset fun i => eligible E I (d i)

theorem info {v : ι → K[X]} {d : ι → ℕ} (hv : v ∈ draws E I d) (i : ι) :
    (v i).Monic ∧ Irreducible (v i) ∧ (v i).natDegree = d i ∧ IsCoprime (v i) (E*I) := by
  obtain ⟨h,h'⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hv i)
  obtain ⟨hm,hi,hd⟩ := prime_mem.mp h
  exact ⟨hm,hi,hd,h'⟩

theorem draws_squarefree {v : ι → K[X]} {d : ι → ℕ} (hv : v ∈ draws E I d)
    (hd : Function.Injective d) : Squarefree (∏ i, v i) := by
  apply squarefree_prod_of_pairwise_isCoprime _ (fun i _ => (info hv i).2.1.squarefree)
  intro i _ t _ h
  obtain ⟨hi,hp,hi',_⟩ := info hv i
  obtain ⟨ht,hq,ht',_⟩ := info hv t
  exact (separated hi ht hp hq (fun he => h (hd (hi'.symm.trans (he.trans ht'))))).isRelPrime

theorem draws_separated {v : ι → K[X]} {d : ι → ℕ} (hv : v ∈ draws E I d)
    {w : τ → K[X]} {e : τ → ℕ} (hw : w ∈ draws E I e)
    (hsep : ∀ i t, d i ≠ e t) : IsCoprime (∏ i, v i) (∏ t, w t) := by
  refine IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun t _ => ?_
  obtain ⟨hi,hp,hi',_⟩ := info hv i
  obtain ⟨ht,hq,ht',_⟩ := info hw t
  exact separated hi ht hp hq (fun he => hsep i t (hi'.symm.trans (he.trans ht')))

theorem draws_ray (u : Upper K S j) {v : ι → K[X]} {d : ι → ℕ} (hv : v ∈ draws E I d)
    (T : Finset ι) : rayOf u E I (∏ i ∈ T, v i) = ∏ i ∈ T, rayOf u E I (v i) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty,rayOf,dite_eq_left isCoprime_one_left]
    have hu := u.mul (monic_one : (1:K[X]).Monic) monic_one
    rw [one_mul] at hu
    have h : u.digit 1 = 1 := mul_left_cancel (hu.symm.trans (mul_one _).symm)
    exact Prod.ext (Units.ext (map_one (mk E))) (Prod.ext (Units.ext (map_one (mk I))) h)
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi,ray_mul u (info hv i).1
      (monic_prod_of_monic _ _ fun t _ => (info hv t).1) (info hv i).2.2.2
      (IsCoprime.prod_left fun t _ => (info hv t).2.2.2),ih]
end
end CubicRows
end

section
/- Population -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {E I : K[X]} {d : ℕ}

theorem prune (he : E ≠ 0) (hi : I ≠ 0) (d : ℕ) :
    d * (primes K d).card ≤ (E*I).natDegree + d * (eligible E I d).card := by
  obtain ⟨T,hT,hc,h⟩ := avoid (primes K d)
    (fun p hp => ⟨(prime_mem.mp hp).1,(prime_mem.mp hp).2.1⟩) (mul_ne_zero he hi)
  have hs : T ⊆ eligible E I d := by
    intro p hp
    exact mem_filter.mpr ⟨hT hp,(hc.of_isCoprime_of_dvd_right (dvd_prod_of_mem id hp)).symm⟩
  have hd {S : Finset K[X]} (h' : S ⊆ primes K d) :
      ∑ p ∈ S, p.natDegree = d*S.card := by
    rw [sum_congr rfl (fun p hp => (prime_mem.mp (h' hp)).2.2),sum_const,smul_eq_mul,Nat.mul_comm]
  rw [hd (S := primes K d) Subset.rfl,hd hT] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card hs)) _)

theorem eligible_floor (he : E ≠ 0) (hi : I ≠ 0)
    (h : Fintype.card K ^ d ≤ 3*d*(primes K d).card)
    (hD : 6*(E*I).natDegree ≤ Fintype.card K ^ d) :
    Fintype.card K ^ d ≤ 6*d*(eligible E I d).card := by
  have hc := prune he hi d
  rw [mul_assoc] at h ⊢
  omega

variable {ι : Type*} [Fintype ι] {D : K[X]} {n : ι → ℕ}
theorem draw_spec (hD : D.Monic) (hD' : Irreducible D) (hd : ∀ i, n i < D.natDegree)
    {v : ι → K[X]} (h : v ∈ draws E I n) :
    (∏ i, v i).Monic ∧ (∏ i, v i).natDegree = ∑ i, n i ∧
      IsCoprime (E*I*D) (∏ i, v i) := by
  refine ⟨monic_prod_of_monic _ _ (fun i _ => (info h i).1),?_,?_⟩
  · rw [natDegree_prod _ _ (fun i _ => (info h i).1.ne_zero)]
    exact sum_congr rfl fun i _ => (info h i).2.2.1
  · refine IsCoprime.prod_right fun i _ => ?_
    obtain ⟨hm,hp,hi,hc⟩ := info h i
    exact hc.symm.mul_left (separated hD hm hD' hp (by rw [hi]; exact (hd i).ne'))
end
end CubicRows
end

section
/- LocalSpectrum -/
/-!
Adapted from CGandGameEngineLearner/goldbach-proofs, Apache 2.0, commit
06d0b49b56b5ef820fb7d1d434a4889f487047ae, JetSupportPart1.lean,
lines 23–28 and 345–427. Only the finite Fourier identities are retained.
The namespace and imports are local to the cubic proof.
-/
namespace CubicRows.Spectrum
local instance roots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨_,Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩, rootsOfUnity.isCyclic ℂ n⟩
section
variable {G : Type*} [CommGroup G] [Fintype G]

/-- Unnormalised multiplicative Fourier coefficient, with inverse character convention. -/
noncomputable def coefficient (f : G → ℂ) (χ : G →* ℂˣ) : ℂ :=
  ∑ x : G, f x * (↑((χ x)⁻¹) : ℂ)
end
open Complex
open scoped BigOperators ComplexConjugate

section Fourier
variable {G : Type*} [CommGroup G] [Fintype G]
noncomputable local instance groupDecidableEq : DecidableEq G := Classical.decEq G
noncomputable local instance dualFintype : Fintype (G →* ℂˣ) := Fintype.ofFinite _

theorem norm_eval_character (χ : G →* ℂˣ) (x : G) : ‖(χ x : ℂ)‖ = 1 :=
  (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite x)).norm_eq_one

theorem conj_inv_character (χ : G →* ℂˣ) (x : G) :
    conj (↑((χ x)⁻¹) : ℂ) = (χ x : ℂ) := by
  rw [Units.val_inv_eq_inv_val]
  rw [Complex.inv_eq_conj (norm_eval_character χ x)]
  simp

theorem dual_orthogonality (x : G) :
    (∑ χ : G →* ℂˣ, (χ x : ℂ)) = if x=1 then (Fintype.card G : ℂ) else 0 := by
  classical
  by_cases hx : x=1
  · subst x
    have hc : Fintype.card (G →* ℂˣ) = Fintype.card G := by
      simpa only [Nat.card_eq_fintype_card] using
        (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ)
    simp [hc]
  · simp only [hx, ite_false]
    obtain ⟨ξ,hξ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
    let S : ℂ := ∑ χ : G →* ℂˣ, (χ x : ℂ)
    have hs : S = S*(ξ x : ℂ) := by
      calc
        _ = ∑ χ : G →* ℂˣ, (↑((χ*ξ) x) : ℂ) :=
          (Equiv.sum_comp (Equiv.mulRight ξ) (fun χ : G →* ℂˣ => (χ x : ℂ))).symm
        _ = _ := by dsimp [S]; rw [Finset.sum_mul]
    by_contra h
    have hh : (1 : ℂ) = (ξ x : ℂ) := mul_left_cancel₀ h (by simpa only [mul_one] using hs)
    exact hξ (Units.ext hh.symm)

theorem inversion_unnormalized (f : G → ℂ) (x : G) :
    (∑ χ : G →* ℂˣ, coefficient f χ * (χ x : ℂ)) = (Fintype.card G : ℂ) * f x := by
  classical
  calc
    _ = ∑ χ : G →* ℂˣ, ∑ y : G, f y * (↑(χ (y⁻¹*x)) : ℂ) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [coefficient,Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [mul_assoc]
    _ = ∑ y : G, f y * ∑ χ : G →* ℂˣ, (↑(χ (y⁻¹*x)) : ℂ) := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ = _ := by
      simp_rw [dual_orthogonality, inv_mul_eq_one, mul_ite, mul_zero]
      simp [mul_comm]

theorem complex_plancherel (f g : G → ℂ) :
    (∑ χ : G →* ℂˣ, coefficient f χ * conj (coefficient g χ)) =
        (Fintype.card G : ℂ) * ∑ x : G, f x * conj (g x) := by
  classical
  calc
    _ = ∑ χ : G →* ℂˣ, ∑ x : G, conj (g x) * (coefficient f χ * (χ x : ℂ)) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      conv_lhs => arg 2; rw [coefficient, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul,conj_inv_character]
      ring
    _ = ∑ x : G, conj (g x) * (∑ χ : G →* ℂˣ, coefficient f χ * (χ x : ℂ)) := by
      rw [Finset.sum_comm]
      simp [Finset.mul_sum]
    _ = _ := by
      simp_rw [inversion_unnormalized]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring

theorem normsq_plancherel (f : G → ℂ) :
    (∑ χ : G →* ℂˣ, ‖coefficient f χ‖^2) =
        (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖^2 := by
  classical
  have h := complex_plancherel f f
  simp_rw [Complex.mul_conj'] at h
  exact_mod_cast h
end Fourier
end CubicRows.Spectrum
end

section
/- Walk -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical
open CubicRows.Spectrum

variable {G H S ι : Type*} [CommGroup G] [CommGroup H] [CommGroup S]
  [Fintype G] [Fintype H] [Fintype S]

def walk (U : Finset ι) (u : ι → G) (f : G → ℂ) (z : G) :=
  ∑ i ∈ U, f (z * u i)

def moment (U : Finset ι) (u : ι → G) (χ : G →* ℂˣ) : ℂ :=
  ∑ i ∈ U, (χ (u i) : ℂ)

theorem walk_transform (U : Finset ι) (u : ι → G) (f : G → ℂ) (χ : G →* ℂˣ) :
    coefficient (walk U u f) χ = coefficient f χ * moment U u χ := by
  unfold coefficient walk moment
  conv_lhs => simp only [sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight (u i)) (fun z => f z * (↑((χ z)⁻¹):ℂ)),sum_mul]
  refine sum_congr rfl fun z _ => ?_
  change _ = f (z*u i) * (↑((χ (z*u i))⁻¹):ℂ) * (χ (u i):ℂ)
  rw [map_mul,mul_inv_rev,Units.val_mul]
  rw [show f (z*u i)*((↑((χ (u i))⁻¹):ℂ)*(↑((χ z)⁻¹):ℂ))*(χ (u i):ℂ) =
    (↑((χ (u i))⁻¹):ℂ) * (χ (u i):ℂ) * (f (z*u i)*(↑((χ z)⁻¹):ℂ)) by ring]
  simp

theorem off_fiber {f : H × S → ℂ} (h : ∀ s, ∑ z : H, f (z,s) = 0)
    {χ : H × S →* ℂˣ} (hχ : ¬ vertical χ) :
    coefficient f χ = 0 := by
  have ht (z : H) (s : S) : χ (z,s) = χ (1,s) := by
    have h1 : χ (z,1) = 1 := by by_contra hh; exact hχ ⟨z,hh⟩
    rw [show (z,s) = (z,(1:S)) * (1,s) by simp,map_mul,h1,one_mul]
  rw [coefficient,Fintype.sum_prod_type,sum_comm]
  simp_rw [ht,← sum_mul,h,zero_mul,sum_const_zero]

end
end CubicRows
end

section
/- WalkEnergy -/
namespace CubicRows
noncomputable section
open Finset Spectrum
open scoped Classical

variable {H S ι τ : Type*} [CommGroup H] [CommGroup S] [Fintype H] [Fintype S]

/-- Only characters nontrivial on the first coordinate matter.
The cube on S need not be surjective. -/
theorem two_walk_energy (hH : Function.Surjective (fun z : H => z^3))
    (U : Finset ι) (u : ι → H × S) (V : Finset τ) (v : τ → H × S)
    {A B : ℝ} (hu : ∀ χ : H × S →* ℂˣ, χ ≠ 1 → ‖moment U u χ‖ ≤ A)
    (hv : ∀ χ : H × S →* ℂˣ, χ ≠ 1 → ‖moment V v χ‖ ≤ B)
    {f : H × S → ℂ} (hf : ∀ s, ∑ h : H, f (h,s) = 0) :
    (∑ z, ‖walk U u (walk V (fun t => twist _ (v t)) f) z‖^2) ≤
       (A*B)^2 * ∑ z, ‖f z‖^2 := by
  have hc : (0:ℝ) < Fintype.card (H × S) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_left_comm (Fintype.card (H × S):ℝ) ((A*B)^2),←normsq_plancherel,←normsq_plancherel,mul_sum]
  refine sum_le_sum fun χ _ => ?_
  rw [walk_transform,walk_transform]
  by_cases h : vertical χ
  · have h₁ := hu χ (vertical_ne h)
    have h₂ := hv (χ.comp (twist _)) (vertical_ne (vertical_twist hH h))
    rw [norm_mul,norm_mul,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_comm (A*B),mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₂)) (norm_nonneg _)
  · rw [off_fiber hf h]
    simp
end
end CubicRows
end

section
/- Center -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical

variable {H S ι τ : Type*} [CommGroup H] [CommGroup S] [Fintype H] [Fintype S]

def fiberMean (f : H × S → ℝ) (s : S) := (∑ h : H, f (h,s)) / Fintype.card H
def fluctuation (f : H × S → ℝ) (z : H × S) : ℂ := ↑(f z - fiberMean f z.2)

omit [CommGroup S] [Fintype S] in
theorem fiber_zero (f : H × S → ℝ) (s : S) :
    ∑ z : H, fluctuation f (z,s) = 0 := by
  have hc : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold fluctuation fiberMean
  dsimp only
  rw [← Complex.ofReal_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ hc,sub_self,Complex.ofReal_zero]

omit [CommGroup S] in
theorem fiber_energy {f : H × S → ℝ}
    (hw : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    (∑ z, ‖fluctuation f z‖^2) ≤ (Fintype.card (H × S) : ℝ) := by
  have hc : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb (z : H × S) : ‖fluctuation f z‖ ≤ 1 := by
    have h₁ : 0 ≤ fiberMean f z.2 :=
      div_nonneg (sum_nonneg fun _ _ => (hw _).1) hc.le
    have h₂ : fiberMean f z.2 ≤ 1 := by
      rw [fiberMean,div_le_iff₀ hc]
      simpa using (sum_le_sum (s := univ) (fun i _ => (hw (i,z.2)).2))
    rw [fluctuation,Complex.norm_real,Real.norm_eq_abs,abs_le]
    have := hw z
    constructor <;> linarith
  calc
    _ ≤ ∑ _z : H × S, (1:ℝ)^2 := sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hb z) _
    _ = _ := by simp

def pairScore (U : Finset ι) (u : ι → H × S) (V : Finset τ) (v : τ → H × S)
    (f : H × S → ℝ) (z : H × S) :=
  ∑ i ∈ U, ∑ j ∈ V, f (z*u i*twist _ (v j))

omit [Fintype S] in
theorem fluct_pair (U : Finset ι) (u : ι → H × S) (V : Finset τ) (v : τ → H × S)
    (f : H × S → ℝ) (z : H × S) :
    walk U u (walk V (fun t => twist _ (v t)) (fluctuation f)) z =
      ↑(pairScore U u V v f z - pairScore U u V v (fun x => fiberMean f x.2) z) := by
  unfold walk fluctuation pairScore
  simp only [←Complex.ofReal_sum, sum_sub_distrib]

end
end CubicRows
end

section
/- Thin -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical
variable {H S ι τ : Type*} [CommGroup H] [CommGroup S] [Fintype H] [Fintype S]

def poor (U : Finset ι) (u : ι → H × S) (V : Finset τ) (v : τ → H × S)
    (f : H × S → ℝ) (μ : ℝ) :=
  univ.filter fun z => 2*pairScore U u V v f z < μ*U.card*V.card

omit [Fintype S] in
theorem pair_mean_lower (U : Finset ι) (u : ι → H × S) (V : Finset τ) (v : τ → H × S)
    (f : H × S → ℝ) (μ : ℝ) (hm : ∀ s, μ ≤ fiberMean f s) (z : H × S) :
    μ*U.card*V.card ≤ pairScore U u V v (fun x => fiberMean f x.2) z := by
  calc
    _ = ∑ _i ∈ U, ∑ _j ∈ V, μ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul];ring
    _ ≤ _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => hm _

theorem poor_bound (hH : Function.Surjective (fun z : H => z^3))
    (U : Finset ι) (u : ι → H × S) (V : Finset τ) (v : τ → H × S)
    {A B : ℝ} (hu : ∀ χ : H × S →* ℂˣ, χ ≠ 1 → ‖moment U u χ‖ ≤ A)
    (hv : ∀ χ : H × S →* ℂˣ, χ ≠ 1 → ‖moment V v χ‖ ≤ B)
    {f : H × S → ℝ} (hw : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hm : ∀ s, μ ≤ fiberMean f s) :
    ((poor U u V v f μ).card:ℝ) * (μ*U.card*V.card/2)^2 ≤
      (A*B)^2 * Fintype.card (H × S) := by
  let g := walk U u (walk V (fun t => twist _ (v t)) (fluctuation f))
  have he : (∑ z, ‖g z‖^2) ≤ (A*B)^2 * Fintype.card (H × S) :=
    (two_walk_energy hH U u V v hu hv (fiber_zero f)).trans
      (mul_le_mul_of_nonneg_left (fiber_energy hw) (sq_nonneg _))
  refine le_trans ?_ he
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (poor U u V v f μ))
    fun _ _ _ => sq_nonneg _)
  refine sum_le_sum fun z hz => ?_
  have hl := pair_mean_lower U u V v f μ hm z
  have hs := (mem_filter.mp hz).2
  unfold g
  rw [fluct_pair,Complex.norm_real,Real.norm_eq_abs,sq_abs,←neg_sq (_-_)]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [hl,hs]

end
end CubicRows
end

section
/- ThinRows -/
namespace CubicRows
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical

variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  {E F : K[X]} [Fintype (AdjoinRoot E)ˣ] {d : ℕ}

/-- Count rows in a fixed short class. The two error estimates are the
multiplicative character estimates for the independent P and Q samples. -/
theorem thin_rows (he : E.Monic) (hs : Squarefree E) (hf : IsCoprime F E)
    (hd : d ≤ E.natDegree) (R : Finset K[X])
    (hr : ∀ J ∈ R, J.Monic ∧ J.natDegree = d ∧ IsCoprime J E)
    (U : Finset ι) (u : ι → (AdjoinRoot E)ˣ × S)
    (V : Finset τ) (v : τ → (AdjoinRoot E)ˣ × S)
    {A B : ℝ} (hu : ∀ χ : (AdjoinRoot E)ˣ × S →* ℂˣ, χ ≠ 1 → ‖moment U u χ‖ ≤ A)
    (hv : ∀ χ : (AdjoinRoot E)ˣ × S →* ℂˣ, χ ≠ 1 → ‖moment V v χ‖ ≤ B)
    {f : (AdjoinRoot E)ˣ × S → ℝ} (hw : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hm : ∀ s, μ ≤ fiberMean f s)
    (hl : ∀ J, ∀ hj : J ∈ R, ∃ s, 2*pairScore U u V v f (seed hf (hr J hj).2.2,s) <
      μ*U.card*V.card) :
    (R.card:ℝ) * (μ*U.card*V.card/2)^2 ≤ (A*B)^2 * (Fintype.card K)^E.natDegree *
      Fintype.card S := by
  choose t ht using hl
  have hcard : R.card ≤ (poor U u V v f μ).card := by
    let g : R → poor U u V v f μ := fun J =>
      ⟨(seed hf (hr J.val J.property).2.2,t J.val J.property),
        mem_filter.mpr ⟨mem_univ _,ht J.val J.property⟩⟩
    have hi : Function.Injective g := by
      intro J L h
      have hJ := hr J.val J.property
      have hL := hr L.val L.property
      exact Subtype.ext (seed_inj hf hJ.2.2 hL.2.2 hJ.1 hL.1
        (hJ.2.1.trans hL.2.1.symm) (hJ.2.1.le.trans hd) he
        (congrArg (fun y : poor U u V v f μ => y.val.1) h))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi
  have hbound : Fintype.card (AdjoinRoot E)ˣ ≤ Fintype.card K ^ E.natDegree := by
    let : Finite (AdjoinRoot E) := Finite.of_equiv _ (powerBasisAux' he).equivFun.symm.toEquiv
    have h := Nat.card_le_card_of_injective (Units.val : (AdjoinRoot E)ˣ → AdjoinRoot E)
      Units.val_injective
    rwa [card_ring he,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)).trans ?_
  refine (poor_bound (cube_units he hs) U u V v hu hv hw hμ hm).trans ?_
  rw [Fintype.card_prod,Nat.cast_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hbound) (sq_nonneg _)) (Nat.cast_nonneg _)
end
end CubicRows
end

section
/- Exponents -/
namespace CubicRows
noncomputable section

theorem pay {R C μ X Y A B M T Z S : ℝ}
    (hr : 0 ≤ R) (hc : 0 ≤ C) (hx : 0 ≤ X) (hy : 0 ≤ Y) (_hμ : 0 ≤ μ)
    (hm : 0 ≤ M) (ht : 0 ≤ T) (hz : 0 ≤ Z) (hs : 0 ≤ S)
    (hu : X ≤ C*M) (hv : Y ≤ C*T) (hd : 1 ≤ C*μ)
    (hA : A^2 ≤ C*X) (hB : B^2 ≤ C*Y)
    (h : R*(μ*M*T/2)^2 ≤ (A*B)^2*Z*S) :
    R*(X*Y)^2 ≤ 4*C^8*S*Z*(X*Y) := by
  have hu' : X*Y ≤ (2*C^3)*(μ*M*T/2) := by
    calc
      _ ≤ 1*((C*M)*(C*T)) := by rw [one_mul];gcongr
      _ ≤ (C*μ)*((C*M)*(C*T)) := by gcongr
      _ = _ := by ring
  have h' : (A*B)^2 ≤ (C*X)*(C*Y) := by
    rw [mul_pow]
    exact mul_le_mul hA hB (sq_nonneg _) (by positivity)
  calc
    _ ≤ R*((2*C^3)*(μ*M*T/2))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) hu' _) hr
    _ = (2*C^3)^2 * (R*(μ*M*T/2)^2) := by ring
    _ ≤ (2*C^3)^2 * ((C*X)*(C*Y)*Z*S) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hz) hs)
    _ = _ := by ring

/-- In the wide branch r+ℓ = v-u+100a. Allow polynomial losses up
to q^a separately for the two prime populations, character estimates,
the reciprocal density and the number of short labels. -/
theorem pay_exponents {R M T S q a r ℓ v u : ℕ} {μ A B : ℝ}
    (hq : 2 ≤ q) (ha : 1 ≤ a) (he : v+100*a ≤ u+(r+ℓ)) (hs : S ≤ q^a)
    (hu : q^r ≤ q^a*M) (hv : q^ℓ ≤ q^a*T)
    (hμ : 0 ≤ μ) (hd : 1 ≤ (q:ℝ)^a*μ)
    (hA : A^2 ≤ (q:ℝ)^a*q^r) (hB : B^2 ≤ (q:ℝ)^a*q^ℓ)
    (h : (R:ℝ)*(μ*M*T/2)^2 ≤ (A*B)^2*(q:ℝ)^v*S) :
    R*q^(89*a) ≤ q^u := by
  have hq0 : 0 < q := by omega
  have hpow : 2 ≤ q^a := hq.trans (by simpa using Nat.pow_le_pow_right hq0 ha)
  have h' := pay (Nat.cast_nonneg R) (by positivity : (0:ℝ) ≤ q^a)
    (by positivity : (0:ℝ) ≤ q^r) (by positivity : (0:ℝ) ≤ q^ℓ) hμ
    (Nat.cast_nonneg M) (Nat.cast_nonneg T) (by positivity : (0:ℝ) ≤ q^v)
    (Nat.cast_nonneg S) (by exact_mod_cast hu) (by exact_mod_cast hv) hd hA hB h
  have hnat : R*(q^r*q^ℓ)^2 ≤ 4*(q^a)^8*S*q^v*(q^r*q^ℓ) := by exact_mod_cast h'
  rw [← pow_add] at hnat
  have h1 : R*q^(r+ℓ) ≤ 4*(q^a)^8*S*q^v := by
    rw [pow_two (q^(r+ℓ)),← mul_assoc] at hnat
    exact (Nat.mul_le_mul_right_iff (pow_pos hq0 _)).mp hnat
  have h2 : 4*(q^a)^8*S*q^v ≤ q^(11*a+v) := by
    calc
      _ ≤ (q^a)^2*(q^a)^8*q^a*q^v := by gcongr;exact Nat.pow_le_pow_left hpow 2
      _ = _ := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add];congr 1;omega
  apply (Nat.mul_le_mul_right_iff (pow_pos hq0 (r+ℓ))).mp
  rw [mul_right_comm R,←pow_add]
  exact (Nat.mul_le_mul_right _ (h1.trans h2)).trans (by rw [←pow_add];exact Nat.pow_le_pow_right hq0 (by omega))
end
end CubicRows
end

section
/- SparseRows -/
namespace CubicRows
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical

variable {K S ι τ G : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  {E F : K[X]} [Fintype (AdjoinRoot E)ˣ] {d a r ℓ : ℕ}

/-- Quantitative requirements on a family of multiplier samples. -/
structure Mixing [CommGroup G] (U : Finset ι) (u : ι → G) (q a r : ℕ) : Prop where
  size : q^r ≤ q^a*U.card
  spec : ∃ A : ℝ, A^2 ≤ (q:ℝ)^a*q^r ∧
    ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖moment U u χ‖ ≤ A

theorem sparse_rows (he : E.Monic) (hs : Squarefree E) (hf : IsCoprime F E)
    (hd : d ≤ E.natDegree) (R : Finset K[X])
    (hr : ∀ J ∈ R, J.Monic ∧ J.natDegree = d ∧ IsCoprime J E)
    (U : Finset ι) (u : ι → (AdjoinRoot E)ˣ × S)
    (V : Finset τ) (v : τ → (AdjoinRoot E)ˣ × S)
    (hu : Mixing U u (Fintype.card K) a r) (hv : Mixing V v (Fintype.card K) a ℓ)
    (ha : 1 ≤ a) (hg : E.natDegree+100*a ≤ d+(r+ℓ))
    (hS : Fintype.card S ≤ Fintype.card K ^ a)
    {f : (AdjoinRoot E)ˣ × S → ℝ} (hw : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hc : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hm : ∀ s, μ ≤ fiberMean f s)
    (hl : ∀ J, ∀ hj : J ∈ R, ∃ s, 2*pairScore U u V v f (seed hf (hr J hj).2.2,s) <
      μ*U.card*V.card) :
    R.card * (Fintype.card K)^(89*a) ≤ (Fintype.card K)^d := by
  obtain ⟨A,hA,hu'⟩ := hu.spec
  obtain ⟨B,hB,hv'⟩ := hv.spec
  exact pay_exponents Fintype.one_lt_card ha hg hS hu.size hv.size hμ hc hA hB
    (thin_rows he hs hf hd R hr U u V v hu' hv' hw hμ hm hl)

end
end CubicRows
end

section
/- SlotMix -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical
variable {ι T G : Type*} [Fintype ι] [CommGroup G] {q a r : ℕ}

def packet (g : T → G) (v : ι → T) := ∏ i, g (v i)

theorem packet_moment (U : ι → Finset T) (g : T → G) (χ : G →* ℂˣ) :
    moment (Fintype.piFinset U) (packet g) χ = ∏ i, moment (U i) g χ := by
  unfold moment
  rw [prod_univ_sum U (fun _ x => (χ (g x) : ℂ))]
  exact sum_congr rfl fun v _ => by rw [packet,map_prod,Units.coe_prod]

theorem packet_mixing (U : ι → Finset T) (g : T → G) (d H : ι → ℕ)
    (hr : ∑ i, d i = r) (hc : ∏ i, H i ≤ q^a)
    (hs : ∀ i, q^(d i) ≤ H i * (U i).card)
    (he : ∀ i, ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖moment (U i) g χ‖^2 ≤ (H i:ℝ)*q^(d i)) :
    Mixing (Fintype.piFinset U) (packet g) q a r := by
  constructor
  · rw [Fintype.card_piFinset,←hr,←prod_pow_eq_pow_sum]
    refine (prod_le_prod (fun i _ => hs i)).trans ?_
    rw [prod_mul_distrib]
    exact Nat.mul_le_mul_right _ hc
  · refine ⟨Real.sqrt ((q:ℝ)^a*q^r), (Real.sq_sqrt (by positivity)).le,?_⟩
    intro χ hχ
    apply Real.le_sqrt_of_sq_le
    rw [packet_moment,norm_prod,←prod_pow]
    refine (prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => he i χ hχ)).trans ?_
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,hr,←Nat.cast_prod]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
end
end CubicRows
end

section
/- PieceTransfer -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K S : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] {j k m h : ℕ}
  {E I F J D Q P L T A₀ C₀ : K[X]} {c : K}

theorem piece_transfer (u : Upper K S j) (hi : I ≠ 0) (hI : derivative I = 0)
    (hei : IsCoprime E I) (hp : P.Monic) (hs : Squarefree P) (hb : IsCoprime (E*I*D) P)
    (hq : Q.Monic) (hq0 : 0 < Q.natDegree) (hh : Q.natDegree < P.natDegree)
    (hcq : IsCoprime (E*I*D) Q) (hpq : IsCoprime P Q)
    (he : E ≠ 0) (hd : D ≠ 0) (hc : c ≠ 0)
    (hm : 2*P.natDegree+D.natDegree < m) (hm' : 3*Q.natDegree < m)
    (hk : k+3*Q.natDegree = m+P.natDegree)
    (hf : IsCoprime F E) (hj : IsCoprime J E)
    (hr : J*C₀ = C c*E*A₀+F) (X₀ : K[X])
    (ht : (C₀+C c*E*X₀).Monic)
    (ht' : (C₀+C c*E*X₀).natDegree = E.natDegree+I.natDegree+m+j)
    (hh' : h = E.natDegree+I.natDegree+k+j) (f : K[X] → Prop) :
    let t := (mk I (C₀+C c*E*X₀),u.digit (C₀+C c*E*X₀))
    let z := (seed hf hj,1) * key u hb.of_mul_left_left.symm * twist _ (key u hcq.of_mul_left_left.symm)
    ((piece u E I h t z).filter fun L => f (wr (E*D) L)).card =
      ((V K m).filter fun x => ∃ Y, critical c C₀ E D P (X₀+I*x) = Q^3*Y ∧ f Y).card *
        Fintype.card K ^ (P.natDegree-Q.natDegree) := by
  intro t z
  obtain ⟨L₀,hL,hg⟩ := affine_transfer hi hI hp hs hb hq hq0 hh hcq hpq he hd hc hm hm' hk C₀ X₀
  have ht₀ : L₀ ∈ targets (E*I) L₀ k :=
    mem_image.mpr ⟨0,V_mem _ (by simp),by simp⟩
  obtain ⟨hl,hu⟩ := hL L₀ ht₀
  rw [natDegree_mul he hi] at hu
  have hx : L₀ ∈ piece u E I h t z := labeled u hf hj hr hb.of_mul_left_left.symm
    hcq.of_mul_left_left.symm hp hq X₀ ht (by omega) (by omega) (by omega) hl
  unfold piece at hx ⊢
  rw [cell_eq u he hi hei hh' hx]
  exact hg f
end
end CubicRows
end

section
/- BoxMass -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K S : Type*} [Field K] [Fintype K] [CommGroup S] {j k h : ℕ}
  {E I D B L : K[X]}

def boxMass (u : Upper K S j) (B I : K[X]) (h : ℕ)
    (w : AdjoinRoot I × S) (f : K[X] → Prop) :=
  ((M K h).filter fun L => mk I L = w.1 ∧ u.digit L = w.2 ∧ f (wr B L)).card

def cellMass (u : Upper K S j) (E D I : K[X]) (h : ℕ)
    (w : AdjoinRoot I × S) (f : K[X] → Prop) (z : Tag E I S) :=
  ((piece u E I h w z).filter fun L => f (wr (E*D) L)).card

theorem cell_cap (u : Upper K S j) (he : E ≠ 0) (hi : I ≠ 0) (hc : IsCoprime E I)
    (hh : h = E.natDegree+I.natDegree+k+j)
    (w : AdjoinRoot I × S) (f : K[X] → Prop) (z : Tag E I S) :
    cellMass u E D I h w f z ≤ Fintype.card K ^ k := by
  apply (card_filter_le _ _).trans
  by_cases hp : (piece u E I h w z).Nonempty
  · obtain ⟨T,hT⟩ := hp
    unfold piece at hT ⊢
    rw [cell_eq u he hi hc hh hT,targets_card (mul_ne_zero he hi)]
  · rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
    exact Nat.zero_le _

omit [Fintype K] in
theorem critical_unit (hu : IsCoprime B (wr B L)) : IsCoprime B L := by
  obtain ⟨u,v,e⟩ := hu
  refine ⟨u+v*derivative L,-v*derivative B,?_⟩
  unfold wr at e
  linear_combination e

/-- Split by invertible residues only. The unit conclusion is forced
by the coprimality of the critical polynomial with E D. -/
theorem split_mass [Fintype (AdjoinRoot E)ˣ] (u : Upper K S j)
    (w : AdjoinRoot I × S) (f : K[X] → Prop)
    (hf : ∀ Y, f Y → IsCoprime (E*D) Y) (s : (AdjoinRoot I)ˣ × S) (h : ℕ) :
    (∑ z : (AdjoinRoot E)ˣ, cellMass u E D I h w f (z,s)) =
      boxMass u (E*D) I h (w.1*s.1.val,w.2*s.2) f := by
  let R := (M K h).filter fun L => mk I L = w.1*s.1.val ∧
    u.digit L = w.2*s.2 ∧ f (wr (E*D) L)
  let T : Finset (AdjoinRoot E) := univ.image fun z : (AdjoinRoot E)ˣ => z.val
  have hm : Set.MapsTo (mk E) (↑R : Set K[X]) (↑T : Set (AdjoinRoot E)) := by
    intro L hL
    have hu := critical_unit (hf _ (mem_filter.mp hL).2.2.2)
    exact mem_image.mpr ⟨asUnit hu.of_mul_left_left.symm,mem_univ _,rfl⟩
  change _ = R.card
  rw [card_eq_sum_card_fiberwise hm]
  unfold T
  rw [sum_image (fun _ _ _ _ hh => Units.ext hh)]
  refine sum_congr rfl fun z _ => congrArg Finset.card ?_
  ext L
  simp only [piece,cell,R,mem_filter]
  tauto
end
end CubicRows
end

section
/- Proportion -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K S : Type*} [Field K] [Fintype K] [CommGroup S] {j k h : ℕ} {E I D : K[X]}

def proportion (u : Upper K S j) (E D I : K[X]) (h k : ℕ)
    (w : AdjoinRoot I × S) (f : K[X] → Prop) (z : Tag E I S) : ℝ :=
  (cellMass u E D I h w f z : ℝ) / (Fintype.card K:ℝ)^k

theorem prop_range (u : Upper K S j) (he : E ≠ 0) (hi : I ≠ 0) (hc : IsCoprime E I)
    (hh : h = E.natDegree+I.natDegree+k+j)
    (w : AdjoinRoot I × S) (f : K[X] → Prop) (z : Tag E I S) :
    0 ≤ proportion u E D I h k w f z ∧ proportion u E D I h k w f z ≤ 1 := by
  unfold proportion
  have hp : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast cell_cap (D := D) u he hi hc hh w f z

theorem prop_mean [Fintype (AdjoinRoot E)ˣ] (u : Upper K S j) (he : E.Monic)
    (w : AdjoinRoot I × S) (f : K[X] → Prop)
    (hf : ∀ Y, f Y → IsCoprime (E*D) Y) {μ : ℝ} (hμ : 0 ≤ μ)
    (hm : ∀ w, μ * (Fintype.card K:ℝ)^(E.natDegree+k) ≤ boxMass u (E*D) I h w f)
    (s : (AdjoinRoot I)ˣ × S) :
    μ ≤ fiberMean (proportion u E D I h k w f) s := by
  have hcard : Fintype.card (AdjoinRoot E)ˣ ≤ Fintype.card K ^ E.natDegree := by
    let : Finite (AdjoinRoot E) := Finite.of_equiv _ (powerBasisAux' he).equivFun.symm.toEquiv
    have h := Nat.card_le_card_of_injective (Units.val : (AdjoinRoot E)ˣ → AdjoinRoot E)
      Units.val_injective
    rwa [card_ring he,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  have hp : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have ht : (0:ℝ) < Fintype.card (AdjoinRoot E)ˣ := by exact_mod_cast Fintype.card_pos
  unfold fiberMean proportion
  rw [le_div_iff₀ ht]
  simp only [div_eq_mul_inv,←sum_mul]
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),←Nat.cast_sum,split_mass u w f hf]
  refine le_trans ?_ (hm _)
  rw [pow_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hμ) (by positivity)

end
end CubicRows
end

section
/- Fraction -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K S : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] {j k m h : ℕ}
  {E I F J D Q P L T A₀ C₀ : K[X]} {c : K}

def fraction (c : K) (C₀ E D P Q X₀ I : K[X]) (m : ℕ) (f : K[X] → Prop) : ℝ :=
  ((∑ x ∈ V K m, if ∃ Y, critical c C₀ E D P (X₀+I*x) = Q^3*Y ∧ f Y then
    weight c C₀ E D P Q (X₀+I*x) else 0 : ℕ) : ℝ) / (Fintype.card K:ℝ)^m

omit [CharP K 3] in
theorem fraction_eq (c : K) (C₀ E D P Q X₀ I : K[X]) (m : ℕ) (f : K[X] → Prop) :
    fraction c C₀ E D P Q X₀ I m f =
      (((V K m).filter fun x => ∃ Y, critical c C₀ E D P (X₀+I*x) = Q^3*Y ∧ f Y).card : ℝ) *
        (Fintype.card K:ℝ)^(2*Q.natDegree) / (Fintype.card K:ℝ)^m := by
  unfold fraction
  rw [←sum_filter]
  have he (x : K[X]) (hx : ∃ Y, critical c C₀ E D P (X₀+I*x) = Q^3*Y ∧ f Y) :
      weight c C₀ E D P Q (X₀+I*x) = Fintype.card K^(2*Q.natDegree) := by
    obtain ⟨Y,hY,_⟩ := hx
    rw [weight,ite_eq_left (show Q^3 ∣ critical c C₀ E D P (X₀+I*x) from ⟨Y,hY⟩),
      Nat.card_eq_fintype_card]
  rw [sum_congr rfl (fun x hx => he x (mem_filter.mp hx).2),sum_const,smul_eq_mul,
    Nat.cast_mul,Nat.cast_pow]

theorem fraction_transfer (u : Upper K S j) (hi : I ≠ 0) (hI : derivative I = 0)
    (hei : IsCoprime E I) (hp : P.Monic) (hs : Squarefree P) (hb : IsCoprime (E*I*D) P)
    (hq : Q.Monic) (hq0 : 0 < Q.natDegree) (hh : Q.natDegree < P.natDegree)
    (hcq : IsCoprime (E*I*D) Q) (hpq : IsCoprime P Q)
    (he : E ≠ 0) (hd : D ≠ 0) (hc : c ≠ 0)
    (hm : 2*P.natDegree+D.natDegree < m) (hm' : 3*Q.natDegree < m)
    (hk : k+3*Q.natDegree = m+P.natDegree)
    (hf : IsCoprime F E) (hj : IsCoprime J E)
    (hr : J*C₀ = C c*E*A₀+F) (X₀ : K[X])
    (ht : (C₀+C c*E*X₀).Monic)
    (ht' : (C₀+C c*E*X₀).natDegree = E.natDegree+I.natDegree+m+j)
    (hh' : h = E.natDegree+I.natDegree+k+j) (f : K[X] → Prop) :
    let t := (mk I (C₀+C c*E*X₀),u.digit (C₀+C c*E*X₀))
    let z := (seed hf hj,1) * key u hb.of_mul_left_left.symm * twist _ (key u hcq.of_mul_left_left.symm)
    proportion u E D I h k t f z = fraction c C₀ E D P Q X₀ I m f := by
  intro t z
  have H := piece_transfer u hi hI hei hp hs hb hq hq0 hh hcq hpq he hd hc hm hm' hk
    hf hj hr X₀ ht ht' hh' f
  dsimp only at H
  unfold proportion cellMass
  rw [H,fraction_eq,Nat.cast_mul,Nat.cast_pow]
  have hpos : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,mul_assoc,←pow_add,←pow_add,
    show P.natDegree-Q.natDegree+m = 2*Q.natDegree+k by omega]
end
end CubicRows
end

section
/- ShortDensity -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  {j k m h d a r ℓ : ℕ} {E I D F : K[X]} {c : K}
  [Fintype (AdjoinRoot E)ˣ] [Fintype (AdjoinRoot I)ˣ]

def familyMass (c : K) (C₀ E D X₀ I : K[X]) (m : ℕ) (f : K[X] → Prop)
    (U : Finset ι) (P : ι → K[X]) (V : Finset τ) (Q : τ → K[X]) : ℝ :=
  ∑ i ∈ U, ∑ t ∈ V, fraction c C₀ E D (P i) (Q t) X₀ I m f

/-- Assumptions on the multiplier tuples. The Q tuple may have a
different product degree and a different number of factors. -/
structure Samples (u : Upper K S j) (E D I : K[X]) (a r : ℕ)
    (U : Finset ι) (P : ι → K[X]) (p : ι → Tag E I S) : Prop where
  mix : Mixing U p (Fintype.card K) a r
  valid : ∀ i ∈ U, (P i).Monic ∧ (P i).natDegree = r ∧
    ∃ h : IsCoprime (E*I*D) (P i), p i = key u h.of_mul_left_left.symm

variable (u : Upper K S j)
  {U : Finset ι} {V : Finset τ} {P : ι → K[X]} {Q : τ → K[X]}
  {p : ι → Tag E I S} {q : τ → Tag E I S}

omit [Fintype S] [Fintype (AdjoinRoot E)ˣ] [Fintype (AdjoinRoot I)ˣ] in
theorem family_pair (hi : I ≠ 0) (hI : derivative I = 0) (hei : IsCoprime E I)
    (hP : Samples u E D I a r U P p) (hQ : Samples u E D I a ℓ V Q q)
    (hps : ∀ i ∈ U, Squarefree (P i)) (hpq : ∀ i ∈ U, ∀ t ∈ V, IsCoprime (P i) (Q t))
    (hl : 0 < ℓ) (hlr : ℓ < r)
    (he : E ≠ 0) (hd : D ≠ 0) (hc : c ≠ 0)
    (hm : 2*r+D.natDegree < m) (hm' : 3*ℓ < m)
    (hk : k+3*ℓ = m+r) (hh : h = E.natDegree+I.natDegree+k+j)
    {J C₀ A₀ : K[X]} (hf : IsCoprime F E) (hj : IsCoprime J E)
    (hr : J*C₀ = C c*E*A₀+F) (X₀ : K[X])
    (ht : (C₀+C c*E*X₀).Monic)
    (ht' : (C₀+C c*E*X₀).natDegree = E.natDegree+I.natDegree+m+j)
    (f : K[X] → Prop) :
    let w := (mk I (C₀+C c*E*X₀),u.digit (C₀+C c*E*X₀))
    pairScore U p V q (proportion u E D I h k w f) (seed hf hj,1) =
      familyMass c C₀ E D X₀ I m f U P V Q := by
  intro w
  refine sum_congr rfl fun i h₁ => sum_congr rfl fun t h₂ => ?_
  obtain ⟨hp,hrp,hpb,hp'⟩ := hP.valid i h₁
  obtain ⟨hq,hlq,hqb,hq'⟩ := hQ.valid t h₂
  rw [hp',hq']
  exact fraction_transfer u hi hI hei hp (hps i h₁) hpb hq (by omega) (by omega) hqb
    (hpq i h₁ t h₂) he hd hc (by omega) (by omega) (by omega) hf hj hr X₀ ht ht' hh f

end
end CubicRows
end

section
/- PrimeSlots -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical

variable {K S ι : Type*} [Field K] [Fintype K] [CommGroup S] [Fintype ι]
  {E I D : K[X]} {j a r : ℕ} {d : ι → ℕ}

def price (E I : K[X]) (j d : ℕ) := 6*d + ((E*I).natDegree+j+2)^2

/-- The two analytic inputs match the prime count and the complete Hayes
character bound. Ineligible primes have zero weight in the Hayes sum. -/
structure PrimeInput (u : Upper K S j) (E I : K[X]) (d : ℕ) : Prop where
  positive : 0 < d
  primes : Fintype.card K ^ d ≤ 3*d*(CubicRows.primes K d).card
  large : 6*(E*I).natDegree ≤ Fintype.card K ^ d
  hayes : ∀ χ : Tag E I S →* ℂˣ, χ ≠ 1 →
    (d:ℝ) * ‖moment (eligible E I d) (rayOf u E I) χ‖ ≤
      (((E*I).natDegree:ℝ)+j+2)*Real.sqrt ((Fintype.card K:ℝ)^d)

variable (u : Upper K S j)
theorem prime_samples (he : E ≠ 0) (hi : I ≠ 0) (hD : D.Monic) (hD' : Irreducible D)
    (hd : ∀ i, d i < D.natDegree) (hr : ∑ i, d i = r)
    (hc : ∏ i, price E I j (d i) ≤ Fintype.card K ^ a)
    (hin : ∀ i, PrimeInput u E I (d i)) :
    Samples u E D I a r (draws E I d) (fun v => ∏ i, v i) (packet (rayOf u E I)) := by
  constructor
  · refine packet_mixing _ _ d _ hr hc ?_ ?_
    · intro i
      have h := hin i
      exact (eligible_floor he hi h.primes h.large).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · intro i χ hχ
      have h := hin i
      have h₁ : (1:ℝ) ≤ d i := by exact_mod_cast h.positive
      have h₂ := (le_mul_of_one_le_left (norm_nonneg _) h₁).trans (h.hayes χ hχ)
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) ?_
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.le_add_left (((E*I).natDegree+j+2)^2) (6*d i))
  · intro v hv
    obtain ⟨hm,hdeg,hc'⟩ := draw_spec hD hD' hd hv
    refine ⟨hm,hdeg.trans hr,hc',?_⟩
    rw [packet,←draws_ray u hv univ,rayOf,dite_eq_left hc'.of_mul_left_left.symm]

end
end CubicRows
end

section
/- RowDensity -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  {j k m h d a r ℓ : ℕ} {E I D F : K[X]} {c : K}
  [Fintype (AdjoinRoot E)ˣ] [Fintype (AdjoinRoot I)ˣ]
  (u : Upper K S j)
  {U : Finset ι} {V : Finset τ} {P : ι → K[X]} {Q : τ → K[X]}
  {p : ι → Tag E I S} {q : τ → Tag E I S}

/-- A defect can be witnessed by any row representative and any start
of a short class having the given digits. -/
def defect (E D I F : K[X]) (c : K) (m : ℕ) (f : K[X] → Prop)
    (U : Finset ι) (P : ι → K[X]) (V : Finset τ) (Q : τ → K[X]) (μ : ℝ)
    (w : AdjoinRoot I × S) (J : K[X]) :=
  ∃ C₀ A₀ X₀ : K[X], J*C₀ = C c*E*A₀+F ∧ (C₀+C c*E*X₀).Monic ∧
    (C₀+C c*E*X₀).natDegree = E.natDegree+I.natDegree+m+j ∧
    (mk I (C₀+C c*E*X₀),u.digit (C₀+C c*E*X₀)) = w ∧
    2*familyMass c C₀ E D X₀ I m f U P V Q < μ*U.card*V.card

theorem fixed_short_density (hi : I ≠ 0) (hI : derivative I = 0) (hei : IsCoprime E I)
    (hP : Samples u E D I a r U P p) (hQ : Samples u E D I a ℓ V Q q)
    (hps : ∀ i ∈ U, Squarefree (P i)) (hpq : ∀ i ∈ U, ∀ t ∈ V, IsCoprime (P i) (Q t))
    (hl : 0 < ℓ) (hlr : ℓ < r) (he : E.Monic) (hes : Squarefree E)
    (hd : D ≠ 0) (hc : c ≠ 0) (hf : IsCoprime F E)
    (hm : 2*r+D.natDegree < m) (hm' : 3*ℓ < m)
    (hk : k+3*ℓ = m+r) (hh : h = E.natDegree+I.natDegree+k+j)
    (ha : 1 ≤ a) (hg : E.natDegree+100*a ≤ d+(r+ℓ))
    (hS : Fintype.card ((AdjoinRoot I)ˣ × S) ≤ Fintype.card K ^ a)
    {f : K[X] → Prop} (hunit : ∀ Y, f Y → IsCoprime (E*D) Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ w, μ * (Fintype.card K:ℝ)^(E.natDegree+k) ≤ boxMass u (E*D) I h w f)
    (hord : d ≤ E.natDegree) (R : Finset K[X])
    (hr : ∀ J ∈ R, J.Monic ∧ J.natDegree = d ∧ IsCoprime J E)
    (w : AdjoinRoot I × S)
    (hbad : ∀ J ∈ R, defect u E D I F c m f U P V Q μ w J) :
    R.card * (Fintype.card K)^(89*a) ≤ (Fintype.card K)^d := by
  refine sparse_rows he hes hf hord R hr U p V q hP.mix hQ.mix ha hg hS
    (prop_range u he.ne_zero hi hei hh w f) hμ hcost (prop_mean u he w f hunit hμ hbox) ?_
  intro J hJ
  obtain ⟨C₀,A₀,X₀,h₁,h₂,h₃,rfl,h₄⟩ := hbad J hJ
  refine ⟨1,?_⟩
  have ht := family_pair u hi hI hei hP hQ hps hpq hl hlr he.ne_zero hd hc hm hm' hk hh hf
    (hr J hJ).2.2 h₁ X₀ h₂ h₃ f
  dsimp only at ht
  rwa [ht]
end
end CubicRows
end

section
/- Classes -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical

theorem sparse_classes {α β : Type*} [Fintype β] (R : Finset α) (p : β → α → Prop)
    [dec : DecidablePred (fun x => ∃ b, p b x)]
    {q a d : ℕ} (hq : 0 < q) (hc : Fintype.card β ≤ q^a)
    (h : ∀ b, (R.filter (p b)).card * q^(89*a) ≤ q^d) :
    (R.filter (fun x => ∃ b, p b x)).card * q^(88*a) ≤ q^d := by
  have ht : R.filter (fun x => ∃ b, p b x) = univ.biUnion fun b => R.filter (p b) := by
    ext x
    simp only [mem_biUnion,mem_filter,mem_univ,true_and,exists_and_left]
  apply (Nat.mul_le_mul_right_iff (pow_pos hq a)).mp
  rw [ht,mul_assoc,←pow_add,show 88*a+a=89*a by omega]
  calc
    _ ≤ (∑ b, (R.filter (p b)).card) * q^(89*a) :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ _b : β, q^d := by rw [sum_mul]; exact sum_le_sum fun b _ => h b
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul,mul_comm (q^d)]
      exact Nat.mul_le_mul_right _ hc
variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  {j k m h d a r ℓ : ℕ} {E I D F : K[X]} {c : K}
  [Fintype (AdjoinRoot E)ˣ] [Fintype (AdjoinRoot I)ˣ]
  (u : Upper K S j)
  {U : Finset ι} {V : Finset τ} {P : ι → K[X]} {Q : τ → K[X]}
  {p : ι → Tag E I S} {q : τ → Tag E I S}

/-- Uniform over all short classes at once for the same E, D and sample families. -/
theorem uniform_short_density (hi : I ≠ 0) (hI : derivative I = 0) (hei : IsCoprime E I)
    (hP : Samples u E D I a r U P p) (hQ : Samples u E D I a ℓ V Q q)
    (hps : ∀ i ∈ U, Squarefree (P i)) (hpq : ∀ i ∈ U, ∀ t ∈ V, IsCoprime (P i) (Q t))
    (hl : 0 < ℓ) (hlr : ℓ < r) (he : E.Monic) (hes : Squarefree E)
    (hd : D ≠ 0) (hc : c ≠ 0) (hf : IsCoprime F E)
    (hm : 2*r+D.natDegree < m) (hm' : 3*ℓ < m)
    (hk : k+3*ℓ = m+r) (hh : h = E.natDegree+I.natDegree+k+j)
    (ha : 1 ≤ a) (hg : E.natDegree+100*a ≤ d+(r+ℓ))
    (hS : Fintype.card ((AdjoinRoot I)ˣ × S) ≤ Fintype.card K ^ a)
    {f : K[X] → Prop} (hunit : ∀ Y, f Y → IsCoprime (E*D) Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ w, μ * (Fintype.card K:ℝ)^(E.natDegree+k) ≤ boxMass u (E*D) I h w f)
    (hord : d ≤ E.natDegree) (R : Finset K[X])
    (hr : ∀ J ∈ R, J.Monic ∧ J.natDegree = d ∧ IsCoprime J E)
    (hclass : I.natDegree ≤ a) (hsize : Fintype.card S ≤ Fintype.card K ^ (a-I.natDegree)) :
    (R.filter fun J => ∃ w, defect u E D I F c m f U P V Q μ w J).card *
      Fintype.card K ^ (88*a) ≤ Fintype.card K ^ d := by
  let : Fintype (AdjoinRoot I) := Fintype.ofEquiv _ (powerBasis hi).basis.equivFun.symm.toEquiv
  have hcard : Fintype.card (AdjoinRoot I × S) ≤ Fintype.card K ^ a := by
    rw [Fintype.card_prod,Fintype.card_congr (powerBasis hi).basis.equivFun.toEquiv,
      Fintype.card_fun,Fintype.card_fin,powerBasis_dim]
    exact (Nat.mul_le_mul_left _ hsize).trans_eq (by rw [←pow_add,Nat.add_sub_of_le hclass])
  refine sparse_classes (d := d) (dec := (fun _ => Classical.propDecidable _)) R (defect u E D I F c m f U P V Q μ) Fintype.card_pos hcard ?_
  intro w
  exact fixed_short_density u hi hI hei hP hQ hps hpq hl hlr he hes hd hc hf hm hm' hk hh
    ha hg hS hunit hμ hcost hbox hord _ (fun J h => hr J (mem_filter.mp h).1)
    w (fun _ h => (mem_filter.mp h).2)
end
end CubicRows
end

section
/- PrimeDensity -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical

variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  {j k m h d a r ℓ : ℕ} {E I D F : K[X]} {c : K}
  [Fintype (AdjoinRoot E)ˣ] [Fintype (AdjoinRoot I)ˣ]
  (u : Upper K S j)
  [Fintype ι] [Fintype τ] {dP : ι → ℕ} {dQ : τ → ℕ}

/-- Simultaneous exception bound for the product sampling law. -/
theorem prime_density (hi : I ≠ 0) (hI : derivative I = 0) (hei : IsCoprime E I)
    (hD : D.Monic) (hD' : Irreducible D)
    (hdP : ∀ i, dP i < D.natDegree) (hdQ : ∀ t, dQ t < D.natDegree)
    (hrP : ∑ i, dP i = r) (hrQ : ∑ t, dQ t = ℓ)
    (hcP : ∏ i, price E I j (dP i) ≤ Fintype.card K ^ a)
    (hcQ : ∏ t, price E I j (dQ t) ≤ Fintype.card K ^ a)
    (hpi : ∀ i, PrimeInput u E I (dP i)) (hqi : ∀ t, PrimeInput u E I (dQ t))
    (hdist : Function.Injective dP) (hsep : ∀ i t, dP i ≠ dQ t)
    (hl : 0 < ℓ) (hlr : ℓ < r) (he : E.Monic) (hes : Squarefree E)
    (hc : c ≠ 0) (hf : IsCoprime F E)
    (hm : 2*r+D.natDegree < m) (hm' : 3*ℓ < m)
    (hk : k+3*ℓ = m+r) (hh : h = E.natDegree+I.natDegree+k+j)
    (ha : 1 ≤ a) (hg : E.natDegree+100*a ≤ d+(r+ℓ))
    {f : K[X] → Prop} (hunit : ∀ Y, f Y → IsCoprime (E*D) Y)
    {μ : ℝ} (hμ : 0 ≤ μ) (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ w, μ * (Fintype.card K:ℝ)^(E.natDegree+k) ≤ boxMass u (E*D) I h w f)
    (hord : d ≤ E.natDegree) (R : Finset K[X])
    (hr : ∀ J ∈ R, J.Monic ∧ J.natDegree = d ∧ IsCoprime J E)
    (hclass : I.natDegree ≤ a) (hsize : Fintype.card S ≤ Fintype.card K ^ (a-I.natDegree)) :
    (R.filter fun J => ∃ w, defect u E D I F c m f
      (draws E I dP) (fun v => ∏ i, v i) (draws E I dQ) (fun v => ∏ i, v i) μ w J).card *
      Fintype.card K ^ (88*a) ≤ Fintype.card K ^ d := by
  let : Fintype (AdjoinRoot I) := Fintype.ofEquiv _ (powerBasis hi).basis.equivFun.symm.toEquiv
  have hS : Fintype.card ((AdjoinRoot I)ˣ × S) ≤ Fintype.card K ^ a := by
    rw [Fintype.card_prod]
    refine (Nat.mul_le_mul (Fintype.card_le_of_injective _ (Units.val_injective (α := AdjoinRoot I))) hsize).trans ?_
    rw [Fintype.card_congr (powerBasis hi).basis.equivFun.toEquiv,
      Fintype.card_fun,Fintype.card_fin,powerBasis_dim,←pow_add,Nat.add_sub_of_le hclass]
  exact uniform_short_density u hi hI hei
    (prime_samples u he.ne_zero hi hD hD' hdP hrP hcP hpi)
    (prime_samples u he.ne_zero hi hD hD' hdQ hrQ hcQ hqi)
    (fun _ hx => draws_squarefree hx hdist)
    (fun _ hx _ hy => draws_separated hx hy hsep)
    hl hlr he hes hD.ne_zero hc hf hm hm' hk hh ha hg hS hunit hμ hcost hbox hord R hr hclass hsize
end
end CubicRows
end

section
/- Exclude -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3]
  {P Q E I D p : K[X]} {m : ℕ} {c : K}

omit [CharP K 3] in
theorem slot_dvd (hs : Squarefree P) (hp : p ∣ P) (hb : IsCoprime (E*D) P)
    {C₀ x Y : K[X]} (hy : critical c C₀ E D P x = Q^3*Y) (hd : p ∣ Y) :
    p ∣ C₀+C c*E*x := by
  let T := C₀+C c*E*x
  have h' : p ∣ critical c C₀ E D P x := by rw [hy];exact dvd_mul_of_dvd_right hd _
  have h : p ∣ (E*D*derivative P)*T := by
    have h₁ : critical c C₀ E D P x =
        (E*D*derivative P)*T + P*(E*D*derivative T - derivative (E*D)*T) := by
      change wr (E*D) (T*P) = _
      rw [wr,derivative_mul];ring
    rw [h₁] at h'
    exact (dvd_add_left (dvd_mul_of_dvd_left hp _)).mp h'
  have ht : IsCoprime P (derivative P) := PerfectField.separable_iff_squarefree.mpr hs
  exact ((hb.symm.mul_right ht).of_isCoprime_of_dvd_left hp).dvd_of_dvd_mul_left h

theorem slot_mass (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree+p.natDegree < m)
    (hp : p ≠ 0) (ht : IsCoprime (E*I) p) (hb : IsCoprime (E*I*D) Q)
    (hpq : IsCoprime P Q) (hp' : p ∣ P) (hc : c ≠ 0) (C₀ X₀ : K[X]) :
    (∑ z ∈ V K m, if p ∣ C₀+C c*E*(X₀+I*z) then weight c C₀ E D P Q (X₀+I*z) else 0)
      ≤ Fintype.card K ^ (m-p.natDegree) := by
  rw [←sum_filter]
  by_cases hne : ((V K m).filter fun z => p ∣ C₀+C c*E*(X₀+I*z)).Nonempty
  · obtain ⟨z₀,hz₀⟩ := hne
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz₀
    have hsub : ((V K m).filter fun z => p ∣ C₀+C c*E*(X₀+I*z)) ⊆
        targets p z₀ (m-p.natDegree) := by
      intro z hmem
      obtain ⟨hv,hd⟩ := mem_filter.mp hmem
      rw [targets_iff hp,Nat.add_sub_of_le (by omega : p.natDegree ≤ m)]
      refine ⟨?_,(degree_sub_le _ _).trans_lt (max_lt (V_small hv) (V_small hz))⟩
      have hu : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      apply ((isCoprime_mul_unit_left_left hu (E*I) p).mpr ht).symm.dvd_of_dvd_mul_left
      convert dvd_sub hd hz' using 1
      ring
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans ?_
    unfold targets
    rw [sum_image (fun _ _ _ _ he => mul_left_cancel₀ hp (add_left_cancel he))]
    simp_rw [show ∀ z : K[X], X₀+I*(z₀+p*z) = X₀+I*z₀+I*p*z from fun z => by ring]
    exact (short_mass h hq (by omega : 3*Q.natDegree < m-p.natDegree)
      hb.of_mul_left_left.of_mul_left_left hb.of_mul_left_right hpq
      (hb.of_mul_left_left.of_mul_left_right.mul_left (hpq.of_isCoprime_of_dvd_left hp')) hc C₀ _).le
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    exact Nat.zero_le _
end
end CubicRows
end

section
/- Loss -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {P Q E I D : K[X]} {m s a : ℕ} {c : K} {d : ι → ℕ} {v : ι → K[X]}

theorem slot_loss (hv : v ∈ draws E I d) (hP : P = ∏ i, v i) (hs : Squarefree P)
    (hb : IsCoprime (E*D) P) (h : Q.Monic) (hq : 0 < Q.natDegree)
    (hm : ∀ i, 3*Q.natDegree+d i < m) (hmin : ∀ i, s ≤ d i)
    (ht : IsCoprime (E*I*D) Q) (hpq : IsCoprime P Q) (hc : c ≠ 0)
    (C₀ X₀ : K[X]) (f : K[X] → Prop) :
    fraction c C₀ E D P Q X₀ I m f ≤
      fraction c C₀ E D P Q X₀ I m (fun Y => f Y ∧ IsCoprime P Y) +
      (Fintype.card ι:ℝ)/(Fintype.card K:ℝ)^s := by
  let W := fun z => weight c C₀ E D P Q (X₀+I*z)
  let ok := fun g : K[X] → Prop => fun z => ∃ Y, critical c C₀ E D P (X₀+I*z) = Q^3*Y ∧ g Y
  let g := fun Y => f Y ∧ IsCoprime P Y
  let bad := fun i z => if v i ∣ C₀+C c*E*(X₀+I*z) then W z else 0
  have hd (i : ι) : v i ∣ P := hP.symm ▸ dvd_prod_of_mem v (mem_univ i)
  have hstep (z : K[X]) : (if ok f z then W z else 0) ≤
      (if ok g z then W z else 0) + ∑ i, bad i z := by
    split
    · next hz =>
      by_cases hz' : ok g z
      · rw [ite_eq_left hz'];exact Nat.le_add_right _ _
      obtain ⟨Y,hy,hy'⟩ := hz
      have hex : ∃ i, v i ∣ Y := by
        by_contra! hno
        apply hz'
        refine ⟨Y,hy,hy',?_⟩
        rw [hP]
        exact IsCoprime.prod_left fun i _ => (info hv i).2.1.coprime_iff_not_dvd.mpr (hno i)
      obtain ⟨i,hi⟩ := hex
      have he : bad i z = W z := ite_eq_left (slot_dvd hs (hd i) hb hy hi)
      exact (he.symm.le.trans (single_le_sum (f := fun i => bad i z)
        (fun _ _ => Nat.zero_le _) (mem_univ i))).trans (Nat.le_add_left _ _)
    · exact Nat.zero_le _
  have hi (i : ι) : (∑ z ∈ V K m, bad i z)*Fintype.card K^s ≤ Fintype.card K^m := by
    obtain ⟨hv',_,hdeg,hu⟩ := info hv i
    refine (Nat.mul_le_mul_right _ (slot_mass h hq (by rw [hdeg];exact hm i)
      hv'.ne_zero hu.symm ht hpq (hd i) hc C₀ X₀)).trans ?_
    rw [←pow_add,hdeg]
    have := hmin i
    have := hm i
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have hsum : (∑ z ∈ V K m, ∑ i, bad i z)*Fintype.card K^s ≤ Fintype.card ι*Fintype.card K^m := by
    rw [sum_comm,sum_mul]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => hi i))
  have hpos : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hmain := sum_le_sum (s := V K m) (fun z _ => hstep z)
  rw [sum_add_distrib] at hmain
  unfold fraction
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmain) (by positivity)).trans ?_
  rw [Nat.cast_add,add_div]
  exact add_le_add le_rfl ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by exact_mod_cast hsum))
end
end CubicRows
end

section
/- SelectedMass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι] [Fintype τ]
  {E I D : K[X]} {m s a ℓ : ℕ} {c : K} {dP : ι → ℕ} {dQ : τ → ℕ}

def smoothUnit (E D : K[X]) (a : ℕ) (Y : K[X]) :=
  Y ≠ 0 ∧ IsCoprime (E*D) Y ∧
    ∀ p : K[X], p.Monic → Irreducible p → p ∣ Y → p.natDegree ≤ 100*a

def picked (c : K) (C₀ E D P Q X₀ I : K[X]) (m a : ℕ) : ℝ :=
  ((∑ z ∈ V K m, if selected c C₀ E D P Q (100*a) (X₀+I*z)
    then weight c C₀ E D P Q (X₀+I*z) else 0 : ℕ):ℝ) / (Fintype.card K:ℝ)^m

omit [CharP K 3] in
theorem picked_eq (C₀ E D P Q X₀ I : K[X]) :
    picked c C₀ E D P Q X₀ I m a =
    fraction c C₀ E D P Q X₀ I m (fun Y => smoothUnit E D a Y ∧ IsCoprime P Y) := by
  have h (x : K[X]) : selected c C₀ E D P Q (100*a) x ↔
      ∃ Y, critical c C₀ E D P x = Q^3*Y ∧ smoothUnit E D a Y ∧ IsCoprime P Y := by
    constructor
    · rintro ⟨Y,hy,hn,hu,hs⟩
      exact ⟨Y,hy,⟨hn,hu.of_mul_left_left,hs⟩,hu.of_mul_left_right⟩
    · rintro ⟨Y,hy,⟨hn,hu,hs⟩,hp⟩
      exact ⟨Y,hy,hn,hu.mul_left hp,hs⟩
  simp only [picked,fraction,h]

def pickedMass (c : K) (C₀ E D X₀ I : K[X]) (m a : ℕ) (dP : ι → ℕ) (dQ : τ → ℕ) :=
  ∑ v ∈ draws E I dP, ∑ w ∈ draws E I dQ, picked c C₀ E D (∏ i, v i) (∏ t, w t) X₀ I m a

theorem picked_loss (hD : D.Monic) (hD' : Irreducible D)
    (hdP : ∀ i, dP i < D.natDegree) (hdQ : ∀ t, dQ t < D.natDegree)
    (hrQ : ∑ t, dQ t = ℓ) (hl : 0 < ℓ)
    (hdist : Function.Injective dP) (hsep : ∀ i t, dP i ≠ dQ t)
    (hm : ∀ i, 3*ℓ+dP i < m) (hmin : ∀ i, s ≤ dP i) (hc : c ≠ 0)
    (C₀ X₀ : K[X]) :
    familyMass c C₀ E D X₀ I m (smoothUnit E D a)
      (draws E I dP) (fun v => ∏ i, v i) (draws E I dQ) (fun w => ∏ t, w t) ≤
    pickedMass c C₀ E D X₀ I m a dP dQ +
      (Fintype.card ι:ℝ)/(Fintype.card K:ℝ)^s * (draws E I dP).card * (draws E I dQ).card := by
  let e := (Fintype.card ι:ℝ)/(Fintype.card K:ℝ)^s
  have he : e * (draws E I dP).card * (draws E I dQ).card =
      ∑ _v ∈ draws E I dP, ∑ _w ∈ draws E I dQ, e := by
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]; ring
  unfold pickedMass familyMass
  rw [he,←sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨_,_,hu⟩ := draw_spec hD hD' hdP hv
  obtain ⟨hq,hdeg,hb⟩ := draw_spec hD hD' hdQ hw
  have hq' := hdeg.trans hrQ
  rw [picked_eq]
  exact slot_loss hv rfl (draws_squarefree hv hdist)
    (hu.of_mul_left_left.of_mul_left_left.mul_left hu.of_mul_left_right) hq
    (by omega) (fun i => by rw [hq'];exact hm i) hmin hb (draws_separated hv hw hsep) hc C₀ X₀ _
end
end CubicRows
end

section
/- SelectedDensity -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical

variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  {j k m h d s a r ℓ : ℕ} {E I D F : K[X]} {c : K}
  [Fintype (AdjoinRoot E)ˣ] [Fintype (AdjoinRoot I)ˣ]
  (u : Upper K S j)
  [Fintype ι] [Fintype τ] {dP : ι → ℕ} {dQ : τ → ℕ}

/-- A single exceptional set works for every admissible affine short class.
The threshold here uses the full selected predicate, including coprimality with P. -/
theorem selected_density (hi : I ≠ 0) (hI : derivative I = 0) (hei : IsCoprime E I)
    (hD : D.Monic) (hD' : Irreducible D)
    (hdP : ∀ i, dP i < D.natDegree) (hdQ : ∀ t, dQ t < D.natDegree)
    (hrP : ∑ i, dP i = r) (hrQ : ∑ t, dQ t = ℓ)
    (hcP : ∏ i, price E I j (dP i) ≤ Fintype.card K ^ a)
    (hcQ : ∏ t, price E I j (dQ t) ≤ Fintype.card K ^ a)
    (hpi : ∀ i, PrimeInput u E I (dP i)) (hqi : ∀ t, PrimeInput u E I (dQ t))
    (hdist : Function.Injective dP) (hsep : ∀ i t, dP i ≠ dQ t)
    (hl : 0 < ℓ) (hlr : ℓ < r) (he : E.Monic) (hes : Squarefree E)
    (hc : c ≠ 0) (hf : IsCoprime F E)
    (hm : 2*r+D.natDegree < m) (hm' : 3*ℓ < m)
    (hk : k+3*ℓ = m+r) (hh : h = E.natDegree+I.natDegree+k+j)
    (ha : 1 ≤ a) (hg : E.natDegree+100*a ≤ d+(r+ℓ))
    (hgap : 3*ℓ+D.natDegree ≤ m)
    (hmin : ∀ i, s ≤ dP i) (hbudget : 4*Fintype.card ι*Fintype.card K^a ≤ Fintype.card K^s)
    {μ : ℝ} (hμ : 0 ≤ μ) (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ w, μ * (Fintype.card K:ℝ)^(E.natDegree+k) ≤ boxMass u (E*D) I h w (smoothUnit E D a))
    (hord : d ≤ E.natDegree) (R : Finset K[X])
    (hr : ∀ J ∈ R, J.Monic ∧ J.natDegree = d ∧ IsCoprime J E)
    (hclass : I.natDegree ≤ a) (hsize : Fintype.card S ≤ Fintype.card K ^ (a-I.natDegree)) :
    (R.filter fun J => ∃ C₀ A₀ X₀ : K[X], J*C₀ = C c*E*A₀+F ∧
      (C₀+C c*E*X₀).Monic ∧ (C₀+C c*E*X₀).natDegree = E.natDegree+I.natDegree+m+j ∧
      4*pickedMass c C₀ E D X₀ I m a dP dQ < μ*(draws E I dP).card*(draws E I dQ).card).card *
      Fintype.card K ^ (88*a) ≤ Fintype.card K ^ d := by
  have hb := prime_density u hi hI hei hD hD' hdP hdQ hrP hrQ hcP hcQ hpi hqi hdist hsep
    hl hlr he hes hc hf hm hm' hk hh ha hg
    (f := smoothUnit E D a) (fun _ h => h.2.1) hμ hcost hbox hord R hr hclass hsize
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) hb
  intro J hJ
  obtain ⟨hJ,C₀,A₀,X₀,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hJ
  refine mem_filter.mpr ⟨hJ,_,C₀,A₀,X₀,h₁,h₂,h₃,rfl,?_⟩
  have hq : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have heps : 4*((Fintype.card ι:ℝ)/(Fintype.card K:ℝ)^s) ≤ μ := by
    apply le_trans (b := 1/(Fintype.card K:ℝ)^a)
    · rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast hbudget
    · rw [div_le_iff₀ (by positivity),mul_comm]
      exact hcost
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg (α := ℝ) (draws E I dP).card))
      (Nat.cast_nonneg (draws E I dQ).card)
  have hdim (i : ι) : 3*ℓ+dP i < m := by
    have hd := hdP i
    omega
  have ht := picked_loss (a := a) (I := I) (E := E) hD hD' hdP hdQ hrQ hl hdist hsep hdim hmin hc C₀ X₀
  linarith only [h₄,hu,ht]
end
end CubicRows
end
