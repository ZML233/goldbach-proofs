import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram05
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram01
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram04
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.Gram02

/- SPDX-License-Identifier: Apache-2.0
   Complementary divisor estimates for the left Gram form. -/

-- LGGeomAtlas
section
/-! Reindex the whole relation, preserving every multiplicity. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}

set_option maxHeartbeats 2000000 in
lemma align {I J : Type} (U : Finset I) (W : Finset J) (Q : I → J → Prop)
    (g : I → ℝ) (h : J → ℝ)
    (hu : ∀ i ∈ U, ∃ j ∈ W, Q i j) (hw : ∀ j ∈ W, ∃ i ∈ U, Q i j)
    (hi : ∀ i i' j, Q i j → Q i' j → i=i') (hj : ∀ i j j', Q i j → Q i j' → j=j')
    (he : ∀ i j, Q i j → g i=h j) :
    ∑ i ∈ U, g i = ∑ j ∈ W, h j := by
  choose φ hp hφ using hu
  refine sum_bij φ hp ?_ ?_ (fun i h => he _ _ (hφ i h))
  · intro i hu i' hv h
    exact hi _ _ _ (hφ _ hu) (h.symm ▸ hφ _ hv)
  · intro j hj'
    obtain ⟨i,hi,hm⟩ := hw _ hj'
    exact ⟨i,hi,hj _ _ _ (hφ _ hi) hm⟩

set_option maxHeartbeats 2000000 in
abbrev Dual (M : F[X]) := V F M.natDegree × V F M.natDegree
set_option maxHeartbeats 2000000 in
abbrev Atlas (S P R : F[X]) := Σ _u : Dual S, Dual P × Dual R

variable [Fintype F]
set_option maxHeartbeats 2000000 in
def charts (S P R : F[X]) : Finset (Atlas S P R) :=
  (unitsAt S).sigma fun u => (lifts S u.1.val u.2.val P) ×ˢ (lifts S u.1.val u.2.val R)

set_option maxHeartbeats 2000000 in
def network (S P R : F[X]) (f k : ℕ)
    (w : (Fin f → F) × (Fin f → F)) (v : V F k × Atlas S P R) : Prop :=
  ∃ E A : V F (P*R*S).natDegree, Trunc (P*R*S) w.1 w.2 E.val A.val v.1.val ∧
    Coord S P R E.val v.2.1.1.val v.2.2.1.1.val v.2.2.2.1.val ∧
    Coord S P R A.val v.2.1.2.val v.2.2.1.2.val v.2.2.2.2.val

set_option maxHeartbeats 2000000 in
theorem charts_mem {w w' : F[X]} {u : Dual S} {x : Dual P} {y : Dual R}
    (hpr : IsCoprime P R)
    (h : Coord S P R w u.1.val x.1.val y.1.val)
    (h' : Coord S P R w' u.2.val x.2.val y.2.val) :
    (⟨u,(x,y)⟩ : Atlas S P R) ∈ charts S P R ↔ P*R*S ∣ w'*w-1 := by
  rw [mul_comm w' w,coord_det hpr h h']
  simp only [charts,mem_sigma,unitsAt,mem_filter,mem_univ,true_and,lifts,mem_product]

set_option maxHeartbeats 2000000 in
theorem charts_cover (hS : S ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0) (hpr : IsCoprime P R)
    (hn : 0 < (P*R*S).natDegree) (hf : k+(P*R*S).natDegree=f)
    (w : (Fin f → F) × (Fin f → F)) (hw : Rel (P*R*S) w.1 w.2) :
    ∃ v ∈ (univ : Finset (V F k)) ×ˢ charts S P R, network S P R f k w v := by
  have hc := mul_ne_zero (mul_ne_zero hP hR) hS
  obtain ⟨e,E,A,ht⟩ := trunc_exists hw hf
  obtain ⟨hE,hA⟩ := link_degs hc ht.1
  obtain ⟨u,x,y,hx⟩ := coord_project hS hP hR E
  obtain ⟨u',x',y',hy⟩ := coord_project hS hP hR A
  refine ⟨(e,⟨(u,u'),(x,x'),(y,y')⟩),mem_product.mpr ⟨mem_univ _,?_⟩,
    ⟨E,link_mem hn hE⟩,⟨A,link_mem hn hA⟩,ht,hx,hy⟩
  exact (charts_mem (u:=(u,u')) (x:=(x,x')) (y:=(y,y')) hpr hx hy).mpr ht.1.1

set_option maxHeartbeats 2000000 in
theorem charts_onto (hS : S ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0) (hpr : IsCoprime P R)
    (hn : 0 < (P*R*S).natDegree) (hf : k+(P*R*S).natDegree=f)
    (v : V F k × Atlas S P R) (hv : v ∈ univ ×ˢ charts S P R) :
    ∃ w : (Fin f → F) × (Fin f → F), Rel (P*R*S) w.1 w.2 ∧ network S P R f k w v := by
  rcases v with ⟨e,u,x,y⟩
  obtain ⟨E,hE⟩ := coord_lift hS hP hR hpr u.1 x.1.val y.1.val
  obtain ⟨A,hA⟩ := coord_lift hS hP hR hpr u.2 x.2.val y.2.val
  have hd := (charts_mem (u:=u) (x:=x) (y:=y) hpr hE hA).mp (mem_product.mp hv).2
  obtain ⟨w,w',hw⟩ := trunc_lift (mul_ne_zero (mul_ne_zero hP hR) hS)
    hn hf e.property E.property A.property hd
  exact ⟨(w,w'),⟨_,_,hw.1⟩,E,A,hw,hE,hA⟩

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
theorem charts_unique (hS : S ≠ 0) {w : (Fin f → F) × (Fin f → F)}
    {v v' : V F k × Atlas S P R} (hv : network S P R f k w v)
    (hv' : network S P R f k w v') : v=v' := by
  rcases v with ⟨e,⟨a,b⟩,⟨x,y⟩,⟨i,j⟩⟩
  rcases v' with ⟨e',⟨a',b'⟩,⟨x',y'⟩,⟨i',j'⟩⟩
  obtain ⟨E,A,ht,hE,hA⟩ := hv
  obtain ⟨E',A',ht',hE',hA'⟩ := hv'
  obtain ⟨eqE,eqA,eqe⟩ := trunc_keys ht ht'
  obtain rfl := Subtype.ext eqE
  obtain rfl := Subtype.ext eqA
  obtain rfl : e=e' := Subtype.ext eqe
  obtain ⟨ha,hx,hi⟩ := coord_unique hS hE hE' a.property a'.property x.property
    x'.property i.property i'.property
  obtain ⟨hb,hy,hj⟩ := coord_unique hS hA hA' b.property b'.property y.property
    y'.property j.property j'.property
  rw [show a=a' from Subtype.ext ha,show b=b' from Subtype.ext hb,
    show x=x' from Subtype.ext hx,show y=y' from Subtype.ext hy,
    show i=i' from Subtype.ext hi,show j=j' from Subtype.ext hj]

omit [Fintype F] in
set_option maxHeartbeats 2000000 in
theorem charts_fixed (hS : S ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0) (hpr : IsCoprime P R)
    {w w' : (Fin f → F) × (Fin f → F)} {v : V F k × Atlas S P R}
    (hv : network S P R f k w v) (hv' : network S P R f k w' v) : w=w' := by
  obtain ⟨E,A,ht,hE,hA⟩ := hv
  obtain ⟨E',A',ht',hE',hA'⟩ := hv'
  obtain rfl : E=E' := Subtype.ext (coord_fixed hpr hE hE' E.property E'.property)
  obtain rfl : A=A' := Subtype.ext (coord_fixed hpr hA hA' A.property A'.property)
  have he := trunc_inj (mul_ne_zero (mul_ne_zero hP hR) hS) ht ht'
  exact Prod.ext he.1 he.2

set_option maxHeartbeats 2000000 in
theorem reindex_charts (hS : S ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0) (hpr : IsCoprime P R)
    (hn : 0 < (P*R*S).natDegree) (hf : k+(P*R*S).natDegree=f)
    (g : (Fin f → F) → (Fin f → F) → ℝ)
    (l : V F k → Dual S → Dual P → Dual R → ℝ)
    (he : ∀ w v, network S P R f k w v → g w.1 w.2 = l v.1 v.2.1 v.2.2.1 v.2.2.2) :
    (∑ y : Fin f → F, ∑ y' : Fin f → F, if Rel (P*R*S) y y' then g y y' else 0) =
      ∑ e : V F k, ∑ u ∈ unitsAt S, ∑ p ∈ lifts S u.1.val u.2.val P,
        ∑ r ∈ lifts S u.1.val u.2.val R, l e u p r := by
  let U := (univ : Finset ((Fin f → F) × (Fin f → F))).filter fun w => Rel (P*R*S) w.1 w.2
  have h := align U (univ ×ˢ charts S P R) (network S P R f k)
    (fun w => g w.1 w.2) (fun v => l v.1 v.2.1 v.2.2.1 v.2.2.2)
    (fun w hw => charts_cover hS hP hR hpr hn hf w (mem_filter.mp hw).2)
    (fun v hv => by
      obtain ⟨w,hw,hr⟩ := charts_onto hS hP hR hpr hn hf v hv
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,hr⟩)
    (fun _ _ _ => charts_fixed hS hP hR hpr)
    (fun _ _ _ => charts_unique hS) he
  simpa only [U,sum_filter,Fintype.sum_prod_type,charts,sum_product,sum_sigma] using h

end FruitG1.LeftGain
end
end

-- LGGeomSpec
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}

set_option maxHeartbeats 2000000 in
def LocalExact (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ {P R S D J : F[X]} {z r H b f : ℕ} {ψ : AddChar F ℂ} (_hψ : ψ ≠ 1)
    (_hP : P ∈ M F z) (_hR : R ∈ M F z) (_hD : D ∈ M F r)
    (_hS : S ≠ 0) (_hJ : J ∣ S) (_hpc : IsCoprime P D) (_hrc : IsCoprime R D)
    (_hpr : IsCoprime P R) (_hH : 0 < H) (_hHz : H < z) (_hrb : r < b)
    (_hf : f+2*r+1 = z+H+b) (_hgt : 2*z+S.natDegree ≤ f),
    (∑ y : Fin f → F, ∑ y' : Fin f → F,
      if P*R*J ∣ P*R*S ∧ Rel (P*R*S) y y' then
        (conj (centered ψ P R D H b f y') * centered ψ P R D H b f y).re else 0) =
    (Fintype.card F:ℝ)^(4*z)/(Fintype.card F:ℝ)^(2*r) *
      ∑ e : V F (f-(2*z+S.natDegree)), ∑ a ∈ frequencies F (b-r),
        ∑ a' ∈ frequencies F (b-r), ∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r,
          localCorr S p.1.val p.2.val a.val a'.val D P R
            (baseL S p.1.val a.val (plusShift f (2*z+S.natDegree) e.val a.val) (z-H) r t.val)
            (baseR S p.2.val a'.val (minusShift f (2*z+S.natDegree) e.val a'.val) (z-H) r t'.val)
            z (z-H)

end FruitG1.LeftGain
end
end

-- LGGeom
section
/-! Exact decomposition of the centered correlation into products of local counts. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}

set_option maxHeartbeats 2000000 in
theorem flip_double {I J K L : Type} (A : Finset I) (B : Finset J)
    (U : Finset K) (W : Finset L) (g : I → J → K → L → ℝ) :
    (∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ U, ∑ l ∈ W, g i j k l) =
      ∑ k ∈ U, ∑ l ∈ W, ∑ i ∈ A, ∑ j ∈ B, g i j k l := by
  simpa only [sum_product] using
    (sum_comm (s:=A ×ˢ B) (t:=U ×ˢ W) (f:=fun x y => g x.1 x.2 y.1 y.2))

set_option maxHeartbeats 2000000 in
theorem flip_outer {I J K : Type} (A : Finset I) (B : Finset J)
    (U : Finset K) (g : I → J → K → ℝ) :
    (∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ U, g i j k) =
      ∑ k ∈ U, ∑ i ∈ A, ∑ j ∈ B, g i j k := by
  simpa only [sum_product] using
    (sum_comm (s:=A ×ˢ B) (t:=U) (f:=fun x y => g x.1 x.2 y))

variable [Fintype F]

set_option maxHeartbeats 2000000 in
theorem corr_row (S E A a a' D P R b₁ b₂ : F[X]) (z H r : ℕ) :
    (∑ p ∈ lifts S E A P, ∑ w ∈ lifts S E A R,
      pulseL S E a b₁ D P R p.1.val w.1.val z H r *
      pulseR S A a' b₂ D P R p.2.val w.2.val z H r) =
    ∑ t : V F r, ∑ t' : V F r, localCorr S E A a a' D P R
      (baseL S E a b₁ (z-H) r t.val) (baseR S A a' b₂ (z-H) r t'.val) z (z-H) := by
  simp only [pulseL,pulseR,sum_mul,mul_sum,geom_corr]
  rw [flip_double,sum_comm]

set_option maxHeartbeats 2000000 in
def localSlice (S P R D : F[X]) (z H f b r : ℕ) (e : F[X])
    (u : Dual S) (p : Dual P) (w : Dual R) : ℝ :=
  ∑ a ∈ frequencies F (b-r), ∑ a' ∈ frequencies F (b-r),
    pulseL S u.1.val a.val (plusShift f (2*z+S.natDegree) e a.val)
      D P R p.1.val w.1.val z H r *
    pulseR S u.2.val a'.val (minusShift f (2*z+S.natDegree) e a'.val)
      D P R p.2.val w.2.val z H r

set_option maxHeartbeats 2000000 in
theorem sum_localSlice (S P R D : F[X]) (z H f b r : ℕ) (e : F[X]) :
    (∑ u ∈ unitsAt S, ∑ p ∈ lifts S u.1.val u.2.val P,
      ∑ w ∈ lifts S u.1.val u.2.val R, localSlice S P R D z H f b r e u p w) =
    ∑ a ∈ frequencies F (b-r), ∑ a' ∈ frequencies F (b-r),
      ∑ u ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r,
      localCorr S u.1.val u.2.val a.val a'.val D P R
        (baseL S u.1.val a.val (plusShift f (2*z+S.natDegree) e a.val) (z-H) r t.val)
        (baseR S u.2.val a'.val (minusShift f (2*z+S.natDegree) e a'.val) (z-H) r t'.val)
        z (z-H) := by
  rw [flip_outer (frequencies F _) (frequencies F _)]
  refine sum_congr rfl fun u _ => ?_
  unfold localSlice
  rw [flip_double]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  apply corr_row 

set_option maxHeartbeats 2000000 in
theorem pulse_slice (hP : P ∈ M F z) (hR : R ∈ M F z) (hD : D ∈ M F r)
    (hS : S ≠ 0) (hpc : IsCoprime P D) (hrc : IsCoprime R D)
    (hHz : H < z) (hrb : r < b) (hf : f+2*r+1=z+H+b)
    {Y : (Fin f → F) × (Fin f → F)} {v : V F k × Atlas S P R}
    (h : network S P R f k Y v) :
    totalPulse P R D H b r Y.1 * totalPulse P R D H b r Y.2 =
      (Fintype.card F:ℝ)^(4*z) * localSlice S P R D z H f b r v.1.val v.2.1 v.2.2.1 v.2.2.2 := by
  obtain ⟨E,A,ht,hE,hA⟩ := h
  simp only [totalPulse,localSlice,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  rw [(axis_marked hP hR hD hS hpc hrc hHz hrb hf ht hE hA a.property).1,
      (axis_marked hP hR hD hS hpc hrc hHz hrb hf ht hE hA a'.property).2,
      mul_mul_mul_comm,←pow_add,show 2*z+2*z=4*z by omega]

set_option maxHeartbeats 2000000 in
theorem local_exact (F : Type) [Field F] [Fintype F] : LocalExact F := by
  intro P R S D J z r H b f ψ hψ hP hR hD hS hJ hpc hrc hpr hH hHz hrb hf hgt
  have hd : (P*R*S).natDegree=2*z+S.natDegree := by
    rw [natDegree_mul (mul_ne_zero hP.1.ne_zero hR.1.ne_zero) hS,hP.1.natDegree_mul hR.1,
      hP.2,hR.2,two_mul]
  let G := fun y y' : Fin f → F =>
    (conj (centered ψ P R D H b f y') * centered ψ P R D H b f y).re
  let q := (Fintype.card F : ℝ)
  let C₀ := q^(4*z)/q^(2*r)
  have h' := reindex_charts (k:=f-(2*z+S.natDegree)) hS hP.1.ne_zero hR.1.ne_zero hpr
    (by omega) (by omega) G
    (fun e u p w => C₀ * localSlice S P R D z H f b r e.val u p w)
    (by
      intro w v h
      unfold G
      rw [pulse_product hD hψ hH (by omega) (by omega),
        pulse_slice hP hR hD hS hpc hrc hHz hrb hf h]
      unfold C₀ q
      ring)
  have hJJ := mul_dvd_mul_left (P*R) hJ
  simp only [hJJ,true_and]
  refine h'.trans ?_
  simp only [←mul_sum,sum_localSlice]
  rfl

end FruitG1.LeftGain
end
end

-- LGMassDef
section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
def localLayer (S D : F[X]) (z d r : ℕ) (a a' b₁ b₂ : F[X]) : ℝ :=
  ∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r, ∑ j ∈ allPairs z D,
    localCorr S p.1.val p.2.val a a' D j.1.val j.2.val
      (baseL S p.1.val a b₁ d r t.val) (baseR S p.2.val a' b₂ d r t'.val) z d

end FruitG1.LeftGain
end
end

-- LGGeomLayer
section
/-! Sum over all coprime pairs, with the exact guard by the extra level factor. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] {f n k r z s m H l b d : ℕ}
  {J L D B W P R S a u e v c E A : F[X]}
variable [Fintype F] {ψ : AddChar F ℂ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7600 in
def localEntry (S P R D : F[X]) (z H r b f : ℕ) : ℝ :=
  ∑ e : V F (f-(2*z+S.natDegree)), ∑ a ∈ frequencies F (b-r),
    ∑ a' ∈ frequencies F (b-r), ∑ p ∈ unitsAt S, ∑ t : V F r, ∑ t' : V F r,
      localCorr S p.1.val p.2.val a.val a'.val D P R
        (baseL S p.1.val a.val (plusShift f (2*z+S.natDegree) e.val a.val) (z-H) r t.val)
        (baseR S p.2.val a'.val (minusShift f (2*z+S.natDegree) e.val a'.val) (z-H) r t'.val)
        z (z-H)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7600 in
theorem covariance_entry (hψ : ψ ≠ 1)
    (hP : P ∈ M F z) (hR : R ∈ M F z) (hD : D ∈ M F r)
    (hpc : IsCoprime P D) (hrc : IsCoprime R D) (hpr : IsCoprime P R)
    (hH : 0 < H) (hHz : H < z) (hrb : r < b) (hf : f+2*r+1 = z+H+b) (J : F[X]) :
    covariance (P*R*J) (P*R) (centered ψ P R D H b f) =
      (Fintype.card F:ℝ)^(4*z)/(Fintype.card F:ℝ)^(2*r) *
        ∑ S ∈ frequencies F (f-2*z),
          if J ∣ S.val then localEntry S.val P R D z H r b f else 0 := by
  have hdeg : (P*R).natDegree=2*z := by
    rw [hP.1.natDegree_mul hR.1,hP.2,hR.2,two_mul]
  rw [covariance,hdeg,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  by_cases hJ : J ∣ S.val
  · have hn := (mem_filter.mp hS).2
    have hd := (mem_lt_iff hn).mp S.property
    rw [ite_eq_left hJ]
    exact local_exact F hψ hP hR hD hn hJ hpc hrc hpr hH hHz hrb hf (by omega)
  · have hh : ¬P*R*J ∣ P*R*S.val := fun he =>
      hJ ((mul_dvd_mul_iff_left (mul_ne_zero hP.1.ne_zero hR.1.ne_zero)).mp he)
    simp [hJ,hh]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7600 in
theorem sum_entry (S D : F[X]) (z H r b f : ℕ) :
    (∑ p ∈ allPairs z D, localEntry S p.1.val p.2.val D z H r b f) =
      ∑ e : V F (f-(2*z+S.natDegree)), ∑ a ∈ frequencies F (b-r), ∑ a' ∈ frequencies F (b-r),
        localLayer S D z (z-H) r a.val a'.val
          (plusShift f (2*z+S.natDegree) e.val a.val)
          (minusShift f (2*z+S.natDegree) e.val a'.val) := by
  unfold localEntry localLayer
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [←flip_outer (frequencies F _) (frequencies F _) (allPairs z D)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [←flip_outer univ univ (allPairs z D)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7600 in
theorem covariance_layer (hψ : ψ ≠ 1) (hD : D ∈ M F r)
    (hH : 0 < H) (hHz : H < z) (hrb : r < b) (hf : f+2*r+1 = z+H+b) (J : F[X]) :
    (∑ p ∈ allPairs z D, covariance (p.1.val*p.2.val*J) (p.1.val*p.2.val)
         (centered ψ p.1.val p.2.val D H b f)) =
    (Fintype.card F:ℝ)^(4*z)/(Fintype.card F:ℝ)^(2*r) *
      ∑ S ∈ frequencies F (f-2*z), if J ∣ S.val then
        ∑ e : V F (f-(2*z+S.val.natDegree)), ∑ a ∈ frequencies F (b-r), ∑ a' ∈ frequencies F (b-r),
          localLayer S.val D z (z-H) r a.val a'.val
            (plusShift f (2*z+S.val.natDegree) e.val a.val)
            (minusShift f (2*z+S.val.natDegree) e.val a'.val)
        else 0 := by
  have he (p : M F z × M F z) (hp : p ∈ allPairs z D) :=
    covariance_entry hψ p.1.property p.2.property hD (mem_filter.mp hp).2.1
      (mem_filter.mp hp).2.2.1 (mem_filter.mp hp).2.2.2 hH hHz hrb hf J
  rw [sum_congr rfl he,←mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  by_cases h : J ∣ S.val
  · simp only [ite_eq_left h]
    exact sum_entry S.val D z H r b f 
  · simp [h]

end FruitG1.LeftGain
end
end

-- LGMassGcd
section
/-! Averaging the two contents separately after fixing the first frequency.
The nonmonic box for S costs precisely one extra digit. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}


variable {m s N : ℕ}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem gcd_subbox {k : ℕ} (budget : lossAt F (20*n) B)
    (ha : a ≠ 0) (han : a.natDegree ≤ 20*n)
    (I : Finset (V F k)) (hI : ∀ x ∈ I, x.val ≠ 0 ∧ x.val.natDegree < d)
    (g : F[X] → F[X]) (hg : ∀ x, g x ∣ a ∧ g x ∣ x) :
    (∑ x ∈ I, Fintype.card F ^ (g x.val).natDegree) ≤ B * Fintype.card F ^ d := by
  have hm := monic_normalize ha
  have hsub : I.image Subtype.val ⊆ (low F d).erase 0 := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hne,hle⟩ := hI x hx
    exact mem_erase.mpr ⟨hne,(low_degree hne).mpr hle⟩
  have h := (sum_le_sum_of_subset hsub (f := fun t =>
    Fintype.card F ^ (content (normalize a) t).natDegree)).trans (content_mass hm d)
  rw [sum_image Subtype.val_injective.injOn] at h
  refine le_trans ?_ (h.trans (Nat.mul_le_mul_right _ (budget _ hm.ne_zero
    (by rw [natDegree_normalize]; exact han))))
  refine sum_le_sum fun x _ => Nat.pow_le_pow_right Fintype.card_pos ?_
  have hgcd : g x.val ∣ content (normalize a) x.val :=
    (EuclideanDomain.dvd_gcd (hg _).2
      ((hg _).1.trans (normalize_associated a).symm.dvd)).trans (normalize_associated _).symm.dvd
  have hne := ((mem_monicDivisors_iff hm.ne_zero).mp
    (content_spec hm x.val).1).1.ne_zero
  exact natDegree_le_of_dvd hgcd hne

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem degree_sum (F : Type) [Field F] [Fintype F] (m : ℕ) :
    (∑ a ∈ frequencies F m, Fintype.card F ^ (m-1-a.val.natDegree)) ≤
      m * Fintype.card F ^ m := by
  let J := frequencies F m
  let t := fun a : V F m => a.val.natDegree
  have hmap : ∀ a ∈ J, t a ∈ range m :=
    fun a ha => mem_range.mpr (degree_nonzero (mem_filter.mp ha).2)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans (b := ∑ _j ∈ range m, Fintype.card F ^ m) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have hcount : (J.filter fun a => t a = j).card ≤ Fintype.card F ^ (j+1) := by
      rw [← card_low]
      refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      refine (low_degree (mem_filter.mp hx).2).mpr ?_
      change t x < j+1
      omega
    have he : (∑ a ∈ J.filter (fun a => t a=j), Fintype.card F ^ (m-1-a.val.natDegree)) =
        ∑ _a ∈ J.filter (fun a => t a=j), Fintype.card F ^ (m-1-j) := by
      refine sum_congr rfl fun a ha => ?_
      change Fintype.card F ^ (m-1-t a) = _
      rw [(mem_filter.mp ha).2]
    rw [he,sum_const,smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hcount).trans_eq ?_
    rw [← pow_add,show j+1+(m-1-j) = m by omega]
  · rw [sum_const,smul_eq_mul,card_range]

omit [Fintype F] in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem content_factors (a b : F[X]) : content a b ∣ a ∧ content a b ∣ b := by
  exact ⟨(normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _),
    (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem gcd_nat (hs : Scale F n B) (hm : m ≤ n) (s N : ℕ) :
    (∑ S ∈ frequencies F N with S.val.natDegree=s, ∑ a ∈ frequencies F m,
      ∑ a' ∈ frequencies F m, Fintype.card F ^ ((content a.val a'.val).natDegree+
        (content S.val a.val).natDegree+(m-1-a.val.natDegree))) ≤
      B^3*Fintype.card F ^ (2*m+s+1) := by
  let q := Fintype.card F
  let I := (frequencies F N).filter fun S => S.val.natDegree=s
  let J := frequencies F m
  rw [sum_comm]
  have hmB : m ≤ B := by have := hs.len; omega
  calc
    _ ≤ ∑ a ∈ J, (B*q^m)*(B*q^(s+1))*q^(m-1-a.val.natDegree) := by
      refine sum_le_sum fun a ha => ?_
      have ha0 := (mem_filter.mp ha).2
      have han : a.val.natDegree ≤ 20*n := by have := degree_nonzero ha0; omega
      have h₁ := gcd_subbox (d := m) hs.loss ha0 han J
        (fun x hx => ⟨(mem_filter.mp hx).2,degree_nonzero (mem_filter.mp hx).2⟩)
        (content a.val) (content_factors a.val)
      have h₂ := gcd_subbox (d := s+1) hs.loss ha0 han I
        (fun x hx => ⟨(mem_filter.mp (mem_filter.mp hx).1).2,
          (mem_filter.mp hx).2.trans_lt (Nat.lt_succ_self _)⟩)
        (fun x => content x a.val) (fun x => (content_factors x a.val).symm)
      refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂))
      simp only [pow_add,← sum_mul,← mul_sum]
      exact le_rfl
    _ ≤ _ := by
      rw [← mul_sum]
      refine (Nat.mul_le_mul_left _ ((degree_sum F m).trans (Nat.mul_le_mul_right _ hmB))).trans_eq ?_
      unfold q
      rw [pow_add _ (2*m+s) 1,pow_add _ (2*m) s,pow_add _ s 1,pow_mul]
      ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem gcd_total (hs : Scale F n B) (hm : m ≤ n) (_hs' : s ≤ n) (N : ℕ) :
    (∑ S ∈ frequencies F N with S.val.natDegree=s, ∑ a ∈ frequencies F m,
      ∑ a' ∈ frequencies F m, (Fintype.card F : ℝ) ^ ((content a.val a'.val).natDegree+
        (content S.val a.val).natDegree+(m-1-a.val.natDegree))) ≤
      (B:ℝ)^3*(Fintype.card F:ℝ) ^ (2*m+s+1) := by
  exact_mod_cast gcd_nat hs hm s N

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem gcd_one_total (hs : Scale F n B) (hm : m ≤ n) (hs' : s ≤ n) (N : ℕ) :
    (∑ S ∈ frequencies F N with S.val.natDegree=s, ∑ a ∈ frequencies F m,
      ∑ _a' ∈ frequencies F m, (Fintype.card F : ℝ) ^ (content S.val a.val).natDegree) ≤
      (B:ℝ)^3*(Fintype.card F:ℝ) ^ (2*m+s+1) := by
  refine le_trans ?_ (gcd_total hs hm hs' N)
  refine sum_le_sum fun S _ => sum_le_sum fun a _ => sum_le_sum fun a' _ => ?_
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos) (by omega)

end FruitG1.LeftGain
end
end

-- LGLocalWide
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram
noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {P Q E A a a' S u v : F[X]}

variable {n B : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
def Widened (F : Type) [Field F] [Fintype F] (n B : ℕ) : Prop :=
  ∀ {ψ : AddChar F ℂ} {z H b f r : ℕ}, ψ ≠ 1 → z ≤ n → 0 < H → H < z →
    b < z → r < b → f+2*r+1 = z+H+b → z+H < 2*b → 3*b ≤ 2*z+H → b ≤ 2*(z-H) →
    ∀ (J : M F r → F[X]),
      (∑ D : M F r, ∑ p ∈ allPairs z D.val,
        covariance (p.1.val*p.2.val*J D) (p.1.val*p.2.val)
          (centered ψ p.1.val p.2.val D.val H b f)) ≤
        (B:ℝ)^53 * (Fintype.card F:ℝ)^(2*z+f+2*H+b-r)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma scale_budget {e : ℝ} (he : 1 ≤ e) (hs : Scale F n B)
    (hb : (B:ℝ) ≤ (Fintype.card F:ℝ)^e) : Budget F n e B :=
  ⟨he,le_trans (show (3:ℝ) ≤ B by linarith only [hs.large]) hb,
    le_trans (show (n:ℝ) ≤ B by linarith only [hs.nle]) hb,hb,hs.loss⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6500 in
lemma local_cost_power {q b : ℝ} (hq : 1 ≤ q) (hqb : q ≤ b) (hb : 20 ≤ b)
    {e : ℝ} (he : 1 ≤ e) (hbe : b ≤ q^e) {N M : ℕ} (hNM : N ≤ M) :
    16*b^2*q*q^N + 2*(b^53*q^N) ≤ q^((M:ℝ)+100*e) := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hb' : 1 ≤ b := hq.trans hqb
  have hk : b^2*q ≤ b^53 := by
    calc
      _ ≤ b^2*b := mul_le_mul_of_nonneg_left hqb (sq_nonneg _)
      _ = b^3 := (pow_succ b 2).symm
      _ ≤ _ := pow_le_pow_right₀ hb' (by norm_num)
  have hsum : 16*b^2*q + 2*b^53 ≤ b^54 := by
    rw [pow_succ b 53]
    linarith only [hk,mul_le_mul_of_nonneg_left hb (pow_nonneg (zero_le_one.trans hb') 53),
      pow_nonneg (zero_le_one.trans hb') 53]
  calc
    _ = (16*b^2*q+2*b^53)*q^N := by ring
    _ ≤ (q^e)^54*q^N := mul_le_mul_of_nonneg_right
      (hsum.trans (pow_le_pow_left₀ (zero_le_one.trans hb') hbe _)) (by positivity)
    _ = q^(e*(54:ℕ) + (N:ℝ)) := by
      rw [Real.rpow_add hq',Real.rpow_mul_natCast hq'.le,Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hq
      have hh : (N:ℝ) ≤ M := Nat.cast_le.mpr hNM
      norm_num
      linarith only [he,hh]


end FruitG1.LeftGain
end
end

-- LGSlices
section
/-! Summing over the inverse residues and the small common content, then over
the fixed degree of the remaining lower-left factor. -/
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure CGU
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.SharpWeight FruitG1.LeftGram

noncomputable section
namespace FruitG1.LeftGain
variable {F : Type} [Field F] [Fintype F] {z H b f r n m B : ℕ}
open FruitG1.Selberg
variable {d k s i j : ℕ}
variable {S E A a a' D G J P R u v β γ : F[X]}



set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8500 in
def LayerEstimate (F : Type) [Field F] [Fintype F] (n B : ℕ) : Prop :=
  ∀ {S D : F[X]} {z d m h r k N f : ℕ} (_hc : Cut n z d m h S.natDegree r) (_hD : D ∈ M F r) (_hS : S ≠ 0)
    {a a' : V F m} (_ha : a ∈ frequencies F m) (_ha' : a' ∈ frequencies F m)
    {e : F[X]} (_hk : k+N=f) (_ht : ∃ v, Tail f N e v) (_helu : e ∈ V F k)
    (_hm : m=k+(d+r+S.natDegree)+1),
    localLayer S D z d r a.val a'.val (plusShift f N e a.val) (minusShift f N e a'.val) ≤
      (Fintype.card F:ℝ)^((content a.val a'.val).natDegree+(content S a.val).natDegree+
        (m-1-a.val.natDegree)) *
        ((B:ℝ)^48*(Fintype.card F:ℝ)^(S.natDegree+4*r)/(Fintype.card F:ℝ)^h +
          (B:ℝ)^9*(1+(Fintype.card F:ℝ)^z/(Fintype.card F:ℝ)^(2*d))*
            (Fintype.card F:ℝ)^z/(Fintype.card F:ℝ)^(2*d))

omit [Fintype F] in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8500 in
lemma available_tail {N : ℕ} {e : F[X]} (hk : k+N=f) (he : e ∈ V F k) :
    ∃ v, Tail f N e v := by
  have hu : e*X^N ∈ V F f := hk ▸ X_pow_mul_LT _ _ _ he
  obtain ⟨v,hv,hv'⟩ := tail_exists hu
  exact ⟨v,_,hu,hv,by simp,LT_mono (Nat.le_add_right _ _) hv'⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8500 in
def layerSum (S D : F[X]) (z H r b f : ℕ) : ℝ :=
  ∑ e : V F (f-(2*z+S.natDegree)), ∑ a ∈ frequencies F (b-r), ∑ a' ∈ frequencies F (b-r),
    localLayer S D z (z-H) r a.val a'.val
      (plusShift f (2*z+S.natDegree) e.val a.val)
      (minusShift f (2*z+S.natDegree) e.val a'.val)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8500 in
def rate (q₀ : ℝ) (B z H s r b : ℕ) : ℝ :=
  (B:ℝ)^48*q₀^(s+4*r)/q₀^(z-b) +
    (B:ℝ)^9 * (1+q₀^z/q₀^(2*(z-H))) * q₀^z/q₀^(2*(z-H))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8500 in
lemma one_slot (hd : LayerEstimate F n B)
    (wh : Width n z H b f r) (hD : D ∈ M F r) (hS : S ≠ 0) (hs' : S.natDegree=s)
    (hj : s < f-2*z) (J : F[X]) :
    (if J∣S then layerSum S D z H r b f else 0) ≤
      (Fintype.card F : ℝ)^(f-(2*z+s)) *
       ((∑ a ∈ frequencies F (b-r), ∑ a' ∈ frequencies F (b-r),
         (Fintype.card F : ℝ)^((content a.val a'.val).natDegree+(content S a.val).natDegree+
           (b-r-1-a.val.natDegree))) * rate (Fintype.card F : ℝ) B z H s r b) := by
  subst s
  have hk : f-(2*z+S.natDegree)+(2*z+S.natDegree)=f := by omega
  have hh (e : V F (f-(2*z+S.natDegree))) :
      ∃ v,Tail f (2*z+S.natDegree) e.val v := available_tail hk e.property
  have hnn : 0 ≤ rate (Fintype.card F : ℝ) B z H S.natDegree r b := by unfold rate; positivity
  split
  · unfold layerSum
    rw [sum_mul]
    let U : ℝ := ∑ a ∈ frequencies F (b-r),
      (∑ a' ∈ frequencies F (b-r), (Fintype.card F : ℝ)^((content a.val a'.val).natDegree+
        (content S a.val).natDegree+(b-r-1-a.val.natDegree))) * rate (Fintype.card F : ℝ) B z H S.natDegree r b
    refine le_trans (b:= ∑ _ : V F (f-(2*z+S.natDegree)), U) ?_ ?_
    · refine sum_le_sum fun e _ => sum_le_sum fun a ha => ?_
      rw [sum_mul]
      exact sum_le_sum fun a' ha' =>
        hd (wh.cut hj) hD hS ha ha' hk (hh e) e.property (wh.len_aux hj)
    rw [sum_const,card_univ,card_V,nsmul_eq_mul,Nat.cast_pow]
  · exact mul_nonneg (by positivity) (mul_nonneg
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) hnn)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8500 in
lemma slots_at_degree (hs : Scale F n B) (hd : LayerEstimate F n B)
    (wh : Width n z H b f r) (hD : D ∈ M F r) (hj : s < f-2*z) (J : F[X]) :
    (Fintype.card F : ℝ)^(4*z)/(Fintype.card F : ℝ)^(2*r) *
      (∑ S ∈ frequencies F (f-2*z) with S.val.natDegree=s,
        if J ∣ S.val then layerSum S.val D z H r b f else 0) ≤
      (B:ℝ)^52 * (Fintype.card F : ℝ)^(2*z+f+2*H+b-2*r) := by
  have hv := wh.slots
  have hm : b-r ≤ n := by have := wh.freq; have := wh.zn; omega
  have hb := gcd_total hs hm (show s ≤ n by omega) (f-2*z)
  have hy := wh.gather hj (Nat.one_le_cast.mpr Fintype.card_pos) hs.large hs.qle
  refine le_trans ?_ hy
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (s := (frequencies F (f-2*z)).filter fun S => S.val.natDegree=s)
    (fun S h => one_slot hd wh hD (mem_filter.mp (mem_filter.mp h).1).2
      (mem_filter.mp h).2 hj J)).trans ?_
  rw [← mul_sum,← sum_mul]
  have hnn : 0 ≤ rate (Fintype.card F : ℝ) B z H s r b := by unfold rate; positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hnn) (by positivity)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8500 in
lemma per_divisor {ψ : AddChar F ℂ} (hs : Scale F n B) (hd : LayerEstimate F n B)
    (wh : Width n z H b f r) (hψ : ψ ≠ 1) (hD : D ∈ M F r) (J : F[X]) :
    (∑ p ∈ allPairs z D, covariance (p.1.val*p.2.val*J) (p.1.val*p.2.val)
      (centered ψ p.1.val p.2.val D H b f)) ≤
      (B:ℝ)^53 * (Fintype.card F : ℝ)^(2*z+f+2*H+b-2*r) := by
  rw [covariance_layer hψ hD wh.pos wh.short wh.rb wh.length]
  have hm : ∀ S ∈ frequencies F (f-2*z), S.val.natDegree ∈ range (f-2*z) :=
    fun _ h => mem_range.mpr (degree_nonzero (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine (sum_le_sum (fun s hs' => slots_at_degree hs hd wh hD (mem_range.mp hs') J)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,pow_succ' (B:ℝ) 52]
  have hl : ((f-2*z : ℕ):ℝ) ≤ B := by
    exact (Nat.cast_le.mpr wh.slots).trans (by linarith only [hs.nle])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8500 in
theorem widened (hs : Scale F n B) (hd : LayerEstimate F n B) : Widened F n B := by
  intro ψ z H b f r hψ hz hH hHz hb hr hf h1 h2 h3 J
  have wh : Width n z H b f r := ⟨hz,hH,hHz,hb,hr,hf,h1,h2,h3⟩
  refine (sum_le_sum (s:=univ) (fun D (_ : D ∈ (univ : Finset (M F r))) =>
    per_divisor hs hd wh hψ D.property (J D))).trans_eq ?_
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,mul_left_comm,← pow_add]
  rw [show r+(2*z+f+2*H+b-2*r) = 2*z+f+2*H+b-r by omega]

end FruitG1.LeftGain
end
end

-- LGMassPoint
section
/-! All bad primes of a residue event are charged to one divisor of a.
The obstruction has its exact denominator S, including repeated factors of P. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Selberg FruitG1.RatioBlocks FruitG1.SharpWeight

noncomputable section
namespace FruitG1.LeftGain

variable {F : Type} [Field F] [Fintype F] {z n B r d : ℕ}
variable {P D S E A a a' u v β γ : F[X]}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem nu_det_exact (hS : S ≠ 0) (hnu : nu S E A a a' P u v ≠ 0) :
    P ∣ detQ S E A a a' u v ∧
      detQ S E A a a' u v * S = (a*E+S*u)*(a'*A+S*v)-a*a' := by
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hnu)
  obtain ⟨hp,⟨i,hi⟩,j,hj⟩ := mem_filter.mp hp
  obtain ⟨k,hk⟩ := (mem_filter.mp hp).2
  let H := a*a'*k - i*a'*(A+S*p.2.val) - j*(a*E+S*u)
  have he : (a*E+S*u)*(a'*A+S*v)-a*a' = P*H*S := by
    unfold H
    linear_combination a*a'*hk - S*a'*(A+S*p.2.val)*hi - S*(a*E+S*u)*hj
  rw [detQ,he,mul_div_cancel_right₀ _ hS]
  exact ⟨dvd_mul_right _ _,rfl⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
def contentCost (a D u v : F[X]) : ℕ :=
  ∑ G ∈ monicDivisors a,
    if IsCoprime G D ∧ G ∣ u ∧ G ∣ v then Fintype.card F ^ G.natDegree else 0

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem nu_le_cost (hS : S ≠ 0) (hP : P.Monic) (ha : a ≠ 0)
    (hc : IsCoprime P D) (E A a' u v : F[X]) :
    nu S E A a a' P u v ≤ contentCost a D u v := by
  by_cases hn : nu S E A a a' P u v = 0
  · rw [hn]
    exact Nat.zero_le _
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
  let G := content P (EuclideanDomain.gcd a a')
  have hg := content_spec hP (EuclideanDomain.gcd a a')
  obtain ⟨hm,hgp⟩ := (mem_monicDivisors_iff hP.ne_zero).mp hg.1
  have hga : G ∣ a := hg.2.1.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hgb : G ∣ a' := hg.2.1.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hmem := (mem_monicDivisors_iff ha).mpr ⟨hm,hga⟩
  have hu : G ∣ u := by
    simpa using dvd_sub (dvd_mul_of_dvd_left hga p.1.val) (hgp.trans h₁)
  have hv : G ∣ v := by
    simpa using dvd_sub (dvd_mul_of_dvd_left hgb p.2.val) (hgp.trans h₂)
  refine (nu_cap hS hP E A a a' u v).trans ?_
  unfold contentCost
  refine le_trans ?_ (single_le_sum (f := fun g : F[X] =>
    if IsCoprime g D ∧ g ∣ u ∧ g ∣ v then Fintype.card F ^ g.natDegree else 0)
      (fun _ _ => Nat.zero_le _) hmem)
  rw [ite_eq_left (show IsCoprime G D ∧ G ∣ u ∧ G ∣ v from
    ⟨hc.of_isCoprime_of_dvd_left hgp,hu,hv⟩)]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem regular_point (budget : lossAt F (20*n) B) (hS : S ≠ 0) (ha : a ≠ 0)
    (hdeg : (detQ S E A a a' u v).natDegree ≤ 20*n) (z : ℕ) (D : F[X]) :
    (∑ P : M F z, if IsCoprime P.val D then
      (if detQ S E A a a' u v ≠ 0 then (nu S E A a a' P.val u v : ℝ) else 0)
      else 0) ≤ (B:ℝ)*contentCost a D u v := by
  by_cases hn : detQ S E A a a' u v = 0
  · simp [hn]
    positivity
  let T := (univ : Finset (M F z)).filter fun P =>
    IsCoprime P.val D ∧ P.val ∣ detQ S E A a a' u v
  have hcard : T.card ≤ B := by
    apply le_trans _ (budget _ hn hdeg)
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro P hP
    exact (mem_monicDivisors_iff hn).mpr ⟨P.property.1,(mem_filter.mp hP).2.2⟩
  refine le_trans (b := ∑ _P ∈ T, (contentCost a D u v : ℝ)) ?_ ?_
  · unfold T
    rw [sum_filter]
    refine sum_le_sum fun P _ => ?_
    by_cases hc : IsCoprime P.val D
    · by_cases hp : P.val ∣ detQ S E A a a' u v
      · simp only [hc,hp,hn,ne_eq,not_false_eq_true,ite_true,true_and]
        exact_mod_cast nu_le_cost hS P.property.1 ha hc E A a' u v
      · have hzero : nu S E A a a' P.val u v = 0 := by
          by_contra h
          exact hp (nu_det_exact hS h).1
        simp [hc,hp,hzero]
    · simp [hc]
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

end FruitG1.LeftGain
end
end
