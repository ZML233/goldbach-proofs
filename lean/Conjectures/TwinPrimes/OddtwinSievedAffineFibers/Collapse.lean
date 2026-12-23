import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Dispersion
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Gram
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.LiftCost

section
section
open scoped Classical Polynomial
open Finset Polynomial OddTwin OddTwin.Char3ReflectionEngine
open FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.Collapse

variable {F : Type} [Field F] {H j z r : ℕ}

abbrev Sample (F : Type) [Field F] (H j : ℕ) :=
  (V F H × V F H) × (V F j × F[X])

def det (P R : F[X]) (x : V F H × V F H) : F[X] :=
  delta P R x.1.val x.2.val

def factor (x : Sample F H j) : F[X] := x.2.1.val / x.2.2

def value (P R : F[X]) (x : Sample F H j) : F[X] :=
  (det P R x.1 / x.2.2) * factor x

structure Valid (P R : F[X]) (r : ℕ) (x : Sample F H j) : Prop where
  dn : det P R x.1 ≠ 0
  bn : x.2.1.val ≠ 0
  monic : x.2.2.Monic
  deg : x.2.2.natDegree = r
  first : x.2.2 ∣ det P R x.1
  second : x.2.2 ∣ x.2.1.val

lemma det_injective {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z) :
    Function.Injective (det (H := H) P.val R.val) := by
  intro x y he
  unfold det delta at he
  have h : (x.1.val-y.1.val)*R.val = (x.2.val-y.2.val)*P.val := by
    linear_combination he
  have hd : P.val ∣ x.1.val-y.1.val := hc.dvd_of_dvd_mul_right
    (by rw [h];exact dvd_mul_left _ _)
  have hx : x.1.val-y.1.val = 0 := by
    by_contra hn
    have ht := mem_degreeLT.mp ((V F H).sub_mem x.1.property y.1.property)
    rw [← natDegree_lt_iff_degree_lt hn] at ht
    have hl := natDegree_le_of_dvd hd hn
    rw [P.property.2] at hl
    exact ht.not_ge (hz.trans hl)
  have hy : x.2.val-y.2.val = 0 := by
    rw [hx,zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right P.property.1.ne_zero
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hx)) (Subtype.ext (sub_eq_zero.mp hy))

lemma det_degree {P R : M F z} (x : V F H × V F H) (hx : det P.val R.val x ≠ 0) :
    (det P.val R.val x).natDegree < H+z := by
  have muldeg (A : M F z) (t : V F H) : (t.val*A.val).degree < ((H+z:ℕ):WithBot ℕ) := by
    rw [degree_mul,degree_eq_natDegree A.property.1.ne_zero,A.property.2,Nat.cast_add]
    exact WithBot.add_lt_add_right WithBot.coe_ne_bot (mem_degreeLT.mp t.property)
  rw [natDegree_lt_iff_degree_lt hx]
  exact (degree_sub_le _ _).trans_lt (max_lt (muldeg R x.1) (muldeg P x.2))

lemma div_ne {u D : F[X]} (hu : u ≠ 0) (hd : D ∣ u) (hD : D.Monic) : u / D ≠ 0 := by
  intro he
  have h := EuclideanDomain.mul_div_cancel' hD.ne_zero hd
  rw [he,mul_zero] at h
  exact hu h.symm

lemma div_lt {u D : F[X]} {m : ℕ} (hu : u ≠ 0) (hd : D ∣ u)
    (hD : D.Monic) (hl : u.natDegree < m) : (u/D).natDegree + D.natDegree < m := by
  rw [add_comm,← natDegree_mul hD.ne_zero (div_ne hu hd hD),
    EuclideanDomain.mul_div_cancel' hD.ne_zero hd]
  exact hl

namespace Valid

variable {P R : F[X]} {x : Sample F H j}

lemma value_ne (hx : Valid P R r x) : value P R x ≠ 0 :=
  mul_ne_zero (div_ne hx.dn hx.first hx.monic) (div_ne hx.bn hx.second hx.monic)

lemma factor_spec (hx : Valid P R r x) :
    x.2.2*factor x = x.2.1.val :=
  EuclideanDomain.mul_div_cancel' hx.monic.ne_zero hx.second

lemma factor_lt (hx : Valid P R r x) : (factor x).natDegree + r < j := by
  have hl := mem_degreeLT.mp x.2.1.property
  rw [← natDegree_lt_iff_degree_lt hx.bn] at hl
  rw [← hx.deg]
  exact div_lt hx.bn hx.second hx.monic hl

lemma value_lt {P R : M F z} (hx : Valid P.val R.val r x) :
    (value P.val R.val x).natDegree < H+z+j-2*r := by
  have hl := div_lt hx.dn hx.first hx.monic (det_degree x.1 hx.dn)
  rw [hx.deg] at hl
  have hb := hx.factor_lt
  rw [value,natDegree_mul (div_ne hx.dn hx.first hx.monic)
    (show factor x ≠ 0 from div_ne hx.bn hx.second hx.monic)]
  omega

lemma divisor (hx : Valid P R r x) :
    normalize (factor x) ∈ monicDivisors (value P R x) := by
  apply (mem_monicDivisors_iff hx.value_ne).mpr
  exact ⟨monic_normalize (div_ne hx.bn hx.second hx.monic),
    (normalize_associated _).dvd.trans (dvd_mul_left _ _)⟩

lemma ext {y : Sample F H j} (hx : Valid P R r x) (hy : Valid P R r y)
    (hi : Function.Injective (det (H := H) P R)) (hd : x.2.2 = y.2.2)
    (hf : factor x = factor y) (he : value P R x = value P R y) : x = y := by
  have hb : x.2.1 = y.2.1 := by
    apply Subtype.ext
    rw [← hx.factor_spec,← hy.factor_spec,hd,hf]
  rw [value,value,hd,hf] at he
  have ht := mul_right_cancel₀ (show factor y ≠ 0 from div_ne hy.bn hy.second hy.monic) he
  have hx' := EuclideanDomain.mul_div_cancel' hx.monic.ne_zero hx.first
  rw [hd,ht,EuclideanDomain.mul_div_cancel' hy.monic.ne_zero hy.first] at hx'
  exact Prod.ext (hi hx'.symm) (Prod.ext hb hd)

end Valid

variable [Fintype F]

def box (F : Type) [Field F] [Fintype F] (m : ℕ) : Finset F[X] :=
  (univ : Finset (V F m)).image Subtype.val

lemma mem_box {f : F[X]} {m : ℕ} : f ∈ box F m ↔ f ∈ V F m := by
  simp [box]

lemma card_box (F : Type) [Field F] [Fintype F] (m : ℕ) :
    (box F m).card = Fintype.card F^m := by
  rw [box,card_image_of_injective _ Subtype.val_injective,card_univ,card_V]

lemma count_fixed {P R : F[X]} (S : Finset (Sample F H j))
    (hs : ∀ x ∈ S, Valid P R r x) (x : Sample F H j) :
    (S.filter (fun y => y.1 = x.1)).card ≤
      (monicDivisors (det P R x.1)).card * Fintype.card F^(j-r) := by
  rw [← card_box F (j-r),← card_product]
  refine card_le_card_of_injOn (fun y => (y.2.2, factor y)) ?_ ?_
  · intro y hy
    obtain ⟨h₁,he⟩ := mem_filter.mp hy
    have h := hs y h₁
    rw [← he]
    refine mem_product.mpr ⟨(mem_monicDivisors_iff h.dn).mpr ⟨h.monic,h.first⟩,
      mem_box.mpr ?_⟩
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt
      (show factor y ≠ 0 from div_ne h.bn h.second h.monic)]
    have := h.factor_lt
    omega
  · intro u hu v hv he
    obtain ⟨hu',eu⟩ := mem_filter.mp hu
    obtain ⟨hv',ev⟩ := mem_filter.mp hv
    obtain ⟨hd,hf⟩ := Prod.mk.inj he
    refine Prod.ext (eu.trans ev.symm) (Prod.ext (Subtype.ext ?_) hd)
    rw [← (hs u hu').factor_spec,← (hs v hv').factor_spec,hd,hf]

theorem count_samples {P R : M F z} (S : Finset (Sample F H j))
    (hs : ∀ x ∈ S, Valid P.val R.val r x) {B : ℕ}
    (hb : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ H+z → (monicDivisors f).card ≤ B) :
    S.card ≤ B * Fintype.card F^(2*H+(j-r)) := by
  have hm : ∀ x ∈ S, Prod.fst x ∈ S.image Prod.fst :=
    fun _ hx => mem_image_of_mem Prod.fst hx
  have hw := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hw
  rw [← hw]
  have ht (p : V F H × V F H) (hp : p ∈ S.image Prod.fst) :
      (S.filter (fun y => y.1 = p)).card ≤ B * Fintype.card F^(j-r) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (count_fixed S hs x).trans
      (Nat.mul_le_mul_right _ (hb _ (hs x hx).dn (det_degree x.1 (hs x hx).dn).le))
  apply (sum_le_sum ht).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,two_mul,pow_add,pow_add]
  have hc := card_le_univ (S.image Prod.fst)
  rw [Fintype.card_prod,card_V] at hc
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

theorem fixed_value {P R : M F z} {S : Finset (Sample F H j)}
    (hs : ∀ x ∈ S, Valid P.val R.val r x) (hz : H ≤ z)
    (hc : IsCoprime P.val R.val) (f : F[X]) :
    (S.filter fun x => value P.val R.val x = f).card ≤
      Fintype.card F^r * ((monicDivisors f).card * Fintype.card F) := by
  rw [← card_M F r,← card_univ,← card_univ,← card_product,← card_product]
  let D := fun x : ↥(S.filter fun x => value P.val R.val x = f) =>
    (⟨x.val.2.2,(hs x.val (mem_filter.mp x.property).1).monic,
      (hs x.val (mem_filter.mp x.property).1).deg⟩ : M F r)
  rw [← Fintype.card_coe]
  let map := fun x : ↥(S.filter fun x => value P.val R.val x = f) =>
    (D x, normalize (factor x.val), (factor x.val).leadingCoeff)
  have hi : Function.Injective map := by
    intro x y he
    obtain ⟨hd,he'⟩ := Prod.mk.inj he
    obtain ⟨hn,hl⟩ := Prod.mk.inj he'
    refine Subtype.ext (Valid.ext (hs x.val (mem_filter.mp x.property).1)
      (hs y.val (mem_filter.mp y.property).1) (det_injective hc hz)
      (congrArg Subtype.val hd) ?_
      ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm))
    calc
      _ = C (factor x.val).leadingCoeff * normalize (factor x.val) :=
        (leadingCoeff_mul_normalize _).symm
      _ = _ := by rw [hn,hl,leadingCoeff_mul_normalize]
  rw [← card_univ]
  refine card_le_card_of_injOn map ?_ hi.injOn
  intro x _
  have h := (hs x.val (mem_filter.mp x.property).1).divisor
  rw [(mem_filter.mp x.property).2] at h
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨h,mem_univ _⟩⟩

end FruitG1Affine.Collapse
end
end

section
open scoped Classical Polynomial
open Finset Polynomial OddTwin OddTwin.Char3ReflectionEngine
open FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.Collapse

variable {F : Type} [Field F] [Fintype F] {H j z r : ℕ}

def lossAt (F : Type) [Field F] [Fintype F] (d B : ℕ) : Prop :=
  ∀ f : F[X], f ≠ 0 → f.natDegree ≤ d → (monicDivisors f).card ≤ B

theorem sum_values {P R : M F z} {S : Finset (Sample F H j)}
    (hs : ∀ x ∈ S, Valid P.val R.val r x) (hz : H ≤ z)
    (hc : IsCoprime P.val R.val) {B : ℕ} (hb : lossAt F (H+z+j) B) (g : F[X] → ℂ) :
    (∑ x ∈ S, ‖g (value P.val R.val x)‖^2) ≤
      (Fintype.card F:ℝ)^r * ((B:ℝ)*Fintype.card F) *
        ∑ f : V F (H+z+j-2*r), ‖g f.val‖^2 := by
  let L := H+z+j-2*r
  have hmap : ∀ x ∈ S, value P.val R.val x ∈ box F L := by
    intro x hx
    rw [mem_box,mem_degreeLT,← natDegree_lt_iff_degree_lt (hs x hx).value_ne]
    exact (hs x hx).value_lt
  have hc' (f : F[X]) : ((S.filter (fun x => value P.val R.val x = f)).card:ℝ) ≤
      (Fintype.card F:ℝ)^r * ((B:ℝ)*Fintype.card F) := by
    rcases (S.filter (fun x => value P.val R.val x = f)).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hx',rfl⟩ := mem_filter.mp hx
    have hxv := hs x hx'
    have hbd := hb _ hxv.value_ne (hxv.value_lt.le.trans (Nat.sub_le _ _))
    have h := (fixed_value hs hz hc (value P.val R.val x)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (Fintype.card F) hbd))
    exact_mod_cast h
  have hbox : (∑ f : V F L, ‖g f.val‖^2) = ∑ f ∈ box F L, ‖g f‖^2 := by
    rw [box,sum_image Subtype.val_injective.injOn]
  rw [← sum_fiberwise_of_maps_to hmap,hbox,mul_sum]
  refine sum_le_sum fun f _ => ?_
  have he : (∑ x ∈ S.filter (fun x => value P.val R.val x = f), ‖g (value P.val R.val x)‖^2) =
      ∑ _x ∈ S.filter (fun x => value P.val R.val x = f), ‖g f‖^2 :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc' f) (sq_nonneg _)

theorem sample_sum {P R : M F z} {S : Finset (Sample F H j)}
    (hs : ∀ x ∈ S, Valid P.val R.val r x) (hz : H ≤ z) (hr : r ≤ j)
    (hc : IsCoprime P.val R.val) {B : ℕ} (hb : lossAt F (H+z+j) B)
    (a : Sample F H j → ℂ) (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) (g : F[X] → ℂ) :
    ‖∑ x ∈ S, a x * g (value P.val R.val x)‖^2 ≤
      (B:ℝ)^2 * (Fintype.card F:ℝ)^(2*H+j+1) *
        ∑ f : V F (H+z+j-2*r), ‖g f.val‖^2 := by
  have hcard : (S.card:ℝ) ≤ B * (Fintype.card F:ℝ)^(2*H+(j-r)) := by
    exact_mod_cast count_samples S hs (B := B) (fun f hn hl => hb f hn (by omega))
  apply (weighted_cauchy S a (fun x => g (value P.val R.val x)) ha).trans
  refine (mul_le_mul hcard (sum_values hs hz hc hb g) (by positivity) (by positivity)).trans_eq ?_
  rw [show 2*H+j+1 = (2*H+(j-r))+r+1 by omega,
    pow_succ (Fintype.card F:ℝ) (2*H+(j-r)+r), pow_add _ _ r]
  ring

def modPairs (z : ℕ) (h : F[X]) : Finset (M F z × M F z) :=
  ((primes z h) ×ˢ (primes z h)).filter fun p => p.1 ≠ p.2

lemma modPairs_card (z : ℕ) (h : F[X]) : ((modPairs z h).card:ℝ) ≤ (Fintype.card F:ℝ)^(2*z) := by
  have hc := card_le_univ (modPairs z h)
  rw [Fintype.card_prod,card_M,← pow_add,← two_mul] at hc
  exact_mod_cast hc

lemma coprime_modPairs {h : F[X]} {p : M F z × M F z} (hp : p ∈ modPairs z h) :
    IsCoprime p.1.val p.2.val := by
  obtain ⟨hp',hn⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp'
  have h₁ := (mem_filter.mp ha).2.1
  have h₂ := (mem_filter.mp hb).2.1
  exact h₁.coprime_iff_not_dvd.mpr fun hd =>
    hn (Subtype.ext (eq_of_monic_of_associated p.1.property.1 p.2.property.1
      (h₁.associated_of_dvd h₂ hd)))

theorem level_sum (h : F[X]) (S : M F z × M F z → Finset (Sample F H j))
    (hs : ∀ p ∈ modPairs z h, ∀ x ∈ S p, Valid p.1.val p.2.val r x)
    (hz : H ≤ z) (hr : r ≤ j) {B : ℕ} (hb : lossAt F (H+z+j) B)
    (a : Sample F H j → ℂ) (ha : ∀ p ∈ modPairs z h, ∀ x ∈ S p, ‖a x‖ ≤ 1)
    (g : F[X] → F[X] → ℂ) :
    ‖∑ p ∈ modPairs z h, ∑ x ∈ S p, a x * g (p.1.val*p.2.val) (value p.1.val p.2.val x)‖^2 ≤
      (B:ℝ)^2 * (Fintype.card F:ℝ)^(2*z+2*H+j+1) *
        ∑ p ∈ modPairs z h, ∑ f : V F (H+z+j-2*r), ‖g (p.1.val*p.2.val) f.val‖^2 := by
  let row := fun p : M F z × M F z =>
    ∑ x ∈ S p, a x * g (p.1.val*p.2.val) (value p.1.val p.2.val x)
  have hw := weighted_cauchy (modPairs z h) (fun _ => 1) row (fun _ _ => (norm_one : ‖(1:ℂ)‖ = 1).le)
  simp only [one_mul] at hw
  apply hw.trans
  have hp (p : M F z × M F z) (hP : p ∈ modPairs z h) :=
    sample_sum (hs p hP) hz hr (coprime_modPairs hP) hb a (ha p hP) (g (p.1.val*p.2.val))
  refine (mul_le_mul (modPairs_card z h) (sum_le_sum hp) (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_sum,show 2*z+2*H+j+1 = 2*z+(2*H+j+1) by omega, pow_add _ (2*z)]
  ring

end FruitG1Affine.Collapse
end
end

section
open scoped Classical Polynomial
open Finset Polynomial OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Collapse

variable {F : Type} [Field F] [Fintype F] {H j z r Y : ℕ}

def links (F : Type) [Field F] [Fintype F] (j : ℕ) : Finset (V F j × F[X]) :=
  (frequencies F j ×ˢ ((frequencies F j).biUnion fun b => monicDivisors b.val)).filter
    fun p => p.2 ∈ monicDivisors p.1.val

lemma mem_links {p : V F j × F[X]} :
    p ∈ links F j ↔ p.1 ∈ frequencies F j ∧ p.2 ∈ monicDivisors p.1.val := by
  rw [links,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_biUnion.mpr ⟨p.1,h.1,h.2⟩⟩,h.2⟩⟩

lemma sum_links (j : ℕ) (f : V F j × F[X] → ℂ) :
    (∑ p ∈ links F j, f p) = ∑ b ∈ frequencies F j, ∑ D ∈ monicDivisors b.val, f (b,D) := by
  rw [links,sum_filter,sum_product]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_filter]
  congr 1
  ext D
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_biUnion.mpr ⟨b,hb,h⟩,h⟩⟩

def events (P R : F[X]) (H j : ℕ) : Finset (Sample F H j) :=
  ((frequencies F H ×ˢ frequencies F H) ×ˢ links F j).filter
    fun x => x.2.2 ∣ det P R x.1

theorem sum_events (P R : F[X]) (H j : ℕ) (f : Sample F H j → ℂ) :
    (∑ x ∈ events P R H j, f x) =
    ∑ b ∈ frequencies F j, ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
      ∑ D ∈ (monicDivisors b.val).filter (fun D => D ∣ delta P R t.val t'.val),
        f ((t,t'),b,D) := by
  rw [events,sum_filter,sum_product]
  simp_rw [sum_links]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product]
  simp only [sum_filter,det]
  congr!

lemma event_valid {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {x : Sample F H j} (hx : x ∈ events P.val R.val H j) :
    Valid P.val R.val x.2.2.natDegree x := by
  obtain ⟨hp,hD⟩ := mem_filter.mp hx
  obtain ⟨ht,hs⟩ := mem_product.mp hp
  obtain ⟨hb,hd⟩ := mem_links.mp hs
  have hbn := (mem_filter.mp hb).2
  obtain ⟨hdm,hdv⟩ := (mem_monicDivisors_iff hbn).mp hd
  refine ⟨?_,hbn,hdm,rfl,hD,hdv⟩
  intro he
  have he' : det P.val R.val x.1 = det P.val R.val ((0,0) : V F H × V F H) := by
    rw [he]
    simp [det,delta]
  have hx' := det_injective hc hz he'
  exact (mem_filter.mp (mem_product.mp ht).1).2 (by rw [hx']; rfl)

def key (W : F[X]) (x : Sample F H j) : ℕ × F[X] :=
  (x.2.2.natDegree,content W x.2.2)

def labels (W : F[X]) (j : ℕ) : Finset (ℕ × F[X]) :=
  (range j ×ˢ monicDivisors W).filter fun t => t.2.natDegree ≤ t.1

def active (P R h W : F[X]) (H j Y : ℕ) : Finset (Sample F H j) :=
  (events P R H j).filter fun x =>
    IsCoprime (x.2.2 / content W x.2.2) (h*W) ∧
      (x.2.2 / content W x.2.2).natDegree ≤ Y

def packet (P R h W : F[X]) (H j Y : ℕ) (l : ℕ × F[X]) :=
  (active P R h W H j Y).filter fun x => key W x = l

lemma packet_valid {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {h W : F[X]} {l : ℕ × F[X]} (x : Sample F H j)
    (hx : x ∈ packet P.val R.val h W H j Y l) : Valid P.val R.val l.1 x := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [← he]
  exact event_valid hc hz (mem_filter.mp hx).1

lemma active_key {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {h W : F[X]} (hw : W.Monic) (x : Sample F H j)
    (hx : x ∈ active P.val R.val h W H j Y) : key W x ∈ labels W j := by
  have hv := event_valid hc hz (mem_filter.mp hx).1
  have hlt := hv.factor_lt
  have hs := content_spec hw x.2.2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp [key];omega),hs.1⟩,
    natDegree_le_of_dvd hs.2.1 hv.monic.ne_zero⟩

def phase (ψ : AddChar F ℂ) (x : Sample F H j) : ℂ :=
  ψ (-(x.2.1.val.coeff (j-1))) * signs ψ x.1.1 x.1.2

lemma phase_norm (ψ : AddChar F ℂ) (x : Sample F H j) : ‖phase ψ x‖ = 1 := by
  rw [phase,norm_mul,norm_signs,norm_addChar_eq_one,one_mul]

theorem sum_active {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {h W : F[X]} (hw : W.Monic) (j Y : ℕ) (ψ : AddChar F ℂ)
    (g : F[X] → ℕ → F[X] → ℂ) :
    (∑ x ∈ active P.val R.val h W H j Y, phase ψ x * ((Fintype.card F:ℂ)^x.2.2.natDegree *
      g (W / content W x.2.2) (Y-(x.2.2 / content W x.2.2).natDegree) (value P.val R.val x))) =
    ∑ l ∈ labels W j, (Fintype.card F:ℂ)^l.1 *
      ∑ x ∈ packet P.val R.val h W H j Y l, phase ψ x *
        g (W/l.2) (Y-(l.1-l.2.natDegree)) (value P.val R.val x) := by
  rw [← sum_fiberwise_of_maps_to (active_key hc hz hw (h := h) (j := j) (Y := Y))]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨ha,he⟩ := mem_filter.mp hx
  have hv := event_valid hc hz (mem_filter.mp ha).1
  have hd := content_spec hw x.2.2
  have hm := ((mem_monicDivisors_iff hw.ne_zero).mp hd.1).1
  obtain ⟨hr,he',_⟩ := div_monic_of_mem_monicDivisors hv.monic
    ((mem_monicDivisors_iff hv.monic.ne_zero).mpr ⟨hm,hd.2.1⟩)
  have hdeg : (x.2.2 / content W x.2.2).natDegree =
      x.2.2.natDegree - (content W x.2.2).natDegree := by
    have h' := (hm.natDegree_mul hr).symm.trans (congrArg natDegree he')
    omega
  rw [← he,hdeg,mul_left_comm]
  rfl

theorem modPairs_sum (z : ℕ) (h : F[X]) (f : M F z → M F z → ℂ) :
    (∑ P ∈ primes z h, ∑ R ∈ (primes z h).erase P, f P R) =
      ∑ p ∈ modPairs z h, f p.1 p.2 := by
  rw [modPairs,sum_filter,sum_product]
  refine sum_congr rfl fun P _ => ?_
  rw [← sum_filter]
  congr 1
  ext R
  simp [ne_comm,and_comm]

end FruitG1Affine.Collapse
end
end
end

section
open scoped Polynomial
open Polynomial
open FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.Collapse

/-- All degrees and all error widths in this section are in coefficient units. -/
def cap (n z y : ℝ) : ℝ :=
  let K := n-2*z
  let C := 3*K/2+y
  max (2*z+2*y) (max (3*y) (max (2*y+K-z) (max (C-z/2)
    (max (2*y+n/2) (max (C-(K-2*z)/2) (max (C-y/2)
      (max ((n+4*K+y)/3) (n-z+y/2))))))))

structure Range (n z y : ℝ) : Prop where
  small : 4*z < n
  short : 2*y < n
  high : n < 2*(2*z+y)
  low : 2*z+y < n
  overlap : 2*y < n-z
  pos : 0 < z
  mass : 0 < y

structure Window (n z Y H V w j d u v : ℝ) : Prop where
  margin : 0 < d
  positive : 0 < n
  floor : 3*n/7 ≤ u
  gap : u+100*d ≤ v
  top : v ≤ 19*n/40
  level : z+Y = n-v
  column : V = n-u
  frequency : H = n-u-v+w
  dual : j+V = 2*z+Y+w
  low : n-2*u-d ≤ z
  high : z ≤ 3*n/2-u-2*v+d
  cost : 0 ≤ w
  width : w ≤ d

namespace Window

variable {n z Y H V w j d u v : ℝ}

lemma length (h : Window n z Y H V w j d u v) : z+Y+w ≤ V ∧
    0 < j ∧ j ≤ z ∧ H+96*d ≤ z ∧ 0 < H ∧ Y+2*H+w+40*d ≤ 2*(z+Y) := by
  obtain ⟨hd,hn,hu,hv,ht,hy,hc,hf,hj,hl,hh,hw,he⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma geometry (h : Window n z Y H V w j d u v) {r : ℝ} (h₀ : 0 ≤ r) (hr : r ≤ j) :
    Range n z (Y+w-r) := by
  obtain ⟨hd,hn,hu,hv,ht,hy,hc,hf,hj,hl,hh,hw,he⟩ := h
  constructor <;> linarith

lemma bound (h : Window n z Y H V w j d u v) {r : ℝ} (h₀ : 0 ≤ r) :
    cap n z (Y+w-r) ≤ n+u+v-3*z-80*d := by
  obtain ⟨hd,hn,hu,hv,ht,hy,hc,hf,hj,hl,hh,hw,he⟩ := h
  unfold cap
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma skew (h : Window n z Y H V w j d u v) {r : ℝ} :
    2*r+2*z+2*H+j+2*z+(H+z+j-2*r)+(n+u+v-3*z) =
      2*(2*z+2*(z+Y))+5*w := by
  linarith only [h.level,h.column,h.frequency,h.dual]

lemma length_eq (h : Window n z Y H V w j d u v) (r : ℝ) :
    H+z+j-2*r = 2*(2*z+(Y+w-r))-n := by
  linarith only [h.level,h.column,h.frequency,h.dual]

end Window

variable {F : Type} [Field F] {n z Y H c : ℕ} {W T h : F[X]} {u v η r : ℝ}

theorem of_cell (s : Cell n z Y H c W T h u v η r) (he : 0 < η)
    (hu : 3/7 ≤ u) (hv : u+100*η ≤ v) (ht : v ≤ 19/40)
    (hl : 1-2*u-η ≤ r) (hh : (z:ℝ) ≤ (3/2-u-2*v+η)*n) :
    Window n z Y H (T.natDegree+c : ℕ) W.natDegree
      (z+Y+W.natDegree+z-(T.natDegree+c) : ℕ) (η*n) (u*n) (v*n) := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast s.pos
  have hc := s.one
  have hs := s.two
  have hhigh : (T.natDegree+c:ℝ) ≤ z+Y+W.natDegree+z := by
    have hz := s.low
    push_cast at hc hs
    linarith only [hc,hs,hz,mul_le_mul_of_nonneg_right hl hpos.le,
      mul_le_mul_of_nonneg_right ht hpos.le,mul_le_mul_of_nonneg_right hv hpos.le,
      mul_le_mul_of_nonneg_right hu hpos.le,hpos, mul_pos he hpos,
      Nat.cast_nonneg W.natDegree (α := ℝ)]
  have hj : T.natDegree+c ≤ z+Y+W.natDegree+z := by exact_mod_cast hhigh
  refine ⟨mul_pos he hpos,hpos,?_,?_,?_,?_,?_,?_,?_,?_,?_,Nat.cast_nonneg _,s.width⟩
  · linarith only [mul_le_mul_of_nonneg_right hu hpos.le]
  · linarith only [mul_le_mul_of_nonneg_right hv hpos.le]
  · linarith only [mul_le_mul_of_nonneg_right ht hpos.le]
  · push_cast at hs
    linarith only [hs]
  · linarith only [hc]
  · linarith only [s.frequency]
  · rw [Nat.cast_sub hj]
    push_cast
    ring
  · linarith only [s.low,mul_le_mul_of_nonneg_right hl hpos.le]
  · linarith only [hh]

lemma balanced_window (s : Cell n z Y H c W T h u v η r) (he : 0 < η)
    (hu : 3/7 ≤ u) (hv : u+100*η ≤ v) (ht : 2*u+9*v ≤ 5+η)
    (hl : 1-2*u-η ≤ r) (hh : (3/2-u-2*v+η)*n < (z:ℝ)) :
    Y < 3*z ∧ (1-u-v+η)*n ≤ (z:ℝ) ∧ (2-3*u-v+η)*n ≤ (Y:ℝ) ∧
      2*(Y:ℝ)+η*n ≤ 2*(u+v-1/2)*n := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast s.pos
  have hs := s.two
  push_cast at hs
  have hm := mul_le_mul_of_nonneg_right hu hpos.le
  have hgap := mul_le_mul_of_nonneg_right hv hpos.le
  have htop := mul_le_mul_of_nonneg_right ht hpos.le
  have he' := mul_pos he hpos
  have hz : (z:ℝ) ≤ Y := by exact_mod_cast s.order
  have h₁ : (Y:ℝ) < 3*z := by linarith only [hs,hgap,htop,hh,he']
  refine ⟨by exact_mod_cast h₁,?_,?_,?_⟩
  · linarith only [s.low,mul_le_mul_of_nonneg_right hl hpos.le,hgap,he']
  · linarith only [hs,hz,hm,hgap,he']
  · linarith only [hs,hh,he']

end FruitG1Affine.Collapse
end
end

section
open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.Collapse

section Size

variable {n z Y H V w j d u v r B A q : ℝ}

lemma scale_cluster (hw : Window n z Y H V w j d u v)
    (hr : 0 ≤ r) (hq : 1 < q) (hd : 1 ≤ d)
    (hb : 0 ≤ B) (hb' : B ≤ q^d)
    (ha : A^2 ≤ B^2 * q^(2*r+2*z+2*H+j+1) *
      q^(2*z+(H+z+j-2*r)+cap n z (Y+w-r)+10*d)) :
    A ≤ q^(2*z+2*(z+Y)-20*d) := by
  have hp := zero_lt_one.trans hq
  apply le_of_sq_le_sq _ (by positivity)
  apply ha.trans
  have hB := pow_le_pow_left₀ hb hb' 2
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (by positivity))
    (by positivity)).trans
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  linarith only [hw.bound hr,hw.skew (r := r),hw.width,hd]

lemma scale_sum (hw : Window n z Y H V w j d u v)
    (hq : 1 < q) (hl : 3 ≤ q^d) (hn : n ≤ q^d) (hb : B ≤ q^d) :
    B * q^(2*z+Y+2*H+w) + j*B * q^(2*z+2*(z+Y)-20*d) ≤
      q^(2*z+2*(z+Y)-10*d) := by
  have hp := zero_lt_one.trans hq
  have hj : j ≤ q^d := by
    apply le_trans _ hn
    have hs := hw.length
    linarith only [hs.2.2.1, (hw.geometry le_rfl hs.2.1.le).small, hw.positive]
  let t := 2*z+2*(z+Y)-18*d
  have h₁ : B * q^(2*z+Y+2*H+w) ≤ q^t := by
    apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hw.length.2.2.2.2.2,hw.margin]
  have h₂ : j*B * q^(2*z+2*(z+Y)-20*d) ≤ q^t := by
    have hb' : j*B ≤ q^d*q^d := by
      exact (mul_le_mul_of_nonneg_left hb hw.length.2.1.le).trans
        (mul_le_mul_of_nonneg_right hj (by positivity))
    apply (mul_le_mul_of_nonneg_right hb' (by positivity)).trans
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith
  apply (add_le_add h₁ h₂).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (2:ℝ) ≤ 3) hl)
    (by positivity)).trans
  rw [← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  unfold t
  linarith only [hw.margin]

end Size

structure Budget (F : Type) [Field F] [Fintype F] (n : ℕ) (d : ℝ) (B : ℕ) : Prop where
  unit : 1 ≤ d
  constant : 3 ≤ (Fintype.card F:ℝ)^d
  count : (n:ℝ) ≤ (Fintype.card F:ℝ)^d
  bound : (B:ℝ) ≤ (Fintype.card F:ℝ)^d
  loss : lossAt F (20*n) B

theorem eventually_budget (F : Type) [Field F] [Fintype F] {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ B, Budget F n (η*n) B := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  obtain ⟨C,hC,hc⟩ := card_monicDivisors_le_rpow (F := F) (show 0 < η/40 by positivity)
  filter_upwards [FruitG1Affine.Reduction.eventually_linear hq (half_pos he) C,
    FruitG1Affine.Reduction.eventually_linear hq he 3, eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/η))]
      with n hn hl h1 hd
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hd' : 1 ≤ η*(n:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp hd
  refine ⟨⌊q^(η*(n:ℝ))⌋₊,hd',show 3 ≤ q^(η*(n:ℝ)) by linarith,
    show (n:ℝ) ≤ q^(η*(n:ℝ)) by linarith,
    Nat.floor_le (by positivity),?_⟩
  intro f hf hf'
  apply Nat.le_floor
  have hC' : C ≤ q^(η/2*(n:ℝ)) := (le_mul_of_one_le_right hC.le h1').trans hn.le
  have hn' : (f.natDegree:ℝ) ≤ 20*n := by exact_mod_cast hf'
  have hb : q^(η/40*(f.natDegree:ℝ)) ≤ q^(η/2*(n:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    linarith only [mul_le_mul_of_nonneg_left hn' he.le]
  apply (hc f hf).trans
  apply (mul_le_mul hC' hb (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add hp]
  congr 1
  ring

end FruitG1Affine.Collapse
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin
open FruitG1Affine.Dispersion

noncomputable section
namespace FruitG1Affine.Collapse

theorem absorb_energy {q δ : ℝ} {z Y H c j v : ℕ}
    (hq : 1 < q) (hδ : 0 < δ) (hlarge : 3 ≤ q^δ)
    (hgap : (H:ℝ)+10*δ ≤ z) (hcost : (v:ℝ) ≤ c+δ)
    (hdual : (z:ℝ)+Y+z ≤ j+(v:ℝ)) :
    q^(Y+c) * (2*q^(z+Y+v+H) +
      (q^j)⁻¹ * q^(2*(z:ℝ)+2*(z+Y)-10*δ)) ≤ (q^(-δ)*q^(z+Y+c))^2 := by
  have hp : 0 < q := zero_lt_one.trans hq
  let L := 2*((z:ℝ)+Y+c)-9*δ
  have ha : q^(Y+c)*q^(z+Y+v+H) ≤ q^L := by
    rw [← pow_add,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    push_cast
    unfold L
    linarith
  have hb : q^(Y+c)*((q^j)⁻¹*q^(2*(z:ℝ)+2*(z+Y)-10*δ)) ≤ q^L := by
    rw [← Real.rpow_natCast q j,← Real.rpow_neg hp.le,
      ← Real.rpow_natCast q (Y+c),← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    push_cast
    unfold L
    linarith
  rw [mul_add,mul_left_comm _ (2:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) hb).trans ?_
  rw [show 2*q^L+q^L = 3*q^L by ring]
  apply (mul_le_mul_of_nonneg_right hlarge (Real.rpow_pos_of_pos hp L).le).trans
  rw [← Real.rpow_add hp,← Real.rpow_natCast q (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  unfold L
  linarith

variable {F : Type} [Field F] [Fintype F] {n z Y H c j : ℕ} {u v η r : ℝ}
  {W T h : F[X]} {ψ : AddChar F ℂ}

lemma coprime_tails (s : Cell n z Y H c W T h u v η r) (hw : W.natDegree < z) :
    ∀ U ∈ tails z Y h, IsCoprime U.val W := by
  intro U hU
  have hs := (mem_filter.mp hU).2
  refine isCoprime_of_irreducible_dvd (fun hh => s.left.ne_zero hh.2) ?_
  intro P hp hpu hpw
  have hdeg : P.natDegree < z := (natDegree_le_of_dvd hpw s.left.ne_zero).trans_lt hw
  have hm := (Polynomial.mem_normalizedFactors_iff U.property.1.ne_zero).mpr
    ⟨(normalize_associated P).irreducible_iff.mpr hp,monic_normalize hp.ne_zero,
      (normalize_associated P).dvd.trans hpu⟩
  exact hdeg.not_ge ((hs.2.2.2 _ hm).trans_eq Polynomial.natDegree_normalize)

theorem amplitude_of_off (s : Cell n z Y H c W T h u v η r)
    (hψ : ψ ≠ 1) (he : 0 < η) (hgap : (H:ℝ)+10*(η*n) ≤ z)
    (hv : z+Y+W.natDegree ≤ T.natDegree+c)
    (hj : j+(T.natDegree+c) = z+Y+W.natDegree+z) (hj0 : 0 < j)
    (hlarge : 3 ≤ (Fintype.card F:ℝ)^(η*n))
    (hoff : ‖off ψ z Y H j W h‖ ≤
      (Fintype.card F:ℝ)^(2*(z:ℝ)+2*(z+Y)-10*(η*n))) :
    ‖amplitude ψ z Y H c W T h‖ ≤
      (Fintype.card F:ℝ)^(-η*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c) := by
  have hq : 1 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hn := s.pos
  have hpn : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : W.natDegree < z := by
    have hx : (W.natDegree:ℝ) < z := by
      linarith [s.width, mul_pos he hpn,Nat.cast_nonneg H (α := ℝ)]
    exact_mod_cast hx
  have hle : H ≤ z := by
    have hx : (H:ℝ) ≤ z := by linarith [mul_pos he hpn]
    exact_mod_cast hx
  have ht : (T.natDegree:ℝ)+(c:ℝ) ≤ c+η*n := by linarith [s.height]
  have hc : (z:ℝ)+Y+z ≤ j+((T.natDegree+c:ℕ):ℝ) := by
    exact_mod_cast (show z+Y+z ≤ j+(T.natDegree+c) by omega)
  have ha := energy_bound s.left s.unit hψ
    (d := z+Y+W.natDegree-H) (z := z) (Y := Y) (j := j) (by omega) s.freq
    (v := T.natDegree+c) (by omega) (by omega) (by omega)
  apply le_of_sq_le_sq _ (by positivity)
  apply (square_bound ψ z Y H c s.right (coprime_tails s hw)).trans
  rw [neg_mul]
  refine le_trans ?_ (absorb_energy hq (mul_pos he hpn) hlarge hgap (by
    rw [Nat.cast_add]; exact ht) hc)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hoff (by positivity)))

end FruitG1Affine.Collapse
end
end
