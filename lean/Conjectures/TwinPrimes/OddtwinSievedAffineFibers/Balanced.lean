import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Dispersion
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.High

section
/- The content and the representatives use the polynomial conventions
   of FruitG1Affine.Selberg.Fibers and DswFourMarginReflectionRectangle.Closure04
   in CGandGameEngineLearner/goldbach-proofs, Apache License 2.0. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1Affine.Selberg

namespace FruitG1Affine.Balanced
noncomputable section

variable {F : Type} [Field F] [Fintype F] {z c : ℕ}

def pairs (c : ℕ) (S : Finset (M F z)) (W T : F[X]) : Finset (M F c × M F z) :=
  (univ ×ˢ S).filter fun i => IsCoprime (i.2.val * W) (T * i.1.val)

def samples (c : ℕ) (S : Finset (M F z)) (W T h G : F[X]) : Finset (M F c × M F z) :=
  (pairs c S W T).filter fun i => content (T * i.1.val) h = G

def modulus (T G : F[X]) (i : M F c × M F z) := (T * i.1.val) / G

def residue (W T h G : F[X]) (i : M F c × M F z) :=
  let Q := modulus T G i
  Polynomial.modByMonic (-(h/G) * polyModInv Q (i.2.val * W)) Q

variable {S : Finset (M F z)} {W T h G : F[X]} {i j : M F c × M F z}

omit [Fintype F] in
lemma content_divisor (ht : T.Monic) (hh : h ≠ 0) (C : M F c) :
    content (T*C.val) h ∈ monicDivisors h := by
  obtain ⟨hG,hdiv,_⟩ := content_spec (ht.mul C.property.1) h
  exact (mem_monicDivisors_iff hh).mpr
    ⟨((mem_monicDivisors_iff (ht.mul C.property.1).ne_zero).mp hG).1,hdiv⟩

lemma sample_data (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    G.Monic ∧ (modulus T G i).Monic ∧ G * modulus T G i = T * i.1.val ∧
      G * (h/G) = h ∧ IsCoprime (h/G) (modulus T G i) ∧
      IsCoprime (i.2.val * W) (G * modulus T G i) ∧
      G.natDegree + (modulus T G i).natDegree = T.natDegree + c := by
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  have hb := ht.mul i.1.property.1
  obtain ⟨hG,hGh,u,v,huv⟩ := content_spec hb h
  rw [he] at hG hGh huv
  have hg := ((mem_monicDivisors_iff hb.ne_zero).mp hG).1
  obtain ⟨hq,hprod,_⟩ := div_monic_of_mem_monicDivisors hb hG
  have hp : G * (h/G) = h := EuclideanDomain.mul_div_cancel' hg.ne_zero hGh
  refine ⟨hg,hq,hprod,hp,⟨u,v,?_⟩,?_,?_⟩
  · apply mul_left_cancel₀ hg.ne_zero
    change G*(u*(h/G)+v*((T*i.1.val)/G)) = G*1
    linear_combination u * hp + v * hprod - huv
  · unfold modulus
    rw [hprod]
    exact (mem_filter.mp hi').2
  · unfold modulus
    rw [← hg.natDegree_mul hq,hprod,ht.natDegree_mul i.1.property.1,i.1.property.2]

lemma sample_modulus (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    modulus T G i ∈ dswM F (T.natDegree+c-G.natDegree) := by
  obtain ⟨_,hq,_,_,_,_,hd⟩ := sample_data ht hi
  exact mem_dswM_iff.mpr ⟨hq, by omega⟩

lemma same_modulus (ht : T.Monic) (hi : i ∈ samples c S W T h G)
    (hj : j ∈ samples c S W T h G) (he : modulus T G i = modulus T G j) :
    i.1 = j.1 := by
  have hi' := (sample_data ht hi).2.2.1
  have hj' := (sample_data ht hj).2.2.1
  rw [he,hj'] at hi'
  exact Subtype.ext (mul_left_cancel₀ ht.ne_zero hi'.symm)

lemma sample_size (ht : T.Monic) :
    ((samples c S W T h G).card : ℝ) ≤
      (Fintype.card F:ℝ)^(T.natDegree+c-G.natDegree+z) := by
  let d := T.natDegree+c-G.natDegree
  have hcard : (dswM F d).card = (Fintype.card F)^d := by
    rw [← card_M, ← card_univ]
    refine card_bij (fun A hA => (⟨A,mem_dswM_iff.mp hA⟩ : M F d))
      (fun _ _ => mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he) ?_
    exact fun P _ => ⟨P.val,mem_dswM_iff.mpr P.property,rfl⟩
  have hle : (samples c S W T h G).card ≤
      (dswM F d ×ˢ (univ : Finset (M F z))).card := by
    refine card_le_card_of_injOn (fun i => (modulus T G i,i.2))
      (fun i hi => mem_product.mpr ⟨sample_modulus ht hi,mem_univ _⟩) ?_
    intro i hi j hj he
    have hs := congrArg Prod.snd he
    exact Prod.ext (same_modulus ht hi hj (congrArg Prod.fst he)) hs
  rw [card_product,hcard,card_univ,card_M,← pow_add] at hle
  exact_mod_cast hle

lemma residue_relation (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    modulus T G i ∣ (i.2.val * W) * residue W T h G i + h/G := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := sample_data ht hi
  let Q := modulus T G i
  let R := i.2.val * W
  let g := h/G
  let w := residue W T h G i
  have hr : IsCoprime R Q := (IsCoprime.mul_right_iff.mp hc).2
  have hw : Q ∣ w - (-g * polyModInv Q R) := dvd_modByMonic_sub _ _
  change Q ∣ R*w + g
  rw [show R*w + g = R*(w-(-g*polyModInv Q R)) - g*(R*polyModInv Q R-1) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hw _)
    (dvd_mul_of_dvd_right (dvd_mul_polyModInv_sub_one hr) _)

lemma residue_unit (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    IsCoprime (residue W T h G i) (modulus T G i) := by
  obtain ⟨_,_,_,_,⟨a,b,hab⟩,_,_⟩ := sample_data ht hi
  obtain ⟨t,ht'⟩ := residue_relation ht hi
  exact ⟨-a*(i.2.val * W),b+a*t,by linear_combination hab - a * ht'⟩

lemma residue_mem (ht : T.Monic) (hi : i ∈ samples c S W T h G) :
    residue W T h G i ∈ dswV F (T.natDegree+c-G.natDegree) := by
  obtain ⟨hm,hd⟩ := mem_dswM_iff.mp (sample_modulus ht hi)
  apply mem_dswV_iff.mpr
  apply mem_degreeLT.mpr
  rw [← hd, ← degree_eq_natDegree hm.ne_zero]
  exact degree_modByMonic_lt _ hm

lemma sample_inj (ht : T.Monic) (hz : z < T.natDegree+c-G.natDegree)
    (hi : i ∈ samples c S W T h G) (hj : j ∈ samples c S W T h G)
    (he : modulus T G i = modulus T G j) (hw : residue W T h G i = residue W T h G j) :
    i = j := by
  obtain ⟨hm,hd⟩ := mem_dswM_iff.mp (sample_modulus ht hi)
  have hc := (sample_data ht hi).2.2.2.2.2.1
  have hW := (IsCoprime.mul_left_iff.mp (IsCoprime.mul_right_iff.mp hc).2).2
  have hj' := residue_relation ht hj
  rw [← he,← hw] at hj'
  have hsub := dvd_sub (residue_relation ht hi) hj'
  rw [add_sub_add_right_eq_sub,← sub_mul,← sub_mul,mul_assoc] at hsub
  have hdvd := (hW.mul_left (residue_unit ht hi)).symm.dvd_of_dvd_mul_right hsub
  have heq := modByMonic_eq_of_dvd_sub hm hdvd
  have hdeg (P : M F z) : P.val.degree < (modulus T G i).degree := by
    rw [degree_eq_natDegree P.property.1.ne_zero,degree_eq_natDegree hm.ne_zero,
      P.property.2,hd,Nat.cast_lt]
    exact hz
  rw [(modByMonic_eq_self_iff hm).mpr (hdeg i.2),
    (modByMonic_eq_self_iff hm).mpr (hdeg j.2)] at heq
  exact Prod.ext (same_modulus ht hi hj he) (Subtype.ext heq)

end
end FruitG1Affine.Balanced
end

section
/- The input below is the statement of DswStepRoughFourthMoment in
   CGandGameEngineLearner/goldbach-proofs, Apache License 2.0.
   Du, Shen and Wang, Theorem 6.2(i). We use a singleton degree type
   and the zero auxiliary frequency. -/

open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin UniqueFactorizationMonoid
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1Affine.Dispersion

namespace FruitG1Affine.Balanced
noncomputable section

def Input : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((HMod.hMod x c).coeff (c.natDegree - 1))
    Odd q → ∀ κ ε : ℝ, 0 < κ → κ < 1/10 → 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a H r j : ℕ, 1 ≤ H → H ≤ a → a ≤ n → 1 ≤ r →
    ∀ ds : Multiset ℕ, (∀ d ∈ ds, κ*n < (d : ℝ)) →
    ∀ (f : Polynomial K → ℂ) (b : K → ℂ), (∀ P, ‖f P‖ ≤ 1) → (∀ x, ‖b x‖ ≤ 1) →
    let fac := fun A : Polynomial K => UniqueFactorizationMonoid.normalizedFactors A
    let den := (M a).filter (fun A => Squarefree A ∧ (fac A).map Polynomial.natDegree = ds)
    let row := fun u c w : Polynomial K =>
      ∑ A ∈ den, ∑ z ∈ (V r).filter (fun z => c ∣ A*z-1), ∑ t ∈ (V H).erase 0,
        ((fac A).map f).prod * b (t.coeff (H-1)) * E c (w*t*z) * E A (Polynomial.X^(a-H)*u*t)
    let τ := min (4*(H : ℝ)) (min (2*((a : ℝ)+H)-r) (max 0 ((r : ℝ)+H-a+j)))
    (∑ u ∈ V j, ∑ c ∈ M r, ∑ w ∈ (V r).filter (fun w => IsCoprime w c), ‖row u c w‖^4) /
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)

variable {F : Type} [Field F] [Fintype F]

def den (F : Type) [Field F] [Fintype F] (Y : ℕ) : Finset F[X] :=
  (dswM F Y).filter fun A =>
    Squarefree A ∧ (normalizedFactors A).map natDegree = {Y}

def inverses (d : ℕ) (Q A : F[X]) : Finset F[X] :=
  (dswV F d).filter fun x => Q ∣ A*x-1

def units (d : ℕ) (Q : F[X]) : Finset F[X] :=
  (dswV F d).filter fun w => IsCoprime w Q

def phase (ψ : AddChar F ℂ) (Q x : F[X]) : ℂ :=
  ψ ((HMod.hMod x Q).coeff (Q.natDegree - 1))

def row (ψ : AddChar F ℂ) (Y H d : ℕ) (f : F[X] → ℂ) (slope : F) (u Q w : F[X]) : ℂ :=
  ∑ A ∈ den F Y, ∑ x ∈ inverses d Q A, ∑ t ∈ (dswV F H).erase 0,
    ((normalizedFactors A).map f).prod * ψ (slope*t.coeff (H-1)) *
      phase ψ Q (w*t*x) * phase ψ A (X^(Y-H)*u*t)

def Moment (ψ : AddChar F ℂ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ Y H d : ℕ, 1 ≤ H → H ≤ Y → Y ≤ n → 1 ≤ d → (1/100:ℝ)*n < (Y:ℝ) →
    ∀ (f : F[X] → ℂ) (slope : F), (∀ P, ‖f P‖ ≤ 1) →
    (∑ t ∈ dswV F 0, ∑ Q ∈ dswM F d, ∑ w ∈ units d Q,
      ‖row ψ Y H d f slope t Q w‖^4) / (Fintype.card F:ℝ)^(4*(Y+H)+d+0) ≤
      (Fintype.card F:ℝ)^(ε*n-AffineHighCorner.weight Y H d)

set_option maxHeartbeats 1400000 in
theorem moment_of (input : Input) (ho : Odd (Fintype.card F))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Moment ψ n ε := by
  have hex : ∃ x, ψ x ≠ 1 := by
    by_contra! hall
    apply hψ
    ext x
    exact hall x
  obtain ⟨N, hN⟩ := input F ψ (fun x y => ψ.map_add_eq_mul x y)
    (norm_addChar_eq_one ψ) hex ho (1/100) ε (by norm_num) (by norm_num) hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro Y H d hH hHY hY hd hrough f slope hf
  have ht : ∀ y ∈ ({Y} : Multiset ℕ), (1/100:ℝ)*n < (y:ℝ) := by
    intro y hy
    rw [Multiset.mem_singleton.mp hy]
    exact hrough
  have hb : ∀ x : F, ‖ψ (slope*x)‖ ≤ 1 := fun x => (norm_addChar_eq_one ψ _).le
  have h := hN n hn Y H d 0 hH hHY hY hd {Y} ht f (fun x => ψ (slope*x)) hf hb
  simp only [Nat.cast_zero, add_zero] at h
  exact h

omit [Fintype F] in
lemma phase_eq (ψ : AddChar F ℂ) {Q : F[X]} (hm : Q.Monic) (x : F[X]) :
    phase ψ Q x = residueChar F ψ Q x := by
  have hd : Q ∣ x - HMod.hMod x Q := by
    refine ⟨x / Q, ?_⟩
    linear_combination -EuclideanDomain.div_add_mod x Q
  unfold phase residueChar residueCoeff
  rw [modByMonic_eq_of_dvd_sub hm hd,
    (modByMonic_eq_self_iff hm).mpr (degree_mod_lt x hm.ne_zero)]

omit [Fintype F] in
lemma coprime_of_one {Q A x : F[X]} (h : Q ∣ A*x-1) : IsCoprime A Q := by
  obtain ⟨t, ht⟩ := h
  exact ⟨x,-t,by linear_combination ht⟩

lemma inverses_eq {d : ℕ} {Q A : F[X]} (hm : Q.Monic) (hd : Q.natDegree = d)
    (hc : IsCoprime A Q) :
    inverses d Q A = {Polynomial.modByMonic (polyModInv Q A) Q} := by
  subst d
  let x := Polynomial.modByMonic (polyModInv Q A) Q
  have hx : x ∈ V F Q.natDegree := mem_degreeLT.mpr (by
    rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt _ hm)
  have hinv : Q ∣ A*x-1 := by
    have h := dvd_mul_of_dvd_right (dvd_modByMonic_sub (polyModInv Q A) Q) A
    rw [mul_sub] at h
    simpa only [sub_add_sub_cancel] using dvd_add h (dvd_mul_polyModInv_sub_one hc)
  ext y
  rw [inverses, mem_filter, mem_dswV_iff, mem_singleton]
  constructor
  · rintro ⟨hy,hy'⟩
    have he := modByMonic_eq_of_dvd_sub hm (dvd_sub_polyModInv_of_mul_sub_one hc hy')
    rw [(modByMonic_eq_self_iff hm).mpr (by
      rw [degree_eq_natDegree hm.ne_zero]
      exact mem_degreeLT.mp hy)] at he
    exact he
  · rintro rfl
    exact ⟨hx,hinv⟩

lemma sum_freq (H : ℕ) (f : F[X] → ℂ) :
    (∑ t ∈ (dswV F H).erase 0, f t) = ∑ t ∈ frequencies F H, f t.val := by
  symm
  refine sum_bij (fun t _ => t.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro t ht
    exact mem_erase.mpr ⟨(mem_filter.mp ht).2,mem_dswV_iff.mpr t.property⟩
  · intro t ht
    obtain ⟨hne, hv⟩ := mem_erase.mp ht
    exact ⟨⟨t,mem_dswV_iff.mp hv⟩,mem_filter.mpr ⟨mem_univ _,hne⟩,rfl⟩

end
end FruitG1Affine.Balanced
end

section
/- Specialization of the denominator and additive character in
   DswStepRoughFourthMoment, CGandGameEngineLearner/goldbach-proofs,
   Apache License 2.0. Multiplicity is included in the prime weight,
   so equal prime degrees require no separate count. -/

open scoped Classical Polynomial
open Polynomial Finset OddTwin UniqueFactorizationMonoid
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1Affine.Dispersion

namespace FruitG1Affine.Balanced
noncomputable section

variable {F : Type} [Field F] [Fintype F] {z Y H d : ℕ}

def primeWeight (z : ℕ) (h P : F[X]) : ℂ :=
  if IsCoprime P h then multiplicity z P else 0

lemma primeWeight_bound (z : ℕ) (h P : F[X]) : ‖primeWeight z h P‖ ≤ 1 := by
  unfold primeWeight
  split
  · exact norm_multiplicity _ _
  · norm_num

lemma mem_den {A : F[X]} :
    A ∈ den F Y ↔ A ∈ M F Y ∧ Irreducible A := by
  rw [den,mem_filter,mem_dswM_iff]
  constructor
  · rintro ⟨hA,_,ht⟩
    have hcard := congrArg Multiset.card ht
    rw [Multiset.card_map,Multiset.card_singleton] at hcard
    obtain ⟨P,hP⟩ := Multiset.card_eq_one.mp hcard
    have hi := irreducible_of_normalized_factor P
      (show P ∈ normalizedFactors A by simp [hP])
    have hp := prod_normalizedFactors hA.1.ne_zero
    rw [hP,Multiset.prod_singleton] at hp
    exact ⟨hA,hp.irreducible hi⟩
  · rintro ⟨hA,hi⟩
    refine ⟨hA,hi.squarefree,?_⟩
    rw [normalizedFactors_irreducible hi,hA.1.normalize_eq_self,
      Multiset.map_singleton,hA.2]

lemma tails_eq (hz : z ≤ Y) (hy : Y < 3*z) (h : F[X]) :
    tails z Y h = ((univ : Finset (M F Y)).filter
      (fun U => Irreducible U.val)).filter (fun U => IsCoprime U.val h) := by
  ext U
  simp only [tails,mem_filter,mem_univ,true_and]
  constructor
  · intro hu
    exact ⟨rest_prime U.property.1 hu (U.property.2.trans_lt hy),hu.2.1⟩
  · rintro ⟨hi,hc⟩
    refine ⟨hi.squarefree,hc,?_,?_⟩
    · rw [normalizedFactors_irreducible hi,Multiset.card_singleton]
      exact odd_one
    · intro P hP
      rw [normalizedFactors_irreducible hi,U.property.1.normalize_eq_self,
        Multiset.mem_singleton] at hP
      rw [hP,U.property.2]
      exact hz

lemma opposite_mod (ψ : AddChar F ℂ) (H : ℕ) (slope : F) {Q : F[X]}
    (hm : Q.Monic) (w A : F[X]) :
    opposite ψ H slope Q (Polynomial.modByMonic w Q) A = opposite ψ H slope Q w A := by
  unfold opposite
  split
  · refine sum_congr rfl fun t _ => ?_
    congr 1
    apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hm
    rw [← sub_mul,← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_modByMonic_sub w Q) _) _
  · rfl

set_option maxHeartbeats 1000000 in
private lemma inner_row (ψ : AddChar F ℂ) (H Y : ℕ) (slope : F)
    {Q : F[X]} (hm : Q.Monic) (hd : Q.natDegree = d)
    (w A : F[X]) (b : ℂ) :
    (∑ x ∈ inverses d Q A, ∑ t ∈ (dswV F H).erase 0,
      b * ψ (slope*t.coeff (H-1)) * phase ψ Q (w*t*x) * phase ψ A (X^(Y-H)*0*t)) =
      b * opposite ψ H slope Q w A := by
  by_cases hc : IsCoprime A Q
  · rw [inverses_eq hm hd hc,sum_singleton,opposite,ite_eq_left hc,mul_sum]
    rw [sum_freq]
    refine sum_congr rfl fun t _ => ?_
    have hz : phase ψ A (X^(Y-H)*0*t.val) = 1 := by
      simp [phase,ψ.map_zero_eq_one]
    have he : phase ψ Q (w*t.val*(Polynomial.modByMonic (polyModInv Q A) Q)) =
        residueChar F ψ Q (w*t.val*polyModInv Q A) := by
      rw [phase_eq ψ hm]
      apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hm
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_modByMonic_sub _ _) _
    rw [hz,he,mul_one,mul_assoc]
  · have he : inverses d Q A = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun x hx => hc (coprime_of_one (mem_filter.mp hx).2)
    rw [he,sum_empty,opposite,ite_eq_right hc,mul_zero]

set_option maxHeartbeats 1200000 in
lemma row_zero (ψ : AddChar F ℂ) (H : ℕ) (h : F[X]) (slope : F)
    (hz : z ≤ Y) (hy : Y < 3*z) {Q : F[X]} (hm : Q.Monic)
    (hd : Q.natDegree = d) (w : F[X]) :
    row ψ Y H d (primeWeight z h) slope 0 Q w =
      ∑ U ∈ tails z Y h, multiplicity z U.val * opposite ψ H slope Q w U.val := by
  rw [tails_eq hz hy,sum_filter,row]
  symm
  refine sum_bij (fun U _ => U.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_ ?_
  · intro U hu
    exact mem_den.mpr ⟨U.property,(mem_filter.mp hu).2⟩
  · intro A hA
    obtain ⟨hm',hi⟩ := mem_den.mp hA
    exact ⟨⟨A,hm'⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · intro U hu
    have hi := (mem_filter.mp hu).2
    rw [inner_row ψ H Y slope hm hd,normalizedFactors_irreducible hi,
      U.property.1.normalize_eq_self,Multiset.map_singleton,Multiset.prod_singleton]
    simp only [primeWeight,ite_mul,zero_mul]

end
end FruitG1Affine.Balanced
end

section
/- Numerical margins for the reflected fourth moment. The normalized
   parameters use the degree removed by the common divisor in both the
   first coordinate and the shift. See AffineHighCorner.normalized_fourth. -/

open scoped Classical Polynomial
open Polynomial Filter OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion AffineHighCorner

namespace FruitG1Affine.Balanced

variable {F : Type} [Field F] {n z Y H c g d : ℕ} {W T h : F[X]} {u v δ r : ℝ}

set_option maxHeartbeats 1200000 in
lemma geometry (s : Cell n z Y H c W T h u v (δ/100) r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hu : 2/5 ≤ u) (huv : u ≤ v) (hv : v ≤ 19/40)
    (hz : (1-u-v+δ)*n ≤ (z:ℝ)) (hlo : (2-3*u-v+δ)*n ≤ (Y:ℝ))
    (hhi : 2*(Y:ℝ)+δ*n ≤ 2*(u+v-1/2)*n)
    (hd : g+d = T.natDegree+c) (hg : (g:ℝ) ≤ (n:ℝ)/4) :
    H ≤ Y ∧ Y ≤ n ∧ (1/100:ℝ)*n < (Y:ℝ) ∧ z < d ∧
      usable (u+(g:ℝ)/n) v ((Y:ℝ)/n) δ := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr s.pos
  have huv' := mul_le_mul_of_nonneg_right huv hn.le
  have hv' := mul_le_mul_of_nonneg_right hv hn.le
  have hu' := mul_le_mul_of_nonneg_right hu hn.le
  have hδn := mul_pos hδ hn
  have hδn' := mul_le_mul_of_nonneg_right hδ' hn.le
  have hzy : (z:ℝ) ≤ Y := by exact_mod_cast s.order
  have hsum : (z:ℝ)+Y = (1-v)*n := by simpa only [Nat.cast_add] using s.two
  have hmod : (g:ℝ)+d = (1-u)*n := by
    rw [← Nat.cast_add,hd,s.one]
  have hgap : (z:ℝ)+δ*n ≤ d := by
    linarith only [hzy, hsum, hmod, huv', hv', hg, hδn', hn]
  have hg' : (0:ℝ) ≤ g := Nat.cast_nonneg _
  have hb : (Y:ℝ)/n + δ ≤ 1-v := by
    rw [← le_sub_iff_add_le,div_le_iff₀ hn]
    linarith only [hz, hsum, huv', hv', hn]
  refine ⟨?_,?_,?_,?_,?_,hb,?_,?_,fun s' w hs hw => ?_⟩
  · exact_mod_cast (show (H:ℝ) ≤ Y by
      linarith only [s.frequency,s.width,hδn,hzy,hz])
  · exact_mod_cast (show (Y:ℝ) ≤ n by
      linarith only [hsum,huv',hu',Nat.cast_nonneg (α := ℝ) z,hn])
  · linarith only [hzy,hsum,hv',hn]
  · exact_mod_cast (show (z:ℝ) < d by linarith only [hgap,hδn])
  · rw [le_div_iff₀ hn]
    linarith only [hsum,hzy]
  · rw [le_div_iff₀ hn]
    have he := div_mul_cancel₀ (g:ℝ) hn.ne'
    linarith only [he,hz,hzy,hg']
  · have he : (d:ℝ)/n = 1-(u+(g:ℝ)/n) := by
      apply mul_right_cancel₀ hn.ne'
      rw [div_mul_cancel₀ _ hn.ne', sub_mul, add_mul, div_mul_cancel₀ _ hn.ne']
      linarith only [hmod]
    rw [← he,le_div_iff₀ hn,add_mul,sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith only [hsum,hgap]
  · apply ceiling_margins hs hw hb
    · rw [le_div_iff₀ hn]
      have he := div_mul_cancel₀ (g:ℝ) hn.ne'
      linarith only [he,hlo,hg']
    · apply le_of_mul_le_mul_right _ hn
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
      have he := div_mul_cancel₀ (g:ℝ) hn.ne'
      linarith only [he,hhi,hg']

lemma parameters (s : Cell n z Y H c W T h u v (δ/100) r)
    (hd : g+d = T.natDegree+c) :
    (H:ℝ) = (1-(u+(g:ℝ)/n)-v+((W.natDegree:ℝ)+g)/n+0)*n ∧
    (d:ℝ) = (1-(u+(g:ℝ)/n)+0)*n ∧
    ((d+z:ℕ):ℝ) = ((1-(u+(g:ℝ)/n))+(1-v)-(Y:ℝ)/n)*n := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr s.pos
  have hd' : (g:ℝ)+d = (1-u)*n := by rw [← Nat.cast_add,hd,s.one]
  have hzy : (z:ℝ)+Y = (1-v)*n := by simpa only [Nat.cast_add] using s.two
  have hg := div_mul_cancel₀ (g:ℝ) hn.ne'
  have hw := div_mul_cancel₀ ((W.natDegree:ℝ)+g) hn.ne'
  have hy := div_mul_cancel₀ (Y:ℝ) hn.ne'
  rw [Nat.cast_add]
  refine ⟨?_,?_,?_⟩ <;> linarith only [s.frequency,hd',hzy,hg,hw,hy]

lemma save_fourth {q x : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ)
    (s : Cell n z Y H c W T h u v (δ/100) r)
    (hb : (x / q^(n+H))^4 ≤ q^((δ/2-δ)*(n:ℝ))) :
    x ≤ q^(-3*(δ/100)*(n:ℝ)) * q^(z+Y+c) := by
  have hp := zero_lt_one.trans_le hq
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr s.pos
  have hrel : (z:ℝ)+Y+W.natDegree+(T.natDegree+c:ℝ) = n+H := by exact_mod_cast s.rel
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  rw [div_pow] at hb
  refine ((div_le_iff₀ (by positivity)).mp hb).trans ?_
  rw [← Real.rpow_natCast q (n+H),← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,← Real.rpow_natCast q (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  linarith only [s.width,s.height,hrel,mul_pos hδ hn]

lemma save_large {q : ℝ} (hq : 1 ≤ q) (hδ' : δ ≤ 1/100)
    (s : Cell n z Y H c W T h u v (δ/100) r)
    (hu : 2/5 ≤ u) (huv : u ≤ v)
    (hd : g+d = T.natDegree+c) (hg : (n:ℝ)/4 < (g:ℝ)) :
    q^(d+z) * q^(Y+H) ≤ q^(-3*(δ/100)*(n:ℝ)) * q^(z+Y+c) := by
  have hp := zero_lt_one.trans_le hq
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hd' : (g:ℝ)+d = T.natDegree+(c:ℝ) := by exact_mod_cast hd
  rw [← pow_add,← Real.rpow_natCast q (d+z+(Y+H)),← Real.rpow_natCast q (z+Y+c),
    ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  linarith only [s.width,s.height,s.frequency,hd',hg,hn,
    mul_le_mul_of_nonneg_right hu hn,mul_le_mul_of_nonneg_right huv hn,
    mul_le_mul_of_nonneg_right hδ' hn]

lemma divisor_cost (F : Type) [Field F] [Fintype F] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ h : F[X], h ≠ 0 → h.natDegree ≤ n →
      ((monicDivisors h).card : ℝ) ≤ (Fintype.card F:ℝ)^(2*η*(n:ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  obtain ⟨C,hC,hdiv⟩ := card_monicDivisors_le_rpow (F := F) hη
  filter_upwards [Reduction.eventually_linear hq hη C, eventually_ge_atTop 1]
    with n hlin hn h hh hd
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : C ≤ q^(η*(n:ℝ)) := (le_mul_of_one_le_right hC.le hn').trans hlin.le
  have hb : q^(η*(h.natDegree:ℝ)) ≤ q^(η*(n:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hd) hη.le)
  refine (hdiv h hh).trans ((mul_le_mul hc hb (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (zero_lt_one.trans hq)]
  exact congrArg (fun t : ℝ => q^t) (by ring)

end FruitG1Affine.Balanced
end

section
/- The common divisor is fixed before taking the fourth moment. This allows
   the modulus to recover the monic C and the residue to recover P.
   The fourth moment is supplied by DswStepRoughFourthMoment in
   CGandGameEngineLearner/goldbach-proofs, Apache License 2.0. -/

open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1Affine.Dispersion FruitG1Affine.Selberg

namespace FruitG1Affine.Balanced
noncomputable section

variable {F : Type} [Field F] [Fintype F]
variable {z Y H c n : ℕ} {u v δ r : ℝ} {W T h G : F[X]}

def inner (ψ : AddChar F ℂ) (Y H : ℕ) (W T h : F[X]) (i : M F c × M F z) : ℂ :=
  ∑ U ∈ tails z Y h, multiplicity z U.val *
    column ψ H h (i.2.val * W * U.val) (T * i.1.val)

def term (ψ : AddChar F ℂ) (Y H : ℕ) (W T h : F[X]) (i : M F c × M F z) : ℂ :=
  (OddTwin.moebius F i.1.val : ℂ) * inner ψ Y H W T h i

lemma term_norm (ψ : AddChar F ℂ) (Y H : ℕ) (W T h : F[X]) (i : M F c × M F z) :
    ‖term ψ Y H W T h i‖ ≤ (Fintype.card F:ℝ)^(Y+H) := by
  rw [term,norm_mul,pow_add]
  apply (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one i.1.val)).trans
  refine sum_monic _ _ (by positivity) fun U _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_multiplicity _ _)).trans
    (column_norm ψ H _ _ _)

lemma term_zero (ψ : AddChar F ℂ) (Y H : ℕ) (h : F[X]) (i : M F c × M F z)
    (hi : ¬ IsCoprime (i.2.val * W) (T * i.1.val)) :
    term ψ Y H W T h i = 0 := by
  unfold term inner
  suffices ∀ U : M F Y, column ψ H h (i.2.val * W * U.val) (T * i.1.val) = 0 by
    simp only [this,mul_zero,sum_const_zero]
  intro U
  have hn : ¬ IsCoprime (T * i.1.val) (i.2.val * W * U.val) :=
    fun hc => hi (IsCoprime.mul_right_iff.mp hc).1.symm
  exact ite_eq_right hn

set_option maxHeartbeats 1300000 in
lemma split_amplitude (ψ : AddChar F ℂ) (z Y H c : ℕ) (W T h : F[X])
    (ht : T.Monic) (hh : h ≠ 0) :
    amplitude ψ z Y H c W T h =
      ∑ G ∈ monicDivisors h, ∑ i ∈ samples c (primes z h) W T h G, term ψ Y H W T h i := by
  have hmap : ∀ i ∈ pairs c (primes z h) W T, content (T*i.1.val) h ∈ monicDivisors h :=
    fun i _ => content_divisor ht hh _
  have he : (∑ i ∈ pairs c (primes z h) W T, term ψ Y H W T h i) =
      ∑ i ∈ (univ : Finset (M F c)) ×ˢ primes z h, term ψ Y H W T h i := by
    rw [pairs,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    next hbad => exact (term_zero ψ Y H h i hbad).symm
  unfold samples
  rw [sum_fiberwise_of_maps_to hmap,he]
  symm
  rw [sum_product,sum_comm,amplitude,broad]
  refine sum_congr rfl fun P _ => ?_
  unfold term inner wave
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => sum_congr rfl fun C _ => ?_
  rw [mul_right_comm P.val W U.val,mul_left_comm]

set_option maxHeartbeats 1500000 in
lemma reflect_inner (ψ : AddChar F ℂ) (s : Cell n z Y H c W T h u v (δ/100) r)
    (hy : Y < 3*z) {i : M F c × M F z} (hi : i ∈ samples c (primes z h) W T h G) :
    inner ψ Y H W T h i =
      row ψ Y H (T.natDegree+c-G.natDegree) (primeWeight z h) (h.coeff n-1)
        0 (modulus T G i) (residue W T h G i) := by
  obtain ⟨hg,hq,hprod,hh,_,hc,hd⟩ := sample_data s.right hi
  have hdeg := (mem_dswM_iff.mp (sample_modulus s.right hi)).2
  rw [row_zero ψ H h _ s.order hy hq hdeg,inner]
  refine sum_congr rfl fun U hu => ?_
  have hcU := (mem_filter.mp hu).2.2.1
  have huG : IsCoprime U.val G := by
    rw [← hh] at hcU
    exact (IsCoprime.mul_right_iff.mp hcU).1
  have hR := i.2.property.1.mul s.left
  have htotal : (i.2.val*W*U.val).natDegree + (G*modulus T G i).natDegree = n+H := by
    rw [hR.natDegree_mul U.property.1,i.2.property.1.natDegree_mul s.left,
      hg.natDegree_mul hq,i.2.property.2,U.property.2,hd]
    simpa only [Nat.add_right_comm z W.natDegree Y] using s.rel
  have hcol := reflect_column s.freq ψ hg hq hR U.property.1 hc huG htotal
    (h := h/G) (by rw [hh]; exact s.degree)
  rw [hh,hprod] at hcol
  rw [hcol,residue,opposite_mod ψ _ _ hq]

set_option maxHeartbeats 2200000 in
lemma layer_bound (ψ : AddChar F ℂ) (hM : Moment ψ n (δ/2))
    (s : Cell n z Y H c W T h u v (δ/100) r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hu : 2/5 ≤ u) (huv : u ≤ v) (hv : v ≤ 19/40)
    (hy : Y < 3*z) (hz : (1-u-v+δ)*n ≤ (z:ℝ)) (hlo : (2-3*u-v+δ)*n ≤ (Y:ℝ))
    (hhi : 2*(Y:ℝ)+δ*n ≤ 2*(u+v-1/2)*n) (G : F[X]) :
    ‖∑ i ∈ samples c (primes z h) W T h G, term ψ Y H W T h i‖ ≤
      (Fintype.card F:ℝ)^(-3*(δ/100)*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c) := by
  let I := samples c (primes z h) W T h G
  let d := T.natDegree+c-G.natDegree
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := (Nat.one_lt_cast.mpr Fintype.one_lt_card).le
  rcases I.eq_empty_or_nonempty with hempty | ⟨i,hi⟩
  · change ‖∑ i ∈ I, term ψ Y H W T h i‖ ≤ _
    rw [hempty,sum_empty,norm_zero]
    positivity
  have hd : G.natDegree+d = T.natDegree+c := by
    have h := (sample_data s.right hi).2.2.2.2.2.2
    unfold d
    omega
  have hcard : (I.card:ℝ) ≤ q^(d+z) := sample_size s.right
  by_cases hg : (G.natDegree:ℝ) ≤ (n:ℝ)/4
  · obtain ⟨hHY,hYn,hrough,hzd,husable⟩ :=
      geometry s hδ hδ' hu huv hv hz hlo hhi hd hg
    obtain ⟨hH,hd',hs⟩ := parameters s hd
    have hsize : (I.card:ℝ) ≤
        q^(((1-(u+(G.natDegree:ℝ)/n))+(1-v)-(Y:ℝ)/n)*n) := by
      rw [← hs,Real.rpow_natCast]
      exact hcard
    let f := primeWeight z h
    let b := h.coeff n-1
    have hm := hM Y H d s.freq hHY hYn (by omega) hrough f b (primeWeight_bound z h)
    have hzero : (0:F[X]) ∈ dswV F 0 := mem_dswV_iff.mpr (Submodule.zero_mem _)
    have hnorm := AffineHighCorner.normalized_fourth I (dswV F 0) (dswM F d) (units d)
      (row ψ Y H d f b) (modulus T G) (residue W T h G) hzero
      (fun _ hj => sample_modulus s.right hj)
      (fun _ hj => mem_filter.mpr ⟨residue_mem s.right hj,residue_unit s.right hj⟩)
      (fun _ hj _ hk => sample_inj s.right hzd hj hk)
      (fun j => (OddTwin.moebius F j.1.val : ℂ)) (fun j _ => norm_moebius_le_one _)
      (n := n) (A := Y) (H := H) (r := d) (ε := δ/2) (e := δ)
      (u := u+(G.natDegree:ℝ)/n) (v := v) (a := (Y:ℝ)/n)
      (s := ((W.natDegree:ℝ)+G.natDegree)/n) (l := 0)
      hq (div_mul_cancel₀ (Y:ℝ) (Nat.cast_ne_zero.mpr s.pos.ne')).symm
      hH hd' (by positivity) le_rfl husable hsize hm
    have he : (∑ j ∈ I, term ψ Y H W T h j) =
        ∑ j ∈ I, (OddTwin.moebius F j.1.val : ℂ) *
          row ψ Y H d f b 0 (modulus T G j) (residue W T h G j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [term,reflect_inner ψ s hy hj]
    apply save_fourth hq hδ s
    change (‖∑ j ∈ I, term ψ Y H W T h j‖ / q^(n+H))^4 ≤ _
    rw [he]
    exact hnorm
  · have htriv := sum_tame I (term ψ Y H W T h) (q^(Y+H))
      (fun j _ => term_norm ψ Y H W T h j)
    exact htriv.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      (save_large hq hδ' s hu huv hd (lt_of_not_ge hg)))

theorem balanced_of (input : Input) (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (u v r : ℝ) (z Y H c : ℕ) (W T h : F[X]),
        Cell n z Y H c W T h u v η r →
        2/5 ≤ u → u ≤ v → v ≤ 19/40 → Y < 3*z →
        (1-u-v+δ)*n ≤ (z:ℝ) →
        (2-3*u-v+δ)*n ≤ (Y:ℝ) →
        2*(Y:ℝ)+δ*n ≤ 2*(u+v-1/2)*n →
        ‖amplitude ψ z Y H c W T h‖ ≤
          (Fintype.card F:ℝ)^(-η*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c) := by
  refine ⟨δ/100,by positivity,?_⟩
  filter_upwards [moment_of input ho hψ (half_pos hδ),
    divisor_cost F (show 0 < δ/100 by positivity)] with n hm hc
  intro u v r z Y H c W T h s hu huv hv hy hz hlo hhi
  have hd := hc h s.shift s.degree
  let q : ℝ := Fintype.card F
  have hq : 0 < q := by unfold q; positivity
  rw [split_amplitude ψ z Y H c W T h s.right s.shift]
  refine (sum_tame _ _ (q^(-3*(δ/100)*(n:ℝ))*q^(z+Y+c))
    (fun G _ => layer_bound ψ hm s hδ hδ' hu huv hv hy hz hlo hhi G)).trans ?_
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
  change q^(2*(δ/100)*(n:ℝ)) * (q^(-3*(δ/100)*(n:ℝ)) * q^(z+Y+c)) =
    q^(-(δ/100)*(n:ℝ)) * q^(z+Y+c)
  rw [← mul_assoc,← Real.rpow_add hq]
  congr 2
  ring

end
end FruitG1Affine.Balanced
end
