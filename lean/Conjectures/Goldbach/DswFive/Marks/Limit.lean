import Conjectures.Goldbach.DswFive.Marks.Estimate
import Conjectures.Goldbach.DswResidual.SpectralBuchstabEnvelope
-- SPDX-License-Identifier: Apache-2.0

/-! ## Fiber -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_irreducible squarefree_iff_nodup_normalizedFactors)
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


variable {n y v t u G : ℕ} {F E T J D H h : Poly} {a : 𝓚}

theorem divide {s : ℕ} (hD : monicAt s D) (hF : monicAt n F) (hd : D ∣ F) :
    monicAt (n-s) (F /ₘ D) ∧ D*(F/ₘD)=F := by
  obtain ⟨Y,rfl⟩ := hd
  rw [mul_divByMonic_cancel_left Y hD.1]
  have hm : Y.Monic := hD.1.of_mul_monic_left hF.1
  have he := hF.2
  rw [natDegree_mul hD.1.ne_zero hm.ne_zero,hD.2] at he
  exact ⟨⟨hm,by omega⟩,rfl⟩

theorem signed_eq {X : Poly} (hD : monicAt u D) (hr : OddGoldbach.rough y D)
    (hh : dswG a h (E*X) ∈ monics n) :
    Slice.sign y (n-u) h E D (C (-a)*X) =
      if D ∣ dswG a h (E*X) ∧ OddGoldbach.rough y (dswG a h (E*X)) then
        OddGoldbach.μ (dswG a h (E*X)/ₘD) else 0 := by
  by_cases hd : D ∣ dswG a h (E*X)
  · obtain ⟨hm,he⟩ := divide hD (mem_monics.mp hh) hd
    have he' : E*(C (-a)*X)+D*(dswG a h (E*X)/ₘD) = h := by
      rw [he,dswG,C_neg]
      ring
    rw [Slice.sign_eq hD.1.ne_zero hm he' y]
    have hr' : OddGoldbach.rough y (D*(dswG a h (E*X)/ₘD)) ↔ OddGoldbach.rough y D ∧ OddGoldbach.rough y (dswG a h (E*X)/ₘD) := rough_mul
    rw [he] at hr'
    simp only [hr',hr,hd,true_and]
  rw [ite_eq_right (fun hx => hd hx.1)]
  by_contra hn
  obtain ⟨Y,_,he,_⟩ := Slice.sign_witness hn
  rw [C_neg] at he
  exact hd ⟨Y,by unfold dswG; linear_combination -he⟩

theorem type_eq (he : E ∈ Slice.outer v h)
    (hF : F ∈ monics n) (hd : E ∣ F) :
    v ::ₘ degType (F/ₘE) = degType F := by
  obtain ⟨hm,hi,hv⟩ := mem_primes.mp (mem_filter.mp he).1
  obtain ⟨X,rfl⟩ := hd
  have hx := hm.of_mul_monic_left (mem_monics.mp hF).1
  rw [mul_divByMonic_cancel_left X hm]
  unfold degType
  rw [normalizedFactors_mul hm.ne_zero hx.ne_zero,normalizedFactors_irreducible hi,
    hm.normalize_eq_self,Multiset.singleton_add,Multiset.map_cons,hv]

theorem left_image (hv : v ≤ n) (hE : E ∈ Slice.outer v h) (hy : y < v) :
    (Slice.support y (n-v)).image (fun X => E*X) =
      (monics n).filter (fun F => E ∣ F ∧ OddGoldbach.rough y F) := by
  have he := Slice.outer_monic hE
  have hr := Pick.prime_rough (mem_filter.mp hE).1 hy
  ext F
  simp only [Slice.support,mem_image,mem_filter,mem_monics]
  constructor
  · rintro ⟨X,⟨hX,hX'⟩,rfl⟩
    exact ⟨by have hh := monicAt_mul he hX; rw [Nat.add_sub_of_le hv] at hh; exact hh,
      dvd_mul_right _ _,hr.mul hX'⟩
  rintro ⟨hF,hd,hR⟩
  obtain ⟨hX,h1⟩ := divide he hF hd
  rw [← h1,rough_mul] at hR
  exact ⟨_,⟨hX,hR.2⟩,h1⟩

def attended (v : ℕ) (h F : Poly) :=
  (Slice.outer v h).filter (· ∣ F)

def lift (c : ℕ → Poly → Poly → ℝ) (v : ℕ) (T h F : Poly) :=
  ∑ E ∈ attended v h F, c v T (F/ₘE)

def residue (D H : Poly) := if D ∣ H then OddGoldbach.μ (H/ₘD) else 0

def jointGood (a : 𝓚) (y : ℕ) (h F : Poly) := OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)

theorem by_prime {b : ℝ} {c : ℕ → Poly → Poly → ℝ}
    (hv : v ≤ n) (hy : y < v) (hh : h-C (1-a)*X^n ∈ vectors n)
    (hD : monicAt u D) (hr : OddGoldbach.rough y D) (he : E ∈ Slice.outer v h) :
    (∑ X ∈ Slice.support y (n-v), c v T X * (b * Slice.sign y (n-u) h E D (C (-a)*X))) =
    ∑ F ∈ monics n, if jointGood a y h F ∧ E ∣ F then
      c v T (F/ₘE) * (b * residue D (dswG a h F)) else 0 := by
  have heq : (∑ F ∈ monics n, if jointGood a y h F ∧ E ∣ F then
      c v T (F/ₘE) * (b * residue D (dswG a h F)) else 0) =
      ∑ F ∈ (monics n).filter (fun F => E ∣ F ∧ OddGoldbach.rough y F),
      if OddGoldbach.rough y (dswG a h F) then
        c v T (F/ₘE) * (b * residue D (dswG a h F)) else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun F _ => ?_
    unfold jointGood
    split_ifs <;> tauto
  rw [heq,← left_image hv he hy,sum_image]
  · refine sum_congr rfl fun R hR => ?_
    have hF : E*R ∈ monics n := by
      have hm := monicAt_mul (Slice.outer_monic he) (mem_monics.mp (mem_filter.mp hR).1)
      exact mem_monics.mpr (by rwa [Nat.add_sub_of_le hv] at hm)
    rw [signed_eq hD hr (G_mem_monics hh hF),mul_divByMonic_cancel_left R (Slice.outer_monic he).1]
    unfold residue
    split_ifs <;> simp_all only [mul_zero] <;> tauto
  · exact (fun _ _ _ _ he' => mul_left_cancel₀ (Slice.outer_monic he).1.ne_zero he')

end DswLeastPrime.Mark
end
end

/-! ## Registry -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_irreducible squarefree_iff_nodup_normalizedFactors)
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


def V (n y : ℕ) := Ioo y n
def degrees (n G : ℕ) := Ioc (n/G) n
def residues (n G v t : ℕ) := (Icc 1 n).filter (Span n G v t)

theorem grouped (n G y : ℕ) :
    Group G n (V n y) (fun _ => degrees n G) (residues n G) := by
  refine ⟨fun v hv => mem_range.mpr (mem_Ioo.mp hv).2,fun v _ => ⟨?_,?_⟩⟩
  · rw [degrees,Nat.card_Ioc]
    exact Nat.sub_le _ _
  · intro t ht
    exact ⟨(mem_Ioc.mp ht).1, fun j hj => (mem_filter.mp hj).2⟩

def coef (L : Poly → Poly) (W : Poly → ℝ) (T J : Poly) : ℝ :=
  if Squarefree (T*J) ∧ L (T*J)=T then W (T*J) else 0

theorem coef_ok {L : Poly → Poly} {W : Poly → ℝ} (hw : ∀ D, |W D| ≤ 1) :
    Coeff L (coef L W) := by
  constructor
  · intro T J
    unfold coef
    split
    · exact hw _
    · simp
  · intro T J hn
    unfold coef at hn
    split at hn
    · exact ‹Squarefree (T*J) ∧ L (T*J)=T›.2
    · exact (hn rfl).elim

def registered (n y : ℕ) (h : Poly) :=
  (dswUpto n).filter fun D => OddGoldbach.rough y D ∧ Squarefree D ∧ IsCoprime D h

def accepts (n G v : ℕ) (L : Poly → Poly) (D : Poly) :=
  L D ∈ factors D ∧ Span n G v (L D).natDegree (D.natDegree-(L D).natDegree)

abbrev Entry := Σ _ : ℕ, Σ _ : Poly, Σ _ : ℕ, Poly

def domain (n y G v : ℕ) (h : Poly) : Finset Entry :=
  (degrees n G).sigma fun t => (Slice.outer t h).sigma fun _ =>
    (residues n G v t).sigma fun u => Slice.marks y u h

def merge (x : Entry) := x.2.1*x.2.2.2

def select (L : Poly → Poly) (D : Poly) : Entry :=
  ⟨(L D).natDegree,L D,D.natDegree-(L D).natDegree,D/ₘ(L D)⟩

def allowed (L : Poly → Poly) (x : Entry) :=
  Squarefree (merge x) ∧ L (merge x) = x.2.1

variable {n y v t u G : ℕ} {T J D h : Poly} {L : Poly → Poly} {x : Entry}

theorem join_entry (hy : y ≤ n/G)
    (hx : x ∈ (domain n y G v h).filter (allowed L)) :
    merge x ∈ (registered n y h).filter (accepts n G v L) ∧
      select L (merge x) = x := by
  obtain ⟨t,T,u,J⟩ := x
  simp only [domain,mem_filter,mem_sigma,allowed,merge] at hx
  obtain ⟨⟨ht,hT,hu,hJ⟩,hsq,he⟩ := hx
  have hsp := (mem_filter.mp hu).2
  have htj : monicAt (t+u) (T*J) :=
    monicAt_mul (Slice.outer_monic hT) (Slice.marks_monic hJ)
  have htp := (mem_filter.mp hT).1
  have htr := Pick.prime_rough htp (hy.trans_lt (mem_Ioc.mp ht).1)
  have hrr := htr.mul (Slice.marks_rough hJ)
  have hc := (mem_filter.mp hT).2.mul_left (mem_filter.mp hJ).2
  have hn := hsp.upper
  have hdeg : t+u ≤ n := (show t+u ≤ v+t+2*u by omega).trans
    ((Nat.le_add_right _ _).trans hn)
  have hm := mem_primes.mp htp
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_dswUpto_iff.mpr
    ⟨htj.1,htj.2.le.trans hdeg⟩,hrr,hsq,hc⟩,?_⟩,?_⟩
  · simp only [accepts,merge,he,htj.2,hm.2.2,Nat.add_sub_cancel_left]
    exact ⟨(mem_factors htj.1.ne_zero).mpr ⟨hm.1,hm.2.1,dvd_mul_right _ _⟩,hsp⟩
  · simp only [select,merge,he,htj.2,hm.2.2,Nat.add_sub_cancel_left,
      mul_divByMonic_cancel_left J hm.1]

theorem split_entry (hd : D ∈ (registered n y h).filter (accepts n G v L)) :
    select L D ∈ (domain n y G v h).filter (allowed L) ∧ merge (select L D) = D := by
  obtain ⟨hd,hacc⟩ := mem_filter.mp hd
  obtain ⟨dh,hr,hsq,hc⟩ := mem_filter.mp hd
  obtain ⟨hm,hdeg⟩ := mem_dswUpto_iff.mp dh
  obtain ⟨ht,hsp⟩ := hacc
  obtain ⟨htm,hti,htd⟩ := (mem_factors hm.ne_zero).mp ht
  obtain ⟨hj,hje⟩ := divide (n := D.natDegree) (s := (L D).natDegree) ⟨htm,rfl⟩ ⟨hm,rfl⟩ htd
  have hr' : OddGoldbach.rough y (L D*(D/ₘ(L D))) := hje.symm ▸ hr
  have hs' : Squarefree (D/ₘ(L D)) := Squarefree.squarefree_of_dvd
    ⟨L D,by rw [mul_comm,hje]⟩ hsq
  have hc' : IsCoprime (D/ₘ(L D)) h :=
    hc.of_isCoprime_of_dvd_left ⟨L D,by rw [mul_comm,hje]⟩
  have hu := (squarefree_iff_nodup_normalizedFactors hj.1.ne_zero).mp hs'
  simp only [domain,mem_filter,mem_sigma,allowed,merge,select,hje]
  refine ⟨⟨⟨mem_Ioc.mpr ⟨hsp.lower,(natDegree_le_of_dvd htd hm.ne_zero).trans hdeg⟩,
    mem_filter.mpr ⟨mem_primes.mpr ⟨htm,hti,rfl⟩,hc.of_isCoprime_of_dvd_left htd⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hsp.positive,hsp.at_most⟩,hsp⟩,
    mem_filter.mpr ⟨Pattern.Degree.mem_modelSet.mpr ⟨hj.1,hj.2,
      (rough_mul.mp hr').2,hu⟩,hc'⟩⟩,hsq,trivial⟩,trivial⟩

end DswLeastPrime.Mark
end
end

/-! ## Collapse -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_irreducible squarefree_iff_nodup_normalizedFactors)
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


variable {n y v G : ℕ} {h : Poly} {L : Poly → Poly} {W : Poly → ℝ} {a : 𝓚}

def unitCell (a : 𝓚) (n y v : ℕ) (h : Poly) (b : Poly → Poly → ℝ)
    (c : ℕ → Poly → Poly → ℝ) (x : Entry) : ℝ :=
  ∑ E ∈ Slice.outer v h, ∑ X ∈ Slice.support y (n-v),
    c v x.2.1 X * (b x.2.1 x.2.2.2 *
      Slice.sign y (n-x.1-x.2.2.1) h E (merge x) (C (-a)*X))

theorem unit_sum (a : 𝓚) (n y G v : ℕ) (h : Poly)
    (b : Poly → Poly → ℝ) (c : ℕ → Poly → Poly → ℝ) :
    (∑ t ∈ degrees n G, ∑ T ∈ Slice.outer t h, ∑ u ∈ residues n G v t,
      cell a n y v t u h b (c v) T) =
    ∑ x ∈ domain n y G v h, unitCell a n y v h b c x := by
  simp only [domain,sum_sigma]
  refine sum_congr rfl fun t _ => sum_congr rfl fun T _ => sum_congr rfl fun u _ => ?_
  simp only [cell,strand,mul_sum,unitCell,merge]
  rw [sum_comm]
  simp_rw [sum_comm (s := Slice.support y (n-v))]
  exact sum_comm

theorem unit_eval (hy : y ≤ n/G) (hv : v ∈ V n y) (hh : h-C (1-a)*X^n ∈ vectors n)
    (b : Poly → Poly → ℝ) (c : ℕ → Poly → Poly → ℝ)
    (x : Entry) (hx : x ∈ domain n y G v h) :
    unitCell a n y v h b c x =
    ∑ F ∈ monics n, if jointGood a y h F then
      lift c v x.2.1 h F * (b x.2.1 x.2.2.2 * residue (merge x) (dswG a h F)) else 0 := by
  obtain ⟨t,T,u,J⟩ := x
  simp only [domain,mem_sigma] at hx
  obtain ⟨ht,hT,_,hJ⟩ := hx
  have hr := (Pick.prime_rough (mem_filter.mp hT).1
    (hy.trans_lt (mem_Ioc.mp ht).1)).mul (Slice.marks_rough hJ)
  have hm := monicAt_mul (Slice.outer_monic hT) (Slice.marks_monic hJ)
  obtain ⟨hyv,hvn⟩ := mem_Ioo.mp hv
  simp only [unitCell,merge,Nat.sub_sub]
  rw [sum_congr rfl fun E he => by_prime hvn.le hyv hh hm hr he, sum_comm]
  refine sum_congr rfl fun F _ => ?_
  by_cases ht : jointGood a y h F
  · simp only [ht,true_and,ite_true,lift,attended,sum_mul,sum_filter,ite_mul,zero_mul]
  · simp [ht]

def net (n y G v : ℕ) (h : Poly) (L : Poly → Poly) (W : Poly → ℝ)
    (c : ℕ → Poly → Poly → ℝ) (F H : Poly) :=
  ∑ D ∈ (registered n y h).filter (accepts n G v L),
    lift c v (L D) h F * (W D * residue D H)

theorem to_net (hy : y ≤ n/G) (L : Poly → Poly) (W : Poly → ℝ)
    (c : ℕ → Poly → Poly → ℝ) (F H h : Poly) (v : ℕ) :
    (∑ x ∈ domain n y G v h,
      lift c v x.2.1 h F * (coef L W x.2.1 x.2.2.2 * residue (merge x) H)) =
    net n y G v h L W c F H := by
  let f (x : Entry) := lift c v x.2.1 h F * (coef L W x.2.1 x.2.2.2 * residue (merge x) H)
  have hf : ∑ x ∈ (domain n y G v h).filter (allowed L), f x =
      ∑ x ∈ domain n y G v h, f x := by
    refine sum_subset (filter_subset _ _) fun x hx hn => ?_
    have hu : ¬ allowed L x := fun hx' => hn (mem_filter.mpr ⟨hx,hx'⟩)
    change ¬ (Squarefree (x.2.1*x.2.2.2) ∧ L (x.2.1*x.2.2.2)=x.2.1) at hu
    simp only [f,coef,ite_eq_right hu,zero_mul,mul_zero]
  refine hf.symm.trans ?_
  unfold net
  refine sum_bij' (fun x _ => merge x) (fun D _ => select L D)
    (fun _ hx => (join_entry hy hx).1) (fun _ hd => (split_entry hd).1)
    (fun _ hx => (join_entry hy hx).2) (fun _ hd => (split_entry hd).2) ?_
  intro x hx
  obtain ⟨hsq,he⟩ := (mem_filter.mp hx).2
  have ha : Squarefree (x.2.1*x.2.2.2) ∧ L (x.2.1*x.2.2.2)=x.2.1 := ⟨hsq,he⟩
  simp only [f,coef,ite_eq_left ha,he]
  rfl

theorem unfold_expression (hy : y ≤ n/G) (hh : h-C (1-a)*X^n ∈ vectors n)
    (L : Poly → Poly) (W : Poly → ℝ) (c : ℕ → Poly → Poly → ℝ) :
    expression a n y h (V n y) (fun _ => degrees n G) (residues n G)
        (fun _ => coef L W) c =
    ∑ F ∈ monics n, if jointGood a y h F then
      ∑ v ∈ V n y, net n y G v h L W c F (dswG a h F) else 0 := by
  have he (v : ℕ) (hv : v ∈ V n y) :
      (∑ t ∈ degrees n G, ∑ T ∈ Slice.outer t h, ∑ u ∈ residues n G v t,
        cell a n y v t u h (coef L W) (c v) T) =
      ∑ F ∈ monics n, if jointGood a y h F then
        net n y G v h L W c F (dswG a h F) else 0 := by
    rw [unit_sum,sum_congr rfl (unit_eval hy hv hh (coef L W) c),sum_comm]
    refine sum_congr rfl fun F _ => ?_
    by_cases hs : jointGood a y h F
    · simp only [ite_eq_left hs]
      exact to_net hy L W c F _ h v
    · simp [hs]
  rw [expression,sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun F _ => ?_
  by_cases hs : jointGood a y h F <;> simp [hs]

end DswLeastPrime.Mark
end
end

/-! ## Pluck -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_irreducible squarefree_iff_nodup_normalizedFactors)
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


abbrev Picker := Multiset ℕ → ℕ → ℕ

def portion (π : Picker) (f : Multiset ℕ → ℝ) (v t : ℕ) (m : Multiset ℕ) :=
  if π m t=v then f m / (m.count v : ℝ) else 0

def distribute (π : Picker) (f : Multiset ℕ → ℝ) (v : ℕ) (T X : Poly) :=
  portion π f v T.natDegree (v ::ₘ degType X)

variable {n y v G : ℕ} {h F D T : Poly} {π : Picker} {f : Multiset ℕ → ℝ}

theorem portion_le (hf : ∀ m, |f m| ≤ 1) (π : Picker) (v t : ℕ)
    (m : Multiset ℕ) (hm : v ∈ m) :
    |portion π f v t m| ≤ 1 := by
  unfold portion
  split
  · have hc : (1:ℝ) ≤ m.count v := by exact_mod_cast Multiset.count_pos.mpr hm
    rw [abs_div,show |(m.count v:ℝ)|=(m.count v:ℝ) from abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ ((hf m).trans hc) (by positivity)
  · simp

theorem distribute_le (hf : ∀ m, |f m| ≤ 1) (π : Picker) (v : ℕ) (T X : Poly) :
    |distribute π f v T X| ≤ 1 :=
  portion_le hf _ _ _ _ (Multiset.mem_cons_self _ _)

theorem lift_eq (π : Picker) (f : Multiset ℕ → ℝ) (v : ℕ) (T h : Poly)
    (hF : F ∈ monics n) :
    lift (distribute π f) v T h F =
      ((attended v h F).card:ℝ) * portion π f v T.natDegree (degType F) := by
  have hp (E : Poly) (he : E ∈ attended v h F) :
      distribute π f v T (F/ₘE) = portion π f v T.natDegree (degType F) := by
    obtain ⟨he,hd⟩ := mem_filter.mp he
    rw [distribute,type_eq he hF hd]
  rw [lift,sum_congr rfl hp,sum_const,nsmul_eq_mul]

theorem count_le (v : ℕ) (h : Poly) (hF : F ∈ monics n) :
    (attended v h F).card ≤ (degType F).count v := by
  have hn := (mem_monics.mp hF).1.ne_zero
  have hs : attended v h F ⊆ (factors F).filter (fun P => v=P.natDegree) := by
    intro P hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hm,hi,he⟩ := mem_primes.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨(mem_factors hn).mpr ⟨hm,hi,hd⟩,he.symm⟩
  refine (card_le_card hs).trans ?_
  rw [degType,Multiset.count_map,← Finset.card_val,Finset.filter_val]
  exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.dedup_le _))

theorem count_eq (v : ℕ) (hF : F ∈ monics n) (hs : Squarefree F) (hc : IsCoprime F h) :
    (attended v h F).card = (degType F).count v := by
  have hn := (mem_monics.mp hF).1.ne_zero
  have he : attended v h F = (factors F).filter (fun P => v=P.natDegree) := by
    ext P
    simp only [attended,Slice.outer,mem_filter,mem_primes,mem_factors hn]
    exact ⟨fun ⟨⟨⟨hm,hi,he⟩,_⟩,hd⟩ => ⟨⟨hm,hi,hd⟩,he.symm⟩,
      fun ⟨⟨hm,hi,hd⟩,he⟩ => ⟨⟨⟨hm,hi,he.symm⟩,hc.of_isCoprime_of_dvd_left hd⟩,hd⟩⟩
  have hv : (factors F).val = normalizedFactors F :=
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hn).mp hs)
  rw [he,degType,Multiset.count_map,← Finset.card_val,Finset.filter_val,hv]

theorem abs_lift_le (hf : ∀ m, |f m| ≤ 1) (π : Picker) (v : ℕ) (T h : Poly)
    (hF : F ∈ monics n) :
    |lift (distribute π f) v T h F| ≤ 1 := by
  rw [lift_eq π f v T h hF,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),portion]
  split
  · rw [abs_div,show |((degType F).count v:ℝ)|=((degType F).count v:ℝ) from abs_of_nonneg (by positivity)]
    by_cases hz : (degType F).count v = 0
    · simp [hz]
    have hn : (0:ℝ) < (degType F).count v := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [← mul_div_assoc,div_le_iff₀ hn,one_mul]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (hf _)).trans
      (Nat.cast_le.mpr (count_le v h hF))
  · simp

theorem lifted {π : Picker} {T : Poly} (f : Multiset ℕ → ℝ)
    (hF : F ∈ monics n) (hs : Squarefree F) (hc : IsCoprime F h)
    (he : π (degType F) T.natDegree = v) (hv : v ∈ degType F) :
    lift (distribute π f) v T h F = f (degType F) := by
  have hn : (0:ℝ) < (degType F).count v := by exact_mod_cast Multiset.count_pos.mpr hv
  rw [lift_eq π f v T h hF,count_eq v hF hs hc,portion,ite_eq_left he,
    mul_div_cancel₀ _ hn.ne']

end DswLeastPrime.Mark
end
end

/-! ## Good -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_irreducible squarefree_iff_nodup_normalizedFactors)
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


/-- The degree of the selected left prime only uses the left degree
partition and the degree of the distinguished right prime. -/
def Eligible (n G : ℕ) (π : Picker) (L : Poly → Poly) (f : Multiset ℕ → ℝ)
    (W : Poly → ℝ) : Prop :=
  ∀ m, m.sum=n → f m ≠ 0 → ∀ D, D.Monic → Squarefree D → W D ≠ 0 →
    let v := π m (L D).natDegree
    v ∈ m ∧ accepts n G v L D

variable {n y v G : ℕ} {h F H D : Poly} {π : Picker} {f : Multiset ℕ → ℝ}
    {L : Poly → Poly} {W : Poly → ℝ} {a : 𝓚}

theorem Span.mem {t u : ℕ} (hs : Span n G v t u) (hy : y ≤ n/G) : v ∈ V n y := by
  obtain ⟨hu,ht,hv,_,hl⟩ := hs
  exact mem_Ioo.mpr ⟨by omega,by omega⟩

theorem sum_lift (hy : y ≤ n/G) (ha : Eligible n G π L f W)
    (hF : F ∈ monics n) (hs : Squarefree F) (hc : IsCoprime F h)
    (hd : D ∈ registered n y h) (H : Poly) :
    (∑ v ∈ V n y, if accepts n G v L D then
      lift (distribute π f) v (L D) h F * (W D * residue D H) else 0) =
      f (degType F) * (W D * residue D H) := by
  by_cases hz : f (degType F)=0
  · simp only [lift_eq π f _ _ h hF,portion,hz,zero_div,ite_self,mul_zero,zero_mul,sum_const_zero]
  by_cases hw : W D=0
  · simp [hw]
  obtain ⟨hm,_,hsq,_⟩ := mem_filter.mp hd
  have hmf := mem_monics.mp hF
  obtain ⟨hp,he⟩ := ha _ ((degType_sum hmf.1).trans hmf.2) hz _
    (mem_dswUpto_iff.mp hm).1 hsq hw
  rw [sum_eq_single_of_mem _ (he.2.mem hy),ite_eq_left he,lifted f hF hs hc rfl hp]
  intro v _ hv
  rw [lift_eq π f v (L D) h hF,portion,ite_eq_right (Ne.symm hv),mul_zero,zero_mul,ite_self]

theorem net_sum (hy : y ≤ n/G) (ha : Eligible n G π L f W)
    (hF : F ∈ monics n) (hs : Squarefree F) (hc : IsCoprime F h) (H : Poly) :
    (∑ v ∈ V n y, net n y G v h L W (distribute π f) F H) =
      f (degType F) * ∑ D ∈ registered n y h, W D * residue D H := by
  simp only [net,sum_filter]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun _ hd => sum_lift hy ha hF hs hc hd H

theorem residue_eq (hm : H.Monic) (hs : Squarefree H) (hd : D.Monic) (hdv : D ∣ H) :
    residue D H = (-1:ℝ)^(normalizedFactors (H/D)).card := by
  rw [residue,ite_eq_left hdv,div_eq_divByMonic_of_dvd hd hdv]
  obtain ⟨Y,rfl⟩ := hdv
  have hYm := hd.of_mul_monic_left hm
  rw [mul_divByMonic_cancel_left Y hd]
  have hsqY : Squarefree Y := Squarefree.squarefree_of_dvd ⟨D,by rw [mul_comm]⟩ hs
  unfold OddGoldbach.μ
  exact ite_eq_left ((squarefree_iff_nodup_normalizedFactors hYm.ne_zero).mp hsqY)

theorem sum_residue (W : Poly → ℝ) (hH : H ∈ monics n)
    (hs : Squarefree H) (hr : OddGoldbach.rough y H) (hc : IsCoprime H h) :
    (∑ D ∈ registered n y h, W D * residue D H) =
      BoxBase.Z_real W 0 1 n H := by
  rw [registered,BoxBase.Z_real,sum_filter,sum_filter]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hm,hle⟩ := mem_dswUpto_iff.mp hd
  by_cases hdv : D ∣ H
  · have hs' := Squarefree.squarefree_of_dvd hdv hs
    have hc' := hc.of_isCoprime_of_dvd_left hdv
    have hr' : OddGoldbach.rough y D := fun P hp hpd => hr P hp (hpd.trans hdv)
    have h0 : (0:ℝ)*n ≤ D.natDegree := by simp
    have h1 : (D.natDegree:ℝ) ≤ (1:ℝ)*n := by rw [one_mul]; exact_mod_cast hle
    rw [ite_eq_left ⟨hr',hs',hc'⟩,ite_eq_left ⟨hdv,h0,h1⟩,
      residue_eq (mem_monics.mp hH).1 hs hm hdv]
  · simp [residue,hdv]

theorem sum_good (hy : y ≤ n/G) (he : Eligible n G π L f W) (ha : a ≠ 0)
    (hh : h-C (1-a)*X^n ∈ vectors n) (hF : F ∈ monics n)
    (hr : jointGood a y h F) (hs : Squarefree (F*dswG a h F)) :
    (∑ v ∈ V n y, net n y G v h L W (distribute π f) F (dswG a h F)) =
      f (degType F) * BoxBase.Z_real W 0 1 n (dswG a h F) := by
  obtain ⟨hcF,hcH,_,hsF,hsH⟩ := coprime_of_squarefree_mul_affine ha hs
  rw [net_sum hy he hF hsF hcF,sum_residue W (G_mem_monics hh hF) hsH hr.2 hcH]

end DswLeastPrime.Mark
end
end

/-! ## Bad -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_irreducible squarefree_iff_nodup_normalizedFactors)
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


variable {n y v G Q : ℕ} {h F H D : Poly} {π : Picker} {f : Multiset ℕ → ℝ}
    {L : Poly → Poly} {W : Poly → ℝ} {a : 𝓚}

theorem abs_residue (D H : Poly) : |residue D H| ≤ 1 := by
  unfold residue
  split
  · exact mu_le _
  · simp

theorem abs_net (hf : ∀ m, |f m| ≤ 1) (hW : ∀ D, |W D| ≤ 1)
    (hF : F ∈ monics n) (hH : H ∈ monics n) (hQ : n/(y+1) ≤ Q) :
    |net n y G v h L W (distribute π f) F H| ≤ (2:ℝ)^Q := by
  let R := (registered n y h).filter (accepts n G v L)
  let S := R.filter (· ∣ H)
  let g := fun D => lift (distribute π f) v (L D) h F * (W D * residue D H)
  have hs : S.card ≤ 2^Q := by
    have hm := mem_monics.mp hH
    refine (rough_divisors (a := y) hm.1.ne_zero ?_).trans
      (Nat.pow_le_pow_right (by decide) (by rw [hm.2]; exact hQ))
    intro D hd
    obtain ⟨hd,hdv⟩ := mem_filter.mp hd
    obtain ⟨hm,hr,_⟩ := mem_filter.mp (mem_filter.mp hd).1
    exact ⟨(mem_dswUpto_iff.mp hm).1,hdv,hr⟩
  have he : ∑ D ∈ S, g D = ∑ D ∈ R, g D := by
    refine sum_subset (filter_subset _ _) fun D hd hn => ?_
    have hh : ¬ D ∣ H := fun hx => hn (mem_filter.mpr ⟨hd,hx⟩)
    simp only [g,residue,ite_eq_right hh,mul_zero]
  have hpt (D : Poly) (_ : D ∈ S) : |g D| ≤ 1 := by
    unfold g
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (abs_lift_le hf π v _ h hF)).trans ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) (hW D)).trans (abs_residue _ _)
  change |∑ D ∈ R, g D| ≤ _
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hs

theorem abs_total (hf : ∀ m, |f m| ≤ 1) (hW : ∀ D, |W D| ≤ 1)
    (hF : F ∈ monics n) (hH : H ∈ monics n) (hQ : n/(y+1) ≤ Q) :
    |∑ v ∈ V n y, net n y G v h L W (distribute π f) F H| ≤ (n:ℝ)*(2:ℝ)^Q := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ =>
      abs_net hf hW hF hH hQ).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc : (V n y).card ≤ n := by rw [V,Nat.card_Ioo]; omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

def empirical (a : 𝓚) (n y : ℕ) (h : Poly) (f : Multiset ℕ → ℝ) (W : Poly → ℝ) :=
  ∑ F ∈ monics n, if dswRough y (F*dswG a h F) then
    f (degType F) * BoxBase.Z_real W 0 1 n (dswG a h F) else 0

def relaxed (a : 𝓚) (n y G : ℕ) (h : Poly) (π : Picker) (L : Poly → Poly)
    (f : Multiset ℕ → ℝ) (W : Poly → ℝ) :=
  expression a n y h (V n y) (fun _ => degrees n G) (residues n G)
    (fun _ => coef L W) (distribute π f)

theorem difference (hy : y ≤ n/G) (he : Eligible n G π L f W)
    (hf : ∀ m, |f m| ≤ 1) (hW : ∀ D, |W D| ≤ 1)
    (ha : a ≠ 0) (hh0 : h ≠ 0) (hh : h-C (1-a)*X^n ∈ vectors n)
    (hQ : n/(y+1) ≤ Q) :
    |empirical a n y h f W - relaxed a n y G h π L f W| ≤
      (n:ℝ)*(2:ℝ)^Q * (3*((n:ℝ)+1)) * (𝓺:ℝ)^n * Pattern.Degree.tail y := by
  rw [empirical,relaxed,unfold_expression hy hh,← sum_sub_distrib]
  let bad (F : Poly) := jointGood a y h F ∧ ¬ Squarefree (F*dswG a h F)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ F ∈ monics n, if bad F then (n:ℝ)*(2:ℝ)^Q else 0) ?_ ?_
  · refine sum_le_sum fun F hF => ?_
    rw [dswRough_iff, rough_mul]
    by_cases hr : jointGood a y h F
    · have hr' : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) := hr
      by_cases hs : Squarefree (F*dswG a h F)
      · rw [ite_eq_left ⟨hs,hr'⟩,ite_eq_left hr,sum_good hy he ha hh hF hr hs,
          sub_self, abs_zero,ite_eq_right (fun hz => hz.2 hs)]
      · rw [ite_eq_right (fun hx => hs hx.1),ite_eq_left hr,zero_sub,abs_neg,
          ite_eq_left (show bad F from ⟨hr,hs⟩)]
        exact abs_total hf hW hF (G_mem_monics hh hF) hQ
    · rw [ite_eq_right (fun hx => hr hx.2),ite_eq_right hr,sub_zero,abs_zero,
        ite_eq_right (fun hx => hr hx.1)]
  · rw [← sum_filter,sum_const,nsmul_eq_mul]
    simp only [bad,jointGood,and_assoc]
    refine (mul_le_mul_of_nonneg_right (bad_pairs_count (y := y) ha hh0 hh)
      (by positivity : 0 ≤ (n:ℝ)*(2:ℝ)^Q)).trans_eq ?_
    ring

end DswLeastPrime.Mark
end
end

/-! ## Raw -/
section
/- Adapted from Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
and Conjectures.Goldbach.FfsumOdd.SliceTail in goldbach-proofs. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
noncomputable section
namespace DswLeastPrime.Mark
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_irreducible squarefree_iff_nodup_normalizedFactors)
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound


variable {n y G Q : ℕ} {κ ε : ℝ} {h : Poly} {π : Picker}
    {f : Multiset ℕ → ℝ} {L : Poly → Poly} {W : Poly → ℝ} {a : 𝓚}

theorem Scale.tail (hs : Scale n G y Q κ) :
    (n:ℝ)*(2:ℝ)^Q * (3*((n:ℝ)+1)) * Pattern.Degree.tail y ≤ 1/(n:ℝ)^8 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hs.npos
  have hp : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hn
  have hq : (1:ℝ) ≤ (2:ℝ)^Q := one_le_pow₀ (by norm_num)
  have hr := hs.rare
  unfold Slice.RareBudget at hr
  rw [Pattern.Degree.tail,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ hr
  have ht : (3:ℝ)*((n:ℝ)+1) ≤ 6*(n:ℝ) := by linarith
  have h2 : 6 ≤ (𝓺:ℝ)*(1+8*(n:ℝ)) := by
    have h3 := le_mul_of_one_le_left (by positivity : 0 ≤ 1+8*(n:ℝ)) order_gt_one_real.le
    linarith
  calc
    _ ≤ (n:ℝ)*(2:ℝ)^Q * (6*(n:ℝ)) * (n:ℝ)^8 := by gcongr
    _ = 6*(2:ℝ)^Q * (n:ℝ)^10 := by ring
    _ ≤ (𝓺:ℝ)*(1+8*(n:ℝ))*((2:ℝ)^Q)^2*(n:ℝ)^10 :=
      mul_le_mul_of_nonneg_right (mul_le_mul h2 (le_self_pow₀ hq (by decide))
        (by positivity) (by positivity)) (by positivity)

theorem Scale.tolerance (hs : Scale n G y Q κ) (h : Poly)
    (hε : 0 < ε) (hn : 4/(ε*(euler 1)^2) ≤ (n:ℝ)) :
    1/(n:ℝ)^8 ≤ ε * (((y:ℝ)+1)^2/(n:ℝ)^2) * OddGoldbach.avoid y h := by
  have hp := euler_pos 1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hs.npos
  have hn0 : (0:ℝ)<n := by linarith
  have h1 := avoid_lower_n hs.cutoff (hs.small.trans (Nat.div_le_self _ _)) h
  have h2 : (1:ℝ) ≤ ((y:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have h3 : 4/(ε*(euler 1)^2) ≤ (n:ℝ)^4 := hn.trans (le_self_pow₀ hn1 (by decide))
  rw [div_le_iff₀ (by positivity)] at h3
  calc
    _ ≤ ε*(1/(n:ℝ)^2)*((euler 1)^2/(4*(n:ℝ)^2)) := by field_simp; linarith
    _ ≤ _ := by gcongr

theorem Scale.raw (hs : Scale n G y Q κ) (ha : a ≠ 0) (hh0 : h ≠ 0)
    (hh : h-C (1-a)*X^n ∈ vectors n)
    (hε : 0 < ε) (hn : 4/(ε*(euler 1)^2) ≤ (n:ℝ))
    (hy : y = ⌊κ*(n:ℝ)⌋₊) (hk : constant G*κ ≤ ε)
    (he : Eligible n G π L f W) (hf : ∀ m, |f m| ≤ 1) (hw : ∀ D, |W D| ≤ 1) :
    |empirical a n y h f W| ≤
      (2*ε) * (𝓺:ℝ)^n * (((y:ℝ)+1)^2/(n:ℝ)^2) * OddGoldbach.avoid y h := by
  have hd := difference hs.small he hf hw ha hh0 hh hs.count
  have ha0 := (avoid_positive y h).le
  have hκ := hs.kpos
  have hc := hs.full ha hh0 (h_natDegree_le hh) (grouped n G y)
      (b := fun _ => coef L W) (c := distribute π f)
      (fun _ _ => ⟨L,coef_ok hw⟩) (fun v _ => distribute_le hf π v)
  have hscale : κ^2 ≤ ((y:ℝ)+1)^2/(n:ℝ)^2 := by
    rw [hy,← div_pow]
    exact pow_le_pow_left₀ hκ.le (kappa_le_y_succ_div hκ hs.npos) 2
  let B := ε * (((y:ℝ)+1)^2/(n:ℝ)^2) * OddGoldbach.avoid y h
  have h1 : |empirical a n y h f W - relaxed a n y G h π L f W| ≤ (𝓺:ℝ)^n*B := by
    refine hd.trans ?_
    rw [mul_comm _ ((𝓺:ℝ)^n),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs.tail.trans (hs.tolerance _ hε hn)) (by positivity)
  have h2 : |relaxed a n y G h π L f W| ≤ (𝓺:ℝ)^n*B := by
    refine hc.trans ?_
    unfold B
    have hp := major_nonneg G
    have hh' : 0 ≤ constant G := by unfold constant; positivity
    refine le_trans (b := ε*(((y:ℝ)+1)^2/(n:ℝ)^2)*((𝓺:ℝ)^n*OddGoldbach.avoid y h))
      (by gcongr) ?_
    exact le_of_eq (by ring)
  have hh' := abs_sub_le (empirical a n y h f W) (relaxed a n y G h π L f W) 0
  rw [sub_zero,sub_zero] at hh'
  exact hh'.trans ((add_le_add h1 h2).trans_eq (by unfold B; ring))

theorem empirical_bound {G : ℕ} (hG : 0 < G) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n : ℕ in atTop, let y := ⌊κ*(n:ℝ)⌋₊
    ∀ {a : 𝓚}, a ≠ 0 → ∀ {h : Poly}, h ≠ 0 → h-C (1-a)*X^n ∈ vectors n →
    ∀ {π : Picker} {L : Poly → Poly} {f : Multiset ℕ → ℝ} {W : Poly → ℝ},
    Eligible n G π L f W → (∀ m, |f m| ≤ 1) → (∀ D, |W D| ≤ 1) →
    |empirical a n y h f W| ≤
      ε * (𝓺:ℝ)^n * (((y:ℝ)+1)^2/(n:ℝ)^2) * OddGoldbach.avoid y h := by
  obtain ⟨k,hk,he⟩ := exists_scale hG
  have hm := major_nonneg G
  have hd : 0 ≤ constant G := by unfold constant; positivity
  refine ⟨min (k/2) ((ε/2)/(constant G+1)),by positivity,fun κ hκ hk' => ?_⟩
  obtain ⟨h1,h2⟩ := le_min_iff.mp hk'
  have h3 : constant G*κ ≤ ε/2 := by
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  filter_upwards [he κ hκ (by linarith),eventually_ge_atTop ⌈4/((ε/2)*(euler 1)^2)⌉₊]
    with n hn hl
  obtain ⟨Q,hs⟩ := hn
  intro y a ha h hh0 hh π L f W hel hf hw
  have ht := hs.raw ha hh0 hh (half_pos hε)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hl)) rfl h3 hel hf hw
  rwa [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] at ht

end DswLeastPrime.Mark
end
end

/-! ## Normalize -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open DswLeastPrime.Mark
variable {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p]

def applyMark (W : Hat.Mark) (n : ℕ) (D : Polynomial F) :=
  W n Polynomial.natDegree (FqtShort.pr D)

theorem coord (hp : 3 ≤ p) {n : ℕ} (hn1 : 1 ≤ n) (f : Multiset ℕ → ℝ)
    (W : Hat.Mark) (hw : Hat.Valid 0 1 W) (s : Fˣ) (h : Polynomial F)
    (hh : good n s h) {κ : ℝ} {y0 : ℕ} (hy_cut : Hat.y κ n = y0) :
    letI := DswLeastPrime.mkOddData3 F p hp
    emp κ n s h f (Z W n) =
      (n:ℝ)^2/(FqtShort.orderF F^n*TubeSieve.sing h) *
      empirical (s:F) n y0 h f (applyMark W n) := by
  let _ := DswLeastPrime.mkOddData3 F p hp
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh.2)
  have hsum_mon :
      emp κ n s h f (Z W n) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then f (TubeSieve.shape X) * Z W n (TubeSieve.shape Y)
          else 0 := by
    dsimp only [Hat.emp]
    rw [show Hat.sing h = TubeSieve.sing h from TubeSieve.series_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ Hat.typ X, Hat.y κ n < j) ∧ (∀ j ∈ Hat.typ Y, Hat.y κ n < j)
      then f (Hat.typ X) * Z W n (Hat.typ Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [Hat.typ, TubeSieve.shape]
    rw [hy_cut]
    exact if_congr Iff.rfl rfl rfl

  rw [hsum_mon,← EightSecondProof.monics_eq_mon hp n,empirical]
  congr 1
  refine sum_congr rfl fun X hX => ?_
  have hXm : X.Monic := (OddGoldbach.mem_monics.mp hX).1
  have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
  have hr := EightSecondProof.dswRough_iff_rough_shape hp (y := y0) (n := n) hXm hGmon.1
  dsimp only [DswLeastPrime.dswG] at hGmon hr ⊢
  have he : (Polynomial.C (s : F)*X+h).Monic ∧ (Polynomial.C (s : F)*X+h).natDegree=n :=
    hGmon
  by_cases hR : DswCartierPellet.dswRough y0 (X * (Polynomial.C (s:F)*X+h))
  · rw [ite_eq_left ⟨he.1,he.2,hr.mp hR⟩]
    have hsq := (squarefree_mul_iff.mp (hr.mp hR).1).2.2
    exact (congrArg (fun r => f (DswLeastPrime.degType X) * r)
      (BoxSingle.sum_eq_Z_real hp hn1 0 1 (@W n) (@hw.1 n) (@hw.2 n) he.1 he.2 hsq)).trans
        (ite_eq_left hR).symm
  · rw [ite_eq_right (fun hc => hR (hr.mpr hc.2.2))]
    exact (ite_eq_right hR).symm

theorem normalize_real {x q s s₁ y n u ε : ℝ}
    (hq : 0 < q) (hs : 0 < s) (hs₁ : 0 < s₁) (hn : 0 < n) (he : 0 < ε)
    (hx : |x| ≤ ε*s₁*q*((y+1)^2/n^2)*u)
    (hu : (y+1)^2*u ≤ s/s₁) :
    |n^2/(q*s)*x| ≤ ε := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ n^2/(q*s))]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  calc
    _ = ε*s₁*((y+1)^2*u)/s := by field_simp
    _ ≤ ε*s₁*(s/s₁)/s := by gcongr
    _ = _ := by field_simp

end DswMarks
end
end

/-! ## Vanish -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinHatSquareTransfer in goldbach-proofs. -/
open scoped Classical
open Finset Filter Hat
noncomputable section
namespace DswMarks


open DswLeastPrime.Mark
variable {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p]

theorem vanish_unit (hp : 3 ≤ p) (h2ne : (2:F) ≠ 0) {G : ℕ} (hG : 0 < G)
    (f : ℕ → Multiset ℕ → ℝ) (W : Hat.Mark) (hw : Hat.Valid 0 1 W)
    (hf : ∀ n, 1 ≤ n → ∀ m, |f n m| ≤ 1)
    (hb : ∀ n, 1 ≤ n → ∀ D : Polynomial F, |applyMark W n D| ≤ 1)
    (hc : letI := DswLeastPrime.mkOddData3 F p hp
          ∀ n, 1 ≤ n → ∃ π L, Eligible n G π L (f n) (applyMark W n)) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (f n) (Z W n)) := by
  let _ := DswLeastPrime.mkOddData3 F p hp
  intro ε hε
  have ho := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  obtain ⟨k,hk,hmain⟩ := empirical_bound hG (mul_pos hε hs1)
  refine ⟨min k (1/10),by positivity,fun κ hκ hle => ?_⟩
  obtain ⟨hκk,hκ10⟩ := le_min_iff.mp hle
  filter_upwards [hmain κ hκ hκk,eventually_ge_atTop 100] with n hn hn100
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_cut : Hat.y κ n = ⌊κ * (n : ℝ)⌋₊ := by
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) - 1 := by nlinarith only [h1, hκ10, hn100']
    have h3 : ⌊κ * (n : ℝ)⌋₊ ≤ n - 1 := by
      have : ⌊κ * (n : ℝ)⌋₊ + 1 ≤ n := by exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (n : ℝ) by linarith only [h2])
      omega
    exact min_eq_left h3

  intro s h hh
  have hv : h-Polynomial.C (1-(s:F))*Polynomial.X^n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh.2)
  obtain ⟨π,L,he⟩ := hc n hn1
  have h0 := hn s.ne_zero hh.1 hv he (hf n hn1) (hb n hn1)
  have hd := EightSecondProof.avoid_le_sing_ratio hp ho hh.1 ⌊κ*(n:ℝ)⌋₊
  rw [coord hp hn1 (f n) W hw s h hh hy_cut]
  exact normalize_real (pow_pos FqtShort.order_pos n) (TubeSieve.sing_pos ho hh.1)
    hs1 hn_pos hε h0 hd

omit [CharP F p] in
theorem emp_div (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g : Multiset ℕ → ℝ) (C : ℝ) :
    emp κ n s h (fun m => f m/C) g = emp κ n s h f g / C := by
  unfold emp
  rw [mul_div_assoc,Finset.sum_div]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  dsimp only
  split
  · ring
  · exact (zero_div _).symm

theorem vanish (hp : 3 ≤ p) (h2ne : (2:F) ≠ 0) {G : ℕ} (hG : 0 < G)
    (f : ℕ → Multiset ℕ → ℝ) (W : Hat.Mark) (hw : Hat.Valid 0 1 W)
    {C : ℝ} (hC : 0 < C) (hf : ∀ n, 1 ≤ n → ∀ m, |f n m| ≤ C)
    (hb : ∀ n, 1 ≤ n → ∀ D : Polynomial F, |applyMark W n D| ≤ 1)
    (hc : letI := DswLeastPrime.mkOddData3 F p hp
          ∀ n, 1 ≤ n → ∃ π L, Eligible n G π L (f n) (applyMark W n)) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (f n) (Z W n)) := by
  let _ := DswLeastPrime.mkOddData3 F p hp
  have h1 (n : ℕ) (hn : 1 ≤ n) (m : Multiset ℕ) : |f n m / C| ≤ 1 := by
    rw [abs_div,abs_of_pos hC]
    exact div_le_one_of_le₀ (hf n hn m) hC.le
  have h2 (n : ℕ) (hn : 1 ≤ n) :
      ∃ π L, Eligible n G π L (fun m => f n m / C) (applyMark W n) := by
    obtain ⟨π,L,he⟩ := hc n hn
    exact ⟨π,L,fun m hm hf => he m hm (fun hz => hf (by dsimp only; rw [hz,zero_div]))⟩
  have hv := van_mul C (vanish_unit hp h2ne hG (fun n m => f n m/C) W hw h1 hb h2)
  simp_rw [emp_div,mul_div_cancel₀ _ hC.ne'] at hv
  exact hv

end DswMarks
end
end
