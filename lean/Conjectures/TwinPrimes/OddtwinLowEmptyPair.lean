import Mathlib
import Conjectures.TwinPrimes.OddtwinLowWeightedParityModel
import Conjectures.Goldbach.DswRoughEmptyMarkTwist
section

open Finset TPLowSq Filter
open scoped Classical
noncomputable section
namespace EmptyPair

def E (n : ℕ) (c : ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(marks m),
    let t := ∑ a ∈ S, (a.1.1 : ℝ) / n
    if t ∈ ({0} : Set ℝ) then
      (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c) * (-1:ℝ)^Sᶜ.card else 0

theorem empty {n : ℕ} (hn : 0 < n) (c : ℝ) (m : Multiset ℕ)
    (hm : ∀ j ∈ m, 0 < j) : E n c m = -c * (-1:ℝ)^m.card := by
  have hc := congrArg Multiset.card (stored m)
  rw [Multiset.card_map] at hc
  change (univ : Finset ↥(marks m)).card = m.card at hc
  unfold E
  rw [Fintype.sum_eq_single (∅ : Finset ↥(marks m))]
  · simp at hc
    simp [hc]
  · intro S hS
    have h : 0 < ∑ a ∈ S, (a.1.1 : ℝ) / n := by
      apply Finset.sum_pos _ (Finset.nonempty_iff_ne_empty.mpr hS)
      intro a _
      obtain ⟨d,hd,ha⟩ := mem_biUnion.mp a.property
      obtain ⟨i,_,hi⟩ := mem_image.mp ha
      have he : d = a.val.1 := congrArg Prod.fst hi
      have hp : 0 < a.val.1 := he ▸ hm d (Multiset.mem_toFinset.mp hd)
      positivity
    simp only [Set.mem_singleton_iff, ite_eq_right h.ne']

def model (n y : ℕ) (c : ℝ) :=
  ∑ a ∈ (univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
    ((n:ℝ) * weight a.parts) * E n c a.parts

theorem model_eq {n : ℕ} (hn : 0 < n) (y : ℕ) (c : ℝ) :
    model n y c = -c * ((n:ℝ) * RoughDecay.S y n) := by
  unfold model RoughDecay.S
  rw [sum_filter, mul_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  unfold RoughDecay.sign
  split
  next h =>
    rw [empty hn c a.parts (fun j hj => Nat.zero_lt_of_lt (h j hj))]
    ring
  next => simp

theorem model_limit (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ δ →
      ∀ᶠ n : ℕ in atTop, |model n (min ⌊κ*n⌋₊ (n-1)) c| ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (c / ε)
  have hf : c ≤ ε * (k.factorial:ℝ) := by
    have h : (k:ℝ) ≤ k.factorial := by exact_mod_cast Nat.self_le_factorial k
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp (hk.trans_le h)).le
  refine ⟨1 / ((k:ℝ)+2), by positivity, ?_⟩
  intro κ hκ hk'
  obtain ⟨A,hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 2] with n hn hn'
  let y := min ⌊κ*n⌋₊ (n-1)
  have hy : 0 < y := by
    have e : 1 ≤ ⌊κ*n⌋₊ := by
      apply Nat.le_floor
      have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hn)
      rw [div_lt_iff₀ hκ] at u
      rw [Nat.cast_one,mul_comm]
      exact u.le
    exact lt_min (by omega) (by omega)
  have e : (y:ℝ) ≤ κ*n := le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  have hkn : (k+2)*y ≤ n := by
    have u := (le_div_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+2)).mp hk'
    have v := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) n)
    have w := mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (k:ℝ)+2)
    exact_mod_cast (show ((k:ℝ)+2)*y ≤ n by linarith)
  rw [Nat.succ_mul] at hkn
  have hs := RoughDecay.signed_decay (k:=k) (n:=n) hy (by omega)
  change |model n y c| ≤ ε
  rw [model_eq (by omega), abs_mul, abs_neg, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_right hf (abs_nonneg _)).trans (by
    rw [mul_assoc, mul_comm (k.factorial:ℝ)]
    exact (mul_le_mul_of_nonneg_left hs he.le).trans_eq (mul_one ε))

end EmptyPair

end

namespace EmptyPair

-- A truncated Euler product at sieve depth y, a tail lower bound,
-- and cancellation with L = 3 suffice to absorb n².
theorem normalized {n y κ qn B c sing trunc euler raw : ℝ}
    (hn : 0 < n) (hk : 0 < κ) (hq : 0 < qn) (hB : 0 < B)
    (ht : 0 < trunc) (he : 0 < euler)
    (hfloor : κ*n ≤ y+1) (hsieve : euler*(y+1) ≤ 1)
    (htail : 5/8*trunc ≤ sing)
    (hraw : |raw| ≤ B * κ^3 * qn * (trunc * euler^2)) :
    |n^2 / (qn*sing) * (c^2 * raw)| ≤ 2*B*c^2*κ := by
  have hs : 0 < sing := lt_of_lt_of_le (by positivity) htail
  have ha : (κ*n*euler)^2 ≤ 1 := by
    have hb : κ*n*euler ≤ 1 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hfloor he.le).trans hsieve
    simpa using pow_le_pow_left₀ (by positivity) hb 2
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ n^2 / (qn*sing)),
    abs_mul, abs_of_nonneg (sq_nonneg c)]
  have hc : trunc * (κ*n*euler)^2 ≤ 2 * sing :=
    (mul_le_of_le_one_right ht.le ha).trans (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ n^2 * (c^2 * (B * κ^3 * qn * (trunc * euler^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hraw (sq_nonneg c)) (sq_nonneg n)
    _ = B*c^2*κ*qn * (trunc * (κ*n*euler)^2) := by ring
    _ ≤ B*c^2*κ*qn * (2 * sing) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end EmptyPair

end
section
open OddCarrier OddGoldbach DswRoughEmpty Polynomial Finset Filter
open scoped Classical Topology
noncomputable section
namespace EmptyPair
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

def series (h : Poly) : ℝ :=
  ∏' π : {P : Poly // P.Monic ∧ Irreducible P},
    if π.val ∣ h then (1 - ((𝓺 : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
    else 1 - ((𝓺 : ℝ) ^ π.val.natDegree - 1)⁻¹ ^ 2

def factor (h P : Poly) : ℝ :=
  if P.Monic ∧ Irreducible P then adjustedWeight h P else 1

theorem series_eq (h : Poly) (hh : h ≠ 0)
    (lim : Tendsto (fun d : ℕ => singular d h) atTop (𝓝 (singularLimit h))) :
    series h = singularLimit h := by
  let f := factor h
  have pos (P : Poly) : 0 < f P := by
    unfold f factor
    split
    next hp => exact adjustedWeight_pos _ (prime_deg_pos hp.1 hp.2)
    next => exact zero_lt_one
  have dec (s t : Finset Poly) (hs : primeSet h.natDegree ⊆ s) (ht : s ⊆ t) :
      (∏ P ∈ t, f P) ≤ ∏ P ∈ s, f P := by
    have hb : (∏ P ∈ t \ s, f P) ≤ 1 := by
      refine prod_le_one₀ (fun P _ => (pos P).le) ?_
      intro P hP
      unfold f factor
      split
      next hp =>
        have nd : ¬P ∣ h := fun hd => (mem_sdiff.mp hP).2
          (hs (mem_primeSet.mpr ⟨hp.1,hp.2,natDegree_le_of_dvd hd hh⟩))
        rw [adjustedWeight_eq h P (prime_deg_pos hp.1 hp.2), ite_eq_right nd]
        exact sub_le_self _ (by positivity)
      next => exact le_rfl
    exact (prod_sdiff (f := f) ht).symm.le.trans
      (mul_le_of_le_one_left (prod_nonneg fun P _ => (pos P).le) hb)
  have prodEq (d : ℕ) : (∏ P ∈ polyBox d, f P) = singular d h := by
    unfold singular primeSet
    rw [prod_filter]
    rfl
  have hp : HasProd f (singularLimit h) := by
    change Tendsto (fun s : Finset Poly => ∏ P ∈ s, f P) atTop (𝓝 (singularLimit h))
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      filter_upwards [eventually_ge_atTop (primeSet h.natDegree)] with s hs
      apply lt_of_lt_of_le hb
      apply le_of_tendsto lim
      filter_upwards [eventually_ge_atTop (s.sup natDegree)] with d hd
      rw [← prodEq]
      exact dec s _ hs fun P hP => mem_polyBox.mpr ((le_sup hP).trans hd)
    · intro b hb
      obtain ⟨d,hd,hd'⟩ := ((eventually_ge_atTop h.natDegree).and
        (lim.eventually (gt_mem_nhds hb))).exists
      filter_upwards [eventually_ge_atTop (polyBox d)] with s hs
      apply lt_of_le_of_lt _ hd'
      rw [← prodEq]
      exact dec _ s (fun P hP => mem_polyBox.mpr ((mem_primeSet.mp hP).2.2.trans hd)) hs
  rw [← hp.tprod_eq]
  have hu : Function.mulSupport f ⊆ {P : Poly | P.Monic ∧ Irreducible P} := by
    intro P hP
    by_contra h'
    exact hP (ite_eq_right (show ¬(P.Monic ∧ Irreducible P) from h'))
  rw [← tprod_subtype_eq_of_mulSupport_subset hu]
  apply tprod_congr
  intro P
  change _ = factor h P.val
  have hd := prime_deg_pos P.property.1 P.property.2
  rw [factor, ite_eq_left P.property, adjustedWeight_eq h _ hd]
  have hq := prime_norm hd
  generalize (𝓺:ℝ)^P.val.natDegree = r at *
  split
  · have hr : 0 < r := by linarith
    have hr' : 0 < r-1 := by linarith
    rw [show 1-r⁻¹ = (r-1)/r by rw [sub_div,div_self hr.ne',one_div], inv_div]
    field_simp
    ring
  · simp only [one_div,inv_pow]

def typ (P : Poly) := (UniqueFactorizationMonoid.normalizedFactors P).map natDegree

theorem clean {A : Poly} (hA : A ≠ 0) (y : ℕ) :
    (∀ j ∈ typ A, y < j) ↔ OddGoldbach.rough y A := by
  constructor
  · intro h P hp hd
    obtain ⟨hm,hi,he⟩ := mem_primeSet.mp hp
    exact (h _ (Multiset.mem_map.mpr
      ⟨P,(Polynomial.mem_normalizedFactors_iff hA).mpr ⟨hi, hm, hd⟩,rfl⟩)).not_ge he
  · intro h j hj
    obtain ⟨P,hp,rfl⟩ := Multiset.mem_map.mp hj
    obtain ⟨hi,hm,hd⟩ := (Polynomial.mem_normalizedFactors_iff hA).mp hp
    exact lt_of_not_ge fun he => h P (mem_primeSet.mpr ⟨hm,hi,he⟩) hd

theorem clean_pair {A B : Poly} (ha : A ≠ 0) (hb : B ≠ 0) (y : ℕ) :
    (Squarefree (A*B) ∧ (∀ j ∈ typ A, y < j) ∧ (∀ j ∈ typ B, y < j)) ↔
      dswRough y (A*B) := by
  rw [clean ha, clean hb, dswRough_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨h₁,h₂⟩ P hp hd
    exact (((mem_primeSet.mp hp).2.1.prime).dvd_or_dvd hd).elim (h₁ P hp) (h₂ P hp)
  · exact fun h => ⟨fun P hp hd => h P hp (dvd_mul_of_dvd_left hd _),
      fun P hp hd => h P hp (dvd_mul_of_dvd_right hd _)⟩

def vec (n : ℕ) (x : Fin n → 𝓚) : Poly :=
  ∑ i : Fin n, C (x i) * X ^ i.val

theorem vec_inj (n : ℕ) : Function.Injective (vec (baseChar:=baseChar) n) := by
  have hc (x : Fin n → 𝓚) (i : Fin n) : (vec n x).coeff i.val = x i := by
    rw [vec, finsetSum_coeff, sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [hne]
    · simp
  intro x z hx
  funext i
  exact (hc x i).symm.trans ((congrArg (fun p : Poly => p.coeff i.val) hx).trans (hc z i))

def raw (n y : ℕ) (a : 𝓚) (h : Poly) : ℝ :=
  ∑ x ∈ dswV n,
    let A := X ^ n + x
    let B := C a * A + h
    if dswRough y (A*B) then
      (-1:ℝ)^(typ A).card * (-1:ℝ)^(typ B).card else 0

theorem raw_complex (n y : ℕ) (a : 𝓚) (h : Poly) :
    (raw n y a h : ℂ) =
      ∑ x ∈ dswV n,
        let A := X ^ n + x
        let B := C a * A + h
        if dswRough y (A*B) then dswMu A * dswMu B * 1 else 0 := by
  rw [raw,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  simp only [typ, Multiset.card_map, dswMu, mul_one]
  split <;> push_cast <;> rfl

def empirical (n y : ℕ) (c : ℝ) (a : 𝓚) (h : Poly) : ℝ :=
  (n:ℝ)^2 / ((𝓺:ℝ)^n * series h) * ∑ x : Fin n → 𝓚,
    let A := X^n + vec n x
    let B := C a * A + h
    if B.Monic ∧ B.natDegree=n ∧ Squarefree (A*B) ∧
        (∀ j ∈ typ A, y < j) ∧ (∀ j ∈ typ B, y < j)
    then E n c (typ A) * E n c (typ B) else 0

theorem empirical_eq {n : ℕ} (hn : 0 < n) (y : ℕ) (c : ℝ) (a : 𝓚)
    (h : Poly) (hdeg : h - C (1-a) * X^n ∈ vectors n) :
    empirical n y c a h = (n:ℝ)^2 / ((𝓺:ℝ)^n * series h) * (c^2 * raw n y a h) := by
  unfold empirical raw
  congr 1
  change _ = c^2 * ∑ x ∈ univ.image (vec n), _
  rw [sum_image (vec_inj n).injOn, mul_sum]
  apply sum_congr rfl
  intro x _
  let A := X^n + vec n x
  let B := C a * A + h
  have hv : vec n x ∈ vectors n := by
    rw [← dswV_eq_vectors]
    exact mem_image_of_mem (vec n) (mem_univ x)
  have ha : monicAt n A := monicAt_add (monicAt_x n) (mem_vectors.mp hv)
  have hb : monicAt n B := affine_monicAt ha hdeg
  dsimp only
  have iffR : (B.Monic ∧ B.natDegree = n ∧ Squarefree (A*B) ∧
      (∀ j ∈ typ A, y < j) ∧ (∀ j ∈ typ B, y < j)) ↔ dswRough y (A*B) :=
    ⟨fun t => (clean_pair ha.1.ne_zero hb.1.ne_zero y).mp t.2.2,
     fun t => ⟨hb.1, hb.2, (clean_pair ha.1.ne_zero hb.1.ne_zero y).mpr t⟩⟩
  by_cases hr : dswRough y (A*B)
  · have hclean := (clean_pair ha.1.ne_zero hb.1.ne_zero y).mpr hr
    rw [ite_eq_left (iffR.mpr hr),ite_eq_left hr,
        empty hn c (typ A) (fun j hj => Nat.zero_lt_of_lt (hclean.2.1 j hj)),
        empty hn c (typ B) (fun j hj => Nat.zero_lt_of_lt (hclean.2.2 j hj))]
    ring
  · rw [ite_eq_right (mt iffR.mp hr),ite_eq_right hr,mul_zero]

end EmptyPair
end

noncomputable section
namespace EmptyPair
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

theorem joint (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        let y := min ⌊κ*n⌋₊ (n-1)
        let r := empirical n y c (s:𝓚) h - model n y c * model n y c
        |(r+r)/2| ≤ ε := by
  obtain ⟨B,hB,k,hk,H⟩ := global_twisted_box_kappa (baseChar:=baseChar) 3 (by decide)
  obtain ⟨δ,hδ,M⟩ := model_limit c (Real.sqrt (ε/2)) hc (by positivity)
  refine ⟨min (min δ (k/2)) (min (1/2) ((ε/2)/(2*B*c^2))), by positivity, ?_⟩
  intro κ hκ hκ'
  obtain ⟨⟨hm, hk'⟩,hl,hbound⟩ := (show (κ ≤ δ ∧ κ ≤ k/2) ∧ κ ≤ 1/2 ∧ κ ≤ (ε/2)/(2*B*c^2)
    from by simpa only [le_min_iff] using hκ')
  obtain ⟨N, hN⟩ := H κ hκ (by linarith)
  obtain ⟨A,hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop A, M κ hκ hm] with n hn hna hm'
  intro s h hgood
  obtain ⟨hh,ht⟩ := hgood
  have hd : h - C (1-(s:𝓚))*X^n ∈ vectors n :=
    mem_vectors.mpr (mem_degreeLT.mp ht)
  let y := ⌊κ*(n:ℝ)⌋₊
  have hy : 1 ≤ y := by
    apply Nat.le_floor
    have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hna)
    rw [div_lt_iff₀ hκ] at u
    rw [Nat.cast_one,mul_comm]
    exact u.le
  have hsmall : 2*y ≤ n := by
    have hv : (y:ℝ) ≤ κ*n := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) n)
    exact_mod_cast (show (2:ℝ)*y ≤ n by linarith)
  have hz : min ⌊κ*n⌋₊ (n-1) = y := min_eq_left (show y ≤ n-1 by omega)
  have hs := hN n hn (s:𝓚) s.ne_zero h hh hd (fun _ => (1:ℂ))
    ⟨fun _ _ => norm_one, fun _ _ _ _ => (one_mul _).symm⟩
  rw [← raw_complex,Complex.norm_real,Real.norm_eq_abs,dswDensity_eq_avoid,avoid_eq] at hs
  have htail : 5/8 * singular y h ≤ series h := by
    rw [series_eq h hh (singular_tendsto hh)]
    exact above_cutoff hh hy
  have he1 : |empirical n y c (s:𝓚) h| ≤ ε/2 := by
    rw [empirical_eq (by omega) y c _ _ hd]
    have hqn : 0 < (𝓺:ℝ)^n := pow_pos order_pos_real _
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine (normalized hn' hκ hqn hB (singular_pos y h) (euler_pos y)
      (Nat.lt_floor_add_one _).le (euler_upper y) htail hs).trans ?_
    rw [mul_comm _ κ]
    exact (le_div_iff₀ (by positivity : 0 < 2*B*c^2)).mp hbound
  rw [hz] at hm'
  have he2 : |model n y c * model n y c| ≤ ε/2 := by
    rw [abs_mul, ← sq]
    exact (pow_le_pow_left₀ (abs_nonneg _) hm' 2).trans_eq (Real.sq_sqrt (by positivity))
  dsimp only
  rw [hz,add_self_div_two]
  exact (abs_sub _ _).trans (by linarith)

end EmptyPair
end

end


theorem Conjectures.TwinPrimes.OddtwinLowEmptyPair : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
    vanish (fun κ n s h => D κ n s h (E0 n) (E0 n))) := by
  classical
  intro F _ _ h2 c hc q sing enc good labels wt Z Zc y typ emp vanish model dir D E0 ε he
  have hp : 3 ≤ ringChar F := by
    have h := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have he := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at he
      simpa using he
    omega
  let _ : OddCarrier.Data (ringChar F) := DswRoughEmpty.mkOddData3 F _ hp
  exact EmptyPair.joint (baseChar := ringChar F) c ε hc he

