import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor029
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor006
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor034
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor035

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.GoodBandSelectionGeometry =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionGeometry with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real Filter
noncomputable section

private theorem tuple_primes_lower (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {d : ℕ} (hd : d ∈ G.D) {p : ℕ} (hp : p ∈ d.primeFactors) :
    exp (G.L^(199/200:ℝ)) ≤ p := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  change p ∈ (G.tupleProduct x).primeFactors at hp
  rw [G.tuple_primeFactors ha] at hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨_,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  exact (le_log_iff_exp_le (by exact_mod_cast (G.tuple_entry_prime ha x i).pos)).mp
    (hY _ _ (x i).2).2.2.1

theorem partial_divisor_geometry (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hL : 1 < G.L) {d z : ℕ} (hd : d ∈ G.D) (hz : z ∣ d) (hz1 : 1 < z) :
    exp (G.L^(199/200:ℝ)) ≤ z ∧ (z:ℝ) ≤ exp (2*G.L) ∧
      ∀ p ∈ primesTo (exp (G.L^(99/100:ℝ))), ¬p ∣ z := by
  obtain ⟨x,_,hxd⟩ := mem_image.mp hd
  change G.tupleProduct x = d at hxd
  have hdpos : 0 < d := hxd ▸ prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hmin (p : ℕ) (hpp : p.Prime) (hpz : p ∣ z) :=
    G.tuple_primes_lower ha hd (hpp.mem_primeFactors (hpz.trans hz) hdpos.ne')
  obtain ⟨p,hpp,hpz⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
  have hupper := (log_le_iff_le_exp (by exact_mod_cast hdpos)).mp (hxd ▸ (G.tuple_log_bound ha x).le)
  refine ⟨(hmin p hpp hpz).trans (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < z) hpz),
    (by exact_mod_cast Nat.le_of_dvd hdpos hz : (z:ℝ) ≤ d).trans hupper,?_⟩
  intro p hp hpz
  obtain ⟨hpp,hpx⟩ := mem_primesTo.mp hp
  exact (not_le_of_gt (exp_lt_exp.mpr (rpow_lt_rpow_of_exponent_lt hL
    (by norm_num : (99/100:ℝ) < 199/200)))) ((hmin p hpp hpz).trans hpx)

set_option maxRecDepth 2048 in
theorem partial_divisor_support :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.Admissible A → 1 ≤ G.W →
      ∀ (j : ℕ) (e : ℕ × ℕ), e ∈ G.binPairs j → ∀ z : ℕ, z ∣ e.1 →
      let r := e.2 * (e.1 / z)
      (∀ p ∈ r.primeFactors, L^(100:ℕ) < (p:ℝ)) ∧
        (r.primeFactors.card:ℝ) ≤ 101*log L := by
  have ht := (isLittleO_log_rpow_atTop (r:=199/200) (by norm_num)).bound
    (show (0:ℝ)<1/200 by norm_num)
  filter_upwards [ht,eventually_gt_atTop (1:ℝ)] with L ht hL G A hGL ha hW j e he z hz r
  obtain ⟨hep,hdeg,_,_⟩ := mem_filter.mp he
  obtain ⟨hd,hq⟩ := mem_product.mp hep
  obtain ⟨x,_,hxd⟩ := mem_image.mp hd
  change G.tupleProduct x = e.1 at hxd
  have hdpos : 0 < e.1 := hxd ▸ prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hdz := Nat.div_dvd_of_dvd hz
  obtain ⟨s,hs,hsq⟩ := mem_image.mp hq
  have hsqfac : e.2.primeFactors = s := hsq ▸ G.q_paddingFactors ha (mem_powerset.mp hs)
  have hsplit : r.primeFactors ⊆ e.2.primeFactors ∪ e.1.primeFactors := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    rcases hp'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
    · have hqpos : 0 < e.2 := hsq ▸ prod_pos fun p hp => (G.q_prime ha ((mem_powerset.mp hs) hp)).1.pos
      exact mem_union_left _ (hp'.mem_primeFactors h hqpos.ne')
    · exact mem_union_right _ (hp'.mem_primeFactors (h.trans hdz) hdpos.ne')
  have hj : (G.J:ℝ) ≤ log L := by
    have hb := ha.2.2.2.2.2.2.2.2.2.2.1
    rw [hGL] at hb
    exact hb.trans (div_le_self (log_nonneg hL.le) (by linarith only [hW]))
  have hsize : e.1.primeFactors.card ≤ G.J := by
    rw [← hxd,G.tuple_primeFactors ha]
    simpa using card_image_le (f:=fun i => (x i:ℕ)) (s:=univ)
  refine ⟨?_,?_⟩
  · intro p hp
    rcases mem_union.mp (hsplit hp) with h | h
    · rw [hsqfac] at h
      have hpQ := (mem_powerset.mp hs) h
      rw [ha.2.2.2.2.2.2.1,hGL] at hpQ
      exact (mem_filter.mp hpQ).2.1
    · have hlower := G.tuple_primes_lower ha hd h
      rw [hGL] at hlower
      have hLp := zero_lt_one.trans hL
      have hv := rpow_pos_of_pos hLp (199/200:ℝ)
      simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL.le),abs_of_pos hv] at ht
      refine (lt_of_lt_of_le ?_ hlower)
      rw [← log_lt_iff_lt_exp (pow_pos hLp _),log_pow]
      norm_num
      linarith only [ht,hv]
  · have hc := (card_le_card hsplit).trans (card_union_le ..)
    have ht : (r.primeFactors.card:ℝ) ≤ e.2.primeFactors.card+e.1.primeFactors.card := by exact_mod_cast hc
    rw [hGL] at hdeg
    linarith only [ht,hj,hdeg, (Nat.cast_le.mpr hsize : (e.1.primeFactors.card:ℝ) ≤ G.J)]

end
end AllScalesEPSElliott.Stage2Graph.Data

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.MovingCenteringTerms =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringTerms with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

def signedPhase (f g : ℕ → ℂ) (z : ℕ) := (-1:ℂ)^z.primeFactors.card * extractionPhase f g z

def scalarPrefix (G : Stage2Graph.Data) (f g : ℕ → ℂ) (Y z : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 Y, if (v:ZMod G.l)=(G.b:ZMod G.l)*z then f v*g (v+G.h*z) else 0

def rawTerm (G : Stage2Graph.Data) (f g : ℕ → ℂ) (j q t z : ℕ) : ℂ :=
  (G.T j:ℂ)⁻¹ * (u q:ℂ) * (-1:ℂ)^z.primeFactors.card * (z:ℂ)⁻¹ *
    extractionPhase f g ((t*z)*q) * G.dilationSum f g ⌊G.T j⌋₊ (q*t) z

def mainTerm (G : Stage2Graph.Data) (f g : ℕ → ℂ) (j q t z : ℕ) : ℂ :=
  (G.T j:ℂ)⁻¹ * (u q:ℂ) * (‖f (q*t)*g (q*t)‖:ℂ) * (signedPhase f g z/z) *
    G.scalarPrefix f g (⌊G.T j⌋₊/(q*t)) z

def graphPhase (f g : ℕ → ℂ) (d q : ℕ) := extractionPhase f g (d*q)

theorem binCorrelation_raw_terms (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (j : ℕ) :
    G.binCorrelation j (graphPhase f g) f g false =
      ∑ e ∈ G.binPairs j, ∑ t ∈ e.1.divisors, G.rawTerm f g j e.2 t (e.1/t) := by
  simp only [binCorrelation,Bool.false_eq_true,false_and,↓reduceIte]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  rintro ⟨d,q⟩ he
  rw [G.centered_term_expansion ha he]
  simp only [mul_sum]
  apply sum_congr rfl
  intro t ht
  have hdt := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ht)
  dsimp only [rawTerm,graphPhase]
  rw [hdt]
  ring

private def atPos (f : ℕ → ℂ) (n : ℕ) : ℂ := if n=0 then 0 else f n

private theorem atPos_mult (f : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) :
    (∀ n, ‖atPos f n‖ ≤ 1) ∧
    ∀ a b : ℕ, a.Coprime b → atPos f (a*b)=atPos f a*atPos f b := by
  constructor
  · intro n
    by_cases hn : n=0 <;> simp [atPos,hn,hf.2.1,Nat.pos_of_ne_zero]
  · intro a b h
    by_cases ha : a=0
    · simp [atPos,ha]
    by_cases hb : b=0
    · simp [atPos,hb]
    simp [atPos,ha,hb,hf.2.2 _ _ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) h]

private theorem gated_defect (G : Stage2Graph.Data) (f g : ℕ → ℂ)
    (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g) (N r z : ℕ)
    (hr : 0 < r) (hY : 0 < N/r) {U : ℝ} (hU : 0 < U) (hYU : U ≤ (↑(N/r):ℝ))
    (hpU : ∀ p ∈ r.primeFactors, U ≤ p) :
    ‖G.dilationSum f g N r z - (f r*g r)*G.scalarPrefix f g (N/r) z‖ ≤
      (N/r:ℕ) * (8*r.primeFactors.card/U) := by
  let Y := N/r
  let w := G.h*z
  let defect (v : ℕ) := f (r*v)*g (r*(v+w)) - (f r*g r)*(f v*g (v+w))
  have he := nonCoprimeDefect_absolute (atPos f) (atPos g) w hr.ne' hY
    (atPos_mult f hf).1 (atPos_mult g hg).1 (atPos_mult f hf).2 (atPos_mult g hg).2
  have hz (i : ℕ) : i+1+w ≠ 0 := by omega
  simp only [atPos,hr.ne',Nat.add_one_ne_zero,mul_eq_zero,
    or_self,↓reduceIte,hz] at he
  change (∑ i ∈ range Y, ‖defect (i+1)‖)/(Y:ℝ) ≤ _ at he
  rw [div_le_iff₀ (by exact_mod_cast hY : 0 < (Y:ℝ))] at he
  have hsum : (∑ v ∈ Icc 1 Y, ‖defect v‖) = ∑ i ∈ range Y, ‖defect (i+1)‖ := by
    rw [← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [add_comm]
  have hdiff : ‖G.dilationSum f g N r z - (f r*g r)*G.scalarPrefix f g Y z‖ ≤
      ∑ v ∈ Icc 1 Y, ‖defect v‖ := by
    rw [dilationSum,scalarPrefix,mul_sum,← sum_sub_distrib]
    refine (norm_sum_le ..).trans (sum_le_sum ?_)
    intro v _
    by_cases hv : (v:ZMod G.l) = (G.b:ZMod G.l)*z <;> simp [hv,defect,w]
  have hby : (∑ p ∈ r.primeFactors, (1/(p:ℝ)+1/(Y:ℝ))) ≤ r.primeFactors.card*(1/U+1/U) := by
    calc
      _ ≤ ∑ _p ∈ r.primeFactors, (1/U+1/U) := sum_le_sum fun p hp =>
        (add_le_add) (one_div_le_one_div_of_le hU (hpU p hp)) (one_div_le_one_div_of_le hU hYU)
      _ = _ := by simp [mul_add]
  rw [hsum] at hdiff
  apply (hdiff.trans he).trans
  calc
    _ ≤ (4*(r.primeFactors.card*(1/U+1/U)))*(Y:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hby (by norm_num)) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem extraction_error_term (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q t z : ℕ} (he : (d,q) ∈ G.binPairs j) (htz : t*z=d)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    {U E : ℝ} (hU : 0 < U) (hY : U ≤ (↑(⌊G.T j⌋₊/(q*t)):ℝ))
    (hp : ∀ p ∈ (q*t).primeFactors, U ≤ p) (hcard : 8*((q*t).primeFactors.card:ℝ)/U ≤ E) :
    ‖G.rawTerm f g j q t z - G.mainTerm f g j q t z‖ ≤ u q/((d*q:ℕ):ℝ)*E := by
  obtain ⟨hd,hq,hqd,_⟩ := G.binPair_factors ha he
  have ht : t ≠ 0 := fun h => hd.ne_zero (by simpa [h] using htz.symm)
  have hz : z ≠ 0 := fun h => hd.ne_zero (by simpa [h] using htz.symm)
  have hr : 0 < q*t := Nat.mul_pos hq (Nat.pos_of_ne_zero ht)
  have hc : (q*t).Coprime z := Nat.coprime_mul_iff_left.mpr
    ⟨hqd.of_dvd_right (htz ▸ dvd_mul_left ..), Nat.coprime_of_squarefree_mul (htz ▸ hd)⟩
  let Y := ⌊G.T j⌋₊/(q*t)
  have hy : 0 < Y := by exact_mod_cast hU.trans_le hY
  have hden : 0 < G.T j := mul_pos ((exp_pos _).trans_le ha.2.1) (exp_pos _)
  let c := (G.T j:ℂ)⁻¹*(u q:ℂ)*(-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹*
    extractionPhase f g ((q*t)*z)
  have hid : G.rawTerm f g j q t z - G.mainTerm f g j q t z =
      c*(G.dilationSum f g ⌊G.T j⌋₊ (q*t) z - (f (q*t)*g (q*t))*G.scalarPrefix f g Y z) := by
    unfold rawTerm mainTerm c signedPhase
    rw [show (t*z)*q=(q*t)*z by ring, mul_sub]
    congr 1
    rw [show _ * (_ * _) = (G.T j:ℂ)⁻¹*(u q:ℂ)*(-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹*
      (extractionPhase f g ((q*t)*z)*(f (q*t)*g (q*t)))*G.scalarPrefix f g Y z by ring,
      extractionPhase_split f g hf hg hr (Nat.pos_of_ne_zero hz) hc]
    ring
  have hu : 0 ≤ u q := by unfold u; positivity
  have hcn : ‖c‖ ≤ (G.T j)⁻¹*u q*(z:ℝ)⁻¹ := by
    simp only [c,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,norm_inv,
      Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden,abs_of_nonneg hu]
    exact mul_le_of_le_one_right (by positivity) (by rw [extractionPhase,norm_star]; apply norm_sgn0_le_one)
  have hfloor : (Y:ℝ) ≤ G.T j / (q*t:ℕ) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hden.le) (Nat.cast_nonneg _))
  have hE : 0 ≤ E := le_trans (by positivity) hcard
  rw [hid,norm_mul]
  calc
    _ ≤ ((G.T j)⁻¹*u q*(z:ℝ)⁻¹) * ((Y:ℝ)*E) :=
      mul_le_mul hcn ((gated_defect G f g hf hg _ _ _ hr hy hU hY hp).trans
        (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _))) (norm_nonneg _) (by positivity)
    _ ≤ ((G.T j)⁻¹*u q*(z:ℝ)⁻¹) * ((G.T j / (q*t:ℕ))*E) := by gcongr
    _ = _ := by rw [← htz]; push_cast; field_simp

end
end AllScalesEPSElliott.Stage2Graph.Data
