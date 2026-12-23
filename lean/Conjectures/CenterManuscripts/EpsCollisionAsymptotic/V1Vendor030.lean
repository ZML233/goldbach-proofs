import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor028
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor029

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.MovingCenteringExpansion =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringExpansion with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset DirectedSpectral ComplexConjugate
open scoped Classical
noncomputable section

def extractionPhase (f g : ℕ → ℂ) (r : ℕ) := star (sgn0 (f r*g r))

theorem extractionPhase_split (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
    (hg : IsOneBoundedMultiplicative g) {r z : ℕ} (hr : 0 < r) (hz : 0 < z) (hc : r.Coprime z) :
    extractionPhase f g (r*z)*(f r*g r) = (‖f r*g r‖:ℂ) * extractionPhase f g z := by
  unfold extractionPhase
  rw [hf.2.2 _ _ hr hz hc,hg.2.2 _ _ hr hz hc,
    show f r*f z*(g r*g z) = (f r*g r)*(f z*g z) by ring,sgn0_mul,star_mul',
    ← star_sgn0_mul_self (f r*g r)]
  ring

theorem congruent_iff (G : Stage2Graph.Data) (n d q : ℕ) :
    G.congruent n d q ↔ (n:ZMod G.l) = (G.b:ZMod G.l)*((q*d:ℕ):ZMod G.l) := by
  rw [congruent,← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [mul_assoc]

def dilationSum (G : Stage2Graph.Data) (f g : ℕ → ℂ) (N r z : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 (N/r), if (v:ZMod G.l) = (G.b:ZMod G.l)*z then
    f (r*v)*g (r*(v+G.h*z)) else 0

theorem binPair_factors (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) :
    Squarefree d ∧ 0 < q ∧ q.Coprime d ∧ (q*d).Coprime G.l := by
  obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp he).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
  change _ ∧ _ ∧ (paddingProduct s).Coprime (G.tupleProduct x) ∧ _
  have hsQ := mem_powerset.mp hs
  have hterm (p : ℕ) (hp : p ∈ G.Q ∪ G.P) : p.Coprime G.l :=
    (ha.2.2.2.2.2.2.2.1 _ hp).of_dvd_right (dvd_mul_right ..)
  have eqprod : (∏ p ∈ (G.tupleProduct x).primeFactors, p) = G.tupleProduct x := by
    rw [G.tuple_primeFactors ha x,prod_image (G.tuple_entry_injective ha x).injOn]
    rfl
  have hsqd := Nat.squarefree_prod_primeFactors (G.tupleProduct x)
  rw [eqprod] at hsqd
  refine ⟨hsqd,prod_pos fun p hp => (G.q_prime ha (hsQ hp)).1.pos,
    (G.tuple_padding_coprime ha x hsQ).symm,Nat.coprime_mul_iff_left.mpr ⟨?_,?_⟩⟩
  · exact Nat.coprime_prod_left_iff.mpr fun p hp => hterm p (mem_union_left _ (hsQ hp))
  · apply Nat.coprime_fintype_prod_left_iff.mpr
    intro i
    exact hterm _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,(x i).2⟩))

private theorem split_prime_subsets {d : ℕ} (hd : Squarefree d) (F : ℕ → ℕ → ℂ) :
    (∑ t ∈ d.primeFactors.powerset, F (∏ p ∈ d.primeFactors \ t,p) (∏ p ∈ t,p)) =
    ∑ d' ∈ d.divisors, F d' (d/d') := by
  rw [← Nat.sum_divisorsAntidiagonal, Nat.sum_divisorsAntidiagonal']
  apply sum_bij (fun t _ => ∏ p ∈ t,p)
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨?_,hd.ne_zero⟩
    have hdvd := Finset.prod_dvd_prod_of_subset t d.primeFactors (fun p : ℕ => p) (mem_powerset.mp ht)
    rwa [Nat.prod_primeFactors_of_squarefree hd] at hdvd
  · intro t ht s hs e
    simpa only [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) hp)),
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp hs) hp))]
        using congrArg Nat.primeFactors e
  · intro n hn
    have hn' := Nat.dvd_of_mem_divisors hn
    exact ⟨n.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono hn' hd.ne_zero),
      Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd hn')⟩
  · intro t ht
    rw [Nat.prod_primeFactors_sdiff_of_squarefree hd (mem_powerset.mp ht)]

theorem centered_term_expansion (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) (N : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N,G.summand a f g n d q) =
      (u q:ℂ)*a d q * ∑ d' ∈ d.divisors, let z := d/d'
        (-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹ * G.dilationSum f g N (q*d') z := by
  obtain ⟨hd,hq,hc,hl⟩ := G.binPair_factors ha he
  let : NeZero G.l := ⟨Nat.ne_of_gt ha.2.2.2.2.1⟩
  let P := d.primeFactors
  have hp (p : ℕ) (hh : p ∈ P) := Nat.prime_of_mem_primeFactors hh
  have hprod : (∏ p ∈ P,p) = d := Nat.prod_primeFactors_of_squarefree hd
  have hraw := HighFrequency.raw_centered_prefix q N P (G.b:ZMod G.l) hq hp
    (hprod.symm ▸ hc) (hprod.symm ▸ hl) (fun n => f n*g (G.arrival n d q)) (fun _ => 1)
  dsimp only at hraw
  rw [hprod] at hraw
  simp only [map_one,mul_one] at hraw
  let F (d' z : ℕ) := (-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹ * G.dilationSum f g N (q*d') z
  change _ = (u q:ℂ)*a d q * ∑ d' ∈ d.divisors, F d' (d/d')
  rw [← split_prime_subsets hd F]
  trans (u q:ℂ)*a d q * ∑ n ∈ Icc 1 N,
    (∏ p ∈ P, ((if p∣n then (1:ℂ) else 0)-(p:ℂ)⁻¹)) *
      (if q∣n ∧ (n:ZMod G.l)=(G.b:ZMod G.l)*((q*d:ℕ):ZMod G.l)
        then f n*g (G.arrival n d q) else 0)
  · rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [summand,G.congruent_iff]
    split
    · simp only [Complex.ofReal_mul,centered,Complex.ofReal_prod,Complex.ofReal_sub,
        Complex.ofReal_inv,Complex.ofReal_natCast,incidence,Int.natCast_dvd_natCast,apply_ite,
        Complex.ofReal_one,Complex.ofReal_zero,P]
      ring
    · simp
  · rw [hraw]
    congr 1
    apply sum_congr rfl
    intro t ht
    let d' := ∏ p ∈ P \ t,p
    let z := ∏ p ∈ t,p
    have hpz : z.primeFactors = t := Nat.primeFactors_prod fun p hp' => hp _ ((mem_powerset.mp ht) hp')
    have hd'z : d'*z=d := (prod_sdiff (mem_powerset.mp ht)).trans hprod
    change (-1:ℂ)^t.card*(z:ℂ)⁻¹ * _ = F d' z
    dsimp only [F, dilationSum]
    rw [hpz]
    congr 1
    apply sum_congr rfl
    intro v _
    split <;> rename_i hv
    · change f ((q*d')*v)*g (G.arrival ((q*d')*v) d q) = f ((q*d')*v)*g ((q*d')*(v+G.h*z))
      rw [arrival,← hd'z]
      ring_nf
    · rfl

end
end AllScalesEPSElliott.Stage2Graph.Data

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.MovingCenteringGeometry =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringGeometry with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real
noncomputable section

variable (G : Stage2Graph.Data)

theorem quotient_prefix_floor (t : ℝ) {r : ℕ} (hr : 0 < r) (ht : 0 ≤ t) :
    ⌊t⌋₊/r = ⌊t/r⌋₊ := by
  apply Nat.le_antisymm
  · apply (Nat.le_floor (by
      apply (le_div_iff₀ (by exact_mod_cast hr)).mpr
      calc
        (↑(⌊t⌋₊/r):ℝ)*r ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊t⌋₊ r
        _ ≤ _ := Nat.floor_le ht))
  · apply (Nat.le_div_iff_mul_le hr).mpr
    apply Nat.le_floor
    have h := (le_div_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))).mp
      (Nat.floor_le (div_nonneg ht (Nat.cast_nonneg r)))
    exact_mod_cast h

theorem binPair_scale {A : ℝ} (ha : G.Admissible A) {j d q : ℕ}
    (he : (d,q) ∈ G.binPairs j) :
    G.X * exp (-G.η) < G.T j / (d*q:ℕ) ∧ G.T j / (d*q:ℕ) ≤ G.X := by
  obtain ⟨hd,hq,_,_⟩ := G.binPair_factors ha he
  have hx : 0 < G.X := (exp_pos _).trans_le ha.2.1
  have hp : 0 < ((d*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hd.ne_zero) hq
  obtain ⟨hlo,hhi⟩ := (mem_filter.mp he).2.2
  have hupper := (le_log_iff_exp_le hp).mp hlo
  have hlower := (log_lt_iff_lt_exp hp).mp hhi
  rw [Nat.cast_add_one,add_mul,one_mul,exp_add] at hlower
  constructor
  · rw [lt_div_iff₀ hp,T,mul_assoc,mul_lt_mul_iff_right₀ hx,exp_neg,inv_mul_eq_div,
      div_lt_iff₀ (exp_pos _)]
    exact hlower
  · rw [div_le_iff₀ hp,T]
    exact mul_le_mul_of_nonneg_left hupper hx.le

theorem splitPrefix_scale {A : ℝ} (ha : G.Admissible A) {j d q d' z : ℕ}
    (he : (d,q) ∈ G.binPairs j) (hd : d'*z=d) (hz : 0 < z) :
    (G.X * exp (-G.η))*z < G.T j / (q*d':ℕ) ∧ G.T j / (q*d':ℕ) ≤ G.X*z := by
  obtain ⟨hsq,hq,_,_⟩ := G.binPair_factors ha he
  have hdpos : 0 < d' := Nat.pos_of_ne_zero (fun h => hsq.ne_zero (by simpa [h] using hd.symm))
  have heq : G.T j / (q*d':ℕ) = (G.T j / (d*q:ℕ))*z := by
    rw [← hd]
    push_cast
    field_simp
  rw [heq]
  obtain ⟨hlo,hhi⟩ := G.binPair_scale ha he
  exact ⟨mul_lt_mul_of_pos_right hlo (by exact_mod_cast hz),mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)⟩

theorem binPair_quotient_range {A : ℝ} (ha : G.Admissible A) (hA : 1000 ≤ A)
    (hlarge : 10 ≤ G.L) {j d q d' z : ℕ} (he : (d,q) ∈ G.binPairs j)
    (hd : d'*z=d) (hz : 2 ≤ z) :
    G.X/2 ≤ (↑(⌊G.T j⌋₊/(q*d')):ℝ) ∧ (↑(⌊G.T j⌋₊/(q*d')):ℝ) ≤ G.X^2 := by
  have hl : 1 ≤ G.L := ha.1
  have hx : 0 < G.X := (exp_pos _).trans_le ha.2.1
  have heta : G.η ≤ 1/2 := by
    have hj : 1 ≤ (G.J:ℝ) := by exact_mod_cast ha.2.2.2.2.2.2.2.2.2.1
    rw [η,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hj,add_one_le_exp (G.J:ℝ)])
  have hprob : 1/2 ≤ exp (-G.η) := by linarith only [heta,add_one_le_exp (-G.η)]
  obtain ⟨hsq,hq,_,_⟩ := G.binPair_factors ha he
  have hdpos : 0 < d' := Nat.pos_of_ne_zero (fun h => hsq.ne_zero (by simpa [h] using hd.symm))
  have hT : 0 ≤ G.T j := mul_nonneg hx.le (exp_nonneg _)
  have hy := G.splitPrefix_scale ha he hd (by omega : 0 < z)
  rw [quotient_prefix_floor _ (Nat.mul_pos hq hdpos) hT]
  have hzR : 2 ≤ (z:ℝ) := by exact_mod_cast hz
  have hX2 : 2 ≤ G.X := by
    have hh := add_one_le_exp (G.L^A)
    linarith only [hh,ha.2.1,one_le_rpow hl (show 0 ≤ A by linarith)]
  constructor
  · have hbound := mul_le_mul (mul_le_mul_of_nonneg_left hprob hx.le) hzR
      (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hx.le (exp_nonneg _))
    linarith only [hbound,hy.1,Nat.lt_floor_add_one (G.T j / (q*d':ℕ)),hX2]
  · have hzle : z ≤ d := by exact Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) ⟨d',by rw [← hd,mul_comm]⟩
    obtain ⟨x,_,hprod⟩ := mem_image.mp (mem_product.mp (mem_filter.mp he).1).1
    change G.tupleProduct x=d at hprod
    have hlog := G.tuple_log_bound ha x
    rw [hprod] at hlog
    have hdX : (d:ℝ) ≤ G.X := by
      apply (exp_log (by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero : 0 < (d:ℝ))).symm.le.trans
      apply (exp_le_exp.mpr hlog.le).trans
      apply (exp_le_exp.mpr ?_).trans ha.2.1
      have hle := rpow_le_rpow_of_exponent_le hl (by linarith : (2:ℝ) ≤ A)
      rw [rpow_two] at hle
      exact (by nlinarith only [sq_nonneg (G.L-2),hlarge] : 2*G.L ≤ G.L^2).trans hle
    have h := (Nat.floor_le (div_nonneg hT (Nat.cast_nonneg _))).trans hy.2
    exact h.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left ((by exact_mod_cast hzle : (z:ℝ) ≤ d).trans hdX) hx.le)

end
end AllScalesEPSElliott.Stage2Graph.Data
