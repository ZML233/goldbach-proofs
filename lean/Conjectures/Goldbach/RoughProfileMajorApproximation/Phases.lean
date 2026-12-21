import Conjectures.Goldbach.RoughProfileMajorApproximation.Weights
import Conjectures.Goldbach.RoughProfileMajorApproximation.Cumulative
import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity

/-! # cumulative sums, unit classes and the oscillatory factor -/

section RPPhaseMeasurePart

open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators NNReal ENNReal
noncomputable section
namespace RPM

def Profiles (i : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ Real.log (X:ℝ)^500 →
    ∀ b : ℕ, b.Coprime q → ∀ T : ℝ,
    |(∑ n ∈ (atoms X).filter (fun n : ℕ => (n:ℝ) ≤ T ∧ n ≡ b [MOD q]), f i n) -
      c/(q.totient:ℝ) * (∑ n ∈ (Finset.Icc 2 (2*X)).filter (fun n : ℕ => (n:ℝ) ≤ T),
        (Real.log (n:ℝ))⁻¹)| ≤ (X:ℝ)/Real.log (X:ℝ)^5000

namespace Phase

def dm (s : Finset ℕ) (w : ℕ → ℝ) : Measure ℝ :=
  ∑ n ∈ s, ENNReal.ofReal (w n) • Measure.dirac (n:ℝ)

instance dm_fin (s : Finset ℕ) (w : ℕ → ℝ) : IsFiniteMeasure (dm s w) := by
  constructor
  rw [dm,sum_apply]
  exact ENNReal.sum_lt_top.mpr (fun n _ => by
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

lemma dm_real (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) (t : Set ℝ) :
    (dm s w).real t = ∑ n ∈ s.filter (fun n : ℕ => (n:ℝ) ∈ t), w n := by
  rw [dm,measureReal_def,sum_apply,ENNReal.toReal_sum (by
    intro n _
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),sum_filter]
  apply sum_congr rfl
  intro n hn
  simp only [smul_apply,smul_eq_mul,Measure.dirac_apply,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw n hn),Set.indicator]
  split <;> simp

lemma dm_support (s : Finset ℕ) (w : ℕ → ℝ) {H : ℝ} (hs : ∀ n ∈ s, (n:ℝ) ≤ H) :
    ∀ᵐ t ∂dm s w, t ∈ Set.Icc 0 H := by
  rw [dm,ae_finsetSum_measure_iff]
  intro n hn
  apply Measure.ae_smul_measure _ _
  rw [ae_dirac_eq]
  exact ⟨by exact_mod_cast Nat.zero_le n,hs n hn⟩

lemma dm_integral (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) (g : ℝ → ℝ) :
    (∫ t, g t ∂dm s w) = ∑ n ∈ s, w n*g n := by
  rw [dm,integral_finsetSum_measure (fun n _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  apply sum_congr rfl
  intro n hn
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw n hn),smul_eq_mul]

lemma cdf_lip {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H δ : ℝ} {C : ℝ≥0} {g : ℝ → ℝ} (hH : 0 ≤ H)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 H) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 H)
    (hcdf : ∀ x, |μ.real (Set.Iic x)-ν.real (Set.Iic x)| ≤ δ)
    (hb : ∀ x, |g x| ≤ 1) (hg : LipschitzWith C g) :
    |(∫ x,g x ∂μ)-(∫ x,g x ∂ν)| ≤ 3*(1+(C:ℝ)*H)*δ := by
  have hvar : eVariationOn g (Set.Icc 0 H) ≤ (C:ℝ≥0∞)*ENNReal.ofReal H := by
    have hh := hg.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ id (Set.Icc 0 H))
    rw [eVariationOn_id_Icc,sub_zero] at hh
    exact hh
  have hfin : (C:ℝ≥0∞)*ENNReal.ofReal H ≠ ⊤ := by finiteness
  have hv : BoundedVariationOn g (Set.Icc 0 H) := ne_top_of_le_ne_top hfin hvar
  have hV := ENNReal.toReal_mono hfin hvar
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal hH] at hV
  exact cdf_bound hH hμ hν hcdf (fun x _ => hb x) hv hV

lemma trig_lip (g : ℝ → ℝ) (h : ∀ x y, |g x-g y| ≤ |x-y|) (v : ℝ) :
    LipschitzWith ⟨|v|,abs_nonneg _⟩ (fun x => g (v*x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  change |g (v*x)-g (v*y)| ≤ |v| * |x-y|
  exact (h _ _).trans_eq (by rw [← mul_sub,abs_mul])

lemma e_norm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma e_add (t u : ℝ) : e (t+u) = e t*e u := by
  unfold e
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring
lemma e_re (t : ℝ) : (e t).re = cos (2*π*t) := Complex.exp_ofReal_mul_I_re _
lemma e_im (t : ℝ) : (e t).im = sin (2*π*t) := Complex.exp_ofReal_mul_I_im _

lemma oscillation {s t : Finset ℕ} {w z : ℕ → ℝ} {H δ β : ℝ}
    (hH : 0 ≤ H) (hs : ∀ n ∈ s, (n:ℝ) ≤ H) (ht : ∀ n ∈ t, (n:ℝ) ≤ H)
    (hw : ∀ n ∈ s, 0 ≤ w n) (hz : ∀ n ∈ t, 0 ≤ z n)
    (hcdf : ∀ x : ℝ, |(∑ n ∈ s.filter (fun n : ℕ => (n:ℝ) ≤ x), w n) -
      ∑ n ∈ t.filter (fun n : ℕ => (n:ℝ) ≤ x), z n| ≤ δ) :
    ‖(∑ n ∈ s, (w n:ℂ)*e (n*β)) - ∑ n ∈ t, (z n:ℂ)*e (n*β)‖ ≤
      6*(1 + |2*π*β| * H)*δ := by
  have hc : ∀ x, |(dm s w).real (Set.Iic x)-(dm t z).real (Set.Iic x)| ≤ δ := by
    intro x
    rw [dm_real s w hw,dm_real t z hz]
    exact hcdf x
  have hcos := cdf_lip hH (dm_support s w hs) (dm_support t z ht) hc
    (fun x => Real.abs_cos_le_one (2*π*β*x)) (trig_lip cos Real.abs_cos_sub_cos_le (2*π*β))
  have hsin := cdf_lip hH (dm_support s w hs) (dm_support t z ht) hc
    (fun x => Real.abs_sin_le_one (2*π*β*x)) (trig_lip sin Real.abs_sin_sub_sin_le (2*π*β))
  rw [dm_integral s w hw,dm_integral t z hz] at hcos hsin
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,e_re,e_im]
  have harg (n : ℕ) : 2*π*((n:ℝ)*β) = 2*π*β*n := by ring
  simp_rw [harg]
  change _ ≤ 3*(1 + |2*π*β| * H)*δ at hcos hsin
  exact (add_le_add hcos hsin).trans_eq (by ring)

end Phase
end RPM
end

end RPPhaseMeasurePart

section RPPhaseClassesPart

open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators
noncomputable section
namespace RPM
namespace Phase

def units (q : ℕ) := (range q).filter (fun b : ℕ => b.Coprime q)
def cls (X q b : ℕ) := (atoms X).filter (fun n : ℕ => n ≡ b [MOD q])
def unitAtoms (X q : ℕ) := (atoms X).filter (fun n : ℕ => n.Coprime q)
def badAtoms (X q : ℕ) := (atoms X).filter (fun n : ℕ => ¬ n.Coprime q)
def harm (X : ℕ) := ∑ n ∈ Icc 2 (2*X), (log (n:ℝ))⁻¹

def partF (i X q b : ℕ) (β : ℝ) : ℂ := ∑ n ∈ cls X q b, (f i n:ℂ)*e (n*β)

lemma atoms_le {X n : ℕ} (hn : n ∈ atoms X) : n ≤ 2*X := (mem_Icc.mp (mem_filter.mp hn).1).2

lemma units_card (q : ℕ) : (units q).card = q.totient := by
  unfold units
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext b
  simp only [mem_filter,mem_range]
  rw [Nat.coprime_comm]

lemma mod_coprime (n q : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [← Nat.gcd_rec, Nat.gcd_comm]

lemma cls_sum {R : Type*} [AddCommMonoid R] (X q : ℕ) (hq : 0 < q) (g : ℕ → R) :
    (∑ b ∈ units q, ∑ n ∈ cls X q b, g n) = ∑ n ∈ unitAtoms X q, g n := by
  unfold cls unitAtoms
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  by_cases hcop : n.Coprime q
  · have hm : n % q ∈ units q := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), (mod_coprime n q).2 hcop⟩
    rw [ite_eq_left hcop,Finset.sum_eq_single (n % q)]
    · simp [Nat.ModEq]
    · intro b hb hbne
      apply ite_eq_right
      intro he
      have hlt := mem_range.mp (mem_filter.mp hb).1
      exact hbne (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hlt] using he.symm)
    · exact fun h => (h hm).elim
  · rw [ite_eq_right hcop]
    apply sum_eq_zero
    intro b hb
    apply ite_eq_right
    intro he
    have hlt := mem_range.mp (mem_filter.mp hb).1
    have heq : n % q=b := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hlt] using he
    exact hcop ((mod_coprime n q).1 (heq.symm ▸ (mem_filter.mp hb).2))

lemma e_nat (n : ℕ) : e n = 1 := by
  unfold e
  convert Complex.exp_nat_mul_two_pi_mul_I n using 1
  push_cast
  ring_nf

lemma residue_phase {n b q a : ℕ} (hq : 0 < q) (hb : b < q) (hn : n ≡ b [MOD q]) (β : ℝ) :
    e (n*((a:ℝ)/q+β)) = e ((b:ℝ)*a/q)*e (n*β) := by
  have hmod : n % q=b := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hb] using hn
  have hn' : n = b+q*(n/q) := by rw [← hmod]; exact (Nat.mod_add_div n q).symm
  have heq : (n:ℝ)*((a:ℝ)/q+β) = (b:ℝ)*a/q + ((n/q*a:ℕ):ℝ) + (n:ℝ)*β := by
    have hnreal : (n:ℝ) = (b:ℝ)+q*((n/q:ℕ):ℝ) := by exact_mod_cast hn'
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    nlinarith
  rw [heq,e_add,e_add,e_nat,mul_one]

lemma phase_units (i X q a : ℕ) (hq : 0 < q) (β : ℝ) :
    (∑ n ∈ unitAtoms X q, (f i n:ℂ)*e (n*((a:ℝ)/q+β))) =
      ∑ b ∈ units q, e ((b:ℝ)*a/q)*partF i X q b β := by
  rw [← cls_sum X q hq]
  apply sum_congr rfl
  intro b hb
  unfold partF
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [residue_phase hq (mem_range.mp (mem_filter.mp hb).1) (mem_filter.mp hn).2 β]
  ring_nf

lemma ramanujan (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    (∑ b ∈ units q,e ((b:ℝ)*a/q)) = ((ArithmeticFunction.moebius q:ℝ):ℂ) := by
  have h := Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q (a:ℤ) hq
  dsimp only at h
  have hg : q.gcd a=1 := ha.symm
  simp only [Int.natAbs_natCast,Int.cast_natCast,hg,Nat.divisors_one,sum_singleton,Nat.div_one,
    Nat.cast_one,one_mul] at h
  exact_mod_cast h.symm

lemma main_phase (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) (z : ℂ) :
    (∑ b ∈ units q,e ((b:ℝ)*a/q)*z) = ((ArithmeticFunction.moebius q:ℝ):ℂ)*z := by
  rw [← sum_mul,ramanujan q a hq ha]

lemma class_bound (i X q b : ℕ) (c δ β : ℝ) (hc : 0 ≤ c)
    (hf : ∀ n, 0 ≤ f i n)
    (hp : ∀ T : ℝ, |(∑ n ∈ (atoms X).filter (fun n : ℕ => (n:ℝ) ≤ T ∧ n ≡ b [MOD q]), f i n) -
      c/(q.totient:ℝ)*(∑ n ∈ (Icc 2 (2*X)).filter (fun n : ℕ => (n:ℝ) ≤ T), (log (n:ℝ))⁻¹)| ≤ δ) :
    ‖partF i X q b β - ((c/(q.totient:ℝ):ℝ):ℂ)*D X β‖ ≤ 6*(1 + |2*π*β| * (2*X))*δ := by
  have hpre (T : ℝ) : |(∑ n ∈ (cls X q b).filter (fun n : ℕ => (n:ℝ) ≤ T), f i n) -
      ∑ n ∈ (Icc 2 (2*X)).filter (fun n : ℕ => (n:ℝ) ≤ T), c/(q.totient:ℝ)*(log (n:ℝ))⁻¹| ≤ δ := by
    rw [← mul_sum]
    have heq : (cls X q b).filter (fun n : ℕ => (n:ℝ) ≤ T) =
      (atoms X).filter (fun n : ℕ => (n:ℝ) ≤ T ∧ n ≡ b [MOD q]) := by
      ext n; simp only [cls,mem_filter]; tauto
    rw [heq]
    exact hp T
  have h := oscillation (s:=cls X q b) (t:=Icc 2 (2*X)) (w:=f i)
    (z:=fun n => c/(q.totient:ℝ)*(log (n:ℝ))⁻¹) (H:=2*(X:ℝ)) (β:=β) (δ:=δ)
    (by positivity) (fun n hn => by exact_mod_cast atoms_le (mem_filter.mp hn).1)
    (fun n hn => by exact_mod_cast (mem_Icc.mp hn).2)
    (fun n _ => hf n) (fun n _ => by positivity [Real.log_natCast_nonneg n]) hpre
  unfold partF D
  rw [mul_sum]
  have heq : (∑ n ∈ Icc 2 (2*X), ((c/(q.totient:ℝ)*(log (n:ℝ))⁻¹:ℝ):ℂ)*e (n*β)) =
    ∑ n ∈ Icc 2 (2*X), ((c/(q.totient:ℝ):ℝ):ℂ)*(e (n*β)/((log (n:ℝ)):ℂ)) := by
    apply sum_congr rfl
    intro n _
    push_cast
    ring_nf
  rwa [heq] at h

end Phase
end RPM
end

end RPPhaseClassesPart

section RPPhasePart

open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators
noncomputable section
namespace RPM
namespace Phase

lemma partition {R : Type*} [AddCommMonoid R] (X q : ℕ) (g : ℕ → R) :
    (∑ n ∈ unitAtoms X q, g n)+(∑ n ∈ badAtoms X q, g n) = ∑ n ∈ atoms X, g n :=
  Finset.sum_filter_add_sum_filter_not _ _ _

lemma bad_bound (i X q : ℕ) (c δ : ℝ) (hq : 0 < q) (hδ : 0 ≤ δ)
    (hzero : |(∑ n ∈ atoms X, f i n)-c*harm X| ≤ δ)
    (hp : ∀ b ∈ units q, |(∑ n ∈ cls X q b, f i n)-c/(q.totient:ℝ)*harm X| ≤ δ) :
    (∑ n ∈ badAtoms X q, f i n) ≤ (1+(q:ℝ))*δ := by
  have htot := (abs_le.mp hzero).2
  have hu : (∑ b ∈ units q, (c/(q.totient:ℝ)*harm X-δ)) ≤
      ∑ b ∈ units q, ∑ n ∈ cls X q b, f i n := by
    apply sum_le_sum
    intro b hb
    linarith [(abs_le.mp (hp b hb)).1]
  rw [cls_sum X q hq, sum_const, nsmul_eq_mul, units_card] at hu
  have hφ : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have heq : (q.totient:ℝ)*(c/(q.totient:ℝ)*harm X-δ) = c*harm X-(q.totient:ℝ)*δ := by
    field_simp
  rw [heq] at hu
  have hpart := partition X q (f i)
  have hcard : (q.totient:ℝ) ≤ q := by
    exact_mod_cast Nat.totient_le q
  have hmul := mul_le_mul_of_nonneg_right hcard hδ
  linarith

lemma fixed_bound (i X q a : ℕ) (c δ β : ℝ) (hq : 0 < q) (ha : a.Coprime q)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hf : ∀ n, 0 ≤ f i n)
    (hzero : |(∑ n ∈ atoms X, f i n)-c*harm X| ≤ δ)
    (hp : ∀ b ∈ units q, ∀ T : ℝ,
       |(∑ n ∈ (atoms X).filter (fun n : ℕ => (n:ℝ) ≤ T ∧ n ≡ b [MOD q]), f i n) -
         c/(q.totient:ℝ)*(∑ n ∈ (Icc 2 (2*X)).filter (fun n : ℕ => (n:ℝ) ≤ T), (log (n:ℝ))⁻¹)| ≤ δ) :
    ‖F i X ((a:ℝ)/q+β)-(c:ℂ)*((ArithmeticFunction.moebius q:ℝ):ℂ)/((q.totient:ℝ):ℂ)*D X β‖ ≤
      (1+(q:ℝ))*δ+(q:ℝ)*(6*(1 + |2*π*β| * (2*(X:ℝ)))*δ) := by
  let t : ℝ := (a:ℝ)/q+β
  let M : ℂ := ((c/(q.totient:ℝ):ℝ):ℂ)*D X β
  have hfull (b : ℕ) (hb : b ∈ units q) :
      |(∑ n ∈ cls X q b, f i n)-c/(q.totient:ℝ)*harm X| ≤ δ := by
    have h := hp b hb (2*(X:ℝ))
    have h1 : (atoms X).filter (fun n : ℕ => (n:ℝ) ≤ 2*(X:ℝ) ∧ n ≡ b [MOD q]) = cls X q b := by
      ext n; simp only [cls,mem_filter]
      constructor
      · exact fun ⟨hn,_ ,hm⟩ => ⟨hn,hm⟩
      · intro hn
        exact ⟨hn.1,by exact_mod_cast atoms_le hn.1,hn.2⟩
    have h2 : (Icc 2 (2*X)).filter (fun n : ℕ => (n:ℝ) ≤ 2*(X:ℝ)) = Icc 2 (2*X) := by
      apply filter_eq_self.mpr
      intro n hn; exact_mod_cast (mem_Icc.mp hn).2
    rwa [h1,h2] at h
  have hb := bad_bound i X q c δ hq hδ hzero hfull
  have hbphase : ‖∑ n ∈ badAtoms X q, (f i n:ℂ)*e (n*t)‖ ≤ (1+(q:ℝ))*δ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,e_norm,mul_one,abs_of_nonneg (hf _)]
    exact hb
  have hup : ‖(∑ b ∈ units q,e ((b:ℝ)*a/q)*partF i X q b β) -
      ((ArithmeticFunction.moebius q:ℝ):ℂ)*M‖ ≤ (q:ℝ)*(6*(1 + |2*π*β| * (2*(X:ℝ)))*δ) := by
    rw [← main_phase q a hq ha M,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ b ∈ units q, 6*(1 + |2*π*β| * (2*(X:ℝ)))*δ := by
        apply sum_le_sum
        intro b hb
        rw [← mul_sub,norm_mul,e_norm,one_mul]
        exact class_bound i X q b c δ β hc hf (hp b hb)
      _ = (q.totient:ℝ)*(6*(1 + |2*π*β| * (2*(X:ℝ)))*δ) := by rw [sum_const,nsmul_eq_mul,units_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) (by positivity)
  have hpartition := partition X q (fun n => (f i n:ℂ)*e (n*t))
  change ‖F i X t-(c:ℂ)*((ArithmeticFunction.moebius q:ℝ):ℂ)/((q.totient:ℝ):ℂ)*D X β‖ ≤ _
  unfold F
  rw [← hpartition,show (∑ n ∈ unitAtoms X q,(f i n:ℂ)*e (n*t)) = _ from phase_units i X q a hq β]
  have heq : (c:ℂ)*((ArithmeticFunction.moebius q:ℝ):ℂ)/((q.totient:ℝ):ℂ)*D X β =
      ((ArithmeticFunction.moebius q:ℝ):ℂ)*M := by unfold M; push_cast; ring
  rw [heq,add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith [hup,hbphase])

lemma absorb_phase {X q : ℕ} {β : ℝ} (hx : 1 ≤ X) (hl : 10 ≤ log (X:ℝ))
    (hq : (q:ℝ) ≤ log (X:ℝ)^500) (hb : |β| ≤ log (X:ℝ)^500/X) :
    (1+(q:ℝ))*((X:ℝ)/log (X:ℝ)^5000) +
      (q:ℝ)*(6*(1 + |2*π*β| * (2*(X:ℝ)))*((X:ℝ)/log (X:ℝ)^5000)) ≤
      (X:ℝ)/log (X:ℝ)^3000 := by
  let L := log (X:ℝ)
  have hL : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hδ : 0 ≤ (X:ℝ)/L^5000 := by positivity
  have hpow : 1 ≤ L^500 := one_le_pow₀ hL
  have hbeta : |β| * (X:ℝ) ≤ L^500 := (le_div_iff₀ hX).mp hb
  have hosc : |2*π*β| * (2*(X:ℝ)) ≤ 16*L^500 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
    have hp := Real.pi_lt_four
    calc
      _ = (4*π)*(|β| * X) := by ring
      _ ≤ 16 * L^500 := mul_le_mul (by linarith) hbeta (by positivity) (by norm_num)
  have hsum : (1+(q:ℝ)) + (q:ℝ)*(6*(1 + |2*π*β| * (2*(X:ℝ)))) ≤ 104*L^1000 := by
    have ht : 6*(1 + |2*π*β| * (2*(X:ℝ))) ≤ 102*L^500 := by linarith
    have hm := mul_le_mul hq ht (by positivity : 0 ≤ 6*(1 + |2*π*β| * (2*(X:ℝ)))) (by positivity : 0 ≤ L^500)
    have hpow2 : L^500 ≤ L^1000 := pow_le_pow_right₀ hL (by decide)
    rw [show L^500*(102*L^500)=102*L^1000 by ring] at hm
    linarith
  have h104 : (104:ℝ) ≤ L^1000 := by
    have h3 : (10:ℝ)^3 ≤ L^3 := pow_le_pow_left₀ (by norm_num) hl _
    exact (by norm_num : (104:ℝ) ≤ 10^3).trans (h3.trans (pow_le_pow_right₀ hL (by decide)))
  change (1+(q:ℝ))*((X:ℝ)/L^5000)+(q:ℝ)*(6*(1 + |2*π*β| * (2*(X:ℝ)))*((X:ℝ)/L^5000)) ≤ (X:ℝ)/L^3000
  calc
    _ = ((1+(q:ℝ))+(q:ℝ)*(6*(1 + |2*π*β| * (2*(X:ℝ)))))*((X:ℝ)/L^5000) := by ring
    _ ≤ (104*L^1000)*((X:ℝ)/L^5000) := mul_le_mul_of_nonneg_right hsum hδ
    _ ≤ (L^1000*L^1000)*((X:ℝ)/L^5000) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h104 (by positivity)) hδ
    _ = _ := by field_simp

end Phase

lemma phase_final (i : ℕ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ n, 0 ≤ f i n) (hprof : Profiles i c) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X → ∀ q a : ℕ, 1 ≤ q →
      q ≤ ⌊(Real.log (X:ℝ))^500⌋₊ → a ≤ q → a.Coprime q →
      ∀ β : ℝ, |β| ≤ (⌊(Real.log (X:ℝ))^500⌋₊:ℝ)/X →
      ‖F i X ((a:ℝ)/q+β)-(c:ℂ)*((ArithmeticFunction.moebius q:ℝ):ℂ)/((q.totient:ℝ):ℂ)*D X β‖ ≤
        (X:ℝ)/(Real.log (X:ℝ))^3000 := by
  have hlog : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ X : ℕ in atTop, ∀ q a : ℕ, 1 ≤ q → q ≤ ⌊(log (X:ℝ))^500⌋₊ →
      a ≤ q → a.Coprime q → ∀ β : ℝ, |β| ≤ (⌊(log (X:ℝ))^500⌋₊:ℝ)/X →
      ‖F i X ((a:ℝ)/q+β)-(c:ℂ)*((ArithmeticFunction.moebius q:ℝ):ℂ)/((q.totient:ℝ):ℂ)*D X β‖ ≤
        (X:ℝ)/log (X:ℝ)^3000 := by
    filter_upwards [hprof,eventually_ge_atTop (1:ℕ),hlog.eventually (eventually_ge_atTop 10)] with X hp hx hl
    intro q a hq hQ _ ha β hb
    have hL : 0 ≤ log (X:ℝ) := by linarith
    have hfl := Nat.floor_le (pow_nonneg hL 500)
    have hQ' : (q:ℝ) ≤ log (X:ℝ)^500 := (Nat.cast_le.mpr hQ).trans hfl
    have hb' : |β| ≤ log (X:ℝ)^500/X := hb.trans (div_le_div_of_nonneg_right hfl (by positivity))
    have h1 : (1:ℝ) ≤ log (X:ℝ)^500 := one_le_pow₀ (by linarith)
    have hzero := hp 1 (by decide) h1 0 (by simp) (2*(X:ℝ))
    have ha1 : (atoms X).filter (fun n : ℕ => (n:ℝ) ≤ 2*(X:ℝ) ∧ n ≡ 0 [MOD 1]) = atoms X := by
      apply filter_eq_self.mpr
      intro n hn
      exact ⟨by exact_mod_cast Phase.atoms_le hn,by exact Nat.mod_one n⟩
    have ha2 : (Icc 2 (2*X)).filter (fun n : ℕ => (n:ℝ) ≤ 2*(X:ℝ)) = Icc 2 (2*X) := by
      apply filter_eq_self.mpr
      intro n hn; exact_mod_cast (mem_Icc.mp hn).2
    rw [ha1,ha2] at hzero
    simp only [Nat.totient_one,Nat.cast_one,div_one] at hzero
    have h := Phase.fixed_bound i X q a c ((X:ℝ)/log (X:ℝ)^5000) β hq ha hc (by positivity) hf hzero
      (fun b hb => hp q hq hQ' b (mem_filter.mp hb).2)
    exact h.trans (Phase.absorb_phase hx hl hQ' hb')
  exact eventually_atTop.mp he

end RPM
end

end RPPhasePart
