import Conjectures.Goldbach.ZwsAllSpectral.PartC05
import Conjectures.Goldbach.ZwsEffective.Moments

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- WideCenterHarmonic -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent (v g g_pos)
open ChenLoghat.Dyn.Center (keep keep_nonneg logSum)
open scoped Classical
variable {N p d : ℕ} {s : Finset ℕ} {w : ℕ → ℝ} {M ε : ℝ}
set_option maxHeartbeats 1400000 in
def centered (N p : ℕ) (w : ℕ → ℝ) (n : ℕ) := w n * (g p - hitValue N p n)
set_option maxHeartbeats 1400000 in
theorem center_transform (hN : ¬p ∣ N) (χ : DirichletCharacter ℂ d) :
    transform N (centered N p w) χ =
      transform N (off N p w) χ - ((keep p : ℝ):ℂ) * transform N w χ := by
  unfold transform
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : p ∣ N-n <;> simp [centered,off,keep,hitValue,hN,hd] <;> ring
set_option maxHeartbeats 1400000 in
theorem band_center [NeZero d] (h : Band N (p*d) w M ε)
    (hw : Support N (p*d) w) (hc : p.Coprime d) (hp : p.Prime) (h₃ : 3 ≤ p) :
    Band N d (centered N p w) 0 (keep p*ε) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro χ
  rw [Complex.ofReal_zero,ite_self,sub_zero]
  by_cases hN : p ∣ N
  · have he : 0 ≤ ε := (norm_nonneg _).trans (h 1)
    have hz : transform N (centered N p w) χ = 0 := by
      simp [transform,centered,hitValue,hN]
    rw [hz,norm_zero]
    exact mul_nonneg (keep_nonneg h₃) he
  have hf : (0:ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hf' : (p.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  have hg : keep p = 1 - 1/(p.totient:ℝ) := by
    rw [keep,g,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hh := modes hw (hp.coprime_iff_not_dvd.mpr hN).symm χ
  have he : (p.totient:ℂ)*transform N (centered N p w) χ = -other N w p χ := by
    rw [center_transform hN,hg]
    push_cast
    field_simp
    linear_combination hh
  apply le_of_mul_le_mul_left _ hf
  rw [← Complex.norm_natCast,← norm_mul,he,norm_neg,Complex.norm_natCast,hg]
  refine (h.nonprincipal hc χ).trans (le_of_eq ?_)
  field_simp
set_option maxHeartbeats 1400000 in
theorem band_subset [NeZero d] (h : Band N (level s*d) w M ε)
    (hw : Support N (level s*d) w)
    (hp : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p.Coprime d) :
    Band N d (fun n => w n * ∏ p ∈ s, (g p - hitValue N p n))
      (if s = ∅ then M else 0) ((∏ p ∈ s,keep p)*ε) := by
  induction s using Finset.induction_on generalizing w M ε with
  | empty => simpa [level] using h
  | @insert p s hn ih =>
    have ht : ∀ p ∈ s,p.Prime ∧ 3 ≤ p ∧ p.Coprime d :=
      fun p h => hp p (mem_insert_of_mem h)
    have hs : ∀ p ∈ s,p.Prime := fun p h => (ht p h).1
    obtain ⟨hp,h₃,hd⟩ := hp p (mem_insert_self _ _)
    have hc := Nat.coprime_mul_iff_right.mpr ⟨level_coprime hp hs hn,hd⟩
    have he : level (insert p s)*d = p*(level s*d) := by
      rw [level,prod_insert hn,mul_assoc];rfl
    rw [he] at h hw
    have hu : NeZero (level s*d) := ⟨(Nat.mul_pos (level_pos hs) (NeZero.pos d)).ne'⟩
    have hw' : Support N (level s*d) (centered N p w) := by
      intro n hN ht
      exact hw.drop n hN (fun h => ht (by rw [centered,h,zero_mul]))
    have hx := ih (band_center h hw hc hp h₃) hw' ht
    have hb : (fun n => w n * ∏ q ∈ insert p s, (g q - hitValue N q n)) =
        (fun n => centered N p w n * ∏ q ∈ s, (g q - hitValue N q n)) := by
      funext n
      rw [prod_insert hn,centered,mul_assoc]
    rw [hb,ite_eq_right (insert_ne_empty _ _),prod_insert hn]
    rw [ite_self] at hx
    exact hx.widen (le_of_eq (by ring))
end Second.Frames.Window.Deep
end
end

/- WideCenterShifted -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows.Quadratic SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent
open ChenLoghat.Dyn.Center (keep keep_nonneg logSum)
open ChenLoghat (Uniform theta support)
open scoped Classical
variable {N p d m q : ℕ} {s E T : Finset ℕ} {z b : ℝ}
set_option maxHeartbeats 1800000 in
lemma log_level (hs : ∀ p ∈ s,p.Prime) : log (level s) = logSum s := by
  rw [level,Nat.cast_prod,Real.log_prod,logSum]
  exact fun i hi => by exact_mod_cast (hs i hi).ne_zero
set_option maxHeartbeats 1800000 in
def shiftedMass (N : ℕ) (w : ℕ → ℝ) (s T : Finset ℕ) :=
  ∑ n ∈ range N, w n * (∏ p ∈ s,(g p-hitValue N p n)) * ∏ p ∈ T,hitValue N p n
set_option maxHeartbeats 1800000 in
def shiftedMain (M : ℝ) (s T : Finset ℕ) : ℝ :=
  if s = ∅ then M * ∏ p ∈ T,g p else 0
set_option maxHeartbeats 1800000 in
def shiftedFee (N m : ℕ) (b : ℝ) (T : Finset ℕ) :=
  √N*(0.4583*log m + b) + √N*0.4583*log (level T)
set_option maxHeartbeats 1800000 in
lemma shiftedFee_pos (h : Uniform N m q z b) (T : Finset ℕ) : 0 ≤ shiftedFee N m b T := add_nonneg (mul_nonneg (sqrt_nonneg _) h.pos)
    (mul_nonneg (by positivity) (log_natCast_nonneg _))
set_option maxHeartbeats 1800000 in
theorem shifted_bound (h : Uniform N m q z b) (hm : 0 < m)
    (prop : ∀ p ∈ E,p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hM : ∀ p ∈ E,m.Coprime p)
    (h₁ : s ⊆ E) (h₂ : T ⊆ E) (hd : Disjoint s T) :
    |shiftedMass N (theta N m q z) s T - shiftedMain ((N:ℝ)/6/m.totient) s T| ≤
      (∏ p ∈ s,keep p)*(shiftedFee N m b T + √N*0.4583*logSum s) := by
  let R := fresh N T
  let u := level R
  have hs : ∀ p ∈ s,p.Prime := fun p hp => (prop p (h₁ hp)).1
  have ht : ∀ p ∈ T,p.Prime := fun p hp => (prop p (h₂ hp)).1
  have hr : ∀ p ∈ R,p.Prime := fun p hp => ht _ (fresh_sub N T hp)
  have hu : 0 < u := level_pos hr
  have hv : 0 < level s := level_pos hs
  have hp : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p.Coprime u := fun p hp =>
    ⟨hs p hp,(prop p (h₁ hp)).2.1,level_coprime (hs p hp) hr
      (fun hr => Finset.disjoint_left.mp hd hp (fresh_sub N T hr))⟩
  have hd' : ∀ p, p.Prime → p ∣ level s*u → p ∈ starPrimes N z q := by
    intro p hp hq
    have hx : p ∈ E := by
      rcases hp.dvd_mul.mp hq with hx|hx
      · exact h₁ (prime_in_level hp hs hx)
      exact h₂ (fresh_sub N T (prime_in_level hp hr hx))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (prop p hx).2.2)),hp⟩))
  have hw : Support N (level s*u) (theta N m q z) :=
    fun n hn hw => support hd' n hn (fun he => hw (by simp [theta,he]))
  have hc : m.Coprime (level s*u) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_prod_right_iff.mpr (fun _ hp => hM _ (h₁ hp)),
       Nat.coprime_prod_right_iff.mpr (fun _ hp => hM _ (h₂ (fresh_sub N T hp)))⟩
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero (level s*u) := ⟨(Nat.mul_pos hv hu).ne'⟩
  have hz : log u ≤ log (level T) :=
    log_le_log (by positivity) (by exact_mod_cast level_smaller ht (fresh_sub N T))
  have hb := (h.estimate (level s*u) hc hd').widen
    (show √N*(0.4583*log ((m*(level s*u):ℕ):ℝ)+b) ≤
        shiftedFee N m b T + √N*0.4583*logSum s from by
      rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_level hs,shiftedFee]
      linarith only [mul_le_mul_of_nonneg_left hz (sqrt_nonneg (N:ℝ))])
  have hh := (band_subset hb hw hp).ap_bound (fresh_coprime N ht)
  let F := fun n => theta N m q z n * ∏ p ∈ s,(g p-hitValue N p n)
  have he : shiftedMass N (theta N m q z) s T = losses N T * ap N u F := by
    rw [shiftedMass,ap,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hits ht]
    dsimp [F,u,R]
    split <;> ring
  have he' : shiftedMain ((N:ℝ)/6/m.totient) s T =
      losses N T * ((if s=∅ then (N:ℝ)/6/m.totient else 0)/u.totient) := by
    unfold shiftedMain
    split
    · rw [← cost_split N ht]
      dsimp [u,R]
      ring
    ring
  have hl := losses_unit N (T:=T) (fun p hp => (prop p (h₂ hp)).2.1)
  rw [he,he',← mul_sub,abs_mul,abs_of_nonneg hl.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans hh
end Second.Frames.Window.Deep
end
end

/- WideCenterReport -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows.Quadratic SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent
open ChenLoghat.Dyn (Jet dot apWeight Valid sign)
open ChenLoghat.Dyn.Center
open ChenLoghat (Uniform theta support seen)
open scoped Classical
variable {N m q : ℕ} {s A E T : Finset ℕ} {z b : ℝ}
  {l : List ℕ} {bits : ℕ} {β : ℝ} {up : Bool} {x : Cost} {f : Coeff}
set_option maxHeartbeats 1800000 in
lemma sign_abs_le (up : Bool) (x : ℝ) : sign up * x ≤ |x| := by
  cases up
  · simpa [ChenLoghat.Dyn.sign] using neg_le_abs x
  simpa [ChenLoghat.Dyn.sign] using le_abs_self x
set_option maxHeartbeats 1800000 in
lemma bound_hit (N p n : ℕ) (hp : 3 ≤ p) :
    0 ≤ hitValue N p n ∧ hitValue N p n ≤ 1 := by
  have hg := g_pos hp
  unfold hitValue
  split_ifs <;> first | exact ⟨hg.1.le,hg.2.le⟩ | norm_num
set_option maxHeartbeats 1800000 in
lemma compare_shifted (he : ∀ p ∈ l,3 ≤ p) (ht : ∀ p ∈ T,3 ≤ p)
    (hf : Report l bits β up x f) :
    sign up * (mixedMass (range N) (theta N m q z) (hitValue N) l.toFinset T -
      ∑ s ∈ l.toFinset.powerset,f s*shiftedMass N (theta N m q z) s T) ≤ 0 := by
  simp only [mixedMass,shiftedMass,mul_sum]
  rw [sum_comm (s:=l.toFinset.powerset),← sum_sub_distrib,mul_sum]
  refine sum_nonpos fun i hi => ?_
  have hw := (seen (I:=[]) (m:=m) (q:=q) (z:=z) (mem_range.mp hi)).1
  rw [mask_empty] at hw
  have ha := hf.error (fun p => hitValue N p i) (fun p hp => bound_hit N p i (he p hp))
  have hh : 0 ≤ ∏ p ∈ T,hitValue N p i := prod_nonneg fun p hp => (bound_hit N p i (ht p hp)).1
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hh) ha)
  unfold line form
  rw [mul_sub,mul_sub,mul_sub]
  congr 1
  · ring
  simp only [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  ring
set_option maxHeartbeats 1800000 in
lemma centered_error (h : Uniform N m q z b) (hm : 0 < m)
    (prop : ∀ p ∈ E,p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hM : ∀ p ∈ E,m.Coprime p) (hβ : 0 ≤ β)
    (hf : Report l bits β up x f)
    (h₁ : l.toFinset ⊆ E) (h₂ : T ⊆ E) (hd : Disjoint l.toFinset T) :
    sign up * ((∑ s ∈ l.toFinset.powerset,f s*shiftedMass N (theta N m q z) s T) -
      x.m*((N:ℝ)/6/m.totient) * ∏ p ∈ T,g p) ≤
      shiftedFee N m b T*x.a+√N*0.4583*x.d := by
  have he : (∑ s ∈ l.toFinset.powerset, f s*shiftedMain ((N:ℝ)/6/m.totient) s T) =
      x.m*((N:ℝ)/6/m.totient) * ∏ p ∈ T,g p := by
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · rw [hf.principal,shiftedMain,ite_eq_left rfl,mul_assoc]
    intro s _ hs
    rw [shiftedMain,ite_eq_right hs,mul_zero]
  rw [← he,← sum_sub_distrib,mul_sum]
  refine le_trans ?_ (add_le_add (le_of_eq (congrArg (shiftedFee N m b T * ·) hf.area))
    (mul_le_mul_of_nonneg_left hf.price (by positivity : 0 ≤ √N*0.4583)))
  rw [form,ChenLoghat.Dyn.Center.moment,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  have hs := mem_powerset.mp hs
  have h0 := shifted_bound h hm prop hM (hs.trans h₁) h₂ (hd.mono_left hs)
  have hh := mul_le_mul_of_nonneg_left ((sign_abs_le up _).trans h0)
    (hf.within.nonneg hβ s hs)
  rw [← mul_sub,mul_left_comm]
  refine hh.trans (le_of_eq ?_)
  ring
set_option maxHeartbeats 1800000 in
lemma report_valid (h : Uniform N m q z b) (hm : 0 < m)
    (prop : ∀ p ∈ E,p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hM : ∀ p ∈ E,m.Coprime p) (hβ : 0 ≤ β)
    (hf : Report l bits β up x f)
    (h₁ : l.toFinset ⊆ E) :
    Valid (apSet E (fun p hp => (prop p hp).2.1) h) l.toFinset up x.line := by
  intro T h₂ hd
  change T ⊆ E at h₂
  have hh := compare_shifted (N:=N) (m:=m) (q:=q) (z:=z)
    (fun p hp => (prop p (h₁ (List.mem_toFinset.mpr hp))).2.1)
    (fun p hp => (prop p (h₂ hp)).2.1) hf
  have hz := centered_error h hm prop hM hβ hf h₁ h₂ hd
  have ht : ∀ p ∈ T,p.Prime := fun p hp => (prop p (h₂ hp)).1
  change sign up * (mixedMass (range N) (theta N m q z) (hitValue N) l.toFinset T -
      x.m*((N:ℝ)/6/m.totient) * ∏ p ∈ T,g p) ≤ ChenLoghat.Dyn.dot (apRate N m b) ((∏ p ∈ T,apWeight p)*x.line.e)
  refine (le_trans ?_ (show _ ≤ shiftedFee N m b T*x.a+√N*0.4583*x.d from hz)).trans ?_
  · linarith only [hh]
  · simp only [ChenLoghat.Dyn.dot,ChenLoghat.Dyn.Jet.dot,apRate,Pi.mul_apply,plain_weights ht,Cost.line,
      Bool.false_eq_true,ite_true,ite_false,Jet.mul_a,Jet.mul_b,Jet.mul_c,
      Jet.zero_a,Jet.zero_b,Jet.zero_c,Jet.pt,shiftedFee]
    exact le_of_eq (by ring)
end Second.Frames.Window.Deep
end
end

/- WideCenterReal -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open ChenLoghat (Uniform theta tower)
open ChenLoghat.Wide (Cover)
open ChenLoghat.Dyn (Env Basis Valid Row CenterBasis CenterPlain)
open scoped Classical
variable {N m q : ℕ} {z b : ℝ} {E : Finset ℕ} {P : List ℕ} {r : Row} {up : Bool}
set_option maxHeartbeats 2000000 in
theorem center_basis (h : Uniform N m q z b) (hm : 0 < m)
    (prop : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hM : ∀ p ∈ E,m.Coprime p) :
    CenterBasis (apSet E (fun _ hp => (prop _ hp).2.1) h) := by
  refine ⟨exact_basis h hm prop hM,rfl,?_⟩
  rintro l bits β flag x h₁ hβ ⟨f,hf⟩
  exact report_valid h hm prop hM hβ hf h₁
set_option maxHeartbeats 2000000 in
lemma real_center (h : Uniform N m q z b) (hm : 0 < m)
    (F : Cover z P) (hM : ∀ p ∈ P,m.Coprime p)
    (G : CenterPlain P.toFinset up r) :
    ChenLoghat.Dyn.sign up * (retain N P * tower N m q z P - r.m*((N:ℝ)/6/m.totient)) ≤
      √N * ((0.4583*log m+b)*(r.e false).a + 0.4583*(r.e false).b) := by
  have hp : ∀ p ∈ P.toFinset, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z :=
    fun p h => (F.exact_mask _).mp (List.mem_toFinset.mp h)
  have hc := center_basis h hm hp (fun p ht => hM _ (List.mem_toFinset.mp ht))
  have ht := collected (G _ rfl hc)
  have hw : mixedMass (range N) (theta N m q z) (hitValue N) P.toFinset ∅ =
      retain N P * tower N m q z P := by
    rw [mixedMass,tower,mul_sum]
    exact sum_congr rfl (fun n hn => by rw [prod_empty,mul_one,miss_mask F.nodup (mem_range.mp hn)])
  change ChenLoghat.Dyn.sign up *
    (mixedMass (range N) (theta N m q z) (hitValue N) P.toFinset ∅ - r.m*((N:ℝ)/6/m.totient)) ≤
    ChenLoghat.Dyn.dot (apRate N m b) r.e at ht
  rw [hw] at ht
  refine ht.trans (le_of_eq ?_)
  simp only [ChenLoghat.Dyn.dot,ChenLoghat.Dyn.Jet.dot,apRate,ite_true,Bool.false_eq_true,
    ite_false,ChenLoghat.Dyn.Jet.zero_a,ChenLoghat.Dyn.Jet.zero_b,ChenLoghat.Dyn.Jet.zero_c]
  ring
end Second.Frames.Window.Deep
end
end
