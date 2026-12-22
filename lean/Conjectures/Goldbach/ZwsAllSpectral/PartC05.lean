import Conjectures.Goldbach.ZwsAllSpectral.PartB02
import Conjectures.Goldbach.ZwsAllSpectral.PartC09
import Conjectures.Goldbach.ZwsAllSpectral.PartB05
import Conjectures.Goldbach.ZwsAllSpectral.PartC02
import Conjectures.Goldbach.ZwsAllSpectral.PartC04
import Conjectures.Goldbach.ZwsAllSpectral.PartB16
import Conjectures.Goldbach.ZwsAllSpectral.PartB01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatDeepMass -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open SpectralChen.Intervals.Rows.Quadratic.Local
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board}
open ChenLoghat.Dyn (Env Jet Load)
open ChenLoghat (Uniform theta seen)
open SpectralChen.Resolvent
section
variable {α : Type} (S : Finset α) (W : α → ℝ) (X : ℕ → α → ℝ)
  (E : Finset ℕ) (M : ℝ) (f : ℕ → Load) (R : Load)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def mixedMass (P T : Finset ℕ) : ℝ :=
  ∑ i ∈ S, W i * (∏ p ∈ P, (1-X p i)) * ∏ p ∈ T, X p i
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def assemble (hm : 0 ≤ M) (hr : 0 ≤ R) (hf : ∀ p ∈ E, 0 ≤ f p)
    (hw : ∀ i ∈ S, 0 ≤ W i)
    (hx : ∀ i ∈ S, W i ≠ 0 → ∀ p ∈ E, 0 ≤ X p i ∧ X p i ≤ 1) : Env where
  E := E
  mass := mixedMass S W X
  main := M
  w := f
  rate := R
  main_pos := hm
  rate_pos := hr
  weight_pos := hf
  mass_pos := by
    intro P T h
    refine sum_nonneg fun i hi => ?_
    by_cases h0 : W i = 0
    · simp only [h0,zero_mul,le_refl]
    exact mul_nonneg (mul_nonneg (hw i hi) (prod_nonneg fun p hp =>
      sub_nonneg.mpr (hx i hi h0 _ (h (mem_union_left _ hp))).2))
      (prod_nonneg fun p hp => (hx i hi h0 _ (h (mem_union_right _ hp))).1)
  split := by
    intro P T p _ _ hp ht
    unfold mixedMass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [prod_insert hp,prod_insert ht]
    ring
end
open ChenLoghat.Dyn (apWeight)
variable {m n : ℕ} {z b : ℝ} {E T : Finset ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def hitValue (N p n : ℕ) : ℝ :=
  if p ∣ N then g p else if p ∣ N-n then 1 else 0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def apRate (N m : ℕ) (b : ℝ) : Load := fun s =>
  if s then 0 else ⟨√N*(0.4583*log m+b),√N*0.4583,0⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def apSet (E : Finset ℕ) (h3 : ∀ p ∈ E,3 ≤ p) (h : Uniform N m q z b) : Env :=
  assemble (range N) (theta N m q z) (hitValue N) E ((N:ℝ)/6/m.totient) apWeight
    (apRate N m b) (by positivity)
    (by
      intro s
      cases s
      · exact ⟨mul_nonneg (sqrt_nonneg _) h.pos,mul_nonneg (sqrt_nonneg _) (by norm_num),le_rfl⟩
      exact le_rfl)
    (by
      intro p _ s
      cases s
      · exact Jet.pt_nonneg zero_le_one (log_natCast_nonneg _)
      exact le_rfl)
    (by
      intro n hn
      have hw := (seen (I:=[]) (m:=m) (q:=q) (z:=z) (mem_range.mp hn)).1
      rw [mask_empty] at hw
      exact hw)
    (by
      intro n _ _ p hp
      have hg := g_pos (h3 p hp)
      unfold hitValue
      split_ifs <;> first | exact ⟨hg.1.le,hg.2.le⟩ | norm_num)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma miss_identity (p N n : ℕ) :
    1-hitValue N p n = loss N p * (if p ∣ N ∨ ¬ p ∣ N-n then (1:ℝ) else 0) := by
  by_cases hp : p ∣ N
  · simp [hitValue,loss,hp]
  by_cases hd : p ∣ N-n <;> simp [hitValue,loss,hp,hd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma miss_list (N n : ℕ) (h : I.Nodup) :
    ∏ p ∈ I.toFinset, (1-hitValue N p n) =
      retain N I * if ∀ p ∈ I,p ∣ N ∨ ¬ p ∣ N-n then (1:ℝ) else 0 := by
  induction I with
  | nil => simp [retain]
  | cons p I ih =>
    obtain ⟨hp,hI⟩ := List.nodup_cons.mp h
    have hc : retain N (p::I) = loss N p * retain N I := by simp [retain]
    rw [List.toFinset_cons,prod_insert (by simpa using hp),ih hI,miss_identity,hc]
    simp only [List.forall_mem_cons]
    by_cases h₁ : p ∣ N ∨ ¬ p ∣ N-n
    · simp only [h₁,ite_true,true_and,mul_one,mul_assoc]
    simp [h₁]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma miss_mask (h : I.Nodup) (hn : n < N) (w : ℕ → ℝ) :
    w n * (∏ p ∈ I.toFinset, (1-hitValue N p n)) = retain N I * masked N I w n := by
  rw [miss_list _ _ h,masked,mask_value _ hn]
  ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma product_miss (h : I.Nodup) : ∏ p ∈ I.toFinset, (1-g p) = v I := by
  induction I with
  | nil => simp [v]
  | cons p I ih =>
    obtain ⟨hp,hI⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,prod_insert (by simpa using hp),ih hI,v]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma list_level (h : I.Nodup) : level I.toFinset = I.prod := by
  induction I with
  | nil => simp [level]
  | cons p I ih =>
    obtain ⟨hp,hI⟩ := List.nodup_cons.mp h
    unfold level at *
    rw [List.toFinset_cons,prod_insert (by simpa using hp),ih hI,List.prod_cons]
end Second.Frames.Window.Deep
end
end

/- LoghatDeepAtom -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board}
open ChenLoghat (theta Uniform)
open ChenLoghat.Dyn (Jet Load apWeight apRow)
variable {m n : ℕ} {z b : ℝ} {E T : Finset ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma level_coprime (hp : p.Prime) (h : ∀ q ∈ T, q.Prime) (h₀ : p ∉ T) :
    p.Coprime (level T) := by
  rw [level,Nat.coprime_prod_right_iff]
  exact fun q hq => (Nat.coprime_primes hp (h q hq)).mpr (by rintro rfl; exact h₀ hq)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma entire_level {n : ℕ} (h : ∀ p ∈ T, p.Prime) :
    level T ∣ n ↔ ∀ p ∈ T,p ∣ n := by
  refine ⟨fun hl p hp => dvd_trans (dvd_prod_of_mem (fun q => q) hp) hl,?_⟩
  intro hs
  induction T using Finset.induction_on with
  | empty => simp [level]
  | @insert p T hn ih =>
    have hT : ∀ q ∈ T, q.Prime := fun q hq => h _ (mem_insert_of_mem hq)
    have hu := level_coprime (h p (mem_insert_self _ _)) hT hn
    have hr := ih hT (fun q hq => hs _ (mem_insert_of_mem hq))
    rw [level,prod_insert hn]
    exact hu.mul_dvd_of_dvd_of_dvd (hs p (mem_insert_self _ _)) hr
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def fresh (N : ℕ) (T : Finset ℕ) := T.filter (fun p => ¬p ∣ N)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def losses (N : ℕ) (T : Finset ℕ) := ∏ p ∈ T, if p ∣ N then g p else 1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma losses_unit (N : ℕ) (h : ∀ p ∈ T,3 ≤ p) : 0 ≤ losses N T ∧ losses N T ≤ 1 := by
  have hk : ∀ p ∈ T,0 ≤ (if p ∣ N then g p else (1:ℝ)) :=
    fun p hp => ite_nonneg (g_pos (h p hp)).1.le zero_le_one
  refine ⟨prod_nonneg hk,?_⟩
  exact Finset.prod_le_one₀ hk (fun p hp => by
    split
    · exact (g_pos (h p hp)).2.le
    exact le_rfl)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma hits (h : ∀ p ∈ T,p.Prime) :
    ∏ p ∈ T, hitValue N p n =
      if level (fresh N T) ∣ N-n then losses N T else 0 := by
  split
  · rename_i hl
    apply prod_congr rfl
    intro p hp
    unfold hitValue
    split
    · rfl
    rename_i hd
    have hq : p ∈ fresh N T := mem_filter.mpr ⟨hp,hd⟩
    exact ite_eq_left (dvd_trans (dvd_prod_of_mem (fun q => q) hq) hl)
  rename_i nh
  rw [entire_level (T:=fresh N T) (fun p hp => h _ (mem_filter.mp hp).1)] at nh
  push Not at nh
  obtain ⟨p,hp,hd⟩ := nh
  exact prod_eq_zero (mem_filter.mp hp).1 (by simp [hitValue,(mem_filter.mp hp).2,hd])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma cost_split (N : ℕ) (h : ∀ p ∈ T,p.Prime) :
    losses N T / (level (fresh N T)).totient = ∏ p ∈ T,g p := by
  rw [card_level (s:=fresh N T) (fun p hp => h _ (mem_filter.mp hp).1)]
  unfold fresh losses
  rw [Nat.cast_prod,prod_filter,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases hd : p ∣ N
  · simp [hd]
  rw [ite_eq_right hd,ite_eq_left hd,Nat.totient_prime (h _ hp),
    Nat.cast_sub (h _ hp).one_lt.le,Nat.cast_one]
  rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem masked_mass (hI : I.Nodup) (hT : ∀ p ∈ T,p.Prime) (w : ℕ → ℝ) :
    mixedMass (range N) w (hitValue N) I.toFinset T =
      retain N I * losses N T * ap N (level (fresh N T)) (masked N I w) := by
  rw [mixedMass,ap,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [miss_mask hI (mem_range.mp hi),hits hT]
  split <;> ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem plain_weights (hT : ∀ p ∈ T,p.Prime) :
    (∏ p ∈ T,apWeight p) false = Jet.pt 1 (log (level T)) := by
  induction T using Finset.induction_on with
  | empty => simp [level]
  | @insert p T hp ih =>
    have ht : ∀ q ∈ T,q.Prime := fun q h => hT _ (mem_insert_of_mem h)
    have h₁ := (hT p (mem_insert_self _ _)).pos
    have h₂ := level_pos ht
    have he : level (insert p T) = p*level T := by unfold level; rw [prod_insert hp]
    rw [prod_insert hp,Pi.mul_apply,ih ht,he,Nat.cast_mul,
      log_mul (by exact_mod_cast h₁.ne') (by exact_mod_cast h₂.ne')]
    change Jet.pt 1 (log p) * _ = _
    rw [Jet.pt_mul,one_mul]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma ap_charge (N m : ℕ) (b : ℝ) (hI : I.Nodup) (hT : ∀ p ∈ T,p.Prime) :
    ChenLoghat.Dyn.dot (apRate N m b) ((∏ p ∈ T,apWeight p) * (apRow I.toFinset).e) =
      2^I.length * v I *
        (√N*(0.4583*log m+b)+√N*0.4583*log (level T)+√N*0.4583*log I.prod/2) := by
  simp only [ChenLoghat.Dyn.dot,apRate,Pi.mul_apply,plain_weights hT,apRow,product_miss hI,
    List.toFinset_card_of_nodup hI,show (∏ p ∈ I.toFinset,p) = I.prod from list_level hI,
    Bool.false_eq_true,↓reduceIte,Jet.dot,Jet.mul_a,Jet.mul_b,Jet.mul_c,
    Jet.zero_a,Jet.zero_b,Jet.zero_c,Jet.pt]
  ring
end Second.Frames.Window.Deep
end
end

/- LoghatDeepLadder -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board}
open SignedReflection.Targets (prime_of_list_dvd)
open ChenLoghat (Uniform theta support)
open ChenLoghat.Dyn (apWeight apRow)
variable {m n : ℕ} {z b : ℝ} {E T : Finset ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma prime_in_level (hp : p.Prime) (ht : ∀ p ∈ T,p.Prime) (hd : p ∣ level T) :
    p ∈ T := by
  by_contra hn
  exact hp.coprime_iff_not_dvd.mp (level_coprime hp ht hn) hd
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma fresh_sub (N : ℕ) (T : Finset ℕ) : fresh N T ⊆ T := filter_subset _ _
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma fresh_coprime (N : ℕ) (ht : ∀ p ∈ T,p.Prime) :
    N.Coprime (level (fresh N T)) := by
  rw [level,Nat.coprime_prod_right_iff]
  intro p hp
  rw [Nat.coprime_comm,(ht _ (fresh_sub N T hp)).coprime_iff_not_dvd]
  exact (mem_filter.mp hp).2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma level_smaller (hT : ∀ p ∈ T,p.Prime) (hs : s ⊆ T) : level s ≤ level T :=
  Nat.le_of_dvd (level_pos hT) (prod_dvd_prod_of_subset s T (fun i => i) hs)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem ordinary_ladder (h : Uniform N m q z b) (hm : 0 < m)
    (prop : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hM : ∀ p ∈ E,m.Coprime p)
    (hI : I.Nodup) (h₁ : I.toFinset ⊆ E)
    (h₂ : T ⊆ E) (hD : Disjoint I.toFinset T) :
    |ap N (level (fresh N T)) (masked N I (theta N m q z)) -
        (prob N I * ((N:ℝ)/6/m.totient)) / (level (fresh N T)).totient| ≤
      2^I.length * v I *
        (√N*(0.4583*log m+b)+√N*0.4583*log (level T)+√N*0.4583*log I.prod/2) := by
  let R := fresh N T
  let u := level R
  have hi : ∀ p ∈ I, p.Prime := fun p hp => (prop p (h₁ (List.mem_toFinset.mpr hp))).1
  have ht : ∀ p ∈ T,p.Prime := fun p hp => (prop p (h₂ hp)).1
  have hs : R ⊆ T := fresh_sub N T
  have hr : ∀ p ∈ R,p.Prime := fun p hp => ht _ (hs hp)
  have hu : 0 < u := level_pos hr
  have hpw : 0 < I.prod := list_primes_pos hi
  have hd : ∀ p, p.Prime → p ∣ I.prod*u → p ∈ starPrimes N z q := by
    intro p hp hq
    have hx : p ∈ E := by
      rcases hp.dvd_mul.mp hq with hx|hx
      · exact h₁ (List.mem_toFinset.mpr (prime_of_list_dvd hp hi hx))
      exact h₂ (hs (prime_in_level hp hr hx))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (prop p hx).2.2)),hp⟩))
  have hsup : Support N (I.prod*u) (theta N m q z) := by
    intro n hn hw
    exact support hd n hn (fun e => hw (by simp [theta,e]))
  have hc : m.Coprime (I.prod*u) := by
    rw [Nat.coprime_mul_iff_right,← list_level hI]
    exact ⟨Nat.coprime_prod_right_iff.mpr (fun _ hp => hM _ (h₁ hp)),
      Nat.coprime_prod_right_iff.mpr (fun _ hp => hM _ (h₂ (hs hp)))⟩
  have hpair : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime u := by
    intro p hp
    have hv := List.mem_toFinset.mpr hp
    exact ⟨hi p hp,(prop p (h₁ hv)).2.1,level_coprime (hi p hp) hr
      (fun hh => Finset.disjoint_left.mp hD hv (hs hh))⟩
  have : NeZero u := ⟨hu.ne'⟩
  have hb : Band N u (masked N I (theta N m q z)) (prob N I*((N:ℝ)/6/m.totient))
      (2^I.length * v I * (√N*(0.4583*log m+b)+√N*0.4583*log (level T)+√N*0.4583*log I.prod/2)) := by
    apply Band.ladder hI hpair
      (add_nonneg (mul_nonneg (sqrt_nonneg _) h.pos)
        (mul_nonneg (by positivity) (log_natCast_nonneg _))) (by positivity) _ hsup
    intro k hk
    have hk₀ := Nat.pos_of_dvd_of_pos hk hpw
    have hg : k*u ∣ I.prod*u := mul_dvd_mul hk (dvd_refl _)
    have : NeZero (k*u) := ⟨(Nat.mul_pos hk₀ hu).ne'⟩
    apply (h.estimate (k*u) (hc.of_dvd_right hg) (fun p hv hy => hd p hv (hy.trans hg))).widen
    rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    have hz : log u ≤ log (level T) :=
      log_le_log (by positivity) (by exact_mod_cast level_smaller ht hs)
    linarith only [mul_le_mul_of_nonneg_left hz (sqrt_nonneg (N:ℝ))]
  exact hb.ap_bound (fresh_coprime N ht)
end Second.Frames.Window.Deep
end
end

/- LoghatDeepInitial -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board}
open ChenLoghat (Uniform theta)
open ChenLoghat.Dyn (Valid apRow Env Row apWeight Load)
variable {m n : ℕ} {z b : ℝ} {E T : Finset ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma retain_one (N : ℕ) (h : ∀ p ∈ I,3 ≤ p) : retain N I ≤ 1 := by
  induction I with
  | nil => simp [retain]
  | cons p I ih =>
    have ht : ∀ p ∈ I,3 ≤ p := fun p hp => h _ (List.mem_cons_of_mem _ hp)
    have hl : loss N p ≤ 1 := by
      unfold loss
      split
      · exact sub_le_self _ (g_pos (h p (by simp))).1.le
      exact le_rfl
    rw [show retain N (p::I) = loss N p * retain N I by simp [retain]]
    exact (mul_le_of_le_one_left (retain_pos N ht).le hl).trans (ih ht)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem exact_ordinary (h : Uniform N m q z b) (hm : 0 < m)
    (prop : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hM : ∀ p ∈ E, m.Coprime p)
    (hI : I.Nodup) (h₁ : I.toFinset ⊆ E)
    (h₂ : T ⊆ E) (hD : Disjoint I.toFinset T) :
    |mixedMass (range N) (theta N m q z) (hitValue N) I.toFinset T -
        v I * ((N:ℝ)/6/m.totient) * ∏ p ∈ T,g p| ≤
      ChenLoghat.Dyn.dot (apRate N m b) ((∏ p ∈ T,apWeight p)*(apRow I.toFinset).e) := by
  have hi : ∀ p ∈ I,3 ≤ p := fun p hp => (prop _ (h₁ (List.mem_toFinset.mpr hp))).2.1
  have ht : ∀ p ∈ T,p.Prime := fun _ hp => (prop _ (h₂ hp)).1
  have hl := losses_unit N (T:=T) (fun _ hp => (prop _ (h₂ hp)).2.1)
  have hh := (retain_pos N hi).le
  have hu : retain N I * losses N T ≤ 1 := (mul_le_of_le_one_left hl.1 (retain_one N hi)).trans hl.2
  let M : ℝ := (N:ℝ)/6/m.totient
  have he : v I * M * (∏ p ∈ T,g p) =
      retain N I * losses N T * ((prob N I * M)/(level (fresh N T)).totient) := by
    rw [← cost_split N ht,← prob_retain N hI]
    ring
  rw [masked_mass hI ht,he,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hh hl.1),ap_charge N m b hI ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (ordinary_ladder h hm prop hM hI h₁ h₂ hD)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem valid_ap (h : Uniform N m q z b) (hm : 0 < m)
    (prop : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hM : ∀ p ∈ E,m.Coprime p)
    (A : Finset ℕ) (hA : A ⊆ E) (up : Bool) :
    Valid (apSet E (fun _ hp => (prop _ hp).2.1) h) A up (apRow A) := by
  intro T ht hd
  have hh := exact_ordinary h hm prop hM (I:=A.toList) A.nodup_toList
    (by simpa only [Finset.toList_toFinset] using hA) (T:=T) ht
    (by simpa only [Finset.toList_toFinset] using hd)
  rw [← product_miss A.nodup_toList,Finset.toList_toFinset] at hh
  change ChenLoghat.Dyn.sign up * (mixedMass (range N) (theta N m q z) (hitValue N) A T -
    (∏ p ∈ A, (1-g p)) * ((N:ℝ)/6/m.totient) * ∏ p ∈ T,g p) ≤
      ChenLoghat.Dyn.dot (apRate N m b) ((∏ p ∈ T,apWeight p)*(apRow A).e)
  cases up
  · simp only [ChenLoghat.Dyn.sign,Bool.false_eq_true,↓reduceIte,neg_one_mul]
    exact neg_le.mp (abs_le.mp hh).1
  simpa only [ChenLoghat.Dyn.sign,↓reduceIte,one_mul] using (abs_le.mp hh).2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem collected {v : Env} {P : Finset ℕ} {r : Row} {up : Bool} (h : Valid v P up r) :
    ChenLoghat.Dyn.sign up * (v.mass P ∅ - r.m*v.main) ≤ ChenLoghat.Dyn.dot v.rate r.e := by
  have h₀ := h ∅ (empty_subset _) (disjoint_empty_right _)
  simpa only [prod_empty,mul_one,one_mul] using h₀
end Second.Frames.Window.Deep
end
end

/- LoghatDeepMark -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Rows (rows mem_rows)
open ChenLoghat.Blend (shortPrimes flow1 shadow shadow_nonneg)
open ChenLoghat.WindowWide (kernel kernel_nonneg)
variable {t r l U : ℕ} {cap : ℝ}
set_option maxHeartbeats 2100000 in
private lemma paid_once (P : List ℕ) (hd : P.Nodup) (h3 : ∀ p ∈ P, 3 ≤ p)
    (hn : n ≤ N) (hu : ¬ q ∣ N) (hq : q ∣ n)
    (hp : ∀ p ∈ P, p ≠ q → ¬ p ∣ n) (hf : ∀ p ∈ P, ¬ p ∣ N-n) :
    retain N P = adjust P q *
      ((P.map (dropAt N n)).map (fun y => 1-y)).prod := by
  induction P with
  | nil => simp [retain,adjust]
  | cons p P ih =>
    obtain ⟨hm,hd⟩ := List.nodup_cons.mp hd
    have h₁ := h3 p (by simp)
    have he := ih hd (fun u h => h3 u (by simp [h]))
      (fun u h => hp u (by simp [h])) (fun u h => hf u (by simp [h]))
    have hr : retain N (p::P) = loss N p * retain N P := by simp [retain]
    rw [hr,he,List.map_cons,List.map_cons,List.prod_cons]
    by_cases eq : p = q
    · subst p
      rw [drop_eq h₁ hu hn,ite_eq_left hq]
      have h' := adjust_live h₁
      simp only [loss,adjust,List.mem_cons,eq_self,true_or,ite_true,
        ite_eq_right hm,ite_eq_right hu,one_mul,←mul_assoc,h']
    have ha : adjust (p::P) q = adjust P q := by simp [adjust,Ne.symm eq]
    have hl : 1 - dropAt N n p = loss N p := by
      by_cases hm : p ∣ N
      · simp [dropAt,deviation,factor,loss,hm]
      rw [drop_eq h₁ hm hn,ite_eq_right (hp p (by simp) eq),
        ite_eq_right (hf p (by simp)),loss,ite_eq_right hm,sub_zero]
    rw [ha,hl]
    ring
set_option maxHeartbeats 2100000 in
def kept (N n : ℕ) (P : List ℕ) := ∏ p ∈ P.toFinset, (1-dropAt N n p)
set_option maxHeartbeats 2100000 in
lemma kept_eq (hd : P.Nodup) :
    kept N n P = ((P.map (dropAt N n)).map (fun y => 1-y)).prod := by
  induction P with
  | nil => simp [kept]
  | cons p P ih =>
    obtain ⟨hp,hP⟩ := List.nodup_cons.mp hd
    unfold kept at *
    rw [List.toFinset_cons,prod_insert (by simpa using hp),ih hP]
    rfl
set_option maxHeartbeats 2100000 in
lemma kept_pos (h : ∀ p ∈ P, 3 ≤ p) (hn : n ≤ N) : 0 ≤ kept N n P :=
  prod_nonneg fun _ hp => sub_nonneg.mpr (drop_bounds (h _ (List.mem_toFinset.mp hp)) hn).2
set_option maxHeartbeats 2100000 in
def liveTrial (N : ℕ) (s : Finset ℕ) (P : List ℕ) (n : ℕ) :=
  if n ≤ N ∧ (N-n).Coprime (level s) then kept N n P / retain N P else 0
set_option maxHeartbeats 2100000 in
def liveBill (c : Board) (N : ℕ) (s : Finset ℕ) (P : List ℕ) (q n : ℕ) :=
  adjust P q * shadow c.window N (liveTrial N s P) n
section
variable (h : Setup c N s P U cap)
include h
set_option maxHeartbeats 2100000 in
lemma liveTrial_nonneg (n : ℕ) : 0 ≤ liveTrial N s P n := by
  unfold liveTrial
  split
  · rename_i he
    exact div_nonneg (kept_pos h.three he.1) (retain_pos N h.three).le
  exact le_rfl
set_option maxHeartbeats 2100000 in
lemma liveBill_nonneg (q n : ℕ) : 0 ≤ liveBill c N s P q n :=
  mul_nonneg (zero_le_one.trans (adjust_at_least h.three q))
    (shadow_nonneg (liveTrial_nonneg h) _ _ _)
set_option maxHeartbeats 2100000 in
lemma paid {r l t : ℕ} (ht : t ∈ rows .first N c.z)
    (hq : q ∈ c.short N) (hr : r ∈ c.long) (hl : l ∈ c.long)
    (hm : q*r*l = N-t) (hw : ChenLoghat.weight N t ≠ 0) :
    1 ≤ adjust P q * liveTrial N s P (N-t) := by
  obtain ⟨hlt,hp,_⟩ := mem_rows.mp ht
  have hU : U < t := by have := h.limit;have := (ChenLoghat.weight_support hw).1;omega
  have hd := h.unit hp hU
  have hn : ¬ q ∣ N := (mem_filter.mp hq).2.2
  have hdiv : q ∣ N-t := by rw [←hm,mul_assoc];exact dvd_mul_right _ _
  have hrp := (mem_filter.mp hr).2.1
  have hlp := (mem_filter.mp hl).2.1
  have h₁ : ∀ p ∈ P, p ≠ q → ¬ p ∣ N-t := by
    rw [←hm]
    exact isolated (fun p h' => ⟨(h.primes p h').1,
      (h.primes p h').2.2.1.trans_lt (h.long_min hr),
      (h.primes p h').2.2.1.trans_lt (h.long_min hl)⟩) (c.short_prime N q hq) hrp hlp
  have h₂ : ∀ p ∈ P, ¬ p ∣ N-(N-t) := by
    rw [Nat.sub_sub_self hlt.le]
    exact product_avoid (fun p h' => ⟨(h.primes p h').1,(h.primes p h').2.2.1.trans_lt hU⟩) hp
  rw [liveTrial,Nat.sub_sub_self hlt.le,ite_eq_left ⟨Nat.sub_le N t,hd⟩,←mul_div_assoc,
    one_le_div (retain_pos N h.three)]
  rw [kept_eq h.unique]
  exact le_of_eq (paid_once P h.unique h.three (Nat.sub_le N t) hn hdiv h₁ h₂)
set_option maxHeartbeats 2100000 in
lemma covers (hb : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (hq : q ∈ c.short N) (hr : r ∈ c.long) (hl : l ∈ c.long)
    (hm : q*r*l = N-t) (hw : ChenLoghat.weight N t ≠ 0) :
    ChenLoghat.weight N t / 4 ≤ liveBill c N s P q (N-t) := by
  obtain ⟨hlt,hp,_⟩ := mem_rows.mp ht
  have h₀ := ChenLoghat.WindowWide.weight_le c.bpos hb hlt hp
  have h₁ := paid h ht hq hr hl hm hw
  have hk := kernel_nonneg c.window.bmin.le ((↑(N-t:ℕ):ℝ)/N)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg c.bpos.le hk)
  unfold liveBill ChenLoghat.Blend.shadow
  change ChenLoghat.weight N t / 4 ≤ adjust P q *
    (c.b / 4 * kernel c.b ((↑(N-t:ℕ):ℝ)/N) * liveTrial N s P (N-t))
  linarith only [h₀,h₂]
end
end Second.Frames.Window.Deep
end
end

/- Wide57Policy -/
section
namespace ChenLoghat.Dyn
open Finset
set_option maxHeartbeats 850000 in
structure Basis (v : Env) (spec : Bool) : Prop where
  he : ∀ p ∈ v.E, 3 ≤ p
  model : Model v spec
  plain : spec = false → ∀ I⊆v.E, ∀ up, Valid v I up (apRow I)
  centered : spec = true → ∀ up, Valid v ∅ up ⟨1,1⟩
set_option maxHeartbeats 850000 in
abbrev Bank := Bool → ℕ → Ticket
set_option maxHeartbeats 850000 in
def Funded (v : Env) (P : Finset ℕ) (f : Bank) : Prop :=
  ∀ up i, Valid v P up (f up i).val
set_option maxHeartbeats 850000 in
structure Policy where
  stride : ℕ
  high : ℕ
  low : ℕ
set_option maxHeartbeats 850000 in
def initial (spec : Bool) (A : List Atom) (cut : ℕ) : Bank := fun up i =>
  if !up && decide (cut ≤ i) then Ticket.nil else
    if spec then Ticket.unit else reset up A
namespace Policy
set_option maxHeartbeats 850000 in
def choice (b : Policy) (up : Bool) (i : ℕ) :=
  ((if up then b.high else b.low) >>> (2*i)) % 4
set_option maxHeartbeats 850000 in
def regular (b : Policy) (f : Bank) (s : ℕ → Parcel)
    (up : Bool) (i k : ℕ) : Ticket :=
  nextTicket up s (fun j => f (flipAt up j) (i + b.stride*j)) k
set_option maxHeartbeats 850000 in
def pick (b : Policy) (spec : Bool) (acc : List Atom) (f : Bank)
    (s : ℕ → Parcel) (up : Bool) (i mode : ℕ) : Ticket :=
  if mode=3 ∧ spec=false then reset up acc else
    if up then b.regular f s true i (if mode=0 then 0 else if mode=1 then 2 else 4)
    else if mode=0 then Ticket.nil else b.regular f s false i (if mode=1 then 1 else 3)
set_option maxHeartbeats 850000 in
def update (b : Policy) (spec : Bool) (acc : List Atom) (f : Bank) (s : ℕ → Parcel) :
    Bank := fun up i => b.pick spec acc f s up i (b.choice up i)
end Policy
variable {v : Env} {spec : Bool}
set_option maxHeartbeats 850000 in
theorem initial_funded (hv : Basis v spec) {A : List Atom} (ha : SoundAtoms A)
    (hs : mask A ⊆ v.E) (hsp : spec=true → A=[]) (cut : ℕ) :
    Funded v (mask A) (initial spec A cut) := by
  intro up i
  unfold initial
  split
  · rename_i hu
    have hu' : up=false := by cases up <;> simp_all
    rw [hu',Ticket.val_nil]
    exact valid_zero v hs
  split
  · rename_i he
    rw [Ticket.val_unit,hsp he,mask_nil]
    exact hv.centered he up
  rename_i h
  exact reset_valid ha hv.he (hv.plain (Bool.eq_false_iff.mpr h) _ hs _)
set_option maxHeartbeats 850000 in
theorem update_funded (hv : Basis v spec) {A B : List Atom} {f : Bank}
    (h₀ : SoundAtoms (A++B)) (hs : mask (A++B) ⊆ v.E)
    (hf : Funded v (mask A) f) (b : Policy) {s : ℕ → Parcel}
    (ht : ∀ j, (s j).Covers (coeff v (B.map Atom.p) j)) :
    Funded v (mask (A++B)) (b.update spec (A++B) f s) := by
  have hsplit := h₀.1
  rw [List.map_append,List.nodup_append] at hsplit
  have hmem := hs
  rw [mask_append] at hmem
  have ht₀ : Site v (mask A) (B.map Atom.p) := by
    refine ⟨hsplit.2.1,fun _ h => hmem (mem_union_left _ h),?_⟩
    intro p hp
    have hp' : p∈mask B := List.mem_toFinset.mpr hp
    exact ⟨hmem (mem_union_right _ hp'),fun h => hsplit.2.2 p (List.mem_toFinset.mp h) p hp rfl⟩
  intro up i
  have hr (flag : Bool) (n : ℕ) (h : flipAt flag n = true) :
      Valid v (mask (A++B)) flag (b.regular f s flag i n).val := by
    rw [mask_append]
    exact valid_next (r:=fun j => f (flipAt flag j) (i + b.stride*j)) hv.he ht₀ ht h
      (fun j _ => hf (flipAt flag j) (i+b.stride*j))
  unfold Policy.update Policy.pick
  split
  · rename_i h
    exact reset_valid h₀ hv.he (hv.plain h.2 _ hs _)
  cases up with
  | true =>
    simp only [ite_true]
    apply hr
    split_ifs <;> rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    split
    · rw [Ticket.val_nil]
      exact valid_zero v hs
    apply hr
    split_ifs <;> rfl
end ChenLoghat.Dyn
end

/- Wide57Cache -/
section
namespace ChenLoghat.Dyn
open Finset
set_option maxHeartbeats 800000 in
def memo : ℕ → Bank → Bank
  | 0, f => fun s _ => f s 0
  | j+1, f => fun s i =>
    if i % 2 = 0 then memo j (fun b n => f b (2*n)) s (i/2)
    else memo j (fun b n => f b (2*n+1)) s (i/2)
variable {v : Env} {P : Finset ℕ} {f : Bank} {spec : Bool}
set_option maxHeartbeats 800000 in
theorem Funded.memoized (h : Funded v P f) (k : ℕ) : Funded v P (memo k f) := by
  induction k generalizing f with
  | zero => exact fun s _ => h s 0
  | succ k ih =>
    intro s i
    rw [memo]
    dsimp only
    split
    · exact ih (f:=fun b n => f b (2*n)) (fun b n => h b (2*n)) s (i/2)
    · exact ih (f:=fun b n => f b (2*n+1)) (fun b n => h b (2*n+1)) s (i/2)
set_option maxHeartbeats 800000 in
def Policy.cache (b : Policy) (spec : Bool) (acc : List Atom) (f : Bank)
    (s : ℕ → Parcel) : Bank := memo 8 (b.update spec acc f s)
set_option maxHeartbeats 800000 in
lemma Funded.next {A B : List Atom} (hf : Funded v (mask A) f)
    (hv : Basis v spec) (h₀ : SoundAtoms (A++B)) (hs : mask (A++B) ⊆ v.E)
    (b : Policy) {s : ℕ → Parcel} (ht : ∀ j, (s j).Covers (coeff v (B.map Atom.p) j)) :
    Funded v (mask (A++B)) (b.cache spec (A++B) f s) :=
  (update_funded hv h₀ hs hf b ht).memoized _
set_option maxHeartbeats 800000 in
def NatJet.check (x y : NatJet) : Bool := x.a==y.a && x.b==y.b && x.c==y.c
set_option maxHeartbeats 800000 in
theorem NatJet.eq_of_check {x y : NatJet} (h : x.check y = true) : x=y := by
  cases x; cases y; simpa only [NatJet.check,Bool.and_eq_true,beq_iff_eq,NatJet.mk.injEq,
    and_assoc] using h
set_option maxHeartbeats 800000 in
def NatLoad.check (x y : NatLoad) : Bool := x.left.check y.left && x.right.check y.right
set_option maxHeartbeats 800000 in
theorem NatLoad.eq_of_check {x y : NatLoad} (h : x.check y = true) : x=y := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := h
  cases x; cases y
  rw [NatLoad.mk.injEq]
  exact ⟨NatJet.eq_of_check a,NatJet.eq_of_check b⟩
set_option maxHeartbeats 800000 in
def Ticket.check (x y : Ticket) : Bool := x.m==y.m && x.e.check y.e
set_option maxHeartbeats 800000 in
theorem Ticket.eq_of_check {x y : Ticket} (h : x.check y = true) : x=y := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨a,b⟩ := h
  cases x; cases y
  rw [Ticket.mk.injEq]
  exact ⟨a,NatLoad.eq_of_check b⟩
set_option maxHeartbeats 800000 in
def Parcel.check (x y : Parcel) : Bool := x.lo==y.lo && x.hi==y.hi && x.e.check y.e
set_option maxHeartbeats 800000 in
theorem Parcel.eq_of_check {x y : Parcel} (h : x.check y = true) : x=y := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨a,b⟩ := h
  obtain ⟨a,c⟩ := a
  cases x; cases y
  rw [Parcel.mk.injEq]
  exact ⟨a,c,NatLoad.eq_of_check b⟩
end ChenLoghat.Dyn
end

/- Wide57PriceCore -/
section
namespace ChenLoghat.Dyn
set_option maxHeartbeats 750000 in
def Upper (lo : ℕ) (x : Ticket) (a b c : ℕ) : Prop :=
  x.m * 10^10 ≤ lo*a ∧
  4583*x.e.left.a*10^10 ≤ 10000*lo*b ∧
  4583*x.e.left.b*10^10 ≤ 10000*lo*c + 3700*x.e.left.a*10^10
set_option maxHeartbeats 750000 in
def Lower (lo hi : ℕ) (x : Ticket) (a d : ℕ) : Prop :=
  a*hi ≤ x.m*10^6 ∧
  740*x.e.left.a + 4583*x.e.left.b + 5000*unit57 ≤ 10000*lo*d
variable {lo hi a b c d : ℕ} {x : Ticket} {V : ℝ}
set_option maxHeartbeats 750000 in
theorem Upper.real (h : Upper lo x a b c) (hl : read57 lo ≤ V) :
    x.val.m ≤ V*((a:ℝ)/10000000000) ∧
    0.4583*(x.val.e false).a ≤ V*((b:ℝ)/10000000000) ∧
    0.4583*(x.val.e false).b - 0.37*(x.val.e false).a ≤ V*((c:ℝ)/10000000000) := by
  have h₁ : (x.m:ℝ)*10^10 ≤ lo*(a:ℝ) := by exact_mod_cast h.1
  have h₂ : 4583*(x.e.left.a:ℝ)*10^10 ≤ 10000*lo*(b:ℝ) := by exact_mod_cast h.2.1
  have h₃ : 4583*(x.e.left.b:ℝ)*10^10 ≤ 10000*lo*(c:ℝ)+3700*x.e.left.a*10^10 := by
    exact_mod_cast h.2.2
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity)),
    le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity)),
    le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))⟩
  all_goals norm_num [Ticket.val,NatLoad.val,NatJet.val,read57,unit57]
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
set_option maxHeartbeats 750000 in
theorem Lower.real (h : Lower lo hi x a d) (hl : read57 lo ≤ V) (hh : V ≤ read57 hi) :
    V*((a:ℝ)/1000000) ≤ x.val.m ∧
      0.074*(x.val.e false).a + 0.4583*(x.val.e false).b + 0.5 ≤ V*d := by
  have h₁ : (a:ℝ)*hi ≤ x.m*(10:ℝ)^6 := by exact_mod_cast h.1
  have h₂ : 740*(x.e.left.a:ℝ)+4583*x.e.left.b+5000*unit57 ≤ 10000*lo*(d:ℝ) := by
    exact_mod_cast h.2
  refine ⟨le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) ?_,
    le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))⟩
  all_goals norm_num [Ticket.val,NatLoad.val,NatJet.val,read57,unit57] at *
  · linarith only [h₁]
  · linarith only [h₂]
end ChenLoghat.Dyn
end

/- LoghatDeepPlain -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board}
open ChenLoghat (Uniform theta tower)
open ChenLoghat.Wide (Cover)
open ChenLoghat.Dyn (Env Basis Valid Row)
variable {m n : ℕ} {z b : ℝ} {E T : Finset ℕ} {r : Row} {up : Bool}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem exact_basis (h : Uniform N m q z b) (hm : 0 < m)
    (prop : ∀ p ∈ E, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hM : ∀ p ∈ E,m.Coprime p) :
    Basis (apSet E (fun _ hp => (prop _ hp).2.1) h) false :=
  ⟨fun _ hp => (prop _ hp).2.1,rfl,fun _ => valid_ap h hm prop hM,by simp⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def PlainRow (E : Finset ℕ) (up : Bool) (r : Row) : Prop :=
  ∀ w : Env, w.E = E → Basis w false → Valid w E up r
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma real_plain (h : Uniform N m q z b) (hm : 0 < m)
    (F : Cover z P) (hM : ∀ p ∈ P,m.Coprime p)
    (G : PlainRow P.toFinset up r) :
    ChenLoghat.Dyn.sign up * (retain N P * tower N m q z P - r.m*((N:ℝ)/6/m.totient)) ≤
      √N * ((0.4583*log m+b)*(r.e false).a + 0.4583*(r.e false).b) := by
  have hp : ∀ p ∈ P.toFinset, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z :=
    fun p h => (F.exact_mask _).mp (List.mem_toFinset.mp h)
  have hc := exact_basis h hm hp (fun p ht => hM _ (List.mem_toFinset.mp ht))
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma retain_equal (F : Cover z P) (N : ℕ) : retain N P * V N z = v P := by
  rw [mul_comm, ← F.full, prob_retain N F.nodup]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma retain_strict (F : Cover z P) (N : ℕ) : 0 < retain N P :=
  retain_pos N (fun p hp => ((F.exact_mask p).mp hp).2.1)
end Second.Frames.Window.Deep
end
end

/- Wide57Slab -/
section
namespace ChenLoghat.Dyn
set_option maxHeartbeats 850000 in
structure Slab where
  a : Parcel
  b : Parcel
  c : Parcel
  d : Parcel
namespace Slab
set_option maxHeartbeats 850000 in
def nil : Slab := ⟨Parcel.nil,Parcel.nil,Parcel.nil,Parcel.nil⟩
set_option maxHeartbeats 850000 in
def push (x : Parcel) (q : Slab) : Slab :=
  ⟨q.a.plus (x.times Parcel.unit), q.b.plus (x.times q.a),
   q.c.plus (x.times q.b), q.d.plus (x.times q.c)⟩
set_option maxHeartbeats 850000 in
def fold (spec : Bool) (A : List Atom) (seed : Slab) : Slab :=
  A.foldr (fun a q => push (Parcel.single spec a) q) seed
set_option maxHeartbeats 850000 in
def check (x y : Slab) : Bool :=
  x.a.check y.a && x.b.check y.b && x.c.check y.c && x.d.check y.d
set_option maxHeartbeats 850000 in
theorem eq_of_check {x y : Slab} (h : x.check y = true) : x=y := by
  simp only [check,Bool.and_eq_true] at h
  cases x;cases y
  rw [Slab.mk.injEq]
  exact ⟨Parcel.eq_of_check h.1.1.1,Parcel.eq_of_check h.1.1.2,
    Parcel.eq_of_check h.1.2,Parcel.eq_of_check h.2⟩
set_option maxHeartbeats 850000 in
lemma fold_append (spec : Bool) (A B : List Atom) (x : Slab) :
    fold spec (A++B) x = fold spec A (fold spec B x) := by
  simp [fold]
set_option maxHeartbeats 850000 in
def entries (spec : Bool) (A : List Atom) (q : Slab) : ℕ → Parcel
  | 0 => Parcel.unit
  | 1 => q.a
  | 2 => q.b
  | 3 => q.c
  | 4 => q.d
  | k+5 => series spec A (k+5)
set_option maxHeartbeats 850000 in
theorem entries_correct (spec : Bool) (A : List Atom) (q : Slab)
    (hq : fold spec A nil=q) (j : ℕ) :
    entries spec A q j = series spec A j := by
  subst q
  induction A generalizing j with
  | nil => match j with
    | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
  | cons a A ih =>
    have h₁ := ih 1
    have h₂ := ih 2
    have h₃ := ih 3
    have h₄ := ih 4
    change (fold spec A nil).a = _ at h₁
    change (fold spec A nil).b = _ at h₂
    change (fold spec A nil).c = _ at h₃
    change (fold spec A nil).d = _ at h₄
    match j with
    | 0 | _+5 => rfl
    | 1 => change (fold spec A nil).a.plus _ = _; rw [h₁,show series spec (a::A) 1=(series spec A 1).plus ((Parcel.single spec a).times (series spec A 0)) from rfl,show series spec A 0 = Parcel.unit by cases A <;> rfl]
    | 2 =>
      change (fold spec A nil).b.plus ((Parcel.single spec a).times (fold spec A nil).a) = _
      rw [h₁,h₂];rfl
    | 3 =>
      change (fold spec A nil).c.plus ((Parcel.single spec a).times (fold spec A nil).b) = _
      rw [h₂,h₃];rfl
    | 4 =>
      change (fold spec A nil).d.plus ((Parcel.single spec a).times (fold spec A nil).c) = _
      rw [h₃,h₄];rfl
end Slab
variable {v : Env} {A B : List Atom} {f : Bank} {spec : Bool}
set_option maxHeartbeats 850000 in
theorem Funded.charge (hf : Funded v (mask A) f)
    (hv : Basis v spec) (h₀ : SoundAtoms (A++B)) (hs : mask (A++B) ⊆ v.E)
    (b : Policy) {q : Slab} (hq : Slab.fold spec B Slab.nil=q) :
    Funded v (mask (A++B)) (b.cache spec (A++B) f (Slab.entries spec B q)) := by
  apply hf.next hv h₀ hs
  intro j
  rw [Slab.entries_correct _ _ _ hq]
  apply series_sound hv.model
  intro a ha
  have h : a∈A++B := List.mem_append_right _ ha
  exact ⟨h₀.2 a h,hs (mask_mem.mpr ⟨a,h,rfl⟩)⟩
end ChenLoghat.Dyn
end

/- Wide57Chain -/
section
namespace ChenLoghat.Dyn
def Follows (spec : Bool) (L U : ℕ) (f : Bank) : Prop :=
  ∀ v : Env, Basis v spec → mask (atomBand L U) ⊆ v.E →
    Funded v (mask (atomBand L U)) f
theorem Follows.start (spec : Bool) (L U cut : ℕ) (h : spec=true → L=U) :
    Follows spec L U (initial spec (atomBand L U) cut) := by
  intro v hv hs
  apply initial_funded hv (atomBand_sound _ _) hs
  intro ht
  have he := h ht
  subst U
  have ha := atomBand_split (A:=L) (I:=L) (J:=L) le_rfl le_rfl
  have hb := congrArg List.length ha
  rw [List.length_append] at hb
  exact List.length_eq_zero_iff.mp (by omega)
variable {spec : Bool} {L A B : ℕ} {f : Bank}
theorem Follows.step (h : Follows spec L A f) (ha : L ≤ A) (hb : A ≤ B)
    (b : Policy) {q : Slab} (hq : Slab.fold spec (atomBand A B) Slab.nil=q) :
    Follows spec L B (b.cache spec (atomBand L B) f (Slab.entries spec (atomBand A B) q)) := by
  intro v hv hs
  have h₀ := atomBand_sound L B
  rw [atomBand_split ha hb] at hs h₀ ⊢
  have hs' := hs
  rw [mask_append] at hs'
  have hh := h v hv (fun _ hx => hs' (Finset.mem_union_left _ hx))
  exact hh.charge hv h₀ hs b hq
theorem Follows.entry (h : Follows spec L A f) {v : Env} (hv : Basis v spec)
    (he : v.E = mask (atomBand L A)) {i : ℕ} {up : Bool} {x : Ticket}
    (hc : (f up i).check x = true) : Valid v v.E up x.val := by
  rw [he,←Ticket.eq_of_check hc]
  exact h v hv (by rw [he]) up i
end ChenLoghat.Dyn
end

/- LoghatDeepBudget -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board}
open ChenLoghat (Uniform theta tower hS hS_inactive start_size rho)
open ChenLoghat.Wide (Cover large_upper unused_plain unused_marked gross_eq)
open ChenLoghat.Wide.Allowance (Line)
open ChenLoghat.Dyn (Ticket Lower Upper read57)
variable {m n : ℕ} {z : ℝ} {x : Ticket} {lo hi a d' : ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma marked_prime (F : Cover z P) (hp : q.Prime) (hzq : z < q)
    (he : m=q ∨ m=q^2) : ∀ p ∈ P,m.Coprime p := by
  intro p hh
  obtain ⟨hpr,_,hb⟩ := (F.exact_mask p).mp hh
  have hcp := hp.coprime_iff_not_dvd.mpr (show ¬q ∣ p from fun h =>
    (hb.trans_lt hzq).not_ge (Nat.cast_le.mpr (Nat.le_of_dvd hpr.pos h)))
  rcases he with rfl|rfl
  · exact hcp
  exact hcp.pow_left 2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma balance_normal {u w : ℝ} (F : Cover z P) (hn : 0 < N) :
    retain N P * (B .first N z * (u + rho N * w)) =
      v P * u * ((N:ℝ)/6) + √N * (v P * w) := by
  rw [mul_add (B .first _ _), ← mul_assoc (B .first _ _) (rho N),gross_eq hn, B,← retain_equal F N]
  ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem PlainRow.pays {t : Line} (F : Cover z P)
    (h : PlainRow P.toFinset true x.val)
    (hc : Upper lo x t.base t.slope t.cost)
    (hv : read57 lo ≤ v P) : t.pays z := by
  intro N q m hl hz hp hq hzq ha he
  have hn := start_size hl
  have hm : 11 ≤ m := by rcases he with rfl|rfl <;> nlinarith
  by_cases hu : N.Coprime m
  · have hdiv : q ∣ m := by rcases he with e|e <;> simp [e]
    have hw := real_plain (unused_marked hl hz hp hq ha he hu) (by omega) F
      (marked_prime F hp hzq he) h
    simp only [ChenLoghat.Dyn.sign,↓reduceIte,one_mul] at hw
    obtain ⟨h₁,h₂,h₃⟩ := hc.real hv
    have hM := mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ (N:ℝ)/6/m.totient by positivity)
    have hW : (0.4583*log m + -0.37)*(x.val.e false).a + 0.4583*(x.val.e false).b ≤
        v P * (((t.slope:ℝ)*log m+t.cost)/10000000000) := by
      linarith only [mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg m),h₃]
    apply (large_upper hl hz hdiv F (List.Subset.refl P)).trans
    apply le_of_mul_le_mul_left _ (retain_strict F N)
    rw [balance_normal F (by omega)]
    refine (sub_le_iff_le_add'.mp hw).trans (add_le_add (hM.trans_eq ?_)
      (mul_le_mul_of_nonneg_left hW (sqrt_nonneg (N:ℝ))))
    ring
  rw [hS_inactive hu]
  apply mul_nonneg (B_pos (by omega) _ _).le
  have := log_natCast_nonneg m
  unfold rho
  positivity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem PlainRow.gross (F : Cover z P)
    (h : PlainRow P.toFinset false x.val)
    (hc : Lower lo hi x a d') (hl : read57 lo ≤ v P) (hu : v P ≤ read57 hi)
    (he : Even N) (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8)) :
    B .first N z * ((a:ℝ)/1000000 - rho N * d') ≤ hS N z 1 := by
  have hn := start_size hL
  have hw := real_plain (unused_plain hL hz) (by decide) F (fun _ _ => Nat.coprime_one_left _) h
  norm_num only [ChenLoghat.Dyn.sign,Bool.false_eq_true,ite_false,neg_one_mul,
    Nat.totient_one,Nat.cast_one,div_one,log_one,mul_zero,zero_add] at hw
  obtain ⟨h₁,h₂⟩ := hc.real hl hu
  have ht := retain_one N (I:=P) (fun p hp => ((F.exact_mask p).mp hp).2.1)
  apply le_trans _ (ChenLoghat.Wide.Mixed.broad_lower_half F he hn hL)
  apply le_of_mul_le_mul_left _ (retain_strict F N)
  rw [sub_eq_add_neg, ← mul_neg, balance_normal F (by omega)]
  linarith only [hw,mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ (N:ℝ)/6 by positivity),
    mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right ht (sqrt_nonneg (N:ℝ))]
end Second.Frames.Window.Deep
end
end

/- LoghatDeepTail -/
section
noncomputable section
namespace ChenLoghat.Rough
open Real Finset SpectralChen.Intervals.Rows
variable {Q : ℕ}
set_option maxHeartbeats 1800000 in
lemma reciprocals_from (hQ : 12000 ≤ Q) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ Q ≤ p) :
    (∑ p ∈ S, (1:ℝ)/(p:ℝ)^2) ≤ 48/(210*((Q:ℝ)-210)) := by
  have hm (p : ℕ) (hp : p ∈ S) : p % 210 ∈ R := R_mem (hs p hp).1 (by have := (hs p hp).2; omega)
  rw [←sum_fiberwise_of_maps_to hm]
  have hh (r : ℕ) (_ : r ∈ R) := reciprocal _ (split_space S r) (by omega : 210 < Q)
    (fun p hp => (hs p (mem_filter.mp hp).1).2)
  simpa only [sum_const,R_card,nsmul_eq_mul,Nat.cast_ofNat,mul_one_div] using sum_le_sum hh
namespace Zone
set_option maxHeartbeats 1800000 in
def tailU (a : Zone) (Q : ℕ) : ℝ :=
  6*a.H*8/15 * (0.17*(48/(210*((Q:ℝ)-210))) +
    4.2 * (48/(210*a.s) + 48/(a.s:ℝ)^2))
variable {a : Zone} {N : ℕ}
set_option maxHeartbeats 1800000 in
lemma tailU_prices (hQ : 12000 ≤ Q) {S : Finset ℕ} (hs : 0 < a.s) (hn : a.s^2 ≤ N)
    (hh : ∀ q ∈ S, Nat.Prime q ∧ Q ≤ q ∧ q^2 < N) :
    (∑ q ∈ S, uprice .six N q a.H) ≤ a.tailU Q := by
  have he (q : ℕ) : uprice .six N q a.H =
      6*a.H*8/15 * (0.17*(1/(q:ℝ)^2)+4.2*(1/(N:ℝ))) := by
    norm_num only [uprice,Mode.period,Mode.den,Mode.rate,Mode.err,Nat.cast_ofNat]
    ring
  rw [sum_congr rfl (fun q _ => he q),←mul_sum,sum_add_distrib,←mul_sum,
      sum_const,nsmul_eq_mul,tailU]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add (mul_le_mul_of_nonneg_left (reciprocals_from hQ S
    (fun p hp => ⟨(hh p hp).1,(hh p hp).2.1⟩)) (by norm_num)) ?_
  rw [mul_left_comm, mul_one_div]
  exact mul_le_mul_of_nonneg_left (count_over_N hs hn (fun p hp => ⟨(hh p hp).1, le_trans hQ (hh p hp).2.1,(hh p hp).2.2⟩)) (by norm_num)
set_option maxHeartbeats 1800000 in
lemma tailU_bill (hQ : 12000 ≤ Q) {S : Finset ℕ} (hs : 0 < a.s) (hn : a.s^2 ≤ N)
    (h4 : 4 ≤ N) (hu : log N ≤ a.H)
    (hh : ∀ q ∈ S, Nat.Prime q ∧ Q ≤ q) :
    (∑ q ∈ S, Square.mulCharge q*hS N (exp (38/16)) (sq q)) ≤ B .first N (exp (38/16)) * a.tailU Q := by
  let T := S.filter (fun q => q^2 < N)
  have ht (q : ℕ) (hq : q ∈ T) : Nat.Prime q ∧ Q ≤ q ∧ q^2 < N := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    exact ⟨(hh q h1).1,(hh q h1).2,h2⟩
  have hz (q : ℕ) (hq : q ∈ S) (he : q ∉ T) :
      Square.mulCharge q * hS N (exp (38/16)) (sq q) = 0 := by
    have hl : N ≤ q^2 := not_lt.mp (fun h => he (mem_filter.mpr ⟨hq,h⟩))
    rw [Square.above hl,mul_zero]
  rw [←sum_subset (filter_subset _ S) hz]
  have he (q : ℕ) (hq : q ∈ T) : Square.mulCharge q*hS N (exp (38/16)) (sq q) ≤
      B .first N (exp (38/16)) * uprice .six N q a.H := by
    obtain ⟨hp,hb,_⟩ := ht q hq
    rw [Square.mulCharge,ite_eq_right (by omega : ¬q<587),one_mul]
    exact upper .six hp (by omega) (by omega) hu
  refine (sum_le_sum he).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (tailU_prices hQ hs hn ht) (B_pos h4 .first (exp (38/16))).le
end Zone
variable {N : ℕ} {z y : ℝ}
set_option maxHeartbeats 1800000 in
def beyondU (H : ℕ) : Zone := ⟨H,10000000000,1000000000,0,0,0,0,0⟩
open SpectralChen.Resolvent (v g g_pos)
open Wide (Cover)
open Second.Frames.Window (retain loss loss_pos)
open Second.Frames.Window.Deep (retain_equal)
set_option maxHeartbeats 1800000 in
lemma retain_prod (N : ℕ) {P : List ℕ} (h : P.Nodup) :
    ∏ p ∈ P.toFinset,Second.Frames.Window.loss N p = retain N P := by
  induction P with
  | nil => simp [retain]
  | cons p P ih =>
    obtain ⟨hp,hd⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,prod_insert (by simpa using hp),ih hd]
    rfl
set_option maxHeartbeats 1800000 in
lemma retain_drop {P : List ℕ} (h : Cover z P) (hz : (exp (38/16)) ≤ z) (N : ℕ) :
    retain N P ≤ retain N (maskList 2) := by
  have hh : (maskList 2).toFinset ⊆ P.toFinset := by
    intro p hp
    obtain ⟨a,b,d⟩ := (exact_mask p).mp (List.mem_toFinset.mp hp)
    exact List.mem_toFinset.mpr ((h.exact_mask p).mpr ⟨a,b,d.trans hz⟩)
  have h3 : ∀ p ∈ P.toFinset,3 ≤ p :=
    fun p hp => ((h.exact_mask p).mp (List.mem_toFinset.mp hp)).2.1
  rw [←retain_prod N h.nodup,←retain_prod N (mask_ok 2).1,
    ←prod_sdiff hh (f:=Second.Frames.Window.loss N)]
  refine mul_le_of_le_one_left (prod_nonneg fun _ hp => (Second.Frames.Window.loss_pos N (h3 _ (hh hp))).le) ?_
  apply prod_le_one₀ (fun p hp => (Second.Frames.Window.loss_pos N (h3 p (mem_sdiff.mp hp).1)).le)
  intro p hp
  unfold Second.Frames.Window.loss
  split
  · exact sub_le_self _ (g_pos (h3 p (mem_sdiff.mp hp).1)).1.le
  exact le_rfl
set_option maxHeartbeats 1800000 in
theorem density_ratio {P : List ℕ} (h : Cover z P) (hz : (exp (38/16)) ≤ z) (N : ℕ) :
    v P * B .first N (exp (38/16)) ≤ (5/16) * B .first N z := by
  have f : Cover Z₀ (maskList 2) := ⟨(mask_ok 2).1,exact_mask⟩
  have hw := mul_le_mul_of_nonneg_right (retain_drop h hz N)
    (mul_nonneg (mul_nonneg (V_pos N z).le (V_pos N Z₀).le) (Nat.cast_nonneg (α:=ℝ) N))
  change v P * B .first N Z₀ ≤ (5/16) * B .first N z
  rw [← v_full,← retain_equal h N,← retain_equal f N,B,B]
  linarith only [hw]
set_option maxHeartbeats 1800000 in
theorem beyond_squares {P : List ℕ} {H : ℕ} {m : ℝ}
    (hQ : 12000 ≤ Q) (h : Cover z P)
    (hl : 46 ≤ log N) (hu : log N ≤ (H:ℝ))
    (hz : (exp (38/16)) ≤ z) (hy : (Q:ℝ) ≤ y+1)
    (ht : (5/16)*(beyondU H).tailU Q ≤ v P*m) :
    Amount N Q z y ≤ m*B .first N z := by
  let a := beyondU H
  have hb : 100000000*a.b ≤ N :=
    below (l:=46) (by norm_num; exact hl) (by decide) (by norm_num [a,beyondU])
  have hn : 4 ≤ N := (by norm_num [a,beyondU] : 4 ≤ 100000000*a.b).trans hb
  have hs : a.s^2 ≤ N := (by norm_num [a,beyondU] : a.s^2 ≤ 100000000*a.b).trans hb
  have hh := Zone.tailU_bill (a:=a) (S:=(outer N (exp (38/16))).filter fun q => Q ≤ q) hQ
    (by norm_num [a,beyondU]) hs hn hu (fun _ hq =>
      ⟨(mem_filter.mp (mem_filter.mp hq).1).2.1,(mem_filter.mp hq).2⟩)
  refine (both_ge hz N Q y).trans ((combine_cut (by omega : 587 ≤ Q) le_rfl hy).trans ?_)
  have hq : ∀ q ∈ (outer N (exp (38/16))).filter (fun q => Q ≤ q), chargeAt Q q = Square.mulCharge q := by
    intro q hq
    have := (mem_filter.mp hq).2
    rw [chargeAt,Square.mulCharge,ite_eq_right (by omega : ¬q<Q),ite_eq_right (by omega : ¬q<587)]
  rw [sum_congr rfl (fun q h => congrArg (· * hS N (exp (38/16)) (sq q)) (hq q h))]
  have htail : 0 ≤ a.tailU Q := by
    have hd : (210:ℝ) < Q := by exact_mod_cast (show 210 < Q by omega)
    unfold Zone.tailU
    positivity
  refine hh.trans ?_
  apply le_of_mul_le_mul_left _ h.positive
  have hx := mul_le_mul_of_nonneg_right (density_ratio h hz N) htail
  have ht' : (5/16)*a.tailU Q ≤ v P*m := ht
  linarith only [hx,mul_le_mul_of_nonneg_right ht' (B_pos hn .first z).le]
end ChenLoghat.Rough
end
end

/- Wide57Menu -/
section
namespace ChenLoghat.Dyn
open ChenLoghat.Wide.Allowance
open SpectralChen.Resolvent (g)
set_option maxHeartbeats 750000 in
def Plain (E : Finset ℕ) (up : Bool) (r : Row) :=
  ∀ w : Env, w.E = E → Basis w false → Valid w E up r
set_option maxHeartbeats 750000 in
def Spectral (E : Finset ℕ) (r : Row) :=
  ∀ w : Env, w.E = E → Basis w true → Valid w E true r
set_option maxHeartbeats 750000 in
structure Bid where
  idx : ℕ
  ticket : Ticket
  line : Line
set_option maxHeartbeats 750000 in
def Bid.check (f : Bank) (lo : ℕ) (b : Bid) : Bool :=
  (f true b.idx).check b.ticket &&
    decide (b.ticket.m*10^10 ≤ lo*b.line.base ∧
      4583*b.ticket.e.left.a*10^10 ≤ 10000*lo*b.line.slope ∧
      4583*b.ticket.e.left.b*10^10 ≤ 10000*lo*b.line.cost + 3700*b.ticket.e.left.a*10^10)
set_option maxHeartbeats 750000 in
def Bid.atIndex (x : Bid) (xs : List Bid) (i : ℕ) : Bid :=
  xs[i]?.getD x
set_option maxHeartbeats 750000 in
def Bid.book (first : ℕ) (x : Bid) (xs : List Bid) : Plan :=
  ⟨first,fun i => (x.atIndex xs i).line⟩
variable {A i lo hi a d : ℕ} {f : Bank} {x : Ticket}
set_option maxHeartbeats 750000 in
theorem Follows.plain (h : Follows false 2 A f) {up : Bool}
    (hc : (f up i).check x = true) : Plain (mask (oddList A)) up x.val := by
  intro v he hv
  rw [←he]
  exact h.entry hv he hc
set_option maxHeartbeats 750000 in
theorem Follows.spectral (h : Follows true 7 A f)
    (hc : (f true i).check x = true) : Spectral (mask (atomBand 7 A)) x.val := by
  intro v he hv
  rw [←he]
  exact h.entry hv he hc
set_option maxHeartbeats 750000 in
theorem Follows.upper (h : Follows false 2 A f) {r : Bid} {l : List Bid}
    (h₀ : Bid.check f lo r = true) (h₁ : l.all (Bid.check f lo) = true)
    (first i : ℕ) :
    ∃ x : Ticket, Plain (mask (oddList A)) true x.val ∧
      Upper lo x ((r.book first l).menu i).base ((r.book first l).menu i).slope
        ((r.book first l).menu i).cost := by
  have hc : Bid.check f lo (r.atIndex l i) = true := by
    unfold Bid.atIndex
    cases he : l[i]? with
    | none => exact h₀
    | some b => exact List.all_eq_true.mp h₁ b (List.mem_of_getElem? he)
  rw [Bid.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨_,h.plain hc.1,hc.2⟩
set_option maxHeartbeats 750000 in
theorem Follows.lower (h : Follows false 2 A f)
    (hc : (f false i).check x = true)
    (hp : x.m*10^6 ≥ a*hi ∧
      740*x.e.left.a + 4583*x.e.left.b + 5000*unit57 ≤ 10000*lo*d) :
    ∃ x : Ticket, Plain (mask (oddList A)) false x.val ∧ Lower lo hi x a d :=
  ⟨x,h.plain hc,hp⟩
set_option maxHeartbeats 750000 in
theorem norm_cert {L : ℕ} (hc : normLo (atomBand L A) = lo ∧ normHi (atomBand L A) = hi) :
    read57 lo ≤ (∏ p ∈ mask (atomBand L A), (1-g p)) ∧
    (∏ p ∈ mask (atomBand L A), (1-g p)) ≤ read57 hi := by
  rw [←hc.1,←hc.2]
  exact norm_interval (atomBand_sound _ _)
end ChenLoghat.Dyn
end

/- Wide57Book -/
section
namespace ChenLoghat.Dyn
open ChenLoghat.Wide.Allowance
def Witness := ℕ × Ticket
def testBook (f : Bank) (lo : ℕ) (w : Plan) (l : List Witness) (i : ℕ) :=
  let r : ℕ × Ticket := (l[i]?).getD (0,Ticket.nil)
  Bid.check f lo ⟨r.1,r.2,w.menu i⟩
theorem Follows.book {U lo n : ℕ} {f : Bank} {w : Plan} {l : List Witness}
    (h : Follows false 2 U f)
    (tail : ∀ j : ℕ, w.menu (j+n) = w.menu n)
    (hc : ∀ i : Fin (n+1), testBook f lo w l i = true)
    (i : ℕ) :
    ∃ x : Ticket, Plain (mask (oddList U)) true x.val ∧
      Upper lo x (w.menu i).base (w.menu i).slope (w.menu i).cost := by
  have step (j : ℕ) (hj : j ≤ n) :
      ∃ x : Ticket, Plain (mask (oddList U)) true x.val ∧
        Upper lo x (w.menu j).base (w.menu j).slope (w.menu j).cost := by
    have ht := hc ⟨j, Nat.lt_succ_of_le hj⟩
    simp only [testBook,Bid.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ⟨_,h.plain ht.1,ht.2⟩
  rcases le_total i n with h|h
  · exact step i h
  rw [← Nat.sub_add_cancel h,tail]
  exact step n le_rfl
end ChenLoghat.Dyn
end

/- CutKernelSlabJoin -/
section
namespace ChenLoghat.Dyn
theorem slab_join {a i b : ℕ} {spec : Bool} {x y : Slab}
    (h : Slab.fold spec (atomBand i b) Slab.nil = y)
    (hk : (decide (a ≤ i ∧ i ≤ b) &&
      (Slab.fold spec (atomBand a i) y).check x) = true) :
    Slab.fold spec (atomBand a b) Slab.nil = x := by
  obtain ⟨hl,hq⟩ := (Bool.and_eq_true _ _).mp hk
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true hl
  rw [atomBand_split h₁ h₂,Slab.fold_append,h]
  exact Slab.eq_of_check hq
end ChenLoghat.Dyn
end

/- CutKernelSlabsEarly -/
section
namespace ChenLoghat.Dyn
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS12 : Slab := ⟨⟨100000000000,100000000000,⟨⟨1100000000000,2397895272807,5749901739351⟩,⟨401511344578,722992627862,1733660604625⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS12_ok : Slab.fold true (atomBand 7 12) Slab.nil = slabS12 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS17 : Slab := ⟨⟨145833333333,145833333334,⟨⟨2145833333334,5398162701535,14606063059374⟩,⟨665719056484,1398544125216,3771533840484⟩⟩⟩,⟨5208333333,5208333334,⟨⟨1151041666668,5794573148385,30220270698732⟩,⟨110021295952,464844459211,2236459711557⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS17_ok : Slab.fold true (atomBand 12 17) Slab.nil = slabS17 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS23 : Slab := ⟨⟨101010101009,101010101011,⟨⟨2101010101011,6079933195113,18501044880267⟩,⟨538940248940,1329296368465,4038943141937⟩⟩⟩,⟨2525252525,2525252526,⟨⟨1103535353537,6387965453642,37905850545325⟩,⟨72373861867,357869206788,1972598985554⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS23_ok : Slab.fold true (atomBand 17 23) Slab.nil = slabS23 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS33 : Slab := ⟨⟨69047619047,69047619049,⟨⟨2069047619049,6801283034489,23130949327331⟩,⟨434348259254,1242053446917,4223494118563⟩⟩⟩,⟨1190476190,1190476191,⟨⟨1070238095240,7036168628988,47056559388349⟩,⟨47146663168,269705752480,1688598249110⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS33_ok : Slab.fold true (atomBand 23 33) Slab.nil = slabS33 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS46 : Slab := ⟨⟨76587301586,76587301588,⟨⟨3076587301588,11085690095068,40975971976948⟩,⟨549658621116,1747171408172,6454626607508⟩⟩⟩,⟨1951058200,1951058202,⟨⟨3155125661378,22737708320031,165962959217499⟩,⟨100642107337,640065322093,4400205586621⟩⟩⟩,⟨16534391,16534392,⟨⟨1078554894182,11659235591572,127107277037482⟩,⟨6138587230,58582957342,589190303993⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS46_ok : Slab.fold true (atomBand 33 46) Slab.nil = slabS46 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS64 : Slab := ⟨⟨74877945640,74877945644,⟨⟨4074877945644,16008850823376,64112449967647⟩,⟨616329292005,2164156906156,8655787106395⟩⟩⟩,⟨2094625762,2094625765,⟨⟨6226728462697,48926394769301,388115106113153⟩,⟨142287500988,999880477049,7513053170868⟩⟩⟩,⟨25948564,25948566,⟨⟨4228849037027,49843032893662,591167963806204⟩,⟨14583439648,153815896938,1696997106095⟩⟩⟩,⟨120132,120133,⟨⟨1076998640106,16925593067742,267233051423150⟩,⟨559910115,7878801228,114680281493⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS64_ok : Slab.fold true (atomBand 46 64) Slab.nil = slabS64 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS90 : Slab := ⟨⟨79705389458,79705389464,⟨⟨6079705389464,26034756767628,113024005286508⟩,⟨765866984922,2974158849481,12897788581996⟩⟩⟩,⟨2642089522,2642089528,⟨⟨15401169036848,131903787566913,1137418241279397⟩,⟨244258713263,1897650818920,15601678764857⟩⟩⟩,⟨46621104,46621108,⟨⟨20807668873858,267313479708610,3449669096155413⟩,⟨41523986182,484041383384,5861153604529⟩⟩⟩,⟨461858,461862,⟨⟨15813046756985,270865889076074,4655338452249141⟩,⟨3968469108,61698083644,987062313944⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS90_ok : Slab.fold true (atomBand 64 90) Slab.nil = slabS90 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS125 : Slab := ⟨⟨57842381185,57842381190,⟨⟨6057842381190,27916125019029,129900300573409⟩,⟨643942008809,2726190879892,12682133082131⟩⟩⟩,⟨1393332160,1393332165,⟨⟨15290605238115,140926386758797,1305174076870633⟩,⟨172749262277,1462807885225,12998506652978⟩⟩⟩,⟨17891050,17891054,⟨⟨20584015031609,284570233540811,3946861837206692⟩,⟨24712595660,313915148764,4118770441015⟩⟩⟩,⟨129155,129158,⟨⟨15586837607197,287313880067201,5308907316582056⟩,⟨1988277992,33677611364,584505765730⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS125_ok : Slab.fold true (atomBand 90 125) Slab.nil = slabS125 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS175 : Slab := ⟨⟨68072702826,68072702836,⟨⟨10068072702836,50016346824533,250263706044741⟩,⟨889281104942,4103264123412,20510687939871⟩⟩⟩,⟨2082886024,2082886035,⟨⟨45614737211559,453212082499669,4519083986332779⟩,⟨355753976580,3283467527753,31566386697350⟩⟩⟩,⟨37724355,37724363,⟨⟨122467318114718,1825191554389045,27266256473760014⟩,⟨84309385612,1167381065947,16612032255045⟩⟩⟩,⟨447869,447876,⟨⟨215776692365517,4287777025665746,85354522061503936⟩,⟨13107829330,242029705194,4561759845768⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS175_ok : Slab.fold true (atomBand 125 175) Slab.nil = slabS175 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS244 : Slab := ⟨⟨62553415279,62553415292,⟨⟨13062553415292,69507355872590,371770724888586⟩,⟨960974992181,4798952025263,25643112067425⟩⟩⟩,⟨1804380967,1804380981,⟨⟨78752445364485,838102389926925,8942224103009606⟩,⟨426113363745,4256314814984,44002117172767⟩⟩⟩,⟨31779304,31779315,⟨⟨290148405379340,4631746958794697,74064282645731020⟩,⟨115438745916,1729799116448,26524208086671⟩⟩⟩,⟨381278,381288,⟨⟨728861310492351,15513458133913339,330615746965413471⟩,⟨21317679990,425958139000,8659866287930⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS244_ok : Slab.fold true (atomBand 175 244) Slab.nil = slabS244 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS341 : Slab := ⟨⟨52193423659,52193423672,⟨⟨15052193423672,85027662248847,482101592749569⟩,⟨934609957548,4998438435378,28320689434474⟩⟩⟩,⟨1270543762,1270543776,⟨⟨105731978475184,1194529717288071,13520513848552905⟩,⟨407566423811,4359725312427,48020483520798⟩⟩⟩,⟨19135430,19135443,⟨⟨459766137758631,7791462706289215,132201251104633323⟩,⟨110007221489,1765224704405,28885935289748⟩⟩⟩,⟨199399,199411,⟨⟨1384097738455406,31274304887610542,707306291405297872⟩,⟨20552934072,439762512116,9548944505042⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS341_ok : Slab.fold true (atomBand 244 341) Slab.nil = slabS341 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS476 : Slab := ⟨⟨57003915295,57003915317,⟨⟨23057003915317,138173409388390,830293020619185⟩,⟨1199369544045,6857547052334,41175948102730⟩⟩⟩,⟨1553422548,1553422572,⟨⟨254255639559546,3047349505861310,36573322949230084⟩,⟨687892717216,7866558332506,92215507296464⟩⟩⟩,⟨26927455,26927476,⟨⟨1784200553239611,32076478058980101,577193867559933869⟩,⟨251040404538,4306428178797,75108209442286⟩⟩⟩,⟨333254,333274,⟨⟨8943112787209591,214373218642879916,5142154356195617332⟩,⟨65431730308,1496645618885,34662183652216⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS476_ok : Slab.fold true (atomBand 341 476) Slab.nil = slabS476 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS665 : Slab := ⟨⟨52594473220,52594473249,⟨⟨30052594473249,190593034416601,1211145219824007⟩,⟨1306115344052,7957670737072,50529545533410⟩⟩⟩,⟨1336528017,1336528050,⟨⟨436526576252271,5536888513975570,70299353658779979⟩,⟨824461073359,10046579432004,125006744550258⟩⟩⟩,⟨21854251,21854279,⟨⟨4081390800778584,77652344194094497,1478382346755285240⟩,⟨334956139407,6122670534342,113489975347202⟩⟩⟩,⟨258338,258366,⟨⟨27597686003175009,700096386465377876,17768733127016549787⟩,⟨98408623754,2398492967933,59074198158362⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS665_ok : Slab.fold true (atomBand 476 665) Slab.nil = slabS665 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS928 : Slab := ⟨⟨45680614426,45680614462,⟨⟨36045680614462,240305553401687,1604378209378547⟩,⟨1325914986987,8540381673874,56983264396357⟩⟩⟩,⟨1014130378,1014130414,⟨⟨631599835636584,8421367134631495,112366876429868924⟩,⟨854552764615,11008789478787,144364358062780⟩⟩⟩,⟨14577035,14577072,⟨⟨7167214460615707,143344908482296555,2868292615506085947⟩,⟨356659412388,6892149910645,134777113035809⟩⟩⟩,⟨152470,152505,⟨⟨59204549030004183,1578794867612922455,42116544743571420116⟩,⟨108351962742,2791808491993,72578758306509⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS928_ok : Slab.fold true (atomBand 665 928) Slab.nil = slabS928 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS1295 : Slab := ⟨⟨48376738091,48376738144,⟨⟨53048376738144,371267456659583,2601254527303400⟩,⟨1647087748929,11191389232085,78357946970908⟩⟩⟩,⟨1147864367,1147864422,⟨⟨1380516738247910,19323530037135005,270626977625004116⟩,⟨1330790832706,18084793240072,249505875984589⟩⟩⟩,⟨17804897,17804949,⟨⟨23490206113668808,493199794467867176,10359011064300903642⟩,⟨703003174252,14330415426060,295084277203402⟩⟩⟩,⟨203009,203060,⟨⟨293895590330550066,8227499724459677089,230389025487370008534⟩,⟨273051591168,7421495535240,203250204916785⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS1295_ok : Slab.fold true (atomBand 928 1295) Slab.nil = slabS1295 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS1808 : Slab := ⟨⟨44918054714,44918054782,⟨⟨69044918054782,506622381077145,3720406136495594⟩,⟨1803010355047,12900792813992,94680898708141⟩⟩⟩,⟨994064909,994064978,⟨⟨2349055421790154,34472748997800594,506098145447602702⟩,⟨1601811586857,22922602765241,332249635705798⟩⟩⟩,⟨14448582,14448650,⟨⟨52496389945594682,1155588887794214230,25444527054112989854⟩,⟨934726246907,20064692835390,434396822966742⟩⟩⟩,⟨155101,155170,⟨⟨866754312064845886,25439505817345221260,746807896966885294166⟩,⟨402970273873,11533580339878,332228869455367⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS1808_ok : Slab.fold true (atomBand 1295 1808) Slab.nil = slabS1808 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS2523 : Slab := ⟨⟨41996810465,41996810555,⟨⟨90041996810555,690740091406606,5302127916977376⟩,⟨1983653819776,14893631820121,114259543590230⟩⟩⟩,⟨871982205,871982300,⟨⟨4008738588121695,61504555058016224,943929334459217855⟩,⟨1945531453711,29215009390591,443483063626231⟩⟩⟩,⟨11933184,11933273,⟨⟨117644536256507191,2707463236100438830,62322028113504804094⟩,⟨1257769407289,28331078466085,642785351540259⟩⟩⟩,⟨121032,121120,⟨⟨2559962664780319635,78553072527119916036,2410786201645629269638⟩,⟨602907427018,18107333342020,546784009990435⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS2523_ok : Slab.fold true (atomBand 1808 2523) Slab.nil = slabS2523 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS3521 : Slab := ⟨⟨40954964024,40954964146,⟨⟨122040954964146,976536291806459,7817721714498853⟩,⟨2273305701308,17858196944091,142881531591429⟩⟩⟩,⟨831716031,831716158,⟨⟨7385956382377824,118200557879789638,1892067291201608951⟩,⟨2562728130478,40263783847585,638445531242107⟩⟩⟩,⟨11166380,11166501,⟨⟨295537432856801777,7094414265961461990,170329522846376516439⟩,⟨1910043057789,45014118889395,1067389662388862⟩⟩⟩,⟨111430,111553,⟨⟨8795190150356762108,281506235712775748094,9011201019951811625498⟩,⟨1058771074164,33269684893480,1050263170262840⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS3521_ok : Slab.fold true (atomBand 2523 3521) Slab.nil = slabS3521 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS4914 : Slab := ⟨⟨39785974281,39785974445,⟨⟨165039785974445,1375345952589794,11465651937606052⟩,⟨2598827139973,21318698927620,177624588110336⟩⟩⟩,⟨786619908,786620087,⟨⟨13536525686429067,225611124444444182,3760931168821392568⟩,⟨3356435450104,55067227778179,910543225191667⟩⟩⟩,⟨10304430,10304598,⟨⟨735661907563803063,18391740350904956901,459855781996491270277⟩,⟨2872270295956,70685949450789,1748659632911516⟩⟩⟩,⟨100532,100698,⟨⟨29801491471472959111,993393456945538932853,33116558709921923896331⟩,⟨1832122855709,60117752154177,1980387398566559⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS4914_ok : Slab.fold true (atomBand 3521 4914) Slab.nil = slabS4914 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS6859 : Slab := ⟨⟨38859942708,38859942934,⟨⟨226038859942934,1960220190070369,17004168193836442⟩,⟨2998868975481,25659846468746,222468965567307⟩⟩⟩,⟨751674933,751675164,⟨⟨25433744238835314,441125380122915993,7652054732512799167⟩,⟨4476662937266,76609403151758,1319709731672738⟩⟩⟩,⟨9649587,9649819,⟨⟨1899379438946810895,49414537818183295272,1285702577257471956357⟩,⟨4435278269330,113852072103842,2935455070430394⟩⟩⟩,⟨92383,92607,⟨⟨105908611221092991953,3673778899563398735949,127446166414808795110794⟩,⟨3280958883684,112295076606114,3856178910437901⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS6859_ok : Slab.fold true (atomBand 4914 6859) Slab.nil = slabS6859 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS9572 : Slab := ⟨⟨36940230171,36940230472,⟨⟨301036940230472,2712171625082618,24440926362456602⟩,⟨3367493013348,29994505944082,270157633099922⟩⟩⟩,⟨680002039,680002349,⟨⟨45161082749143949,813751343264272695,14664611766444839844⟩,⟨5651122215080,100670101589804,1803404737954847⟩⟩⟩,⟨8316828,8317135,⟨⟨4501606972665665716,121670756083103260267,3288812414545095098371⟩,⟨6301122175307,168374286567504,4515990256302441⟩⟩⟩,⟨75894,76201,⟨⟨335410877718034421254,12087445025926046400737,435629756684454790890547⟩,⟨5251749105302,187111886206764,6685190891460930⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS9572_ok : Slab.fold true (atomBand 6859 9572) Slab.nil = slabS9572 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS13359 : Slab := ⟨⟨35378304313,35378304715,⟨⟨402035378304715,3755874159307513,35094774834581332⟩,⟨3802088740114,35174626955131,328506147584731⟩⟩⟩,⟨624240553,624240970,⟨⟨80615187324431685,1506238084136275558,28145739145680126736⟩,⟨7209916407316,133403754304568,2480070504833518⟩⟩⟩,⟨7324351,7324762,⟨⟨10749637589741815568,301274128410964904681,8444190089744544810504⟩,⟨9092011518947,252342054227978,7025745689635157⟩⟩⟩,⟨64107,64510,⟨⟨1072370716042414268370,40072985429596991058245,1497543795930394448552704⟩,⟨8577511333480,317417063473540,11774147120918614⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS13359_ok : Slab.fold true (atomBand 9572 13359) Slab.nil = slabS13359 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS18645 : Slab := ⟨⟨34384722090,34384722634,⟨⟨545034384722634,5273330259245814,51028877105741839⟩,⟨4358497423158,41819592429225,404487724750213⟩⟩⟩,⟨590059618,590060180,⟨⟨148258705879173076,2868872650642907874,55518443691912726012⟩,⟨9480781399630,181935533469211,3505384313850660⟩⟩⟩,⟨6737697,6738249,⟨⟨26836518806403490746,778948066429702704480,22610704838738945139049⟩,⟨13723323075160,395024779776094,11401271298411049⟩⟩⟩,⟨57344,57894,⟨⟨3636577719969026840613,140738829510047209757729,5446937987556192868561268⟩,⟨14870764870176,570738924944596,21949006267656082⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS18645_ok : Slab.fold true (atomBand 13359 18645) Slab.nil = slabS18645 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS26021 : Slab := ⟨⟨33122727262,33122727994,⟨⟨733033122727994,7337033779201759,73447320334801562⟩,⟨4955279893364,49246654080235,492761788917388⟩⟩⟩,⟨547802015,547802778,⟨⟨268302246384694386,5370951417702947550,107524485304537709860⟩,⟨12260611562117,243697428550047,4860356352656999⟩⟩⟩,⟨6031214,6031957,⟨⟨65379268253833608161,1963171450858829961820,58951637809393997532136⟩,⟨20196204331923,602143644584192,17993537895280565⟩⟩⟩,⟨49408,50157,⟨⟨11932255625489746298704,477726639555220761671821,19127180696748220780443390⟩,⟨24916828754313,990517456245824,39443121004490965⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS26021_ok : Slab.fold true (atomBand 18645 26021) Slab.nil = slabS26021 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS36315 : Slab := ⟨⟨32104967111,32104968102,⟨⟨991032104968102,10249196209677228,106009093779888376⟩,⟨5666371034354,58245276330466,602173199976430⟩⟩⟩,⟨514839117,514840133,⟨⟨490576784433261113,10147032965954491582,209892416683118371300⟩,⟨16037642938751,329705688152228,6797772536505533⟩⟩⟩,⟨5497906,5498919,⟨⟨161732052656841322271,5017870358166511568932,155689680551107008780563⟩,⟨30230469189775,932228227408544,28802898238382590⟩⟩⟩,⟨43549,44558,⟨⟨39949111177167744343370,1652605508298511109733285,68366610829948843181743602⟩,⟨42694322843156,1755441779811079,72282024065344969⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS36315_ok : Slab.fold true (atomBand 26021 36315) Slab.nil = slabS36315 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS50682 : Slab := ⟨⟨31144639568,31144640909,⟨⟨1341031144640909,14315235904861986,152828200431067900⟩,⟨6486314436038,68879300237928,735030215589194⟩⟩⟩,⟨484628581,484629974,⟨⟨898511734303448034,19182861623215471112,409567695625215543049⟩,⟨21020413758408,446439003417519,9504891274563655⟩⟩⟩,⟨5022951,5024307,⟨⟨401045051440622790828,12843224133083930994667,411310749146221306543991⟩,⟨45380396002419,1445707905572212,46132027824375613⟩⟩⟩,⟨38436,39795,⟨⟨134152685322231097464369,5728210997693219317943535,244596343324695731414480256⟩,⟨73422867468634,3118763898864202,132637412877771034⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS50682_ok : Slab.fold true (atomBand 36315 50682) Slab.nil = slabS50682 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS70732 : Slab := ⟨⟨30159300990,30159302800,⟨⟨1811030159302800,19934911174575164,219453852098567436⟩,⟨7412305747899,81226302890676,893807265790145⟩⟩⟩,⟨454537357,454539218,⟨⟨1639009588792607218,36082790117297761827,794399316911157855400⟩,⟨27455933977745,601741109125750,13215572603220716⟩⟩⟩,⟨4563508,4565343,⟨⟨988339240974047705303,32637427176342984156359,1077802553189238341892503⟩,⟨67762168279055,2227676467818471,73336306996777037⟩⟩⟩,⟨33583,35417,⟨⟨446736776481472544926276,19669817008919929591153503,866081955113583771017631915⟩,⟨125359985176661,5494935451255962,241111487991199654⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS70732_ok : Slab.fold true (atomBand 50682 70732) Slab.nil = slabS70732 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS98715c75389 : Slab := ⟨⟨23683604842,23683606890,⟨⟨2048023683606890,23287863345204596,264819210724031175⟩,⟨6983598086361,79120438027280,899484485239958⟩⟩⟩,⟨280317766,280319864,⟨⟨2096176480623623694,47670807539070204080,1084150953141177370796⟩,⟨24373396132444,552275205442438,12535551832771421⟩⟩⟩,⟨2209790,2211865,⟨⟨1429608891964735434787,48767800069669917077711,1663632797988678379397950⟩,⟨56682508524229,1926548193484130,65555596590791449⟩⟩⟩,⟨12256,14328,⟨⟨730895998191443283474669,33243768149429388677202678,1512067544356107420202478208⟩,⟨98816780686399,4478167263526108,203116068702986005⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS98715c75389_ok : Slab.fold true (atomBand 75389 98715) Slab.nil = slabS98715c75389 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS98715 : Slab := ⟨⟨29463686976,29463689446,⟨⟨2470029463689446,28013858980919483,317745977772507056⟩,⟨8551290274252,96612088671009,1095371741715895⟩⟩⟩,⟨433875813,433878357,⟨⟨3049287746283120531,69167042881637619142,1568982726330117420696⟩,⟨36547445522754,825822895526044,18693154583138406⟩⟩⟩,⟨4256485,4258992,⟨⟨2508577309448779373503,85353149049345886007715,2904181176269339639440567⟩,⟨104091388340468,3528060515332928,119720333995428630⟩⟩⟩,⟨30291,32799,⟨⟨1547183511145334109624010,70189576823269340800291575,3184289100890129578023014294⟩,⟨222258009691550,10044248666939295,454318629655114330⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS98715_ok : Slab.fold true (atomBand 70732 98715) Slab.nil = slabS98715 :=
  slab_join slabS98715c75389_ok (by decide +kernel)
end ChenLoghat.Dyn
end

/- CutKernelSlabsP -/
section
namespace ChenLoghat.Dyn
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP6 : Slab := ⟨⟨250000000000,250000000000,⟨⟨1000000000000,1609437912443,2590290394009⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP6_ok : Slab.fold false (atomBand 3 6) Slab.nil = slabP6 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP8 : Slab := ⟨⟨166666666666,166666666667,⟨⟨1000000000000,1945910149064,3786566308231⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP8_ok : Slab.fold false (atomBand 6 8) Slab.nil = slabP8 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP12 : Slab := ⟨⟨100000000000,100000000000,⟨⟨1000000000000,2397895272807,5749901739351⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP12_ok : Slab.fold false (atomBand 8 12) Slab.nil = slabP12 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP17 : Slab := ⟨⟨145833333333,145833333334,⟨⟨2000000000000,5398162701535,14606063059374⟩,⟨0,0,0⟩⟩⟩,⟨5208333333,5208333334,⟨⟨1000000000000,5398162701535,29140160552244⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP17_ok : Slab.fold false (atomBand 12 17) Slab.nil = slabP17 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP23 : Slab := ⟨⟨101010101009,101010101011,⟨⟨2000000000000,6079933195113,18501044880267⟩,⟨0,0,0⟩⟩⟩,⟨2525252525,2525252526,⟨⟨1000000000000,6079933195113,36965587657039⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP23_ok : Slab.fold false (atomBand 17 23) Slab.nil = slabP23 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP33 : Slab := ⟨⟨69047619047,69047619049,⟨⟨2000000000000,6801283034489,23130949327331⟩,⟨0,0,0⟩⟩⟩,⟨1190476190,1190476191,⟨⟨1000000000000,6801283034489,46257450915229⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP33_ok : Slab.fold false (atomBand 23 33) Slab.nil = slabP33 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP46 : Slab := ⟨⟨76587301586,76587301588,⟨⟨3000000000000,11085690095068,40975971976948⟩,⟨0,0,0⟩⟩⟩,⟨1951058200,1951058202,⟨⟨3000000000000,22171380190136,163868496860840⟩,⟨0,0,0⟩⟩⟩,⟨16534391,16534392,⟨⟨1000000000000,11085690095068,122892524883892⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP46_ok : Slab.fold false (atomBand 33 46) Slab.nil = slabP46 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP64 : Slab := ⟨⟨74877945640,74877945644,⟨⟨4000000000000,16008850823376,64112449967647⟩,⟨0,0,0⟩⟩⟩,⟨2094625762,2094625765,⟨⟨6000000000000,48026552470128,384508204620403⟩,⟨0,0,0⟩⟩⟩,⟨25948564,25948566,⟨⟨4000000000000,48026552470128,576679059337865⟩,⟨0,0,0⟩⟩⟩,⟨120132,120133,⟨⟨1000000000000,16008850823376,256283304685109⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP64_ok : Slab.fold false (atomBand 46 64) Slab.nil = slabP64 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP90 : Slab := ⟨⟨79705389458,79705389464,⟨⟨6000000000000,26034756767628,113024005286508⟩,⟨0,0,0⟩⟩⟩,⟨2642089522,2642089528,⟨⟨15000000000000,130173783838140,1129904581095592⟩,⟨0,0,0⟩⟩⟩,⟨46621104,46621108,⟨⟨20000000000000,260347567676280,3389378271517280⟩,⟨0,0,0⟩⟩⟩,⟨461858,461862,⟨⟨15000000000000,260347567676280,4518947380843380⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP90_ok : Slab.fold false (atomBand 64 90) Slab.nil = slabP90 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP115 : Slab := ⟨⟨57842381185,57842381190,⟨⟨6000000000000,27916125019029,129900300573409⟩,⟨0,0,0⟩⟩⟩,⟨1393332160,1393332165,⟨⟨15000000000000,139580625095145,1298911238371701⟩,⟨0,0,0⟩⟩⟩,⟨17891050,17891054,⟨⟨20000000000000,279161250190290,3896641947752708⟩,⟨0,0,0⟩⟩⟩,⟨129155,129158,⟨⟨15000000000000,279161250190290,5195461418762014⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP115_ok : Slab.fold false (atomBand 90 115) Slab.nil = slabP115 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP175 : Slab := ⟨⟨68072702826,68072702836,⟨⟨10000000000000,50016346824533,250263706044741⟩,⟨0,0,0⟩⟩⟩,⟨2082886024,2082886035,⟨⟨45000000000000,450147121420797,4503744598029909⟩,⟨0,0,0⟩⟩⟩,⟨37724355,37724363,⟨⟨120000000000000,1800588485683188,27020463366628584⟩,⟨0,0,0⟩⟩⟩,⟨447869,447876,⟨⟨210000000000000,4201373133260772,84060546129320908⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP175_ok : Slab.fold false (atomBand 115 175) Slab.nil = slabP175 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP190 : Slab := ⟨⟨11173533083,11173533085,⟨⟨2000000000000,10385882837123,53933342882889⟩,⟨0,0,0⟩⟩⟩,⟨31210986,31210987,⟨⟨1000000000000,10385882837123,107866562306447⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP190_ok : Slab.fold false (atomBand 175 190) Slab.nil = slabP190 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP244 : Slab := ⟨⟨51379882196,51379882207,⟨⟨11000000000000,59121473035467,317837382005697⟩,⟨0,0,0⟩⟩⟩,⟨1199075169,1199075180,⟨⟨55000000000000,591214730354670,6355885011934740⟩,⟨0,0,0⟩⟩⟩,⟨16777782,16777791,⟨⟨165000000000000,2660466286596015,42900282917156263⟩,⟨0,0,0⟩⟩⟩,⟨156388,156396,⟨⟨330000000000000,7094576764256040,152530888748283186⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP244_ok : Slab.fold false (atomBand 190 244) Slab.nil = slabP244 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP314 : Slab := ⟨⟨43022373191,43022373201,⟨⟨12000000000000,67645088043238,381381704419467⟩,⟨0,0,0⟩⟩⟩,⟨847956757,847956768,⟨⟨66000000000000,744095968475618,8389674980572107⟩,⟨0,0,0⟩⟩⟩,⟨10124461,10124472,⟨⟨220000000000000,3720479842378090,62920756062650343⟩,⟨0,0,0⟩⟩⟩,⟨81554,81564,⟨⟨495000000000000,11161439527134270,251679411667320441⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP314_ok : Slab.fold false (atomBand 244 314) Slab.nil = slabP314 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP341 : Slab := ⟨⟨9171050468,9171050471,⟨⟨3000000000000,17382574205609,100719888330102⟩,⟨0,0,0⟩⟩⟩,⟨28026649,28026651,⟨⟨3000000000000,34765148411218,402873774343610⟩,⟨0,0,0⟩⟩⟩,⟨28540,28541,⟨⟨1000000000000,17382574205609,302153886013508⟩,⟨0,0,0⟩⟩⟩,⟨0,0,⟨⟨0,0,0⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP341_ok : Slab.fold false (atomBand 314 341) Slab.nil = slabP341 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP476 : Slab := ⟨⟨57003915295,57003915317,⟨⟨23000000000000,138173409388390,830293020619185⟩,⟨0,0,0⟩⟩⟩,⟨1553422548,1553422572,⟨⟨253000000000000,3039815006544580,36528044495014536⟩,⟨0,0,0⟩⟩⟩,⟨26927455,26927476,⟨⟨1771000000000000,31918057568718090,575291246632273351⟩,⟨0,0,0⟩⟩⟩,⟨333254,333274,⟨⟨8855000000000000,212787050458120600,5113586840445960440⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP476_ok : Slab.fold false (atomBand 341 476) Slab.nil = slabP476 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP518 : Slab := ⟨⟨12159047640,12159047646,⟨⟨6000000000000,37223383094306,230932530973185⟩,⟨0,0,0⟩⟩⟩,⟨61595833,61595838,⟨⟨15000000000000,186116915471530,2309310372878215⟩,⟨0,0,0⟩⟩⟩,⟨166403,166407,⟨⟨20000000000000,372233830943060,6927916181781002⟩,⟨0,0,0⟩⟩⟩,⟨252,255,⟨⟨15000000000000,372233830943060,9237211617805574⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP518_ok : Slab.fold false (atomBand 476 518) Slab.nil = slabP518 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP665 : Slab := ⟨⟨40435425580,40435425603,⟨⟨24000000000000,153369651322295,980212688850822⟩,⟨0,0,0⟩⟩⟩,⟨783275919,783275946,⟨⟨276000000000000,3527501980412785,45086929101440464⟩,⟨0,0,0⟩⟩⟩,⟨9673306,9673328,⟨⟨2024000000000000,38802521784540635,743918629952432032⟩,⟨0,0,0⟩⟩⟩,⟨85494,85516,⟨⟨10626000000000000,271617652491784445,6943167278523132542⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP665_ok : Slab.fold false (atomBand 518 665) Slab.nil = slabP665 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP854 : Slab := ⟨⟨34354446514,34354446540,⟨⟨26000000000000,172458539009869,1144050953192314⟩,⟨0,0,0⟩⟩⟩,⟨567302744,567302769,⟨⟨325000000000000,4311463475246725,57199170554034086⟩,⟨0,0,0⟩⟩⟩,⟨5994298,5994323,⟨⟨2600000000000000,51737561702960700,1029564807339123522⟩,⟨0,0,0⟩⟩⟩,⟨45506,45529,⟨⟨14950000000000000,396654639722698700,10524336688228758270⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP854_ok : Slab.fold false (atomBand 665 854) Slab.nil = slabP854 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP928 : Slab := ⟨⟨11326167912,11326167922,⟨⟨10000000000000,67847014391818,460327256186233⟩,⟨0,0,0⟩⟩⟩,⟨57723404,57723413,⟨⟨45000000000000,610623129526362,8285835411373433⟩,⟨0,0,0⟩⟩⟩,⟨174318,174326,⟨⟨120000000000000,2442492518105448,49714902068283056⟩,⟨0,0,0⟩⟩⟩,⟨342,349,⟨⟨210000000000000,5699149208912712,154668412479168896⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP928_ok : Slab.fold false (atomBand 854 928) Slab.nil = slabP928 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP1295 : Slab := ⟨⟨48376738091,48376738144,⟨⟨53000000000000,371267456659583,2601254527303400⟩,⟨0,0,0⟩⟩⟩,⟨1147864367,1147864422,⟨⟨1378000000000000,19305907746298316,270503505266948822⟩,⟨0,0,0⟩⟩⟩,⟨17804897,17804949,⟨⟨23426000000000000,492300647530607058,10346415265410080336⟩,⟨0,0,0⟩⟩⟩,⟨203009,203060,⟨⟨292825000000000000,8205010792176784300,229916519108549427896⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP1295_ok : Slab.fold false (atomBand 928 1295) Slab.nil = slabP1295 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP1408 : Slab := ⟨⟨8981197330,8981197342,⟨⟨12000000000000,86387095520871,621902088325299⟩,⟨0,0,0⟩⟩⟩,⟨36967853,36967864,⟨⟨66000000000000,950258050729581,13681751155785095⟩,⟨0,0,0⟩⟩⟩,⟨92210,92220,⟨⟨220000000000000,4751290253647905,102612896699959465⟩,⟨0,0,0⟩⟩⟩,⟨151,160,⟨⟨495000000000000,14253870760943715,410451112862980363⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP1408_ok : Slab.fold false (atomBand 1295 1408) Slab.nil = slabP1408 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP1808 : Slab := ⟨⟨35936857384,35936857440,⟨⟨57000000000000,420235285556274,3098504048170295⟩,⟨0,0,0⟩⟩⟩,⟨634341049,634341106,⟨⟨1596000000000000,23533175991151344,347015417875929458⟩,⟨0,0,0⟩⟩⟩,⟨7330722,7330777,⟨⟨29260000000000000,647162339756661960,14314151748993864442⟩,⟨0,0,0⟩⟩⟩,⟨62349,62405,⟨⟨395010000000000000,11648922115619915280,343536831115194037582⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP1808_ok : Slab.fold false (atomBand 1408 1808) Slab.nil = slabP1808 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP2321 : Slab := ⟨⟨31611889200,31611889265,⟨⟨65000000000000,496064505771905,3786172725904091⟩,⟨0,0,0⟩⟩⟩,⟨491929897,491929962,⟨⟨2080000000000000,31748128369401920,484608875618682194⟩,⟨0,0,0⟩⟩⟩,⟨5023289,5023352,⟨⟨43680000000000000,1000066043636160480,22897434948554329066⟩,⟨0,0,0⟩⟩⟩,⟨37832,37894,⟨⟨677040000000000000,20668031568480649920,630946933179150157860⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP2321_ok : Slab.fold false (atomBand 1808 2321) Slab.nil = slabP2321 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP2523 : Slab := ⟨⟨10384921265,10384921290,⟨⟨25000000000000,194675585634701,1515955191073285⟩,⟨0,0,0⟩⟩⟩,⟨51765332,51765356,⟨⟨300000000000000,4672214055232824,72765553036899390⟩,⟨0,0,0⟩⟩⟩,⟨164839,164862,⟨⟨2300000000000000,53730461635177476,1255204087112459084⟩,⟨0,0,0⟩⟩⟩,⟨366,388,⟨⟨12650000000000000,394023385324634824,12273098304870884744⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP2523_ok : Slab.fold false (atomBand 2321 2523) Slab.nil = slabP2523 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP3521 : Slab := ⟨⟨40954964024,40954964146,⟨⟨122000000000000,976536291806459,7817721714498853⟩,⟨0,0,0⟩⟩⟩,⟨831716031,831716158,⟨⟨7381000000000000,118160891308581539,1891749734954972195⟩,⟨0,0,0⟩⟩⟩,⟨11166380,11166501,⟨⟨295240000000000000,7089653478514892340,170253308547334983124⟩,⟨0,0,0⟩⟩⟩,⟨111430,111553,⟨⟨8783390000000000000,281222921314424062820,9004398108895741491624⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP3521_ok : Slab.fold false (atomBand 2523 3521) Slab.nil = slabP3521 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP3827 : Slab := ⟨⟨10928225150,10928225190,⟨⟨40000000000000,328236786128903,2693509305361509⟩,⟨0,0,0⟩⟩⟩,⟨58219288,58219327,⟨⟨780000000000000,12801234659027217,210092741371968605⟩,⟨0,0,0⟩⟩⟩,⟨201449,201487,⟨⟨9880000000000000,243223458521517123,5987633776861928277⟩,⟨0,0,0⟩⟩⟩,⟨492,530,⟨⟨91390000000000000,2999755988432044517,98463234101096254025⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP3827_ok : Slab.fold false (atomBand 3521 3827) Slab.nil = slabP3827 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP4914 : Slab := ⟨⟨28857749131,28857749255,⟨⟨125000000000000,1047109166460891,8772142632244543⟩,⟨0,0,0⟩⟩⟩,⟨413036638,413036771,⟨⟨7750000000000000,129841536641150484,2175411150252500902⟩,⟨0,0,0⟩⟩⟩,⟨3909149,3909272,⟨⟨317750000000000000,7985254503430754766,200679211767560718966⟩,⟨0,0,0⟩⟩⟩,⟨27463,27588,⟨⟨9691375000000000000,324733683139517360484,10881205936980100391998⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP4914_ok : Slab.fold false (atomBand 3827 4914) Slab.nil = slabP4914 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP6310 : Slab := ⟨⟨29433468004,29433468168,⟨⟨164000000000000,1415107987438664,12211430006226955⟩,⟨0,0,0⟩⟩⟩,⟨430508971,430509137,⟨⟨13366000000000000,230662601952502232,3980782277121472985⟩,⟨0,0,0⟩⟩⟩,⟨4171926,4172091,⟨⟨721764000000000000,18683670758152680792,483659218521464123739⟩,⟨0,0,0⟩⟩⟩,⟨30058,30222,⟨⟨29051001000000000000,1002690330687527202504,34608295562656772881965⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP6310_ok : Slab.fold false (atomBand 4914 6310) Slab.nil = slabP6310 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP6859 : Slab := ⟨⟨9426474704,9426474766,⟨⟨62000000000000,545112202631705,4792738187609487⟩,⟨0,0,0⟩⟩⟩,⟨43712123,43712185,⟨⟨1891000000000000,33251844360534005,584711604714558329⟩,⟨0,0,0⟩⟩⟩,⟨132887,132947,⟨⟨37820000000000000,997555330816020150,26311985399548136562⟩,⟨0,0,0⟩⟩⟩,⟨273,333,⟨⟨557845000000000000,19618588172715062950,689958245600637290886⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP6859_ok : Slab.fold false (atomBand 6310 6859) Slab.nil = slabP6859 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP9572 : Slab := ⟨⟨36940230171,36940230472,⟨⟨301000000000000,2712171625082618,24440926362456602⟩,⟨0,0,0⟩⟩⟩,⟨680002039,680002349,⟨⟨45150000000000000,813651487524785400,14663711906277813464⟩,⟨0,0,0⟩⟩⟩,⟨8316828,8317135,⟨⟨4499950000000000000,121640897384955417300,3288274312620887582102⟩,⟨0,0,0⟩⟩⟩,⟨75894,76201,⟨⟨335246275000000000000,12082995806905571451800,435509487061822043762124⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP9572_ok : Slab.fold false (atomBand 6859 9572) Slab.nil = slabP9572 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabP10404 : Slab := ⟨⟨9116508746,9116508837,⟨⟨91000000000000,838020494846871,7717396465619372⟩,⟨0,0,0⟩⟩⟩,⟨41098406,41098497,⟨⟨4095000000000000,75421844536218390,1389126635223518774⟩,⟨0,0,0⟩⟩⟩,⟨122098,122189,⟨⟨121485000000000000,3356272081861718355,92724097690087582930⟩,⟨0,0,0⟩⟩⟩,⟨235,324,⟨⟨2672670000000000000,98450647734610405080,3626540429973371689100⟩,⟨0,0,0⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabP10404_ok : Slab.fold false (atomBand 9572 10404) Slab.nil = slabP10404 :=
  Slab.eq_of_check (by decide +kernel)
end ChenLoghat.Dyn
end

/- CutKernelSlabsTail -/
section
namespace ChenLoghat.Dyn
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS374494c347969 : Slab := ⟨⟨5674308948,5674310996,⟨⟨2048005674310996,26208268169584934,335388288062126472⟩,⟨3414731715333,43624960043026,558260586286005⟩⟩⟩,⟨16089992,16092052,⟨⟨2096139615330700864,53648473584392989016,1373079659992259135762⟩,⟨5827349248241,148894789679079,3807587040193836⟩⟩⟩,⟨29449,31502,⟨⟨1429571178499768160144,54882540537256785097583,2106994634521673680110085⟩,⟨6626466551047,253969594881925,9739187634440930⟩⟩⟩,⟨0,2045,⟨⟨730870289995229679423097,37411702121038746210986900,1915028435843027766575176316⟩,⟨5648613965201,288655842237955,14757058153503478⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS374494c347969_ok : Slab.fold true (atomBand 347969 374494) Slab.nil = slabS374494c347969 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS374494c321961 : Slab := ⟨⟨11792192305,11792196401,⟨⟨4096011792196401,52262675670172985,666850322980264011⟩,⟨6960721894626,88657895538478,1131154571451647⟩⟩⟩,⟨69508823,69512960,⟨⟨8386608289113775055,214016273010654764002,5461480352197608055926⟩,⟨24219907327055,616972229454861,15730032279999631⟩⟩⟩,⟨271105,275223,⟨⟨11444957727958186742646,438092572097675111964898,16769483254793155008814137⟩,⟨56168560564598,2146237114158744,82055818243185933⟩⟩⟩,⟨0,4093,⟨⟨11711086710718416366294401,597706019961959283497766889,30505604353234710201897130882⟩,⟨97671808863433,4976137609592777,253630221325357935⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS374494c321961_ok : Slab.fold true (atomBand 321961 374494) Slab.nil = slabS374494c321961 :=
  slab_join slabS374494c347969_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS374494c296347 : Slab := ⟨⟨18418666976,18418673120,⟨⟨6144018418673120,78153464943312705,994162519064405928⟩,⟨10651325194033,135229626424334,1719902551894430⟩⟩⟩,⟨169592809,169599070,⟨⟨18871409146078575230,480098174395686350986,12214128582915443155753⟩,⟨56716121067392,1440140066934704,36600330480117271⟩⟩⟩,⟨1037867,1044081,⟨⟨38636180816128134987942,1474385913515825364878996,56264262173100170124973408⟩,⟨201301659402834,7667200831867610,292200575804476601⟩⟩⟩,⟨2979,9162,⟨⟨59316374417888434393603686,3018077012624856545457077227,153563991080821032077962956129⟩,⟨535770327398357,27208643536174714,1382376034268251040⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS374494c296347_ok : Slab.fold true (atomBand 296347 374494) Slab.nil = slabS374494c296347 :=
  slab_join slabS374494c321961_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS374494c270307 : Slab := ⟨⟨25654233740,25654241932,⟨⟨8192025654241932,103864908716036293,1316956113987481991⟩,⟨14508348808183,183560115808093,2326649357469050⟩⟩⟩,⟨329025199,329033616,⟨⟨33550546134224698628,850760131543508878765,21573823617540278761029⟩,⟨105233216813046,2662828492553868,67441910265241542⟩⟩⟩,⟨2808885,2817193,⟨⟨91593277780997519631055,3483873648810451013968109,132516359148676204040383358⟩,⟨508795549840088,19311896749168374,733450500195559665⟩⟩⟩,⟨15160,23442,⟨⟨187514925161047465399076724,9509843551174416006128250315,482299855102378594817790682739⟩,⟨1844768514597527,93360304532405628,4726948215562857204⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS374494c270307_ok : Slab.fold true (atomBand 270307 374494) Slab.nil = slabS374494c270307 :=
  slab_join slabS374494c296347_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS374494 : Slab := ⟨⟨26240856367,26240864717,⟨⟨8350026240864717,105840556776196824,1341659818842124744⟩,⟨14813407161850,187367260639148,2374254276745599⟩⟩⟩,⟨344245445,344254036,⟨⟨34857294085323776269,883665585539823187951,22402434828492970645259⟩,⟨109705345618676,2775214475140364,70268855734196485⟩⟩⟩,⟨3006239,3014709,⟨⟨96996535163578344095919,3688431745341744592554318,140260684387156921407868799⟩,⟨541573268906001,20550257140255579,780265464571289615⟩⟩⟩,⟨16778,25224,⟨⟨202408155842219094777327739,10262478843746788805957038048,520335006799822027388808049794⟩,⟨2004914085175919,101436571743470059,5134429398854002500⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS374494_ok : Slab.fold true (atomBand 268337 374494) Slab.nil = slabS374494 :=
  slab_join slabS374494c270307_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS522649c495773 : Slab := ⟨⟨4022140701,4022142749,⟨⟨2048004022142749,26912488294586333,353653811672012045⟩,⟨2874145199955,37715560488961,495611303037964⟩⟩⟩,⟨8083837,8085895,⟨⟨2096136233334293098,55089971732034387400,1447859146638768214216⟩,⟨4128338423508,108347064845414,2845532194680733⟩⟩⟩,⟨9915,11965,⟨⟨1429567718709252667597,56357151763544096939168,2221742995325642818344937⟩,⟨3951285348324,155550536694957,6126432507692065⟩⟩⟩,⟨0,2045,⟨⟨730867931565778521402754,38416867233637773993656113,2019320929922303812416540357⟩,⟨2834982814775,148806632511436,7813514467879313⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS522649c495773_ok : Slab.fold true (atomBand 495773 522649) Slab.nil = slabS522649c495773 :=
  Slab.eq_of_check (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS522649c469267 : Slab := ⟨⟨8267703968,8267708064,⟨⟨4096008267708064,53714350739085860,704406204463653861⟩,⟨5827166267492,76305356490810,1000625866677600⟩⟩⟩,⟨34167068,34171196,⟨⟨8386593856298693276,219960710262713891432,5769076298798968675264⟩,⟨16973787338912,444535421227281,11650475185820044⟩⟩⟩,⟨92168,96287,⟨⟨11444928183913369499459,450260482749273842316398,17713961849391449006762840⟩,⟨32953591253227,1294558345445758,50879983999330148⟩⟩⟩,⟨0,4093,⟨⟨11711046402694567970601614,614306625262846585087972165,32223709234941298285312478657⟩,⟨47971344222843,2512693445932285,131659432596863490⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS522649c469267_ok : Slab.fold true (atomBand 469267 522649) Slab.nil = slabS522649c469267 :=
  slab_join slabS522649c495773_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS522649c442291 : Slab := ⟨⟨12762451655,12762457799,⟨⟨6144012762457799,80399354244837361,1052106726080200839⟩,⟨8865687508938,115837621745491,1515717860069405⟩⟩⟩,⟨81423746,81429969,⟨⟨18871374399859689226,493894259052423777068,12926109099854447690124⟩,⟨39293807264494,1026812922164405,26851862586780543⟩⟩⟩,⟨343301,349490,⟨⟨38636074110219167907678,1516752420176475206221230,59544090188530667505140673⟩,⟨116084383224833,4550218779752978,178443760843758558⟩⟩⟩,⟨0,6141,⟨⟨59316155990338514930806777,3104798653447049661859959481,162515796121513890157124232326⟩,⟨257166262655011,13440369754170084,702694259844557924⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS522649c442291_ok : Slab.fold true (atomBand 442291 522649) Slab.nil = slabS522649c442291 :=
  slab_join slabS522649c469267_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS522649c415937 : Slab := ⟨⟨17536410549,17536418741,⟨⟨8192017536418741,106961211953275398,1396605555328886639⟩,⟨11997398409340,156392432188021,2041694479772213⟩⟩⟩,⟨153739936,153748270,⟨⟨33550479640959655801,876121162596987756168,22878924849129234596770⟩,⟨71959989434475,1876073064441703,48947634564799633⟩⟩⟩,⟨894455,902728,⟨⟨91593005490359373631605,3587723840973273930736027,140533449025406272494716348⟩,⟨287707219204649,11251247667690132,440216353405736350⟩⟩⟩,⟨1747,9985,⟨⟨187514181896409524796343682,9793311142173280875495403648,511479211384933163423735694756⟩,⟨862618171752187,44978738779704451,2346159996258043057⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS522649c415937_ok : Slab.fold true (atomBand 415937 522649) Slab.nil = slabS522649c415937 :=
  slab_join slabS522649c442291_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS522649c389531 : Slab := ⟨⟨22624864860,22624875100,⟨⟨10240022624875100,133392453456630781,1737724724956693992⟩,⟨15230750431902,198055420180812,2579385513858614⟩⟩⟩,⟨255912010,255922473,⟨⟨52423911656352071373,1365808348635479281779,35584411685255721717114⟩,⟨115976531877927,3016237641678259,78504249537465246⟩⟩⟩,⟨1924562,1934935,⟨⟨178905731130176295975852,6991588384269804452768615,273233476947211261772634808⟩,⟨588687995150926,22965287590813744,896355057908957906⟩⟩⟩,⟨7667,17986,⟨⟨457865504028395222728295435,23857682809083193357859343427,1243149725942970110862254748393⟩,⟨2240882092093641,116558637825962630,6065073077317613200⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS522649c389531_ok : Slab.fold true (atomBand 389531 522649) Slab.nil = slabS522649c389531 :=
  slab_join slabS522649c415937_ok (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
def slabS522649 : Slab := ⟨⟨25673040286,25673051690,⟨⟨11404025673051690,148353573415336697,1930023080034996806⟩,⟨17117538666866,222267377783507,2890585218039540⟩⟩⟩,⟨329517695,329529377,⟨⟨65020198750137950447,1691679606010302605757,44014955448902281323699⟩,⟨146492188278071,3804336151301949,98873806424165949⟩⟩⟩,⟨2813778,2825348,⟨⟨247120658374415072455347,9644287145346712197428187,376391175724548333076865825⟩,⟨835714966728272,32554712967526329,1268805027573038696⟩⟩⟩,⟨14294,25816,⟨⟨704357242199791128498678510,36651588425753712989985207528,1907211174773478179204770247370⟩,⟨3575402810221127,185703213104827416,9649012449846002450⟩⟩⟩⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
theorem slabS522649_ok : Slab.fold true (atomBand 374494 522649) Slab.nil = slabS522649 :=
  slab_join slabS522649c389531_ok (by decide +kernel)
end ChenLoghat.Dyn
end

/- Wide57Spec -/
section
noncomputable section
namespace ChenLoghat.Dyn
open Finset
open SpectralChen.Resolvent (g g_pos)
set_option maxHeartbeats 900000 in
def scalar (x : ℝ) : Load := fun _ => Jet.pt x 0
set_option maxHeartbeats 900000 in
set_option maxHeartbeats 900000 in
@[simp] lemma scalar_one : scalar 1 = 1 := by funext i; simp [scalar]
lemma scalar_mul (a b : ℝ) : scalar (a*b) = scalar a * scalar b := by
  funext i
  simp [scalar,Jet.pt_mul]
set_option maxHeartbeats 900000 in
lemma scalar_prod {α : Type*} (T : Finset α) (f : α → ℝ) :
    scalar (∏ p ∈ T, f p) = ∏ p ∈ T, scalar (f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => rw [prod_insert ha,prod_insert ha,scalar_mul,ih]
set_option maxHeartbeats 900000 in
lemma dot_mul_scalar (c x : Load) (a : ℝ) : dot c (x * scalar a) = dot c x * a := by
  simp [dot,Jet.dot,scalar,Jet.pt]
  ring
set_option maxHeartbeats 900000 in
lemma dot_sum {α : Type*} (c : Load) (T : Finset α) (f : α → Load) :
    dot c (∑ p ∈ T, f p) = ∑ p ∈ T, dot c (f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih => rw [sum_insert ha,sum_insert ha,dot_add,ih]
set_option maxHeartbeats 900000 in
theorem dot_spec (x : Load) (T : Finset ℕ) :
    dot x (∏ p ∈ T,specWeight p) =
      ∑ A ∈ T.powerset,dot x (∏ p ∈ A,pureWeight p) * ∏ p ∈ T \ A,g p := by
  have h : ∀ p, specWeight p = pureWeight p + scalar (g p) := by
    intro p; funext i
    simp only [specWeight,Pi.add_apply,scalar,add_comm]
  simp_rw [h]
  rw [prod_add,dot_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← scalar_prod,dot_mul_scalar]
set_option maxHeartbeats 900000 in
private lemma translate {α : Type*} (S : Finset α) (W : α→ℝ) (D : ℕ→α→ℝ) (T : Finset ℕ) :
    (∑ i ∈ S, W i * ∏ p ∈ T,(g p-D p i)) =
    ∑ A ∈ T.powerset, ((-1:ℝ)^A.card*(∑ i ∈ S, W i * ∏ p ∈ A,D p i)) *
        ∏ p ∈ T \ A,g p := by
  have hr (i : α) : (∏ p ∈ T,(g p-D p i)) =
      ∑ A ∈ T.powerset, ((-1:ℝ)^A.card * ∏ p ∈ A,D p i) * ∏ p ∈ T \ A,g p := by
    simp_rw [sub_eq_add_neg,add_comm (g _)]
    rw [prod_add]
    exact sum_congr rfl fun A _ => by rw [prod_neg]
  simp_rw [hr,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp_rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring
set_option maxHeartbeats 900000 in
theorem valid_spec {α : Type*} (v : Env) (up : Bool) (S : Finset α)
    (W : α→ℝ) (D : ℕ→α→ℝ)
    (he : ∀ p ∈ v.E, 3≤p) (hw : v.w=specWeight)
    (hm : ∀ T⊆v.E, v.mass ∅ T=∑ i ∈ S, W i * ∏ p ∈ T,(g p-D p i))
    (hcost : ∀ T⊆v.E, |(∑ i ∈ S, W i * ∏ p ∈ T,D p i) -
        (if T=∅ then v.main else 0)| ≤ dot v.rate (∏ p ∈ T,pureWeight p)) :
    Valid v ∅ up ⟨1,1⟩ := by
  intro T hT _
  dsimp only
  have hbase : v.main * ∏ p ∈ T, g p =
      ∑ A ∈ T.powerset, ((-1:ℝ)^A.card * (if A=∅ then v.main else 0)) *
        ∏ p ∈ T \ A, g p := by
    rw [sum_eq_single ∅]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hm T hT,one_mul,mul_one,hw,dot_spec,translate,hbase,←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun A hA => ?_
  have ha := mem_powerset.mp hA
  have hg : 0 ≤ ∏ p ∈ T \ A,g p :=
    prod_nonneg fun p hp => (g_pos (he p (hT (mem_sdiff.mp hp).1))).1.le
  rw [←sub_mul,←mul_sub,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hg
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow]
  have hsign : |sign up| = 1 := by cases up <;>simp [sign]
  rw [hsign,one_mul,one_mul]
  exact hcost A (ha.trans hT)
end ChenLoghat.Dyn
end
end
