import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Profiles

noncomputable section
namespace L4Edge
open Finset
open scoped Classical

variable {N H n d p q r z : ℕ} {m : ℝ} {a : Ar}

theorem left_regular (h : Level N m) (z j : ℕ) (w : Finset ℕ) :
    Regular (leftRow N m z j w) := by
  intro d p q hd hp hq he h₁ h₂
  obtain ⟨_,hpa,hpb,hpc⟩ := ridge_support (left_active h₁)
  obtain ⟨_,hqa,_,hqc⟩ := ridge_support (left_active h₂)
  have hd' : 1 < d := by
    by_contra ht
    have ho : d = 1 := by omega
    exact cross_composite hpa hpc (by simpa [ho] using hp.1)
  obtain ⟨hep,_,hdp⟩ := (pass_mul hp.1 hd).mp hpa
  obtain ⟨_,hex,_⟩ := (pass_mul hq.1 hd).mp hqa
  obtain ⟨hz,hzd⟩ := (clean_mul hp.1.pos hd).mp hpb
  have hzp := hz _ hp.1.mem_primeFactors_self
  have hb : |(-factor N m d)*Signs.atom false j w d.minFac| ≤ 1 := by
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Signs.abs_atom ..)).trans (factor_abs h _)
  refine ⟨_,damp N m,hb,damp_anti h,damp_range N m,?_⟩
  intro r hr hr₁ hr₂
  have hr₀ := Nat.mul_pos hr.pos hd
  have ht := hp.middle hr hr₁
  have hn : ¬r ∣ d := by
    intro hv
    have hu := hp.2 _ (hr.mem_primeFactors hv hd.ne')
    exact hep ((le_antisymm hr₁ hu).symm ▸ hv)
  have hx := (expo_mono N hr.pos hr₂).trans_lt hex
  have hp₁ := (pass_mul hr hd).mpr ⟨hn,hx,hdp⟩
  have hp₂ := (clean_mul hr.pos hd).mpr
    ⟨by simpa [Clean,primeFac hr] using hzp.trans_le hr₁,hzd⟩
  have hp₃ : Cross N m (r*d) := by
    refine ⟨hpc.1.trans (expo_mono N (Nat.mul_pos hp.1.pos hd) (Nat.mul_le_mul_right d hr₁)),?_,?_⟩
    · rw [ht.minimum hd',← hp.minimum hd']
      exact hpc.2.1
    have hu := hqc.2.2
    rw [hq.minimum hd'] at hu
    rw [ht.minimum hd']
    exact (expo_mono N (Nat.div_pos (by rw [← ht.minimum hd']; exact Nat.minFac_le hr₀)
      (Nat.minFac_pos d)) (Nat.div_le_div_right (Nat.mul_le_mul_right d hr₂))).trans_lt hu
  rw [leftRow,ar_apply hr₀,ridge,ar_apply hr₀,ite_eq_left ⟨hp₁,hp₂,hp₃⟩,ht.minimum hd',
    factor_mul_last hr hd hn,shade_damp h hx,mul_right_comm]

def Segment (T : ℕ → Prop) : Prop :=
  ∀ a b c : ℕ, a ≤ b → b ≤ c → T a → T c → T b

def clip (a : Ar) (T : ℕ → Prop) : Ar := ar fun n => if T n then a n else 0

theorem clip_eq (a : Ar) (T : ℕ → Prop) (n : ℕ) :
    clip a T n = if T n then a n else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [clip]
  rw [clip,ar_apply hn]

theorem clip_active {T : ℕ → Prop} (ht : clip a T n ≠ 0) : T n ∧ a n ≠ 0 := by
  rw [clip_eq] at ht
  split at ht
  next h => exact ⟨h,ht⟩
  contradiction

theorem Regular.clip {a : Ar} {T : ℕ → Prop} (h : Regular a) (ht : Segment T) :
    Regular (L4Edge.clip a T) := by
  intro d p q hd hp hq he h₁ h₂
  obtain ⟨ha,hb⟩ := clip_active h₁
  obtain ⟨hc,he'⟩ := clip_active h₂
  obtain ⟨c,g,h₀,hg,hg',hg''⟩ := h d p q hd hp hq he hb he'
  refine ⟨c,g,h₀,hg,hg',?_⟩
  intro r hr hr₁ hr₂
  rw [clip_eq,ite_eq_left (ht _ _ _ (Nat.mul_le_mul_right d hr₁) (Nat.mul_le_mul_right d hr₂)
    ha hc),hg'' r hr hr₁ hr₂]

structure Row (N : ℕ) (m : ℝ) (z : ℕ) (a : Ar) : Prop where
  bound : ∀ n : ℕ, 0 < n → |a n| ≤ (n.divisors.card:ℝ)
  support : ∀ n : ℕ, a n ≠ 0 → m ≤ expo N n ∧ Clean z n
  smooth : Regular (clip a fun n => expo N n ≤ 0.55)

theorem tau_one (hn : 0 < n) : (1:ℝ) ≤ n.divisors.card := by
  exact_mod_cast (show 1 ≤ n.divisors.card from
    card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩)

theorem expo_segment (N : ℕ) (t : ℝ) : Segment (fun n => expo N n ≤ t) := by
  intro a b c _ hbc ha hc
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · rw [expo_zero]
    exact (div_nonneg (Real.log_natCast_nonneg c) (Real.log_natCast_nonneg N)).trans hc
  exact (expo_mono N hb hbc).trans hc

theorem left_row (h : Level N m) (z j : ℕ) (w : Finset ℕ) : Row N m z (leftRow N m z j w) := by
  refine ⟨?_,?_,(left_regular h z j w).clip (expo_segment N _)⟩
  · intro n hn
    rw [leftRow,ar_apply hn,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Signs.abs_atom ..)).trans
      ((ridge_abs h _ _).trans (tau_one hn))
  intro n hn
  obtain ⟨_,_,hz,hc⟩ := ridge_support (left_active hn)
  exact ⟨hc.1,hz⟩

theorem right_row (H N : ℕ) (m : ℝ) (z j : ℕ) (w : Finset ℕ) :
    Row N m z (rightRow H N m z j w) := by
  refine ⟨?_,fun _ hn => right_active hn,
    (right_constant H N m z j w).regular.clip (expo_segment N _)⟩
  intro n hn
  rw [rightRow,ar_apply hn]
  split
  · exact (Signs.abs_atom ..).trans (tau_one hn)
  rw [abs_zero]
  positivity

def SmallCut (N : ℕ) (m : ℝ) (z : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ z → expo N p < floorExp m

theorem far_row (h : Level N m) (hz : SmallCut N m z) : Row N m z (far N m) := by
  refine ⟨fun _ hn => (far_abs ..).trans (tau_one hn),?_,
    (far_constant N m).regular.clip (expo_segment N _)⟩
  intro n hn
  obtain ⟨hp,he⟩ := far_support hn
  have ht : z < n := lt_of_not_ge fun hw => ((hz n hp hw).trans (floor_lt h)).not_ge he
  exact ⟨he,by simpa [Clean,primeFac hp] using ht⟩

theorem partner_row (h : Level N m) (hz : SmallCut N m z) :
    Row N m z (partner N m) := by
  refine ⟨fun _ hn => partner_abs h hn,?_,ConstantOnPrimes.regular ?_⟩
  · intro n hn
    obtain ⟨he,hr⟩ := partner_support hn
    exact ⟨he,fun p hp => lt_of_not_ge fun hw =>
      (hz p (Nat.prime_of_mem_primeFactors hp) hw).not_ge (hr _ hp)⟩
  apply partner_constant h _ (fun _ hn => (clip_active hn).1)
  intro n _ hn
  rw [clip_eq,ite_eq_left hn]

end L4Edge
end
