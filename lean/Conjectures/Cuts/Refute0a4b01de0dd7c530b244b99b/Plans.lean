import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Energies

/-
SPDX-License-Identifier: Apache-2.0
Plans for the 1, 2, 1 frequency profile.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Reading orders for the three bands, including a central two-layer reading.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

inductive CadencePN where
  | blank | one | two | three | four | twin | rise | wing

inductive TracePN (m : ι → ℕ) (l : ℕ) : CadencePN → (ι → ℕ) → Prop
  | blank : TracePN m l .blank 0
  | one (i) : m i = l → TracePN m l .one (once i)
  | two (i) : m i = l → TracePN m l .two (twice i)
  | three (i j) : m i = l → m j = l+1 → TracePN m l .three (Prism.bump (twice i) j)
  | four (i j) : m i = l → m j = l+1 → TracePN m l .four (Prism.bump (Prism.bump (twice i) j) j)
  | twin (i j) : m i = l → m j = l+1 → TracePN m l .twin (Prism.bump (once i) j)
  | rise (i j) : m i = l → m j = l+1 → TracePN m l .rise (Prism.bump (twice j) i)
  | wing (i j k) : m i = l → m j = l+1 → m k = l+2 →
      TracePN m l .wing (Prism.bump (Prism.bump (twice j) i) k)

def CadencePN.list : CadencePN → ℕ → ℕ
  | .blank => fun _ => 0
  | .one => fun i => if i=0 then 1 else 0
  | .two => fun i => if i=0 then 2 else 0
  | .three => fun i => if i=0 then 2 else if i=1 then 1 else 0
  | .four => fun i => if i=0 ∨ i=1 then 2 else 0
  | .twin => fun i => if i=0 ∨ i=1 then 1 else 0
  | .rise => fun i => if i=0 then 1 else if i=1 then 2 else 0
  | .wing => fun i => if i=1 then 2 else if i=0 ∨ i=2 then 1 else 0

def CadencePN.pattern (l : ℕ) : CadencePN → ℕ → ℕ
  | .blank => 0
  | .one => once l
  | .two => twice l
  | .three => Prism.bump (twice l) (l+1)
  | .four => Prism.bump (Prism.bump (twice l) (l+1)) (l+1)
  | .twin => Prism.bump (once l) (l+1)
  | .rise => Prism.bump (twice (l+1)) l
  | .wing => Prism.bump (Prism.bump (twice (l+1)) l) (l+2)

lemma CadencePN.after_start (a : CadencePN) (l n : ℕ) : a.pattern l (l+n) = a.list n := by
  cases a <;> simp only [pattern,list,once,twice,Prism.bump,Pi.zero_apply] <;> grind

lemma CadencePN.before_start (a : CadencePN) {n l : ℕ} (hl : n < l) :
    a.pattern l n = 0 := by
  cases a <;> simp only [pattern,once,twice,Prism.bump,Pi.zero_apply] <;> grind

lemma CadencePN.after (a : CadencePN) {n : ℕ} (h : 3 ≤ n) : a.list n = 0 := by
  cases a <;> simp only [list] <;> split_ifs <;> omega

lemma positionsPN (a : CadencePN) (l : ℕ) (hm : Function.Injective m)
    (hn : ∀ n, 0 < a.list n → ∃ i, m i = l+n) :
    TracePN m l a (a.pattern l ∘ m) := by
  cases a with
  | blank => exact .blank
  | one =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    rw [CadencePN.pattern,once_pull hm hi]
    exact .one i hi
  | two =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    rw [CadencePN.pattern,twice_pull hm hi]
    exact .two i hi
  | three =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    rw [CadencePN.pattern,bump_pull hm _ hj,twice_pull hm hi]
    exact .three i j hi hj
  | four =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    rw [CadencePN.pattern,bump_pull hm _ hj,bump_pull hm _ hj,twice_pull hm hi]
    exact .four i j hi hj

  | twin =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    rw [CadencePN.pattern,bump_pull hm _ hj,once_pull hm hi]
    exact .twin i j hi hj
  | rise =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    rw [CadencePN.pattern,bump_pull hm _ hi,twice_pull hm hj]
    exact .rise i j hi hj
  | wing =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    obtain ⟨k,hk⟩ := hn 2 (by decide)
    rw [CadencePN.pattern,bump_pull hm _ hk,bump_pull hm _ hi,twice_pull hm hj]
    exact .wing i j k hi hj hk

def CadencePN.test (C : Fontaine p) (s : ℂ_[p]) (a : CadencePN) (x g : ℝ) :=
  ∀ (F : Fontaine p) (l : ℕ), rebase F l = C → ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) (q : ι → ℕ),
    TracePN m l a q → ∀ R ∈ F.T, VExact p (F.atShift l R) x →
      Plays F s R m q (g*threshold p l + (∑ i, (q i:ℝ))*(x*threshold p l)/2)

variable [Fintype ι] {a : CadencePN}

lemma TracePN.play (ht : TracePN m l a q) (htest : a.test (rebase C l) s x g)
    (hR : R ∈ C.T) (hv : VExact p (C.θ R) x) :
    ∃ z ∈ C.T, VExact p (C.atShift l z) x ∧
      Plays C s z m q (g*threshold p l + (∑ i, (q i:ℝ))*(x*threshold p l)/2) := by
  let y := (C.frob l).symm R
  have hy : y ∈ C.T := C.frob_mem l hR
  have hh : VExact p (C.atShift l y) x := by
    rwa [Fontaine.atShift_apply,show C.frob l y = R from (C.frob l).apply_symm_apply R]
  exact ⟨y,hy,hh,htest C l rfl m q ht y hy hh⟩

end OrderTriple.Column
end

/-
Partitions for the three bands and their multiplicative orbits.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band}

def multiplicityPN (_k : Cover) (x : ℝ) : ℕ :=
  if x < 1 then 0 else if x < 10/7 then 1 else if x < 18/5 then 2 else if x < 5 then 1 else 0

def LooksPN (p : Nat.Primes) (k : Cover) (a : CadencePN) (r : ℝ) :=
  ∀ n, multiplicityPN k ((p.val:ℝ)^n*r) = a.list n

structure PlanPN (C : Fontaine p) (s : ℂ_[p]) (k : Cover) (w u v g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter v - meter u
  offer (D : Band) : u ≤ D.lo → D.hi ≤ v → clear cuts D →
    ∃ (a : CadencePN) (b : ℝ → ℝ), LooksPN p k a D.lo ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def PlanPN.restrict (h : PlanPN C s k w u v g) (he : x ≤ g) : PlanPN C s k w u v x :=
  { h with value := he.trans h.value }

def PlanPN.single (ha : 0 < u) (hs : ∀ r, u ≤ r → r < v → LooksPN p k a r)
    {b : ℝ → ℝ} (hb : Segment (a.test C s) w u v b) :
    PlanPN C s k w u v (amount u v b) where
  cuts := ∅
  meter r := amount u r b
  value := by simp [amount]
  offer D hd he _ := by
    refine ⟨a,b,hs _ hd (D.lt.trans_le he),⟨hb.1,?_⟩,?_⟩
    · intro r hr
      exact hb.2 _ ⟨(log_le_log ha hd).trans hr.1,
        hr.2.trans (log_le_log (D.pos.trans D.lt) he)⟩
    unfold cash amount
    rw [eq_sub_iff_add_eq',intervalIntegral.integral_add_adjacent_intervals
      (hb.1.intervalIntegrable ..) (hb.1.intervalIntegrable ..)]

end OrderTriple.Column
end

/-
Joining two adjacent plans and evaluating the constant and empty cases.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band}

def PlanPN.join (h : PlanPN C s k w u v g) (h' : PlanPN C s k w v y z)
    (hv : u ≤ v) (hy : v ≤ y) : PlanPN C s k w u y (g+z) where
  cuts := insert v (h.cuts ∪ h'.cuts)
  meter r := h.meter (min r v) + h'.meter (max r v)
  value := by
    rw [min_eq_right hy,max_eq_left hy,min_eq_left hv,max_eq_right hv]
    linarith only [h.value,h'.value]
  offer D h₁ h₂ hd := by
    rcases le_or_gt v D.lo with he|he
    · obtain ⟨a,b,hs,hb,hr⟩ := h'.offer D he h₂
        (fun t ht => hd t (by simp [ht]))
      have hu := he.trans D.lt.le
      refine ⟨a,b,hs,hb,?_⟩
      rw [hr,min_eq_right hu,min_eq_right he,max_eq_left he,max_eq_left hu]; ring
    have hu := hd v (by simp) he
    obtain ⟨a,b,hs,hb,hr⟩ := h.offer D h₁ hu
      (fun t ht => hd t (by simp [ht]))
    refine ⟨a,b,hs,hb,?_⟩
    rw [hr,min_eq_left hu,min_eq_left he.le,max_eq_right hu,max_eq_right he.le]; ring

def PlanPN.skip (hs : ∀ r, u ≤ r → r < v → LooksPN p k .blank r) :
    PlanPN C s k w u v 0 where
  cuts := ∅
  meter _ := 0
  value := by simp
  offer D h₁ h₂ _ := by
    refine ⟨.blank,fun _ => 0,hs _ h₁ (D.lt.trans_le h₂),⟨continuous_const,?_⟩,?_⟩
    · intro r _
      rw [zero_mul]
      intro F l _ ι _ m q ht R _ _
      cases ht
      simpa using (Plays.start (F:=F) (s:=s) (R:=R) (m:=m))
    simp [cash,amount]

end OrderTriple.Column
end

/-
Only three evaluations are needed to classify each orbit for both profiles.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band}

lemma blank_atPN (k : Cover) (hy : 5 ≤ y) : multiplicityPN k y = 0 := by
  cases k <;> simp only [multiplicityPN] <;> split_ifs <;> linarith

lemma readingsPN (h : 1 ≤ y)
    (h₀ : multiplicityPN k y = a.list 0)
    (h₁ : multiplicityPN k (p.val*y) = a.list 1)
    (h₂ : multiplicityPN k ((p.val:ℝ)^2*y) = a.list 2) : LooksPN p k a y := by
  intro n
  rcases n with _|(_|(_|n))
  · simpa using h₀
  · simpa using h₁
  · exact h₂
  rw [a.after (by omega)]
  apply blank_atPN
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    (5:ℝ) ≤ 2^3*1 := by norm_num
    _ ≤ (p.val:ℝ)^((n+1+1)+1)*y := by
      have h₃ : (2:ℝ)^3 ≤ (p.val:ℝ)^((n+1+1)+1) :=
        (pow_le_pow_left₀ (by norm_num) hp 3).trans (pow_le_pow_right₀ (prime_gt p).le (by omega))
      exact mul_le_mul h₃ h zero_le_one (by positivity)
lemma idlePN (p : Nat.Primes) (hy : 5 ≤ y) : LooksPN p k .blank y := by
  intro n
  exact blank_atPN _ (hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le)))

lemma LooksPN.correct (h : LooksPN p k a (Atlas.factor p l*y)) (hs : 0 < y) (hh : Atlas.factor p l*y < p.val)
    (n : ℕ) : multiplicityPN k (Atlas.factor p n*y) = a.pattern l n := by
  rcases lt_or_ge n l with hl|hl
  · rw [a.before_start hl]
    have hp : (p.val:ℝ) > 0 := lt_trans zero_lt_one (prime_gt p)
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le
      (show n+1 ≤ l from hl)) hs.le
    have hd : Atlas.factor p n*y < 1 := by
      rw [Atlas.factor] at hh ⊢
      rw [pow_succ] at hb
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith
    cases k <;> simp [multiplicityPN,hd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [CadencePN.after_start,← h]
  congr 1
  rw [Atlas.factor,Atlas.factor,pow_add]; ring

end OrderTriple.Column
end

/-
Reading separate layers, in the order used for joint estimates.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

variable {a b c d : ℝ} {i j k : ι}

lemma append_singlePN (h : One C s x g) (ha : Plays C s R m q d) (hj : q j = 0)
    (hR : R ∈ C.T) (hv : VExact p (C.atShift (m j) R) x) :
    Plays C s R m (Prism.bump q j) (d+(g+x/2)*threshold p (m j)) := by
  refine ha.step (by omega) (fun z t _ => ?_)
  rw [hj,tap_zero]
  exact h _ (source_mem C _ hR) hv _ _

lemma One.testPN (ha : One C s x a) : CadencePN.one.test C s x a := by
  intro F l e ι _ m q ht R hR hv
  subst C
  cases ht with
  | one i hi =>
    subst l
    rw [sum_orders_one]
    exact (One.play (m:=m) (i:=i) ha hR hv).lower (le_of_eq (by ring))

lemma Two.testPN (ha : Two C s x a) : CadencePN.two.test C s x a := by
  intro F l e ι _ m q ht R hR hv
  subst C
  cases ht with
  | two i hi =>
    subst l
    rw [sum_orders_two]
    exact (Two.play (m:=m) (i:=i) ha hR hv).lower (le_of_eq (by ring))

lemma Three.testPN (ha : Three C s x a) : CadencePN.three.test C s x a := by
  intro F l e ι _ m q ht R hR hv
  subst C
  cases ht with
  | three i j hi hj =>
    subst l
    rw [sum_order_step,sum_orders_two]
    exact (Three.play (m:=m) (i:=i) ha hR hv hj).lower (le_of_eq (by ring))

lemma double_testPN (ha : Two C s x a) (hb : Two C s (p.val*x) b) :
    CadencePN.four.test C s x (a+b/p.val) := by
  intro F l e ι _ m q ht R hR hv
  subst C
  cases ht with
  | four i j hi hj =>
    subst l
    rw [sum_order_step,sum_order_step,sum_orders_two]
    exact (double_two (m:=m) (i:=i) ha hb hR hv hj).lower (le_of_eq (by ring))

lemma twin_testPN (ha : One C s x a) (hb : One C s (p.val*x) b) :
    CadencePN.twin.test C s x (a+b/p.val) := by
  intro F l e ι _ m q ht R hR hv
  subst C
  cases ht with
  | twin i j hi hj =>
    subst l
    have hij : j ≠ i := fun e => by subst j; omega
    have hz : once i j = 0 := by simp [once,bump_other _ hij]
    have hw : VExact p (F.atShift (m j) R) (p.val*x) := by
      rw [hj]; simpa using next_weight hR hv 1
    have ht := append_singlePN (C:=F) hb (ha.play (m:=m) (i:=i) hR hv) hz hR hw
    apply ht.lower
    rw [sum_order_step,sum_orders_one,hj,threshold,threshold,pow_succ]
    have hp := p.prop.pos
    exact le_of_eq (by field_simp; ring)

lemma double_startPN (hb : Two (rebase C (m i)) s (p.val*x) b) (hR : R ∈ C.T)
    (hv : VExact p (C.atShift (m i) R) x) (hj : m j = m i + 1) :
    Plays C s R m (twice j) ((b+p.val*x)*threshold p (m j)) := by
  have hw : VExact p (C.atShift (m j) R) (p.val*x) := by
    rw [hj]; simpa using next_weight hR hv 1
  have ha : Two (rebase C (m j)) s (p.val*x) b := by
    intro z hz hv'
    obtain ⟨u,w,ht,he⟩ := hb z hz hv'
    exact ⟨u,w,⟨ht.one,ht.two⟩,he⟩
  exact Two.play (m:=m) (i:=j) ha hR hw

lemma rise_testPN (ha : One C s x a) (hb : Two C s (p.val*x) b) :
    CadencePN.rise.test C s x (a+b/p.val) := by
  intro F l e ι _ m q ht R hR hv
  subst C
  cases ht with
  | rise i j hi hj =>
    subst l
    have hij : i ≠ j := fun e => by subst j; omega
    have hz : twice j i = 0 := by simp [twice,once,bump_other _ hij]
    have ht := append_singlePN (C:=F) ha (double_startPN (C:=F) (i:=i) (j:=j) hb hR hv hj) hz hR hv
    apply ht.lower
    rw [sum_order_step,sum_orders_two,hj,threshold,threshold,pow_succ]
    have hp := p.prop.pos
    exact le_of_eq (by field_simp; ring)

lemma wing_testPN (ha : One C s x a) (hb : Two C s (p.val*x) b)
    (hc : One C s ((p.val:ℝ)^2*x) c) :
    CadencePN.wing.test C s x (a+b/p.val+c/(p.val:ℝ)^2) := by
  intro F l e ι _ m q ht R hR hv
  subst C
  cases ht with
  | wing i j k hi hj hk =>
    subst l
    have hij : i ≠ j := fun e => by subst j; omega
    have hki : k ≠ i := fun e => by subst k; omega
    have hkj : k ≠ j := fun e => by subst k; omega
    have hz : twice j i = 0 := by simp [twice,once,bump_other _ hij]
    have hkz : Prism.bump (twice j) i k = 0 := by
      simp [twice,once,bump_other _ hki,bump_other _ hkj]
    have hw : VExact p (F.atShift (m k) R) ((p.val:ℝ)^2*x) := by
      rw [hk]; exact next_weight hR hv 2
    have ht := append_singlePN (C:=F) ha (double_startPN (C:=F) (i:=i) (j:=j) hb hR hv hj) hz hR hv
    apply (append_singlePN (C:=F) hc ht hkz hR hw).lower
    rw [sum_order_step,sum_order_step,sum_orders_two,hj,hk,threshold,threshold,threshold,
      pow_succ,pow_add]
    have hp := p.prop.pos
    exact le_of_eq (by field_simp; ring)

end OrderTriple.Column
end

/-
Stacking readings from separate frequency intervals.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band} {f h j : ℝ → ℝ}

lemma one_segPN (hf : Segment (One C s) w u v f) :
    Segment (CadencePN.one.test C s) w u v f :=
  ⟨hf.1,fun t ht => (hf.2 t ht).testPN⟩

lemma two_segPN (hf : Segment (Two C s) w u v f) :
    Segment (CadencePN.two.test C s) w u v f :=
  ⟨hf.1,fun t ht => (hf.2 t ht).testPN⟩

lemma foldPN_rise (hf : Segment (One C s) w y z f) (hh : Segment (Two C s) w u v h)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (h₁ : u ≤ p.val*y) (h₂ : p.val*z ≤ v)
    : Segment (CadencePN.rise.test C s) w y z
      (fun r => f r + moved p.val h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := rise_testPN (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht hu)
  rw [mul_div_cancel_left₀ _ hp.ne',← add_mul] at hs
  exact hs

lemma foldPN_three (hf : Segment (Two C s) w y z f) (hh : Segment (One C s) w u v h)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (h₁ : u ≤ p.val*y) (h₂ : p.val*z ≤ v)
    : Segment (CadencePN.three.test C s) w y z
      (fun r => f r + moved p.val h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := three_isolated (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht hu)
  rw [mul_div_cancel_left₀ _ hp.ne',← add_mul] at hs
  exact hs.testPN

lemma foldPN_four (hf : Segment (Two C s) w y z f) (hh : Segment (Two C s) w u v h)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (h₁ : u ≤ p.val*y) (h₂ : p.val*z ≤ v)
    : Segment (CadencePN.four.test C s) w y z
      (fun r => f r + moved p.val h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := double_testPN (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht hu)
  rw [mul_div_cancel_left₀ _ hp.ne',← add_mul] at hs
  exact hs

lemma foldPN_twin (hf : Segment (One C s) w y z f) (hh : Segment (One C s) w u v h)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (h₁ : u ≤ p.val*y) (h₂ : p.val*z ≤ v)
    : Segment (CadencePN.twin.test C s) w y z
      (fun r => f r + moved p.val h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := twin_testPN (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht hu)
  rw [mul_div_cancel_left₀ _ hp.ne',← add_mul] at hs
  exact hs

lemma foldPN_wing (hf : Segment (One C s) w y z f) (hh : Segment (Two C s) w u v h)
    (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (h₁ : u ≤ p.val*y) (h₂ : p.val*z ≤ v)
    (hj : Segment (One C s) w (18/5) 5 j)
    (h₃ : 18/5 ≤ (p.val:ℝ)^2*y) (h₄ : (p.val:ℝ)^2*z ≤ 5)
    : Segment (CadencePN.wing.test C s) w y z
      (fun r => f r + moved p.val h r + moved ((p.val:ℝ)^2) j r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨(hf.1.add (moved_cont _ hh.1)).add (moved_cont _ hj.1),fun t ht => ?_⟩
  have hs := wing_testPN (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht hu) (hj.move (pow_pos hp 2) h₃ h₄ hy hz _ ht (by norm_num))
  rw [mul_div_cancel_left₀ _ hp.ne',mul_div_cancel_left₀ _ (pow_pos hp 2).ne',← add_mul,← add_mul] at hs
  exact hs

end OrderTriple.Column
end

/-
The orbit partitions at 2 and 3 and disjoint bands for all larger primes.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band} {f h j : ℝ → ℝ}

lemma lookPN20 (hp : p.val = 2) (y : ℝ) (hl : 1 ≤ y) (hh : y < (5/4)) :
    LooksPN p k .wing y := by
  apply readingsPN (by linarith) <;> simp only [multiplicityPN,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookPN21 (hp : p.val = 2) (y : ℝ) (hl : (5/4) ≤ y) (hh : y < (10/7)) :
    LooksPN p k .rise y := by
  apply readingsPN (by linarith) <;> simp only [multiplicityPN,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookPN22 (hp : p.val = 2) (y : ℝ) (hl : (10/7) ≤ y) (hh : y < (9/5)) :
    LooksPN p k .four y := by
  apply readingsPN (by linarith) <;> simp only [multiplicityPN,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookPN23 (hp : p.val = 2) (y : ℝ) (hl : (9/5) ≤ y) (hh : y < 2) :
    LooksPN p k .three y := by
  apply readingsPN (by linarith) <;> simp only [multiplicityPN,CadencePN.list] <;>
    norm_num [hp] <;> grind

def coverPlanPN2 (hp : p.val = 2) {f r u v : ℝ → ℝ}
    (hf : Segment (CadencePN.wing.test C s) w 1 (5/4) f)
    (hr : Segment (CadencePN.rise.test C s) w (5/4) (10/7) r)
    (hu : Segment (CadencePN.four.test C s) w (10/7) (9/5) u)
    (hv : Segment (CadencePN.three.test C s) w (9/5) 2 v)
    (hg : g ≤ amount 1 (5/4) f + amount (5/4) (10/7) r + amount (10/7) (9/5) u + amount (9/5) 2 v) :
    PlanPN C s k w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  exact ((((PlanPN.single zero_lt_one (lookPN20 hp) hf).join
    (PlanPN.single (by norm_num) (lookPN21 hp) hr) (by norm_num) (by norm_num)).join
    (PlanPN.single (by norm_num) (lookPN22 hp) hu) (by norm_num) (by norm_num)).join
    (PlanPN.single (by norm_num) (lookPN23 hp) hv) (by norm_num) (by norm_num)).restrict hg

lemma lookPN30 (hp : p.val = 3) (y : ℝ) (hl : 1 ≤ y) (hh : y < (6/5)) :
    LooksPN p k .rise y := by
  apply readingsPN (by linarith) <;> simp only [multiplicityPN,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookPN31 (hp : p.val = 3) (y : ℝ) (hl : (6/5) ≤ y) (hh : y < (10/7)) :
    LooksPN p k .twin y := by
  apply readingsPN (by linarith) <;> simp only [multiplicityPN,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookPN32 (hp : p.val = 3) (y : ℝ) (hl : (10/7) ≤ y) (hh : y < (5/3)) :
    LooksPN p k .three y := by
  apply readingsPN (by linarith) <;> simp only [multiplicityPN,CadencePN.list] <;>
    norm_num [hp] <;> grind

lemma lookPN33 (hp : p.val = 3) (y : ℝ) (hl : (5/3) ≤ y) (hh : y < 3) :
    LooksPN p k .two y := by
  apply readingsPN (by linarith) <;> simp only [multiplicityPN,CadencePN.list] <;>
    norm_num [hp] <;> grind

def coverPlanPN3 (hp : p.val = 3) {f r u v : ℝ → ℝ}
    (hf : Segment (CadencePN.rise.test C s) w 1 (6/5) f)
    (hr : Segment (CadencePN.twin.test C s) w (6/5) (10/7) r)
    (hu : Segment (CadencePN.three.test C s) w (10/7) (5/3) u)
    (hv : Segment (CadencePN.two.test C s) w (5/3) 3 v)
    (hg : g ≤ amount 1 (6/5) f + amount (6/5) (10/7) r + amount (10/7) (5/3) u + amount (5/3) 3 v) :
    PlanPN C s k w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  exact ((((PlanPN.single zero_lt_one (lookPN30 hp) hf).join
    (PlanPN.single (by norm_num) (lookPN31 hp) hr) (by norm_num) (by norm_num)).join
    (PlanPN.single (by norm_num) (lookPN32 hp) hu) (by norm_num) (by norm_num)).join
    (PlanPN.single (by norm_num) (lookPN33 hp) hv) (by norm_num) (by norm_num)).restrict hg

lemma lookPN50 (hp : 5 ≤ p.val) (y : ℝ) (hl : 1 ≤ y) (hh : y < (10/7)) :
    LooksPN p k .one y := by
  have hp' : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  have hy : 1 ≤ y := by linarith
  refine readingsPN hy ?_ ((blank_atPN _ ?_).trans rfl) ((blank_atPN _ ?_).trans rfl)
  · simp only [multiplicityPN,CadencePN.list]; norm_num; grind
  · simpa using mul_le_mul hp' hy zero_le_one (by positivity)
  · have hs : (5:ℝ) ≤ (p.val:ℝ)^2 := by nlinarith
    simpa using mul_le_mul hs hy zero_le_one (by positivity)

lemma lookPN51 (hp : 5 ≤ p.val) (y : ℝ) (hl : (10/7) ≤ y) (hh : y < (18/5)) :
    LooksPN p k .two y := by
  have hp' : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  have hy : 1 ≤ y := by linarith
  refine readingsPN hy ?_ ((blank_atPN _ ?_).trans rfl) ((blank_atPN _ ?_).trans rfl)
  · simp only [multiplicityPN,CadencePN.list]; norm_num; grind
  · simpa using mul_le_mul hp' hy zero_le_one (by positivity)
  · have hs : (5:ℝ) ≤ (p.val:ℝ)^2 := by nlinarith
    simpa using mul_le_mul hs hy zero_le_one (by positivity)

lemma lookPN52 (hp : 5 ≤ p.val) (y : ℝ) (hl : (18/5) ≤ y) (hh : y < 5) :
    LooksPN p k .one y := by
  have hp' : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  have hy : 1 ≤ y := by linarith
  refine readingsPN hy ?_ ((blank_atPN _ ?_).trans rfl) ((blank_atPN _ ?_).trans rfl)
  · simp only [multiplicityPN,CadencePN.list]; norm_num; grind
  · simpa using mul_le_mul hp' hy zero_le_one (by positivity)
  · have hs : (5:ℝ) ≤ (p.val:ℝ)^2 := by nlinarith
    simpa using mul_le_mul hs hy zero_le_one (by positivity)

def coverPlanPN5 (hp : 5 ≤ p.val) {f r u : ℝ → ℝ}
    (hf : Segment (CadencePN.one.test C s) w 1 (10/7) f)
    (hr : Segment (CadencePN.two.test C s) w (10/7) (18/5) r)
    (hu : Segment (CadencePN.one.test C s) w (18/5) 5 u)
    (hg : g ≤ amount 1 (10/7) f + amount (10/7) (18/5) r + amount (18/5) 5 u) :
    PlanPN C s k w 1 p.val g := by
  have hp' : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  exact ((((PlanPN.single zero_lt_one (lookPN50 hp) hf).join
    (PlanPN.single (by norm_num) (lookPN51 hp) hr) (by norm_num) (by norm_num)).join
    (PlanPN.single (by norm_num) (lookPN52 hp) hu) (by norm_num) (by norm_num)).join
    (PlanPN.skip (fun _ hy _ => idlePN p hy)) (by norm_num) hp').restrict (by simpa using hg)

end OrderTriple.Column
end

/-
The total separate payment by partitioning and adding the integrals.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : CadencePN} {u v y z : ℝ} {D : Band} {f h j : ℝ → ℝ}

def stackPN2 (hp : p.val = 2) (hf : Segment (One C s) w 1 (10/7) f)
    (hh : Segment (Two C s) w (10/7) (18/5) h) (hj : Segment (One C s) w (18/5) 5 j)
    (hg : g ≤ amount 1 (10/7) f + amount (10/7) (18/5) h + amount (18/5) 5 j) : PlanPN C s k w 1 p.val g := by
  refine coverPlanPN2 hp
    (foldPN_wing (hf.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hh (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp])
      hj (by norm_num [hp]) (by norm_num [hp]))
    (foldPN_rise (hf.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hh (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (foldPN_four (hh.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hh (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (foldPN_three (hh.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hj (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add (f:=fun r => f r + moved p.val h r) (hf.1.add (moved_cont _ hh.1)) (moved_cont _ hj.1),
    amount_add hf.1 (moved_cont _ hh.1),
    amount_add hf.1 (moved_cont _ hh.1),
    amount_add hh.1 (moved_cont _ hh.1),
    amount_add hh.1 (moved_cont _ hj.1)]
  rw [amount_move (hp') (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < (5/4))]
  rw [amount_move ((pow_pos hp' 2)) (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < (5/4))]
  rw [amount_move (hp') (by norm_num : (0:ℝ) < (5/4)) (by norm_num : (0:ℝ) < (10/7))]
  rw [amount_move (hp') (by norm_num : (0:ℝ) < (10/7)) (by norm_num : (0:ℝ) < (9/5))]
  rw [amount_move (hp') (by norm_num : (0:ℝ) < (9/5)) (by norm_num : (0:ℝ) < 2)]
  norm_num [hp]
  linear_combination -amount_sum (u:=1) (y:=(5/4)) (v:=(10/7)) hf.1 -
    amount_sum (u:=(10/7)) (y:=(9/5)) (v:=(18/5)) hh.1 -
    amount_sum (u:=(9/5)) (y:=2) (v:=(18/5)) hh.1 -
    amount_sum (u:=2) (y:=(5/2)) (v:=(18/5)) hh.1 -
    amount_sum (u:=(5/2)) (y:=(20/7)) (v:=(18/5)) hh.1 -
    amount_sum (u:=(18/5)) (y:=4) (v:=5) hj.1

def stackPN3 (hp : p.val = 3) (hf : Segment (One C s) w 1 (10/7) f)
    (hh : Segment (Two C s) w (10/7) (18/5) h) (hj : Segment (One C s) w (18/5) 5 j)
    (hg : g ≤ amount 1 (10/7) f + amount (10/7) (18/5) h + amount (18/5) 5 j) : PlanPN C s k w 1 p.val g := by
  refine coverPlanPN3 hp
    (foldPN_rise (hf.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hh (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (foldPN_twin (hf.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hj (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (foldPN_three (hh.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hj (by norm_num) (by norm_num) (by norm_num) (by norm_num [hp]) (by norm_num [hp]))
    (two_segPN (hh.inside (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (hg.trans_eq ?_)
  have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  rw [amount_add hf.1 (moved_cont _ hh.1),
    amount_add hf.1 (moved_cont _ hj.1),
    amount_add hh.1 (moved_cont _ hj.1)]
  rw [amount_move (hp') (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < (6/5))]
  rw [amount_move (hp') (by norm_num : (0:ℝ) < (6/5)) (by norm_num : (0:ℝ) < (10/7))]
  rw [amount_move (hp') (by norm_num : (0:ℝ) < (10/7)) (by norm_num : (0:ℝ) < (5/3))]
  norm_num [hp]
  linear_combination -amount_sum (u:=1) (y:=(6/5)) (v:=(10/7)) hf.1 -
    amount_sum (u:=(10/7)) (y:=(5/3)) (v:=(18/5)) hh.1 -
    amount_sum (u:=(5/3)) (y:=3) (v:=(18/5)) hh.1 -
    amount_sum (u:=(18/5)) (y:=(30/7)) (v:=5) hj.1

def stackPN5 (hp : 5 ≤ p.val) (hf : Segment (One C s) w 1 (10/7) f)
    (hh : Segment (Two C s) w (10/7) (18/5) h) (hj : Segment (One C s) w (18/5) 5 j)
    (hg : g ≤ amount 1 (10/7) f + amount (10/7) (18/5) h + amount (18/5) 5 j) : PlanPN C s k w 1 p.val g := by
  exact coverPlanPN5 hp (one_segPN hf) (two_segPN hh) (one_segPN hj) hg

theorem stackPN (hf : Segment (One C s) w 1 (10/7) f)
    (hh : Segment (Two C s) w (10/7) (18/5) h) (hj : Segment (One C s) w (18/5) 5 j)
    (hg : g ≤ amount 1 (10/7) f + amount (10/7) (18/5) h + amount (18/5) 5 j) : Nonempty (PlanPN C s k w 1 p.val g) := by
  rcases prime_cases p with hp|hp|hp
  · exact ⟨stackPN2 hp hf hh hj hg⟩
  · exact ⟨stackPN3 hp hf hh hj hg⟩
  exact ⟨stackPN5 (by omega) hf hh hj hg⟩

end OrderTriple.Column
end

/-
A payment includes a realizable plan and a two-sided upper bound.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Energy
def BPN (_k : Cover) := log (10/7) + 2*(log (18/5)-log (10/7)) + (log 5-log (18/5))

def scalarPN (k : Cover) (p : Nat.Primes) := overlapPN k p.val + overlapPN k (p.val^2 : ℕ)

lemma scalar_nonnegPN (k : Cover) (p : Nat.Primes) : 0 ≤ scalarPN k p := by
  have h (a b : Cell) (q : ℝ) (ha : 0 ≤ a.order) (hb : 0 ≤ b.order) :
      0 ≤ intersection a b q :=
    mul_nonneg (mul_nonneg ha hb) (le_max_left ..)
  unfold scalarPN overlapPN; repeat' first | apply add_nonneg | apply h
  all_goals norm_num [LPN,MPN,HPN]

variable {p : Nat.Primes} {F : Fontaine p} {s : ℂ_[p]} {g w c : ℝ} {k : Cover}

structure PayPN (F : Fontaine p) (s : ℂ_[p]) (k : Cover) (w g : ℝ) : Prop where
  plan : Nonempty (PlanPN F s k w 1 p.val g)
  upper : ∀ c, VExact p s c → 0 ≤ c → 0 ≤ w →
    g ≤ scalarPN k p+BPN k/2*w ∧ g ≤ scalarPN k p+RPN k*c-BPN k/2*w

lemma envelopePN (hs : VExact p s c) (hc : 0 ≤ c) (hw : 0 ≤ w) (h : PayPN F s k w g) :
    g ≤ scalarPN k p+BPN k/2*w ∧ g ≤ scalarPN k p+RPN k*c-BPN k/2*w :=
  h.upper c hs hc hw

lemma PayPN.iso {f h j : ℝ → ℝ} (hf : Segment (One F s) w 1 (10/7) f)
    (hh : Segment (Two F s) w (10/7) (18/5) h) (hj : Segment (One F s) w (18/5) 5 j)
    (hg : g ≤ amount 1 (10/7) f + amount (10/7) (18/5) h + amount (18/5) 5 j) :
    PayPN F s k w g := by
  refine ⟨stackPN hf hh hj hg,fun c hs _ hw => ?_⟩
  have ha := scalar_nonnegPN k p
  obtain ⟨h₁,h₂⟩ := caps_one hs (by norm_num) (by norm_num) hw hf
  obtain ⟨h₃,h₄⟩ := caps_two hs (by norm_num) (by norm_num) hw hh
  obtain ⟨h₅,h₆⟩ := caps_one hs (by norm_num) (by norm_num) hw hj
  rw [BPN,R_valPN]
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆
  constructor <;> linarith

end OrderTriple.Column
end

/-
Rescaling weights and gross payments.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}

open Energy
variable {k : Cover} {c : ℝ}

def scalarPS (k : Cover) (p : Nat.Primes) := overlapPS k p.val + overlapPS k (p.val^2 : ℕ)

lemma scalar_valPS (k : Cover) (p : Nat.Primes) : scalarPS k p = scalarPN k p / 35 := by
  rcases prime_cases p with hp|hp|hp
  · norm_num [scalarPS,scalarPN,hp,overlapPS,overlapPN,intersection,LPN,MPN,HPN,LPS,MPS,HPS]
  · norm_num [scalarPS,scalarPN,hp,overlapPS,overlapPN,intersection,LPN,MPN,HPN,LPS,MPS,HPS]
  have h : 5 ≤ p.val := by omega
  have h' : 5 ≤ p.val ^ 2 := h.trans (Nat.le_self_pow (by decide) p.val)
  rw [scalarPS,scalarPN,largePS _ (by exact_mod_cast h),largePS _ (by exact_mod_cast h'),
    largePN _ (by exact_mod_cast h),largePN _ (by exact_mod_cast h'),zero_add,zero_div]

def PayPS (F : Fontaine p) (s : ℂ_[p]) (k : Cover) (w g : ℝ) := PayPN F s k (35*w) (35*g)

lemma envelopePS (hs : VExact p s c) (hc : 0 ≤ c) (hw : 0 ≤ w) (h : PayPS C s k w g) :
    g ≤ scalarPS k p+BPN k/2*w ∧ g ≤ scalarPS k p+RPS k*c-BPN k/2*w := by
  obtain ⟨h₁,h₂⟩ := envelopePN hs hc (by positivity : 0 ≤ 35*w) h
  rw [scalar_valPS,R_valPS]
  rw [R_valPN] at h₂
  constructor <;> linarith

end OrderTriple.Column
end
