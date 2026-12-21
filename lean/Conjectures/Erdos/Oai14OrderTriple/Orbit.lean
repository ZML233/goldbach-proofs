import Conjectures.Erdos.Oai14OrderTriple.Rectangular
import Conjectures.Erdos.Oai14OrderTriple.Stability
import Conjectures.Erdos.Oai14OrderTriple.Symmetric

/-
SPDX-License-Identifier: Apache-2.0
Subdivision by the ordinary diameter and additivity of both band measures.
-/
noncomputable section
namespace OrderTriple.Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets.Frame
open Real Finset Filter NumberField
open scoped BigOperators Classical Matrix
variable {ι κ α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {K : Type} [Field K] [NumberField K] {v : FinPlace K} {P : Prism v.resPrime K}
    {f : ι → Band} {a : ι → Gal(K/ℚ) → α → ℕ}
    {e : α → β} {F : Matrix β β (𝓞 K)} {r : β → ℝ}
    {m N l : ℕ} {D E B : Band} {d t c U z y : ℝ}
    {Z : ScaledModel v c} {I : Sector} {b : Budget v.resPrime}
    {T : Frame Z.series P b} {M : Mosaic v.resPrime f} {A : ↥M.pieces}
    {W : World Z.series} {x : W.Val (fun _ => β → 𝓞 K)} {u : 𝓞 K}
structure Halves (B D E : Band) : Prop where
  left : D.lo = B.lo
  right : E.hi = B.hi
  mid : D.hi = E.lo

lemma Halves.first (h : Halves B D E) : D ≤ B :=
  Band.le_iff.mpr ⟨h.left.ge, h.mid.le.trans (E.lt.le.trans h.right.le)⟩

lemma Halves.last (h : Halves B D E) : E ≤ B :=
  Band.le_iff.mpr ⟨h.left.ge.trans (D.lt.le.trans h.mid.le),h.right.le⟩

lemma Halves.width (h : Halves B D E) : B.width = D.width + E.width := by
  rw [Band.width,Band.width,Band.width,h.left,h.right,h.mid]; ring

lemma Halves.len (h : Halves B D E) : B.len = D.len + E.len := by
  rw [Band.len_eq,Band.len_eq,Band.len_eq,h.left,h.right,h.mid]; ring

lemma subdivide (S : Band → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ D ≤ B, D.hi-D.lo ≤ δ → S D)
    (hj : ∀ A ≤ B, ∀ D E, Halves A D E → S D → S E → S A) : S B := by
  suffices hh : ∀ n : ℕ, ∀ A ≤ B, A.hi-A.lo ≤ n*δ → S A by
    obtain ⟨n,hn⟩ := exists_nat_gt ((B.hi-B.lo)/δ)
    exact hh n B le_rfl ((div_lt_iff₀ hδ).mp hn).le
  intro n
  induction n with
  | zero =>
    intro A _ ha
    rw [Nat.cast_zero,zero_mul] at ha
    exact (not_le.mpr A.lt (sub_nonpos.mp ha)).elim
  | succ n ih =>
    intro A hA ha
    rw [Nat.cast_succ] at ha
    by_cases hn : n = 0
    · subst n; exact hs _ hA (by simpa using ha)
    have hp : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hh := mul_le_mul_of_nonneg_right hp hδ.le
    let x := (A.lo + A.hi)/2
    have h₁ : A.lo < x := by unfold x; linarith [A.lt]
    have h₂ : x < A.hi := by unfold x; linarith [A.lt]
    let D : Band := ⟨A.lo,x,A.pos,h₁⟩
    let E : Band := ⟨x,A.hi,A.pos.trans h₁,h₂⟩
    have hc : Halves A D E := ⟨rfl,rfl,rfl⟩
    exact hj A hA D E hc (ih D (hc.first.trans hA) (by dsimp [D,x]; linarith))
      (ih E (hc.last.trans hA) (by dsimp [E,x]; linarith))

end OrderTriple.Atlas
end

/-
SPDX-License-Identifier: Apache-2.0
The possible lists of nonzero orders along a multiplicative orbit.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
inductive Cadence where
  | blank | one | two | three | extra | four

def Cadence.test (C : Fontaine p) (s : ℂ_[p]) : Cadence → ℝ → ℝ → Prop
  | .blank => fun _ g => g = 0
  | .one => One C s
  | .two => Two C s
  | .three => Three C s
  | .extra => Extra C s
  | .four => fun x g => (x = 0 ∧ Four C s g) ∨
      ∃ u v, Two C s x u ∧ Two C s (p.val*x) v ∧ g = u+v/p.val

inductive Trace (m : ι → ℕ) (l : ℕ) : Cadence → (ι → ℕ) → Prop
  | blank : Trace m l .blank 0
  | one (i) : m i = l → Trace m l .one (once i)
  | two (i) : m i = l → Trace m l .two (twice i)
  | three (i j) : m i = l → m j = l+1 → Trace m l .three (Prism.bump (twice i) j)
  | extra (i j k) : m i = l → m j = l+1 → m k = l+2 →
      Trace m l .extra (Prism.bump (Prism.bump (twice i) j) k)
  | four (i j) : m i = l → m j = l+1 → Trace m l .four (Prism.bump (Prism.bump (twice i) j) j)

variable [Fintype ι]
lemma sum_order_step (q : ι → ℕ) (i : ι) :
    ∑ j, (Prism.bump q i j:ℝ) = (∑ j, (q j:ℝ))+1 := by exact_mod_cast sum_bump q i

lemma sum_orders_one (i : ι) : ∑ j,(once i j:ℝ) = 1 := by
  rw [once,sum_order_step]; simp
lemma sum_orders_two (i : ι) : ∑ j,(twice i j:ℝ) = 2 := by
  rw [twice,sum_order_step,sum_orders_one]; norm_num

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Two unrestricted pairs also apply at a prime where the orbits overlap.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
variable {i j : ι} {d b : ℝ}

lemma Two.append (h : Two C s x g) (ha : Plays C s R m q d) (hj : q j = 0)
    (hR : R ∈ C.T) (hv : VExact p (C.atShift (m j) R) x) :
    Plays C s R m (Prism.bump (Prism.bump q j) j) (d + (g+x)*threshold p (m j)) := by
  obtain ⟨a,b,hab,he⟩ := h (C.frob (m j) R) (source_mem C _ hR) hv
  have h₁ : Plays C s R m (Prism.bump q j) (d+a*threshold p (m j)) := by
    refine ha.step (by omega) (fun z t _ => ?_)
    rw [hj,tap_zero]
    exact hab.one ..
  have h₂ : Plays C s R m (Prism.bump (Prism.bump q j) j)
      (d+a*threshold p (m j)+b*threshold p (m j)) := by
    refine h₁.step (by simp [hj]) (fun z t hz => ?_)
    have hz' := hz j 0 (by simp [hj])
    rw [tap_zero] at hz'
    rw [bump_self,hj,zero_add,tap_one]
    exact hab.two _ _ hz'
  rw [add_assoc,← add_mul] at h₂
  exact h₂.lower (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (threshold_pos ..).le))

lemma next_weight (hR : R ∈ C.T) (hv : VExact p (C.atShift l R) x) (n : ℕ) :
    VExact p (C.atShift (l+n) R) ((p.val:ℝ)^n*x) := by
  have h := hv.pow (p.val^n)
  rw [Fontaine.atShift_apply,Fontaine.frob_teich _ _ hR] at h
  rw [Fontaine.atShift_apply,Fontaine.frob_teich _ _ hR,pow_add,pow_mul,map_pow C.θ _ (p.val^n)]
  simpa only [Nat.cast_pow] using h

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Exact discount when two unrestricted two-row tests are concatenated.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
variable {i j : ι} {d b : ℝ}

lemma double_two {a b : ℝ} (h : Two (rebase C (m i)) s x a)
    (h' : Two (rebase C (m i)) s (p.val*x) b)
    (hR : R ∈ C.T) (hv : VExact p (C.atShift (m i) R) x)
    (hm : m j = m i + 1) :
    Plays C s R m (Prism.bump (Prism.bump (twice i) j) j)
      ((a+b/p.val)*threshold p (m i) + (4:ℝ)*(x*threshold p (m i))/2) := by
  have hj : j ≠ i := fun e => by subst j; omega
  have hz : twice i j = 0 := by simp [twice,once,bump_other _ hj]
  have hn : VExact p (C.atShift (m j) R) (p.val*x) := by
    rw [hm]; simpa using next_weight hR hv 1
  have hb : Two C s (p.val*x) b := by
    intro z hz hv'
    obtain ⟨u,w,hw,he⟩ := h' z hz hv'
    exact ⟨u,w,⟨hw.one,hw.two⟩,he⟩
  have ht := Two.append hb (h.play (m:=m) (i:=i) hR hv) hz hR hn
  apply ht.lower
  rw [hm,threshold,threshold,pow_succ]
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  exact le_of_eq (by field_simp; ring)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Discount of each possible order pattern, including the trace term of the flag.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
variable [Fintype ι] {a : Cadence}
lemma Trace.play (ht : Trace m l a q) (htest : a.test (rebase C l) s x g)
    (hR : R ∈ C.T) (hv : VExact p (C.θ R) x) :
    ∃ z ∈ C.T, VExact p (C.atShift l z) x ∧
      Plays C s z m q (g*threshold p l + (∑ i, (q i:ℝ))*(x*threshold p l)/2) := by
  let y := (C.frob l).symm R
  have hy : y ∈ C.T := C.frob_mem l hR
  have hh : VExact p (C.atShift l y) x := by
    rwa [Fontaine.atShift_apply,show C.frob l y = R from (C.frob l).apply_symm_apply R]
  cases ht with
  | blank =>
    change g = 0 at htest
    exact ⟨y,hy,hh,by simpa [htest] using (Plays.start (F:=C) (s:=s) (R:=y) (m:=m))⟩
  | one i hi =>
    subst l
    refine ⟨y,hy,hh,?_⟩
    rw [sum_orders_one]
    exact (One.play (m:=m) (i:=i) htest hy hh).lower (le_of_eq (by ring))
  | two i hi =>
    subst l
    refine ⟨y,hy,hh,?_⟩
    rw [sum_orders_two]
    exact (Two.play (m:=m) (i:=i) htest hy hh).lower (le_of_eq (by ring))
  | three i j hi hj =>
    subst l
    refine ⟨y,hy,hh,?_⟩
    rw [sum_order_step,sum_orders_two]
    exact (Three.play (m:=m) (i:=i) htest hy hh hj).lower (le_of_eq (by ring))
  | extra i j k hi hj hk =>
    subst l
    refine ⟨y,hy,hh,?_⟩
    rw [sum_order_step,sum_order_step,sum_orders_two]
    exact (Extra.play (m:=m) (i:=i) htest hy hh hj hk).lower (le_of_eq (by ring))
  | four i j hi hj =>
    subst l
    rcases htest with ⟨hx,hf⟩|⟨a,b,ha,hb,hg⟩
    · subst x
      refine ⟨1,C.T.one_mem,by rw [map_one]; exact VExact.one,?_⟩
      simpa using Four.play (F:=C) (m:=m) (i:=i) hf hj
    refine ⟨y,hy,hh,?_⟩
    rw [sum_order_step,sum_order_step,sum_orders_two,hg]
    exact (double_two (m:=m) (i:=i) ha hb hy hh hj).lower (le_of_eq (by ring))

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
A realizable point whose normalized value is arbitrarily close to the interval average.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
variable {b : ℝ → ℝ} {D : Band}
def cash (D : Band) (b : ℝ → ℝ) := amount D.lo D.hi b

lemma realize_mark (C : Fontaine p) (hw : 0 ≤ w) (hb : Continuous b) {ε : ℝ}
    (hε : 0 < ε) (D : Band) :
    ∃ r ∈ Set.Icc (log D.lo) (log D.hi), ∃ R ∈ C.T, VExact p (C.θ R) (w*exp r) ∧
      cash D b - ε ≤ D.width*(b r * exp r) := by
  let A := (cash D b-ε) / D.width
  let test := fun x g => ∃ r ∈ Set.Icc (log D.lo) (log D.hi), x = w*exp r ∧ g = b r*exp r
  have hf : Segment test w D.lo D.hi b := ⟨hb,fun r hr => ⟨r,hr,rfl,rfl⟩⟩
  by_contra! hn
  have hi : amount D.lo D.hi b ≤ A*(D.lo⁻¹-D.hi⁻¹)+0*w*(log D.hi-log D.lo) := by
    apply integral_bound C D.pos D.lt.le hw hf
    rintro _ _ R hR hv ⟨r,hr,rfl,rfl⟩
    rw [zero_mul,add_zero]
    exact ((lt_div_iff₀' D.width_pos).mpr (hn r hr R hR hv)).le
  have he : D.lo⁻¹-D.hi⁻¹ = D.width := by simp [Band.width]
  rw [he,zero_mul,zero_mul,add_zero,show A*D.width = cash D b - ε from
    div_mul_cancel₀ _ D.width_pos.ne'] at hi
  exact (sub_lt_self (cash D b) hε).not_ge hi

lemma cash_add (hb : Continuous b) {E B : Band} (h : Atlas.Halves B D E) :
    cash B b = cash D b + cash E b := by
  unfold cash amount
  rw [h.left,h.right,h.mid,intervalIntegral.integral_add_adjacent_intervals
    (hb.intervalIntegrable ..) (hb.intervalIntegrable ..)]

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
A finite plan for the local payoff on one multiplicative period.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

def multiplicity : Cover → ℝ → ℕ
  | .D => fun x => if x < 1 then 0 else if x < 2 then 2 else if x < 5 then 1 else 0
  | .X => fun x => if x < 1 then 0 else if x < 4 then 2 else 0

def Cadence.list : Cadence → ℕ → ℕ
  | .blank => fun _ => 0
  | .one => fun i => if i=0 then 1 else 0
  | .two => fun i => if i=0 then 2 else 0
  | .three => fun i => if i=0 then 2 else if i=1 then 1 else 0
  | .extra => fun i => if i=0 then 2 else if i=1 ∨ i=2 then 1 else 0
  | .four => fun i => if i=0 ∨ i=1 then 2 else 0

def Looks (p : Nat.Primes) (k : Cover) (a : Cadence) (r : ℝ) :=
  ∀ n, multiplicity k ((p.val:ℝ)^n*r) = a.list n

structure Plan (C : Fontaine p) (s : ℂ_[p]) (k : Cover) (w u v g : ℝ) where
  cuts : Finset ℝ
  meter : ℝ → ℝ
  value : g ≤ meter v - meter u
  offer (D : Band) : u ≤ D.lo → D.hi ≤ v → clear cuts D →
    ∃ (a : Cadence) (b : ℝ → ℝ), Looks p k a D.lo ∧ Segment (a.test C s) w D.lo D.hi b ∧
      cash D b = meter D.hi - meter D.lo

def Plan.restrict (h : Plan C s k w u v g) (he : x ≤ g) : Plan C s k w u v x :=
  { h with value := he.trans h.value }

def Plan.single (ha : 0 < u) (hs : ∀ r, u ≤ r → r < v → Looks p k a r)
    {b : ℝ → ℝ} (hb : Segment (a.test C s) w u v b) :
    Plan C s k w u v (amount u v b) where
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
SPDX-License-Identifier: Apache-2.0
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
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

def Plan.join (h : Plan C s k w u v g) (h' : Plan C s k w v y z)
    (hv : u ≤ v) (hy : v ≤ y) : Plan C s k w u y (g+z) where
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

def Plan.skip (hs : ∀ r, u ≤ r → r < v → Looks p k .blank r) :
    Plan C s k w u v 0 where
  cuts := ∅
  meter _ := 0
  value := by simp
  offer D h₁ h₂ _ := by
    refine ⟨.blank,fun _ => 0,hs _ h₁ (D.lt.trans_le h₂),⟨continuous_const,?_⟩,?_⟩
    · intro r _; exact zero_mul _
    simp [cash,amount]

def Plan.flat (hu : 0 < u) (hv : 0 < v) (hs : ∀ r, u ≤ r → r < v → Looks p k a r)
    (ht : a.test C s 0 g) : Plan C s k 0 u v ((u⁻¹-v⁻¹)*g) := by
  let b := fun r => g * exp (-r)
  have hb : Segment (a.test C s) 0 u v b := by
    refine ⟨by unfold b; fun_prop, fun r _ => ?_⟩
    simp only [b,zero_mul,mul_assoc,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',mul_one]
    exact ht
  refine (Plan.single hu hs hb).restrict ?_
  rw [amount,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg,
    integral_exp,exp_neg,exp_neg,exp_log hu,exp_log hv]
  exact le_of_eq (by ring)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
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
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

lemma blank_at (k : Cover) (hy : 5 ≤ y) : multiplicity k y = 0 := by
  cases k <;> simp only [multiplicity] <;> split_ifs <;> linarith

lemma Cadence.after (a : Cadence) {n : ℕ} (h : 3 ≤ n) : a.list n = 0 := by
  cases a <;> simp only [list] <;> split_ifs <;> omega

lemma readings (h : 1 ≤ y)
    (h₀ : multiplicity k y = a.list 0)
    (h₁ : multiplicity k (p.val*y) = a.list 1)
    (h₂ : multiplicity k ((p.val:ℝ)^2*y) = a.list 2) : Looks p k a y := by
  intro n
  rcases n with _|(_|(_|n))
  · simpa using h₀
  · simpa using h₁
  · exact h₂
  rw [a.after (by omega)]
  apply blank_at
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  calc
    (5:ℝ) ≤ 2^3*1 := by norm_num
    _ ≤ (p.val:ℝ)^((n+1+1)+1)*y := by
      have h₃ : (2:ℝ)^3 ≤ (p.val:ℝ)^((n+1+1)+1) :=
        (pow_le_pow_left₀ (by norm_num) hp 3).trans (pow_le_pow_right₀ (prime_gt p).le (by omega))
      exact mul_le_mul h₃ h zero_le_one (by positivity)

lemma above (hp : u ≤ (p.val:ℝ)) (hu : 1 ≤ u) (hy : 1 ≤ y) :
    u ≤ p.val*y ∧ u ≤ (p.val:ℝ)^2*y := by
  have hv := hu.trans hp
  exact ⟨hp.trans (le_mul_of_one_le_right (by positivity) hy),
    (hp.trans (le_self_pow₀ hv (by decide : 2 ≠ 0))).trans
      (le_mul_of_one_le_right (by positivity) hy)⟩

lemma idle_d (p : Nat.Primes) (hy : 5 ≤ y) : Looks p .D .blank y := by
  intro n
  exact blank_at _ (hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le)))

lemma idle_x (p : Nat.Primes) (hy : 4 ≤ y) : Looks p .X .blank y := by
  intro n
  have h : 4 ≤ (p.val:ℝ)^n*y := hy.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (prime_gt p).le))
  simp [multiplicity,Cadence.list,not_lt.mpr h,show ¬ (p.val:ℝ)^n*y < 1 by linarith]

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Combining isolated lower tests at the first and following orbit positions.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
variable {i j : ι} {d b : ℝ}

lemma One.next (h : One C s ((p.val:ℝ)^l*x) g) (hR : R ∈ C.T) (hv : VExact p (C.θ R) x) :
    Next C s R x l (g/(p.val:ℝ)^l) := by
  intro z t _
  have he : VExact p (C.θ (C.frob l R)) ((p.val:ℝ)^l*x) := by
    rw [C.frob_teich _ hR,map_pow]
    simpa using hv.pow (p.val^l)
  rw [map_mul,Nat.cast_pow,mul_add,mul_div_cancel₀ _ (show (p.val:ℝ)^l ≠ 0 from (Atlas.positive p l).ne'),← mul_div_assoc]
  exact h _ (source_mem C _ hR) he _ _

lemma three_isolated {a b : ℝ} (ha : Two C s x a) (hb : One C s (p.val*x) b) :
    Three C s x (a+b/p.val) := by
  intro z hz hv
  obtain ⟨u,v,hu,he⟩ := ha _ hz hv
  have h : One C s ((p.val:ℝ)^1*x) b := by simpa using hb
  exact ⟨u,v,b/p.val,hu,by simpa using h.next hz hv,add_le_add he le_rfl⟩

lemma extra_isolated {a b c : ℝ} (ha : Two C s x a) (hb : One C s (p.val*x) b)
    (hc : One C s ((p.val:ℝ)^2*x) c) :
    Extra C s x (a+b/p.val+c/(p.val:ℝ)^2) := by
  intro z hz hv
  obtain ⟨u,v,d,hu,hh,he⟩ := three_isolated ha hb z hz hv
  exact ⟨u,v,d,_,hu,hh,hc.next hz hv,add_le_add he le_rfl⟩

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit orbit orders for the D profile at the two small primes.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}
lemma lookD2a (hp : p.val = 2) (y : ℝ) (hl : 1 ≤ y) (hh : y < 5/4) :
    Looks p .D .extra y := by
  apply readings (by linarith) <;> simp only [multiplicity,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookD2b (hp : p.val = 2) (y : ℝ) (hl : 5/4 ≤ y) (hh : y < 2) :
    Looks p .D .three y := by
  apply readings (by linarith) <;> simp only [multiplicity,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookD3a (hp : p.val = 3) (y : ℝ) (hl : 1 ≤ y) (hh : y < 5/3) :
    Looks p .D .three y := by
  apply readings (by linarith) <;> simp only [multiplicity,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookD3b (hp : p.val = 3) (y : ℝ) (hl : 5/3 ≤ y) (hh : y < 2) :
    Looks p .D .two y := by
  apply readings (by linarith) <;> simp only [multiplicity,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookD3c (hp : p.val = 3) (y : ℝ) (hl : 2 ≤ y) (hh : y < 3) :
    Looks p .D .one y := by
  apply readings (by linarith) <;> simp only [multiplicity,Cadence.list] <;>
    norm_num [hp] <;> grind

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit orbit orders for the X profile at the two small primes.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}
lemma lookX2a (hp : p.val = 2) (y : ℝ) (hl : 1 ≤ y) (hh : y < 2) :
    Looks p .X .four y := by
  apply readings (by linarith) <;> simp only [multiplicity,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookX3a (hp : p.val = 3) (y : ℝ) (hl : 1 ≤ y) (hh : y < 4/3) :
    Looks p .X .four y := by
  apply readings (by linarith) <;> simp only [multiplicity,Cadence.list] <;>
    norm_num [hp] <;> grind

lemma lookX3b (hp : p.val = 3) (y : ℝ) (hl : 4/3 ≤ y) (hh : y < 3) :
    Looks p .X .two y := by
  apply readings (by linarith) <;> simp only [multiplicity,Cadence.list] <;>
    norm_num [hp] <;> grind

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
For every larger prime the two test profiles have no shifted overlap.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

lemma lookLarge (hp : 5 ≤ p.val) (hl : 1 ≤ y) (he : multiplicity k y = a.list 0)
    (h₁ : a.list 1 = 0) (h₂ : a.list 2 = 0) : Looks p k a y := by
  have hp' : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  have hh := above hp' (by norm_num) hl
  exact readings hl he ((blank_at _ hh.1).trans h₁.symm) ((blank_at _ hh.2).trans h₂.symm)

lemma lookD5a (hp : 5 ≤ p.val) (y : ℝ) (hl : 1 ≤ y) (hh : y < 2) :
    Looks p .D .two y :=
  lookLarge hp hl (by simp [multiplicity,Cadence.list,not_lt.mpr hl,hh]) rfl rfl

lemma lookD5b (hp : 5 ≤ p.val) (y : ℝ) (hl : 2 ≤ y) (hh : y < 5) :
    Looks p .D .one y := by
  have he : 1 ≤ y := by linarith
  exact lookLarge hp he
    (by simp [multiplicity,Cadence.list,not_lt.mpr he,not_lt.mpr hl,hh]) rfl rfl

lemma lookX5a (hp : 5 ≤ p.val) (y : ℝ) (hl : 1 ≤ y) (hh : y < 4) :
    Looks p .X .two y :=
  lookLarge hp hl (by simp [multiplicity,Cadence.list,not_lt.mpr hl,hh]) rfl rfl

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Moving an isolated segment by a prime power preserves its logarithmic integral.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}
variable {f h : ℝ → ℝ} {b c : ℝ} {τ : ℝ → ℝ → Prop}

def moved (b : ℝ) (f : ℝ → ℝ) (t : ℝ) := f (t + log b)

lemma moved_cont (b : ℝ) (hf : Continuous f) : Continuous (moved b f) := by
  unfold moved; fun_prop

lemma Segment.move (hf : Segment τ w u v f) (hb : 0 < b) (hl : u ≤ b*y) (hu : b*z ≤ v)
    (ha : 0 < y) (he : 0 < z) (t) (ht : t ∈ Set.Icc (log y) (log z)) (hp : 0 < u) :
    τ (b*(w*exp t)) (b*(moved b f t * exp t)) := by
  have he₁ := log_le_log hp hl
  have he₂ := log_le_log (mul_pos hb he) hu
  rw [log_mul hb.ne' ha.ne'] at he₁
  rw [log_mul hb.ne' he.ne'] at he₂
  have hs := hf.2 (t+log b) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [exp_add,exp_log hb] at hs
  unfold moved
  convert hs using 1 <;> ring

lemma amount_add (hf : Continuous f) (hh : Continuous h) :
    amount u v (fun t => f t + h t) = amount u v f + amount u v h :=
  intervalIntegral.integral_add (hf.intervalIntegrable ..) (hh.intervalIntegrable ..)

lemma amount_move (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    amount u v (moved b f) = amount (b*u) (b*v) f := by
  unfold amount moved
  rw [intervalIntegral.integral_comp_add_right,log_mul hb.ne' hu.ne',log_mul hb.ne' hv.ne', add_comm (log u),add_comm (log v)]

lemma amount_sum (hf : Continuous f) :
    amount u y f + amount y v f = amount u v f :=
  intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..)
    (hf.intervalIntegrable ..)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Moving isolated segment values into the three possible overlapping tests.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}
variable {f h : ℝ → ℝ} {b c : ℝ} {τ : ℝ → ℝ → Prop}

lemma Segment.inside (hf : Segment τ w u v f) (hu : 0 < u)
    (h₁ : u ≤ y) (h₂ : z ≤ v) (hz : 0 < z) : Segment τ w y z f :=
  ⟨hf.1,fun t ht => hf.2 t ⟨(log_le_log hu h₁).trans ht.1,ht.2.trans (log_le_log hz h₂)⟩⟩

lemma pair_fold (hf : Segment (Two C s) w y z f) (hh : Segment (Two C s) w 1 4 f)
    (hy : 0 < y) (hz : 0 < z) (h₁ : 1 ≤ p.val*y) (h₂ : p.val*z ≤ 4) :
    Segment (Cadence.four.test C s) w y z (fun r => f r + moved p.val f r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hf.1),fun t ht => Or.inr
    ⟨_,_,hf.2 _ ht,hh.move hp h₁ h₂ hy hz _ ht zero_lt_one,?_⟩⟩
  rw [mul_div_cancel_left₀ _ hp.ne',add_mul]

lemma triple_fold (hf : Segment (Two C s) w y z f) (hh : Segment (One C s) w 2 5 h)
    (hy : 0 < y) (hz : 0 < z) (h₁ : 2 ≤ p.val*y) (h₂ : p.val*z ≤ 5) :
    Segment (Three C s) w y z (fun r => f r + moved p.val h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨hf.1.add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := three_isolated (hf.2 _ ht) (hh.move hp h₁ h₂ hy hz _ ht (by norm_num))
  rwa [mul_div_cancel_left₀ _ hp.ne',← add_mul] at hs

lemma extra_fold (hp' : p.val = 2)
    (hf : Segment (Two C s) w 1 2 f) (hh : Segment (One C s) w 2 5 h) :
    Segment (Extra C s) w 1 (5/4)
      (fun r => f r + moved p.val h r + moved ((p.val:ℝ)^2) h r) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  refine ⟨(hf.1.add (moved_cont _ hh.1)).add (moved_cont _ hh.1),fun t ht => ?_⟩
  have hs := extra_isolated
    ((hf.inside zero_lt_one le_rfl (by norm_num : (5:ℝ)/4 ≤ 2) (by norm_num)).2 _ ht)
    (hh.move (y:=1) (z:=5/4) hp (by norm_num [hp']) (by norm_num [hp']) zero_lt_one
      (by norm_num) _ ht (by norm_num))
    (hh.move (y:=1) (z:=5/4) (pow_pos hp 2) (by norm_num [hp']) (by norm_num [hp']) zero_lt_one
      (by norm_num) _ ht (by norm_num))
  rwa [mul_div_cancel_left₀ _ hp.ne',mul_div_cancel_left₀ _ (pow_pos hp 2).ne',
    ← add_mul,← add_mul] at hs

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Joining the two- and three-adic windows and the isolated windows for the D profile.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}
variable {f h : ℝ → ℝ} {b c : ℝ} {τ : ℝ → ℝ → Prop}

def planD2 (hp : p.val = 2) (hf : Segment (Extra C s) w 1 (5/4) f)
    (hh : Segment (Three C s) w (5/4) 2 h)
    (hg : g ≤ amount 1 (5/4) f + amount (5/4) 2 h) :
    Plan C s .D w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  exact ((Plan.single zero_lt_one (lookD2a hp) hf).join
    (Plan.single (by norm_num) (lookD2b hp) hh) (by norm_num) (by norm_num)).restrict hg

def planD3 {j : ℝ → ℝ} (hp : p.val = 3)
    (hf : Segment (Three C s) w 1 (5/3) f)
    (hh : Segment (Two C s) w (5/3) 2 h)
    (hj : Segment (One C s) w 2 3 j)
    (hg : g ≤ amount 1 (5/3) f + amount (5/3) 2 h + amount 2 3 j) :
    Plan C s .D w 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  exact (((Plan.single zero_lt_one (lookD3a hp) hf).join
    (Plan.single (by norm_num) (lookD3b hp) hh) (by norm_num) (by norm_num)).join
      (Plan.single (by norm_num) (lookD3c hp) hj) (by norm_num) (by norm_num)).restrict hg

def planD5 (hp : 5 ≤ p.val) (hf : Segment (Two C s) w 1 2 f)
    (hh : Segment (One C s) w 2 5 h) (hg : g ≤ amount 1 2 f + amount 2 5 h) :
    Plan C s .D w 1 p.val g := by
  have he : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  exact (((Plan.single zero_lt_one (lookD5a hp) hf).join
    (Plan.single (by norm_num) (lookD5b hp) hh) (by norm_num) (by norm_num)).join
      (Plan.skip (fun y h _ => idle_d p h)) (by norm_num) he).restrict (by simpa using hg)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
Joined orbit plans for the X profile in all prime ranges.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}
variable {f h : ℝ → ℝ} {b c : ℝ} {τ : ℝ → ℝ → Prop}

def planX2 (hp : p.val = 2) (hu : Four C s u) (hg : g ≤ (1-1/2)*u) :
    Plan C s .X 0 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  exact (Plan.flat zero_lt_one (by norm_num) (lookX2a hp)
    (C:=C) (s:=s) (g:=u) (Or.inl ⟨rfl,hu⟩)).restrict (by simpa [one_div] using hg)

def planX3 (hp : p.val = 3) (hu : Four C s u) (hv : Two C s 0 v)
    (hg : g ≤ (1-3/4)*u + (3/4-1/3)*v) : Plan C s .X 0 1 p.val g := by
  rw [hp,Nat.cast_ofNat]
  refine ((Plan.flat zero_lt_one (by norm_num) (lookX3a hp) (C:=C) (s:=s) (g:=u)
    (Or.inl ⟨rfl,hu⟩)).join (Plan.flat (by norm_num) (by norm_num) (lookX3b hp)
      (g:=v) hv) (by norm_num) (by norm_num)).restrict ?_
  norm_num at hg ⊢
  exact hg

def planX5 (hp : 5 ≤ p.val) (hf : Segment (Two C s) w 1 4 f) (hg : g ≤ amount 1 4 f) :
    Plan C s .X w 1 p.val g := by
  have he : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  exact ((Plan.single zero_lt_one (lookX5a hp) hf).join
    (Plan.skip (fun y h _ => idle_x p h)) (by norm_num) (show (4:ℝ) ≤ p.val by linarith)).restrict
      (by simpa using hg)

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The coded orbit as orders on absolute shift indices.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

def Cadence.pattern (l : ℕ) : Cadence → ℕ → ℕ
  | .blank => 0
  | .one => once l
  | .two => twice l
  | .three => Prism.bump (twice l) (l+1)
  | .extra => Prism.bump (Prism.bump (twice l) (l+1)) (l+2)
  | .four => Prism.bump (Prism.bump (twice l) (l+1)) (l+1)

lemma Cadence.after_start (a : Cadence) (l n : ℕ) : a.pattern l (l+n) = a.list n := by
  cases a <;> simp only [pattern,list,once,twice,Prism.bump,Pi.zero_apply] <;> grind

lemma Cadence.before_start (a : Cadence) {n l : ℕ} (hl : n < l) :
    a.pattern l n = 0 := by
  cases a <;> simp only [pattern,once,twice,Prism.bump,Pi.zero_apply] <;> grind

lemma bump_pull (hi : Function.Injective m) (q : ℕ → ℕ) {i : ι} (he : m i = l) :
    Prism.bump q l ∘ m = Prism.bump (q ∘ m) i := by
  subst l
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [bump_other _ h,bump_other _ (hi.ne h)]

lemma once_pull (hi : Function.Injective m) {i : ι} (he : m i = l) :
    once l ∘ m = once i := bump_pull hi 0 he

lemma twice_pull (hi : Function.Injective m) {i : ι} (he : m i = l) :
    twice l ∘ m = twice i := by
  rw [twice,bump_pull hi _ he,once_pull hi he]; rfl

end OrderTriple.Column
end

/-
SPDX-License-Identifier: Apache-2.0
The occupied lifts determine each play trace independently of zero-order cells.
-/
noncomputable section
namespace OrderTriple.Column
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Prism
open Real NumberField
open scoped Classical Matrix
variable {p : Nat.Primes} {C : Fontaine p} {ι : Type} {s : ℂ_[p]} {m : ι → ℕ}
    {l : ℕ} {q : ι → ℕ} {x g w : ℝ} {R : C.A}
open Atlas
variable {k : Cover} {a : Cadence} {u v y z : ℝ} {D : Band}

lemma trace_of_positions (a : Cadence) (l : ℕ) (hm : Function.Injective m)
    (hn : ∀ n, 0 < a.list n → ∃ i, m i = l+n) :
    Trace m l a (a.pattern l ∘ m) := by
  cases a with
  | blank => exact .blank
  | one =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    rw [Cadence.pattern,once_pull hm hi]
    exact .one i hi
  | two =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    rw [Cadence.pattern,twice_pull hm hi]
    exact .two i hi
  | three =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    rw [Cadence.pattern,bump_pull hm _ hj,twice_pull hm hi]
    exact .three i j hi hj
  | extra =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    obtain ⟨k,hk⟩ := hn 2 (by decide)
    rw [Cadence.pattern,bump_pull hm _ hk,bump_pull hm _ hj,twice_pull hm hi]
    exact .extra i j k hi hj hk
  | four =>
    obtain ⟨i,hi⟩ := hn 0 (by decide)
    change m i = l at hi
    obtain ⟨j,hj⟩ := hn 1 (by decide)
    rw [Cadence.pattern,bump_pull hm _ hj,bump_pull hm _ hj,twice_pull hm hi]
    exact .four i j hi hj

lemma Looks.correct (h : Looks p k a (Atlas.factor p l*y)) (hs : 0 < y) (hh : Atlas.factor p l*y < p.val)
    (n : ℕ) : multiplicity k (Atlas.factor p n*y) = a.pattern l n := by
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
    cases k <;> simp [multiplicity,hd]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Cadence.after_start,← h]
  congr 1
  rw [Atlas.factor,Atlas.factor,pow_add]; ring

end OrderTriple.Column
end
