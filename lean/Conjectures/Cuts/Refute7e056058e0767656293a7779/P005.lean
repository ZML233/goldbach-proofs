import Conjectures.Cuts.Refute7e056058e0767656293a7779.P001

/-! A finite experiment of Section 5 of Hexagon 2612.02598v2.
This file assembles accepted paths. The cost of any rejected probability
is charged against capital at the parent. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo

structure Plan (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] where
  π : I → Prob V
  P : Prob (I → V)
  E : Finset (Finset I)
  S₀ : Finset I
  S : Finset I
  H : I → (I → V) → ℝ
  W : I → (I → V) → ℝ
  d : I → ℝ
  t : ℝ
  b : ℝ
  c : ℝ
  ρ : ℝ
  τ : ℝ
  δ : ℝ
  K : ℝ
  ok : ExpInput π P E S₀ S H W d t b c ρ τ δ K

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

namespace Plan
variable (D : Plan I V)
abbrev base := Prob.pi D.π
def k := D.ρ/10000
def h := D.ρ/20000
def C₀ := expMonitor D.t D.ρ D.τ
def C := expCost D.t D.ρ D.τ
def B := D.b + D.C
def A := expAmount D.t D.b D.ρ D.τ
def pay := Real.exp (D.h * D.C₀)
def nMax := 4*D.B/D.ρ
def mMax := (1+D.k)*D.nMax + D.t^2*D.C₀

lemma kp : 0 < D.k := div_pos D.ok.hr (by norm_num)
lemma ksmall : D.k ≤ 1/100 := by
  unfold k
  linarith [D.ok.hr']
lemma hp : 0 < D.h := div_pos D.ok.hr (by norm_num)
lemma hsmall : D.h ≤ 1/100 := by
  unfold h
  linarith [D.ok.hr']
lemma hh : 2*D.h = D.k := by unfold h k; ring
lemma ct : 0 ≤ D.t := zero_le_one.trans D.ok.ht
lemma c₀ : 0 < D.C₀ := by
  apply div_pos (Real.log_pos _) D.hp
  rw [lt_div_iff₀ D.ok.hs]
  nlinarith [D.ok.ht, D.ok.hs']
lemma cp : 0 < D.C := by
  change 0 < (10*D.t^2+D.t+2)*D.C₀
  have := D.ct
  have := D.c₀
  positivity
lemma bp : 0 < D.B := add_pos (zero_lt_one.trans_le D.ok.hb) D.cp
lemma pp : 0 < D.pay := Real.exp_pos _
lemma pay_eq : D.pay = 32*(D.t+1)^2/D.τ := by
  have := D.ct
  have := D.ok.hs
  unfold pay C₀ expMonitor
  rw [show D.ρ / 20000 = D.h from rfl, mul_div_cancel₀ _ D.hp.ne',
    Real.exp_log (by positivity)]
lemma p_bound : D.pay ≤ Real.exp D.C₀ := by
  apply Real.exp_le_exp.mpr
  exact mul_le_of_le_one_left D.c₀.le (D.hsmall.trans (by norm_num))
lemma k_inv : 1/D.k = 10000/D.ρ := by
  rw [k, div_div_eq_mul_div, one_mul]

end Plan

variable {D : Plan I V}

structure Gate (D : Plan I V) where
  s : I → V → ℝ
  e : Fac I V
  hs : ∀ i, Mask (s i)
  he : BoundedFac e D.E 0
  out : ∀ i, i ∉ D.S₀ → s i = fun _ => 1

namespace Gate

def val (G : Gate D) (x : I → V) :=
  (∏ i, G.s i (x i)) * mulF G.e D.E x

lemma mask (G : Gate D) : Mask G.val := by
  intro x
  have ha (e : Finset I) (he : e ∈ D.E) : 0 ≤ G.e e x ∧ G.e e x ≤ 1 := by
    simpa using (G.he e he).2 x
  have hp : 0 ≤ (∏ i, G.s i (x i)) := prod_nonneg fun i _ => (G.hs i _).1
  have hq : 0 ≤ mulF G.e D.E x := prod_nonneg fun e he => (ha e he).1
  refine ⟨mul_nonneg hp hq, ?_⟩
  have h₁ : (∏ i, G.s i (x i)) ≤ 1 :=
    prod_le_one₀ (fun i _ => (G.hs i _).1) fun i _ => (G.hs i _).2
  have h₂ : mulF G.e D.E x ≤ 1 :=
    prod_le_one₀ (fun e he => (ha e he).1) fun e he => (ha e he).2
  exact (mul_le_mul h₁ h₂ hq zero_le_one).trans_eq (one_mul _)

lemma dep (G : Gate D) : Depends D.S₀ G.val := by
  intro x y h
  unfold val mulF
  congr 1
  · apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ D.S₀
    · rw [h i hi]
    · rw [G.out i hi]
  · exact prod_congr rfl fun e he => (G.he e he).1 x y fun i hi =>
      h i ((D.ok.scopes e he).2 hi)

def one (D : Plan I V) : Gate D where
  s _ _ := 1
  e _ _ := 1
  hs _ _ := ⟨zero_le_one,le_rfl⟩
  he _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨zero_le_one, (Real.exp_zero.symm).le⟩⟩
  out _ _ := rfl

lemma one_val (D : Plan I V) (x : I → V) : (one D).val x = 1 := by
  simp [one,val,mulF]

def single {i : I} (hi : i ∈ D.S₀) {g : V → ℝ} (hg : Mask g) : Gate D where
  s j := if i = j then g else fun _ => 1
  e _ _ := 1
  hs j := by split; exact hg; exact fun _ => ⟨zero_le_one,le_rfl⟩
  he := (one D).he
  out j hj := by simp [show i ≠ j from fun h => hj (h ▸ hi)]

lemma single_val {i : I} (hi : i ∈ D.S₀) {g : V → ℝ} (hg : Mask g) (x : I → V) :
    (single hi hg).val x = g (x i) := by
  simp [single, val, mulF, ite_apply]

def pair {e : Finset I} (_he : e ∈ D.E) {g : (I → V) → ℝ} (hg : Mask g)
    (hd : Depends e g) : Gate D where
  s _ _ := 1
  e f := if e = f then g else fun _ => 1
  hs := (one D).hs
  he f hf := by
    dsimp only
    by_cases h : e = f
    · subst f
      rw [ite_eq_left rfl]
      exact ⟨hd,fun x => by simpa using hg x⟩
    · rw [ite_eq_right h]
      exact (one D).he f hf
  out _ _ := rfl

lemma pair_val {e : Finset I} (he : e ∈ D.E) {g : (I → V) → ℝ}
    (hg : Mask g) (hd : Depends e g) (x : I → V) :
    (pair he hg hd).val x = g x := by
  simp [pair, val, mulF, ite_apply, he]

def mul (G F : Gate D) : Gate D where
  s i a := G.s i a * F.s i a
  e e x := G.e e x * F.e e x
  hs i a := ⟨mul_nonneg (G.hs i a).1 (F.hs i a).1,
    (mul_le_of_le_one_right (G.hs i a).1 (F.hs i a).2).trans (G.hs i a).2⟩
  he e he := by
    refine ⟨fun x y h => congrArg₂ (· * ·) ((G.he e he).1 x y h) ((F.he e he).1 x y h), ?_⟩
    intro x
    have ha := (G.he e he).2 x
    have hb := (F.he e he).2 x
    rw [Real.exp_zero] at ha hb ⊢
    exact ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  out i hi := by simp [G.out i hi,F.out i hi]

lemma mul_val (G F : Gate D) (x : I → V) :
    (G.mul F).val x = G.val x * F.val x := by
  simp only [mul, val, mulF, prod_mul_distrib]
  ring

end Gate

structure Leaf (D : Plan I V) (Q : Prob (I → V)) (w : ℝ) : Prop where
  fixed : ∀ i, i ∉ D.S₀ → Q.marg i = D.π i
  prob : Real.exp (-(D.A / D.δ)) ≤ w
  marginal : ∀ i, (Q.marg i).dom (D.A / D.d i) (D.π i)
  power : ∀ e ∈ D.E, PairPower Q e D.d (1+D.ρ)
  cap : Q.dom D.B (Prob.pi Q.marg)
  transfer : ∀ x, Q.w x * D.base.w x ≤
      Real.exp D.C * D.P.w x * (Prob.pi Q.marg).w x
  cuts : ∀ v ∈ D.S, ∃ U : (I → V) → ℝ, Depends (univ.erase v) U ∧
      (Prob.pi Q.marg).avg U ≤ D.K ∧ ∀ x, 0 ≤ U x ∧
        Q.w x ≤ Real.exp (D.c+D.C) * D.H v x * (Prob.pi Q.marg).w x * U x

structure Archive (D : Plan I V) where
  Ω : Type
  [fin : Fintype Ω]
  w : Ω → ℝ
  pos : ∀ z, 0 < w z
  Q : Ω → Prob (I → V)
  G : Ω → Gate D

instance Archive.instFin (A : Archive D) : Fintype A.Ω := A.fin

namespace Archive
variable (A : Archive D)

def total := ∑ z, A.w z
def live (x : I → V) := ∑ z, (A.G z).val x

def paths : PathBundle I V where
  Ω := A.Ω
  w := A.w
  pos := A.pos
  Q := A.Q
  single z := (A.G z).s
  edge z := (A.G z).e

def Empty (D : Plan I V) : Archive D where
  Ω := PEmpty
  w z := z.elim
  pos z := z.elim
  Q z := z.elim
  G z := z.elim

def singleton (P : Prob (I → V)) : Archive D where
  Ω := Unit
  w _ := 1
  pos _ := one_pos
  Q _ := P
  G _ := Gate.one D

def prefixWith (G : Gate D) {p : ℝ} (hp : 0 < p) : Archive D where
  Ω := A.Ω
  w z := p * A.w z
  pos z := mul_pos hp (A.pos z)
  Q := A.Q
  G z := G.mul (A.G z)

def join (B : Archive D) : Archive D where
  Ω := A.Ω ⊕ B.Ω
  w := Sum.elim A.w B.w
  pos z := by cases z with
    | inl z => exact A.pos z
    | inr z => exact B.pos z
  Q := Sum.elim A.Q B.Q
  G := Sum.elim A.G B.G

lemma total_pre (G : Gate D) {p : ℝ} (hp : 0 < p) :
    (A.prefixWith G hp).total = p * A.total := by simp [total,prefixWith,mul_sum]; rfl

lemma live_pre (G : Gate D) {p : ℝ} (hp : 0 < p) (x : I → V) :
    (A.prefixWith G hp).live x = G.val x * A.live x := by
  simp only [live, prefixWith, Gate.mul_val, mul_sum]
  rfl

lemma total_join (B : Archive D) : (A.join B).total = A.total + B.total :=
  Fintype.sum_sum_type _

lemma live_join (B : Archive D) (x : I → V) : (A.join B).live x = A.live x + B.live x :=
  Fintype.sum_sum_type _

end Archive

structure Settled (D : Plan I V) (P : Prob (I → V)) (w : ℝ) (A : Archive D) : Prop where
  live : ∀ x, A.live x ≤ 1
  formula : ∀ z x, A.w z * (A.Q z).w x = (A.G z).val x * P.w x
  out : ∀ z, Leaf D (A.Q z) (w*A.w z)

def Done (D : Plan I V) (P : Prob (I → V)) (w v : ℝ) : Prop :=
  ∃ A : Archive D, Settled D P w A ∧ D.pay * (1-A.total) ≤ v

structure Child (P : Prob (I → V)) (G : Gate D) (p : ℝ) (Q : Prob (I → V)) : Prop where
  pos : 0 < p
  eq : ∀ x, p * Q.w x = G.val x * P.w x

namespace Settled

variable {P Q : Prob (I → V)} {w p : ℝ} {A A₀ A₁ : Archive D}

lemma lift {G : Gate D} (h : Settled D Q (w*p) A) (hc : Child P G p Q) :
    Settled D P w (A.prefixWith G hc.pos) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [Archive.live_pre]
    exact (mul_le_of_le_one_right (G.mask x).1 (h.live x)).trans (G.mask x).2
  · intro z x
    change A.Ω at z
    change p * A.w z * (A.Q z).w x = (G.mul (A.G z)).val x * P.w x
    rw [mul_assoc, h.formula, Gate.mul_val, mul_left_comm p, hc.eq]
    ring
  · intro z
    change Leaf D (A.Q z) (w * (p * A.w z))
    rw [← mul_assoc]
    exact h.out z

lemma union (h₀ : Settled D P w A₀) (h₁ : Settled D P w A₁)
    (h : ∀ x, A₀.live x + A₁.live x ≤ 1) :
    Settled D P w (A₀.join A₁) := by
  refine ⟨fun x => (Archive.live_join ..).le.trans (h x), ?_, ?_⟩
  · intro z x
    cases z with
    | inl a => exact h₀.formula a x
    | inr b => exact h₁.formula b x
  · intro z
    cases z with
    | inl a => exact h₀.out a
    | inr b => exact h₁.out b

lemma output (h : Settled D P w A) (hP : P = D.P) (hw : w = 1)
    (hb : 1-D.τ-8*(D.S.card:ℝ)/D.K ≤ A.total) :
    ExpOutput D.π D.P D.E D.S₀ D.S D.H D.d D.t D.b D.c D.ρ D.τ D.δ D.K A.paths := by
  subst P w
  have hout (z : A.Ω) : Leaf D (A.Q z) (A.w z) := by simpa only [one_mul] using h.out z
  exact ⟨⟨fun z => (A.G z).hs, fun z => (A.G z).he, h.live⟩, hb,
    h.formula, fun z i hi => ⟨(A.G z).out i hi, (hout z).fixed i hi⟩, fun z => (hout z).prob,
    fun z => (hout z).marginal, fun z => (hout z).power, fun z => (hout z).cap,
    fun z => (hout z).transfer, fun z => (hout z).cuts⟩

end Settled

namespace Done
variable {P Q Q' : Prob (I → V)} {w p p' v a b : ℝ}

lemma accept (h : Leaf D P w) (hv : 0 ≤ v) : Done D P w v := by
  refine ⟨Archive.singleton P, ⟨?_,?_,?_⟩,?_⟩
  · intro x
    change (∑ _ : Unit, (Gate.one D).val x) ≤ 1
    simp [Gate.one_val]
  · intro z x
    simp [Archive.singleton, Gate.one_val]
  · intro z
    simpa only [Archive.singleton, mul_one] using h
  · change D.pay * (1 - ∑ _ : Unit, (1:ℝ)) ≤ v
    simpa using hv

lemma reject (hv : D.pay ≤ v) : Done D P w v := by
  refine ⟨Archive.Empty D, ⟨?_,?_,?_⟩,?_⟩
  · intro x
    change (∑ z : (PEmpty : Type), (z.elim : Gate D).val x) ≤ 1
    simp
  · intro z
    exact z.elim
  · intro z
    exact z.elim
  · change D.pay * (1 - ∑ z : (PEmpty : Type), (z.elim:ℝ)) ≤ v
    simpa using hv

lemma trim {G : Gate D} (hc : Child P G p Q) (ha : Done D Q (w*p) a)
    (hv : D.pay*(1-p)+p*a ≤ v) : Done D P w v := by
  obtain ⟨A,h,hA⟩ := ha
  refine ⟨_,h.lift hc,?_⟩
  rw [Archive.total_pre]
  nlinarith [mul_le_mul_of_nonneg_left hA hc.pos.le]

lemma split {G G' : Gate D} (hc : Child P G p Q) (hc' : Child P G' p' Q')
    (hm : ∀ x, G.val x + G'.val x = 1) (hp : p+p' = 1)
    (ha : Done D Q (w*p) a) (hb : Done D Q' (w*p') b) (hv : p*a+p'*b ≤ v) :
    Done D P w v := by
  obtain ⟨A,h,hA⟩ := ha
  obtain ⟨A',h',hA'⟩ := hb
  have ht (x : I → V) :
      (A.prefixWith G hc.pos).live x + (A'.prefixWith G' hc'.pos).live x ≤ 1 := by
    rw [Archive.live_pre, Archive.live_pre]
    exact (add_le_add (mul_le_of_le_one_right (G.mask x).1 (h.live x))
      (mul_le_of_le_one_right (G'.mask x).1 (h'.live x))).trans_eq (hm x)
  refine ⟨_,(h.lift hc).union (h'.lift hc') ht,?_⟩
  rw [Archive.total_join, Archive.total_pre, Archive.total_pre]
  calc
    _ = p*(D.pay*(1-A.total)) + p'*(D.pay*(1-A'.total)) := by
      linear_combination -D.pay * hp
    _ ≤ p*a+p'*b := add_le_add (mul_le_mul_of_nonneg_left hA hc.pos.le)
      (mul_le_mul_of_nonneg_left hA' hc'.pos.le)
    _ ≤ v := hv

end Done
end R3.Expo

end

/-! Sections 5–6, Hexagon 2612.02598v2. Independent Bernoulli masks
give finite layer estimates, including for reference measures with zeros. -/

noncomputable section
open scoped Classical
open Finset
namespace R3

namespace Exposure

variable {X V I : Type} [Fintype X] [Fintype V] [Fintype I] [DecidableEq I]

def coin (t : ℝ) (h : 0 ≤ t ∧ t ≤ 1) : Prob Bool where
  w b := if b then t else 1-t
  nn b := by cases b <;> simp [h.1, h.2]
  total := by simp

def toss {f : V → ℝ} (hf : Mask f) : Prob (V → Bool) :=
  Prob.pi (fun v => coin (f v) (hf v))

def held (b : Bool) : Prop := b = true

lemma toss_avg {f : V → ℝ} (hf : Mask f) (v : V) (a : ℝ) :
    (toss hf).avg (fun s => if held (s v) then a else 0) = a * f v := by
  rw [toss, Prob.avg_pi_apply (fun x => coin (f x) (hf x)) v (fun b => if held b then a else 0)]
  simp [Prob.avg, coin, held, mul_comm]

lemma toss_mass (μ : Prob V) {f : V → ℝ} (hf : Mask f) :
    (toss hf).avg (fun s => μ.mass (fun v => held (s v))) = μ.avg f := by
  unfold Prob.mass
  rw [Prob.avg_comm (toss hf) μ (fun s v => if held (s v) then 1 else 0)]
  simp only [toss_avg, one_mul]

lemma avg_pow_le (P : Prob X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    P.avg (fun x => (f x) ^ r) ≤ (P.avg f) ^ r := by
  have h := (Real.concaveOn_rpow hr hr').le_map_sum (t := univ)
    (w := P.w) (p := f) (fun i _ => P.nn i) P.total (fun i _ => hf i)
  simpa only [smul_eq_mul, Prob.avg] using h

lemma mask_lift (P : Prob X) (μ : Prob V) (a : X → V) (g : X → ℝ)
    {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hb : ∀ A : V → Prop, P.avg (fun x => if A (a x) then g x else 0) ≤
      c * (μ.mass A) ^ d + r) (f : V → ℝ) (hf : Mask f) :
    P.avg (fun x => g x * f (a x)) ≤ c * (μ.avg f)^d + r := by
  let Q := toss hf
  let m (s : V → Bool) := μ.mass (fun v => held (s v))
  have hm : Q.avg m = μ.avg f := toss_mass μ hf
  have hi := Q.avg_mono (f := fun s => P.avg (fun x => if held (s (a x)) then g x else 0))
    (g := fun s => c * (m s)^d + r) (fun s => hb (fun v => held (s v)))
  rw [Q.avg_comm P (fun s x => if held (s (a x)) then g x else 0),
    Q.avg_add, Q.avg_const_mul, Q.avg_const] at hi
  have hj := avg_pow_le Q m (fun _ => μ.mass_nonneg _) hd hd'
  rw [hm] at hj
  have hq (v : V) (b : ℝ) : Q.avg (fun s => if held (s v) then b else 0) = b*f v :=
    toss_avg hf v b
  simp only [hq] at hi
  exact hi.trans (add_le_add_left (mul_le_mul_of_nonneg_left hj hc) _)

lemma masks_lift (P : Prob X) (μ ν : Prob V) (a b : X → V) (g : X → ℝ)
    {c d e r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hb : ∀ A B : V → Prop,
      P.avg (fun x => if A (a x) ∧ B (b x) then g x else 0) ≤
        c * (μ.mass A)^d * (ν.mass B)^e + r)
    (f v : V → ℝ) (hf : Mask f) (hv : Mask v) :
    P.avg (fun x => g x * (f (a x) * v (b x))) ≤
      c * (μ.avg f)^d * (ν.avg v)^e + r := by
  have hb' (A : V → Prop) :
      P.avg (fun x => if A (a x) then g x * v (b x) else 0) ≤
        c * (ν.avg v)^e * (μ.mass A)^d + r := by
    have h₁ := Real.rpow_nonneg (μ.mass_nonneg A) d
    have h₂ := mask_lift P ν b (fun x => if A (a x) then g x else 0)
      (mul_nonneg hc h₁) he he' (r := r)
      (fun B => by simpa only [← ite_and, and_comm] using hb A B) _ hv
    simp only [ite_mul, zero_mul] at h₂
    rw [mul_right_comm c]
    exact h₂
  have h₃ := mask_lift P μ a (fun x => g x * v (b x))
    (mul_nonneg hc (Real.rpow_nonneg (ν.avg_nonneg (fun x => (hv x).1)) e))
    hd hd' hb' _ hf
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h₃

def same (S : Finset I) (x y : I → V) := ∀ i ∈ S, x i = y i

lemma within_const (P : Prob (I → V)) {S : Finset I} : Depends S (P.within S) := by
  intro x y h
  unfold Prob.within
  congr 1
  funext z
  apply propext
  exact ⟨fun h' i hi => (h' i hi).trans (h i hi),
    fun h' i hi => (h' i hi).trans (h i hi).symm⟩

lemma replace_avg (P Q : Prob (I → V)) (S : Finset I) {f : (I → V) → ℝ}
    (hf : Depends S f) (ha : ∀ x, 0 < Q.w x → 0 < P.within S x) :
    P.avg (fun x => Q.within S x / P.within S x * f x) = Q.avg f := by
  let g (x y : I → V) := (if same S y x then 1 else 0 : ℝ) * (f x / P.within S x)
  calc
    _ = P.avg (fun x => Q.avg (g x)) := by
      congr 1
      funext x
      unfold g
      rw [Q.avg_mul]
      change Q.within S x / P.within S x * f x = Q.within S x * (f x / P.within S x)
      ring
    _ = Q.avg (fun y => P.avg (fun x => g x y)) := P.avg_comm Q g
    _ = Q.avg f := by
      apply sum_congr rfl
      intro y _
      rcases (Q.nn y).eq_or_lt with hy | hy
      · simp [← hy]
      have hg (x : I → V) : g x y =
          (if same S x y then (1:ℝ) else 0) * (f y / P.within S y) := by
        by_cases h : same S x y
        · have h' : same S y x := fun i hi => (h i hi).symm
          unfold g
          rw [ite_eq_left h, ite_eq_left h', hf x y h, within_const P x y h]
        · have h' : ¬ same S y x := fun h' => h (fun i hi => (h' i hi).symm)
          simp [g, h, h']
      simp only [hg, P.avg_mul]
      change Q.w y * (P.within S y * (f y / P.within S y)) = _
      rw [mul_div_cancel₀ _ (ha _ hy).ne']

omit [Fintype I] [Fintype V] in
lemma pair_test {i j : I} (A B : V → Prop) {g : (I → V) → ℝ}
    (hg : Depends {i,j} g) :
    Depends {i,j} (fun x => if A (x i) ∧ B (x j) then g x else 0) := by
  intro x y h
  dsimp only
  rw [h i (by simp), h j (by simp), hg x y h]

lemma small_mass {x d J : ℝ} (hx : 0 ≤ x) (hd : d ≤ 1/2) (hJ : 1 ≤ J)
    (h : x ≤ Real.exp (-(2*J+10))) :
    x^(1-d) ≤ Real.exp (-J-5) := by
  calc
    _ ≤ (Real.exp (-(2*J+10)))^(1-d) := Real.rpow_le_rpow hx h (by linarith)
    _ = Real.exp ((-(2*J+10))*(1-d)) := (Real.exp_mul _ _).symm
    _ ≤ Real.exp (-J-5) := Real.exp_le_exp.mpr (by nlinarith)

lemma large_mass {x d T : ℝ} (h : Real.exp (-T) ≤ x) (hd : 0 ≤ d) :
    x^(1-d) ≤ Real.exp (d*T)*x := by
  have hp := (Real.exp_pos _).trans_le h
  rw [Real.rpow_sub hp, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
  calc
    x = Real.exp (d*T)*x * Real.exp (-T*d) := by
      rw [mul_right_comm, ← Real.exp_add, show d*T + -T*d = 0 by ring,
        Real.exp_zero, one_mul]
    _ ≤ _ := by
      rw [Real.exp_mul (-T)]
      gcongr

lemma rect_small {c x d z J : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 10) (hx : 0 ≤ x) (hd : d ≤ 1/2) (hz : z ≤ 1)
    (hJ : 1 ≤ J) (h : x ≤ Real.exp (-(2*J+10))) :
    c*x^(1-d)*z ≤ Real.exp (-J) := by
  have hp := Real.rpow_nonneg hx (1-d)
  have he : 10 ≤ Real.exp 5 := by
    have ht := Real.add_one_le_exp (5/2)
    rw [show (5:ℝ) = 5/2 + 5/2 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ c*x^(1-d) := mul_le_of_le_one_right (mul_nonneg hc hp) hz
    _ ≤ Real.exp 5 * Real.exp (-J-5) := mul_le_mul (hc'.trans he)
      (small_mass hx hd hJ h) hp (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma rect_relax {x y c d e J M : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 10)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1/2) (he : 0 ≤ e ∧ e ≤ 1/2) (hJ : 1 ≤ J)
    (hM : c * Real.exp ((d+e)*(2*J+10)) ≤ M) :
    c * x^(1-d) * y^(1-e) ≤ M * x * y + Real.exp (-J) := by
  have hm := (mul_nonneg hc (Real.exp_pos _).le).trans hM
  rcases le_total x (Real.exp (-(2*J+10))) with h | h
  · exact (rect_small hc hc' hx hd.2 (Real.rpow_le_one hy hy' (by linarith)) hJ h).trans
      (le_add_of_nonneg_left (by positivity))
  rcases le_total y (Real.exp (-(2*J+10))) with g | g
  · rw [mul_right_comm]
    exact (rect_small hc hc' hy he.2 (Real.rpow_le_one hx hx' (by linarith)) hJ g).trans
      (le_add_of_nonneg_left (by positivity))
  apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
  calc
    _ ≤ c * (Real.exp (d*(2*J+10))*x) * (Real.exp (e*(2*J+10))*y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (large_mass h hd.1) hc)
        (large_mass g he.1) (Real.rpow_nonneg hy _) (by positivity)
    _ = c * Real.exp ((d+e)*(2*J+10)) * x * y := by rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := by gcongr

end Exposure
open Exposure

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem pair_to_rect {Q : Prob (I → V)} {e : Finset I} {K : Fac I V}
    {d : I → ℝ} {c : ℝ} (he : e.card = 2) (h : PairPower Q e d c)
    (hk : ∀ x, K e x = Q.within e x / (Prob.pi Q.marg).within e x) :
    RectPower Q.marg K e d c := by
  intro i j hij hij' A B
  subst e
  let P := Prob.pi Q.marg
  let g : (I → V) → ℝ := fun x =>
    @ite ℝ (A (x i) ∧ B (x j)) (Classical.propDecidable _) 1 0
  have hg : Depends {i,j} g := by
    intro x y hp
    dsimp only [g]
    rw [hp i (by simp), hp j (by simp)]
  have ha (x : I → V) (hx : 0 < Q.w x) : 0 < P.within {i,j} x := by
    rw [Prob.within_pi]
    exact prod_pos fun k _ => hx.trans_le (Q.marg_ge k x)
  apply le_trans _ (h i j hij rfl A B)
  change _ ≤ Q.avg g
  rw [← replace_avg P Q _ hg ha]
  apply P.avg_mono
  intro x
  unfold g
  rw [hk]
  split <;> simp [P]

theorem power_to_ku {ν : I → Prob V} {K : Fac I V} {e : Finset I}
    {d : I → ℝ} {c M J : ℝ} (he : e.card = 2) (hc : 0 ≤ c) (hc' : c ≤ 10)
    (hJ : 1 ≤ J) (hd : ∀ i ∈ e, 0 ≤ d i ∧ d i ≤ 1/2)
    (hM : c * Real.exp ((∑ i ∈ e, d i)*(2*J+10)) ≤ M)
    (h : RectPower ν K e d c) : KU ν K e M J := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp he
  intro u hu
  have hm := (mul_nonneg hc (Real.exp_pos _).le).trans hM
  have hi := hd i (by simp)
  have hj := hd j (by simp)
  rw [sum_pair hij] at hM
  have ha (A B : V → Prop) := (h i j hij rfl A B).trans
    (rect_relax hc hc' ((ν i).mass_nonneg A) ((ν i).mass_le_one A)
      ((ν j).mass_nonneg B) ((ν j).mass_le_one B) hi hj hJ hM)
  have hb := masks_lift (Prob.pi ν) (ν i) (ν j) (fun x => x i) (fun x => x j)
    (K {i,j}) hm (d := 1) (e := 1) (r := Real.exp (-J))
    zero_le_one le_rfl zero_le_one le_rfl
    (fun A B => by simpa only [Real.rpow_one] using ha A B)
    (u i) (u j) (hu i (by simp)) (hu j (by simp))
  simpa only [maskOne, prod_pair hij, Real.rpow_one, mul_assoc] using hb

namespace Exposure
variable {p q : Prob V} {u : ℝ}

def restrictRatio (p q : Prob V) (u : ℝ) (A : V → Prop) (x : V) : ℝ :=
  if A x then (q.w x / p.w x) / Real.exp u else 0

lemma dom_pos (h : q.dom u p) (x : V) (hx : 0 < q.w x) : 0 < p.w x :=
  pos_of_mul_pos_right (hx.trans_le (h x)) (Real.exp_pos _).le

lemma restrict_mask (h : q.dom u p) (A : V → Prop) :
    Mask (restrictRatio p q u A) := by
  intro x
  unfold restrictRatio
  split
  · have hq := q.nn x
    have hp := p.nn x
    refine ⟨by positivity, ?_⟩
    apply div_le_one_of_le₀ _ (Real.exp_pos _).le
    exact div_le_of_le_mul₀ hp (Real.exp_pos _).le (h x)
  · norm_num

lemma restrict_avg (h : q.dom u p) (A : V → Prop) :
    p.avg (restrictRatio p q u A) = q.mass A / Real.exp u := by
  unfold restrictRatio Prob.mass Prob.avg
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  by_cases hA : A x
  · simp only [ite_eq_left hA, mul_one]
    rcases (q.nn x).eq_or_lt with he | he
    · simp [← he]
    · rw [← mul_div_assoc, mul_div_cancel₀ _ (dom_pos h _ he).ne']
  · simp [hA]

lemma rescale {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (u v d e c : ℝ) :
    c * (x/Real.exp u)^(1-d) * (y/Real.exp v)^(1-e) * (Real.exp u*Real.exp v) =
    c * Real.exp (d*u+e*v)*x^(1-d)*y^(1-e) := by
  rw [Real.div_rpow hx (Real.exp_pos _).le, Real.div_rpow hy (Real.exp_pos _).le,
    Real.rpow_sub (Real.exp_pos u), Real.rpow_sub (Real.exp_pos v),
    Real.rpow_one, Real.rpow_one, Real.exp_add, mul_comm d, mul_comm e,
    Real.exp_mul, Real.exp_mul]
  field_simp

end Exposure

theorem power_shift {ν q : I → Prob V} {K : Fac I V} {e : Finset I}
    {d u : I → ℝ} {c : ℝ} (he : e.card = 2) (hk : Depends e (K e))
    (hc : 0 ≤ c) (hd : ∀ i ∈ e, 0 ≤ d i ∧ d i ≤ 1/2)
    (hs : ∀ i ∈ e, (q i).dom (u i) (ν i)) (h : RectPower ν K e d c) :
    RectPower q K e d (c * Real.exp (∑ i ∈ e, d i * u i)) := by
  intro i j hij he' A B
  subst e
  have hi := hd i (by simp)
  have hj := hd j (by simp)
  have h1 := hs i (by simp)
  have h2 := hs j (by simp)
  let F := restrictRatio (ν i) (q i) (u i) A
  let G := restrictRatio (ν j) (q j) (u j) B
  let P := Prob.pi ν
  let Q := Prob.pi q
  let g : (I → V) → ℝ := fun x => if A (x i) ∧ B (x j) then K {i,j} x else 0
  have hg : Depends {i,j} g := pair_test A B hk
  have ha (x : I → V) (hx : 0 < Q.w x) : 0 < P.within {i,j} x := by
    rw [Prob.within_pi]
    refine prod_pos fun s hs' => dom_pos (hs _ hs') _ ?_
    have hq := hx.trans_le (Q.within_ge {s} x)
    simpa only [Q, Prob.within_pi, prod_singleton] using hq
  have hh := masks_lift P (ν i) (ν j) (fun x => x i) (fun x => x j)
    (K {i,j}) hc (d := 1-d i) (e := 1-d j) (r := 0)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun A B => by simpa only [add_zero] using h i j hij rfl A B)
    F G (restrict_mask h1 A) (restrict_mask h2 B)
  rw [add_zero, restrict_avg h1, restrict_avg h2] at hh
  rw [sum_pair hij]
  change Q.avg g ≤ _
  rw [← replace_avg P Q _ hg ha]
  calc
    _ = P.avg (fun x => K {i,j} x * (F (x i) * G (x j))) *
        (Real.exp (u i)*Real.exp (u j)) := by
      rw [← P.avg_mul]
      congr 1
      funext x
      simp only [P, Q, g, Prob.within_pi, prod_pair hij, F, G, restrictRatio]
      by_cases hi' : A (x i) <;> by_cases hj' : B (x j) <;> simp [hi',hj']
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh (by positivity :
      0 ≤ Real.exp (u i)*Real.exp (u j))).trans_eq
      (rescale ((q i).mass_nonneg A) ((q j).mass_nonneg B) _ _ _ _ _)

end R3

end

/-! Pointwise bookkeeping of monitored exposures for the pair experiment. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V}

abbrev Link (I : Type) := I × I

def On (D : Plan I V) (e : Link I) : Prop := e.1 ≠ e.2 ∧ {e.1,e.2} ∈ D.E
def crosses (v : I) (e : Link I) : Prop := v = e.1 ∨ v = e.2

structure Book (V : Type) where
  n : ℝ
  m : ℝ
  full : V → V → ℝ
  fst : V → ℝ
  snd : V → ℝ

namespace Plan
variable (D : Plan I V)
def up (n m : ℝ) : ℝ := Real.exp (D.h * ((1-D.k)*n-m))
def dn (n m : ℝ) : ℝ := Real.exp (D.h * (m-(1+D.k)*n))

def drift (b : Book V) (x y : V) : ℝ :=
  -(D.ρ/2)*b.n - b.full x y - b.m +
    (1+2*D.k)*(b.fst x + b.snd y) + 2*D.k*b.n

def fund (b : Book V) (x y : V) : ℝ :=
  D.up b.n b.m + D.dn b.n b.m + D.up b.n (b.full x y) +
  D.dn b.n (b.fst x) + D.dn b.n (b.snd y)

lemma fund_nn (b : Book V) (x y : V) : 0 ≤ D.fund b x y := by
  unfold fund up dn
  positivity

lemma fund_bounds {b : Book V} {x y : V} (hc : D.fund b x y ≤ D.pay) :
    (1-D.k)*b.n-D.C₀ ≤ b.m ∧ b.m ≤ (1+D.k)*b.n+D.C₀ ∧
    (1-D.k)*b.n-D.C₀ ≤ b.full x y ∧
    b.fst x ≤ (1+D.k)*b.n+D.C₀ ∧ b.snd y ≤ (1+D.k)*b.n+D.C₀ := by
  have hu (m : ℝ) (h : D.up b.n m ≤ D.pay) : (1-D.k)*b.n-D.C₀ ≤ m := by
    have he := (mul_le_mul_iff_right₀ D.hp).mp (Real.exp_le_exp.mp h)
    linarith
  have hd (m : ℝ) (h : D.dn b.n m ≤ D.pay) : m ≤ (1+D.k)*b.n+D.C₀ := by
    have he := (mul_le_mul_iff_right₀ D.hp).mp (Real.exp_le_exp.mp h)
    linarith
  unfold fund at hc
  have hu' (m : ℝ) : 0 < D.up b.n m := Real.exp_pos _
  have hd' (m : ℝ) : 0 < D.dn b.n m := Real.exp_pos _
  have := hu' b.m
  have := hd' b.m
  have := hu' (b.full x y)
  have := hd' (b.fst x)
  have := hd' (b.snd y)
  exact ⟨hu _ (by linarith), hd _ (by linarith), hu _ (by linarith),
    hd _ (by linarith), hd _ (by linarith)⟩

lemma drift_bound {b : Book V} {x y : V} (hn : 0 ≤ b.n)
    (hc : D.fund b x y ≤ D.pay) :
    D.drift b x y ≤ 10*D.C₀ - D.ρ/4*b.n := by
  obtain ⟨hm, _, hf, hi, hj⟩ := D.fund_bounds hc
  have hk := D.kp
  have h' := D.ksmall
  have hρ : D.ρ = 10000 * D.k := by unfold k; ring
  have h1 : 10*D.k+4*D.k^2 ≤ D.ρ/4 := by nlinarith
  have h2 : 4+4*D.k ≤ 10 := by linarith
  unfold drift
  linarith [mul_le_mul_of_nonneg_right h1 hn, mul_le_mul_of_nonneg_right h2 D.c₀.le,
    mul_le_mul_of_nonneg_left (add_le_add hi hj) (by positivity : 0 ≤ 1+2*D.k)]

lemma size_links : (Fintype.card (Link I) : ℝ) ≤ D.t^2 := by
  rw [Fintype.card_prod, Nat.cast_mul,sq]
  exact mul_self_le_mul_self (by positivity) D.ok.size

lemma pay_split :
    5*D.t^2 + 1 + D.t ≤ D.pay*D.τ := by
  rw [D.pay_eq, div_mul_cancel₀ _ D.ok.hs.ne']
  nlinarith [D.ct]

end Plan

structure State (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] where
  P : Prob (I → V)
  w : ℝ
  T : ℝ
  book : Link I → Book V
  r : I → V → ℝ
  W : I → (I → V) → ℝ

namespace State
variable (s : State I V)

def N := ∑ e, (s.book e).n
def M := ∑ e, (s.book e).m

def J (D : Plan I V) (x : I → V) :=
  ∑ e, D.drift (s.book e) (x e.1) (x e.2)

def Jcut (D : Plan I V) (v : I) (x : I → V) :=
  ∑ e : Link I, if crosses v e then D.drift (s.book e) (x e.1) (x e.2) else 0

def F (D : Plan I V) (x : I → V) :=
  ∑ e, D.fund (s.book e) (x e.1) (x e.2)

def singles (D : Plan I V) := ∑ i, (D.π i).avg (s.r i)
def complements (D : Plan I V) := ∑ i ∈ D.S, D.base.avg (s.W i)
def capital (D : Plan I V) :=
  s.P.avg (s.F D) + Real.exp s.T + s.singles D + (D.pay / D.K) * s.complements D

def mc (D : Plan I V) (i : I) :=
  D.b + s.T + 2*s.M + s.N * (D.B + D.B / D.d i)
def wc (D : Plan I V) := s.T + 2*s.M + s.N * (D.B / D.δ + Real.log (1 / D.k))

def Good (D : Plan I V) : Prop :=
  ∀ x, 0 < s.P.w x → ∀ e, D.fund (s.book e) (x e.1) (x e.2) ≤ D.pay

def Ratios (D : Plan I V) : Prop :=
  ∀ i a, 0 < (s.P.marg i).w a →
    (D.π i).w a * s.r i a ≤ Real.exp D.C₀ * (s.P.marg i).w a

def Small (D : Plan I V) : Prop := ∀ i ∈ D.S, D.base.avg (s.W i) ≤ D.K

def support : Finset (I → V) := univ.filter fun x => 0 < s.P.w x

lemma positive : ∃ x, 0 < s.P.w x := by
  by_contra! h
  have h' : ∑ x, s.P.w x ≤ 0 := sum_nonpos fun x _ => h x
  rw [s.P.total] at h'
  linarith

lemma fund_le (D : Plan I V) (e : Link I) (x : I → V) :
    D.fund (s.book e) (x e.1) (x e.2) ≤ s.F D x :=
  single_le_sum (f := fun j : Link I => D.fund (s.book j) (x j.1) (x j.2))
    (fun _ _ => D.fund_nn ..) (mem_univ e)

lemma F_nn (D : Plan I V) (x : I → V) : 0 ≤ s.F D x :=
  sum_nonneg fun _ _ => D.fund_nn ..

end State

structure Sound (D : Plan I V) (s : State I V) : Prop where
  wp : 0 < s.w
  rate : Real.exp (-s.wc D) ≤ s.w
  rnn : ∀ i a, 0 ≤ s.r i a
  Wnn : ∀ i ∈ D.S, ∀ x, 0 ≤ s.W i x
  Wdep : ∀ i ∈ D.S, Depends (univ.erase i) (s.W i)
  off : ∀ i, i ∉ D.S₀ → s.r i = (fun _ => 1)
  shape : ∃ f : (I → V) → ℝ, Depends D.S₀ f ∧ ∀ x, s.P.w x = D.base.w x * f x
  nnn : ∀ e, 0 ≤ (s.book e).n
  dormant : ∀ e, ¬ On D e → ∀ a b, D.fund (s.book e) a b ≤ D.pay
  mc : ∀ i, (s.P.marg i).dom (s.mc D i) (D.π i)
  joint : ∀ x, 0 < s.P.w x →
    s.P.w x ≤ D.P.w x * Real.exp (s.T + s.J D x) * ∏ i, s.r i (x i)
  cut : ∀ v ∈ D.S, ∀ x, 0 < s.P.w x →
    s.P.w x ≤ Real.exp (D.c + s.T + s.Jcut D v x) * D.H v x *
      D.base.w x * s.r v (x v) * s.W v x
  spent : s.M ≤ D.mMax + D.k

variable {s : State I V}

namespace Sound

lemma Nnn (hs : Sound D s) : 0 ≤ s.N := sum_nonneg fun i _ => hs.nnn i

lemma singles_nn (hs : Sound D s) : 0 ≤ s.singles D :=
  sum_nonneg fun i _ => (D.π i).avg_nonneg (hs.rnn i)

lemma comp_nn (hs : Sound D s) : 0 ≤ s.complements D :=
  sum_nonneg fun i hi => D.base.avg_nonneg (hs.Wnn i hi)

lemma capital_nn (hs : Sound D s) : 0 ≤ s.capital D := add_nonneg
  (add_nonneg (add_nonneg (s.P.avg_nonneg (s.F_nn D))
    (Real.exp_pos _).le) hs.singles_nn)
      (mul_nonneg (div_nonneg D.pp.le (zero_le_one.trans D.ok.hk)) hs.comp_nn)

lemma trim_ok (hs : Sound D s) (hc : s.capital D < D.pay) : s.T ≤ D.C₀ := by
  have h₁ := s.P.avg_nonneg (s.F_nn D)
  have h₂ := mul_nonneg (div_nonneg D.pp.le (zero_le_one.trans D.ok.hk)) hs.comp_nn
  have h₃ := hs.singles_nn
  apply Real.exp_le_exp.mp
  unfold State.capital at hc
  linarith [D.p_bound]

lemma small (hs : Sound D s) (hc : s.capital D < D.pay) : s.Small D := by
  intro i hi
  have hh : D.base.avg (s.W i) ≤ s.complements D :=
    single_le_sum (f := fun j => D.base.avg (s.W j))
      (fun j hj => D.base.avg_nonneg (hs.Wnn j hj)) hi
  have ht := mul_le_mul_of_nonneg_left hh (div_nonneg D.pp.le (zero_le_one.trans D.ok.hk))
  have h₀ := hs.singles_nn
  have h₁ := s.P.avg_nonneg (s.F_nn D)
  have h₂ := Real.exp_pos s.T
  have hK := zero_lt_one.trans_le D.ok.hk
  have hle : D.pay / D.K * D.base.avg (s.W i) ≤ D.pay := by
    unfold State.capital at hc
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hK] at hle
  exact (mul_le_mul_iff_right₀ D.pp).mp hle

lemma J_bound (hs : Sound D s) (hg : s.Good D) {x : I → V} (hx : 0 < s.P.w x) :
    s.J D x ≤ 10*D.t^2*D.C₀ - D.ρ/4*s.N := by
  calc
    _ ≤ ∑ e, (10*D.C₀ - D.ρ/4*(s.book e).n) :=
      sum_le_sum fun e _ => D.drift_bound (hs.nnn e) (hg x hx e)
    _ = (Fintype.card (Link I):ℝ) * (10*D.C₀) - D.ρ/4*s.N := by
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]; rfl
    _ ≤ _ := by
      have := D.c₀
      linarith [mul_le_mul_of_nonneg_right D.size_links (by positivity : 0 ≤ 10*D.C₀)]

lemma Jcut_bound (hs : Sound D s) (hg : s.Good D) (v : I)
    {x : I → V} (hx : 0 < s.P.w x) : s.Jcut D v x ≤ 10*D.t^2*D.C₀ := by
  calc
    _ ≤ ∑ _e : Link I, 10*D.C₀ := sum_le_sum fun e _ => by
      split
      · exact (D.drift_bound (hs.nnn e) (hg x hx e)).trans
          (sub_le_self _ (mul_nonneg (div_nonneg D.ok.hr.le (by norm_num)) (hs.nnn e)))
      · have := D.c₀
        positivity
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      have := D.c₀
      linarith [mul_le_mul_of_nonneg_right D.size_links (by positivity : 0 ≤ 10*D.C₀)]

end Sound
end R3.Expo

end

/-! Price and density bounds on the surviving points in the pair experiment. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V} {s : State I V}

lemma outside_marg {π : I → Prob V} {P : Prob (I → V)} {S : Finset I}
    {f : (I → V) → ℝ} (hf : Depends S f) (hw : ∀ x, P.w x = (Prob.pi π).w x * f x)
    {i : I} (hi : i ∉ S) : P.marg i = π i := by
  have havg : (Prob.pi π).avg f = 1 := by
    unfold Prob.avg
    simp only [← hw, P.total]
  have test (g : V → ℝ) : (P.marg i).avg g = (π i).avg g := by
    let h (x : I → V) := f x * g (x i)
    have hs (x y : I → V) : h (splice S x y) = f x * g (y i) := by
      unfold h
      rw [hf (splice S x y) x (fun j hj => by simp [splice, hj])]
      simp [splice, hi]
    calc
      _ = (Prob.pi π).avg h := by
        rw [Prob.marg, Prob.avg_map]
        simp only [Prob.avg,h,← mul_assoc,← hw]
      _ = _ := by
        rw [← Prob.avg_pi_splice π S h]
        simp only [hs, Prob.avg_const_mul, Prob.avg_pi_apply π i g, Prob.avg_mul, havg, one_mul]
  have eq : (P.marg i).w = (π i).w := by
    funext a
    simpa [Prob.avg] using test (fun x => if x = a then 1 else 0)
  exact (by cases h : P.marg i; cases j : π i; rw [h,j] at eq; congr 1)

lemma ratio_avg_le (P Q : Prob (I → V)) (S : Finset I) {f : (I → V) → ℝ}
    (hf : Depends S f) (hn : ∀ x, 0 ≤ f x) :
    P.avg (fun x => Q.within S x / P.within S x * f x) ≤ Q.avg f := by
  let g (x y : I → V) := (if Exposure.same S y x then 1 else 0 : ℝ) * (f x / P.within S x)
  calc
    _ = P.avg (fun x => Q.avg (g x)) := by
      congr 1
      funext x
      unfold g
      rw [Q.avg_mul]
      change Q.within S x / P.within S x * f x = Q.within S x * (f x / P.within S x)
      ring
    _ = Q.avg (fun y => P.avg (fun x => g x y)) := P.avg_comm Q g
    _ ≤ Q.avg f := by
      apply Q.avg_mono
      intro y
      have hg (x : I → V) : g x y =
          (if Exposure.same S x y then (1:ℝ) else 0) * (f y / P.within S y) := by
        by_cases h : Exposure.same S x y
        · have h' : Exposure.same S y x := fun i hi => (h i hi).symm
          unfold g
          rw [ite_eq_left h, ite_eq_left h', hf x y h, Exposure.within_const P x y h]
        · have h' : ¬ Exposure.same S y x := fun h' => h (fun i hi => (h' i hi).symm)
          simp [g, h, h']
      simp only [hg, P.avg_mul]
      change P.within S y * (f y / P.within S y) ≤ _
      rcases eq_or_ne (P.within S y) 0 with h | h
      · simpa [h] using hn y
      · exact (mul_div_cancel₀ _ h).le

lemma pi_except (π : I → Prob V) (v : I) (x : I → V) :
    (Prob.pi π).w x = (π v).w (x v) * (Prob.pi π).within (univ.erase v) x := by
  rw [Prob.within_pi]
  exact (mul_prod_erase _ (fun j => (π j).w (x j)) (mem_univ v)).symm

namespace Sound

lemma outside (hs : Sound D s) {i : I} (hi : i ∉ D.S₀) : s.P.marg i = D.π i := by
  obtain ⟨_,hf,hw⟩ := hs.shape
  exact outside_marg hf hw hi

lemma base_pos (hs : Sound D s) (x : I → V) (hx : 0 < s.P.w x) : 0 < D.base.w x := by
  obtain ⟨f,_,hw⟩ := hs.shape
  by_contra! he
  rw [hw x, le_antisymm he (D.base.nn x), zero_mul] at hx
  exact lt_irrefl _ hx

lemma total_ratio (hs : Sound D s) (hr : s.Ratios D)
    {x : I → V} (hx : 0 < s.P.w x) :
    D.base.w x * (∏ i, s.r i (x i)) ≤
      Real.exp (D.t*D.C₀) * (Prob.pi s.P.marg).w x := by
  calc
    _ = ∏ i, (D.π i).w (x i) * s.r i (x i) := (prod_mul_distrib ..).symm
    _ ≤ ∏ i, Real.exp D.C₀ * (s.P.marg i).w (x i) :=
      prod_le_prod₀ (fun i _ => mul_nonneg ((D.π i).nn _) (hs.rnn i _))
        (fun i _ => hr i _ (hx.trans_le (s.P.marg_ge i x)))
    _ = Real.exp (Fintype.card I * D.C₀) * (Prob.pi s.P.marg).w x := by
      rw [prod_mul_distrib, prod_const, card_univ, Real.exp_nat_mul]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right D.ok.size D.c₀.le)) ((Prob.pi _).nn _)

lemma transfer_strong (hs : Sound D s) (hr : s.Ratios D)
    (hg : s.Good D) (ht : s.T ≤ D.C₀) (x : I → V) :
    s.P.w x * D.base.w x ≤ Real.exp (D.C-D.ρ/4*s.N)*D.P.w x*(Prob.pi s.P.marg).w x := by
  rcases (s.P.nn x).eq_or_lt with hx | hx
  · rw [← hx,zero_mul]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (D.P.nn _)) ((Prob.pi _).nn _)
  have hspan : s.T+s.J D x + D.t*D.C₀ ≤ D.C-D.ρ/4*s.N := by
    have hC : D.C = (10*D.t^2+D.t+2)*D.C₀ := rfl
    rw [hC]
    linarith [hs.J_bound hg hx, D.c₀]
  calc
    _ ≤ (D.P.w x * Real.exp (s.T+s.J D x) * ∏ i, s.r i (x i)) * D.base.w x :=
      mul_le_mul_of_nonneg_right (hs.joint x hx) (D.base.nn _)
    _ = D.P.w x * Real.exp (s.T+s.J D x) * (D.base.w x * ∏ i, s.r i (x i)) := by ring
    _ ≤ D.P.w x * Real.exp (s.T+s.J D x) *
        (Real.exp (D.t*D.C₀) * (Prob.pi s.P.marg).w x) :=
      mul_le_mul_of_nonneg_left (hs.total_ratio hr hx) (mul_nonneg (D.P.nn _) (Real.exp_pos _).le)
    _ = Real.exp (s.T+s.J D x + D.t*D.C₀) * D.P.w x * (Prob.pi s.P.marg).w x :=
      by rw [Real.exp_add (s.T+s.J D x)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hspan) (D.P.nn _)) ((Prob.pi _).nn _)

lemma cap_strong (hs : Sound D s) (hr : s.Ratios D) (hg : s.Good D)
    (ht : s.T ≤ D.C₀) : s.P.dom (D.B-D.ρ/4*s.N) (Prob.pi s.P.marg) := by
  intro x
  rcases (s.P.nn x).eq_or_lt with hx|hx
  · rw [← hx]
    exact mul_nonneg (Real.exp_pos _).le ((Prob.pi _).nn _)
  apply le_of_mul_le_mul_right _ (hs.base_pos x hx)
  calc
    _ ≤ _ := hs.transfer_strong hr hg ht x
    _ ≤ Real.exp (D.C-D.ρ/4*s.N) * (Real.exp D.b * D.base.w x) * (Prob.pi s.P.marg).w x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (D.ok.cap x) (Real.exp_pos _).le)
        ((Prob.pi _).nn _)
    _ = _ := by
      rw [Plan.B, add_comm D.b, show D.C+D.b-D.ρ/4*s.N = D.C-D.ρ/4*s.N+D.b by ring,
        Real.exp_add]
      ring

lemma cap (hs : Sound D s) (hr : s.Ratios D) (hg : s.Good D)
    (ht : s.T ≤ D.C₀) : s.P.dom D.B (Prob.pi s.P.marg) := by
  intro x
  exact (hs.cap_strong hr hg ht x).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg (by have := D.ok.hr; positivity) hs.Nnn)))
    ((Prob.pi _).nn _))

lemma num_bound (hs : Sound D s) (hr : s.Ratios D) (hg : s.Good D)
    (ht : s.T ≤ D.C₀) : s.N ≤ D.nMax := by
  have h := sum_le_sum (s := univ) fun x _ => hs.cap_strong hr hg ht x
  rw [← mul_sum, s.P.total,(Prob.pi _).total,mul_one,Real.one_le_exp_iff] at h
  rw [Plan.nMax,le_div_iff₀ D.ok.hr]
  linarith

lemma mean_bound (hs : Sound D s) (hr : s.Ratios D) (hg : s.Good D)
    (ht : s.T ≤ D.C₀) : s.M ≤ D.mMax := by
  obtain ⟨x,hx⟩ := s.positive
  have h := hs.num_bound hr hg ht
  calc
    _ ≤ ∑ e, ((1+D.k)*(s.book e).n+D.C₀) :=
      sum_le_sum fun e _ => (D.fund_bounds (hg x hx e)).2.1
    _ = (1+D.k)*s.N + (Fintype.card (Link I) : ℝ)*D.C₀ := by
      rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
      rfl
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h (by have := D.kp; positivity))
      (mul_le_mul_of_nonneg_right D.size_links D.c₀.le)

lemma cut_out (hs : Sound D s) (hr : s.Ratios D) (hg : s.Good D)
    (ht : s.T ≤ D.C₀) (hu : s.Small D) (v : I) (hv : v ∈ D.S) :
    ∃ U : (I → V) → ℝ, Depends (univ.erase v) U ∧
      (Prob.pi s.P.marg).avg U ≤ D.K ∧ ∀ x, 0 ≤ U x ∧
        s.P.w x ≤ Real.exp (D.c+D.C) * D.H v x * (Prob.pi s.P.marg).w x * U x := by
  let S := univ.erase v
  let q := Prob.pi s.P.marg
  let U := fun x => D.base.within S x / q.within S x * s.W v x
  have hU (x) : 0 ≤ U x := mul_nonneg
    (div_nonneg (D.base.mass_nonneg _) (q.mass_nonneg _)) (hs.Wnn v hv _)
  refine ⟨U, ?_, (ratio_avg_le q D.base S (hs.Wdep v hv) (hs.Wnn v hv)).trans
    (hu v hv), fun x => ⟨hU x, ?_⟩⟩
  · intro x y hx
    unfold U
    rw [Exposure.within_const D.base x y hx, Exposure.within_const q x y hx,
      hs.Wdep v hv x y hx]
  have hH := (D.ok.cuts v hv).2.2 x |>.1
  have hq := q.nn x
  rcases (s.P.nn x).eq_or_lt with hx|hx
  · rw [← hx]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hH) hq) (hU _)
  have hq' : 0 < q.within S x := by
    rw [Prob.within_pi]
    exact prod_pos fun i _ => hx.trans_le (s.P.marg_ge i x)
  have hqeq : q.w x = (s.P.marg v).w (x v) * q.within S x := pi_except ..
  have hpeq : D.base.w x = (D.π v).w (x v) * D.base.within S x := pi_except ..
  have he : D.base.w x * s.r v (x v) * s.W v x ≤ Real.exp D.C₀ * q.w x * U x := by
    calc
      _ = (D.π v).w (x v) * s.r v (x v) * (D.base.within S x * s.W v x) := by
        rw [hpeq]
        ring
      _ ≤ Real.exp D.C₀ * (s.P.marg v).w (x v) * (D.base.within S x * s.W v x) :=
        mul_le_mul_of_nonneg_right (hr v _ (hx.trans_le (s.P.marg_ge v x)))
          (mul_nonneg (D.base.mass_nonneg _) (hs.Wnn v hv _))
      _ = _ := by
        rw [hqeq]
        unfold U
        field_simp
  have bound : D.c + s.T + s.Jcut D v x + D.C₀ ≤ D.c+D.C := by
    rw [show D.C = (10*D.t^2+D.t+2)*D.C₀ from rfl]
    linarith [hs.Jcut_bound hg v hx, mul_nonneg D.ct D.c₀.le]
  have hx' := hs.cut v hv x hx
  calc
    _ ≤ _ := hx'
    _ = Real.exp (D.c+s.T+s.Jcut D v x)*D.H v x*(D.base.w x*s.r v (x v)*s.W v x) :=
      by ring
    _ ≤ Real.exp (D.c+s.T+s.Jcut D v x)*D.H v x*(Real.exp D.C₀*q.w x*U x) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (Real.exp_pos _).le hH)
    _ = Real.exp (D.c+s.T+s.Jcut D v x+D.C₀)*D.H v x*q.w x*U x := by
      rw [Real.exp_add _ D.C₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr bound) hH)
        hq) (hU x)

end Sound
namespace Plan

variable (D : Plan I V)
lemma nMax_pos : 0 < D.nMax := div_pos (mul_pos (by norm_num) D.bp) D.ok.hr
lemma mMax_pos : 0 < D.mMax := by
  unfold mMax
  have := D.nMax_pos
  have := D.kp
  have := D.c₀
  positivity
lemma log_pos : 0 ≤ Real.log (1/D.k) :=
  Real.log_nonneg ((le_div_iff₀ D.kp).mpr (by linarith [D.ksmall]))
lemma amount :
    D.A = D.b + D.C₀ + 2*D.mMax + D.nMax*(2*D.B+Real.log (1/D.k)) + 1 := by
  rw [D.k_inv]
  rfl
lemma budget {t m n w u : ℝ} (ht : t ≤ D.C₀) (hm : m ≤ D.mMax) (hn : n ≤ D.nMax)
    (h0 : 0 ≤ n) (hu : 0 < u) (hu' : u ≤ 1)
    (hw : w*u ≤ 2*D.B+Real.log (1/D.k)) :
    D.b + t + 2*m + n*w ≤ D.A/u := by
  have hb := D.ok.hb
  have hc := D.c₀
  have hm₀ := D.mMax_pos
  have hpos : 0 ≤ 2*D.B+Real.log (1/D.k) := add_nonneg
    (mul_nonneg (by norm_num) D.bp.le) D.log_pos
  rw [le_div_iff₀ hu, amount]
  calc
    _ = (D.b+t+2*m)*u + n*(w*u) := by ring
    _ ≤ (D.b + D.C₀ + 2*D.mMax)*1 + D.nMax*(2*D.B+Real.log (1/D.k)) := by
      exact add_le_add (mul_le_mul (by linarith) hu' hu.le (by linarith))
        ((mul_le_mul_of_nonneg_left hw h0).trans (mul_le_mul_of_nonneg_right hn hpos))
    _ ≤ _ := by linarith

end Plan

namespace Sound

lemma leaf (hs : Sound D s) (hr : s.Ratios D) (hg : s.Good D)
    (ht : s.T ≤ D.C₀) (hu : s.Small D)
    (hpow : ∀ e ∈ D.E, PairPower s.P e D.d (1+D.ρ)) : Leaf D s.P s.w := by
  have hn := hs.num_bound hr hg ht
  have hm := hs.mean_bound hr hg ht
  refine ⟨fun i hi => hs.outside hi, ?_, ?_, hpow, hs.cap hr hg ht, ?_, hs.cut_out hr hg ht hu⟩
  · refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) hs.rate
    have hw := D.budget ht hm hn hs.Nnn D.ok.hd D.ok.hd'
      (w := D.B/D.δ + Real.log (1/D.k)) (by
        rw [add_mul,div_mul_cancel₀ _ D.ok.hd.ne']
        linarith [mul_le_of_le_one_right D.log_pos D.ok.hd', D.bp])
    unfold State.wc
    linarith [D.ok.hb]
  · intro i x
    have hp := D.ok.hd.trans_le (D.ok.deficits i).1
    have h1 : D.d i ≤ 1 := by linarith [(D.ok.deficits i).2,D.ok.hr']
    have he : s.mc D i ≤ D.A/D.d i := D.budget ht hm hn hs.Nnn hp h1 (by
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      linarith [mul_le_of_le_one_right D.bp.le h1,D.log_pos])
    exact (hs.mc i x).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr he) ((D.π i).nn x))
  · intro x
    have hh := sub_le_self D.C (mul_nonneg (by have := D.ok.hr; positivity) hs.Nnn :
      0 ≤ D.ρ/4*s.N)
    exact (hs.transfer_strong hr hg ht x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr hh) (D.P.nn _)) ((Prob.pi _).nn _))

end Sound
end R3.Expo

end

/-! Deterministic deletions of failing singleton or pair values.
Each deletion spends capital only on values actually removed. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V} {s : State I V} {P Q : Prob (I → V)}
variable {G : Gate D} {p : ℝ}

lemma child_exists (h : P.avg G.val = p) (hp : 0 < p) :
    ∃ Q, Child P G p Q := by
  let Q : Prob (I → V) :=
    ⟨fun x => P.w x * G.val x / p, fun x => div_nonneg
      (mul_nonneg (P.nn _) (G.mask _).1) hp.le, by
      rw [← sum_div]
      exact (congrArg (· / p) h).trans (div_self hp.ne')⟩
  refine ⟨Q,hp,fun x => ?_⟩
  change p * (P.w x * G.val x / p) = _
  rw [mul_div_cancel₀ _ hp.ne',mul_comm]

namespace Child

lemma support (h : Child P G p Q) {x : I → V} (hx : 0 < Q.w x) :
    0 < P.w x ∧ 0 < G.val x := by
  have hp := (mul_pos h.pos hx).trans_eq (h.eq x)
  exact ⟨pos_of_mul_pos_right hp (G.mask _).1, pos_of_mul_pos_left hp (P.nn _)⟩

lemma avg (h : Child P G p Q) (f : (I → V) → ℝ) :
    p * Q.avg f = P.avg (fun x => G.val x * f x) := by
  simp only [Prob.avg, mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, h.eq];ring

lemma tilt (h : Child s.P G p Q) (hs : Sound D s) :
    ∃ f : (I → V) → ℝ, Depends D.S₀ f ∧ ∀ x, Q.w x = D.base.w x * f x := by
  obtain ⟨f,hf,he⟩ := hs.shape
  refine ⟨fun x => G.val x * f x / p, fun x y hh => ?_, fun x => ?_⟩
  · dsimp only
    rw [G.dep x y hh,hf x y hh]
  · dsimp only
    apply mul_left_cancel₀ h.pos.ne'
    rw [h.eq, he, mul_left_comm p, mul_div_cancel₀ _ h.pos.ne']
    ring

lemma marg_dom (h : Child P G p Q) (i : I) (a : V) :
    p * (Q.marg i).w a ≤ (P.marg i).w a := by
  rw [Prob.marg, Prob.marg, Prob.map_w, Prob.map_w, Prob.mass, Prob.mass, h.avg]
  apply P.avg_mono
  intro x
  exact mul_le_of_le_one_left (by split <;> norm_num) (G.mask _).2

lemma card_le (h : Child s.P G p Q) :
    (univ.filter fun x => 0 < Q.w x) ⊆ s.support := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(h.support (mem_filter.mp hx).2).1⟩

end Child

structure Repair (D : Plan I V) (s : State I V) where
  gate : Gate D
  r : I → V → ℝ
  rnn : ∀ i a, 0 ≤ r i a
  out : ∀ i, i ∉ D.S₀ → r i = (fun _ => 1)
  witness : ∃ x, 0 < s.P.w x ∧ gate.val x = 0
  same : ∀ x, 0 < gate.val x → ∀ i, r i (x i) = s.r i (x i)
  savings : D.pay * (1 - s.P.avg gate.val) +
      s.P.avg (fun x => gate.val x * s.F D x) + (∑ i, (D.π i).avg (r i)) ≤
    s.P.avg (s.F D) + s.singles D

lemma fix_book (hs : Sound D s) (h : ¬ s.Good D) : Nonempty (Repair D s) := by
  unfold State.Good at h
  push Not at h
  obtain ⟨x,hx,e,he⟩ := h
  have hon : On D e := by
    by_contra h0
    exact he.not_ge (hs.dormant e h0 _ _)
  let d (y : I → V) := y e.1 = x e.1 ∧ y e.2 = x e.2
  let g (y : I → V) : ℝ := if d y then 0 else 1
  have hg : Mask g := fun y => by unfold g; split <;> norm_num
  have hd : Depends {e.1,e.2} g := by
    intro y z hy
    unfold g d
    rw [hy e.1 (by simp),hy e.2 (by simp)]
  let gate := Gate.pair hon.2 hg hd
  have gv (y : I → V) : gate.val y = g y := Gate.pair_val ..
  refine ⟨gate,s.r,hs.rnn,hs.off,⟨x,hx,by rw [gv]; simp [g,d]⟩,
    fun _ _ _ => rfl, ?_⟩
  apply add_le_add_left
  calc
    _ = s.P.avg (fun y => D.pay*(1-gate.val y)+gate.val y*s.F D y) := by
      rw [s.P.avg_add,s.P.avg_const_mul,s.P.avg_sub,s.P.avg_one]
    _ ≤ _ := by
      apply s.P.avg_mono
      intro y
      rw [gv]
      unfold g
      split
      next hy =>
        have hh := s.fund_le D e y
        rw [hy.1,hy.2] at hh
        simpa using he.le.trans hh
      · simp

lemma exists_marg {i : I} {a : V} (ha : 0 < (P.marg i).w a) :
    ∃ x, 0 < P.w x ∧ x i = a := by
  rw [Prob.marg, Prob.map_w,Prob.mass] at ha
  by_contra! hn
  have hm : P.avg (fun x => if x i = a then (1:ℝ) else 0) ≤ 0 := by
    apply le_trans (P.avg_mono_w (g := fun _ => 0) ?_) P.avg_zero.le
    intro x hx
    simp [hn x hx]
  exact ha.not_ge (by simpa [Prob.avg] using hm)

lemma fix_ratio (hs : Sound D s) (h : ¬ s.Ratios D) : Nonempty (Repair D s) := by
  unfold State.Ratios at h
  push Not at h
  obtain ⟨i,a,ha,hv⟩ := h
  have hi : i ∈ D.S₀ := by
    by_contra hn
    rw [hs.off i hn, hs.outside hn, mul_one] at hv
    exact hv.not_ge (le_mul_of_one_le_left ((D.π i).nn _)
      (Real.one_le_exp_iff.mpr D.c₀.le))
  let g (b : V) : ℝ := if b = a then 0 else 1
  have hg : Mask g := fun b => by unfold g; split <;> norm_num
  let gate := Gate.single hi hg
  have gv (y : I → V) : gate.val y = g (y i) := Gate.single_val ..
  let r (j : I) (b : V) : ℝ := if j = i ∧ b = a then 0 else s.r j b
  obtain ⟨x,hx,hxi⟩ := exists_marg ha
  refine ⟨gate,r,?_,?_,⟨x,hx,by rw [gv];simp [g,hxi]⟩,?_,?_⟩
  · intro j b
    unfold r
    split
    · exact le_rfl
    · exact hs.rnn j b
  · intro j hj
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [r, hn, hs.off j hj]
  · intro y hy j
    have hn : y i ≠ a := by
      intro h
      rw [gv] at hy
      simp [g,h] at hy
    by_cases h : j = i
    · subst j
      simp [r,hn]
    · simp [r,h]
  · have hmass : 1-s.P.avg gate.val = (s.P.marg i).w a := by
      rw [Prob.marg,Prob.map_w,Prob.mass,← s.P.avg_one,← s.P.avg_sub]
      congr 1
      funext y
      rw [gv]
      by_cases h : y i = a <;> simp [g,h,s.P.avg_one]
    have hr : s.singles D - (∑ j, (D.π j).avg (r j)) = (D.π i).w a * s.r i a := by
      rw [State.singles,← sum_sub_distrib, sum_eq_single i]
      · rw [← Prob.avg_sub,Prob.avg, sum_eq_single a]
        · simp [r]
        · intro b _ hb
          simp [r,hb]
        · simp
      · intro j _ hj
        simp [r,hj]
      · simp
    have hF : s.P.avg (fun y => gate.val y*s.F D y) ≤ s.P.avg (s.F D) :=
      s.P.avg_mono fun y => mul_le_of_le_one_left (s.F_nn D y) (gate.mask _).2
    rw [hmass]
    linarith [mul_le_mul_of_nonneg_right D.p_bound ha.le]

namespace Repair
variable (R : Repair D s)

def take (Q : Prob (I → V)) (p : ℝ) : State I V where
  P := Q
  T := s.T - Real.log p
  book := s.book
  w := s.w * p
  W := s.W
  r := R.r

lemma price (hs : Sound D s) (hv : s.capital D < D.pay) :
    0 < s.P.avg R.gate.val := by
  have hc := R.savings
  have h₁ : 0 ≤ s.P.avg (fun x => R.gate.val x * s.F D x) :=
    s.P.avg_nonneg fun x => mul_nonneg (R.gate.mask x).1 (s.F_nn D x)
  have h₂ : 0 ≤ ∑ i, (D.π i).avg (R.r i) :=
    sum_nonneg fun i _ => (D.π i).avg_nonneg (R.rnn i)
  have h₃ := mul_nonneg (div_nonneg D.pp.le (zero_le_one.trans D.ok.hk)) hs.comp_nn
  unfold State.capital at hv
  by_contra! he
  linarith [mul_nonpos_of_nonneg_of_nonpos D.pp.le he, Real.exp_pos s.T]

lemma shorter (h : Child s.P R.gate p Q) :
    (R.take Q p).support.card < s.support.card := by
  obtain ⟨x,hx,hg⟩ := R.witness
  refine card_lt_card ⟨h.card_le,fun hsub => ?_⟩
  have hq := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ x,hx⟩))).2
  exact (h.support hq).2.ne' hg

lemma cost (hs : Sound D s) (h : Child s.P R.gate p Q) (hm : s.P.avg R.gate.val = p) :
    D.pay * (1-p) + p * (R.take Q p).capital D ≤ s.capital D := by
  have hp := h.pos
  have h1 : p ≤ 1 := hm ▸ s.P.avg_le (fun x => (R.gate.mask x).2)
  have he : p * Real.exp (s.T-Real.log p) = Real.exp s.T := by
    rw [Real.exp_sub, Real.exp_log hp, mul_div_cancel₀ _ hp.ne']
  have h₂ : 0 ≤ ∑ i, (D.π i).avg (R.r i) :=
    sum_nonneg fun i _ => (D.π i).avg_nonneg (R.rnn i)
  have h₃ := mul_nonneg (div_nonneg D.pp.le (zero_le_one.trans D.ok.hk)) hs.comp_nn
  have hc := R.savings
  rw [hm] at hc
  change D.pay*(1-p)+p*(Q.avg (s.F D)+Real.exp (s.T-Real.log p)+
    (∑ i, (D.π i).avg (R.r i))+D.pay/D.K*s.complements D) ≤ _
  unfold State.capital
  rw [mul_add p, mul_add p, mul_add p, h.avg, he]
  linarith [mul_le_of_le_one_left h₂ h1,mul_le_of_le_one_left h₃ h1]

lemma valid (hs : Sound D s) (h : Child s.P R.gate p Q) : Sound D (R.take Q p) := by
  have hp := h.pos
  have hle (x) : p * Q.w x ≤ s.P.w x := (h.eq x).le.trans
    (mul_le_of_le_one_left (s.P.nn x) (R.gate.mask x).2)
  refine ⟨mul_pos hs.wp hp, ?_, R.rnn, hs.Wnn, hs.Wdep, R.out, h.tilt hs,
    hs.nnn, hs.dormant, ?_, ?_, ?_, hs.spent⟩
  · have he : -(R.take Q p).wc D = -s.wc D + Real.log p := by
      unfold State.wc State.N State.M
      dsimp only [take]
      ring
    rw [he,Real.exp_add,Real.exp_log hp]
    exact mul_le_mul_of_nonneg_right hs.rate hp.le
  · intro i a
    have he : (R.take Q p).mc D i = s.mc D i - Real.log p := by
      unfold State.mc State.N State.M
      dsimp only [take]
      ring
    rw [he,Real.exp_sub,Real.exp_log hp,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact (h.marg_dom i a).trans (hs.mc i a)
  · intro x hx
    obtain ⟨hx₀,gx⟩ := h.support hx
    have hh := (hle x).trans (hs.joint x hx₀)
    change Q.w x ≤ D.P.w x * Real.exp (s.T - Real.log p + s.J D x) * ∏ i, R.r i (x i)
    simp only [R.same x gx]
    rw [sub_add_eq_add_sub,Real.exp_sub,Real.exp_log hp]
    apply le_of_mul_le_mul_left _ hp
    refine hh.trans_eq ?_
    field_simp
  · intro v hv x hx
    obtain ⟨hx₀,gx⟩ := h.support hx
    have hh := (hle x).trans (hs.cut v hv x hx₀)
    change Q.w x ≤ Real.exp (D.c+(s.T-Real.log p)+s.Jcut D v x) * D.H v x *
      D.base.w x * R.r v (x v) * s.W v x
    rw [R.same x gx, ← add_sub_assoc, sub_add_eq_add_sub, Real.exp_sub, Real.exp_log hp]
    apply le_of_mul_le_mul_left _ hp
    refine hh.trans_eq ?_
    field_simp

end Repair
end R3.Expo

end

/-! Choose a violating rectangle by maximization. Deleting a row gives
the lower bound on conditional success at both endpoints. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V} {P : Prob (I → V)}

def flag {X : Type} (D : X → Prop) (x : X) : ℝ := if D x then 1 else 0

lemma flag_one {X : Type} {D : X → Prop} {x : X} (hx : D x) : flag D x = 1 :=
  ite_eq_left hx

lemma flag_zero {X : Type} {D : X → Prop} {x : X} (hx : ¬ D x) : flag D x = 0 :=
  ite_eq_right hx

lemma flag_mask {X : Type} (D : X → Prop) : Mask (flag D) := by
  intro x
  unfold flag
  split <;> norm_num

def fiber (P : Prob (I → V)) (R : (I → V) → Prop) (i : I) (a : V) :=
  P.mass (fun x => x i = a ∧ R x)

def cond (P : Prob (I → V)) (R : (I → V) → Prop) (i : I) (a : V) :=
  fiber P R i a / (P.marg i).w a

lemma fiber_le (P : Prob (I → V)) (R : (I → V) → Prop) (i : I) (a : V) :
    fiber P R i a ≤ (P.marg i).w a := by
  rw [Prob.marg,Prob.map_w]
  exact P.mass_mono fun _ h => h.1

lemma cond_mask (P : Prob (I → V)) (R : (I → V) → Prop) (i : I) : Mask (cond P R i) :=
  fun a => ⟨div_nonneg (P.mass_nonneg _) ((P.marg i).nn a),
    div_le_one_of_le₀ (fiber_le ..) ((P.marg i).nn _)⟩

lemma cond_mul (P : Prob (I → V)) (R : (I → V) → Prop) (i : I) (a : V) :
    (P.marg i).w a * cond P R i a = fiber P R i a := by
  rcases ((P.marg i).nn a).eq_or_lt with ha|ha
  · rw [← ha,zero_mul]
    exact le_antisymm (P.mass_nonneg _) ((fiber_le ..).trans_eq ha.symm)
  exact mul_div_cancel₀ _ ha.ne'

lemma cond_avg (P : Prob (I → V)) (R : (I → V) → Prop) (i : I) (f : V → ℝ) :
    P.avg (fun x => flag R x * f (x i)) = P.avg (fun x => cond P R i (x i) * f (x i)) := by
  rw [← P.avg_map (fun x => x i) (fun a => cond P R i a * f a)]
  change _ = (P.marg i).avg _
  unfold Prob.avg
  simp only [← mul_assoc,cond_mul,fiber,Prob.mass,Prob.avg,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (x i)]
  · by_cases h : R x <;> simp [flag,h]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

lemma cond_eq_zero (P : Prob (I → V)) (R : (I → V) → Prop) (i : I) (a : V)
    (h : ∀ x, R x → x i ≠ a) : cond P R i a = 0 := by
  have he : fiber P R i a = 0 := by
    unfold fiber Prob.mass
    refine Eq.trans ?_ P.avg_zero
    congr 1
    funext x
    split
    next hm => exact (h x hm.2 hm.1).elim
    · rfl
  simp only [cond, he, zero_div]

def box (i j : I) (A B : V → Prop) : (I → V) → Prop := fun x => A (x i) ∧ B (x j)

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma box_swap (i j : I) (A B : V → Prop) : box i j A B = box j i B A := by
  funext x
  exact propext and_comm

lemma box_le (P : Prob (I → V)) (i j : I) (A B : V → Prop) :
    P.mass (box i j A B) ≤ (P.marg i).mass A := by
  rw [Prob.marg]
  unfold Prob.mass
  rw [P.avg_map]
  exact P.mass_mono (B := fun x => A (x i)) (fun _ h => h.1)

lemma mass_del (μ : Prob V) {A : V → Prop} {a : V} (h : A a) :
    μ.mass (fun x => A x ∧ x ≠ a) = μ.mass A - μ.w a := by
  have h₀ : μ.mass (fun x => x = a) = μ.w a := by simp [Prob.mass, Prob.avg]
  rw [← h₀, Prob.mass, Prob.mass, Prob.mass, ← μ.avg_sub]
  congr 1
  funext x
  by_cases he : x = a
  · subst x
    simp [h]
  · simp [he]

lemma box_del (P : Prob (I → V)) (i j : I) (A B : V → Prop) (a : V) :
    P.mass (box i j (fun x => A x ∧ x ≠ a) B) =
    P.mass (box i j A B) - fiber P (box i j A B) i a := by
  unfold fiber Prob.mass
  rw [← P.avg_sub]
  congr 1
  funext x
  by_cases he : x i = a <;> by_cases ha : A (x i) <;> by_cases hb : B (x j) <;> simp_all [box]

lemma concave_ratio {u a d : ℝ} (hu : 0 < u) (ha : a ≤ u)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (u-a)^(1-d) ≤ u^(1-d) * (1-(1-d)*a/u) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hd')
    hd (div_nonneg (sub_nonneg.mpr ha) hu.le) (zero_le_one : (0:ℝ)≤1)
    (sub_add_cancel 1 d)
  rw [Real.one_rpow, mul_one, mul_one,
    Real.div_rpow (sub_nonneg.mpr ha) hu.le, div_le_iff₀ (Real.rpow_pos_of_pos hu _)] at h
  refine h.trans_eq ?_
  field_simp
  ring

lemma delete_estimate (P : Prob (I → V)) (i j : I) (A B : V → Prop)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : P.mass (box i j A B) = c * (P.marg i).mass A ^ (1-d))
    (hu : 0 < (P.marg i).mass A)
    (hmax : ∀ Z, P.mass (box i j Z B) ≤ c * (P.marg i).mass Z ^ (1-d))
    (a : V) (ha : A a) (hp : 0 < (P.marg i).w a) :
    (1-d) * P.mass (box i j A B) / (P.marg i).mass A ≤ cond P (box i j A B) i a := by
  have hr := hmax (fun x => A x ∧ x ≠ a)
  rw [box_del, mass_del _ ha, ← cond_mul] at hr
  have hl : (P.marg i).w a ≤ (P.marg i).mass A :=
    sub_nonneg.mp ((mass_del _ ha).symm ▸ (P.marg i).mass_nonneg _)
  have hf := hr.trans (mul_le_mul_of_nonneg_left (concave_ratio hu hl hd hd') hc)
  rw [← mul_assoc, ← h] at hf
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_sub, mul_one, ← mul_div_assoc] at hf
  have hz : P.mass (box i j A B) * ((1-d)*(P.marg i).w a) / (P.marg i).mass A ≤
      (P.marg i).w a * cond P (box i j A B) i a := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hu]
  linarith [(div_le_iff₀ hu).mp hz]

structure Pick (D : Plan I V) (P : Prob (I → V)) where
  i : I
  j : I
  signed : i ≠ j
  edge : {i,j} ∈ D.E
  A : V → Prop
  B : V → Prop
  c : ℝ
  sharp : 1+D.ρ < c
  positive : 0 < P.mass (box i j A B)
  eq : P.mass (box i j A B) =
    c * ((P.marg i).mass A ^ (1-D.d i) * (P.marg j).mass B ^ (1-D.d j))
  best : ∀ U W : V → Prop, P.mass (box i j U W) ≤
    c * ((P.marg i).mass U ^ (1-D.d i) * (P.marg j).mass W ^ (1-D.d j))

lemma choose_pick (D : Plan I V) (P : Prob (I → V))
    (hn : ¬ ∀ e ∈ D.E, PairPower P e D.d (1+D.ρ)) : Nonempty (Pick D P) := by
  unfold PairPower at hn
  push Not at hn
  obtain ⟨e,he,i,j,hij,heq,A,B,h⟩ := hn
  subst e
  let den (a : (V → Prop) × (V → Prop)) :=
    (P.marg i).mass a.1 ^ (1-D.d i) * (P.marg j).mass a.2 ^ (1-D.d j)
  let m (a : (V → Prop) × (V → Prop)) := P.mass (box i j a.1 a.2)
  let score (a : (V → Prop) × (V → Prop)) := m a / den a
  have hp (a) (ha : 0 < m a) : 0 < den a := by
    have hx := ha.trans_le (box_le P i j a.1 a.2)
    have hy : 0 < (P.marg j).mass a.2 := by
      apply lt_of_lt_of_le _ (box_le P j i a.2 a.1)
      rw [box_swap]
      exact ha
    exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
  have hd (a) : 0 ≤ den a := mul_nonneg
    (Real.rpow_nonneg ((P.marg i).mass_nonneg _) _)
    (Real.rpow_nonneg ((P.marg j).mass_nonneg _) _)
  have hr : 0 < 1+D.ρ := add_pos one_pos D.ok.hr
  have hs : 1+D.ρ < score (A,B) := by
    rw [mul_assoc] at h
    apply (lt_div_iff₀ (hp (A,B) ((mul_nonneg hr.le (hd (A,B))).trans_lt h))).mpr
    exact h
  obtain ⟨a,_,ha⟩ := exists_max_image univ score univ_nonempty
  have gt := hs.trans_le (ha _ (mem_univ _))
  have p0 : 0 < m a := by
    by_contra! hh
    exact (hr.trans gt).not_ge (div_nonpos_of_nonpos_of_nonneg hh (hd a))
  refine ⟨i,j,hij,he,a.1,a.2,score a,gt,p0,(div_mul_cancel₀ (m a) (hp a p0).ne').symm,?_⟩
  intro U W
  rcases (P.mass_nonneg (box i j U W)).eq_or_lt with hu|hu
  · exact hu.symm.le.trans (mul_nonneg (hr.trans gt).le (hd (U,W)))
  exact (div_le_iff₀ (hp (U,W) hu)).mp (ha (U,W) (mem_univ _))

namespace Pick
variable (R : Pick D P)

abbrev e : Link I := (R.i,R.j)
abbrev region := box R.i R.j R.A R.B
abbrev u := (P.marg R.i).mass R.A
abbrev v := (P.marg R.j).mass R.B
abbrev p := P.mass R.region
abbrev left := cond P R.region R.i
abbrev right := cond P R.region R.j

lemma upp : 0 < R.u := R.positive.trans_le (box_le ..)
lemma vpp : 0 < R.v := by
  apply lt_of_lt_of_le _ (box_le P R.j R.i R.B R.A)
  rw [box_swap]
  exact R.positive
lemma cp : 0 < R.c := lt_trans (add_pos one_pos D.ok.hr) R.sharp

lemma left_lower {a : V} (ha : R.A a) (h : 0 < (P.marg R.i).w a) :
    (1-D.d R.i) * R.p / R.u ≤ R.left a := by
  have hd := D.ok.hd.trans_le (D.ok.deficits R.i).1
  refine delete_estimate P R.i R.j R.A R.B
    (c := R.c * R.v^(1-D.d R.j))
    (mul_nonneg R.cp.le (Real.rpow_nonneg R.vpp.le _)) hd.le
    (by linarith [(D.ok.deficits R.i).2,D.ok.hr']) ?_ R.upp ?_ a ha h
  · rw [R.eq]
    unfold v
    ring
  · intro Z
    refine (R.best Z R.B).trans_eq ?_
    unfold v
    ring

lemma right_lower {b : V} (hb : R.B b) (h : 0 < (P.marg R.j).w b) :
    (1-D.d R.j) * R.p / R.v ≤ R.right b := by
  unfold p right region
  rw [box_swap]
  have hd := D.ok.hd.trans_le (D.ok.deficits R.j).1
  refine delete_estimate P R.j R.i R.B R.A
    (c := R.c * R.u^(1-D.d R.i))
    (mul_nonneg R.cp.le (Real.rpow_nonneg R.upp.le _)) hd.le
    (by linarith [(D.ok.deficits R.j).2,D.ok.hr']) ?_ R.vpp ?_ b hb h
  · rw [box_swap, R.eq]
    unfold u
    ring
  · intro Z
    rw [box_swap]
    exact (R.best R.A Z).trans_eq (mul_assoc _ _ _).symm

lemma violation : (1 + D.ρ) * (R.u * R.v) ≤ R.p := by
  have h₀ := D.ok.hd.trans_le (D.ok.deficits R.i).1
  have h₁ := D.ok.hd.trans_le (D.ok.deficits R.j).1
  have hu : R.u ≤ R.u^(1-D.d R.i) := by
    exact (Real.rpow_one R.u).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge R.upp ((P.marg _).mass_le_one _) (by linarith))
  have hv : R.v ≤ R.v^(1-D.d R.j) := by
    exact (Real.rpow_one R.v).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge R.vpp ((P.marg _).mass_le_one _) (by linarith))
  exact (mul_le_mul R.sharp.le (mul_le_mul hu hv R.vpp.le (R.upp.le.trans hu))
    (mul_nonneg R.upp.le R.vpp.le) R.cp.le).trans_eq R.eq.symm

lemma uv_le : R.u * R.v ≤ R.p := by
  exact (le_mul_of_one_le_left (mul_nonneg R.upp.le R.vpp.le)
    (le_add_of_nonneg_right D.ok.hr.le)).trans R.violation

lemma base_box (ν : I → Prob V) :
    (Prob.pi ν).mass R.region = (ν R.i).mass R.A * (ν R.j).mass R.B := by
  let f (i : I) := if i = R.i then flag R.A else flag R.B
  have he := Prob.avg_pi_prod ν {R.i,R.j} f
  rw [prod_pair R.signed] at he
  simp only [f, ite_eq_left rfl, ite_eq_right R.signed.symm] at he
  refine Eq.trans ?_ he
  unfold Prob.mass
  congr 1
  funext x
  rw [prod_pair R.signed]
  by_cases h : R.A (x R.i) <;> by_cases k : R.B (x R.j) <;>
    simp [region,box,flag,k,h,R.signed.symm]

lemma bound_event (ν : I → Prob V) {b : ℝ} (hc : P.dom b (Prob.pi ν))
    (E : (I → V) → Prop) :
    P.mass E ≤ Real.exp b * (Prob.pi ν).mass E := by
  unfold Prob.mass Prob.avg
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc x) (by dsimp only; split <;> norm_num)

lemma box_cap (hc : P.dom D.B (Prob.pi P.marg)) : R.p ≤ Real.exp D.B * (R.u*R.v) :=
  (bound_event _ hc R.region).trans_eq (congrArg _ (R.base_box _))

lemma log_bound (hc : P.dom D.B (Prob.pi P.marg)) :
    D.d R.i * (-Real.log R.u) + D.d R.j * (-Real.log R.v) ≤ D.B := by
  have h := Real.log_le_log R.positive (R.box_cap hc)
  have he : R.p = R.c * (R.u ^ (1-D.d R.i) * R.v ^ (1-D.d R.j)) := R.eq
  have hu := R.upp
  have hv := R.vpp
  have hh := R.cp
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hu hv).ne',Real.log_exp,
    Real.log_mul hu.ne' hv.ne'] at h
  change Real.log R.p ≤ _ at h
  rw [he, Real.log_mul hh.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hu, Real.log_rpow hv] at h
  have hg : 0 ≤ Real.log R.c := Real.log_nonneg
    ((le_add_of_nonneg_right D.ok.hr.le).trans R.sharp.le)
  linarith

lemma log_left : 0 ≤ -Real.log R.u :=
  neg_nonneg.mpr (Real.log_nonpos R.upp.le ((P.marg _).mass_le_one _))

lemma log_right : 0 ≤ -Real.log R.v :=
  neg_nonneg.mpr (Real.log_nonpos R.vpp.le ((P.marg _).mass_le_one _))

lemma u_lower (hc : P.dom D.B (Prob.pi P.marg)) :
    Real.exp (-(D.B / D.d R.i)) ≤ R.u := by
  apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log R.upp)
  apply neg_le.mp
  rw [le_div_iff₀ (D.ok.hd.trans_le (D.ok.deficits R.i).1)]
  linarith [R.log_bound hc, mul_nonneg (D.ok.hd.le.trans (D.ok.deficits R.j).1) R.log_right]

lemma v_lower (hc : P.dom D.B (Prob.pi P.marg)) :
    Real.exp (-(D.B / D.d R.j)) ≤ R.v := by
  apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log R.vpp)
  apply neg_le.mp
  rw [le_div_iff₀ (D.ok.hd.trans_le (D.ok.deficits R.j).1)]
  linarith [R.log_bound hc, mul_nonneg (D.ok.hd.le.trans (D.ok.deficits R.i).1) R.log_left]

lemma p_lower (hc : P.dom D.B (Prob.pi P.marg)) :
    Real.exp (-(D.B / D.δ)) ≤ R.p := by
  apply le_trans _ R.uv_le
  apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log (mul_pos R.upp R.vpp))
  rw [Real.log_mul R.upp.ne' R.vpp.ne']
  apply neg_le.mp
  rw [le_div_iff₀ D.ok.hd]
  linarith [R.log_bound hc, mul_le_mul_of_nonneg_right (D.ok.deficits R.i).1 R.log_left,
    mul_le_mul_of_nonneg_right (D.ok.deficits R.j).1 R.log_right]

end Pick
end R3.Expo

end

/-! Both outcomes of a randomized rectangle query, including the
pointwise comparison on the chosen edge. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V} {P : Prob (I → V)}

def prob (y : Bool) (p : ℝ) : ℝ := if y then p else 1-p
def bit (y : Bool) : ℝ := if y then 1 else 0

lemma prob_sum (p : ℝ) : prob true p + prob false p = 1 := by simp [prob]
lemma prob_yes (p : ℝ) : prob true p = p := rfl
lemma prob_no (p : ℝ) : prob false p = 1-p := rfl
lemma bit_yes : bit true = 1 := rfl
lemma bit_no : bit false = 0 := rfl
lemma bit_nn (y : Bool) : 0 ≤ bit y := by cases y <;> norm_num [bit]
lemma prob_mask {X : Type} (D : Plan I V) {f : X → ℝ} (h : Mask f) (y : Bool) :
    Mask (fun x => prob y (D.k * f x)) := by
  intro x
  have h₁ := mul_nonneg D.kp.le (h x).1
  have h₂ := (mul_le_of_le_one_right D.kp.le (h x).2).trans D.ksmall
  cases y <;> simp only [prob_no, prob_yes] <;> constructor <;> linarith

lemma fail_comp {x k : ℝ} (hx : 0 ≤ x) (hx' : x ≤ k) (hk : k ≤ 1/100) :
    1 ≤ Real.exp ((1+2*k)*x)*(1-x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp ((1+2*k)*x)) (by linarith : 0 ≤ 1-x))
  have h : 0 ≤ k - x - 2*k*x + k := by nlinarith
  nlinarith [mul_nonneg h hx]

lemma fail_cost {x k : ℝ} (hx : 0 ≤ x) (hx' : x ≤ k) (hk : k ≤ 1/100) :
    Real.exp (-(2*x)) ≤ 1-x := by
  have h := fail_comp hx hx' hk
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith)) (by linarith))

lemma fail_joint {d p a b k : ℝ} (_hd : d ≤ k) (hp : p ≤ k)
    (ha : 0 ≤ a) (ha' : a ≤ k) (hb : 0 ≤ b) (hb' : b ≤ k)
    (hk : k ≤ 1/100) :
    (1-d)*(1-p) ≤ Real.exp (-d-p+(1+2*k)*(a+b)) * (1-a)*(1-b) := by
  have h1 : 1-d ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
  have h2 : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h3 := fail_comp ha ha' hk
  have h4 := fail_comp hb hb' hk
  calc
    _ ≤ Real.exp (-d) * Real.exp (-p) :=
      mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (-d)*Real.exp (-p) *
        ((Real.exp ((1+2*k)*a)*(1-a))*(Real.exp ((1+2*k)*b)*(1-b))) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h3 h4)
    _ = _ := by rw [mul_add, sub_eq_add_neg (-d) p]; simp only [Real.exp_add]; ring

lemma success_const {ρ d e : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/100)
    (hd : d ≤ ρ/1000) (he : e ≤ ρ/1000) :
    1 ≤ Real.exp (-(ρ/2)) * ((1-d)*(1-e)*(1+ρ)) := by
  have h1 : 1-ρ/500 ≤ (1-d)*(1-e) := by
    apply le_trans _ (mul_le_mul (show 1-ρ/1000 ≤ 1-d by linarith)
      (show 1-ρ/1000 ≤ 1-e by linarith) (by linarith) (by linarith))
    nlinarith
  have h2 : 1+9/10*ρ ≤ (1-d)*(1-e)*(1+ρ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1+ρ))
    nlinarith
  exact le_trans (by nlinarith : 1 ≤ (-(ρ/2)+1)*(1+9/10*ρ))
    (mul_le_mul (Real.add_one_le_exp _) h2 (by positivity) (Real.exp_pos _).le)

namespace Pick
variable (R : Pick D P)

lemma ep {i : I} : 0 < D.d i := D.ok.hd.trans_le (D.ok.deficits _).1

lemma success {x : I → V} (hx : 0 < P.w x) (he : R.region x) :
    R.p ≤ Real.exp (-(D.ρ/2)) * (R.left (x R.i) * R.right (x R.j)) := by
  have hi := R.left_lower he.1 (hx.trans_le (P.marg_ge _ _))
  have hj := R.right_lower he.2 (hx.trans_le (P.marg_ge _ _))
  have hp : 0 < R.p := R.positive
  have hu := R.upp
  have hv := R.vpp
  have hi' : 0 < 1-D.d R.i := by linarith [(D.ok.deficits R.i).2,D.ok.hr']
  have hj' : 0 < 1-D.d R.j := by linarith [(D.ok.deficits R.j).2,D.ok.hr']
  have hrec := mul_le_mul hi hj (by positivity) ((by positivity : 0 ≤
    (1-D.d R.i)*R.p/R.u).trans hi)
  have hlim : (1+D.ρ)*R.p ≤ R.p*R.p/(R.u*R.v) := by
    rw [le_div_iff₀ (mul_pos hu hv)]
    linarith [mul_le_mul_of_nonneg_left R.violation hp.le]
  have hfact := success_const D.ok.hr D.ok.hr' (D.ok.deficits R.i).2
    (D.ok.deficits R.j).2
  calc
    _ ≤ Real.exp (-(D.ρ/2))*((1-D.d R.i)*(1-D.d R.j)*(1+D.ρ))*R.p :=
      le_mul_of_one_le_left hp.le hfact
    _ = Real.exp (-(D.ρ/2)) * ((1-D.d R.i)*(1-D.d R.j)*((1+D.ρ)*R.p)) := by ring
    _ ≤ Real.exp (-(D.ρ/2))*((1-D.d R.i)*(1-D.d R.j)*(R.p*R.p/(R.u*R.v))) := by
      gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine Eq.trans_le ?_ hrec
      ring

def chance (y : Bool) := prob y (D.k*R.p)
def full (y : Bool) (x : I → V) := prob y (D.k*flag R.region x)
def li (y : Bool) (a : V) := prob y (D.k*R.left a)
def lj (y : Bool) (b : V) := prob y (D.k*R.right b)

lemma full_m (y : Bool) : Mask (R.full y) := prob_mask D (flag_mask R.region) y
lemma li_m (y : Bool) : Mask (R.li y) := prob_mask D (cond_mask P R.region R.i) y
lemma lj_m (y : Bool) : Mask (R.lj y) := prob_mask D (cond_mask P R.region R.j) y

lemma full_dep (y : Bool) : Depends {R.i,R.j} (R.full y) := by
  intro x z h
  unfold full flag region box
  rw [h R.i (by simp),h R.j (by simp)]

def gate (y : Bool) : Gate D := Gate.pair R.edge (R.full_m y) (R.full_dep y)

lemma gate_val (y : Bool) (x : I → V) : (R.gate y).val x = R.full y x := Gate.pair_val ..

lemma yes_small : D.k*R.p ≤ D.k :=
  mul_le_of_le_one_right D.kp.le (P.mass_le_one _)

lemma chance_pos (y : Bool) : 0 < R.chance y := by
  cases y
  · change 0 < 1-D.k*R.p
    linarith [R.yes_small,D.ksmall]
  exact mul_pos D.kp R.positive

lemma expectation (y : Bool) : P.avg (R.gate y).val = R.chance y := by
  have he : (R.gate y).val = R.full y := funext (R.gate_val y)
  rw [he]
  cases y
  · unfold full chance
    simp only [prob_no,Prob.avg_sub,Prob.avg_one,Prob.avg_const_mul]
    rfl
  · exact P.avg_const_mul D.k (flag R.region)

lemma children (y : Bool) : ∃ Q, Child P (R.gate y) (R.chance y) Q :=
  child_exists (R.expectation y) (R.chance_pos y)

lemma li_avg (f : V → ℝ) :
    P.avg (fun x => R.full true x * f (x R.i)) =
      P.avg (fun x => R.li true (x R.i) * f (x R.i)) := by
  simp only [full,li,prob_yes,mul_assoc,Prob.avg_const_mul]
  exact congrArg (D.k * ·) (cond_avg P R.region R.i f)

lemma lj_avg (f : V → ℝ) :
    P.avg (fun x => R.full true x * f (x R.j)) =
      P.avg (fun x => R.lj true (x R.j) * f (x R.j)) := by
  simp only [full,lj,prob_yes,mul_assoc,Prob.avg_const_mul]
  exact congrArg (D.k * ·) (cond_avg P R.region R.j f)

def gain (y : Bool) (x : I → V) :=
  -(D.ρ/2)*bit y - R.full true x - R.chance true +
    (1+2*D.k)*(R.li true (x R.i)+R.lj true (x R.j)) + 2*D.k*bit y

lemma gain_le (y : Bool) (x : I → V) (hx : 0 < P.w x) :
    R.full y x * R.chance y ≤ Real.exp (R.gain y x)*R.li y (x R.i)*R.lj y (x R.j) := by
  have hf : R.full true x ≤ D.k := mul_le_of_le_one_right D.kp.le (flag_mask _ x).2
  have hi : R.li true (x R.i) ≤ D.k :=
    mul_le_of_le_one_right D.kp.le (cond_mask P R.region R.i _).2
  have hj : R.lj true (x R.j) ≤ D.k :=
    mul_le_of_le_one_right D.kp.le (cond_mask P R.region R.j _).2
  have hc : R.chance true ≤ D.k := R.yes_small
  have h1 := (R.li_m true (x R.i)).1
  have h2 := (R.lj_m true (x R.j)).1
  cases y
  · have hh := fail_joint hf hc h1 hi h2 hj D.ksmall
    simpa only [gain,bit_no,mul_zero,zero_sub,add_zero] using! hh
  by_cases he : R.region x
  · have hh : -(D.ρ/2) ≤ R.gain true x := by
      rw [gain,bit_yes,mul_one,mul_one]
      linarith [mul_nonneg (by have := D.kp; positivity : 0 ≤ 1+2*D.k) (add_nonneg h1 h2)]
    calc
      _ = D.k*D.k*R.p := by
        rw [full,prob_yes,flag_one he,chance,prob_yes]
        ring
      _ ≤ D.k*D.k*(Real.exp (-(D.ρ/2))*(R.left (x R.i)*R.right (x R.j))) :=
        mul_le_mul_of_nonneg_left (R.success hx he) (mul_self_nonneg _)
      _ = Real.exp (-(D.ρ/2))*R.li true (x R.i)*R.lj true (x R.j) := by
        rw [li,lj,prob_yes,prob_yes]
        ring
      _ ≤ _ := by gcongr
  · have hz : R.full true x = 0 := by rw [full,prob_yes,flag_zero he,mul_zero]
    rw [hz,zero_mul]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le h1) h2

end Pick
end R3.Expo

end

/-! The cost at a coordinate depends on its own deficit. This is also
true for an ordinary success on a pair missing that coordinate. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V} {P Q : Prob (I → V)}

lemma isolated {v : I} (a : V) {T : (I → V) → Prop} (ν : I → Prob V)
    (hd : Depends (univ.erase v) T) :
    (Prob.pi ν).mass (fun x => x v = a ∧ T x) = (ν v).w a * (Prob.pi ν).mass T := by
  let f := flag (fun x => x v = a ∧ T x)
  let g := flag (fun x => x = a)
  have hs (x y : I → V) : f (splice {v} x y) = g (x v) * flag T y := by
    have h₀ : T (splice {v} x y) = T y :=
      hd _ _ (fun i hi => by simp [splice, (mem_erase.mp hi).1])
    by_cases h : x v = a <;> by_cases k : T y <;>
      simp only [f,g,flag,h₀,show splice {v} x y v = x v by simp [splice]] <;> simp [h,k]
  have hg : (ν v).avg g = (ν v).w a := by simp [g,Prob.avg,flag]
  change (Prob.pi ν).avg f = _ * (Prob.pi ν).avg (flag T)
  rw [← Prob.avg_pi_splice ν {v} f]
  simp only [hs,Prob.avg_const_mul,Prob.avg_mul,Prob.avg_pi_apply ν v g,hg]

lemma at_one (ν : I → Prob V) (v : I) (A : V → Prop) :
    (Prob.pi ν).mass (fun x => A (x v)) = (ν v).mass A :=
  Prob.avg_pi_apply ν v (flag A)

lemma recover_side {x y p b : ℝ} (hx : Real.exp (-b) ≤ x) (hy : 0 ≤ y)
    (hp : x*y ≤ p) : y ≤ Real.exp b * p := by
  have h := (mul_le_mul_of_nonneg_right hx hy).trans hp
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
  exact h

lemma change_price {p x y b : ℝ} (hp : 0 < p)
    (hp' : Real.exp (-b) ≤ p) (hy : 0 ≤ y) (h : p*x ≤ y) :
    x ≤ Real.exp b * y := by
  rw [Real.exp_neg] at hp'
  have he : 1 ≤ p*Real.exp b := by
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp hp'
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  exact h.trans (le_mul_of_one_le_left hy he)

namespace Pick
variable (R : Pick D P)

lemma box_of_other {v : I} (hi : v ≠ R.i) (hj : v ≠ R.j) :
    Depends (univ.erase v) R.region := by
  intro x y h
  unfold region box
  rw [h R.i (by simp [Ne.symm hi]), h R.j (by simp [Ne.symm hj])]

lemma first_prob (a : V) :
    (Prob.pi P.marg).mass (fun x => x R.i = a ∧ R.region x) ≤
      (P.marg R.i).w a * R.v := by
  have hi : Depends (univ.erase R.i) (fun x => R.B (x R.j)) := by
    intro x y h
    dsimp only
    rw [h R.j (by simp [R.signed.symm])]
  exact ((Prob.pi P.marg).mass_mono
    (B := fun x => x R.i = a ∧ R.B (x R.j)) (fun _ h => ⟨h.1,h.2.2⟩)).trans_eq
    ((isolated _ _ hi).trans (congrArg ((P.marg R.i).w a * ·) (at_one _ _ _)))

lemma second_prob (a : V) :
    (Prob.pi P.marg).mass (fun x => x R.j = a ∧ R.region x) ≤
      (P.marg R.j).w a * R.u := by
  have hi : Depends (univ.erase R.j) (fun x => R.A (x R.i)) := by
    intro x y h
    dsimp only
    rw [h R.i (by simp [R.signed])]
  exact ((Prob.pi P.marg).mass_mono
    (B := fun x => x R.j = a ∧ R.A (x R.i)) (fun _ h => ⟨h.1,h.2.1⟩)).trans_eq
    ((isolated _ _ hi).trans (congrArg ((P.marg R.j).w a * ·) (at_one _ _ _)))

lemma base_event_bound (hc : P.dom D.B (Prob.pi P.marg))
    (v : I) (a : V) :
    (Prob.pi P.marg).mass (fun x => x v = a ∧ R.region x) ≤
      (P.marg v).w a * (Real.exp (D.B/D.d v)*R.p) := by
  by_cases hi : v = R.i
  · subst v
    exact (R.first_prob a).trans (mul_le_mul_of_nonneg_left
      (recover_side (R.u_lower hc) R.vpp.le R.uv_le) ((P.marg _).nn _))
  by_cases hj : v = R.j
  · subst v
    exact (R.second_prob a).trans (mul_le_mul_of_nonneg_left
      (recover_side (R.v_lower hc) R.upp.le ((mul_comm _ _).le.trans R.uv_le))
      ((P.marg _).nn _))
  rw [isolated _ _ (R.box_of_other hi hj), R.base_box]
  exact mul_le_mul_of_nonneg_left (R.uv_le.trans (le_mul_of_one_le_left
    R.positive.le (Real.one_le_exp_iff.mpr (div_nonneg D.bp.le
      (D.ok.hd.le.trans (D.ok.deficits _).1))))) ((P.marg _).nn _)

lemma fiber_bound (hc : P.dom D.B (Prob.pi P.marg)) (v : I) (a : V) :
    fiber P R.region v a ≤ Real.exp (D.B+D.B/D.d v) * R.p * (P.marg v).w a := by
  calc
    _ ≤ _ := bound_event _ hc (fun x => x v = a ∧ R.region x)
    _ ≤ Real.exp D.B * ((P.marg v).w a * (Real.exp (D.B/D.d v)*R.p)) :=
      mul_le_mul_of_nonneg_left (R.base_event_bound hc v a) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

lemma success_marg (h : Child P (R.gate true) (R.chance true) Q) (v : I) (a : V) :
    R.p * (Q.marg v).w a = fiber P R.region v a := by
  have he := h.avg (flag (fun x => x v = a))
  have he' : Q.avg (flag (fun x => x v = a)) = (Q.marg v).w a :=
    (Q.map_w (fun x => x v) a).symm
  rw [he'] at he
  apply mul_left_cancel₀ D.kp.ne'
  rw [← mul_assoc]
  change R.chance true * (Q.marg v).w a = _
  rw [he]
  unfold fiber
  change _ = D.k * P.avg (flag (fun x => x v = a ∧ R.region x))
  rw [← P.avg_const_mul]
  congr 1
  funext x
  rw [R.gate_val, full, prob_yes]
  by_cases ha : x v = a <;> by_cases hb : R.region x <;> simp [flag,ha,hb]

lemma loss_marg (hc : P.dom D.B (Prob.pi P.marg)) (y : Bool)
    (h : Child P (R.gate y) (R.chance y) Q) (v : I) :
    (Q.marg v).dom (2*R.chance true+bit y*(D.B+D.B/D.d v)) (P.marg v) := by
  intro a
  cases y
  · rw [bit_no,zero_mul,add_zero]
    exact change_price h.pos (fail_cost (R.chance_pos true).le R.yes_small D.ksmall)
      ((P.marg _).nn _) (h.marg_dom v a)
  · rw [bit_yes,one_mul]
    apply le_trans (b := Real.exp (D.B+D.B/D.d v) * (P.marg v).w a)
    · apply le_of_mul_le_mul_left _ R.positive
      rw [R.success_marg h]
      exact (R.fiber_bound hc v a).trans_eq (by ring)
    · have := R.chance_pos true
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))) ((P.marg v).nn a)

lemma loss_path (hc : P.dom D.B (Prob.pi P.marg)) (y : Bool) :
    Real.exp (-(2*R.chance true + bit y*(D.B/D.δ+Real.log (1/D.k)))) ≤ R.chance y := by
  cases y
  · rw [bit_no, zero_mul, add_zero]
    exact fail_cost (R.chance_pos true).le R.yes_small D.ksmall
  · rw [bit_yes,one_mul]
    have hk := D.kp
    have hh := R.chance_pos true
    calc
      _ ≤ Real.exp (-(D.B/D.δ+Real.log (1/D.k))) := Real.exp_le_exp.mpr
        (neg_le_neg (le_add_of_nonneg_left (by positivity)))
      _ = D.k * Real.exp (-(D.B/D.δ)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _),
          Real.exp_log (by positivity),one_div,inv_inv,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (R.p_lower hc) hk.le

end Pick
end R3.Expo

end

/-! Push forward the lookup tables and reference densities for an
ordinary observation. The two-point calculation is shared by all cuts. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V} {P Q : Prob (I → V)} {s : State I V}

lemma sum_replace {A Z : Type} [Fintype A] [DecidableEq A] (f : A → Z → ℝ) (g : A → Z)
    (a : A) (z : Z) :
    (∑ i, f i (Function.update g a z i)) = ∑ i, f i (g i) + (f a z - f a (g a)) := by
  rw [add_comm,← sub_eq_iff_eq_add,← sum_sub_distrib, sum_eq_single a]
  · simp
  · intro i _ hi
    rw [Function.update_of_ne hi, sub_self]
  · simp

namespace Pick
variable (R : Pick D P)

def rowLike (y : Bool) (i : I) (a : V) :=
  if i = R.i then R.li y a else if i = R.j then R.lj y a else R.chance y

def otherLike (y : Bool) (i : I) (x : I → V) :=
  if i = R.i then R.lj y (x R.j) else if i = R.j then R.li y (x R.i) else R.full y x

def rowRatio (y : Bool) (i : I) (a : V) := R.rowLike y i a / R.chance y
def otherRatio (y : Bool) (i : I) (x : I → V) := R.otherLike y i x / R.chance y

lemma row_nn (y : Bool) (i : I) (a : V) : 0 ≤ R.rowRatio y i a := by
  apply div_nonneg _ (R.chance_pos _).le
  unfold rowLike
  split
  · exact (R.li_m _ _).1
  split
  · exact (R.lj_m _ _).1
  · exact (R.chance_pos _).le

lemma other_nn (y : Bool) (i : I) (x : I → V) : 0 ≤ R.otherRatio y i x := by
  apply div_nonneg _ (R.chance_pos _).le
  unfold otherLike
  split
  · exact (R.lj_m _ _).1
  split
  · exact (R.li_m _ _).1
  · exact (R.full_m _ _).1

lemma row_norm (i : I) (a : V) :
    R.chance true * R.rowRatio true i a + R.chance false * R.rowRatio false i a = 1 := by
  rw [rowRatio, rowRatio,mul_div_cancel₀ _ (R.chance_pos true).ne',
      mul_div_cancel₀ _ (R.chance_pos false).ne']
  unfold rowLike
  split
  · exact prob_sum _
  split <;> exact prob_sum _

lemma other_norm (i : I) (x : I → V) :
    R.chance true * R.otherRatio true i x + R.chance false * R.otherRatio false i x = 1 := by
  rw [otherRatio,otherRatio,mul_div_cancel₀ _ (R.chance_pos true).ne',
      mul_div_cancel₀ _ (R.chance_pos false).ne']
  unfold otherLike
  split
  · exact prob_sum _
  split <;> exact prob_sum _

lemma other_dep (y : Bool) (i : I) : Depends (univ.erase i) (R.otherRatio y i) := by
  intro x z h
  unfold otherRatio otherLike
  by_cases hi : i = R.i
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,h R.j (by simp [R.signed.symm])]
  by_cases hj : i = R.j
  · subst i
    simp [hi,h R.i (by simp [R.signed])]
  have he : ∀ j ∈ ({R.i,R.j} : Finset I), x j = z j := by
    intro j hj'
    exact h j (by simp only [mem_insert,mem_singleton] at hj'; simp; grind)
  simp only [R.full_dep y x z he, ite_eq_right hi, ite_eq_right hj]

lemma row_out (y : Bool) {i : I} (h : i ∉ D.S₀) (a : V) : R.rowRatio y i a = 1 := by
  have hs := (D.ok.scopes _ R.edge).2
  have hi : i ≠ R.i := by rintro rfl; exact h (hs (by simp))
  have hj : i ≠ R.j := by rintro rfl; exact h (hs (by simp))
  simp [rowRatio, rowLike, hi, hj, (R.chance_pos y).ne']

lemma row_prod (y : Bool) (x : I → V) :
    (∏ i, R.rowRatio y i (x i)) =
    (R.li y (x R.i)/R.chance y)*(R.lj y (x R.j)/R.chance y) := by
  have h : (∏ i ∈ ({R.i,R.j} : Finset I), R.rowRatio y i (x i)) =
      ∏ i, R.rowRatio y i (x i) := by
    refine prod_subset (subset_univ _) ?_
    intro i _ hi
    simp at hi
    simp [rowRatio,rowLike,hi.1,hi.2,(R.chance_pos y).ne']
  rw [← h,prod_pair R.signed]
  simp [rowRatio,rowLike,R.signed.symm]

lemma push_full (y : Bool) (x : I → V) (hx : 0 < P.w x) :
    R.full y x / R.chance y ≤
      Real.exp (R.gain y x) * ∏ i, R.rowRatio y i (x i) := by
  rw [R.row_prod]
  have hp := R.chance_pos y
  field_simp
  linarith [R.gain_le y x hx]

lemma push_cut (y : Bool) (x : I → V) (hx : 0 < P.w x) (i : I) :
    R.full y x / R.chance y ≤
      Real.exp (if crosses i R.e then R.gain y x else 0) *
        R.rowRatio y i (x i) * R.otherRatio y i x := by
  have he := R.push_full y x hx
  rw [R.row_prod] at he
  by_cases hi : i = R.i
  · subst i
    simpa [crosses,e,rowRatio,otherRatio,rowLike,otherLike,mul_assoc] using he
  by_cases hj : i = R.j
  · subst i
    simpa [crosses,e,rowRatio,otherRatio,rowLike,otherLike,hi,mul_assoc,mul_comm,mul_left_comm]
      using he
  simp [crosses,rowRatio,otherRatio,rowLike,otherLike,hi,hj,(R.chance_pos y).ne']

def bump (y : Bool) (b : Book V) : Book V where
  n := b.n + bit y
  m := b.m + R.chance true
  full a c := b.full a c + D.k * flag (fun z : V × V => R.A z.1 ∧ R.B z.2) (a,c)
  fst a := b.fst a + R.li true a
  snd c := b.snd c + R.lj true c

lemma bump_drift (y : Bool) (b : Book V) (x : I → V) :
    D.drift (R.bump y b) (x R.i) (x R.j) - D.drift b (x R.i) (x R.j) =
      R.gain y x := by
  have h : D.k * flag (fun z : V × V => R.A z.1 ∧ R.B z.2) (x R.i,x R.j) =
      R.full true x := by
    by_cases hu : R.A (x R.i) <;> by_cases hv : R.B (x R.j) <;>
      simp [flag,full,prob,region,box,hu,hv]
  simp only [Plan.drift,bump,h,gain]
  ring

end Pick

namespace State
variable (s : State I V) (R : Pick D s.P) (y : Bool) (Q : Prob (I → V))

def step : State I V where
  P := Q
  w := s.w*R.chance y
  T := s.T
  book := Function.update s.book R.e (R.bump y (s.book R.e))
  r i a := s.r i a * R.rowRatio y i a
  W v x := s.W v x * R.otherRatio y v x

lemma N_step : (s.step R y Q).N = s.N + bit y := by
  unfold step N
  dsimp only
  rw [sum_replace (fun (_ : Link I) (b : Book V) => b.n),Pick.bump]
  simp

lemma M_step : (s.step R y Q).M = s.M + R.chance true := by
  unfold step M
  dsimp only
  rw [sum_replace (fun (_ : Link I) (b : Book V) => b.m),Pick.bump]
  simp

lemma J_step (x : I → V) : (s.step R y Q).J D x = s.J D x + R.gain y x := by
  unfold step J
  dsimp only
  rw [sum_replace (fun (i : Link I) b => D.drift b (x i.1) (x i.2))]
  exact congrArg (_ + ·) (R.bump_drift y _ x)

lemma Jcut_step (v : I) (x : I → V) :
    (s.step R y Q).Jcut D v x = s.Jcut D v x + if crosses v R.e then R.gain y x else 0 := by
  unfold step Jcut
  dsimp only
  rw [sum_replace (fun i b => if crosses v i then D.drift b (x i.1) (x i.2) else 0)]
  by_cases h : crosses v R.e
  · simp only [ite_eq_left h]
    exact congrArg (_ + ·) (R.bump_drift y _ x)
  · simp only [ite_eq_right h, sub_zero]

end State
variable {s : State I V}

lemma step_eq {R : Pick D P} {y : Bool} (h : Child P (R.gate y) (R.chance y) Q)
    (x : I → V) : Q.w x = P.w x * (R.full y x / R.chance y) := by
  rw [← mul_div_assoc, eq_div_iff h.pos.ne', mul_comm, h.eq, R.gate_val, mul_comm]

lemma advance (R : Pick D s.P) (y : Bool) (h : Child s.P (R.gate y) (R.chance y) Q)
    (hs : Sound D s) (hr : s.Ratios D) (hg : s.Good D) (ht : s.T ≤ D.C₀) :
    Sound D (s.step R y Q) := by
  have hcap := hs.cap hr hg ht
  refine ⟨mul_pos hs.wp h.pos, ?_, fun i a => mul_nonneg (hs.rnn i a) (R.row_nn ..),
    fun i hi x => mul_nonneg (hs.Wnn i hi x) (R.other_nn ..), ?_, ?_, h.tilt hs,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : -(s.step R y Q).wc D =
        -s.wc D + -(2*R.chance true + bit y*(D.B/D.δ+Real.log (1/D.k))) := by
      rw [State.wc,State.N_step,State.M_step]
      change -(s.T + _ + _) = _
      unfold State.wc
      ring
    rw [he,Real.exp_add]
    exact mul_le_mul hs.rate (R.loss_path hcap y) (Real.exp_pos _).le hs.wp.le
  · intro i hi x z hx
    change s.W i x * R.otherRatio y i x = s.W i z * R.otherRatio y i z
    rw [hs.Wdep i hi x z hx, R.other_dep y i x z hx]
  · intro i hi
    funext a
    change s.r i a * R.rowRatio y i a = 1
    rw [hs.off i hi, R.row_out _ hi]
    simp
  · intro e
    by_cases h' : e = R.e
    · subst e
      exact (by simpa only [State.step, Function.update_self, Pick.bump]
        using add_nonneg (hs.nnn R.e) (bit_nn y))
    · simpa only [State.step, Function.update_of_ne h'] using hs.nnn e
  · intro e hn
    have hh : e ≠ R.e := by
      rintro rfl
      exact hn ⟨R.signed,R.edge⟩
    simpa only [State.step, Function.update_of_ne hh] using hs.dormant e hn
  · intro i a
    have hl := R.loss_marg hcap y h i a
    have he : (s.step R y Q).mc D i =
        2*R.chance true+bit y*(D.B+D.B/D.d i) + s.mc D i := by
      rw [State.mc, State.N_step, State.M_step]
      change D.b + s.T + _ + _ = _
      unfold State.mc
      ring
    rw [he,Real.exp_add,mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left (hs.mc i a) (Real.exp_pos _).le)
  · intro x hx
    have hx₀ := (h.support hx).1
    have hpos : 0 ≤ D.P.w x * Real.exp (s.T + s.J D x) * ∏ i, s.r i (x i) :=
      mul_nonneg (mul_nonneg (D.P.nn _) (Real.exp_pos _).le)
        (prod_nonneg fun i _ => hs.rnn i _)
    have hh := mul_le_mul (hs.joint x hx₀) (R.push_full y x hx₀)
      (div_nonneg (R.full_m _ _).1 h.pos.le) hpos
    change Q.w x ≤ _
    rw [step_eq h,State.J_step]
    apply hh.trans_eq
    change _ = D.P.w x * Real.exp (s.T + (s.J D x + R.gain y x)) *
      ∏ i, s.r i (x i) * R.rowRatio y i (x i)
    rw [← add_assoc s.T,Real.exp_add _ (R.gain y x),prod_mul_distrib]
    ring
  · intro v hv x hx
    have hx₀ := (h.support hx).1
    have hg₀ := (D.ok.cuts v hv).2.2 x |>.1
    have hpos := mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (Real.exp_pos (D.c+s.T+s.Jcut D v x)).le hg₀)
      (D.base.nn x)) (hs.rnn v (x v))) (hs.Wnn v hv x)
    have hh := mul_le_mul (hs.cut v hv x hx₀) (R.push_cut y x hx₀ v)
      (div_nonneg (R.full_m _ _).1 h.pos.le) hpos
    change Q.w x ≤ _
    rw [step_eq h,State.Jcut_step]
    apply hh.trans_eq
    change _ = Real.exp (D.c+s.T + (s.Jcut D v x +
      if crosses v R.e then R.gain y x else 0)) * D.H v x * D.base.w x *
      (s.r v (x v) * R.rowRatio y v (x v)) * (s.W v x * R.otherRatio y v x)
    rw [← add_assoc (D.c+s.T),Real.exp_add _ (if crosses v R.e then R.gain y x else 0)]
    ring
  · rw [State.M_step]
    exact add_le_add (hs.mean_bound hr hg ht) R.yes_small

end R3.Expo

end

/-! Finite conditional capitals for the pair experiment.
The five estimates per edge use the same two-point inequality with
different information about the underlying point. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.Expo
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V} {s : State I V} {P : Prob (I → V)}

lemma capital_scalar (z c r : ℝ) {u : ℝ} (hu : 0 ≤ u) (hc : Real.exp c ≤ 1+r) :
    u * Real.exp (z+c-r*u) + (1-u)*Real.exp (z-r*u) ≤ Real.exp z := by
  have he : u*Real.exp c + (1-u) ≤ Real.exp (r*u) := by
    linarith [mul_le_mul_of_nonneg_left hc hu, Real.add_one_le_exp (r*u)]
  calc
    _ = (u*Real.exp c + (1-u)) * Real.exp (z-r*u) := by
      rw [show z+c-r*u = c+(z-r*u) by ring,Real.exp_add]
      ring
    _ ≤ Real.exp (r*u)*Real.exp (z-r*u) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,add_sub_cancel]

namespace Plan
variable (D : Plan I V)
lemma up_bound : Real.exp (D.h*(1-D.k)) ≤ 1+D.h := by
  have hp := D.hp
  have h₀ : 0 < 1+D.h := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [Real.log_inv] at h
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log h₀)
  have he : (1+D.h)⁻¹ ≤ 1-D.h*(1-D.k) := by
    rw [inv_le_iff_one_le_mul₀ h₀, ← D.hh]
    nlinarith [pow_nonneg hp.le 3]
  linarith

lemma dn_bound : Real.exp (-(D.h*(1+D.k))) ≤ 1-D.h := by
  have he := fail_comp D.hp.le le_rfl D.hsmall
  rw [D.hh, mul_comm (1+D.k)] at he
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm]
  exact he

lemma step_up (n m : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    u * D.up (n+bit true) (m+u) + (1-u)*D.up (n+bit false) (m+u) ≤ D.up n m := by
  let z := D.h*((1-D.k)*n-m)
  have h := capital_scalar z _ D.h hu D.up_bound
  unfold up
  rw [bit_yes, bit_no, add_zero,
    show D.h*((1-D.k)*(n+1)-(m+u)) = z+D.h*(1-D.k)-D.h*u by dsimp [z];ring,
    show D.h*((1-D.k)*n-(m+u)) = z-D.h*u by dsimp [z];ring]
  exact h

lemma step_dn (n m : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    u * D.dn (n+bit true) (m+u) + (1-u)*D.dn (n+bit false) (m+u) ≤ D.dn n m := by
  let z := D.h*(m-(1+D.k)*n)
  have h := capital_scalar z _ (-D.h) hu D.dn_bound
  unfold dn
  rw [bit_yes, bit_no, add_zero,
    show D.h*((m+u)-(1+D.k)*(n+1)) = z+ -(D.h*(1+D.k))-(-D.h)*u by dsimp [z];ring,
    show D.h*((m+u)-(1+D.k)*n) = z-(-D.h)*u by dsimp [z];ring]
  exact h

end Plan

namespace Pick
variable (R : Pick D P)

def mix (F : Bool → (I → V) → ℝ) : ℝ :=
  P.avg (fun x => R.full true x * F true x) +
    P.avg (fun x => R.full false x * F false x)

lemma mix_add (F G : Bool → (I → V) → ℝ) :
    R.mix (fun b x => F b x+G b x) = R.mix F + R.mix G := by
  simp only [mix,mul_add,P.avg_add]
  ring

lemma mix_sub (F G : Bool → (I → V) → ℝ) :
    R.mix (fun b x => F b x-G b x) = R.mix F - R.mix G := by
  simp only [mix,mul_sub,P.avg_sub]
  ring

lemma mix_same (F : (I → V) → ℝ) : R.mix (fun _ x => F x) = P.avg F := by
  unfold mix
  rw [← P.avg_add]
  congr 1
  funext x
  rw [← add_mul]
  have h : R.full true x + R.full false x = 1 := prob_sum _
  rw [h,one_mul]

lemma lift_mix {A : Type} (r : (I → V) → A) (u : A → ℝ)
    (h : ∀ f : A → ℝ, P.avg (fun x => R.full true x * f (r x)) =
      P.avg (fun x => u (r x) * f (r x)))
    (g : Bool → A → ℝ) (f : A → ℝ)
    (hg : ∀ a, u a * g true a + (1-u a)*g false a ≤ f a) :
    R.mix (fun b x => g b (r x)) ≤ P.avg (fun x => f (r x)) := by
  have he : P.avg (fun x => R.full false x * g false (r x)) =
      P.avg (fun x => (1-u (r x))*g false (r x)) := by
    have h₀ (x) : R.full false x = 1 - R.full true x := rfl
    simp only [h₀,sub_mul,one_mul,P.avg_sub,h (g false)]
  unfold mix
  rw [h (g true), he, ← P.avg_add]
  exact P.avg_mono fun x => hg (r x)

lemma mixed_pair (b : Book V) :
    R.mix (fun y x => D.fund (R.bump y b) (x R.i) (x R.j)) ≤
      P.avg (fun x => D.fund b (x R.i) (x R.j)) := by
  let u (y : Bool) (_x : I → V) := D.up (b.n+bit y) (b.m+R.chance true)
  let v (y : Bool) (_x : I → V) := D.dn (b.n+bit y) (b.m+R.chance true)
  let w (y : Bool) (x : I → V) :=
    D.up (b.n+bit y) (b.full (x R.i) (x R.j)+R.full true x)
  let l (y : Bool) (x : I → V) := D.dn (b.n+bit y) (b.fst (x R.i)+R.li true (x R.i))
  let r (y : Bool) (x : I → V) := D.dn (b.n+bit y) (b.snd (x R.j)+R.lj true (x R.j))
  have ht (y : Bool) : P.avg (R.full y) = R.chance y := by
    rw [← R.expectation]
    exact congrArg P.avg (funext (R.gate_val y)).symm
  have hu : R.mix u ≤ D.up b.n b.m := by
    simp only [mix,u,P.avg_mul,ht]
    exact D.step_up _ _ (R.chance_pos true).le
  have hv : R.mix v ≤ D.dn b.n b.m := by
    simp only [mix,v,P.avg_mul,ht]
    exact D.step_dn _ _ (R.chance_pos true).le
  have hw : R.mix w ≤ P.avg (fun x => D.up b.n (b.full (x R.i) (x R.j))) := by
    unfold mix
    rw [← P.avg_add]
    exact P.avg_mono fun x => D.step_up b.n _ (R.full_m true x).1
  have hl : R.mix l ≤ P.avg (fun x => D.dn b.n (b.fst (x R.i))) :=
    R.lift_mix (fun x => x R.i) (R.li true) R.li_avg
      (fun y a => D.dn (b.n+bit y) (b.fst a+R.li true a)) (fun a => D.dn b.n (b.fst a))
      (fun a => D.step_dn b.n _ (R.li_m true a).1)
  have hr : R.mix r ≤ P.avg (fun x => D.dn b.n (b.snd (x R.j))) :=
    R.lift_mix (fun x => x R.j) (R.lj true) R.lj_avg
      (fun y a => D.dn (b.n+bit y) (b.snd a+R.lj true a)) (fun a => D.dn b.n (b.snd a))
      (fun a => D.step_dn b.n _ (R.lj_m true a).1)
  change R.mix (fun y x => u y x + v y x + w y x + l y x + r y x) ≤ _
  rw [R.mix_add (fun y x => u y x+v y x+w y x+l y x) r,
      R.mix_add (fun y x => u y x+v y x+w y x) l,
      R.mix_add (fun y x => u y x+v y x) w, R.mix_add u v]
  simp only [Plan.fund,P.avg_add,P.avg_const]
  exact add_le_add (add_le_add (add_le_add (add_le_add hu hv) hw) hl) hr

end Pick
namespace State
variable (s : State I V) (R : Pick D s.P) (Q Q' : Prob (I → V))

lemma F_step (y : Bool) (x : I → V) :
    (s.step R y Q).F D x = s.F D x +
      (D.fund (R.bump y (s.book R.e)) (x R.i) (x R.j) -
       D.fund (s.book R.e) (x R.i) (x R.j)) :=
  sum_replace (fun (i : Link I) b => D.fund b (x i.1) (x i.2))
    s.book R.e (R.bump y (s.book R.e))

lemma F_le (ht : Child s.P (R.gate true) (R.chance true) Q)
    (hf : Child s.P (R.gate false) (R.chance false) Q') :
    R.chance true * Q.avg ((s.step R true Q).F D) +
    R.chance false * Q'.avg ((s.step R false Q').F D) ≤ s.P.avg (s.F D) := by
  let F (y : Bool) (x : I → V) := D.fund (R.bump y (s.book R.e)) (x R.i) (x R.j)
  let g (x : I → V) := D.fund (s.book R.e) (x R.i) (x R.j)
  rw [ht.avg, hf.avg]
  simp only [R.gate_val, F_step]
  change R.mix (fun b x => s.F D x + (F b x - g x)) ≤ _
  rw [R.mix_add (fun _ x => s.F D x) (fun b x => F b x - g x),
    R.mix_sub F (fun _ x => g x), R.mix_same, R.mix_same]
  exact add_le_of_nonpos_right (sub_nonpos.mpr (R.mixed_pair _))

lemma sum_reference {X : Type} [Fintype X] (ν : Prob X) (f g h : X → ℝ)
    {p q : ℝ} (h0 : ∀ a, p*g a+q*h a=1) :
    p * ν.avg (fun a => f a*g a) + q * ν.avg (fun a => f a*h a) = ν.avg f := by
  rw [← ν.avg_const_mul,← ν.avg_const_mul,← ν.avg_add]
  congr 1
  funext x
  calc
    _ = f x * (p*g x+q*h x) := by ring
    _ = _ := by rw [h0,mul_one]

lemma sum_singles :
    R.chance true * (s.step R true Q).singles D +
    R.chance false * (s.step R false Q').singles D = s.singles D := by
  unfold singles
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_reference (D.π i) (s.r i)
    (R.rowRatio true i) (R.rowRatio false i) (R.row_norm i)

lemma sum_cuts :
    R.chance true * (s.step R true Q).complements D +
    R.chance false * (s.step R false Q').complements D = s.complements D := by
  unfold complements
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_reference D.base (s.W i)
    (R.otherRatio true i) (R.otherRatio false i) (R.other_norm i)

lemma avg_capital (ht : Child s.P (R.gate true) (R.chance true) Q)
    (hf : Child s.P (R.gate false) (R.chance false) Q') :
    R.chance true * (s.step R true Q).capital D +
    R.chance false * (s.step R false Q').capital D ≤ s.capital D := by
  have h₀ := s.F_le R Q Q' ht hf
  have h₁ := s.sum_singles R Q Q'
  have h₂ := congrArg (D.pay / D.K * ·) (s.sum_cuts R Q Q')
  have h₃ : (R.chance true+R.chance false)*Real.exp s.T = Real.exp s.T := by
    rw [show R.chance true+R.chance false = 1 from prob_sum _,one_mul]
  unfold capital
  change R.chance true * (Q.avg _ + Real.exp s.T + _ + _) +
    R.chance false * (Q'.avg _ + Real.exp s.T + _ + _) ≤ _
  linarith only [h₀,h₁,h₂,h₃]

end State
end R3.Expo

end

/-! Termination of the pair experiment from Section 5 of the manuscript
submitted by Ryan Alweiss, Hexagon 2612.02598v2. A natural number rank
charges either one remaining point or a fixed unit of expected successes. -/
noncomputable section
open scoped Classical
open Finset
namespace R3

namespace Expo
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {D : Plan I V} {s : State I V}

namespace Plan
variable (D : Plan I V)
def unit := D.k * Real.exp (-(D.B/D.δ))
def fuel (s : State I V) := (D.mMax+D.k-s.M) / D.unit
def rank (s : State I V) := ⌊D.fuel s⌋₊ + s.support.card

lemma unit_pos : 0 < D.unit := mul_pos D.kp (Real.exp_pos _)

end Plan

lemma step_smaller (R : Pick D s.P) (y : Bool) {Q : Prob (I → V)}
    (h : Child s.P (R.gate y) (R.chance y) Q) (hs : Sound D s)
    (hr : s.Ratios D) (hg : s.Good D) (ht : s.T ≤ D.C₀) :
    D.rank (s.step R y Q) < D.rank s := by
  let t := s.step R y Q
  have hq : D.unit ≤ R.chance true :=
    mul_le_mul_of_nonneg_left (R.p_lower (hs.cap hr hg ht)) D.kp.le
  have hcost : D.fuel t + 1 ≤ D.fuel s := by
    unfold Plan.fuel t
    rw [State.M_step, div_add_one D.unit_pos.ne',
      div_le_div_iff_of_pos_right D.unit_pos]
    linarith
  have h₀ : 0 ≤ D.fuel t := div_nonneg
    (sub_nonneg.mpr (advance R y h hs hr hg ht).spent) D.unit_pos.le
  have hlt : ⌊D.fuel t⌋₊ < ⌊D.fuel s⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_succ]
    exact (add_le_add_left (Nat.floor_le h₀) 1).trans hcost
  exact Nat.add_lt_add_of_lt_of_le hlt (card_le_card h.card_le)

lemma solve (D : Plan I V) (s : State I V) (hs : Sound D s) :
    Done D s.P s.w (s.capital D) := by
  generalize h : D.rank s = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have use (t : State I V) (ht : Sound D t) (hlt : D.rank t < D.rank s) :
        Done D t.P t.w (t.capital D) := ih _ (hlt.trans_eq h) t ht rfl
    by_cases hc : s.capital D < D.pay
    · have trim (r : Repair D s) : Done D s.P s.w (s.capital D) := by
        obtain ⟨Q,hq⟩ := child_exists rfl (r.price hs hc)
        have hlt : D.rank (r.take Q (s.P.avg r.gate.val)) < D.rank s :=
          Nat.add_lt_add_left (r.shorter hq) _
        exact Done.trim hq (use _ (r.valid hs hq) hlt) (r.cost hs hq rfl)
      by_cases hg : s.Good D
      · by_cases hr : s.Ratios D
        · have ht := hs.trim_ok hc
          by_cases hpow : ∀ e ∈ D.E, PairPower s.P e D.d (1+D.ρ)
          · exact Done.accept (hs.leaf hr hg ht (hs.small hc) hpow) hs.capital_nn
          obtain ⟨R⟩ := choose_pick D s.P hpow
          obtain ⟨Q,hQ⟩ := R.children true
          obtain ⟨Q',hQ'⟩ := R.children false
          have hm (x : I → V) : (R.gate true).val x + (R.gate false).val x = 1 := by
            rw [R.gate_val,R.gate_val]
            exact prob_sum _
          exact Done.split hQ hQ' hm (prob_sum _)
            (use _ (advance R true hQ hs hr hg ht) (step_smaller R true hQ hs hr hg ht))
            (use _ (advance R false hQ' hs hr hg ht) (step_smaller R false hQ' hs hr hg ht))
            (s.avg_capital R Q Q' hQ hQ')
        · exact (fix_ratio hs hr).elim trim
      · exact (fix_book hs hg).elim trim
    · exact Done.reject (not_lt.mp hc)

def emptyBook (V : Type) : Book V :=
  ⟨0,0,fun _ _ => 0,fun _ => 0,fun _ => 0⟩

lemma empty_fund (D : Plan I V) (x y : V) : D.fund (emptyBook V) x y = 5 := by
  norm_num [Plan.fund,Plan.up,Plan.dn,emptyBook]

lemma empty_drift (D : Plan I V) (x y : V) : D.drift (emptyBook V) x y = 0 := by
  simp [Plan.drift,emptyBook]

def root (D : Plan I V) : State I V where
  P := D.P
  w := 1
  T := 0
  book _ := emptyBook V
  r _ _ := 1
  W := D.W

lemma start_marg (D : Plan I V) (i : I) : (D.P.marg i).dom D.b (D.π i) := by
  intro a
  have h := Pick.bound_event D.π D.ok.cap (fun x => x i = a)
  rw [at_one D.π i (fun x => x = a)] at h
  rw [Prob.marg,Prob.map_w]
  exact h.trans_eq (by simp [Prob.mass,Prob.avg])

lemma start_good (D : Plan I V) : Sound D (root D) := by
  have hn : (root D).N = 0 := by simp [root,State.N,emptyBook]
  have hm : (root D).M = 0 := by simp [root,State.M,emptyBook]
  have ht : (root D).T = 0 := rfl
  refine ⟨one_pos, ?_, fun _ _ => zero_le_one, fun i hi x => (D.ok.cuts i hi).2.2 x |>.2.1,
    fun i hi => (D.ok.cuts i hi).1, fun _ _ => rfl, D.ok.tilt, fun _ => le_rfl, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [State.wc, hn, hm, ht]
    simp [root]
  · intro e _ a b
    change D.fund (emptyBook V) a b ≤ D.pay
    rw [empty_fund,D.pay_eq, le_div_iff₀ D.ok.hs]
    nlinarith [D.ok.ht,D.ok.hs']
  · intro i
    rw [State.mc,hn,hm,ht]
    simpa only [mul_zero, zero_mul, add_zero] using! start_marg D i
  · intro x _
    simp [root,State.J,empty_drift]
  · intro v hv x _
    simpa [root, State.Jcut,empty_drift] using (D.ok.cuts v hv).2.2 x |>.2.2
  · rw [hm]
    exact (add_pos D.mMax_pos D.kp).le

lemma start_cost (D : Plan I V) :
    (root D).capital D ≤ D.pay * (D.τ+8*(D.S.card:ℝ)/D.K) := by
  have hF : (root D).P.avg ((root D).F D) = (Fintype.card (Link I) : ℝ) * 5 := by
    delta State.F
    simp only [root,empty_fund,sum_const,card_univ,nsmul_eq_mul,Prob.avg_const]
  have hS : (root D).singles D = Fintype.card I := by
    simp [State.singles,root,Prob.avg_one]
  have hC : (root D).complements D ≤ 8*(D.S.card:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ D.S, (8:ℝ) := sum_le_sum fun i hi => (D.ok.cuts i hi).2.1
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  unfold State.capital
  rw [hF,hS,show (root D).T = 0 from rfl,Real.exp_zero,mul_add]
  apply add_le_add
  · linarith [D.size_links,D.pay_split,D.ok.size]
  · refine (mul_le_mul_of_nonneg_left hC (div_nonneg D.pp.le
      (zero_le_one.trans D.ok.hk))).trans_eq ?_
    ring

lemma finish (D : Plan I V) :
    ∃ B, ExpOutput D.π D.P D.E D.S₀ D.S D.H D.d D.t D.b D.c D.ρ D.τ D.δ D.K B := by
  obtain ⟨A,hA,hc⟩ := solve D _ (start_good D)
  refine ⟨A.paths,hA.output rfl rfl ?_⟩
  have h := (mul_le_mul_iff_right₀ D.pp).mp (hc.trans (start_cost D))
  linarith

end Expo

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem pair_experiment {π : I → Prob V} {P : Prob (I → V)} {E : Finset (Finset I)}
    {S₀ S : Finset I} {H W : I → (I → V) → ℝ} {d : I → ℝ} {t b c ρ τ δ K : ℝ}
    (h : ExpInput π P E S₀ S H W d t b c ρ τ δ K) :
    ∃ B : PathBundle I V, ExpOutput π P E S₀ S H d t b c ρ τ δ K B := by
  exact Expo.finish ⟨π,P,E,S₀,S,H,W,d,t,b,c,ρ,τ,δ,K,h⟩

end R3

end
