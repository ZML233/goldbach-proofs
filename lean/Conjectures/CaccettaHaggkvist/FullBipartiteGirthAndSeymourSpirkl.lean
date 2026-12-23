import Conjectures.CaccettaHaggkvist.BipartiteProjectionThinLayersAndGirthTen

/- SPDX-License-Identifier: Apache-2.0

The full weighted bipartite girth bound, and the two degree consequences.

Based on Jiangdong Ai, Gregory Gutin, Yiming Hao and Xiangzhou Liu,
arXiv:2612.37087, Sections 6 and 7. We use the three previous modules
of this project for the small cases, projection and thin-layer rigidity.

The induction works with out-mass at least one throughout. To replace
the area argument we enlarge a pair of finite sets one vertex at a time.
The remaining rectangle pays for the remaining two tails (choose_pair).
For the reversed radii the first layer alone bounds the total deficit.
The same recursion handles both parities of the distance. Finite scalar
checks use termwise rounding to millionths, large parameters a pair
of direct polynomial bounds, without derivatives.
-/

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

lemma walk_color {A : V → V → Prop} {c : V → Bool} (bip : ∀ x y, A x y → c x ≠ c y)
    {x y : V} {i : ℕ} (w : Walk A i x y) :
    c y = c x ↔ i % 2 = 0 := by
  obtain ⟨f,rfl,rfl,w⟩ := w
  induction i with
  | zero => simp
  | succ i ih =>
    have e := bip _ _ (w i (by omega))
    have p := ih (fun j hj => w j (by omega))
    by_cases h : c (f i) = c (f 0)
    · have := p.mp h
      have : c (f (i+1)) ≠ c (f 0) := fun t => e (h.trans t.symm)
      exact iff_of_false this (by omega)
    · have u : i % 2 ≠ 0 := mt p.mpr h
      apply iff_of_true _ (by omega)
      cases h1 : c (f (i+1)) <;> cases h2 : c (f 0) <;> cases h3 : c (f i) <;> simp_all

lemma circuit_walk {A : V → V → Prop} {k : ℕ} (pos : 0 < k) (hc : Circuit A k) :
    ∃ v, Walk A k v v := by
  obtain ⟨f,_,step⟩ := hc
  let v := fun i : ℕ => f ⟨i % k,Nat.mod_lt _ pos⟩
  refine ⟨v 0,v,rfl,by simp [v],?_⟩
  intro j hj
  simpa [v,Nat.mod_eq_of_lt hj] using step ⟨j,hj⟩

structure Graph (V : Type) [Fintype V] where
  m : ℕ
  A : V → V → Prop
  c : V → Bool
  μ : V → ℝ
  large : m = 4 ∨ 6 ≤ m
  bip : ∀ x y, A x y → c x ≠ c y
  free : Free A (2*m)
  pos : ∀ v, 0 < μ v
  out : ∀ v, 1 ≤ ∑ u ∈ univ.filter (A v), μ u
  total : (∑ v, μ v) < 2 * (m : ℝ)
  tight : ∀ F : Finset V, F.Nonempty → F ≠ univ →
    ∀ ν : V → ℝ, (∀ v ∈ F, 0 < ν v) → (∀ v ∈ F, 1 ≤ ∑ u ∈ univ.filter (A v) ∩ F, ν u) →
    2 * (m : ℝ) ≤ ∑ v ∈ F, ν v

namespace Graph
variable (D : Graph V)
def M := T D.m
def r := D.m / 2
def h := (D.m + 1) / 2
def part (b : Bool) := univ.filter (fun x => D.c x = b)
def N (v : V) := univ.filter (D.A v)
def w (F : Finset V) := ∑ v ∈ F, D.μ v
def avg (F : Finset V) (g : V → ℝ) := ∑ v ∈ F, D.μ v * g v
def a (b : Bool) := D.w (D.part b)
def s (b : Bool) := (D.a b - D.a (!b))/2
def B (x : V) (i : ℕ) := univ.filter (fun y => y ≠ x ∧ ∃ n, 1 ≤ n ∧ n ≤ i ∧ Walk D.A n x y)
def L (x : V) (i : ℕ) := D.B x i \ D.B x (i-1)
def Cset (x : V) (i : ℕ) := (D.B x (2*i-1)).filter (fun y => D.c y ≠ D.c x)
def Yset (x : V) (i : ℕ) := (D.B x (2*i)).filter (fun y => D.c y = D.c x)
def C (x : V) (i : ℕ) := D.w (D.Cset x i)
def Y (x : V) (i : ℕ) := D.w (D.Yset x i)

lemma m4 : 4 ≤ D.m := by have := D.large; omega
lemma mid : D.r+D.h = D.m ∧ 2 ≤ D.r ∧ D.r ≤ D.h ∧ D.h ≤ D.r+1 := by
  unfold r h; have := D.m4; omega
lemma irr (v : V) : ¬D.A v v := fun h => D.bip _ _ h rfl
lemma cyc : ∀ k, 2 ≤ k → k < 2*D.m → ¬Circuit D.A k := by
  intro k hk lt hc
  obtain ⟨v,w⟩ := circuit_walk (by omega) hc
  exact D.free v k (by omega) lt w

variable {D} {x y : V} {b : Bool} {F H : Finset V}
@[simp] lemma part_iff : x ∈ D.part b ↔ D.c x = b := by simp [part]
@[simp] lemma out_iff : y ∈ D.N x ↔ D.A x y := by simp [N]
lemma other (ne : D.c y ≠ b) : D.c y = !b := by cases b <;> cases e : D.c y <;> simp_all
lemma step (h : D.A x y) : D.c y = !(D.c x) := other (D.bip x y h).symm
lemma wle (h : F ⊆ H) : D.w F ≤ D.w H :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => (D.pos x).le
lemma wnn (D : Graph V) (F : Finset V) : 0 ≤ D.w F := sum_nonneg fun x _ => (D.pos x).le
lemma wsub (D : Graph V) (h : F ⊆ H) : D.w (H \ F) = D.w H - D.w F := sum_sdiff_eq_sub h
lemma wjoin (D : Graph V) (h : Disjoint F H) : D.w (F ∪ H) = D.w F + D.w H := sum_union h
@[simp] lemma wempty (D : Graph V) : D.w ∅ = 0 := sum_empty
lemma wne (h : 0 < D.w F) : F.Nonempty := by by_contra! e; simp [e] at h
lemma out_ne (D : Graph V) (x : V) : (D.N x).Nonempty := wne (zero_lt_one.trans_le (D.out x))
lemma out_part (D : Graph V) (x : V) : D.N x ⊆ D.part (!(D.c x)) :=
  fun _ h => part_iff.mpr (step (out_iff.mp h))
lemma part_ne (D : Graph V) (b : Bool) : (D.part b).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty V›
  by_cases h : D.c x = b
  · exact ⟨x,part_iff.mpr h⟩
  · obtain ⟨y,hy⟩ := D.out_ne x
    exact ⟨y,part_iff.mpr (by simp [step (out_iff.mp hy), other h])⟩
lemma proj (D : Graph V) (F : Finset V) (b : Bool) {σ : ℝ} (sp : 0 < σ)
    (ne : (F ∩ D.part b).Nonempty)
    (go : ∀ x ∈ F ∩ D.part b, ∃ y ∈ F, D.A x y ∧ σ ≤ D.w (D.N y ∩ F)) :
    D.M * σ ≤ D.w (F ∩ D.part b) :=
  Conjectures.CaccettaHaggkvist.BipartiteProjectionThinLayersAndGirthTen.2.1
    V D.A D.c D.μ F b σ D.m D.irr D.bip D.pos sp D.m4 D.cyc ne go
lemma mass_part (D : Graph V) (b : Bool) : D.M ≤ D.a b := by
  have g := D.proj univ b zero_lt_one (by simpa using D.part_ne b) (by
    intro x _
    obtain ⟨y,hy⟩ := D.out_ne x
    exact ⟨y,mem_univ _,out_iff.mp hy,by simpa [w,N] using D.out y⟩)
  simpa [a] using g

end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma memB : y ∈ D.B x i ↔ y ≠ x ∧ ∃ k, 1 ≤ k ∧ k ≤ i ∧ Walk D.A k x y := by simp [B]
lemma monB (D : Graph V) (x : V) (e : i ≤ j) : D.B x i ⊆ D.B x j := by
  intro y hy
  obtain ⟨n,k,p,l,w⟩ := memB.mp hy
  exact memB.mpr ⟨n,k,p,l.trans e,w⟩
lemma enter (lt : i < 2*D.m) (p : 0 < i) (w : Walk D.A i x y) : y ∈ D.B x i := by
  refine memB.mpr ⟨?_,i,p,le_rfl,w⟩
  rintro rfl
  exact D.free _ _ p lt w
lemma push (h : y ∈ D.B x i) (e : D.A y z) (lt : i+1 < 2*D.m) : z ∈ D.B x (i+1) := by
  obtain ⟨_,j,p,l,w⟩ := memB.mp h
  exact D.monB x (Nat.succ_le_succ l) (enter (by omega) (by omega) (w.comp (edge e)))
lemma prepend (h : y ∈ D.B x i) (e : D.A z x) (lt : i+1 < 2*D.m) : y ∈ D.B z (i+1) := by
  obtain ⟨_,j,p,l,w⟩ := memB.mp h
  exact D.monB z (show 1+j ≤ i+1 by omega) (enter (by omega) (by omega) ((edge e).comp w))
lemma not_back (a : y ∈ D.B x i) (lt : i+j < 2*D.m) : x ∉ D.B y j := by
  intro b
  obtain ⟨_,k,p,l,w⟩ := memB.mp a
  obtain ⟨_,k',p',l',w'⟩ := memB.mp b
  exact D.free _ _ (by omega) (by omega) (w.comp w')
lemma layer (h : y ∈ D.L x i) : Walk D.A i x y := by
  obtain ⟨h,n⟩ := mem_sdiff.mp h
  obtain ⟨d,k,p,l,w⟩ := memB.mp h
  by_cases hk : k = i
  · exact hk ▸ w
  exact (n (memB.mpr ⟨d,k,p,by omega,w⟩)).elim
lemma memC : y ∈ D.Cset x i ↔ y ∈ D.B x (2*i-1) ∧ D.c y ≠ D.c x := mem_filter
lemma memY : y ∈ D.Yset x i ↔ y ∈ D.B x (2*i) ∧ D.c y = D.c x := mem_filter
lemma monC (D : Graph V) (x : V) (e : i ≤ j) : D.Cset x i ⊆ D.Cset x j :=
  fun _ a => memC.mpr ⟨D.monB x (by omega) (memC.mp a).1,(memC.mp a).2⟩
lemma monY (D : Graph V) (x : V) (e : i ≤ j) : D.Yset x i ⊆ D.Yset x j :=
  fun _ a => memY.mpr ⟨D.monB x (by omega) (memY.mp a).1,(memY.mp a).2⟩
lemma Cmono (D : Graph V) (x : V) : Monotone (D.C x) := fun _ _ h => wle (D.monC x h)
lemma Ymono (D : Graph V) (x : V) : Monotone (D.Y x) := fun _ _ h => wle (D.monY x h)
lemma Ccap (D : Graph V) (x : V) (i : ℕ) : D.C x i ≤ D.a (!(D.c x)) :=
  wle (fun _ h => part_iff.mpr (other (memC.mp h).2))
lemma Ycap (D : Graph V) (x : V) (i : ℕ) : D.Y x i ≤ D.a (D.c x) :=
  wle (fun _ h => part_iff.mpr (memY.mp h).2)
lemma Cfirst (D : Graph V) (x : V) : D.N x ⊆ D.Cset x 1 := by
  intro y h
  have e := out_iff.mp h
  exact memC.mpr ⟨enter (by have := D.m4;omega) (by decide) (edge e),(D.bip _ _ e).symm⟩
lemma C1 (D : Graph V) (x : V) : 1 ≤ D.C x 1 := (D.out x).trans (wle (D.Cfirst x))
lemma CY (h : y ∈ D.Cset x i) (e : D.A y z) (lt : i < D.m) : z ∈ D.Yset x i := by
  obtain ⟨b,f⟩ := memC.mp h
  have zc : D.c z = D.c x := by simp [step e,other f]
  have p := memB.mp b
  obtain ⟨_,k,j,l,_⟩ := p
  exact memY.mpr ⟨D.monB x (by omega) (push b e (by omega)),zc⟩
lemma YC (h : y ∈ D.Yset x i) (e : D.A y z) (lt : i < D.m) : z ∈ D.Cset x (i+1) := by
  obtain ⟨b,f⟩ := memY.mp h
  exact memC.mpr ⟨D.monB x (by omega) (push b e (by omega)),by simp [step e,f]⟩
lemma Y1 (D : Graph V) (x : V) : 1 ≤ D.Y x 1 := by
  obtain ⟨y,h⟩ := D.out_ne x
  exact (D.out y).trans (wle (fun _ k => CY (D.Cfirst x h) (out_iff.mp k) (by have := D.m4;omega)))
lemma prev (h : y ∈ D.Yset x i) (e : D.A z x) (lt : i < D.m) : y ∈ D.Cset z (i+1) := by
  obtain ⟨b,f⟩ := memY.mp h
  exact memC.mpr ⟨D.monB z (by omega) (prepend b e (by omega)),by simp [f,step e]⟩
lemma incoming (e : D.A z x) (p : 1 ≤ i) (lt : i ≤ D.m) : D.Y x (i-1) ≤ D.C z i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact wle (fun _ h => prev h e (by omega))
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma odd_diff (D : Graph V) (x : V) {i : ℕ} (hi : 1 ≤ i) :
    D.Cset x i \ D.Cset x (i-1) = D.L x (2*i-1) := by
  ext y
  simp only [L,mem_sdiff,memC]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,fun h => c ⟨?_,b⟩⟩
    obtain ⟨e,k,p,l,w⟩ := memB.mp h
    have f := mt (walk_color D.bip w).mpr b
    exact memB.mpr ⟨e,k,p,by omega,w⟩
  · rintro ⟨a,c⟩
    have h := layer (D := D) (x := x) (y := y) (i := 2*i-1) (mem_sdiff.mpr ⟨a,c⟩)
    exact ⟨⟨a,mt (walk_color D.bip h).mp (by omega)⟩,fun g => c (D.monB x (by omega) g.1)⟩

lemma even_diff (D : Graph V) (x : V) {i : ℕ} (hi : 1 ≤ i) :
    D.Yset x i \ D.Yset x (i-1) = D.L x (2*i) := by
  ext y
  simp only [L,mem_sdiff,memY]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,fun h => c ⟨?_,b⟩⟩
    obtain ⟨e,k,p,l,w⟩ := memB.mp h
    have f := (walk_color D.bip w).mp b
    exact memB.mpr ⟨e,k,p,by omega,w⟩
  · rintro ⟨a,c⟩
    have h := layer (D := D) (x := x) (y := y) (i := 2*i) (mem_sdiff.mpr ⟨a,c⟩)
    exact ⟨⟨a,(walk_color D.bip h).mpr (by omega)⟩,fun g => c (D.monB x (by omega) g.1)⟩

lemma Cdiff (D : Graph V) (x : V) (hi : 1 ≤ i) :
    D.w (D.L x (2*i-1)) = D.C x i - D.C x (i-1) := by
  rw [← D.odd_diff x hi,D.wsub (D.monC _ (Nat.sub_le ..))]
  rfl
lemma Ydiff (D : Graph V) (x : V) (hi : 1 ≤ i) :
    D.w (D.L x (2*i)) = D.Y x i - D.Y x (i-1) := by
  rw [← D.even_diff x hi,D.wsub (D.monY _ (Nat.sub_le ..))]
  rfl

lemma thinC (D : Graph V) (x : V) (hi : 2 ≤ i) (im : i ≤ D.m)
    (h : D.C x i - D.C x (i-1) < 1) :
    D.M ≤ D.Y x (i-1) ∧
      (2*(D.m:ℝ) - D.Y x (i-1)) * (1 - (D.C x i - D.C x (i-1))) ≤ D.C x (i-1) := by
  have t : D.w (D.L x (2*i-1)) < 1 := by rwa [D.Cdiff x (by omega)]
  have k := Conjectures.CaccettaHaggkvist.BipartiteProjectionThinLayersAndGirthTen.2.2
    V D.A D.c D.μ D.m D.irr D.bip D.pos D.out D.m4 D.cyc D.tight
  obtain ⟨g,u⟩ := k.1 x i hi im t
  change 2*(D.m:ℝ) ≤ D.Y x (i-1) + D.C x (i-1) / (1-D.w (D.L x (2*i-1))) at u
  rw [D.Cdiff x (by omega)] at u
  exact ⟨g,(le_div_iff₀ (by linarith)).mp (by linarith only [u])⟩

lemma thinY (D : Graph V) (x : V) (hi : 2 ≤ i) (im : i < D.m)
    (h : D.Y x i - D.Y x (i-1) < 1) :
    D.M ≤ D.C x i ∧
      (2*(D.m:ℝ) - D.C x i) * (1 - (D.Y x i - D.Y x (i-1))) ≤ D.Y x (i-1) := by
  have t : D.w (D.L x (2*i)) < 1 := by rwa [D.Ydiff x (by omega)]
  have k := Conjectures.CaccettaHaggkvist.BipartiteProjectionThinLayersAndGirthTen.2.2
    V D.A D.c D.μ D.m D.irr D.bip D.pos D.out D.m4 D.cyc D.tight
  obtain ⟨g,u⟩ := k.2 x i hi (by omega) t
  change 2*(D.m:ℝ) ≤ D.C x i + D.Y x (i-1) / (1-D.w (D.L x (2*i))) at u
  rw [D.Ydiff x (by omega)] at u
  exact ⟨g,(le_div_iff₀ (by linarith)).mp (by linarith only [u])⟩

lemma grow {g : ℕ → ℝ} (le : i ≤ j)
    (fg : ∀ t, i < t → t ≤ j → 1 ≤ g t - g (t-1)) :
    g i + (j:ℝ) - i ≤ g j := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    have s := fg (j+1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at *
    linarith [ih (fun t h l => fg t h (by omega))]

lemma riseY (h : D.C x q < D.M) (p : 1 ≤ i) (ij : i ≤ j) (jq : j ≤ q) (l : q < D.m) :
    D.Y x i + (j:ℝ) - i ≤ D.Y x j := by
  apply grow ij
  intro t it tj
  by_contra! bad
  exact h.not_ge ((D.thinY x (by omega) (by omega) bad).1.trans (D.Cmono x (by omega)))
lemma riseC (h : D.Y x q < D.M) (p : 1 ≤ i) (ij : i ≤ j) (jq : j ≤ q+1) (l : q < D.m) :
    D.C x i + (j:ℝ) - i ≤ D.C x j := by
  apply grow ij
  intro t it tj
  by_contra! bad
  exact h.not_ge ((D.thinC x (by omega) (by omega) bad).1.trans (D.Ymono x (by omega)))
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

variable {f g : V → ℝ}

lemma av_le (D : Graph V) (e : ∀ x ∈ F, f x ≤ g x) : D.avg F f ≤ D.avg F g :=
  sum_le_sum fun x h => mul_le_mul_of_nonneg_left (e x h) (D.pos x).le
lemma av_eq (D : Graph V) (e : ∀ x ∈ F, f x = g x) : D.avg F f = D.avg F g :=
  sum_congr rfl fun x h => congrArg (D.μ x * ·) (e x h)
lemma av_up (D : Graph V) (s : F ⊆ H) (h : ∀ x, 0 ≤ f x) : D.avg F f ≤ D.avg H f :=
  sum_le_sum_of_subset_of_nonneg s fun x _ _ => mul_nonneg (D.pos x).le (h x)
lemma av_nn (D : Graph V) (F : Finset V) (h : ∀ x, 0 ≤ f x) : 0 ≤ D.avg F f :=
  sum_nonneg fun x _ => mul_nonneg (D.pos x).le (h x)
lemma plus (D : Graph V) (F : Finset V) (f g : V → ℝ) :
    D.avg F (fun x => f x + g x) = D.avg F f + D.avg F g := by
  simp [avg,mul_add,sum_add_distrib]
lemma minus (D : Graph V) (F : Finset V) (f g : V → ℝ) :
    D.avg F (fun x => f x - g x) = D.avg F f - D.avg F g := by
  simp [avg,mul_sub,sum_sub_distrib]
lemma times (D : Graph V) (F : Finset V) (k : ℝ) (f : V → ℝ) :
    D.avg F (fun x => k * f x) = k * D.avg F f := by
  simp only [avg,mul_sum,mul_left_comm k]
lemma fixed (D : Graph V) (F : Finset V) (k : ℝ) :
    D.avg F (fun _ => k) = D.w F * k := by simp only [avg,w,sum_mul]
lemma av_union (D : Graph V) (f : V → ℝ) (d : Disjoint F H) :
    D.avg (F ∪ H) f = D.avg F f + D.avg H f := sum_union d
lemma av_split (D : Graph V) (f : V → ℝ) (s : F ⊆ H) :
    D.avg F f + D.avg (H \ F) f = D.avg H f := by
  rw [← D.av_union f (disjoint_sdiff_self_right),union_sdiff_of_subset s]
lemma av_where (D : Graph V) (F : Finset V) (p : V → Prop) [DecidablePred p] (f : V → ℝ) :
    D.avg F (fun x => if p x then f x else 0) = D.avg (F.filter p) f := by
  simp only [avg,sum_filter,mul_ite,mul_zero]
lemma av_const_where (D : Graph V) (F : Finset V) (p : V → Prop) [DecidablePred p] (k : ℝ) :
    D.avg F (fun x => if p x then k else 0) = D.w (F.filter p) * k := by
  rw [D.av_where F p (fun _ => k), D.fixed]
lemma parts (D : Graph V) (b : Bool) : D.part b ∪ D.part (!b) = univ := by
  ext x
  simp only [mem_union,part_iff,mem_univ,iff_true]
  exact or_iff_not_imp_left.mpr other
lemma apart (D : Graph V) (b : Bool) : Disjoint (D.part b) (D.part (!b)) := by
  exact disjoint_left.mpr fun x h k => by simpa [part_iff.mp h] using part_iff.mp k
lemma totals (D : Graph V) (b : Bool) : D.a b + D.a (!b) = D.w univ := by
  rw [← D.parts b,D.wjoin (D.apart b)]
  rfl
lemma total_lt (D : Graph V) (b : Bool) : D.a b + D.a (!b) < 2*(D.m:ℝ) :=
  (D.totals b).trans_lt D.total
lemma a_lt (D : Graph V) (b : Bool) : D.a b < D.m + D.s b := by
  unfold s
  linarith [D.total_lt b]
lemma sflip (D : Graph V) (b : Bool) : D.s (!b) = -D.s b := by simp [s];ring
lemma slt (D : Graph V) (b : Bool) : D.s b < D.m - D.M := by
  unfold s
  linarith [D.total_lt b,D.mass_part (!b)]
lemma av_parts (D : Graph V) (b : Bool) (f : V → ℝ) :
    D.avg (D.part b) f + D.avg (D.part (!b)) f = D.avg univ f := by
  rw [← D.av_union _ (D.apart b),D.parts]
def hit (D : Graph V) (x : V) (i : ℕ) (F : Finset V) := D.w (D.B x i ∩ F)

lemma pair_count (D : Graph V) (F H : Finset V) (lt : i+j < 2*D.m) :
    D.avg F (fun x => D.hit x i H) + D.avg H (fun y => D.hit y j F) ≤ D.w F * D.w H := by
  have row (x : V) (k : ℕ) (G : Finset V) :
      D.μ x * D.hit x k G = ∑ y ∈ G, if y ∈ D.B x k then D.μ x * D.μ y else 0 := by
    have eq : G.filter (· ∈ D.B x k) = D.B x k ∩ G := by ext y; simp [and_comm]
    rw [hit,w,← eq,mul_sum,sum_filter]
  simp only [avg,row,w]
  rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s := H),← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  by_cases a : y ∈ D.B x i
  · simp [a,not_back a lt]
  simp only [if_neg a,zero_add]
  split
  · exact le_of_eq (mul_comm ..)
  · exact mul_nonneg (D.pos x).le (D.pos y).le
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

def predSet (D : Graph V) (S : Finset V) := univ.filter (fun x => ∃ y ∈ S, D.A x y)
def lastMass (D : Graph V) (x : V) (i : ℕ) (S : Finset V) := D.w (D.Cset x i \ S)

lemma pred_iff : x ∈ D.predSet F ↔ ∃ y ∈ F, D.A x y := by simp [predSet]
lemma off (h : x ∉ D.predSet F) (e : D.A x y) : y ∉ F :=
  fun hy => h (pred_iff.mpr ⟨y,hy,e⟩)
lemma split_of (F H : Finset V) : F ∩ H ∪ F \ H = F := by
  ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
lemma outside (D : Graph V) (x : V) (F : Finset V) :
    1 ≤ D.w (D.N x ∩ F) + D.w (D.N x \ F) := by
  rw [← D.wjoin (by exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2),
    split_of]
  exact D.out x

lemma without (D : Graph V) (x : V) (F : Finset V) :
    1 - D.w F ≤ D.w (D.N x \ F) := by
  have a : D.w (D.N x ∩ F) ≤ D.w F := wle inter_subset_right
  linarith [D.outside x F]
lemma loss (D : Graph V) (F H : Finset V) :
    D.w F = D.w (F ∩ H) + D.w (F \ H) := by
  rw [← D.wjoin (by exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2),
    split_of]

lemma last_step (D : Graph V) (x : V) (S : Finset V) (hi : 1 ≤ i) :
    D.lastMass x i S = D.lastMass x (i-1) S + D.w (D.L x (2*i-1) \ S) := by
  rw [← D.odd_diff x hi,lastMass,lastMass,← D.wjoin
    (disjoint_left.mpr fun y a b => (mem_sdiff.mp (mem_sdiff.mp b).1).2 (mem_sdiff.mp a).1)]
  congr 1
  rw [← union_sdiff_distrib,union_sdiff_of_subset (D.monC x (Nat.sub_le ..))]

lemma last_one (h : x ∉ D.predSet F) : 1 ≤ D.lastMass x 1 F := by
  exact (D.out x).trans (wle fun _ a => mem_sdiff.mpr ⟨D.Cfirst _ a,off h (out_iff.mp a)⟩)

lemma last_cap (D : Graph V) (x : V) (i : ℕ) (S : Finset V) :
    D.lastMass x i S ≤ D.w (D.part (!(D.c x)) \ S) := by
  apply wle
  intro y h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨part_iff.mpr (other (memC.mp u).2),v⟩

lemma last_avg (D : Graph V) (b : Bool) (S : Finset V) (i : ℕ) :
    D.avg (D.part b \ S) (fun x => D.lastMass x i S) =
      D.avg (D.part b \ S) (fun x => D.hit x (2*i-1) (D.part (!b) \ S)) := by
  apply D.av_eq
  intro x hx
  have cx := part_iff.mp (mem_sdiff.mp hx).1
  unfold lastMass hit
  congr 1
  ext y
  simp only [mem_sdiff,mem_inter,memC,part_iff,cx]
  exact ⟨fun h => ⟨h.1.1,other h.1.2,h.2⟩,fun h => ⟨⟨h.1,by simp [h.2.1]⟩,h.2.2⟩⟩

lemma last_count (D : Graph V) (b : Bool) (S : Finset V) (p : 1 ≤ i) (p' : 1 ≤ j) (e : i+j = D.m) :
    D.avg (D.part b \ S) (fun x => D.lastMass x i S) +
    D.avg (D.part (!b) \ S) (fun x => D.lastMass x j S) ≤
    D.w (D.part b \ S) * D.w (D.part (!b) \ S) := by
  rw [D.last_avg,D.last_avg,Bool.not_not]
  exact D.pair_count _ _ (by omega)

lemma C_count (D : Graph V) (b : Bool) (p : 1 ≤ i) (p' : 1 ≤ j) (e : i+j = D.m) :
    D.avg (D.part b) (fun x => D.C x i) + D.avg (D.part (!b)) (fun x => D.C x j) ≤
      D.a b * D.a (!b) := by
  simpa only [lastMass,sdiff_empty,C,a] using D.last_count b ∅ p p' e

lemma Y_count (D : Graph V) (b : Bool) :
    D.avg (D.part b) (fun x => D.Y x (D.h-1)) + D.avg (D.part b) (fun x => D.Y x D.r) ≤
      D.a b * D.a b := by
  have eq (i : ℕ) : D.avg (D.part b) (fun x => D.Y x i) =
      D.avg (D.part b) (fun x => D.hit x (2*i) (D.part b)) := by
    apply D.av_eq
    intro x hx
    unfold Y hit
    congr 1
    ext y
    simp [memY,part_iff.mp hx]
  rw [eq,eq]
  exact D.pair_count _ _ (by have := D.mid; omega)
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma two_cost (D : Graph V) {E O : Finset V} {α β : ℝ} (ap : 0 < α) (bp : 0 < β)
    (ne : E.Nonempty) (proper : E ∪ O ≠ univ) (dj : Disjoint E O)
    (eo : ∀ x ∈ E, β ≤ D.w (D.N x ∩ O)) (oe : ∀ x ∈ O, α ≤ D.w (D.N x ∩ E)) :
    2*(D.m:ℝ) ≤ D.w E / α + D.w O / β := by
  let ν := fun x => if x ∈ E then D.μ x / α else D.μ x / β
  have np (x : V) : 0 < ν x := by unfold ν; split <;> exact div_pos (D.pos _) (by assumption)
  have a (F : Finset V) (h : F ⊆ E) : ∑ x ∈ F, ν x = D.w F / α := by
    rw [w,sum_div]
    exact sum_congr rfl fun x hx => if_pos (h hx)
  have b (F : Finset V) (h : F ⊆ O) : ∑ x ∈ F, ν x = D.w F / β := by
    rw [w,sum_div]
    exact sum_congr rfl fun x hx => if_neg (disjoint_right.mp dj (h hx))
  rw [← a E Subset.rfl,← b O Subset.rfl,← sum_union dj]
  refine D.tight _ (ne.mono subset_union_left) proper ν (fun v _ => np v) ?_
  intro x hx
  rcases mem_union.mp hx with h|h
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_left (s := D.N x)
      (show O ⊆ E ∪ O from subset_union_right)) (fun y _ _ => (np y).le))
    rw [b _ inter_subset_right,le_div_iff₀ bp,one_mul]
    exact eo x h
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_left (s := D.N x)
      (show E ⊆ E ∪ O from subset_union_left)) (fun y _ _ => (np y).le))
    rw [a _ inter_subset_right,le_div_iff₀ ap,one_mul]
    exact oe x h

def blocked (D : Graph V) (x : V) (i : ℕ) (S : Finset V) := D.w (D.Yset x i ∩ D.predSet S)
def riseLoss (D : Graph V) (x : V) (i : ℕ) (S : Finset V) := D.w (D.L x (2*i+1) \ S)

lemma block_le (D : Graph V) (x : V) (i : ℕ) (S : Finset V) :
    D.blocked x i S ≤ D.w (D.predSet S ∩ D.part (D.c x)) :=
  wle fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).2,part_iff.mpr (memY.mp (mem_inter.mp h).1).2⟩

lemma projection (D : Graph V) (x : V) (S : Finset V) (hi : 1 ≤ i) (lt : i < D.m)
    (w : D.blocked x i S < 1) (t : D.riseLoss x i S < 1) :
    D.M*(1-D.blocked x i S) ≤ D.Y x i - D.blocked x i S ∧
    2*(D.m:ℝ) ≤ (D.Y x i - D.blocked x i S)/(1-D.blocked x i S) + D.C x i/(1-D.riseLoss x i S) := by
  let E := D.Yset x i \ D.predSet S
  let O := D.Cset x i
  have em : D.w E = D.Y x i - D.blocked x i S := by
    have e := D.loss (D.Yset x i) (D.predSet S)
    unfold E Y blocked
    linarith
  have en : E.Nonempty := wne (by rw [em];linarith [D.Y1 x,D.Ymono x hi])
  have dj : Disjoint E O := by
    refine disjoint_left.mpr fun y a b => (memC.mp b).2 (memY.mp (mem_sdiff.mp a).1).2
  have proper : E ∪ O ≠ univ := by
    intro eq
    have ex : x ∈ E ∪ O := eq.symm ▸ mem_univ x
    rcases mem_union.mp ex with h|h
    · exact (memB.mp (memY.mp (mem_sdiff.mp h).1).1).1 rfl
    · exact (memC.mp h).2 rfl
  have eo (y : V) (a : y ∈ E) : 1 - D.riseLoss x i S ≤ D.w (D.N y ∩ O) := by
    obtain ⟨h,n⟩ := mem_sdiff.mp a
    apply (D.without y _).trans
    apply wle
    intro z hz
    obtain ⟨b,k⟩ := mem_sdiff.mp hz
    refine mem_inter.mpr ⟨b,?_⟩
    by_contra g
    apply k
    apply mem_sdiff.mpr
    refine ⟨?_,off n (out_iff.mp b)⟩
    rw [show 2*i+1 = 2*(i+1)-1 by omega,← D.odd_diff x (by omega)]
    exact mem_sdiff.mpr ⟨YC h (out_iff.mp b) lt,g⟩
  have oe (y : V) (a : y ∈ O) : 1-D.blocked x i S ≤ D.w (D.N y ∩ E) := by
    apply (D.without y _).trans
    apply wle
    intro z hz
    obtain ⟨b,k⟩ := mem_sdiff.mp hz
    have f := CY a (out_iff.mp b) lt
    exact mem_inter.mpr ⟨b,mem_sdiff.mpr ⟨f,fun z => k (mem_inter.mpr ⟨f,z⟩)⟩⟩
  rw [← em]
  refine ⟨?_,D.two_cost (sub_pos.mpr w) (sub_pos.mpr t) en proper dj eo oe⟩
  have eq : (E ∪ O) ∩ D.part (D.c x) = E := by
    ext y
    simp only [mem_inter,mem_union,part_iff]
    exact ⟨fun a => a.1.resolve_right (fun z => (memC.mp z).2 a.2),
      fun a => ⟨Or.inl a,(memY.mp (mem_sdiff.mp a).1).2⟩⟩
  conv => rhs; rw [← eq]
  apply D.proj _ _ (sub_pos.mpr w) (by rwa [eq])
  rw [eq]
  intro y hy
  obtain ⟨z,hz⟩ := wne ((sub_pos.mpr t).trans_le (eo y hy))
  obtain ⟨f,g⟩ := mem_inter.mp hz
  exact ⟨z,mem_union.mpr (Or.inr g),out_iff.mp f,(oe z g).trans
    (wle (inter_subset_inter_left subset_union_left))⟩
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

/-- Fill one strip at a time in a rectangle of widths X and Y.
The remaining area pays for all as-yet unselected large values. -/
def room (D : Graph V) (F H : Finset V) (f g : V → ℝ) (X Y : ℝ) (E J : Finset V) :=
  D.w E < X ∧ D.w J < Y ∧
  D.avg (F \ E) f + D.avg (H \ J) g < (X-D.w E)*(Y-D.w J)

lemma room_flip (D : Graph V) (F H : Finset V) (f g : V → ℝ) (X Y : ℝ) (E J : Finset V) :
    D.room F H f g X Y E J → D.room H F g f Y X J E := by
  rintro ⟨a,b,h⟩
  exact ⟨b,a,by rwa [add_comm,mul_comm]⟩

lemma room_more {E : Finset V} {X Y : ℝ} {f g : V → ℝ}
    (ff : ∀ v, 0 ≤ f v) (gg : ∀ v, 0 ≤ g v)
    (r : D.room F H f g X Y E J) (hx : x ∈ F) (nx : x ∉ E) (k : Y-D.w J ≤ f x) :
    D.room F H f g X Y (insert x E) J := by
  have w : D.w (insert x E) = D.μ x + D.w E := sum_insert nx
  have a : D.avg (F \ E) f = D.μ x * f x + D.avg (F \ insert x E) f := by
    have e : F \ E = insert x (F \ insert x E) := by
      ext z
      by_cases h : z = x
      · simp [h,hx,nx]
      simp [h]
    rw [e,avg,sum_insert (by simp)]
    rfl
  obtain ⟨p,q,t⟩ := r
  have l : D.avg (F \ insert x E) f + D.avg (H \ J) g <
      (X-D.w (insert x E))*(Y-D.w J) := by
    rw [a] at t
    rw [w]
    nlinarith only [t,mul_le_mul_of_nonneg_left k (D.pos x).le]
  have h := lt_of_le_of_lt (add_nonneg (D.av_nn _ ff) (D.av_nn _ gg)) l
  exact ⟨sub_pos.mp (pos_of_mul_pos_left h (sub_nonneg.mpr q.le)),q,l⟩

lemma choose_pair (D : Graph V) (F H : Finset V) (f g : V → ℝ) (X Y : ℝ)
    (xp : 0 < X) (yp : 0 < Y) (ff : ∀ v, 0 ≤ f v) (gg : ∀ v, 0 ≤ g v)
    (cost : D.avg F f + D.avg H g < X*Y) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < X ∧ 0 ≤ v ∧ v < Y ∧
      D.w (F.filter (fun x => Y-v ≤ f x)) ≤ u ∧
      D.w (H.filter (fun x => X-u ≤ g x)) ≤ v := by
  let P := (univ : Finset (Finset V × Finset V)).filter fun s => D.room F H f g X Y s.1 s.2
  have ne : P.Nonempty := ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,by simp [room,xp,yp,cost]⟩⟩
  obtain ⟨⟨E,J⟩,m,best⟩ := exists_max_image P (fun s => s.1.card+s.2.card) ne
  have r : D.room F H f g X Y E J := (mem_filter.mp m).2
  refine ⟨D.w E,D.w J,D.wnn _,r.1,D.wnn _,r.2.1,wle ?_,wle ?_⟩
  · intro x h
    by_contra n
    obtain ⟨hx,k⟩ := mem_filter.mp h
    have b := best (insert x E,J) (mem_filter.mpr ⟨mem_univ _,room_more ff gg r hx n k⟩)
    simpa [card_insert_of_notMem n] using b
  · intro x h
    by_contra n
    obtain ⟨hx,k⟩ := mem_filter.mp h
    have p := room_more gg ff (D.room_flip _ _ _ _ _ _ _ _ r) hx n k
    have b := best (E,insert x J) (mem_filter.mpr ⟨mem_univ _,D.room_flip _ _ _ _ _ _ _ _ p⟩)
    simpa [card_insert_of_notMem n] using b
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

def limit (D : Graph V) := (D.M - D.r)*(D.M - D.h)/(D.M-1)
def half (D : Graph V) (i : ℕ) := i = D.r ∨ i = D.h
def gain (D : Graph V) (i : ℕ) (x : V) := max (D.C x i - i) 0
def gap (D : Graph V) (i : ℕ) (x : V) := max ((i:ℝ) - D.C x i) 0
def egain (D : Graph V) (i : ℕ) (x : V) := max (D.Y x i - i) 0
def egap (D : Graph V) (i : ℕ) (x : V) := max ((i:ℝ) - D.Y x i) 0

lemma sizes {m : ℕ} (h : 4 ≤ m) : 0.65*(m:ℝ) ≤ T m ∧ T m < m-1 := by
  by_cases e : m < 32
  · interval_cases m <;> norm_num [T]
  · rw [table_large (by omega)]
    have : (32:ℝ) ≤ m := by exact_mod_cast le_of_not_gt e
    constructor <;> linarith

lemma Mlow (D : Graph V) : 0.65*(D.m:ℝ) ≤ D.M := (sizes D.m4).1
lemma Mhigh (D : Graph V) : D.M < (D.m:ℝ)-1 := (sizes D.m4).2
lemma mreal (D : Graph V) : (4:ℝ) ≤ D.m := by exact_mod_cast D.m4
lemma r2 (D : Graph V) : (2:ℝ) ≤ D.r := by exact_mod_cast D.mid.2.1
lemma halves (D : Graph V) : (D.r:ℝ)+D.h = D.m ∧ (D.r:ℝ) ≤ D.h ∧ (D.h:ℝ) ≤ D.r+1 := by
  exact_mod_cast And.intro D.mid.1 D.mid.2.2
lemma hp (D : Graph V) : (D.h : ℝ) < D.M := by
  obtain ⟨a,b,c⟩ := D.halves
  linarith [D.Mlow,D.mreal]
lemma M1 (D : Graph V) : 1 < D.M := by linarith [D.hp,D.halves.2.1,D.r2]
lemma limits (g : D.half i) : 2 ≤ i ∧ i ≤ D.h ∧ i < D.m ∧ (i:ℝ) < D.M := by
  have e := D.mid
  have l : i ≤ D.h := by unfold half at g;omega
  exact ⟨by unfold half at g;omega,l,by omega,lt_of_le_of_lt (by exact_mod_cast l) D.hp⟩
lemma lt_limit (D : Graph V) : 0 < D.limit := by
  unfold limit
  have := D.hp
  have := D.M1
  have hr := D.halves.2.1.trans_lt D.hp
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
lemma lim_large (h : 32 ≤ D.m) : 0.14*(D.m:ℝ) < D.limit := by
  have e : D.M = 0.85*D.m := by rw [M,table_large h];ring
  have k : (32:ℝ) ≤ D.m := by exact_mod_cast h
  obtain ⟨a,b,c⟩ := D.halves
  rw [limit,lt_div_iff₀ (by linarith [D.M1])]
  rw [e]
  nlinarith only [sq_nonneg ((D.m:ℝ)-32),k,
    mul_nonneg (sub_nonneg.mpr (show (D.h:ℝ)-D.r ≤ 1 by linarith))
      (show 0 ≤ 1 + ((D.h:ℝ)-D.r) by linarith),
    congrArg (fun t : ℝ => t^2) a,congrArg (fun t : ℝ => 0.85*D.m*t) a]
lemma lim_ge (h : 7 ≤ D.m) : 0.71 ≤ D.limit := by
  by_cases l : 32 ≤ D.m
  · have k : (32:ℝ) ≤ D.m := by exact_mod_cast l
    linarith [lim_large l]
  · unfold limit M r Graph.h
    push Not at l
    generalize D.m = m at *
    interval_cases m <;> norm_num [T]

lemma small_count (D : Graph V) (x : V) (i : ℕ) :
    D.gain i x - D.gap i x = D.C x i - i ∧ D.egain i x - D.egap i x = D.Y x i - i := by
  unfold gain gap egain egap
  constructor <;> simp only [max_def] <;> split_ifs <;> linarith
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

def X (D : Graph V) (i : ℕ) := (D.M-i)/(D.M-1)
def cut (D : Graph V) (b : Bool) (i : ℕ) (u : ℝ) :=
  (D.part b).filter (fun x => D.M-(D.M-1)*u ≤ D.Y x (i-1))
def v (D : Graph V) (S : Finset V) (b : Bool) := D.w (D.predSet S ∩ D.part b)
def Good (D : Graph V) (S : Finset V) (b : Bool) (i : ℕ) :=
  D.v S b < 1 ∧ D.cut b i (D.v S b) ⊆ S
def cross (D : Graph V) (b : Bool) (i j : ℕ) :=
  D.avg (D.part b) (D.gain j) + D.avg (D.part (!b)) (D.gain i)
lemma Xpos (g : D.half i) : 0 < D.X i := div_pos (sub_pos.mpr (limits g).2.2.2) (sub_pos.mpr D.M1)
lemma X1 (g : D.half i) : D.X i < 1 := by
  have p : (2:ℝ) ≤ i := by exact_mod_cast (limits g).1
  rw [X,div_lt_iff₀ (by linarith [D.M1])]
  linarith
lemma Xsum (e : i+j = D.m) : D.X i + D.X j < 1 := by
  have p : (i:ℝ)+j = D.m := by exact_mod_cast e
  rw [X,X,← add_div,div_lt_iff₀ (by linarith [D.M1])]
  linarith [D.Mhigh]
lemma cut_mono (D : Graph V) (b : Bool) (i : ℕ) {u v : ℝ} (e : u ≤ v) :
    D.cut b i u ⊆ D.cut b i v := by
  intro x h
  obtain ⟨a,t⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,(sub_le_sub_left (mul_le_mul_of_nonneg_left e
    (sub_nonneg.mpr D.M1.le)) _).trans t⟩

lemma cut_pred (b : Bool) (i : ℕ) (hj : D.half j) (u v : ℝ)
    (k : D.w ((D.part b).filter (fun x => D.X j-v ≤ (1/(D.M-1))*D.gain j x)) ≤ u) :
    D.v (D.cut b i u ∪ D.cut (!b) j v) b ≤ u := by
  apply le_trans _ k
  apply wle
  intro x h
  obtain ⟨a,f⟩ := mem_inter.mp h
  obtain ⟨y,g,e⟩ := pred_iff.mp a
  have cy : D.c y ≠ b := by rw [← part_iff.mp f]; exact (D.bip _ _ e).symm
  have z := (mem_union.mp g).resolve_left fun t => cy (part_iff.mp (mem_filter.mp t).1)
  have t := (mem_filter.mp z).2
  obtain ⟨p,_,l,_⟩ := limits hj
  have m := incoming (i := j) e (by omega) l.le
  refine mem_filter.mpr ⟨f,?_⟩
  rw [X,one_div,inv_mul_eq_div,sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr D.M1),add_mul,
    div_mul_cancel₀ _ (sub_pos.mpr D.M1).ne']
  have kg : D.C x j - j ≤ D.gain j x := le_max_left ..
  linarith

lemma cut_choice (hi : D.half i) (hj : D.half j) (e : i+j = D.m)
    (l : D.cross b i j < D.limit) :
    ∃ S, D.Good S b i ∧ D.Good S (!b) j ∧ D.w (D.predSet S) < 1 := by
  let k := 1/(D.M-1)
  have kp : 0 < k := one_div_pos.mpr (sub_pos.mpr D.M1)
  have eq : k*D.limit = D.X i * D.X j := by
    unfold k limit X
    have a := D.mid
    unfold half at hi hj
    rcases (show i = D.r ∧ j = D.h ∨ i = D.h ∧ j = D.r by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have cost : D.avg (D.part b) (fun x => k*D.gain j x) + D.avg (D.part (!b)) (fun x => k*D.gain i x) <
      D.X i * D.X j := by
    rw [D.times,D.times,← mul_add,← eq]
    exact mul_lt_mul_of_pos_left l kp
  obtain ⟨u,v,_,ui,_,vj,a,c⟩ := D.choose_pair _ _ _ _ _ _ (Xpos hi) (Xpos hj)
    (fun x => mul_nonneg kp.le (le_max_right ..)) (fun x => mul_nonneg kp.le (le_max_right ..)) cost
  let S := D.cut b i u ∪ D.cut (!b) j v
  have left : D.v S b ≤ u := cut_pred b i hj u v a
  have right : D.v S (!b) ≤ v := by
    simpa only [Bool.not_not,union_comm,S] using cut_pred (!b) j hi v u c
  refine ⟨S,⟨left.trans_lt (ui.trans (X1 hi)),(D.cut_mono _ _ left).trans subset_union_left⟩,
    ⟨right.trans_lt (vj.trans (X1 hj)),(D.cut_mono _ _ right).trans subset_union_right⟩,?_⟩
  have s := add_le_add left right
  unfold Graph.v at s
  rw [← D.wjoin ((D.apart b).mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
    D.parts,inter_univ] at s
  exact s.trans_lt ((add_lt_add ui vj).trans (Xsum e))
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

variable {S : Finset V}

lemma outside_one (D : Graph V) (b : Bool) (v : D.w (D.predSet S) < 1) :
    1 ≤ D.w (D.part b \ S) := by
  have n : ¬D.part (!b) ⊆ D.predSet S := by
    intro sb
    exact D.M1.not_ge ((D.mass_part (!b)).trans ((wle sb).trans v.le))
  obtain ⟨x,h,k⟩ := not_subset.mp n
  have sub := D.out_part x
  rw [part_iff.mp h,Bool.not_not] at sub
  exact (D.out x).trans (wle fun _ a => mem_sdiff.mpr ⟨sub a,off k (out_iff.mp a)⟩)

lemma outside_ne (D : Graph V) (b : Bool) (v : D.w (D.predSet S) < 1) :
    ∃ x ∈ D.part b \ S, x ∉ D.predSet S := by
  apply not_subset.mp
  intro h
  exact v.not_ge ((D.outside_one b v).trans (wle h))

lemma reduced (D : Graph V) (x : V) (S : Finset V) (hi : 1 ≤ i) (lt : i < D.m)
    {v : ℝ} (b : D.blocked x i S ≤ v) (u : v < 1) (t : D.riseLoss x i S < 1) :
    D.M - (D.M-1)*v ≤ D.Y x i := by
  have p := (D.projection x S hi lt (b.trans_lt u) t).1
  linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr D.M1.le)]

lemma bright (a : x ∈ D.part b \ S) (g : D.Good S b q) (h : D.half q) :
    D.lastMass x 1 S + (q:ℝ) - 1 ≤ D.lastMass x q S := by
  obtain ⟨p,_,l,_⟩ := limits h
  norm_cast
  have u := part_iff.mp (mem_sdiff.mp a).1
  have grow' := @grow 1 q (fun k => D.lastMass x k S) (by omega)
  simp only [Nat.cast_one] at grow'
  apply grow'
  intro t it tq
  rw [D.last_step x S (by omega : 1 ≤ t)]
  by_contra! bad
  have low : D.riseLoss x (t-1) S < 1 := by
    rw [riseLoss,show 2*(t-1)+1=2*t-1 by omega]
    linarith
  have k := D.block_le x (t-1) S
  rw [u] at k
  have m := D.reduced x S (by omega) (by omega) k g.1 low
  exact (mem_sdiff.mp a).2 (g.2 (mem_filter.mpr ⟨(mem_sdiff.mp a).1,
    m.trans (D.Ymono x (by omega))⟩))

lemma side_floor (g : D.Good S b q) (h : D.half q) (v : D.w (D.predSet S) < 1) :
    (q:ℝ) ≤ D.w (D.part (!b) \ S) := by
  obtain ⟨x,hx,n⟩ := D.outside_ne b v
  have k := D.last_cap x q S
  rw [part_iff.mp (mem_sdiff.mp hx).1] at k
  linarith [bright hx g h,last_one n]

lemma side_sum (g : D.Good S b q) (h : D.half q) {t : ℝ} (tn : 0 ≤ t)
    (loss : ∀ x, 1-t ≤ D.lastMass x 1 S) :
    D.w (D.part b \ S) * (q:ℝ) ≤ D.avg (D.part b \ S) (fun x => D.lastMass x q S) + D.v S b*t := by
  let F := D.part b \ S
  have a : D.avg F (fun _ => (q:ℝ)) ≤ D.avg F
      (fun x => D.lastMass x q S + if x ∈ D.predSet S then t else 0) := by
    refine D.av_le fun x hx => ?_
    have z := bright hx g h
    split
    · linarith [loss x]
    · rename_i n; linarith [last_one n]
  rw [D.fixed,D.plus,D.av_const_where] at a
  have sub : F.filter (· ∈ D.predSet S) ⊆ D.predSet S ∩ D.part b :=
    fun _ k => mem_inter.mpr ⟨(mem_filter.mp k).2,(mem_sdiff.mp (mem_filter.mp k).1).1⟩
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (wle sub) tn))

def lack (D : Graph V) (b : Bool) (S : Finset V) (i j : ℕ) :=
  D.w (D.part b \ S) * i + D.w (D.part (!b) \ S) * j -
  D.w (D.part b \ S)*D.w (D.part (!b) \ S)
lemma lack_le (hi : D.half i) (hj : D.half j) (e : i+j = D.m)
    (g : D.Good S b i) (g' : D.Good S (!b) j) :
    D.lack b S i j ≤ D.w (D.predSet S) ∧ D.lack b S i j ≤ D.w S * D.w (D.predSet S) := by
  have a : D.v S b + D.v S (!b) = D.w (D.predSet S) := by
    rw [v,v,← D.wjoin ((D.apart b).mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left,D.parts,inter_univ]
  have bound (t : ℝ) (tn : 0 ≤ t) (loss : ∀ x, 1-t ≤ D.lastMass x 1 S) :
      D.lack b S i j ≤ t * D.w (D.predSet S) := by
    have y := side_sum g hi tn loss
    have z := side_sum g' hj tn loss
    have k := D.last_count b S ((show 1 ≤ 2 by decide).trans (limits hi).1)
      ((show 1 ≤ 2 by decide).trans (limits hj).1) e
    unfold lack
    rw [← a]
    linarith only [k,y,z]
  refine ⟨by simpa using bound 1 zero_le_one (fun x => by rw [sub_self];exact D.wnn _),?_⟩
  exact bound _ (D.wnn _) fun x => (D.without x S).trans (wle (sdiff_subset_sdiff (D.Cfirst x) Subset.rfl))

lemma outside_split (D : Graph V) (b : Bool) (S : Finset V) :
    D.w (D.part b \ S) + D.w (D.part (!b) \ S) + D.w S = D.w univ := by
  rw [← D.wjoin ((D.apart b).mono sdiff_subset sdiff_subset),← union_sdiff_distrib,D.parts,
    D.wsub (subset_univ S)]
  ring
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma quadratic {m a b i j u d : ℝ} (ab : m ≤ a+b) (hi : i+j = m)
    (n : a+b+u < 2*m) (k : (i-j)^2 ≤ 1)
    (e : d = a*i+b*j-a*b) :
    u*(2*m-u)-1 < 4*d := by
  have p : 0 < (a+b-u)*(2*m-(a+b)-u) := mul_pos (by linarith) (by linarith)
  nlinarith only [k,p,sq_nonneg (a-b+i-j),e,congrArg (fun z : ℝ => 2*(a+b)*z) hi]

lemma excluded_small {S : Finset V} (hi : D.half i) (hj : D.half j) (e : i+j = D.m)
    (g : D.Good S b i) (g' : D.Good S (!b) j) (v : D.w (D.predSet S) < 1) :
    D.w S < 1 ∧ D.w S*(2*D.m-5) < 1 := by
  let a := D.w (D.part b \ S)
  let c := D.w (D.part (!b) \ S)
  let u := D.w S
  have le : (j:ℝ) ≤ a := by simpa [a] using side_floor g' hj v
  have lc : (i:ℝ) ≤ c := side_floor g hi v
  have ij : (i:ℝ)+j = D.m := by exact_mod_cast e
  have ab : (D.m:ℝ) ≤ a+c := by linarith
  have n : a+c+u < 2*(D.m:ℝ) := (D.outside_split b S).trans_lt D.total
  have k : ((i:ℝ)-j)^2 ≤ 1 := by
    have f := D.halves
    rcases hi with a|a <;> rcases hj with b|b <;> rw [a,b] <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr f.2.2) (sub_nonneg.mpr f.2.1)]
  have q := quadratic (d := D.lack b S i j) ab ij n k rfl
  obtain ⟨l,r⟩ := lack_le hi hj e g g'
  have small : u < 1 := by
    by_contra! p
    have a := mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ 2*(D.m:ℝ)-u-1 by linarith [D.mreal])
    linarith [D.mreal]
  have t := r.trans (mul_le_of_le_one_right (D.wnn S) v.le)
  have h : 0 ≤ u := D.wnn S
  exact ⟨small,by change u*(2*D.m-5) < 1; nlinarith only [q,t,mul_nonneg h (sub_nonneg.mpr small.le)]⟩

lemma preferred {S : Finset V} (hi : D.half i) (hj : D.half j) (e : i+j = D.m)
    (g : D.Good S b i) (g' : D.Good S (!b) j) (v : D.w (D.predSet S) < 1)
    (sign : 0 ≤ D.s b) (ij : j ≤ i) : False := by
  let u := D.w S
  let p := D.w (D.part b ∩ S)
  let t := D.w (D.part (!b) ∩ S)
  let a := D.w (D.part b \ S)
  let c := D.w (D.part (!b) \ S)
  let z := D.s b
  let δ := (D.m:ℝ)-(D.a b+D.a (!b))/2
  have s : p+t = u := by
    unfold p t u
    rw [← D.wjoin ((D.apart b).mono inter_subset_left inter_subset_left),← union_inter_distrib_right,
      D.parts,univ_inter]
  have aa : a = D.m - δ + z - p := by
    have l : D.a b = p + a := D.loss (D.part b) S
    unfold δ z Graph.s
    linarith
  have cc : c = D.m - δ - z - t := by
    have l : D.a (!b) = t + c := D.loss (D.part (!b)) S
    unfold δ z Graph.s
    linarith
  have d : 0 < δ := by unfold δ;linarith [D.total_lt b]
  have us : u < 1 := (excluded_small hi hj e g g' v).1
  have dp : 0 < δ*(D.m-δ-u) := mul_pos d (by
    unfold δ;linarith [D.M1,D.mass_part b,D.mass_part (!b)])
  have ij' : (i:ℝ)+j = D.m := by exact_mod_cast e
  have eq : D.lack b S i j = z^2 + ((i:ℝ)-j)*z + (j-z)*p+(i+z)*t-p*t+δ*(D.m-δ-u) := by
    change a*i+c*j-a*c = _
    rw [aa,cc,← ij',← s]
    ring
  have le := (lack_le hi hj e g g').2.trans (mul_le_of_le_one_right (D.wnn S) v.le)
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast (limits hj).1
  have l : (j:ℝ) ≤ i := by exact_mod_cast ij
  have pp : 0 ≤ p := D.wnn _
  have tp : 0 ≤ t := D.wnn _
  have zz : 0 ≤ z := sign
  change D.lack b S i j ≤ u at le
  rw [eq,← s] at le
  rw [← s] at dp
  have aux : p+t < 1 := s.trans_lt us
  nlinarith only [le,dp,sq_nonneg (2*z-p),mul_nonneg (sub_nonneg.mpr l) zz,
    mul_le_mul_of_nonneg_right j2 pp,mul_le_mul_of_nonneg_right (j2.trans l) tp,
    mul_nonneg zz tp,mul_nonneg pp (sub_nonneg.mpr aux.le),sq_nonneg p,tp,pp]
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

def P (D : Graph V) (x : V) := (D.gain D.r x + D.gain D.h x)/2
def Q (D : Graph V) (x : V) := (D.gap D.r x + D.gap D.h x)/2
def EP (D : Graph V) (x : V) := (D.egain (D.h-1) x + D.egain D.r x)/2
def EQ (D : Graph V) (x : V) := (D.egap (D.h-1) x + D.egap D.r x)/2
def PO (D : Graph V) (x : V) := if D.Q x = 0 then D.EP x else 0
def G (D : Graph V) := D.avg univ D.P
def R (D : Graph V) := D.avg univ D.PO
lemma half_avg (D : Graph V) (F : Finset V) (f g : V → ℝ) :
    D.avg F (fun x => (f x+g x)/2) = (D.avg F f + D.avg F g)/2 := by
  rw [← D.plus]
  simp only [avg,div_eq_mul_inv,mul_assoc,sum_mul]

lemma first_light {f : ℕ → ℝ} (one : 1 ≤ f 1) (p : 1 ≤ q) (loss : f q < q) :
    ∃ t, (2 ≤ t ∧ f t - f (t-1) < 1) ∧ t ≤ q ∧
      ∀ i, 2 ≤ i → i < t → 1 ≤ f i - f (i-1) := by
  let h := fun t : ℕ => 2 ≤ t ∧ f t - f (t-1) < 1
  have e : ∃ t, h t ∧ t ≤ q := by
    by_contra! n
    have g := grow (g := f) p fun i a b => le_of_not_gt (fun l => (n i ⟨a,l⟩).not_ge b)
    simp only [Nat.cast_one] at g
    linarith
  obtain ⟨a,b⟩ := Nat.find_spec e
  exact ⟨_,a,b,fun i l k => le_of_not_gt fun d => Nat.find_min e k ⟨⟨l,d⟩,k.le.trans b⟩⟩

lemma rich (g : D.half q) (x : V) (loss : D.C x q < q) :
    D.M ≤ D.Y x (q-1) := by
  obtain ⟨p,_,l,_⟩ := limits g
  obtain ⟨t,⟨a,b⟩,c,_⟩ := first_light (D.C1 x) (by omega) loss
  exact (D.thinC x a (by omega) b).1.trans (D.Ymono x (by omega))

lemma gap_cap (g : D.half q) {S : Finset V} (u : D.Good S b q) :
    D.avg (D.part b) (D.gap q) ≤ D.w (D.part b ∩ S) * ((D.m:ℝ)/2) := by
  have a : (D.part b).filter (· ∈ S) = D.part b ∩ S := by ext; simp
  rw [← a,← D.av_const_where]
  refine D.av_le fun x hx => ?_
  have k := limits g
  have j : (q:ℝ) ≤ D.h := by exact_mod_cast k.2.1
  have h := (D.C1 x).trans (D.Cmono x (show 1 ≤ q by omega))
  unfold gap
  split
  · obtain ⟨l,_,p⟩ := D.halves
    exact max_le (by linarith) (by linarith [D.mreal])
  · rename_i n
    have z : D.v S b ≥ 0 := D.wnn _
    have l : (q:ℝ) ≤ D.C x q := by
      by_contra! t
      exact n (u.2 (mem_filter.mpr ⟨hx,(sub_le_self _ (mul_nonneg
        (sub_nonneg.mpr D.M1.le) z)).trans (rich g x t)⟩))
    exact max_le (by linarith) le_rfl

lemma difference (D : Graph V) (F : Finset V) (q : ℕ) :
    D.avg F (D.gain q) - D.avg F (D.gap q) =
    D.avg F (fun x => D.C x q) - D.w F * q := by
  rw [← D.minus,← D.fixed,← D.minus]
  exact D.av_eq fun x _ => (D.small_count x q).1
lemma charge (D : Graph V) (b : Bool) :
    D.cross b D.h D.r - (D.avg (D.part b) (D.gap D.r) + D.avg (D.part (!b)) (D.gap D.h)) ≤
      D.a b * D.a (!b) - D.a b * D.r - D.a (!b) * D.h := by
  have k := D.mid
  have a := D.C_count b (i := D.r) (j := D.h) (by omega) (by omega) k.1
  unfold cross Graph.a at *
  linarith only [a,D.difference (D.part b) D.r,D.difference (D.part (!b)) D.h]

lemma lo_aligned (D : Graph V) (b : Bool) (sg : 0 ≤ D.s b) :
    D.limit ≤ D.cross b D.h D.r := by
  by_contra! h
  obtain ⟨S,u,v,w⟩ := cut_choice (Or.inr rfl) (Or.inl rfl) (by have := D.mid;omega) h
  exact preferred (Or.inr rfl) (Or.inl rfl) (by have := D.mid;omega) u v w sg D.mid.2.2.1

lemma lo_rev (D : Graph V) (b : Bool) (sg : 0 ≤ D.s b) :
    D.limit ≤ D.cross b D.r D.h := by
  by_contra! h
  have hr : D.half D.r := Or.inl rfl
  have hh : D.half D.h := Or.inr rfl
  obtain ⟨S,u,v,w⟩ := cut_choice hr hh D.mid.1 h
  by_cases small : D.m < 7
  · have e := D.large
    exact preferred hr hh D.mid.1 u v w sg (by unfold Graph.h r;omega)
  have m7 : 7 ≤ D.m := by omega
  have real7 : (7:ℝ) ≤ D.m := by exact_mod_cast m7
  have sm := (excluded_small hr hh D.mid.1 u v w).2
  have l : D.w S*((D.m:ℝ)/2) < 0.45 := by
    nlinarith only [sm,mul_nonneg (D.wnn S) (sub_nonneg.mpr real7)]
  have eq : D.w (D.part b ∩ S) + D.w (D.part (!b) ∩ S) = D.w S := by
    rw [← D.wjoin ((D.apart b).mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right,D.parts,univ_inter]
  rw [← eq,add_mul] at l
  have d := (add_le_add (gap_cap hr u) (gap_cap hh v)).trans_lt l
  have k := D.charge b
  have ub : D.a b * D.a (!b) - D.a b * D.r - D.a (!b) * D.h ≤ 1/4 := by
    obtain ⟨e,g,t⟩ := D.halves
    have lim : ((D.r:ℝ)-D.h)^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr g),g]
    have eq1 : D.a b + D.a (!b) ≤ 2*((D.r:ℝ)+D.h) := by rw [e];exact (D.total_lt b).le
    have eq2 : 0 ≤ D.a b + D.a (!b) := add_nonneg (D.wnn _) (D.wnn _)
    nlinarith only [lim,sq_nonneg (D.a b-D.a (!b)+D.r-D.h),
      mul_nonneg (sub_nonneg.mpr eq1) eq2]
  linarith [D.lo_aligned b sg,lim_ge m7]

lemma lower (D : Graph V) : D.limit ≤ D.G := by
  obtain ⟨b,sg⟩ : ∃ b, 0 ≤ D.s b := by
    rcases le_total 0 (D.s true) with a|a
    · exact ⟨true,a⟩
    · exact ⟨!true,by rw [D.sflip];linarith⟩
  have l := D.lo_aligned b sg
  have r := D.lo_rev b sg
  unfold cross at *
  unfold G P
  rw [D.half_avg,← D.av_parts b (D.gain D.r),← D.av_parts b (D.gain D.h)]
  linarith
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

/-- The first sequence is either the odd counts or the even counts.
In the former case the second sequence has its index shifted by one. -/
structure Dual (m p q : ℕ) (M s : ℝ) (f g : ℕ → ℝ) : Prop where
  one : 1 ≤ f 1
  mon : Monotone f
  idx : 1 ≤ p ∧ p ≤ q ∧ q ≤ p+1
  top : (q:ℝ) < M
  pos : 1 < M
  skew : s < (m:ℝ) - M
  cap : ∀ i, g i < m + s
  thin : ∀ i, 2 ≤ i → i ≤ q → f i - f (i-1) < 1 →
    M ≤ g i ∧ (2*(m:ℝ) - g i) * (1-(f i-f (i-1))) ≤ f (i-1)
  rise : ∀ k, p ≤ k → k ≤ q → f k < k →
    ∀ i j, 2 ≤ i → i ≤ j → j ≤ k+1 → g i + (j:ℝ)-i ≤ g j

def weight (X u : ℝ) := X/(X+u) * ((X-1)/(X+u-1))
def cost (X : ℝ) (k t : ℕ) := ∑ i ∈ Ico (t-1) k, (i:ℝ)*weight X (k-i-1 : ℕ)
def pay (m : ℕ) (M s : ℝ) (k t : ℕ) :=
  if ((k:ℝ)-t+1) < m-M+s then cost (m+1-s) k t else 0

variable {X K M s : ℝ} {m p q k t : ℕ} {f g : ℕ → ℝ}

lemma weight_pos (xp : 1 < X) {u : ℝ} (up : 0 ≤ u) : 0 ≤ weight X u :=
  mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
lemma weight_cap (xp : 1 < X) {u : ℝ} (up : 0 ≤ u) : weight X u ≤ 1 := by
  have a : X/(X+u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have b : (X-1)/(X+u-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact mul_le_one₀ a (div_nonneg (by linarith) (by linarith)) b
lemma weight_mono (xp : 1 < X) (le : X ≤ K) {u : ℝ} (up : 0 ≤ u) :
    weight X u ≤ weight K u := by
  refine mul_le_mul ?_ ?_ (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right le up]
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right le up]
lemma cost_nn (xp : 1 < X) (k t : ℕ) : 0 ≤ cost X k t :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (weight_pos xp (Nat.cast_nonneg _))
lemma cost_mono (xp : 1 < X) (le : X ≤ K) (k t : ℕ) :
    cost X k t ≤ cost K k t :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (weight_mono xp le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma cost_cap (xp : 1 < X) (ht : 2 ≤ t) (tk : t ≤ k) :
    2*cost X k t ≤ (k-t+1:ℝ)*(2*k-(k-t+1)-1) := by
  have b : cost X k t ≤ ∑ i ∈ Ico (t-1) k, (i:ℝ) :=
    sum_le_sum fun i h => mul_le_of_le_one_right (Nat.cast_nonneg _) (weight_cap xp (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans
  have e := sum_Ico_sub (fun i : ℕ => (i:ℝ)*((i:ℝ)-1)) (show t-1 ≤ k by omega)
  have a : 2*(∑ i ∈ Ico (t-1) k, (i:ℝ)) =
      ∑ i ∈ Ico (t-1) k, (((i+1:ℕ):ℝ)*(((i+1:ℕ):ℝ)-1)-i*((i:ℝ)-1)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by push_cast; ring
  rw [a,e,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
  exact le_of_eq (by ring)

lemma one_step {u a b i : ℝ} (xp : 1 < X) (up : 0 ≤ u)
    (h : (X+u)*(1-(b-a)) ≤ a) :
    (i+1-b)*(X*(X-1)/(X+u-1)) - (i-a)*(X*(X-1)/(X+u)) ≤ i*weight X u := by
  have l : 0 < X+u-1 := by linarith
  have p : 0 < X+u := by linarith
  unfold weight
  field_simp
  linarith only [h]
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Dual
variable {X K M s : ℝ} {m p q k t : ℕ} {f g : ℕ → ℝ} (w : Dual m p q M s f g)
include w

lemma xp : 1 < (m:ℝ) + 1 - s := by linarith [w.skew,w.pos]
lemma fn (i : ℕ) (p : 1 ≤ i) : 0 ≤ f i := zero_le_one.trans (w.one.trans (w.mon p))

lemma gain_step (pk : p ≤ k) (kq : k ≤ q) (d : f k < k) (i : ℕ) (hi : 1 ≤ i) (ik : i < k) :
    ((m:ℝ)+1-s + ((k-i-1:ℕ):ℝ)) * (1-(f (i+1)-f i)) ≤ f i := by
  have l := w.rise k pk kq d (i+1) (k+1) (by omega) (by omega) le_rfl
  push_cast at l
  have a := w.cap (k+1)
  rw [Nat.cast_sub (by omega : 1 ≤ k-i),Nat.cast_sub ik.le,Nat.cast_one]
  by_cases e : f (i+1)-f i < 1
  · have z := w.thin (i+1) (by omega) (by omega) e
    exact (mul_le_mul_of_nonneg_right (by linarith : (m:ℝ)+1-s + (k-i-1) ≤ 2*m-g (i+1))
      (by linarith)).trans z.2
  · exact (mul_nonpos_of_nonneg_of_nonpos (by
      have h : (i:ℝ)+1 ≤ k := by exact_mod_cast ik
      linarith [w.xp]) (by linarith)).trans (w.fn i hi)

lemma potential (pk : p ≤ k) (kq : k ≤ q) (d : f k < k) (ht : 2 ≤ t) (tk : t ≤ k)
    (before : ((t-1:ℕ):ℝ) ≤ f (t-1)) :
    ((m:ℝ)+1-s) * (k-f k) ≤ cost (m+1-s) k t := by
  let X : ℝ := m+1-s
  have xp : 1 < X := w.xp
  let R := fun i : ℕ => (i-f i)*(X*(X-1)/(X+((k-i:ℕ):ℝ)-1))
  have h : ∑ i ∈ Ico (t-1) k, (R (i+1)-R i) ≤ cost X k t := by
    refine sum_le_sum fun i a => ?_
    obtain ⟨l,r⟩ := mem_Ico.mp a
    have c := one_step (i := i) xp (Nat.cast_nonneg _) (w.gain_step pk kq d i (by omega) r)
    have h1 : X + ((k-i:ℕ):ℝ) - 1 = X + ((k-i-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ k-i by omega),Nat.cast_one]
      ring
    unfold R
    rw [Nat.cast_add,Nat.cast_one,← Nat.sub_sub,h1]
    exact c
  rw [sum_Ico_sub _ (by omega)] at h
  have e : R k = X*(k-f k) := by
    unfold R
    simp only [Nat.sub_self,Nat.cast_zero,add_zero,mul_div_cancel_right₀ _ (by linarith : X-1 ≠ 0)]
    ring
  have t0 : R (t-1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr before)
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith [Nat.cast_nonneg (α := ℝ) (k-(t-1))]))
  rw [e] at h
  apply le_trans _ h
  linarith only [t0]

lemma init (ht : 2 ≤ t) (bef : ∀ i, 2 ≤ i → i < t → 1 ≤ f i - f (i-1)) :
    ((t-1:ℕ):ℝ) ≤ f (t-1) := by
  have e := Graph.grow (g := f) (show 1 ≤ t-1 by omega) (fun i hi it => bef i hi (by omega))
  rw [Nat.cast_one] at e
  linarith [w.one]

lemma charge_gap (pk : p ≤ k) (kq : k ≤ q) (ht : 2 ≤ t) (mt : M ≤ g t)
    (bef : ∀ i, 2 ≤ i → i < t → 1 ≤ f i - f (i-1)) :
    ((m:ℝ)+1-s) * max (k-f k) 0 ≤ pay m M s k t := by
  by_cases d : f k < k
  · have tk : t ≤ k := by
      by_contra! n
      have l := w.idx
      have e := Graph.grow (g := f) (show 1 ≤ k by omega) (fun i hi it => bef i hi (by omega))
      rw [Nat.cast_one] at e
      linarith [w.one]
    have z := w.rise k pk kq d t (k+1) ht (by omega) le_rfl
    push_cast at z
    rw [max_eq_left (sub_nonneg.mpr d.le),pay,if_pos (by linarith [w.cap (k+1)])]
    exact w.potential pk kq d ht tk (w.init ht bef)
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt d)),mul_zero,pay]
    split
    · exact cost_nn w.xp k t
    · exact le_rfl
end Dual
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

def Fits (m p q : ℕ) (M s d A : ℝ) := ∀ t : ℕ, 2 ≤ t → t ≤ q →
  pay m M s p t + pay m M s q t ≤ 2*A*(M+d-t)

def deficit (f : ℕ → ℝ) (p q : ℕ) := (max (p-f p) 0 + max (q-f q) 0)/2
def extra (g : ℕ → ℝ) (p q : ℕ) (d : ℝ) :=
  (max (g q - (q-d)) 0 + max (g (p+1) - (p+1-d)) 0)/2

lemma Dual.transfer {M s d A : ℝ} {m p q : ℕ} {f g : ℕ → ℝ}
    (w : Dual m p q M s f g) (an : 0 ≤ A) (coef : Fits m p q M s d A) :
    ((m:ℝ)+1-s)*deficit f p q ≤ A * extra g p q d := by
  have idx := w.idx
  by_cases h : f p < p ∨ f q < q
  · obtain ⟨k,pk,kq,z⟩ : ∃ k, p ≤ k ∧ k ≤ q ∧ f k < k := by
      rcases h with l|l
      · exact ⟨p,le_rfl,by omega,l⟩
      · exact ⟨q,by omega,le_rfl,l⟩
    obtain ⟨t,⟨ht,c⟩,tk,bef⟩ := Graph.first_light w.one (by omega) z
    have mt := (w.thin t ht (by omega) c).1
    have gt (i : ℕ) (ti : t ≤ i) (ik : i ≤ k+1) :
        M+d-t ≤ max (g i - (i-d)) 0 :=
      le_max_of_le_left (by linarith [w.rise k pk kq z t i ht ti ik])
    have h1 := gt q (by omega) (by omega)
    have h2 := gt (p+1) (by omega) (by omega)
    push_cast at h2
    have e : M+d-t ≤ extra g p q d := by unfold extra;linarith
    have a := w.charge_gap (k := p) le_rfl (by omega) ht mt bef
    have b := w.charge_gap (k := q) (by omega) le_rfl ht mt bef
    unfold deficit
    linarith only [a,b,coef t ht (by omega),mul_le_mul_of_nonneg_left e an]
  · push Not at h
    rw [deficit,max_eq_right (sub_nonpos.mpr h.1),max_eq_right (sub_nonpos.mpr h.2),add_zero,
      zero_div,mul_zero]
    exact mul_nonneg an (div_nonneg (add_nonneg (le_max_right ..) (le_max_right ..)) (by norm_num))

namespace Graph
variable (D : Graph V) (x : V)

lemma Cdual : Dual D.m D.r D.h D.M (D.s (D.c x)) (D.C x) (fun i => D.Y x (i-1)) := by
  have l := D.mid
  refine ⟨D.C1 x,D.Cmono x,⟨by omega,l.2.2⟩,D.hp,D.M1,D.slt _,
    fun i => (D.Ycap x _).trans_lt (D.a_lt _),fun i hi iq d => D.thinC x hi (by omega) d,?_⟩
  intro k pk kq loss i j hi ij jk
  have r : (k:ℝ) ≤ D.h := by exact_mod_cast kq
  have g := riseY (x := x) (loss.trans_le (r.trans D.hp.le)) (i := i-1) (j := j-1)
    (by omega) (by omega) (by omega) (by omega)
  rw [Nat.cast_sub (show 1 ≤ j by omega),Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one] at g
  linarith

lemma Ydual : Dual D.m (D.h-1) D.r D.M (D.s (!(D.c x))) (D.Y x) (D.C x) := by
  have l := D.mid
  refine ⟨D.Y1 x,D.Ymono x,⟨by omega,by omega,by omega⟩,D.halves.2.1.trans_lt D.hp,
    D.M1,D.slt _,fun i => (D.Ccap x _).trans_lt (D.a_lt _),
    fun i hi iq d => D.thinY x hi (by omega) d,?_⟩
  intro k pk kq loss i j hi ij jk
  have r : (k:ℝ) ≤ D.h := by exact_mod_cast (show k ≤ D.h by omega)
  exact riseC (loss.trans_le (r.trans D.hp.le)) (by omega) ij jk (by omega)

lemma P0 : 0 ≤ D.P x := div_nonneg (add_nonneg (le_max_right ..) (le_max_right ..)) (by norm_num)
lemma EP0 : 0 ≤ D.EP x := div_nonneg (add_nonneg (le_max_right ..) (le_max_right ..)) (by norm_num)
lemma PO0 : 0 ≤ D.PO x := by unfold PO;split; exact D.EP0 x;exact le_rfl
lemma G0 : 0 ≤ D.G := D.av_nn _ D.P0
lemma R0 : 0 ≤ D.R := D.av_nn _ D.PO0

def Odd (b : Bool) (A : ℝ) := Fits D.m D.r D.h D.M (D.s b) 1 A
def EvenSide (b : Bool) (A : ℝ) := Fits D.m (D.h-1) D.r D.M (D.s b) 0 A
def W := (D.m:ℝ)+1
variable {D x} {b : Bool} {A : ℝ}

lemma point_C (hx : x ∈ D.part b) (an : 0 ≤ A) (coef : D.Odd b A) :
    (D.W-D.s b)*D.Q x + A*D.PO x ≤ A*D.EP x := by
  rw [← part_iff.mp hx] at coef ⊢
  have g := (D.Cdual x).transfer an (d := 1) coef
  have h : extra (fun i => D.Y x (i-1)) D.r D.h 1 = D.EP x := by
    unfold extra EP egain
    rw [Nat.cast_sub (show 1 ≤ D.h by have := D.mid;omega),Nat.cast_one]
    simp
  rw [h] at g
  unfold PO
  split
  · rename_i e; simp [e]
  · rw [mul_zero,add_zero]
    exact g

lemma point_Y (hx : x ∈ D.part b) (an : 0 ≤ A) (coef : D.EvenSide (!b) A) :
    (D.W+D.s b)*D.EQ x ≤ A*D.P x := by
  rw [← part_iff.mp hx] at coef ⊢
  have g := (D.Ydual x).transfer an (d := 0) coef
  have h : extra (D.C x) (D.h-1) D.r 0 = D.P x := by
    unfold extra P gain
    have l : 1 ≤ D.h := by have := D.mid;omega
    rw [Nat.cast_sub l,Nat.cast_one,Nat.sub_add_cancel l]
    simp
  rw [h,D.sflip,sub_neg_eq_add] at g
  exact g

end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma PQ (D : Graph V) (b : Bool) : D.G + D.s b^2 < D.avg univ D.Q := by
  have a := D.mid
  have c := D.C_count b (i := D.r) (j := D.h) (by omega) (by omega) a.1
  have d := D.C_count b (i := D.h) (j := D.r) (by omega) (by omega) (by omega)
  have l := D.total_lt b
  have p : 0 < D.a b+D.a (!b) := by linarith [D.M1,D.mass_part b,D.mass_part (!b)]
  have z : D.a b * D.a (!b) + D.s b^2 < (D.r + (D.h:ℝ))*(D.a b+D.a (!b))/2 := by
    unfold s
    rw [D.halves.1]
    nlinarith only [mul_pos p (sub_pos.mpr l)]
  unfold G P Q
  rw [D.half_avg,D.half_avg,← D.av_parts b (D.gain D.r),← D.av_parts b (D.gain D.h),
    ← D.av_parts b (D.gap D.r),← D.av_parts b (D.gap D.h)]
  unfold Graph.a at *
  linarith only [z,c,d,D.difference (D.part b) D.r,D.difference (D.part (!b)) D.r,
    D.difference (D.part b) D.h,D.difference (D.part (!b)) D.h]

lemma ediff (D : Graph V) (F : Finset V) (q : ℕ) :
    D.avg F (D.egain q) - D.avg F (D.egap q) =
    D.avg F (fun x => D.Y x q) - D.w F * q := by
  rw [← D.minus,← D.fixed,← D.minus]
  exact D.av_eq fun x _ => (D.small_count x q).2

lemma EPEQ (D : Graph V) (b : Bool) :
    D.avg (D.part b) D.EP ≤ D.avg (D.part b) D.EQ + (D.m+D.s b)*(1+D.s b)/2 := by
  let a := D.a b
  have e : a*(a-D.m+1) ≤ (D.m+D.s b)*(1+D.s b) := by
    have h : a < D.m + D.s b := D.a_lt _
    have l : D.M ≤ a := D.mass_part _
    have n : 0 ≤ (D.m+D.s b)+a-D.m+1 := by linarith [D.Mlow,D.mreal]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) n]
  have hh : (↑(D.h-1):ℝ)+D.r = D.m-1 := by
    rw [Nat.cast_sub (by have := D.mid; omega),Nat.cast_one]
    linarith [D.halves.1]
  have k := D.Y_count b
  unfold EP EQ
  rw [D.half_avg,D.half_avg]
  unfold a Graph.a at e
  unfold Graph.a at k
  linarith only [k,e,D.ediff (D.part b) (D.h-1),D.ediff (D.part b) D.r,
    congrArg (fun x => D.w (D.part b)*x) hh]

lemma Wpos (D : Graph V) (b : Bool) : 0 < D.W-D.s b := by
  unfold W; linarith [D.slt b,D.M1]
lemma Wplus (D : Graph V) (b : Bool) : 0 < D.W+D.s b := by
  simpa [D.sflip] using D.Wpos (!b)
lemma scale_pos (D : Graph V) (b : Bool) : 0 < D.W^2-D.s b^2 := by
  nlinarith only [mul_pos (D.Wpos b) (D.Wplus b)]
lemma integrated {A E k η : ℝ} (an : 0 ≤ A) (en : 0 ≤ E) (ep : 0 ≤ η)
    (oca : D.Odd b A) (ec : D.EvenSide (!b) E) (upper : A*E ≤ k)
    (slack : η*(D.W-D.s b) ≤ A) :
    (D.W^2-D.s b^2) * D.avg (D.part b) D.Q +
      (D.W^2-D.s b^2-k)*η*D.avg (D.part b) D.PO ≤
      k*D.avg (D.part b) D.P + A*(D.W+D.s b)*(D.m+D.s b)*(1+D.s b)/2 := by
  have c : D.avg (D.part b) (fun x => (D.W-D.s b)*D.Q x + A*D.PO x) ≤
      D.avg (D.part b) (fun x => A*D.EP x) := D.av_le fun x hx => point_C hx an oca
  have y : D.avg (D.part b) (fun x => (D.W+D.s b)*D.EQ x) ≤
      D.avg (D.part b) (fun x => E*D.P x) := D.av_le fun x hx => point_Y hx en ec
  rw [D.plus,D.times,D.times,D.times] at c
  rw [D.times,D.times] at y
  have r : (D.W^2-D.s b^2-k)*η ≤ A*(D.W+D.s b) := by
    have kn := (mul_nonneg an en).trans upper
    nlinarith only [mul_le_mul_of_nonneg_right slack (D.Wplus b).le,mul_nonneg kn ep]
  linarith only [mul_le_mul_of_nonneg_right r (D.av_nn (D.part b) D.PO0),
    mul_le_mul_of_nonneg_left c (D.Wplus b).le,mul_le_mul_of_nonneg_left y an,
    mul_le_mul_of_nonneg_left (D.EPEQ b) (mul_nonneg an (D.Wplus b).le),
    mul_le_mul_of_nonneg_right upper (D.av_nn (D.part b) D.P0)]

def lambda (m z A B : ℝ) :=
  (A+B)/2*(m*(m+1)+2*(m+1)*z^2) + (A-B)/2*((m^2+3*m+1)*z+z^3) - ((m+1)^2-z^2)*z^2

lemma primary {A B E F k η : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B) (en : 0 ≤ E) (fn : 0 ≤ F) (ep : 0 ≤ η)
    (oa : D.Odd b A) (ob : D.Odd (!b) B) (ee : D.EvenSide b E) (ef : D.EvenSide (!b) F)
    (ka : A*F ≤ k) (kb : B*E ≤ k) (sl : η*(D.W-D.s b) ≤ A) (sr : η*(D.W+D.s b) ≤ B) :
    (D.W^2-D.s b^2-k)*(D.G+η*D.R) < lambda D.m (D.s b) A B := by
  have x := integrated an fn ep oa ef ka sl
  have t : D.EvenSide (!(!b)) E := by simpa using ee
  have y := integrated bn en ep ob t kb (by rwa [D.sflip,sub_neg_eq_add])
  rw [D.sflip] at y
  have h := mul_lt_mul_of_pos_left (D.PQ b) (D.scale_pos b)
  unfold G at h
  rw [← D.av_parts b D.P,← D.av_parts b D.Q] at h
  rw [G,R,← D.av_parts b D.P,← D.av_parts b D.PO]
  unfold lambda W at *
  linarith only [x,y,h]
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

def ceildiv (a b : ℕ) := (a+b-1)/b
def tile (x i u : ℕ) :=
  ceildiv (1000000 * i * x * (x-1000)) ((x+1000*u)*(x+1000*u-1000))
def bank (x N k t : ℕ) :=
  if k+1 ≤ N+t then ∑ i ∈ Ico (t-1) k, tile x i (k-i-1) else 0

lemma ceildiv_le (a b : ℕ) (h : 0 < b) : a ≤ ceildiv a b * b := by
  have l := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self ((a+b-1)/b))
  rw [Nat.succ_mul] at l
  unfold ceildiv
  omega

lemma tile_bound (x i u : ℕ) (h : 1000 < x) :
    1000000 * ((i:ℝ) * weight (scaled x) u) ≤ (tile x i u : ℝ) := by
  have c : 0 < (x+1000*u)*(x+1000*u-1000) := Nat.mul_pos (by omega) (by omega)
  have b : (1000000:ℝ)*i*x*((x-1000:ℕ):ℝ) ≤ (tile x i u:ℝ)*
      (x+1000*(u:ℝ))*((x+1000*u-1000:ℕ):ℝ) := by
    rw [mul_assoc (tile x i u:ℝ)]
    exact_mod_cast ceildiv_le (1000000*i*x*(x-1000)) _ c
  rw [Nat.cast_sub h.le,Nat.cast_sub (by omega : 1000 ≤ x+1000*u)] at b
  push_cast at b
  have a : (1000:ℝ) < x := by exact_mod_cast h
  have p : 0 < (x:ℝ)/1000+u-1 := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have q : 0 < (x:ℝ)/1000+u := by linarith
  have n : 0 < (x:ℝ)+1000*u-1000 := by linarith
  unfold weight scaled
  field_simp
  linarith only [b]

lemma bank_bound {m q N t x : ℕ} {M s : ℝ} (xp : 1000 < x)
    (l : (m:ℝ)+1-s ≤ scaled x) (x1 : 1 < (m:ℝ)+1-s)
    (lim : (m:ℝ)-M+s ≤ (N:ℝ)+1) :
    1000000 * pay m M s q t ≤ (bank x N q t : ℝ) := by
  rw [pay]
  split
  · rename_i h
    have z : (q:ℝ)+1 ≤ N+t := by
      have a : (q:ℝ)+1 < (N:ℝ)+t+1 := by linarith
      have e : q+1 < N+t+1 := by exact_mod_cast a
      exact_mod_cast Nat.le_of_lt_succ e
    rw [bank,if_pos (by exact_mod_cast z : q+1 ≤ N+t),Nat.cast_sum]
    apply (mul_le_mul_of_nonneg_left (cost_mono x1 l q t) (by norm_num : (0:ℝ) ≤ 1000000)).trans
    rw [cost,mul_sum]
    exact sum_le_sum fun i hi => tile_bound _ _ _ xp
  · rw [mul_zero];exact Nat.cast_nonneg _

def test (p q M d a x N : ℕ) : Prop := ∀ t : Fin (q+1), 2 ≤ t.val →
  bank x N p t.val + bank x N q t.val ≤ 2*a*(M+1000*d-1000*t.val)
instance (p q M d a x N : ℕ) : Decidable (test p q M d a x N) := by unfold test; infer_instance

lemma test_fits {m p q M d a x N : ℕ} {s : ℝ} (xp : 1000 < x) (l : (m:ℝ)+1-s ≤ scaled x)
    (x1 : 1 < (m:ℝ)+1-s) (lim : (m:ℝ)-scaled M+s ≤ (N:ℝ)+1)
    (mq : 1000*q ≤ M+1000*d) (ok : test p q M d a x N) :
    Fits m p q (scaled M) s d (scaled a) := by
  intro t ht tq
  have r := ok ⟨t,by omega⟩ ht
  have c : (bank x N p t:ℝ) + bank x N q t ≤ 2*(a:ℝ)*((M+1000*d-1000*t:ℕ):ℝ) := by
    exact_mod_cast r
  rw [Nat.cast_sub (by omega : 1000*t ≤ M+1000*d)] at c
  push_cast at c
  have b := bank_bound (q := p) (t := t) xp l x1 lim
  have h := bank_bound (q := q) (t := t) xp l x1 lim
  unfold scaled at *
  linarith only [b,h,c]
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph

def compare (m a b e l h C : ℝ) :=
  let k := (m+1)^2 - a*e
  let u := (m+1)^2-h^2-(a+b)*(m+1)-C
  let v := (a-b)/2*(m^2+3*m+1+h^2)
  let t := k*C-(a+b)/2*m*(m+1)
  b ≤ a ∧ h^2 < k ∧ 0 < u ∧ (v^2 ≤ 4*u*t ∨ (v ≤ 2*u*l ∧ v*l-u*l^2 ≤ t))

lemma parabolic {m a b e z l h C : ℝ} (p : compare m a b e l h C)
    (zn : 0 ≤ z) (zl : l ≤ z) (zh : z ≤ h) :
    0 < (m+1)^2-z^2-a*e ∧ lambda m z a b ≤ ((m+1)^2-z^2-a*e)*C := by
  let u := (m+1)^2-h^2-(a+b)*(m+1)-C
  let v := (a-b)/2*(m^2+3*m+1+h^2)
  let t := ((m+1)^2-a*e)*C-(a+b)/2*m*(m+1)
  obtain ⟨ba,s,pu,d⟩ := p
  have q : v*z-u*z^2 ≤ t := by
    rcases (show v^2 ≤ 4*u*t ∨ (v ≤ 2*u*l ∧ v*l-u*l^2 ≤ t) from d) with g|⟨g,j⟩
    · apply le_of_mul_le_mul_left _ (show 0 < 4*u by exact mul_pos (by norm_num) pu)
      linarith only [g,sq_nonneg (v-2*u*z)]
    · nlinarith only [j,mul_le_mul_of_nonneg_right g (sub_nonneg.mpr zl),
        mul_nonneg (le_of_lt (show 0 < u from pu)) (sq_nonneg (z-l))]
  have y : z^2 ≤ h^2 := by gcongr
  refine ⟨by linarith,?_⟩
  unfold lambda
  unfold v u t at q
  linarith only [q,mul_le_mul_of_nonneg_right y (sq_nonneg z),
    mul_le_mul_of_nonneg_right y (mul_nonneg (sub_nonneg.mpr ba) zn)]

def goodNum (m M A B E X Y N K : ℕ) :=
  1000 < X ∧ 1000 < Y ∧ 1000*((m+1)/2) ≤ M ∧
  test (m/2) ((m+1)/2) M 1 A X N ∧
  test (m/2) ((m+1)/2) M 1 B Y K ∧
  test ((m+1)/2-1) (m/2) M 0 E Y N

instance (m M A B E X Y N K : ℕ) : Decidable (goodNum m M A B E X Y N K) := by
  unfold goodNum;infer_instance

def goodReal (m M A B E X Y N K L H : ℕ) (η C : ℝ) :=
  let l := scaled L
  let h := scaled H
  let a := scaled A
  let b := scaled B
  let e := scaled E
  T m = scaled M ∧
  m+1-l ≤ scaled X ∧ m+1+h ≤ scaled Y ∧
  m-scaled M+h ≤ N+1 ∧ m-scaled M-l ≤ K+1 ∧
  0 ≤ η ∧ η*(m+1-l) ≤ a ∧ η*(m+1+h) ≤ b ∧ compare m a b e l h C

def chart (m : ℕ) (z η C : ℝ) :=
  ∃ M A B E X Y N K L H, scaled L ≤ z ∧ z ≤ scaled H ∧ goodNum m M A B E X Y N K ∧
    goodReal m M A B E X Y N K L H η C

lemma from_chart {D : Graph V} {b : Bool} {η C : ℝ} (zn : 0 ≤ D.s b)
    (ok : chart D.m (D.s b) η C) : D.G + η*D.R < C := by
  obtain ⟨M,A,B,E,X,Y,N,K,L,H,zl,zh,⟨px,py,mm,oa,ob,ec⟩,r⟩ := ok
  obtain ⟨mt,l,h,u,v,ep,sl,sr,q⟩ := r
  have pos := D.Wpos b
  have neg := D.Wplus b
  have x1 : 1 < (D.m:ℝ)+1-D.s b := by linarith [D.slt b,D.M1]
  have x2 : 1 < (D.m:ℝ)+1-D.s (!b) := by linarith [D.slt (!b),D.M1]
  have ha : D.Odd b (scaled A) := by
    unfold Odd Graph.M Graph.r Graph.h
    rw [mt]
    apply test_fits px _ x1 _ _ oa <;> first | linarith | omega
  have hb : D.Odd (!b) (scaled B) := by
    unfold Odd Graph.M Graph.r Graph.h
    rw [mt]
    apply test_fits py _ x2 _ _ ob <;> first | linarith [D.sflip b] | omega
  have he (y : Bool) (le : -scaled H ≤ D.s y) (lt : D.s y ≤ scaled H) : D.EvenSide y (scaled E) := by
    unfold EvenSide Graph.M Graph.r Graph.h
    rw [mt]
    apply test_fits py _ _ _ _ ec <;> first | linarith [D.slt y,D.M1] | omega
  have yy := he b (by linarith) zh
  have zz := he (!b) (by linarith [D.sflip b]) (by linarith [D.sflip b])
  have an : 0 ≤ scaled A := by unfold scaled;positivity
  have bn : 0 ≤ scaled B := by unfold scaled;positivity
  have en : 0 ≤ scaled E := by unfold scaled;positivity
  have ba : scaled B ≤ scaled A := q.1
  have g := primary an bn en en ep ha hb yy zz le_rfl (mul_le_mul_of_nonneg_right ba en)
    ((mul_le_mul_of_nonneg_left (by unfold W;linarith) ep).trans sl)
    ((mul_le_mul_of_nonneg_left (by unfold W;linarith) ep).trans sr)
  have d := parabolic q zn zl zh
  exact lt_of_mul_lt_mul_left (g.trans_le d.2) d.1.le

end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma upper4 (hm : D.m = 4) (zp : 0 ≤ D.s b) : D.G + 0.09*D.R < 0.52 := by
  have lt := D.slt b
  apply from_chart zp
  unfold M at lt
  rw [hm] at lt ⊢
  · refine ⟨2618,619,619,810,5000,6382,2,1,0,1382, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]

lemma upper6 (hm : D.m = 6) (zp : 0 ≤ D.s b) : D.G + 0.098*D.R < 0.745 := by
  have lt := D.slt b
  apply from_chart zp
  unfold M at lt
  rw [hm] at lt ⊢
  · refine ⟨4340,855,855,815,7000,8660,40,40,0,1660, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

def boundary (m : ℕ) := (T m - (m/2:ℕ))*(T m - ((m+1)/2:ℕ))/(T m-1)

set_option maxHeartbeats 1600000 in
lemma check7 (z : ℝ) (zp : 0 ≤ z) (lt : z < (7:ℝ) - T 7) :
    chart 7 z 0 (boundary 7) := by
  unfold boundary
  by_cases z7 : z ≤ 324/1000
  · refine ⟨5324,646,646,861,8000,8324,1,1,0,324, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · simpa [scaled] using z7
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨5324,984,646,861,7676,9676,3,1,324,1676, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using (lt_of_not_ge z7).le
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]

set_option maxHeartbeats 30000000 in
lemma checks {m : ℕ} (p : 8 ≤ m) (l : m < 32) (z : ℝ) (zp : 0 ≤ z) (lt : z < m - T m) :
    chart m z 0 (boundary m) := by
  unfold boundary
  interval_cases m
  · refine ⟨6210,1093,935,1038,9000,10790,40,1,0,1790, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨7160,1207,633,1128,10000,11840,40,1,0,1840, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨8000,1319,1000,1278,11000,13000,40,1,0,2000, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨8800,1475,1300,1402,12000,14200,40,2,0,2200, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨9600,1615,1521,1561,13000,15400,40,2,0,2400, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨10440,1756,1419,1696,14000,16560,40,2,0,2560, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨11300,1871,1662,1838,15000,17700,40,2,0,2700, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨12150,1999,1496,1959,16000,18850,40,2,0,2850, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨13000,2131,1776,2094,17000,20000,40,2,0,3000, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨13740,2295,2056,2251,18000,21260,40,3,0,3260, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨14640,2406,2250,2383,19000,22360,40,3,0,3360, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨15550,2522,2146,2495,20000,23450,40,3,0,3450, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨16500,2622,2352,2607,21000,24500,40,3,0,3500, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨17400,2750,2212,2717,22000,25600,40,3,0,3600, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨18300,2866,2452,2846,23000,26700,40,3,0,3700, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨19200,2988,2280,2965,24000,27800,40,3,0,3800, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨20100,3100,2540,3092,25000,28900,40,3,0,3900, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨21000,3221,2338,3208,26000,30000,40,3,0,4000, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨22000,3319,2594,3307,27000,31000,40,3,0,4000, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨22950,3433,2839,3413,28000,32050,40,4,0,4050, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨23800,3559,3077,3553,29000,33200,40,4,0,4200, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨24650,3689,2945,3684,30000,34350,40,4,0,4350, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨25500,3814,3198,3819,31000,35500,40,4,0,4500, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]
  · refine ⟨26350,3949,3040,3945,32000,36650,40,4,0,4650, ?_, ?_, by decide +kernel, ?_⟩
    · simpa [scaled] using zp
    · norm_num [scaled,T] at lt ⊢;linarith
    · norm_num [goodReal,scaled,T,compare]

lemma medium (p : 7 ≤ D.m) (l : D.m < 32) (zp : 0 ≤ D.s b) : False := by
  have k : chart D.m (D.s b) 0 D.limit := by
    change chart D.m (D.s b) 0 (boundary D.m)
    have lt := D.slt b
    unfold M at lt
    by_cases e : D.m = 7
    · rw [e] at lt ⊢
      exact check7 _ zp lt
    exact checks (by omega) l _ zp lt
  linarith only [D.lower,from_chart zp k]
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

def slope (D : Graph V) (b : Bool) := 0.132*D.m+0.45*D.s b
lemma asymptotic (h : 32 ≤ D.m) : D.M = 0.85*D.m := by rw [M,table_large h];ring
lemma skew (h : 32 ≤ D.m) (b : Bool) : -0.15*D.m ≤ D.s b ∧ D.s b ≤ 0.15*D.m := by
  have t := D.slt (!b)
  rw [D.sflip] at t
  constructor <;> linarith [D.slt b,asymptotic h]
lemma slope_range (h : 32 ≤ D.m) (b : Bool) :
    0 ≤ D.slope b ∧ D.slope b ≤ 0.20*D.m := by
  obtain ⟨a,c⟩ := skew h b
  unfold slope
  constructor <;> linarith [D.mreal]

lemma gaussian {m s j : ℝ} (l : 0 ≤ j) (mn : 0 ≤ m) (k : j ≤ 0.15*m+s) :
    j*(m-j) ≤ 2*(0.132*m+0.45*s)*(0.334*m+j) := by
  have g : 0.0645*m+0.45*j ≤ 0.132*m+0.45*s := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ 0.334*m+j by linarith),
    sq_nonneg (4750*j-713*m),sq_nonneg m]
lemma small_gaussian {m j : ℝ} (mn : 0 ≤ m) (k : j ≤ 0.3*m) :
    j*(m-j) ≤ 2*(0.18*m)*(0.303*m+j) := by
  nlinarith only [sq_nonneg (j-0.3*m),sq_nonneg m,mul_le_mul_of_nonneg_right k mn]

lemma asym_bound {t k : ℕ} (hm : 32 ≤ D.m) (b : Bool) (ht : 2 ≤ t) (th : t ≤ D.h)
    (kh : k ≤ D.h) :
    pay D.m D.M (D.s b) k t ≤ D.slope b*(D.M+1-t) ∧
    pay D.m D.M (D.s b) k t ≤ 0.18*D.m*(D.M+0-t) := by
  have m : (32:ℝ) ≤ D.m := by exact_mod_cast hm
  have e := asymptotic hm
  have u : (k:ℝ) ≤ D.h := by exact_mod_cast kh
  have tM : (t:ℝ) < D.M := (show (t:ℝ) ≤ D.h by exact_mod_cast th).trans_lt D.hp
  have a := (slope_range hm b).1
  have d : 0 ≤ 0.18*(D.m:ℝ) := by linarith
  have z : (0:ℝ) ≤ D.slope b*(D.M+1-t) ∧ 0 ≤ 0.18*D.m*(D.M+0-t) :=
    ⟨mul_nonneg a (by linarith),mul_nonneg d (by linarith)⟩
  rw [pay]
  split
  · rename_i hc
    by_cases tk : t ≤ k
    · have r : (t:ℝ) ≤ k := by exact_mod_cast tk
      let j : ℝ := k-t+1
      have jp : 0 ≤ j := by unfold j;linarith
      have c : j ≤ 0.15*D.m + D.s b := by unfold j;linarith
      have h2 : 2*(D.h:ℝ) ≤ D.m+1 := by linarith [D.halves.1,D.halves.2.2]
      have b1 : 0.334*D.m + j ≤ D.M+1-t := by unfold j;linarith
      have b2 : 0.303*D.m + j ≤ D.M+0-t := by unfold j;linarith
      have f := cost_cap (show 1 < (D.m:ℝ)+1-D.s b by linarith [D.slt b,D.M1]) ht tk
      have v := f.trans (mul_le_mul_of_nonneg_left (show 2*(k:ℝ)-j-1 ≤ D.m-j by linarith) jp)
      have m0 : (0:ℝ) ≤ D.m := by linarith
      have α := gaussian jp m0 c
      have β := small_gaussian m0 (show j ≤ 0.3*D.m by linarith [(skew hm b).2])
      unfold slope at *
      constructor
      · linarith only [v,α,mul_le_mul_of_nonneg_left b1 a]
      · linarith only [v,β,mul_le_mul_of_nonneg_left b2 d]
    · rw [cost,Ico_eq_empty_of_le (show k ≤ t-1 by omega),sum_empty]
      exact z
  · exact z

lemma large_odd (hm : 32 ≤ D.m) (b : Bool) : D.Odd b (D.slope b) := by
  intro t a c
  have h := D.mid
  linarith only [(asym_bound (k := D.r) hm b a c (by omega)).1,(asym_bound hm b a c le_rfl).1]
lemma large_even (hm : 32 ≤ D.m) (b : Bool) : D.EvenSide b (0.18*D.m) := by
  intro t a c
  have h := D.mid
  have y : t ≤ D.h := by omega
  linarith only [(asym_bound (k := D.h-1) hm b a y (by omega)).2,
    (asym_bound (k := D.r) hm b a y (by omega)).2]
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma comparison {m z : ℝ} (mp : 0 < m) (l : -0.15*m ≤ z) (h : z ≤ 0.15*m) :
    0 < (m+1)^2-z^2-0.036*m^2 ∧
    lambda m z (0.132*m+0.45*z) (0.132*m+0.45*(-z)) ≤
      ((m+1)^2-z^2-0.036*m^2)*(0.14*m) := by
  have c : z^2 ≤ 0.0225*m^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]
  constructor
  · nlinarith
  unfold lambda
  linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg z),sq_nonneg z,mp,sq_nonneg m,
    pow_pos mp 3,mul_nonneg mp.le (sq_nonneg z),mul_nonneg (sq_nonneg m) (sq_nonneg z)]

lemma impossible_large (hm : 32 ≤ D.m) : False := by
  have en : 0 ≤ 0.18*(D.m:ℝ) := by positivity
  have g (b : Bool) : D.slope b*(0.18*D.m) ≤ 0.036*(D.m:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (slope_range hm b).2 en).trans (by ring_nf;exact le_rfl)
  have l := primary (slope_range hm true).1 (slope_range hm (!true)).1 en en (le_refl 0)
    (large_odd hm true) (large_odd hm (!true)) (large_even hm true) (large_even hm (!true))
    (g true) (g (!true)) (by simpa using (slope_range hm true).1)
      (by simpa using (slope_range hm (!true)).1)
  unfold slope W at l
  rw [D.sflip,zero_mul,add_zero] at l
  have p := comparison (by linarith [D.mreal] : 0 < (D.m:ℝ)) (skew hm true).1 (skew hm true).2
  exact (l.trans_le p.2).not_ge (mul_le_mul_of_nonneg_left ((lim_large hm).le.trans D.lower) p.1.le)

lemma cases_left (D : Graph V) : (D.m = 4 ∧ D.G+0.09*D.R < 0.52) ∨
    (D.m = 6 ∧ D.G+0.098*D.R < 0.745) := by
  obtain ⟨b,z⟩ : ∃ b, 0 ≤ D.s b := by
    rcases le_total 0 (D.s true) with a|a
    · exact ⟨true,a⟩
    · exact ⟨!true,by rw [D.sflip];linarith⟩
  have h := D.large
  by_cases a : D.m = 4
  · exact Or.inl ⟨a,upper4 a z⟩
  by_cases c : D.m = 6
  · exact Or.inr ⟨c,upper6 c z⟩
  rcases lt_or_ge D.m 32 with l|l
  · exact (medium (by omega) l z).elim
  · exact (impossible_large l).elim
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

def bad (D : Graph V) (q : ℕ) := univ.filter fun x => D.C x q < q
def short (D : Graph V) (q : ℕ) (x : V) := max ((q:ℝ)-D.lastMass x q (D.bad q)) 0
def I (D : Graph V) (q : ℕ) := D.avg (univ \ D.bad q) (D.short q)
def pred (D : Graph V) (q : ℕ) := D.w (D.predSet (D.bad q))
def remain (D : Graph V) (q : ℕ) := D.w (univ \ D.bad q)
def high (D : Graph V) (q : ℕ) := univ.filter fun x => D.M ≤ D.C x q

lemma bad_mem : x ∈ D.bad q ↔ D.C x q < q := by simp [bad]
lemma mem_high : x ∈ D.high q ↔ D.M ≤ D.C x q := by simp [high]
lemma even_idx (e : D.m = 2*q) : D.r = q ∧ D.h = q := by unfold r h; omega
lemma half_idx (e : D.m = 2*q) : D.half q := Or.inl (even_idx e).1.symm
lemma equal_rad (e : D.m = 2*q) :
    D.P = D.gain q ∧ D.Q = D.gap q ∧
    D.EP = fun x => (D.egain (q-1) x + D.egain q x)/2 := by
  obtain ⟨a,b⟩ := even_idx e
  unfold P Q EP
  rw [a,b]
  exact ⟨funext fun _ => by ring,funext fun _ => by ring,rfl⟩
lemma pred_high (e : D.m = 2*q) : D.predSet (D.bad q) ⊆ D.high q := by
  have k := half_idx e
  obtain ⟨p,_,l,_⟩ := limits k
  intro x h
  obtain ⟨y,a,t⟩ := pred_iff.mp h
  exact mem_high.mpr ((rich k y (bad_mem.mp a)).trans (incoming t (by omega) l.le))

lemma high_mass (e : D.m = 2*q) : D.w (D.high q) ≤ D.G/(D.M-q) := by
  rw [le_div_iff₀ (sub_pos.mpr (limits (half_idx e)).2.2.2),← D.fixed]
  apply le_trans _ (D.av_up (subset_univ (D.high q)) D.P0)
  refine D.av_le fun x hx => ?_
  rw [(equal_rad e).1,gain]
  exact le_max_of_le_left (by linarith [mem_high.mp hx])
lemma pred_bound (e : D.m = 2*q) : D.pred q ≤ D.G/(D.M-q) :=
  (wle (pred_high e)).trans (high_mass e)
lemma remain_bound (v : D.pred q < 1) :
    2 ≤ D.remain q ∧ D.remain q < 2*(D.m:ℝ) - D.w (D.bad q) := by
  have eq : D.w (D.part true \ D.bad q) + D.w (D.part (!true) \ D.bad q) = D.remain q := by
    rw [remain,← D.wjoin ((D.apart true).mono sdiff_subset sdiff_subset),← union_sdiff_distrib,D.parts]
  constructor
  · rw [← eq];linarith [D.outside_one true v,D.outside_one (!true) v]
  · rw [remain,D.wsub (subset_univ _)]
    have n : D.w univ < 2*(D.m:ℝ) := D.total
    linarith
lemma I_lower (e : D.m = 2*q) :
    D.remain q * (2*D.m-D.remain q)/4 ≤ D.I q := by
  let S := D.bad q
  let F := D.part true \ S
  let H := D.part (!true) \ S
  have eq : F ∪ H = univ \ S := by unfold F H;rw [← union_sdiff_distrib,D.parts]
  have dj : Disjoint F H := (D.apart true).mono sdiff_subset sdiff_subset
  have l : D.remain q = D.w F + D.w H := by rw [← D.wjoin dj,eq];rfl
  have hq := (limits (half_idx e)).1
  have g := D.last_count true S (i := q) (j := q) (by omega) (by omega) (by omega)
  have y : D.avg (F ∪ H) (fun _ => (q:ℝ)) ≤
      D.avg (F ∪ H) (fun x => D.short q x + D.lastMass x q S) :=
    D.av_le fun x _ => sub_le_iff_le_add.mp (le_max_left ..)
  rw [D.fixed,D.wjoin dj,D.plus,D.av_union (fun x => D.lastMass x q S) dj,eq] at y
  change D.avg F _ + D.avg H _ ≤ D.w F * D.w H at g
  rw [l,e]
  push_cast
  change _ ≤ D.avg (univ \ S) (D.short q)
  linarith only [g,y,sq_nonneg (D.w F-D.w H)]

lemma I_upper (e : D.m = 2*q) {a : ℝ} (an : 0 ≤ a)
    (z : ∀ x, x ∉ D.bad q → D.C x q < D.M → D.short q x ≤ a*D.PO x) :
    D.I q ≤ q*(D.G/(D.M-q)) + a*D.R := by
  have v : D.I q ≤ D.avg univ (fun x => (if D.M ≤ D.C x q then (q:ℝ) else 0) + a*D.PO x) := by
    apply le_trans _ (D.av_up (show univ \ D.bad q ⊆ univ from sdiff_subset) (fun x => add_nonneg
      (by split <;> positivity) (mul_nonneg an (D.PO0 x))))
    refine D.av_le fun x hx => ?_
    split
    · have b : 0 ≤ D.lastMass x q (D.bad q) := D.wnn _
      have k := mul_nonneg an (D.PO0 x)
      exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) q])
    · rename_i h
      rw [zero_add]
      exact z x (mem_sdiff.mp hx).2 (lt_of_not_ge h)
  rw [D.plus,D.av_const_where,D.times,mul_comm (a := D.w _)] at v
  exact v.trans (add_le_add (mul_le_mul_of_nonneg_left (high_mass e) (Nat.cast_nonneg _)) le_rfl)
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma local_gap (e : D.m = 2*q) (x : V) (d : D.C x q < q) :
    ∃ t, 2 ≤ t ∧ t ≤ q ∧
      (D.W-D.s (D.c x))*D.gap q x ≤ pay D.m D.M (D.s (D.c x)) q t := by
  have k := D.Cdual x
  obtain ⟨l,r⟩ := even_idx e
  obtain ⟨t,⟨a,b⟩,c,u⟩ := first_light (D.C1 x) (by have := D.m4;omega) d
  exact ⟨t,a,c,k.charge_gap (by omega) (by omega) a (k.thin t a (by omega) b).1 u⟩

lemma tiny {a : ℝ} (e : D.m = 2*q) (m : D.m ≤ 6)
    (z : ∀ t, 2 ≤ t → t ≤ q → (bank 9000 40 q t:ℝ) ≤ 1000000*a)
    (x : V) (d : D.C x q < q) :
    (D.W-|D.s true|)*D.gap q x ≤ a := by
  have M : D.m-D.M < 2 := by
    have u := D.large
    rcases u with l|l
    · norm_num [Graph.M,l,T]
    have h : D.m = 6 := by omega
    have k : D.M = 4.34 := by norm_num [Graph.M,h,T]
    linarith [show (D.m:ℝ) = 6 by exact_mod_cast h]
  obtain ⟨t,ht,tq,r⟩ := local_gap e x d
  have sl := D.slt (!(D.c x))
  rw [D.sflip] at sl
  have u := D.slt (D.c x)
  have m' : (D.m:ℝ) ≤ 6 := by exact_mod_cast m
  have k := bank_bound (x := 9000) (N := 40) (M := D.M) (s := D.s (D.c x)) (m := D.m)
    (q := q) (t := t) (by decide) (by norm_num [scaled];linarith)
    (by linarith [D.M1]) (by norm_num;linarith)
  have l : D.s (D.c x) ≤ |D.s true| := by
    cases D.c x
    · exact (show D.s false = -D.s true from D.sflip true).trans_le (neg_le_abs _)
    · exact le_abs_self _
  have v : 0 ≤ D.gap q x := le_max_right ..
  apply le_trans _ (show (D.W-D.s (D.c x))*D.gap q x ≤ a by linarith only [k,z t ht tq,r])
  exact mul_le_mul_of_nonneg_right (by linarith) v

lemma few_bound {a : ℝ} (e : D.m = 2*q)
    (bound : ∀ x, D.C x q < q → (D.W-|D.s true|)*D.gap q x ≤ a) :
    (D.W-|D.s true|)*(D.limit+|D.s true|^2) < D.w (D.bad q)*a := by
  have wp : 0 < D.W-|D.s true| := by
    rcases le_or_gt 0 (D.s true) with l|l
    · rw [abs_of_nonneg l]; exact D.Wpos _
    · rw [abs_of_neg l,sub_neg_eq_add];exact D.Wplus _
  have eq : D.limit+|D.s true|^2 < D.avg univ D.Q := by
    rw [sq_abs]
    linarith [D.lower,D.PQ true]
  apply (mul_lt_mul_of_pos_left eq wp).trans_le
  rw [← D.times,bad,← D.av_const_where]
  refine D.av_le fun x _ => ?_
  rw [(equal_rad e).2.1]
  split
  · exact bound x (by assumption)
  · rename_i n
    rw [gap,max_eq_right (by linarith : (q:ℝ)-D.C x q ≤ 0),mul_zero]

lemma many4 (e : D.m = 4) : 1.15 < D.w (D.bad 2) := by
  have y : D.M = 2.618 := by norm_num [M,e,T]
  have l : 0.236 ≤ D.limit := by norm_num [limit,r,h,e,y]
  have k := few_bound (a := 1) (q := 2) e (tiny e (by omega)
    (by intro t a b; interval_cases t; norm_num [show bank 9000 40 2 2 = 1000000 by decide +kernel]))
  have c : |D.s true| < 1.4 := abs_lt.mpr (by
    have p := D.slt (!true)
    rw [D.sflip] at p
    constructor <;> linarith [D.slt true,show (D.m:ℝ) = 4 by exact_mod_cast e])
  have u : D.W = 5 := by norm_num [W,e]
  rw [u] at k
  nlinarith only [k,mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ 5-|D.s true|),
    mul_nonneg (sub_nonneg.mpr c.le) (sq_nonneg |D.s true|),sq_nonneg (7200*|D.s true|-236)]

lemma many6 (e : D.m = 6) : 4/3 < D.w (D.bad 3) := by
  have y : D.M = 4.34 := by norm_num [M,e,T]
  have l : 0.537 ≤ D.limit := by norm_num [limit,r,h,e,y]
  have k := few_bound (a := 2.8) (q := 3) e (tiny e (by omega)
    (by intro t a b; interval_cases t <;> norm_num [show bank 9000 40 3 2 = 2800000 by decide +kernel,
      show bank 9000 40 3 3 = 2000000 by decide +kernel]))
  have c : |D.s true| < 2 := abs_lt.mpr (by
    have p := D.slt (!true)
    rw [D.sflip] at p
    constructor <;> linarith [D.slt true,show (D.m:ℝ) = 6 by exact_mod_cast e])
  have u : D.W = 7 := by norm_num [W,e]
  rw [u] at k
  nlinarith only [k,mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ 7-|D.s true|),
    mul_nonneg (sub_nonneg.mpr c.le) (sq_nonneg |D.s true|),sq_nonneg (10000*|D.s true|-537)]
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma not_pred (e : D.m = 2*q) (k : D.C x q < D.M) : x ∉ D.predSet (D.bad q) :=
  fun a => k.not_ge (mem_high.mp (pred_high e a))
lemma full_first (e : D.m = 2*q) (k : D.C x q < D.M) :
    D.lastMass x 1 (D.bad q) = D.C x 1 := by
  unfold lastMass C
  congr 1
  ext y
  refine ⟨fun a => (mem_sdiff.mp a).1,fun a => mem_sdiff.mpr ⟨a,?_⟩⟩
  obtain ⟨_,j,p,l,f,h0,h1,u⟩ := memB.mp (memC.mp a).1
  have edge := u 0 (by omega)
  rw [h0,show 0+1=j by omega,h1] at edge
  exact off (not_pred e k) edge
lemma safe (D : Graph V) (x : V) (q i : ℕ) :
    D.blocked x i (D.bad q) ≤ D.pred q := wle inter_subset_right
lemma po_bound (e : D.m = 2*q) (n : x ∉ D.bad q) (k : D.C x q < D.M) :
    D.Y x (q-1) - ((q:ℝ)-1) ≤ D.PO x := by
  obtain ⟨a,b,c⟩ := equal_rad e
  have l : D.Q x = 0 := by
    rw [b,gap,max_eq_right]
    exact sub_nonpos.mpr (le_of_not_gt (mt bad_mem.mpr n))
  have f := limits (half_idx e)
  have g := riseY k (i := q-1) (j := q) (by omega) (by omega) le_rfl (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at g
  rw [PO,if_pos l,c]
  simp only [egain,Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_one]
  linarith only [g,le_max_left (D.Y x (q-1)-((q:ℝ)-1)) 0,le_max_left (D.Y x q-(q:ℝ)) 0]

lemma cut8 {w t a y M v : ℝ} (wt : w ≤ v) (vu : v < 1) (tn : 0 ≤ t) (al : 1 ≤ a)
    (ml : 2 ≤ M) (d : 0 < 2-(a+t)) (p : M*(1-w) ≤ y-w)
    (b : 8 ≤ (y-w)/(1-w)+a/(1-t)) :
    6*(1-v)*(2-(a+t)) ≤ y-1 := by
  let r := (y-1)/(1-w)
  have wp : 0 < 1-w := by linarith
  have tp : 0 < 1-t := by linarith
  have re : r*(1-w) = y-1 := div_mul_cancel₀ _ wp.ne'
  have rl : 1 ≤ r := by
    apply (le_div_iff₀ wp).mpr
    linarith only [mul_le_mul_of_nonneg_right ml wp.le,p]
  have eq : (y-w)/(1-w) = 1+r := by
    apply (div_eq_iff wp.ne').mpr
    linarith
  rw [eq] at b
  have e : (7-r)*(2-(a+t)) ≤ 1 := by
    have h := (le_div_iff₀ tp).mp (show 7-r ≤ a/(1-t) by linarith)
    have l := mul_le_mul_of_nonneg_right h d.le
    apply le_of_mul_le_mul_right _ tp
    linarith only [l,mul_nonneg (sub_nonneg.mpr al) (show 0 ≤ a+t-1 by linarith)]
  have k : 6*(2-(a+t)) ≤ r := by
    rcases le_total 6 r with h|h
    · linarith
    have f : 6 ≤ r*(7-r) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right f d.le,mul_le_mul_of_nonneg_left e
      (by linarith : 0 ≤ r)]
  linarith only [mul_le_mul_of_nonneg_right k wp.le,mul_le_mul_of_nonneg_right wt d.le,re]

lemma short4 (e : D.m = 4) (v : ℝ) (u : D.pred 2 ≤ v) (l : v < 1) (x : V)
    (n : x ∉ D.bad 2) (k : D.C x 2 < D.M) :
    D.short 2 x ≤ 1/(6*(1-v))*D.PO x := by
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by linarith)]
  let t := D.riseLoss x 1 (D.bad 2)
  have a := D.C1 x
  have b : 0 ≤ t := D.wnn _
  have f := po_bound (q := 2) e n k
  norm_num at f
  rw [short,D.last_step x (D.bad 2) (by decide : 1 ≤ 2)]
  change max ((2:ℕ)- (D.lastMass x 1 (D.bad 2)+t) : ℝ) 0 * _ ≤ _
  rw [full_first e k]
  push_cast
  by_cases h : 0 < 2-(D.C x 1+t)
  · rw [max_eq_left h.le,mul_comm]
    have m := (D.safe x 2 1).trans u
    obtain ⟨p,q⟩ := D.projection x (D.bad 2) (i := 1) le_rfl (by omega) (m.trans_lt l)
      (show t < 1 by linarith)
    rw [e] at q
    norm_num at q
    exact (cut8 m l b a (by norm_num [M,e,T]) h p q).trans (by linarith)
  · rw [max_eq_right (le_of_not_gt h),zero_mul];exact D.PO0 x
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

namespace Graph
variable {D : Graph V} {x y z : V} {H J F : Finset V} {i j q : ℕ} {b : Bool}

lemma short6 (e : D.m = 6) (v : ℝ) (u : D.pred 3 ≤ v) (l : v < 1)
    (a : 2 < D.M-(D.M-1)*v) (b : D.M-(D.M-1)*v ≤ 3) (x : V)
    (n : x ∉ D.bad 3) (k : D.C x 3 < D.M) :
    D.short 3 x ≤ 1/(D.M-(D.M-1)*v-2)*D.PO x := by
  let t := D.riseLoss x 1 (D.bad 3)
  let s := D.riseLoss x 2 (D.bad 3)
  have tn : 0 ≤ t := D.wnn _
  have sn : 0 ≤ s := D.wnn _
  have f := po_bound (q := 3) e n k
  norm_num at f
  have r := riseY k (i := 1) (j := 2) le_rfl (by decide) (by decide) (by omega)
  push_cast at r
  have c := D.C1 x
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by linarith),short,
    D.last_step x (D.bad 3) (by decide : 1 ≤ 3)]
  change max ((3:ℕ)-(D.lastMass x 2 (D.bad 3)+s) : ℝ) 0 * _ ≤ _
  rw [D.last_step x (D.bad 3) (by decide : 1 ≤ 2)]
  change max ((3:ℕ)-(D.lastMass x 1 (D.bad 3)+t+s) : ℝ) 0 * _ ≤ _
  rw [full_first e k]
  push_cast
  by_cases h : t < 1
  · have z := D.reduced x (D.bad 3) (i := 1) le_rfl (by omega) ((D.safe x 3 1).trans u) l h
    have m : max (3-(D.C x 1+t+s)) 0 ≤ 2 := max_le (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_right m (by linarith)).trans (by linarith)
  · by_cases j : s < 1
    · have z := D.reduced x (D.bad 3) (i := 2) (by decide) (by omega) ((D.safe x 3 2).trans u) l j
      have m : max (3-(D.C x 1+t+s)) 0 ≤ 1 := max_le (by linarith) (by norm_num)
      exact (mul_le_mul_of_nonneg_right m (by linarith)).trans (by linarith)
    · rw [max_eq_right (by linarith),zero_mul];exact D.PO0 x

lemma collapse4 (e : D.m = 4) (c : D.G+0.09*D.R < 0.52) : False := by
  have h : D.M = 2.618 := by norm_num [M,e,T]
  let v := D.G/0.618
  have vs : D.G = 0.618*v := by unfold v;ring
  have l : v < 1 := by linarith [D.R0]
  have vb : D.pred 2 ≤ v := by
    have p := pred_bound (q := 2) e
    rw [h] at p
    norm_num at p
    unfold v;norm_num;linarith
  have j := D.I_upper (q := 2) e (by positivity) (D.short4 e v vb l)
  rw [h] at j
  have y : 1.95 < D.I 2 := by
    obtain ⟨p,q⟩ := remain_bound (vb.trans_lt l)
    have k := I_lower (q := 2) e
    rw [e] at k q
    push_cast at k q
    have d : D.remain 2 < 6.85 := by linarith [many4 e]
    nlinarith only [k,mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr d.le)]
  have z : 1.95-2*v < D.R/(6*(1-v)) := by
    rw [div_mul_eq_mul_div,one_mul] at j
    norm_num at j
    linarith
  have g := (lt_div_iff₀ (by linarith : 0 < 6*(1-v))).mp z
  linarith only [g,c,vs,sq_nonneg (2160*v-1515)]

lemma collapse6 (e : D.m = 6) (c : D.G+0.098*D.R < 0.745) : False := by
  have h : D.M = 4.34 := by norm_num [M,e,T]
  let v := D.G/1.34
  have vs : D.G = 1.34*v := by unfold v;ring
  have l : v < 1 := by linarith [D.R0]
  have g : D.limit = 1.34^2 / 3.34 := by norm_num [limit,r,Graph.h,e,h]
  have lb : 1.34 ≤ 3.34*v := by linarith [D.lower]
  have a : 2 < D.M-(D.M-1)*v := by rw [h];linarith [D.R0]
  have b : D.M-(D.M-1)*v ≤ 3 := by rw [h];linarith
  have vb : D.pred 3 ≤ v := by
    have p := pred_bound (q := 3) e
    rw [h] at p
    norm_num at p
    unfold v;norm_num;linarith
  have j := D.I_upper (q := 3) e (one_div_pos.mpr (sub_pos.mpr a)).le (D.short6 e v vb l a b)
  rw [h] at j
  have y : 32/9 < D.I 3 := by
    obtain ⟨p,q⟩ := remain_bound (vb.trans_lt l)
    have k := I_lower (q := 3) e
    rw [e] at k q
    push_cast at k q
    have d : D.remain 3 < 32/3 := by linarith [many6 e]
    have prod := mul_pos (sub_pos.mpr d) (show 0 < D.remain 3-4/3 by linarith)
    nlinarith only [k,prod]
  have z : 32/9-3*v < D.R/(2.34-3.34*v) := by
    rw [div_mul_eq_mul_div,one_mul] at j
    norm_num at j ⊢
    rw [show 217/50-167/50*v-2 = 117/50-167/50*v by ring] at j
    linarith
  rw [h] at a
  have k := (lt_div_iff₀ (by linarith : 0 < 2.34-3.34*v)).mp z
  linarith only [k,c,vs,lb,sq_nonneg (3.34*v-1.34)]
end Graph
end BCH
end

open Finset
open scoped Classical
noncomputable section
namespace BCH
open Girth
variable {V : Type} [Fintype V] [Nonempty V]

lemma weighted (m : ℕ) (mp : 1 ≤ m) (n : ℕ) :
    ∀ (U : Type) [Fintype U] [Nonempty U], Fintype.card U = n →
    ∀ (A : U → U → Prop) (c : U → Bool) (μ : U → ℝ),
    (∀ v, ¬ A v v) → (∀ x y, A x y → c x ≠ c y) → (∀ x, 0 < μ x) →
    (∀ x, 1 ≤ ∑ y ∈ univ.filter (A x), μ y) →
    (∀ k, 2 ≤ k → k < 2*m → ¬Circuit A k) →
    2*(m:ℝ) ≤ ∑ v, μ v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ card A c μ ir bip pos out cyc
    by_cases s : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5
    · exact Conjectures.CaccettaHaggkvist.BipartiteProjectionThinLayersAndGirthTen.1
        U A c μ m ir bip pos out s cyc
    by_contra! low
    have induced (F : Finset U) (ne : F.Nonempty) (pr : F ≠ univ) (ν : U → ℝ)
        (vp : ∀ x ∈ F, 0 < ν x)
        (vo : ∀ x ∈ F, 1 ≤ ∑ y ∈ univ.filter (A x) ∩ F, ν y) :
        2*(m:ℝ) ≤ ∑ x ∈ F, ν x := by
      haveI : Nonempty F := by obtain ⟨x,hx⟩ := ne;exact ⟨⟨x,hx⟩⟩
      have l : Fintype.card F < n := by
        rw [← card,Fintype.card_coe]
        exact card_lt_card (ssubset_univ_iff.mpr pr)
      rw [sum_subtype F (p := (· ∈ F)) (fun _ => Iff.rfl)]
      apply ih _ l F rfl (fun x y => A x y) (fun x => c x) (fun x => ν x)
        (fun x => ir x) (fun x y => bip x y) (fun x => vp x x.property)
      · intro x
        have a := vo x x.property
        rw [intersect,sum_filter,sum_subtype F (p := (· ∈ F)) (fun _ => Iff.rfl)] at a
        rw [sum_filter]
        exact a
      · rintro k p h ⟨f,w,t⟩
        exact cyc k p h ⟨fun i => (f i).val,fun _ _ e => w (Subtype.ext e),t⟩
    let D : Graph U := ⟨m,A,c,μ,by omega,bip,free_of ir cyc,pos,out,low,induced⟩
    rcases D.cases_left with ⟨e,g⟩|⟨e,g⟩
    · exact Graph.collapse4 e g
    · exact Graph.collapse6 e g

lemma shortest {A : V → V → Prop} {c : V → Bool} {μ : V → ℝ}
    (ir : ∀ v, ¬ A v v) (bip : ∀ x y, A x y → c x ≠ c y) (pos : ∀ x, 0 < μ x)
    (out : ∀ x, 1 ≤ ∑ y ∈ univ.filter (A x), μ y) :
    ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ (k:ℝ) ≤ ∑ v, μ v ∧ Circuit A k := by
  have existsC : ∃ k, 2 ≤ k ∧ Circuit A k := by
    by_contra! h
    have a : Free A (Fintype.card V + 1) := free_of ir fun k p _ => h k p
    have g (x : V) (_ : x ∈ univ) : ∃ y ∈ univ, A x y := by
      have ne : (univ.filter (A x)).Nonempty := by
        by_contra! e
        have l := out x
        norm_num [e] at l
      obtain ⟨y,f⟩ := ne
      exact ⟨y,mem_filter.mp f⟩
    have l := a.card univ univ_nonempty g
    simp at l
  let k := Nat.find existsC
  obtain ⟨p,v⟩ := Nat.find_spec existsC
  obtain ⟨x,w⟩ := circuit_walk (by omega) v
  have ev : Even k := Nat.even_iff.mpr ((walk_color bip w).mp rfl)
  refine ⟨k,p,ev,?_,v⟩
  have e : k = 2*(k/2) := by have := Nat.even_iff.mp ev;omega
  have h := weighted (k/2) (by omega) _ V rfl A c μ ir bip pos out
    (fun j a l f => Nat.find_min existsC (by change j < k; omega) ⟨a,f⟩)
  conv => lhs;rw [e]
  push_cast
  exact h
end BCH
end

open Girth Finset in
theorem Conjectures.CaccettaHaggkvist.FullBipartiteGirthAndSeymourSpirkl : (
by
  classical
  exact
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ (A : Rel) (f : V → Bool) (μ : V → ℝ) (m : ℕ),
        (∀ i, ¬ A i i) → (∀ u v, A u v → f u ≠ f v) →
        (∀ v, 0 < μ v) → (∀ v, 1 ≤ ∑ u ∈ Out A v, μ u) →
        1 ≤ m → (∀ k, 2 ≤ k → k < 2 * m → ¬ Cycle A k) →
        (2 * m : ℝ) ≤ ∑ v : V, μ v) ∧
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ (A : Rel) (f : V → Bool) (d : ℕ),
        (∀ i, ¬ A i i) → (∀ u v, A u v → f u ≠ f v) →
        0 < d → (∀ v, d ≤ (Out A v).card) →
        (∃ m : ℕ, 2 ≤ m ∧ Even m ∧ m * d ≤ Fintype.card V ∧ Cycle A m) ∧
        (∀ g : ℕ, 2 ≤ g → (∀ k, 2 ≤ k → k < g → ¬ Cycle A k) → g * d ≤ Fintype.card V)) ∧
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      ∀ (A : Rel) (f : V → Bool) (d1 d2 : ℕ),
        (∀ i, ¬ A i i) → (∀ u v, A u v → f u ≠ f v) →
        0 < d1 → 0 < d2 →
        (∀ v, f v = false → d1 ≤ (Out A v).card) →
        (∀ v, f v = true → d2 ≤ (Out A v).card) →
        ∃ m : ℕ, 2 ≤ m ∧ Even m ∧
          (m : ℝ) ≤ ((Finset.univ.filter (fun v => f v = false)).card : ℝ) / (d2 : ℝ) +
            ((Finset.univ.filter (fun v => f v = true)).card : ℝ) / (d1 : ℝ) ∧
          Cycle A m)
) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro V _ _ R O C A c μ m ir bip pos out p h
    exact BCH.weighted m p _ V rfl A c μ ir bip pos out h
  · intro V _ _ R O C A c d ir bip dp bound
    have g (x : V) : 1 ≤ ∑ _ ∈ O A x, (1:ℝ)/d := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast bound x
    obtain ⟨k,p,e,l,h⟩ := BCH.shortest ir bip (μ := fun _ => (1:ℝ)/d) (fun _ => by positivity) g
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),card_univ] at l
    have le : k*d ≤ Fintype.card V := by exact_mod_cast l
    refine ⟨⟨k,p,e,le,h⟩,?_⟩
    intro m _ no
    exact (Nat.mul_le_mul_right d (le_of_not_gt (fun t => no k p t h))).trans le
  · intro V _ _ R O C A c d1 d2 ir bip p q a b
    let μ := fun v => if c v = false then (1:ℝ)/d2 else 1/d1
    have pos (v : V) : 0 < μ v := by unfold μ;split <;> positivity
    have out (x : V) : 1 ≤ ∑ u ∈ O A x, μ u := by
      have f (y : V) (hy : y ∈ O A x) : c x ≠ c y := bip _ _ (mem_filter.mp hy).2
      cases e : c x
      · have eq : ∑ u ∈ O A x, μ u = ∑ _ ∈ O A x, (1:ℝ)/d1 :=
          sum_congr rfl fun y h => if_neg (fun t => f y h (e.trans t.symm))
        rw [eq,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast a x e
      · have eq : ∑ u ∈ O A x, μ u = ∑ _ ∈ O A x, (1:ℝ)/d2 := by
          refine sum_congr rfl fun y h => if_pos ?_
          have t := f y h
          cases z : c y <;> simp_all only [e,z,ne_eq,not_true_eq_false]
        rw [eq,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast b x e
    obtain ⟨m,mp,ev,le,k⟩ := BCH.shortest ir bip pos out
    refine ⟨m,mp,ev,le.trans_eq ?_,k⟩
    have g (v : V) : μ v = (if c v = false then (1:ℝ)/d2 else 0) +
        (if c v = true then (1:ℝ)/d1 else 0) := by cases h : c v <;> simp [μ,h]
    simp only [g,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
