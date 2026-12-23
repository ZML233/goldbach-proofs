import Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound

/- SPDX-License-Identifier: Apache-2.0

Returning walks and the weighted order bound for girths six to sixteen.

Based on Sections 3.3–3.6 of Jiangdong Ai, Gregory Gutin, Yiming Hao
and Xiangzhou Liu, arXiv:2612.37087. Uses the normalization, harmonic
growth inequality and certified rounding from the prerequisite module.

The proof works by support induction. A common inequality accounts for
walks returning both to ordinary layers and to an optimized neighborhood
at girth seven. The scalar arguments use rational quadratic certificates,
including a separating line at girth seven. Three sets of packet weights
give the third-layer estimate. For the final seven cases we prove strict
positivity at all four corners and interpolate in each coordinate.
-/

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

structure Core (V : Type) where
  m : ℕ
  A : V → V → Prop
  F : Finset V
  μ : V → ℝ
  m6 : 6 ≤ m
  m16 : m ≤ 16
  free : Free A m
  ne : F.Nonempty
  pos : ∀ v ∈ F, 0 < μ v
  out : ∀ v ∈ F, mass A F μ v = 1
  total : (∑ v ∈ F, μ v) < T m
  thin : ∀ H ⊂ F, H.Nonempty → ∀ d : ℝ, (∀ v ∈ H, d ≤ mass A H μ v) →
    T m * d ≤ ∑ v ∈ H, μ v

namespace Core
variable (D : Core V)

def t := T D.m
def lam := 1 - 1/D.t
def k := (D.m-1)/2
def K := D.m/2
def B (x : V) (i : ℕ) := ball D.A D.F x i
def w (H : Finset V) := ∑ u ∈ H, D.μ u
def M (x : V) (H : Finset V) := mass D.A H D.μ x
def dens (x : V) (H : Finset V) (i : ℕ) := D.w (D.B x i ∩ H)
def avg (H : Finset V) (g : V → ℝ) := ∑ u ∈ H, D.μ u * g u
def R (x : V) (H : Finset V) := (D.dens x H D.k + D.dens x H D.K)/2

lemma sum_k : D.k + D.K = D.m-1 := by unfold k K; omega
lemma small_k : 2 ≤ D.k ∧ D.k ≤ D.K ∧ D.K < D.m := by
  have := D.m6
  unfold k K
  omega
lemma t_lb : 4 ≤ D.t := by
  have m6 := D.m6
  have m16 := D.m16
  unfold t
  interval_cases D.m <;> norm_num [T]
lemma tp : 0 < D.t := by linarith [D.t_lb]
lemma lp : 0 < D.lam := by
  have a : 1/D.t < 1 := by rw [div_lt_iff₀ D.tp]; linarith [D.t_lb]
  unfold lam
  linarith
lemma irr (x : V) : ¬D.A x x := fun h => D.free x 1 (by decide) (by have := D.m6; omega) (edge h)

variable {D} {x y z : V} {H J L : Finset V} {i j : ℕ}

lemma Bsub (D : Core V) (x : V) (i : ℕ) : D.B x i ⊆ D.F := small
lemma inc (D : Core V) (x : V) (h : i ≤ j) : D.B x i ⊆ D.B x j := nested h
lemma move (h : y ∈ D.B x i) (hz : z ∈ D.F) (a : D.A y z) : z ∈ D.B x (i+1) :=
  propagate h (mem_filter.mpr ⟨hz,a⟩)
lemma append (h : y ∈ D.B x i) (k : z ∈ D.B y j) : z ∈ D.B x (i+j) := by
  obtain ⟨_,l,hl,li,f⟩ := mem_filter.mp h
  obtain ⟨hz,r,hr,rj,g⟩ := mem_filter.mp k
  exact mem_filter.mpr ⟨hz,l+r,by omega,by omega,f.comp g⟩
lemma Bone (D : Core V) (x : V) : D.B x 1 = D.F.filter (D.A x) := by
  ext y
  constructor
  · intro h
    obtain ⟨hy,n,hn,n1,f,hs,he,hf⟩ := mem_filter.mp h
    have e : n = 1 := by omega
    subst n
    exact mem_filter.mpr ⟨hy,by simpa [hs,he] using hf 0 hn⟩
  · intro h
    obtain ⟨hy,a⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hy,1,by decide,le_rfl,edge a⟩
lemma Bzero (D : Core V) (x : V) : D.B x 0 = ∅ := by ext v; simp [B,ball]
lemma one (h : x ∈ D.F) : D.w (D.B x 1) = 1 := by
  rw [D.Bone]
  exact D.out _ h
lemma Bproper (hx : x ∈ D.F) (hi : i < D.m) : D.B x i ⊂ D.F := proper D.free hx hi
lemma Bne (hx : x ∈ D.F) (hi : 1 ≤ i) : (D.B x i).Nonempty :=
  ball_ne D.pos (fun v hv => (D.out v hv).ge) hx hi

lemma wmono (sub : H ⊆ J) (fj : J ⊆ D.F) : D.w H ≤ D.w J :=
  sum_le_sum_of_subset_of_nonneg sub (fun v hv _ => (D.pos v (fj hv)).le)
lemma wpos (sub : H ⊆ D.F) (ne : H.Nonempty) : 0 < D.w H :=
  sum_pos (fun v hv => D.pos v (sub hv)) ne
lemma wnn (sub : H ⊆ D.F) : 0 ≤ D.w H :=
  sum_nonneg (fun v hv => (D.pos v (sub hv)).le)
lemma diff (D : Core V) (sub : H ⊆ J) : D.w (J \ H) = D.w J - D.w H :=
  sum_sdiff_eq_sub sub
lemma join (D : Core V) (dj : Disjoint H J) : D.w (H ∪ J) = D.w H + D.w J :=
  sum_union dj
lemma wempty (D : Core V) : D.w ∅ = 0 := by simp [w]

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y z : V} {H J L : Finset V} {i j : ℕ}

lemma dmono (D : Core V) (x : V) (H : Finset V) (le : i ≤ j) : D.dens x H i ≤ D.dens x H j :=
  wmono (inter_subset_inter (D.inc x le) (Subset.refl H)) (inter_subset_left.trans (D.Bsub x j))

lemma dnn (D : Core V) (x : V) (H : Finset V) (i : ℕ) : 0 ≤ D.dens x H i :=
  wnn (inter_subset_left.trans (D.Bsub x i))
lemma dcap (hf : H ⊆ D.F) (x : V) (i : ℕ) : D.dens x H i ≤ D.w H :=
  wmono inter_subset_right hf
lemma dfull (D : Core V) (x : V) (i : ℕ) : D.dens x D.F i = D.w (D.B x i) := by
  rw [dens,inter_eq_left.mpr (D.Bsub x i)]
lemma Rle (D : Core V) (x : V) (H : Finset V) : D.R x H ≤ D.dens x H D.K := by
  unfold R
  linarith [D.dmono x H D.small_k.2.1]
lemma dsum (D : Core V) (x : V) (i : ℕ) (dj : Disjoint H J) :
    D.dens x (H ∪ J) i = D.dens x H i + D.dens x J i := by
  unfold dens
  rw [inter_union_distrib_left,D.join (dj.mono inter_subset_right inter_subset_right)]
lemma Rsum (D : Core V) (x : V) (dj : Disjoint H J) :
    D.R x (H ∪ J) = D.R x H + D.R x J := by
  unfold R
  rw [D.dsum _ _ dj,D.dsum _ _ dj]
  ring
lemma avg_le (hf : H ⊆ D.F) {f g : V → ℝ} (le : ∀ u ∈ H, f u ≤ g u) :
    D.avg H f ≤ D.avg H g :=
  sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (le u hu) (D.pos u (hf hu)).le)
lemma avg_nn (hf : H ⊆ D.F) {f : V → ℝ} (le : ∀ u ∈ H, 0 ≤ f u) :
    0 ≤ D.avg H f :=
  sum_nonneg (fun u hu => mul_nonneg (D.pos u (hf hu)).le (le u hu))
lemma avg_eq (D : Core V) {f g : V → ℝ} (eq : ∀ u ∈ H, f u = g u) :
    D.avg H f = D.avg H g :=
  sum_congr rfl (fun u hu => congrArg (D.μ u * ·) (eq u hu))
lemma avg_add (D : Core V) (H : Finset V) (f g : V → ℝ) :
    D.avg H (fun v => f v + g v) = D.avg H f + D.avg H g := by
  simp only [avg,mul_add,sum_add_distrib]
lemma avg_sub (D : Core V) (H : Finset V) (f g : V → ℝ) :
    D.avg H (fun v => f v - g v) = D.avg H f - D.avg H g := by
  simp only [avg,mul_sub,sum_sub_distrib]
lemma avg_mul (D : Core V) (H : Finset V) (c : ℝ) (f : V → ℝ) :
    D.avg H (fun v => c * f v) = c * D.avg H f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma avg_const (D : Core V) (H : Finset V) (c : ℝ) :
    D.avg H (fun _ => c) = D.w H * c := by simp [avg,w,sum_mul]

lemma avg_flip (D : Core V) (H J : Finset V) (a : V → V → Prop) (g : V → ℝ) :
    D.avg H (fun u => D.avg (J.filter (a u)) g) =
    D.avg J (fun v => g v * D.w (H.filter fun u => a u v)) := by
  unfold avg w
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split <;> ring

lemma as_filter (D : Core V) (x : V) (H : Finset V) (i : ℕ) :
    D.dens x H i = D.w (H.filter fun v => v ∈ D.B x i) := by
  unfold dens
  congr 1
  ext y
  simp [and_comm]
lemma internal (hf : H ⊆ D.F) :
    D.avg H (fun u => D.R u H) ≤ D.w H ^ 2 / 2 := by
  have side : ∀ i u, D.μ u * D.dens u H i =
      ∑ v ∈ H, if v ∈ D.B u i then D.μ u * D.μ v else 0 := by
    intro i u
    rw [as_filter,← sum_filter,w,mul_sum]
  have main : D.avg H (fun u => D.dens u H D.k) + D.avg H (fun u => D.dens u H D.K)
      ≤ D.w H ^ 2 := by
    simp only [avg,side]
    rw [sum_comm (s := H) (t := H) (f := fun u v =>
      if v ∈ D.B u D.K then D.μ u * D.μ v else (0:ℝ)),← sum_add_distrib,
      sq,w,sum_mul]
    refine sum_le_sum fun u hu => ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    by_cases h : v ∈ D.B u D.k
    · have sep : u ∉ D.B v D.K := separate D.free
        (by have := D.sum_k; have := D.m6; omega) h
      simp [h,sep]
    · simp only [if_neg h,zero_add]
      split
      · exact le_of_eq (mul_comm _ _)
      · exact mul_nonneg (D.pos u (hf hu)).le (D.pos v (hf hv)).le
  unfold R avg
  simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  exact div_le_div_of_nonneg_right main (by norm_num)

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y z : V} {H J L : Finset V} {i j : ℕ}

lemma msplit (D : Core V) (x : V) (H : Finset V) :
    D.M x H = D.w (H.filter (D.A x)) := rfl
lemma sparse (proper : H ⊂ D.F) (ne : H.Nonempty) :
    ∃ v ∈ H, D.M v H ≤ D.w H / D.t := by
  obtain ⟨v,hv,lo⟩ := H.exists_min_image (fun u => D.M u H) ne
  refine ⟨v,hv,(le_div_iff₀ D.tp).mpr ?_⟩
  rw [mul_comm]
  exact D.thin H proper ne _ lo

lemma cover (hx : x ∈ D.F) (hf : H ⊆ D.F) (jf : J ⊆ D.F)
    (all : D.B x 1 ⊆ H ∪ J) : 1 ≤ D.M x H + D.w J := by
  have le : D.B x 1 ⊆ (H.filter (D.A x)) ∪ J := by
    intro u hu
    rcases mem_union.mp (all hu) with h|h
    · rw [D.Bone] at hu
      exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_filter.mp hu).2⟩)
    · exact mem_union_right _ h
  let S := H.filter (D.A x)
  have fs : S ⊆ D.F := (filter_subset _ _).trans hf
  have ew : D.w (S ∪ J) + D.w (S ∩ J) = D.w S + D.w J := sum_union_inter
  have nonneg : 0 ≤ D.w (S ∩ J) := wnn (inter_subset_left.trans fs)
  rw [← one hx]
  exact (wmono le (union_subset fs jf)).trans (by
    change D.w (S ∪ J) ≤ D.w S + D.w J
    linarith)

lemma cover_d (hx : x ∈ D.F) (hf : H ⊆ D.F) (jf : J ⊆ D.F)
    (all : D.B x 1 ⊆ H ∪ J) (sub : L ⊆ J)
    (miss : ∀ y ∈ L, y ∉ D.B x 1) : 1 - D.w J + D.w L ≤ D.M x H := by
  have e : D.B x 1 ⊆ H ∪ (J \ L) := by
    intro y hy
    rcases mem_union.mp (all hy) with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun yl => miss y yl hy⟩)
  have h := cover hx hf (sdiff_subset.trans jf) e
  rw [D.diff sub] at h
  linarith

lemma zero_cut (D : Core V) (x : V) (H : Finset V) : D.dens x H 0 = 0 := by
  simp [dens,D.Bzero,D.wempty]

lemma attain (proper : H ⊂ D.F) (hx : x ∈ D.F) (i : ℕ) {b : ℝ}
    (lower : ∀ v, v = x ∨ v ∈ D.B x i ∩ H → b ≤ D.M v H) :
    b + D.lam * D.dens x H i ≤ D.dens x H (i+1) := by
  let S := D.B x i ∩ H
  let J := D.B x (i+1) ∩ H
  have sub : S ⊆ J := inter_subset_inter (D.inc x (Nat.le_succ i)) (Subset.refl H)
  have fs : S ⊂ D.F := Finset.ssubset_of_subset_of_ssubset inter_subset_right proper
  have fj : J ⊆ D.F := inter_subset_right.trans proper.1
  change b + D.lam * D.w S ≤ D.w J
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,D.wempty,mul_zero,add_zero]
    apply (lower x (.inl rfl)).trans
    apply wmono _ fj
    intro v hv
    obtain ⟨h,a⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨D.inc _ (Nat.succ_le_succ (Nat.zero_le i))
      (by rw [D.Bone]; exact mem_filter.mpr ⟨proper.1 h,a⟩),h⟩
  · obtain ⟨v,hv,lo⟩ := sparse fs ne
    have ge := lower v (.inr hv)
    have le : D.M v H ≤ D.w (J \ S) + D.M v S := by
      have cont : H.filter (D.A v) ⊆ (J \ S) ∪ S.filter (D.A v) := by
        intro u hu
        obtain ⟨h,a⟩ := mem_filter.mp hu
        by_cases us : u ∈ S
        · exact mem_union_right _ (mem_filter.mpr ⟨us,a⟩)
        · exact mem_union_left _ (mem_sdiff.mpr
            ⟨mem_inter.mpr ⟨move (mem_inter.mp hv).1 (proper.1 h) a,h⟩,us⟩)
      have dj : Disjoint (J \ S) (S.filter (D.A v)) := by
        exact disjoint_sdiff_self_left.mono_right (filter_subset _ _)
      rw [D.msplit v S,← D.join dj]
      exact wmono cont (union_subset (sdiff_subset.trans fj) ((filter_subset _ _).trans fs.1))
    rw [D.diff sub] at le
    unfold lam
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith

lemma expand_ball (hx : x ∈ D.F) (hi : i < D.m) :
    1 + D.lam * D.w (D.B x i) ≤ D.w (D.B x (i+1)) := by
  by_cases zi : i = 0
  · subst i
    rw [D.Bzero,D.wempty,one hx]
    simp
  obtain ⟨v,hv,lo⟩ := sparse (Bproper hx hi) (Bne hx (show 1 ≤ i by omega))
  have b := layer_mass D.pos (fun u hu => (D.out u hu).ge) (A := D.A)
    (x := x) (i := i) hv
  change 1 - (D.w (D.B x (i+1)) - D.w (D.B x i)) ≤ D.M v (D.B x i) at b
  unfold lam
  rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

def z (D : Core V) : ℕ → ℝ
  | 0 => 0
  | i+1 => 1 + D.lam * z D i

def coeff (D : Core V) : ℕ → ℝ
  | 0 => 0
  | i+1 => (if i = 0 then 1 else 0) + D.lam * coeff D i

def back (D : Core V) (x : V) (H : Finset V) : ℕ → ℝ
  | 0 => 0
  | i+1 => D.dens x H (D.m-2-i) + D.lam * back D x H i

def Z (D : Core V) := (D.z D.k + D.z D.K)/2
def kap (D : Core V) := (D.coeff D.k + D.coeff D.K)/2
def U (D : Core V) (x : V) (H : Finset V) :=
  (D.back x H D.k + D.back x H D.K)/2
def H0 (D : Core V) := 1/(2*D.Z)

lemma zpos (D : Core V) (i : ℕ) : 0 ≤ D.z i ∧ (0 < i → 1 ≤ D.z i) := by
  induction i with
  | zero => simp [z]
  | succ i ih =>
    rw [z]
    have := mul_nonneg D.lp.le ih.1
    exact ⟨by linarith,fun _ => by linarith⟩
lemma Zge (D : Core V) : 1 ≤ D.Z := by
  obtain ⟨a,b,c⟩ := D.small_k
  unfold Z
  linarith [(D.zpos D.k).2 (by omega),(D.zpos D.K).2 (by omega)]
lemma Zp (D : Core V) : 0 < D.Z := by linarith [D.Zge]
lemma H0eq (D : Core V) : D.Z * D.H0 = 1/2 := by
  unfold H0
  have := D.Zp
  field_simp
lemma back_nn (D : Core V) (x : V) (H : Finset V) (i : ℕ) : 0 ≤ D.back x H i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact add_nonneg (D.dnn _ _ _) (mul_nonneg D.lp.le ih)
lemma Unn (D : Core V) (x : V) (H : Finset V) : 0 ≤ D.U x H :=
  div_nonneg (add_nonneg (D.back_nn _ _ _) (D.back_nn _ _ _)) (by norm_num)

def theta (D : Core V) (J : Finset V) (u : V) (i : ℕ) :=
  J.filter fun v => u ∈ D.B v (D.m-2-i)

lemma flip_theta (D : Core V) (H J : Finset V) (i : ℕ) :
    D.avg H (fun u => D.w (D.theta J u i)) =
    D.avg J (fun v => D.dens v H (D.m-2-i)) := by
  simp only [D.as_filter]
  have a := D.avg_flip H J (fun u v => u ∈ D.B v (D.m-2-i)) (fun _ => 1)
  simp only [avg,w,theta,mul_one,one_mul,sum_filter] at a ⊢
  refine Eq.trans ?_ (Eq.trans a ?_) <;>
    refine sum_congr rfl fun u _ => congrArg (D.μ u * ·) (sum_congr rfl fun v _ => ?_) <;>
    split <;> simp_all

lemma accumulate (hf : H ⊂ D.F) (sub : L ⊆ H) (J : Finset V) (b : ℝ) (f : V → ℝ)
    (lower : ∀ u ∈ L, ∀ i < D.K, ∀ v, v = u ∨ v ∈ D.B u i ∩ H →
      b + D.w (D.theta J u i) + (if i = 0 then f u else 0) ≤ D.M v H)
    (n : ℕ) (hn : n ≤ D.K) :
    D.z n * D.w L * b + D.avg J (fun v => D.back v L n) + D.coeff n * D.avg L f ≤
    D.avg L (fun u => D.dens u H n) := by
  induction n with
  | zero => simp [z,back,coeff,avg,D.zero_cut]
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left (ih (by omega)) D.lp.le
    have b' := avg_le (sub.trans hf.1) (fun u hu => attain hf (hf.1 (sub hu)) n (lower u hu n hn))
    rw [D.avg_add,D.avg_add,D.avg_add,D.avg_const,D.flip_theta,D.avg_mul] at b'
    simp only [z,back,coeff]
    rw [D.avg_add,D.avg_mul]
    by_cases hn0 : n = 0
    · simp only [hn0,if_true] at b' a ⊢
      linarith
    · simp only [hn0,if_false,D.avg_const,mul_zero] at b' ⊢
      linarith

lemma account (hf : H ⊂ D.F) (sub : L ⊆ H) (J : Finset V) (b : ℝ) (f : V → ℝ)
    (lower : ∀ u ∈ L, ∀ i < D.K, ∀ v, v = u ∨ v ∈ D.B u i ∩ H →
      b + D.w (D.theta J u i) + (if i = 0 then f u else 0) ≤ D.M v H) :
    D.Z * D.w L * b + D.avg J (fun v => D.U v L) + D.kap * D.avg L f ≤
    D.avg L (fun u => D.R u H) := by
  have a := accumulate hf sub J b f lower D.k D.small_k.2.1
  have c := accumulate hf sub J b f lower D.K le_rfl
  have div : ∀ (S : Finset V) (g t : V → ℝ), D.avg S (fun v => (g v + t v)/2) =
      (D.avg S g + D.avg S t)/2 := by
    intros S g t
    simp only [avg,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div]
  unfold Z U kap R
  rw [div,div]
  linarith

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

def closes (D : Core V) (H J : Finset V) :=
  ∀ v ∈ H, D.B v 1 ⊆ H ∪ J

lemma no_theta (hi : i < D.K) (hv : y = x ∨ y ∈ D.B x i ∩ H) :
    ∀ v ∈ D.theta J x i, v ∉ D.B y 1 := by
  intro v h
  obtain ⟨_,back⟩ := mem_filter.mp h
  intro hit
  have forward : v ∈ D.B x (i+1) := by
    rcases hv with rfl|hy
    · exact D.inc _ (by omega) hit
    · exact append (mem_inter.mp hy).1 hit
  have := D.small_k
  have m := D.m6
  exact separate D.free (by omega) forward back

lemma band (hf : H ⊂ D.F) (sub : L ⊆ H) (jf : J ⊆ D.F) (cl : D.closes H J) :
    D.Z * D.w L * (1 - D.w J) + D.avg J (fun v => D.U v L) ≤
    D.avg L (fun u => D.R u H) := by
  have h := account hf sub J (1 - D.w J) (fun _ => 0) (by
    intro u hu i hi v hv
    have vh : v ∈ H := hv.elim (fun e => e ▸ sub hu) (fun h => (mem_inter.mp h).2)
    simpa only [ite_self,add_zero] using
      cover_d (hf.1 vh) hf.1 jf (cl _ vh) (L := D.theta J u i) (filter_subset _ _) (no_theta hi hv))
  simpa only [D.avg_const,mul_zero,add_zero] using h

lemma cascade {X : Finset V} (hf : X ∪ L ⊂ D.F) (dj : Disjoint X L)
    (jf : J ⊆ D.F) (cl : D.closes (X ∪ L) J) :
    D.Z * D.w L * (1 - D.w J) + D.avg J (fun v => D.U v L) ≤
    D.w L ^ 2 / 2 + D.avg L (fun u => D.R u X) := by
  have h := band hf subset_union_right jf cl
  simp only [D.Rsum _ dj,D.avg_add] at h
  linarith [internal (subset_union_right.trans hf.1 : L ⊆ D.F)]

lemma back_low (D : Core V) (x : V) (H : Finset V) {r : ℕ}
    (h : r+i ≤ D.m-1) : D.z i * D.dens x H r ≤ D.back x H i := by
  induction i with
  | zero => simp [z,back]
  | succ i ih =>
    rw [z,back,add_mul,one_mul,mul_assoc]
    exact add_le_add (D.dmono _ _ (by have := D.m6; omega))
      (mul_le_mul_of_nonneg_left (ih (by omega)) D.lp.le)

lemma Uge (D : Core V) (x : V) (H : Finset V) : D.Z * D.R x H ≤ D.U x H := by
  have hk := D.sum_k
  have h := D.back_low x H (r := D.K) (i := D.k) (by omega)
  have a := D.small_k
  by_cases e : D.k = D.K
  · unfold Z R U
    rw [e] at h ⊢
    linarith
  have eq : D.K = D.k + 1 := by unfold k K at *; omega
  have ei : D.m-2-D.k = D.k := by omega
  have b := mul_le_mul_of_nonneg_left h D.lp.le
  have c := mul_nonneg (sub_nonneg.mpr D.Zge)
    (sub_nonneg.mpr (D.dmono x H a.2.1))
  unfold Z R U at *
  rw [eq,z] at c
  rw [eq] at h b ⊢
  rw [z,back,ei]
  linarith

lemma account_one (hf : H ⊂ D.F) (jf : J ⊆ D.F) (cl : D.closes H J) :
    D.Z * (D.w H * (1 - D.w J) + D.avg J (fun v => D.R v H)) ≤ D.w H ^ 2 / 2 := by
  have a := band hf (Subset.refl _) jf cl
  have b := avg_le jf (fun u _ => D.Uge u H)
  rw [D.avg_mul] at b
  linarith [internal hf.1]

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

def Lr (D : Core V) (x : V) (i : ℕ) := D.B x i \ D.B x (i-1)
def a (D : Core V) (x : V) (i : ℕ) := D.w (D.Lr x i)
def P (D : Core V) (x : V) (i : ℕ) := D.w (D.B x i)
def E (D : Core V) (x : V) (i : ℕ) :=
  D.avg (D.Lr x (i+1)) (fun v => D.R v (D.B x i))
def W (D : Core V) (x : V) (i : ℕ) :=
  D.avg (D.Lr x (i+1)) (fun v => D.U v (D.Lr x i))

lemma LF (D : Core V) (x : V) (i : ℕ) : D.Lr x i ⊆ D.F := sdiff_subset.trans (D.Bsub _ _)
lemma first (D : Core V) (x : V) : D.Lr x 1 = D.B x 1 := by
  simp [Lr,D.Bzero]
lemma split_ball (D : Core V) (x : V) (i : ℕ) :
    D.B x i ∪ D.Lr x (i+1) = D.B x (i+1) := by
  simp only [Lr,Nat.add_sub_cancel]
  exact union_sdiff_of_subset (D.inc x (Nat.le_succ _))
lemma ds_ball (D : Core V) (x : V) (i : ℕ) : Disjoint (D.B x i) (D.Lr x (i+1)) := by
  simp only [Lr,Nat.add_sub_cancel]
  exact disjoint_sdiff_self_left.symm
lemma Pstep (D : Core V) (x : V) (i : ℕ) : D.P x (i+1) = D.P x i + D.a x (i+1) := by
  unfold P a
  rw [← D.join (D.ds_ball _ _),D.split_ball]
lemma Pone (hx : x ∈ D.F) : D.P x 1 = 1 := one hx
lemma closed_ball (D : Core V) (x : V) (i : ℕ) :
    D.closes (D.B x i) (D.Lr x (i+1)) := by
  intro v hv
  rw [D.split_ball]
  exact fun _ h => append hv h
lemma Wnn (D : Core V) (x : V) (i : ℕ) : 0 ≤ D.W x i :=
  avg_nn (D.LF _ _) (fun _ _ => D.Unn _ _)
lemma layers (hx : x ∈ D.F) (i : ℕ) (hi : i+1 < D.m) :
    D.Z * D.a x (i+1) * (1 - D.a x (i+2)) + D.W x (i+1) ≤
    D.a x (i+1) ^ 2 / 2 + D.E x i := by
  exact cascade (by rw [D.split_ball]; exact Bproper hx hi) (D.ds_ball x i)
    (D.LF x (i+2)) (by rw [D.split_ball]; exact D.closed_ball x (i+1))

lemma first_charge (hx : x ∈ D.F) : D.E x 1 ≤ D.H0 + D.a x 2 - 1 := by
  have h := account_one (Bproper hx (i := 1) (by have := D.m6; omega))
    (D.LF x 2) (D.closed_ball x 1)
  rw [one hx] at h
  apply le_of_mul_le_mul_left _ D.Zp
  change D.Z * D.E x 1 ≤ D.Z * (D.H0 + D.a x 2 - 1)
  change D.Z * (1 * (1 - D.a x 2) + D.E x 1) ≤ 1 ^ 2 / 2 at h
  linarith [D.H0eq]

lemma expands (hx : x ∈ D.F) (hi : i < D.m) : 1 + D.lam * D.P x i ≤ D.P x (i+1) :=
  expand_ball hx hi
lemma amin (hx : x ∈ D.F) : D.lam ≤ D.a x 2 := by
  have h := expands hx (i := 1) (by have := D.m6; omega)
  rw [D.Pstep x 1,Pone hx] at h
  linarith
lemma find_root (D : Core V) : ∃ x ∈ D.F, Bounds D.m D.t (D.P x) := by
  obtain ⟨x,hx,h⟩ := root D.pos D.ne D.free (i := D.k) (j := D.K)
    (by have := D.sum_k; have := D.m6; omega)
  refine ⟨x,hx,pmono D.pos,?_,(Pone hx).ge,?_,h.trans_lt D.total,?_⟩
  · simp [P,D.Bzero,D.wempty]
  · have ha := amin hx
    rw [D.Pstep x 1,Pone hx]
    unfold lam at ha
    linarith
  · exact fun i hi => growth D.irr D.free D.pos (fun v hv => (D.out v hv).ge) hx hi

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma reaches_next (h : H ⊂ D.F) (dj : Disjoint H J) (cl : D.closes H J)
    (hne : 0 < D.dens x H i) :
    1 + D.lam * D.dens x H i ≤ D.dens x H (i+1) + D.dens x J (i+1) := by
  let S := D.B x i ∩ H
  let Y := D.B x (i+1) ∩ (H ∪ J)
  have pp : S ⊂ D.F := Finset.ssubset_of_subset_of_ssubset inter_subset_right h
  have fy : Y ⊆ D.F := inter_subset_left.trans (D.Bsub _ _)
  have incl : S ⊆ Y := inter_subset_inter (D.inc _ (Nat.le_succ i)) subset_union_left
  have sn : S.Nonempty := by
    by_contra e
    change 0 < D.w S at hne
    rw [not_nonempty_iff_eq_empty.mp e,D.wempty] at hne
    exact lt_irrefl _ hne
  obtain ⟨u,hu,lo⟩ := sparse pp sn
  have all : D.B u 1 ⊆ S ∪ (Y \ S) := by
    rw [union_sdiff_of_subset incl]
    exact fun v hv => mem_inter.mpr
      ⟨append (mem_inter.mp hu).1 hv,cl u (mem_inter.mp hu).2 hv⟩
  have c := cover (pp.1 hu) pp.1 (sdiff_subset.trans fy) all
  rw [D.diff incl] at c
  rw [← D.dsum _ _ dj]
  change 1 + D.lam * D.w S ≤ D.w Y
  rw [lam,sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith

lemma gain (hx : x ∈ D.F) (v : V) (s : ℕ) :
    D.lam * D.dens v (D.B x 1) s ≤ D.dens v (D.Lr x 2) (s+1) := by
  rcases (D.dnn v (D.B x 1) s).eq_or_lt with eq|gt
  · rw [← eq,mul_zero]; exact D.dnn _ _ _
  have a := reaches_next (Bproper hx (by have := D.m6; omega))
    (D.ds_ball x 1) (D.closed_ball x 1) gt
  have b := dcap (D.Bsub x 1) v (s+1)
  rw [one hx] at b
  linarith

lemma gain3 (hx : x ∈ D.F) (v : V) (s : ℕ)
    (gt : 0 < D.dens v (D.B x 2) s) :
    1 + D.lam * D.dens v (D.B x 2) s ≤
      D.dens v (D.B x 2) (s+1) + D.dens v (D.Lr x 3) (s+1) :=
  reaches_next (Bproper hx (by have := D.m6; omega)) (D.ds_ball x 2) (D.closed_ball x 2) gt

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma bounds2 (hx : x ∈ D.F) :
    D.Z * D.a x 2 * (1 - D.a x 3) + D.W x 2 ≤
      D.a x 2 ^ 2 / 2 + D.H0 + D.a x 2 - 1 := by
  have := D.m6
  linarith [layers hx 1 (by omega),first_charge hx]

lemma p_two (hx : x ∈ D.F) : D.P x 2 = 1 + D.a x 2 := by
  rw [D.Pstep x 1,Pone hx]

lemma six_scalar (a b : ℝ) (al : 167/217 ≤ a) (lt : 2+2*a+b < 434/100)
    (h : (1+167/217+(167/217)^2/2)*a*(1-b) ≤
      a^2/2 + 1/(2*(1+167/217+(167/217)^2/2)) + a - 1) : False := by
  have ap : 0 < a := by linarith
  have d := mul_lt_mul_of_pos_left lt ap
  linarith only [sq_nonneg (a-167/217),d,h,al]

lemma six (D : Core V) (hm : D.m = 6) : False := by
  obtain ⟨x,hx,lim⟩ := D.find_root
  have l := lim.limit
  rw [hm] at l
  change D.P x 2 + D.P x 3 < D.t at l
  rw [D.Pstep x 2,p_two hx] at l
  have t6 : D.t = 434/100 := by norm_num [t,hm,T]
  have l6 : D.lam = 167/217 := by norm_num [lam,t6]
  have z6 : D.Z = 1+167/217+(167/217)^2/2 := by norm_num [Z,k,K,hm,z,l6]
  have h := bounds2 hx
  have a := amin hx
  rw [l6] at a
  rw [t6] at l
  rw [H0,z6] at h
  exact six_scalar _ (D.a x 3) a (by linarith only [l]) (by linarith only [h,D.Wnn x 2])

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

def front (D : Core V) (H : Finset V) :=
  (D.F.filter fun v => ∃ u ∈ H, v ∈ D.B u 1) \ H

def region (D : Core V) (H : Finset V) := H ∪ D.front H

def price (D : Core V) (H : Finset V) := 1 + D.w (D.front H) + D.w (D.front (D.region H))

lemma frF (D : Core V) (H : Finset V) : D.front H ⊆ D.F := sdiff_subset.trans (filter_subset _ _)
lemma frDis (D : Core V) (H : Finset V) : Disjoint H (D.front H) :=
  disjoint_sdiff_self_left.symm
lemma frcl (D : Core V) (H : Finset V) : D.closes H (D.front H) := by
  intro u hu v hv
  by_cases e : v ∈ H
  · exact mem_union_left _ e
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨D.Bsub _ _ hv,u,hu,hv⟩,e⟩)
lemma advance (sub : H ⊆ D.B x i) : D.region H ⊆ D.B x (i+1) := by
  intro v hv
  rcases mem_union.mp hv with h|h
  · exact D.inc _ (Nat.le_succ _) (sub h)
  · obtain ⟨_,u,hu,a⟩ := mem_filter.mp (mem_sdiff.mp h).1
    exact append (sub hu) a
lemma twice (sub : H ⊆ D.B x 1) : D.region (D.region H) ⊆ D.B x 3 :=
  advance (advance sub)
lemma price_eq (D : Core V) (H : Finset V) :
    D.w (D.region (D.region H)) = D.w H + D.price H - 1 := by
  unfold price
  change D.w (D.region H ∪ D.front (D.region H)) = _
  rw [D.join (D.frDis _)]
  rw [show D.w (D.region H) = D.w H + D.w (D.front H) from D.join (D.frDis _)]
  ring

def options (D : Core V) (x : V) := (D.B x 1).powerset.filter Finset.Nonempty
lemma opts (D : Core V) (x : V) (H : Finset V) :
    H ∈ D.options x ↔ H ⊆ D.B x 1 ∧ H.Nonempty := by simp [options]

def pick (D : Core V) (x : V) :=
  if h : (D.options x).Nonempty then ((D.options x).exists_min_image D.price h).choose
  else ∅
def slack (D : Core V) (x : V) := D.P x 3 - D.price (D.pick x)

lemma selected (hx : x ∈ D.F) : D.pick x ⊆ D.B x 1 ∧ (D.pick x).Nonempty ∧
    ∀ H ⊆ D.B x 1, H.Nonempty → D.price (D.pick x) ≤ D.price H := by
  have ne : (D.options x).Nonempty := ⟨_,(D.opts _ _).mpr ⟨Subset.refl _,Bne hx le_rfl⟩⟩
  rw [pick,dif_pos ne]
  obtain ⟨a,b⟩ := ((D.options x).exists_min_image D.price ne).choose_spec
  rw [D.opts] at a
  exact ⟨a.1,a.2,fun H sub hn => b _ ((D.opts _ _).mpr ⟨sub,hn⟩)⟩

lemma slack_nn (hx : x ∈ D.F) : 0 ≤ D.slack x := by
  have a := (selected hx).2.2 _ (Subset.refl _) (Bne hx le_rfl)
  have b := wmono (twice (Subset.refl (D.B x 1))) (D.Bsub x 3)
  rw [D.price_eq,one hx] at b
  unfold slack P
  linarith

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma incoming (hx : x ∈ D.F) : D.w (D.F.filter (fun v => D.A v x)) ≤ D.t - 1 := by
  have sub : D.F.filter (fun v => D.A v x) ⊆ D.F \ D.B x 1 := by
    intro u hu
    obtain ⟨h,a⟩ := mem_filter.mp hu
    have e : x ∈ D.B u 1 := by rw [D.Bone]; exact mem_filter.mpr ⟨hx,a⟩
    exact mem_sdiff.mpr ⟨h,separate D.free (by have := D.m6; omega) e⟩
  have h := wmono sub (sdiff_subset.trans (Subset.refl _))
  rw [D.diff (D.Bsub _ _),one hx] at h
  exact h.trans (sub_le_sub (show D.w D.F ≤ D.t from D.total.le) le_rfl)
  
lemma avg_slack (D : Core V) :
    D.avg D.F (fun u => D.avg (D.B u 1) D.slack) ≤ (D.t-1) * D.avg D.F D.slack := by
  have a := D.avg_flip D.F D.F D.A D.slack
  simp only [D.Bone]
  rw [a,← D.avg_mul]
  exact avg_le (Subset.refl _) fun u hu => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (incoming hu) (slack_nn hu)

lemma seven_root (D : Core V) (hm : D.m = 7) : ∃ x ∈ D.F,
    (D.t-1) * D.price (D.pick x) + D.avg (D.B x 1) D.slack < (D.t-1)*(D.t/2) := by
  have tp : 0 < D.t - 1 := by linarith [D.t_lb]
  have wf : 0 < D.w D.F := wpos (Subset.refl _) D.ne
  have wt : D.w D.F < D.t := D.total
  have av : D.avg D.F (fun v => D.P v 3) < D.w D.F * (D.t/2) := by
    have b := internal (Subset.refl D.F) (D := D)
    simp only [R,k,K,hm,show (7-1)/2 = 3 by decide,show 7/2 = 3 by decide,
      D.dfull,add_self_div_two] at b
    exact b.trans_lt
        (show D.w D.F ^ 2 / 2 < D.w D.F * (D.t/2) by nlinarith)
  by_contra! h
  have a := avg_le (Subset.refl D.F) h
  rw [D.avg_const,D.avg_add,D.avg_mul] at a
  have b := D.avg_slack
  unfold slack at b
  rw [D.avg_sub] at b
  unfold slack at a
  linarith only [a,b,mul_lt_mul_of_pos_left av tp]

lemma seven_select (D : Core V) (hm : D.m = 7) :
    ∃ (v : V) (S : Finset V), v ∈ D.F ∧ S ⊆ D.B v 1 ∧ S.Nonempty ∧
    D.avg S D.slack < (D.t-1) * (D.t/2-D.price S) := by
  obtain ⟨v,hv,h⟩ := D.seven_root hm
  obtain ⟨a,b,_⟩ := selected hv
  refine ⟨v,D.pick v,hv,a,b,?_⟩
  have le : D.avg (D.pick v) D.slack ≤ D.avg (D.B v 1) D.slack :=
    sum_le_sum_of_subset_of_nonneg a fun u hu _ =>
      mul_nonneg (D.pos _ (D.Bsub _ _ hu)).le (slack_nn (D.Bsub _ _ hu))
  linarith

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

def returns (D : Core V) (H : Finset V) :=
  (D.front H).filter fun v => (D.B v 2 ∩ H).Nonempty
def far (D : Core V) (H : Finset V) := D.front H \ D.returns H
def missed (D : Core V) (H : Finset V) (v : V) := D.w (D.far H \ D.B v 1)
def cost (D : Core V) (H : Finset V) := D.avg H (fun u => D.R u H)

lemma ret_sub (D : Core V) (H : Finset V) : D.returns H ⊆ D.front H := filter_subset _ _
lemma far_sub (D : Core V) (H : Finset V) : D.far H ⊆ D.F := sdiff_subset.trans (D.frF _)
lemma missed_nn (D : Core V) (H : Finset V) (x : V) : 0 ≤ D.missed H x :=
  wnn (sdiff_subset.trans (D.far_sub _))

lemma origin (D : Core V) (h : x ∈ D.region H) : x ∈ H ∨ ∃ u ∈ H, x ∈ D.B u 1 := by
  rcases mem_union.mp h with a|a
  · exact .inl a
  · exact .inr (mem_filter.mp (mem_sdiff.mp a).1).2

lemma far_dis (h : J ⊆ D.far H) : Disjoint H (D.region (D.region J)) := by
  have neither : ∀ u ∈ J, u ∉ H ∧ (∀ v ∈ H, v ∉ D.B u 2) := by
    intro u hu
    obtain ⟨a,b⟩ := mem_sdiff.mp (h hu)
    exact ⟨(mem_sdiff.mp a).2,fun v vh hv => b (mem_filter.mpr
      ⟨a,⟨v,mem_inter.mpr ⟨hv,vh⟩⟩⟩)⟩
  rw [Finset.disjoint_left]
  intro v vh hv
  rcases D.origin hv with a|⟨w,hw,vw⟩
  · rcases D.origin a with b|⟨u,hu,vu⟩
    · exact (neither v b).1 vh
    · exact (neither u hu).2 v vh (D.inc _ (by decide : 1 ≤ 2) vu)
  · rcases D.origin hw with b|⟨u,hu,wu⟩
    · exact (neither w b).2 v vh (D.inc _ (by decide : 1 ≤ 2) vw)
    · exact (neither u hu).2 v vh (append wu vw)

lemma penalty (hm : D.m = 7) (hf : H ⊆ D.F) (w : D.w H ≤ 1) (hx : x ∈ H) :
    D.R x H - (1-D.w (D.front H)) - D.w (D.returns H) - D.missed H x ≤ D.slack x := by
  let J := D.far H ∩ D.B x 1
  have j1 : J ⊆ D.B x 1 := inter_subset_right
  have cap := dcap hf x 3
  have rc : D.R x H = D.dens x H 3 := by
    rw [R,show D.k = 3 by rw [k,hm],show D.K = 3 by rw [K,hm],add_self_div_two]
  have wf := D.diff (D.ret_sub H)
  have eq : D.w J = D.w (D.front H) - D.w (D.returns H) - D.missed H x := by
    have b : D.w (D.far H \ D.B x 1) + D.w J = D.w (D.far H) := by
      have ee : D.far H \ D.B x 1 = D.far H \ J := by ext; simp [J]
      rw [ee]
      exact sum_sdiff (show J ⊆ D.far H from inter_subset_left)
    unfold missed far at *
    linarith
  rw [rc]
  rcases J.eq_empty_or_nonempty with e|ne
  · rw [e,D.wempty] at eq

    linarith [slack_nn (hf hx)]
  · have j := (selected (hf hx)).2.2 J j1 ne
    have dj : Disjoint (D.B x 3 ∩ H) (D.region (D.region J)) :=
      (far_dis (show J ⊆ D.far H from inter_subset_left)).mono_left inter_subset_right
    have w := wmono (union_subset (show D.B x 3 ∩ H ⊆ D.B x 3 from inter_subset_left) (twice j1))
      (D.Bsub x 3)
    rw [D.join dj,D.price_eq] at w
    change D.dens x H 3 + (D.w J + D.price J - 1) ≤ D.P x 3 at w
    unfold slack
    linarith

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

def jj (D : Core V) := D.kap * D.Z + D.lam * (1 + D.lam) + 1

lemma front_m (hf : H ⊆ D.F) (hx : x ∈ H) : 1 - D.w (D.front H) ≤ D.M x H := by
  have := cover (hf hx) hf (D.frF _) (D.frcl _ _ hx)
  linarith

lemma rise (h : H ⊂ D.F) (hx : x ∈ H) (i : ℕ) :
    D.z i * (1 - D.w (D.front H)) ≤ D.dens x H i := by
  induction i with
  | zero => simp [z,D.zero_cut]
  | succ i ih =>
    have a := attain h (h.1 hx) i (b := 1 - D.w (D.front H)) (by
      intro v hv
      apply front_m h.1
      exact hv.elim (fun e => e ▸ hx) (fun p => (mem_inter.mp p).2))
    rw [z]
    linarith [mul_le_mul_of_nonneg_left ih D.lp.le]

lemma repay (hm : D.m = 7) (h : H ⊂ D.F) (hx : x ∈ D.returns H) :
    D.jj * (1 - D.w (D.front H)) ≤ D.U x H := by
  obtain ⟨_,v,hv⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := mem_inter.mp hv
  have e : ∀ j : ℕ, D.z j * (1 - D.w (D.front H)) ≤ D.dens x H (2+j) := by
    intro j
    exact (rise h b j).trans (wmono (inter_subset_inter
      (show D.B v j ⊆ D.B x (2+j) from fun u hu => append a hu) (Subset.refl _))
      (inter_subset_right.trans h.1))
  have e1 := e 1
  have e2 := mul_le_mul_of_nonneg_left (e 2) D.lp.le
  have e3 := mul_le_mul_of_nonneg_left (e 3) (mul_nonneg D.lp.le D.lp.le)
  have a1 : D.k = 3 := by rw [k,hm]
  have a2 : D.K = 3 := by rw [K,hm]
  norm_num [jj,kap,Z,U,a1,a2,z,coeff,back,hm] at e1 e2 e3 ⊢
  linarith only [e1,e2,e3]

lemma paid (h : H ⊂ D.F) :
    D.Z * D.w H * (1-D.w (D.front H)) + D.avg (D.returns H) (fun v => D.U v H) +
    D.kap * D.avg H (D.missed H) ≤ D.cost H := by
  apply account h (Subset.refl _)
  intro u hu i hi v hv
  have vh : v ∈ H := hv.elim (fun e => e ▸ hu) (fun t => (mem_inter.mp t).2)
  have sub : D.theta (D.returns H) u i ⊆ D.returns H := filter_subset _ _
  have cover' {L : Finset V} := cover_d (L := L) (h.1 vh) h.1 (D.frF H) (D.frcl H v vh)
  have miss := no_theta (J := D.returns H) hi hv
  by_cases e : i = 0
  · rw [if_pos e,add_assoc]
    have ev : v = u := by
      rcases hv with f|f
      · exact f
      · simp [e,D.Bzero] at f
    have dj : Disjoint (D.theta (D.returns H) u i) (D.far H \ D.B u 1) :=
      disjoint_sdiff_self_left.symm.mono sub sdiff_subset
    unfold missed
    rw [← D.join dj]
    apply cover' (union_subset (sub.trans (D.ret_sub _)) (sdiff_subset.trans sdiff_subset))
    intro w hw
    rcases mem_union.mp hw with g|g
    · exact miss w g
    · rw [ev]
      exact (mem_sdiff.mp g).2
  · rw [if_neg e,add_zero]
    exact cover' (sub.trans (D.ret_sub _)) miss

lemma seven_cost (hm : D.m = 7) (h : H ⊂ D.F) :
    D.Z * D.w H * (1-D.w (D.front H)) +
      D.w (D.returns H) * (D.jj * (1-D.w (D.front H))) +
      D.kap * D.avg H (D.missed H) ≤ D.cost H := by
  have a := avg_le ((D.ret_sub H).trans (D.frF H)) (fun v hv => repay hm h hv)
  rw [D.avg_const] at a
  linarith [paid h]

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

def t7 : ℝ := 1331/250
def z7 : ℝ := 4378933/1771561
def k7 : ℝ := 1168561/1771561
def j7 : ℝ := 12874597249826/3138428376721

lemma seven_line {p x y e : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (xp : t7*x ≤ p)
    (f : z7*(p*x+e) ≤ p^2/2) (g : z7*(1-x)*y ≤ (1-x)^2/2+e) :
    x+y < 169/500 + 47/125*(x-1/8) := by
  unfold z7 t7 at *
  have h : 0 ≤ 1+p-2*(4378933/1771561)*x := by linarith
  have a : 0 < 1-x := by linarith
  by_contra! h'
  have b := mul_le_mul_of_nonneg_left h' a.le
  have d := mul_nonneg (sub_nonneg.mpr p1) h
  linarith only [b,d,f,g,sq_nonneg ((1-x)-3229745689/3693347384)]

lemma seven_real (p x y e c b u g : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (xp : t7*x ≤ p) (f : z7*(p*x+e) ≤ p^2/2) (h : z7*(1-x)*y ≤ (1-x)^2/2+e)
    (c1 : c ≤ p^2/2) (c2 : z7*p*x + u*(j7*x) + k7*b ≤ c)
    (g1 : c-p*x-p*u-b ≤ g) (g0 : 0 ≤ g) (g2 : g < (t7-1) * (t7/2-(1+(1-x)+(1-y))))
    (b0 : 0 ≤ b) (u0 : 0 ≤ u) : False := by
  have line := seven_line p0 p1 xp f h
  unfold t7 z7 k7 j7 at *
  have x8 : 0 < x-1/8 := by linarith only [line,g2,g0]
  have p8 : 0 < p-1331/2000 := by linarith only [xp,x8]
  have r := mul_nonneg (by linarith only [p1,x8] : 0 ≤ x-p/8) u0
  have s := mul_nonneg (sub_nonneg.mpr p1) p0
  have q := mul_nonneg p8.le x8.le
  linarith only [c1,c2,g1,g2,b0,r,s,q,x8,line,sq_nonneg p]

end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma seven (D : Core V) (hm : D.m = 7) : False := by
  obtain ⟨v,S,hv,hs,ne,sl⟩ := D.seven_select hm
  have sf : S ⊂ D.F := Finset.ssubset_of_subset_of_ssubset hs (Bproper hv (by omega))
  have rf : S ∪ D.front S ⊂ D.F :=
    Finset.ssubset_of_subset_of_ssubset (advance hs) (Bproper hv (by omega))
  have p1 := (wmono hs (D.Bsub v 1)).trans_eq (one hv)
  have xp : D.t * (1-D.w (D.front S)) ≤ D.w S :=
    D.thin _ sf ne _ fun _ hu => front_m sf.1 hu
  have f := account_one sf (D.frF S) (D.frcl S)
  have h := cascade rf (D.frDis S) (D.frF (D.region S)) (D.frcl (D.region S))
  have a := avg_nn (D.frF (D.region S)) (fun u _ => D.Unn u (D.front S))
  have c1 : D.cost S ≤ D.w S ^ 2 / 2 := internal sf.1
  have c2 := seven_cost hm sf
  have g1 := avg_le sf.1 (fun u hu => penalty hm sf.1 p1 hu)
  simp only [D.avg_sub,D.avg_const] at g1
  have dt : D.t = t7 := by norm_num [t,hm,T,t7]
  have dz : D.Z = z7 := by norm_num [Z,k,K,hm,z,lam,t,hm,T,z7]
  have dk : D.kap = k7 := by norm_num [kap,k,K,hm,coeff,lam,t,T,k7]
  have dj : D.jj = j7 := by norm_num [jj,dz,dk,lam,dt,t7,k7,z7,j7]
  rw [dt] at xp sl
  rw [dz] at f h c2
  rw [dk,dj] at c2
  refine seven_real (D.w S) (1-D.w (D.front S)) (1-D.w (D.front (D.region S)))
    (D.avg (D.front S) (fun u => D.R u S)) (D.cost S) (D.avg S (D.missed S))
    (D.w (D.returns S)) (D.avg S D.slack) (wnn sf.1) p1 xp f ?_ c1 c2 ?_
    (avg_nn sf.1 (fun u hu => slack_nn (sf.1 hu))) ?_
    (avg_nn sf.1 (fun u _ => D.missed_nn _ _)) (wnn ((D.ret_sub S).trans (D.frF S)))
  · rw [sub_sub_cancel]
    linarith only [h,a]
  · rw [mul_sub]
    exact g1
  · rw [sub_sub_cancel,sub_sub_cancel]
    exact sl

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

def base (D : Core V) := if D.k = D.K then (1 : ℝ) else (1+D.lam)/2
def beta (D : Core V) := D.base * D.lam * D.z (D.k-1)
def rate (D : Core V) : ℝ := if D.m = 8 then 1/2 else if D.m = 9 then 1 else 23/20

lemma Ubase (D : Core V) (x : V) (H : Finset V) :
    D.base * D.back x H D.k ≤ D.U x H := by
  unfold base U
  split
  next h => rw [h]; linarith
  next h =>
    have eq : D.K = D.k+1 := by unfold k K at *; omega
    rw [eq,back]
    linarith [D.dnn x H (D.m-2-D.k)]

lemma basis (D : Core V) (x : V) (H : Finset V) :
    D.base * D.dens x H D.K + D.beta * D.dens x H (D.K+1) ≤ D.U x H := by
  have hk := D.sum_k
  have hi := D.small_k
  have eq : D.m-2-(D.k-1) = D.K := by omega
  have a := D.back_low x H (r := D.K+1) (i := D.k-1) (by omega)
  have b := D.Ubase x H
  have e : D.back x H D.k = D.dens x H D.K + D.lam * D.back x H (D.k-1) := by
    conv => lhs; arg 4; rw [← Nat.sub_add_cancel (show 1 ≤ D.k by omega)]
    rw [back,eq]
  rw [e] at b
  have bp : 0 ≤ D.base := by unfold base; split <;> linarith [D.lp]
  unfold beta
  linarith only [b,mul_le_mul_of_nonneg_left a (mul_nonneg bp D.lp.le)]

lemma second_rates (D : Core V) (lo : 8 ≤ D.m) :
    0 < D.rate ∧ D.rate ≤ D.beta*D.lam ∧
    D.rate+D.rate*D.lam ≤ (D.base+D.beta)*D.lam := by
  have hi := D.m16
  interval_cases hm : D.m <;> norm_num [rate,beta,base,k,K,z,lam,t,hm,T]

lemma U2 (hx : x ∈ D.F) (lo : 8 ≤ D.m) (v : V) :
    D.rate * D.R v (D.B x 2) ≤ D.U v (D.Lr x 2) := by
  obtain ⟨rp,rb,rt⟩ := D.second_rates lo
  have b := D.basis v (D.Lr x 2)
  have r := D.Rle v (D.B x 2)
  rw [← D.split_ball x 1,D.dsum _ _ (D.ds_ball x 1),D.split_ball] at r
  have g := gain hx v D.K
  have n := D.dmono v (D.Lr x 2) (Nat.le_succ D.K)
  have p := D.dnn v (D.Lr x 2) D.K
  have q := D.dnn v (D.Lr x 2) (D.K+1)
  refine (mul_le_mul_of_nonneg_left r rp.le).trans (le_trans ?_ b)
  apply le_of_mul_le_mul_left _ D.lp
  rcases le_total D.rate D.base with h|h
  · linarith only [mul_le_mul_of_nonneg_left g rp.le,mul_le_mul_of_nonneg_right rb q,
      mul_le_mul_of_nonneg_right h (mul_nonneg D.lp.le p)]
  · linarith only [mul_le_mul_of_nonneg_left g rp.le,mul_le_mul_of_nonneg_right rt q,
      mul_le_mul_of_nonneg_left n (mul_nonneg D.lp.le (sub_nonneg.mpr h))]

lemma W2 (hx : x ∈ D.F) (lo : 8 ≤ D.m) : D.rate * D.E x 2 ≤ D.W x 2 := by
  have h := avg_le (D.LF x 3) (fun v _ => U2 hx lo v)
  rw [D.avg_mul] at h
  exact h

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma small_real (s Z r a b c e : ℝ)
    (vals : (s = 621/100 ∧ Z = 1359354527/478966122 ∧ r = 1/2) ∨
      (s = 179/25 ∧ Z = 18567081/5735339 ∧ r = 1))
    (ha : 1-1/s ≤ a) (hb : 1+(1-1/s)*(1+a) ≤ 1+a+b)
    (hc : 1+(1-1/s)*(1+a+b) ≤ 1+a+b+c)
    (lim : 1+a+b+r*c < s/2)
    (h : Z*a*(1-b)+r*e ≤ a^2/2+1/(2*Z)+a-1) (g : Z*b*(1-c) ≤ b^2/2+e) :
    False := by
  have vert := sq_nonneg (b-(s/2-1-r)*Z/(2*Z-r))
  rcases vals with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    have up : a ≤ 7/5 := by linarith only [hb,hc,lim]
  all_goals
    have b0 : 0 < b := by linarith only [hb,up]
    have l := mul_lt_mul_of_pos_left lim b0
    have p := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr up)
    norm_num at ha p vert h g l
    linarith only [ha,p,vert,h,g,l]

lemma top_two (hx : x ∈ D.F) (lo : 8 ≤ D.m) :
    D.Z*D.a x 2*(1-D.a x 3)+D.rate*D.E x 2 ≤
      D.a x 2 ^ 2 / 2 + D.H0 + D.a x 2 - 1 := by
  linarith [W2 hx lo,bounds2 hx]

lemma small_case (D : Core V) (hm : D.m = 8 ∨ D.m = 9) : False := by
  have lo : 8 ≤ D.m := by omega
  obtain ⟨x,hx,bd⟩ := D.find_root
  have l := bd.limit
  have b := expands hx (i := 2) (by omega)
  have c := expands hx (i := 3) (by omega)
  rw [D.Pstep x 2,p_two hx] at b
  rw [D.Pstep x 3,D.Pstep x 2,p_two hx] at c
  refine small_real D.t D.Z D.rate (D.a x 2) (D.a x 3) (D.a x 4) (D.E x 2)
    ?_ (amin hx) b c ?_ (top_two hx lo) ?_
  · rcases hm with e|e <;> norm_num [Z,k,K,z,lam,rate,t,e,T]
  · rcases hm with e|e <;> norm_num [e,rate] at l ⊢ <;>
      rw [D.Pstep x 3,D.Pstep x 2,p_two hx] at l <;> linarith only [l]
  · linarith only [layers hx 2 (by omega),D.Wnn x 3]

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

def roll (m a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,b)
  | i+1 =>
    let q := roll m a b i
    (q.2, q.2 + 1000*(500*m-q.2)/(500*m-q.1))

def enough (m t j a b : ℕ) : Prop :=
  let q := roll m a b (m/2-j)
  t ≤ (if m % 2 = 0 then q.1 else q.2) + q.2

instance (m t j a b : ℕ) : Decidable (enough m t j a b) := by unfold enough; infer_instance

lemma sweep {m t a b j : ℕ} {f : ℕ → ℝ} (bd : Bounds m (scaled t) f)
    (cap : scaled t ≤ (m:ℝ)-2) (a0 : scaled a ≤ f j) (b0 : scaled b ≤ f (j+1))
    (i : ℕ) (hi : j+i+1 ≤ m/2) :
    scaled (roll m a b i).1 ≤ f (j+i) ∧ scaled (roll m a b i).2 ≤ f (j+i+1) := by
  induction i with
  | zero => exact ⟨a0,b0⟩
  | succ i ih =>
    obtain ⟨a1,b1⟩ := ih (by omega)
    have x := bd.before (i := j+i) (by omega)
    have y := bd.before (i := j+i+1) (by omega)
    have lt : f (j+i) < (m:ℝ)/2 := by linarith
    exact ⟨b1,(rounded_step (m := m) a1 b1 (by linarith) (by linarith)).trans
      (forward lt (bd.grow (j+i) lt))⟩

lemma cut {m t j a b : ℕ} {f : ℕ → ℝ} (bd : Bounds m (scaled t) f)
    (cap : scaled t ≤ (m:ℝ)-2) (hj : j+1 ≤ m/2)
    (a0 : scaled a ≤ f j) (b0 : scaled b ≤ f (j+1)) (cert : enough m t (j+1) a b) :
    False := by
  let i := m/2-(j+1)
  let q := roll m a b i
  have eq : j+i+1 = m/2 := by unfold i; omega
  obtain ⟨a1,b1⟩ := sweep bd cap a0 b0 i eq.le
  have le : scaled t ≤ scaled (if m % 2 = 0 then q.1 else q.2) + scaled q.2 := by
    rw [← scaled_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr cert) (by norm_num)
  rw [eq] at b1
  apply bd.limit.not_ge
  refine le.trans (add_le_add ?_ b1)
  split
  next e => rw [show (m-1)/2 = j+i by omega]; exact a1
  next e => rw [show (m-1)/2 = m/2 by omega]; exact b1

def aCap (m : ℕ) := if m = 10 then 1250 else 1200
def pCap (m : ℕ) : ℕ :=
  match m with
    | 10 => 4540 | 11 => 4530 | 12 => 4570 | 13 => 4600 | 14 => 4620 | 15 => 4650
    | _ => 4670
def rho (m : ℕ) : ℝ := if m = 10 then 1/2 else 1

lemma certificates {m : ℕ} (lo : 10 ≤ m) (hi : m ≤ 16) :
    ∃ t : ℕ, T m = scaled t ∧ 1000 < t ∧ scaled t ≤ (m:ℝ)-2 ∧
    enough m t 2 1000 (1000+aCap m) ∧
    enough m t 3 (pair m t 0).2 ((pair m t 0).2 + 1200) ∧
    (m = 10 ∨ enough m t 5 (pair m t 2).2 (pCap m)) := by
  interval_cases m
  · refine ⟨8000, ?_, by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
      norm_num [T,scaled]
  · refine ⟨8800, ?_, by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
      norm_num [T,scaled]
  · refine ⟨9600, ?_, by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
      norm_num [T,scaled]
  · refine ⟨10440, ?_, by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
      norm_num [T,scaled]
  · refine ⟨11300, ?_, by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
      norm_num [T,scaled]
  · refine ⟨12150, ?_, by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
      norm_num [T,scaled]
  · refine ⟨13000, ?_, by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
      norm_num [T,scaled]

end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma upper (hx : x ∈ D.F) (bd : Bounds D.m D.t (D.P x)) (lo : 10 ≤ D.m) :
    D.a x 2 ≤ scaled (aCap D.m) ∧ D.a x 3 ≤ 6/5 ∧
    D.P x 4 + rho D.m * D.a x 5 ≤ scaled (pCap D.m)+rho D.m-1 := by
  obtain ⟨t,ht,t1,cap,ca,cb,cp⟩ := certificates lo D.m16
  change D.t = scaled t at ht
  rw [ht] at bd
  have x1 : scaled 1000 ≤ D.P x 1 := by rw [Pone hx]; norm_num [scaled]
  have x2 := (bd.approx t1 cap 0 (by omega)).2
  refine ⟨?_,?_,?_⟩
  · by_contra! he
    apply cut bd cap (by omega) x1 _ ca
    rw [scaled_add,p_two hx,show scaled 1000 = 1 by norm_num [scaled]]
    linarith
  · by_contra! he
    apply cut bd cap (by omega) x2 _ cb
    rw [scaled_add,D.Pstep x 2,show scaled 1200 = 6/5 by norm_num [scaled]]
    linarith
  · by_cases eq : D.m = 10
    · have a := bd.limit
      rw [← ht] at a
      norm_num [Core.t,eq,T,rho,scaled,pCap] at a ⊢
      rw [D.Pstep x 4] at a
      linarith only [a]
    · have x4 := (bd.approx t1 cap 2 (by omega)).2
      have h : D.P x 5 < scaled (pCap D.m) :=
        lt_of_not_ge (fun ge => cut bd cap (by omega) x4 ge (cp.resolve_left eq))
      rw [D.Pstep x 4] at h
      rw [rho,if_neg eq]
      linarith only [h]

lemma lower (hx : x ∈ D.F) (lo : 10 ≤ D.m)
    (a : D.a x 2 ≤ scaled (aCap D.m)) (b : D.a x 3 ≤ 6/5) :
    7/10 ≤ D.a x 3 ∧ 0 < D.a x 4 := by
  have c : D.a x 2 ≤ 5/4 := a.trans (by unfold aCap; split <;> norm_num [scaled])
  have l : 7/8 ≤ D.lam := by
    have hi := D.m16
    interval_cases e : D.m <;> norm_num [lam,t,e,T]
  have u := expands hx (i := 2) (by omega)
  have v := expands hx (i := 3) (by omega)
  have p : 0 ≤ D.P x 2 := wnn (D.Bsub _ _)
  have q : 0 ≤ D.P x 3 := wnn (D.Bsub _ _)
  have u' := (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right l p)).trans u
  have v' := (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right l q)).trans v
  rw [D.Pstep x 2,p_two hx] at u'
  rw [D.Pstep x 3,D.Pstep x 2,p_two hx] at v'
  constructor <;> linarith only [u',v',c,b]

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

def weights (l b u v w y c : ℝ) : Prop :=
    (l = 7/8 ∧ b = 9/4 ∧ u = 7/20 ∧ v = 7/20 ∧ w = 7/20 ∧ y = 0 ∧ c = 1/4) ∨
    (l = 39/44 ∧ b = 11/5 ∧ u = 39/44 ∧ v = (39/44)^2 ∧
      w = (39/44)^3 ∧ y = (39/44)^4 ∧ c = 1) ∨
    (l = 43/48 ∧ b = 11/5 ∧ u = 44/100 ∧ v = 40/100 ∧ w = 36/100 ∧ y = 32/100 ∧ c = 1/2)

lemma packet {l b u v w y c : ℝ} (wt : weights l b u v w y c)
    (f n : ℕ → ℝ) (mono : Monotone f) (cap : ∀ i, f i ≤ b)
    (nn : ∀ i, 0 ≤ n i)
    (go : ∀ i, 0 < f i → 1+l*f i ≤ f (i+1)+n (i+1)) (s : ℕ) :
    c*f s ≤ u*n (s+1)+v*n (s+2)+w*n (s+3)+y*n (s+4) := by
  by_cases h : 0 < f s
  · have a := go s h
    have d := go (s+1) (h.trans_le (mono (by omega)))
    have e := go (s+2) (h.trans_le (mono (by omega)))
    have g := go (s+3) (h.trans_le (mono (by omega)))
    rcases wt with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
      linarith only [h,a,d,e,g,cap s,cap (s+1),cap (s+2),cap (s+3),cap (s+4)]
  · rcases wt with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
      linarith only [not_lt.mp h,nn (s+1),nn (s+2),nn (s+3),nn (s+4)]

namespace Core
variable {D : Core V} {x : V} {H : Finset V} {i : ℕ}

lemma packet3 (hx : x ∈ D.F) {l b u v w y c : ℝ} (wt : weights l b u v w y c)
    (l0 : l ≤ D.lam) (cap : 1 + D.a x 2 ≤ b) (q : V) (s : ℕ) :
    c*D.dens q (D.B x 2) s ≤
      u*D.dens q (D.Lr x 3) (s+1)+v*D.dens q (D.Lr x 3) (s+2)+
      w*D.dens q (D.Lr x 3) (s+3)+y*D.dens q (D.Lr x 3) (s+4) := by
  refine packet wt (D.dens q (D.B x 2)) (D.dens q (D.Lr x 3))
    (fun _ _ h => D.dmono _ _ h) (fun i => (dcap (D.Bsub _ _) q i).trans ?_)
    (D.dnn _ _) (fun i h => ?_) _
  · exact (p_two hx).trans_le cap
  · exact (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right l0 h.le)).trans (gain3 hx q i h)

end Core

end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma peel (D : Core V) (x : V) (H : Finset V) {l : ℝ}
    (hl : l ≤ D.lam) (hj : j < D.k) :
    D.dens x H (D.K+j) + l * D.back x H (D.k-(j+1)) ≤ D.back x H (D.k-j) := by
  have h := D.sum_k
  have g := D.m6
  conv => rhs; arg 4; rw [show D.k-j = D.k-(j+1)+1 by omega]
  rw [back,show D.m-2-(D.k-(j+1)) = D.K+j by omega]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hl (D.back_nn _ _ _))

lemma first_five (D : Core V) (x : V) (H : Finset V) {l : ℝ}
    (lp : 0 ≤ l) (hl : l ≤ D.lam) (h : 5 ≤ D.k) :
    D.dens x H D.K + l * D.dens x H (D.K+1) + l^2 * D.dens x H (D.K+2) +
    l^3 * D.dens x H (D.K+3) + l^4 * D.dens x H (D.K+4) ≤ D.back x H D.k := by
  have a := D.peel x H hl (j := 0) (by omega)
  have b := D.peel x H hl (j := 1) (by omega)
  have c := D.peel x H hl (j := 2) (by omega)
  have d := D.peel x H hl (j := 3) (by omega)
  have e := D.peel x H hl (j := 4) (by omega)
  norm_num at a b c d e
  linarith only [a,mul_le_mul_of_nonneg_left b lp,mul_le_mul_of_nonneg_left c (pow_nonneg lp 2),
    mul_le_mul_of_nonneg_left d (pow_nonneg lp 3),mul_le_mul_of_nonneg_left e (pow_nonneg lp 4),
    mul_nonneg (pow_nonneg lp 5) (D.back_nn x H (D.k-5))]

lemma even_shift (D : Core V) (x : V) (H : Finset V) {l : ℝ}
    (hl : l ≤ D.lam) (h : D.K = D.k+1) :
    D.dens x H D.k/2 + ((1+l)/2) * D.back x H D.k ≤ D.U x H := by
  have e : D.m-2-D.k = D.k := by have := D.sum_k; omega
  rw [U,h,back,e]
  linarith only [mul_le_mul_of_nonneg_right hl (D.back_nn x H D.k)]

lemma Rthree (D : Core V) (v x : V) :
    D.R v (D.B x 3) = (D.dens v (D.B x 2) D.k + D.dens v (D.Lr x 3) D.k +
      (D.dens v (D.B x 2) D.K + D.dens v (D.Lr x 3) D.K))/2 := by
  rw [R,← D.split_ball x 2,D.dsum _ _ (D.ds_ball x 2),D.dsum _ _ (D.ds_ball x 2)]

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma ten_shift (hx : x ∈ D.F) (hm : D.m = 10)
    (cap : D.a x 2 ≤ scaled (aCap D.m)) (v : V) :
    1/2*D.R v (D.B x 3) ≤ D.U v (D.Lr x 3) := by
  have l : D.lam = 7/8 := by norm_num [lam,t,hm,T]
  have wt : weights (7/8) (9/4) (7/20) (7/20) (7/20) 0 (1/4) :=
    .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  norm_num [scaled,aCap,hm] at cap
  have a := packet3 hx wt l.ge (by linarith) v 4
  have b := packet3 hx wt l.ge (by linarith) v 5
  rw [D.Rthree]
  norm_num [U,k,K,hm,back,l] at a b ⊢
  linarith only [a,b,D.dnn v (D.Lr x 3) 4,D.dnn v (D.Lr x 3) 5,
    D.dnn v (D.Lr x 3) 6,D.dnn v (D.Lr x 3) 7,D.dnn v (D.Lr x 3) 8]

lemma odd_shift (hx : x ∈ D.F) (lo : 11 ≤ D.m) (eq : D.K = D.k)
    (cap : D.a x 2 ≤ scaled (aCap D.m)) (v : V) :
    D.R v (D.B x 3) ≤ D.U v (D.Lr x 3) := by
  have l : 39/44 ≤ D.lam := by
    have hi := D.m16
    interval_cases hm : D.m <;> norm_num [lam,t,hm,T]
  have wt : weights (39/44) (11/5) (39/44) ((39/44)^2) ((39/44)^3) ((39/44)^4) 1 :=
    .inr (.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
  norm_num [scaled,aCap,show D.m ≠ 10 by omega] at cap
  have a := packet3 hx wt l (by linarith) v D.K
  have b := D.first_five v (D.Lr x 3) (by norm_num) l (by unfold k; omega)
  rw [D.Rthree,U]
  rw [← eq] at b ⊢
  linarith only [a,b]

lemma even_case (hx : x ∈ D.F) (lo : 12 ≤ D.m) (eq : D.K = D.k+1)
    (cap : D.a x 2 ≤ scaled (aCap D.m)) (v : V) :
    D.R v (D.B x 3) ≤ D.U v (D.Lr x 3) := by
  have l : 43/48 ≤ D.lam := by
    have hi := D.m16
    interval_cases hm : D.m <;> norm_num [lam,t,hm,T]
  have wt : weights (43/48) (11/5) (44/100) (40/100) (36/100) (32/100) (1/2) :=
    .inr (.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
  norm_num [scaled,aCap,show D.m ≠ 10 by omega] at cap
  have a := packet3 hx wt l (by linarith) v D.k
  have b := packet3 hx wt l (by linarith) v D.K
  have d := D.first_five v (D.Lr x 3) (by norm_num) l (by unfold k; omega)
  have e := D.even_shift v (D.Lr x 3) l eq
  rw [D.Rthree]
  rw [eq] at b d ⊢
  have nn := D.dnn v (D.Lr x 3)
  linarith only [a,b,d,e,nn (D.k+1),nn (D.k+2),nn (D.k+3),nn (D.k+4),nn (D.k+5)]

lemma third (hx : x ∈ D.F) (lo : 10 ≤ D.m) (cap : D.a x 2 ≤ scaled (aCap D.m)) :
    rho D.m * D.E x 3 ≤ D.W x 3 := by
  unfold E W
  rw [← D.avg_mul]
  apply avg_le (D.LF x 4)
  intro v _
  unfold rho
  split
  next h => exact ten_shift hx h cap _
  next h =>
    rw [one_mul]
    by_cases e : D.K = D.k
    · exact odd_shift hx (by omega) e cap _
    · apply even_case hx _ _ cap <;> unfold k K at * <;> omega

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

def qa (Z r : ℝ) := (23/20)*(Z-r/2)
def qb (Z p a : ℝ) := (23/20)*Z*(p-2-a)
def qc (Z H a b : ℝ) := Z*(a*(1-b)+23/20*b)-(a^2/2+H+a-1+23/20*b^2/2)
def gap (Z H r p a b : ℝ) := 4*qa Z r*qc Z H a b-(qb Z p a)^2

lemma middle (f : ℝ → ℝ) (l x u c : ℝ) (hl : l ≤ x) (hu : x ≤ u)
    (hc : 0 ≤ c) (fl : 0 < f l) (fu : 0 < f u)
    (eq : (u-l)*f x = (u-x)*f l+(x-l)*f u+c*(x-l)*(u-x)*(u-l)) : 0 < f x := by
  rcases hl.eq_or_lt with e|e
  · exact e ▸ fl
  have p := sub_pos.mpr e
  have q := sub_nonneg.mpr hu
  have h := sub_pos.mpr (e.trans_le hu)
  apply pos_of_mul_pos_right _ h.le
  rw [eq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg q fl.le) (mul_pos p fu))
    (mul_nonneg (mul_nonneg (mul_nonneg hc p.le) q) h.le)

lemma corners {Z H r p l u a b : ℝ} (qa0 : 0 < qa Z r)
    (al : l ≤ a) (au : a ≤ u) (bl : 7/10 ≤ b) (bu : b ≤ 6/5)
    (corn : 0 < gap Z H r p l (7/10) ∧ 0 < gap Z H r p l (6/5) ∧
            0 < gap Z H r p u (7/10) ∧ 0 < gap Z H r p u (6/5)) :
    0 < gap Z H r p a b := by
  obtain ⟨p1,p2,p3,p4⟩ := corn
  have line : ∀ x, 0 < gap Z H r p x (7/10) → 0 < gap Z H r p x (6/5) →
      0 < gap Z H r p x b := by
    intro x g h
    exact middle (gap Z H r p x) _ _ _ (2*qa Z r*(23/20)) bl bu (by positivity) g h
      (by unfold gap qb qc; ring)
  exact middle (fun v => gap Z H r p v b) _ _ _ (2*qa Z r+(23/20*Z)^2) al au
    (by positivity) (line _ p1 p2) (line _ p3 p4) (by unfold gap qb qc; ring)

lemma final_scalar {Z H r p a b c d e f : ℝ} (qa0 : 0 < qa Z r) (r0 : 0 ≤ r)
    (z0 : 0 ≤ Z) (c0 : 0 < c) (pos : 0 < gap Z H r p a b)
    (bc : Z*a*(1-b)+23/20*e ≤ a^2/2+H+a-1)
    (cd : Z*b*(1-c)+r*f ≤ b^2/2+e)
    (de : Z*c*(1-d) ≤ c^2/2+f)
    (maxp : 1+a+b+c+r*d ≤ p+r-1) : False := by
  have bot : qa Z r*c^2-qb Z p a*c+qc Z H a b ≤ 0 := by
    unfold qa qb qc
    linarith only [bc,cd,mul_le_mul_of_nonneg_left de r0,
      mul_le_mul_of_nonneg_left maxp (mul_nonneg z0 c0.le)]
  unfold gap at pos
  linarith only [pos,sq_nonneg (2*qa Z r*c-qb Z p a),mul_nonpos_of_nonneg_of_nonpos qa0.le bot]

end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

namespace Core
variable {D : Core V} {x y : V} {H J L : Finset V} {i j : ℕ}

lemma check_corners (D : Core V) (lo : 10 ≤ D.m) :
    let G := gap D.Z D.H0 (rho D.m) (scaled (pCap D.m))
    let u := scaled (aCap D.m)
    0 < G D.lam (7/10) ∧ 0 < G D.lam (6/5) ∧ 0 < G u (7/10) ∧ 0 < G u (6/5) := by
  have hi := D.m16
  interval_cases hm : D.m <;>
    norm_num [gap,qa,qb,qc,H0,Z,k,K,z,lam,t,hm,T,rho,scaled,aCap,pCap]

lemma big (D : Core V) (lo : 10 ≤ D.m) : False := by
  obtain ⟨x,hx,bd⟩ := D.find_root
  obtain ⟨au,bu,lim⟩ := upper hx bd lo
  obtain ⟨bl,c0⟩ := lower hx lo au bu
  have qa0 : 0 < qa D.Z (rho D.m) := by
    unfold qa rho
    split <;> linarith [D.Zge]
  have rp : 0 ≤ rho D.m := by unfold rho; split <;> norm_num
  have pos := corners qa0 (amin hx) au bl bu (D.check_corners lo)
  have a := top_two hx (by omega)
  rw [rate,if_neg (by omega),if_neg (by omega)] at a
  rw [D.Pstep x 3,D.Pstep x 2,p_two hx] at lim
  refine final_scalar qa0 rp D.Zp.le c0 pos a (f := D.E x 3) ?_ ?_ lim
  · linarith only [layers hx 2 (by omega),third hx lo au]
  · linarith only [layers hx 3 (by omega),D.Wnn x 4]

lemma impossible (D : Core V) : False := by
  have h := D.m6
  rcases (show D.m = 6 ∨ D.m = 7 ∨ (D.m = 8 ∨ D.m = 9) ∨ 10 ≤ D.m by omega) with e|e|e|e
  · exact D.six e
  · exact D.seven e
  · exact D.small_case e
  · exact D.big e

end Core
end Mid
end

open Finset
open scoped Classical
noncomputable section
namespace Mid
open Girth
variable {V : Type}

variable {F : Finset V} {A : V → V → Prop} {μ : V → ℝ} {m : ℕ}

lemma supported (ne : F.Nonempty) (pos : ∀ v ∈ F, 0 < μ v)
    (out : ∀ v ∈ F, 1 ≤ mass A F μ v) :
    ∃ (G : Finset V) (ν : V → ℝ), G ⊆ F ∧ G.Nonempty ∧ (∀ v ∈ G, 0 < ν v) ∧
      (∀ v ∈ G, mass A G ν v = 1) ∧ (∑ v ∈ G, ν v) ≤ ∑ v ∈ F, μ v := by
  let B := fun v u => v ∈ F ∧ A v u
  have eq : ∀ v ∈ F, ∀ (H : Finset V) (ρ : V → ℝ), mass B H ρ v = mass A H ρ v := by
    intro v hv H ρ
    unfold mass
    apply sum_congr _ (fun _ _ => rfl)
    ext
    simp [B,hv]
  obtain ⟨G,ν,ng,pg,og,tg⟩ := Girth.normalize (A := B) ne pos
    (fun v hv => (out _ hv).trans_eq (eq v hv F μ).symm)
  have sub : G ⊆ F := by
    intro v hv
    by_contra miss
    have a := og v hv
    simp [mass,B,miss] at a
  exact ⟨G,ν,sub,ng,pg,fun v hv => (eq v (sub hv) G ν).symm.trans (og v hv),tg⟩

theorem order (free : Free A m) (lo : 6 ≤ m) (hi : m ≤ 16)
    (ne : F.Nonempty) (pos : ∀ v ∈ F, 0 < μ v)
    (σ : ℝ) (sp : 0 < σ) (out : ∀ v ∈ F, σ ≤ mass A F μ v) :
    T m * σ ≤ ∑ v ∈ F, μ v := by
  have tp : 0 < T m := by interval_cases m <;> norm_num [T]
  induction F using Finset.strongInductionOn generalizing μ σ with
  | _ F ih =>
    let ν := fun v => μ v / σ
    have vp : ∀ v ∈ F, 0 < ν v := fun v hv => div_pos (pos v hv) sp
    have vo : ∀ v ∈ F, 1 ≤ mass A F ν v := by
      intro v hv
      unfold mass ν
      rw [← sum_div,one_le_div sp]
      exact out v hv
    rw [← le_div_iff₀ sp, sum_div]
    change T m ≤ ∑ v ∈ F, ν v
    by_contra! lt
    obtain ⟨G,ρ,sub,ng,pg,og,tg⟩ := supported ne vp vo
    apply Core.impossible (V := V) ⟨m,A,G,ρ,lo,hi,free,ng,pg,og,tg.trans_lt lt,?_⟩
    intro H h nh d ho
    have p : ∀ v ∈ H, 0 < ρ v := fun v hv => pg v (h.1 hv)
    rcases lt_or_ge 0 d with hd|hd
    · exact ih H (Finset.ssubset_of_ssubset_of_subset h sub) nh p d hd ho
    · exact (mul_nonpos_of_nonneg_of_nonpos tp.le hd).trans (sum_pos p nh).le

end Mid
end

open Girth Finset in
theorem Conjectures.CaccettaHaggkvist.ReturningWalkMidGirthOrderBound : (
by
  classical
  let T : ℕ → ℝ := fun m => match m with
    | 4 => 2618 / 1000 | 5 => 3414 / 1000 | 6 => 434 / 100 | 7 => 5324 / 1000
    | 8 => 621 / 100 | 9 => 716 / 100 | 10 => 8 | 11 => 88 / 10
    | 12 => 96 / 10 | 13 => 1044 / 100 | 14 => 113 / 10 | 15 => 1215 / 100
    | 16 => 13 | 17 => 1374 / 100 | 18 => 1464 / 100 | 19 => 1555 / 100
    | 20 => 165 / 10 | 21 => 174 / 10 | 22 => 183 / 10 | 23 => 192 / 10
    | 24 => 201 / 10 | 25 => 21 | 26 => 22 | 27 => 2295 / 100
    | 28 => 238 / 10 | 29 => 2465 / 100 | 30 => 255 / 10 | 31 => 2635 / 100
    | _ => 17 / 20 * (m : ℝ)
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ∀ (A : Rel) (μ : V → ℝ) (σ : ℝ) (m : ℕ),
      (∀ i, ¬ A i i) → (∀ v, 0 < μ v) → 0 < σ → (∀ v, σ ≤ ∑ u ∈ Out A v, μ u) →
      6 ≤ m → m ≤ 16 → (∀ k, 2 ≤ k → k < m → ¬ Cycle A k) →
      T m * σ ≤ ∑ v : V, μ v
) := by
  classical
  intro T' V _ _ R O C A μ σ m ir pos sp out lo hi hc
  exact Mid.order (A := A) (μ := μ) (free_of ir hc) lo hi univ_nonempty
    (fun v _ => pos v) σ sp (fun v _ => out v)
