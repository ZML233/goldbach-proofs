import Mathlib

namespace PeakDiff
open Finset
noncomputable section
private def D (x : ℝ) (F : ℝ → ℝ) (t : ℝ) := F (t+x)-F (t-x)
private def Q (x : ℝ) := (max x 0)^2
private theorem qm : Monotone Q := by
  intro x y h
  unfold Q
  gcongr
private theorem symQ (x : ℝ) : Q x + Q (-x) = x^2 := by
  unfold Q
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)];ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)];ring

private theorem pairP (x y u : ℝ) (hx : x = 1-2*u) (hy : y = -x) :
    Q x - Q y ≤ (1-2*u)^2 := by
  rw [hy,← hx]
  linarith [symQ x,show 0 ≤ Q (-x) from sq_nonneg _]
private theorem pairS (x y u : ℝ) (hx : x = 1-2*u) (hy : y = -x) (hu : u ≤ 1/2) :
    Q y - Q x ≤ -(1-2*u)^2 := by
  have h : 0 ≤ x := by linarith
  rw [hy,← hx]
  unfold Q
  rw [max_eq_left h,max_eq_right (by linarith : -x ≤ 0)]
  norm_num
private theorem pairT (x y u : ℝ) (hx : x = 1-2*u) (hy : y = -x) (hu : u ≤ 4/7) :
    Q y - Q x ≤ -(1-2*u)^2 + 2*(u-3/7)^2 := by
  rcases le_total u (1/2) with h|h
  · linarith [pairS x y u hx hy h,sq_nonneg (u-3/7)]
  have h1 : 0 ≤ -x := by linarith
  have h2 : -x ≤ u-3/7 := by linarith
  have hh : Q (-x) ≤ (u-3/7)^2 := by
    unfold Q
    rw [max_eq_left h1]
    exact pow_le_pow_left₀ h1 h2 2
  rw [hy,← hx]
  linarith [symQ x]

private def V (a b c d e f g : ℝ) := D a (D b (D c (D d (D e (D f (D g Q)))))) 0
private def sig (a b c d e f g : ℝ) :=
  (a-1/7)^2+(b-1/7)^2+(c-1/7)^2+(d-1/7)^2+(e-1/7)^2+(f-1/7)^2+(g-1/7)^2

-- Each complementary pair contributes at most its quadratic approximation,
-- with a correction only for triples whose sum exceeds one half.
set_option maxRecDepth 3500 in
set_option maxHeartbeats 5800000 in
private theorem central (a b c d e f g : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (hd : c ≤ d) (he' : d ≤ e) (hf : e ≤ f) (hg : f ≤ g)
    (he : a+b+c+d+e+f+g=1) (hw : e+f+g ≤ 4/7) :
    V a b c d e f g ≤ 4/7 - 4*sig a b c d e f g := by
  unfold V sig
  have h000 := pairP (0+a+b+c+d+e+f+g) (0-a-b-c-d-e-f-g) (0) (by linarith only [he]) (by ring)
  have h001 := pairS (0-a+b+c+d+e+f+g) (0+a-b-c-d-e-f-g) (a) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h002 := pairS (0+a-b+c+d+e+f+g) (0-a+b-c-d-e-f-g) (b) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h003 := pairP (0-a-b+c+d+e+f+g) (0+a+b-c-d-e-f-g) (a+b) (by linarith only [he]) (by ring)
  have h004 := pairS (0+a+b-c+d+e+f+g) (0-a-b+c-d-e-f-g) (c) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h005 := pairP (0-a+b-c+d+e+f+g) (0+a-b+c-d-e-f-g) (a+c) (by linarith only [he]) (by ring)
  have h006 := pairP (0+a-b-c+d+e+f+g) (0-a+b+c-d-e-f-g) (b+c) (by linarith only [he]) (by ring)
  have h007 := pairT (0-a-b-c+d+e+f+g) (0+a+b+c-d-e-f-g) (a+b+c) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h008 := pairS (0+a+b+c-d+e+f+g) (0-a-b-c+d-e-f-g) (d) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h009 := pairP (0-a+b+c-d+e+f+g) (0+a-b-c+d-e-f-g) (a+d) (by linarith only [he]) (by ring)
  have h010 := pairP (0+a-b+c-d+e+f+g) (0-a+b-c+d-e-f-g) (b+d) (by linarith only [he]) (by ring)
  have h011 := pairT (0-a-b+c-d+e+f+g) (0+a+b-c+d-e-f-g) (a+b+d) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h012 := pairP (0+a+b-c-d+e+f+g) (0-a-b+c+d-e-f-g) (c+d) (by linarith only [he]) (by ring)
  have h013 := pairT (0-a+b-c-d+e+f+g) (0+a-b+c+d-e-f-g) (a+c+d) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h014 := pairT (0+a-b-c-d+e+f+g) (0-a+b+c+d-e-f-g) (b+c+d) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h016 := pairS (0+a+b+c+d-e+f+g) (0-a-b-c-d+e-f-g) (e) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h017 := pairP (0-a+b+c+d-e+f+g) (0+a-b-c-d+e-f-g) (a+e) (by linarith only [he]) (by ring)
  have h018 := pairP (0+a-b+c+d-e+f+g) (0-a+b-c-d+e-f-g) (b+e) (by linarith only [he]) (by ring)
  have h019 := pairT (0-a-b+c+d-e+f+g) (0+a+b-c-d+e-f-g) (a+b+e) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h020 := pairP (0+a+b-c+d-e+f+g) (0-a-b+c-d+e-f-g) (c+e) (by linarith only [he]) (by ring)
  have h021 := pairT (0-a+b-c+d-e+f+g) (0+a-b+c-d+e-f-g) (a+c+e) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h022 := pairT (0+a-b-c+d-e+f+g) (0-a+b+c-d+e-f-g) (b+c+e) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h024 := pairP (0+a+b+c-d-e+f+g) (0-a-b-c+d+e-f-g) (d+e) (by linarith only [he]) (by ring)
  have h025 := pairT (0-a+b+c-d-e+f+g) (0+a-b-c+d+e-f-g) (a+d+e) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h026 := pairT (0+a-b+c-d-e+f+g) (0-a+b-c+d+e-f-g) (b+d+e) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h028 := pairT (0+a+b-c-d-e+f+g) (0-a-b+c+d+e-f-g) (c+d+e) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h032 := pairS (0+a+b+c+d+e-f+g) (0-a-b-c-d-e+f-g) (f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h033 := pairP (0-a+b+c+d+e-f+g) (0+a-b-c-d-e+f-g) (a+f) (by linarith only [he]) (by ring)
  have h034 := pairP (0+a-b+c+d+e-f+g) (0-a+b-c-d-e+f-g) (b+f) (by linarith only [he]) (by ring)
  have h035 := pairT (0-a-b+c+d+e-f+g) (0+a+b-c-d-e+f-g) (a+b+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h036 := pairP (0+a+b-c+d+e-f+g) (0-a-b+c-d-e+f-g) (c+f) (by linarith only [he]) (by ring)
  have h037 := pairT (0-a+b-c+d+e-f+g) (0+a-b+c-d-e+f-g) (a+c+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h038 := pairT (0+a-b-c+d+e-f+g) (0-a+b+c-d-e+f-g) (b+c+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h040 := pairP (0+a+b+c-d+e-f+g) (0-a-b-c+d-e+f-g) (d+f) (by linarith only [he]) (by ring)
  have h041 := pairT (0-a+b+c-d+e-f+g) (0+a-b-c+d-e+f-g) (a+d+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h042 := pairT (0+a-b+c-d+e-f+g) (0-a+b-c+d-e+f-g) (b+d+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h044 := pairT (0+a+b-c-d+e-f+g) (0-a-b+c+d-e+f-g) (c+d+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h048 := pairP (0+a+b+c+d-e-f+g) (0-a-b-c-d+e+f-g) (e+f) (by linarith only [he]) (by ring)
  have h049 := pairT (0-a+b+c+d-e-f+g) (0+a-b-c-d+e+f-g) (a+e+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h050 := pairT (0+a-b+c+d-e-f+g) (0-a+b-c-d+e+f-g) (b+e+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h052 := pairT (0+a+b-c+d-e-f+g) (0-a-b+c-d+e+f-g) (c+e+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h056 := pairT (0+a+b+c-d-e-f+g) (0-a-b-c+d+e+f-g) (d+e+f) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h064 := pairS (0+a+b+c+d+e+f-g) (0-a-b-c-d-e-f+g) (g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h065 := pairP (0-a+b+c+d+e+f-g) (0+a-b-c-d-e-f+g) (a+g) (by linarith only [he]) (by ring)
  have h066 := pairP (0+a-b+c+d+e+f-g) (0-a+b-c-d-e-f+g) (b+g) (by linarith only [he]) (by ring)
  have h067 := pairT (0-a-b+c+d+e+f-g) (0+a+b-c-d-e-f+g) (a+b+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h068 := pairP (0+a+b-c+d+e+f-g) (0-a-b+c-d-e-f+g) (c+g) (by linarith only [he]) (by ring)
  have h069 := pairT (0-a+b-c+d+e+f-g) (0+a-b+c-d-e-f+g) (a+c+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h070 := pairT (0+a-b-c+d+e+f-g) (0-a+b+c-d-e-f+g) (b+c+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h072 := pairP (0+a+b+c-d+e+f-g) (0-a-b-c+d-e-f+g) (d+g) (by linarith only [he]) (by ring)
  have h073 := pairT (0-a+b+c-d+e+f-g) (0+a-b-c+d-e-f+g) (a+d+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h074 := pairT (0+a-b+c-d+e+f-g) (0-a+b-c+d-e-f+g) (b+d+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h076 := pairT (0+a+b-c-d+e+f-g) (0-a-b+c+d-e-f+g) (c+d+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h080 := pairP (0+a+b+c+d-e+f-g) (0-a-b-c-d+e-f+g) (e+g) (by linarith only [he]) (by ring)
  have h081 := pairT (0-a+b+c+d-e+f-g) (0+a-b-c-d+e-f+g) (a+e+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h082 := pairT (0+a-b+c+d-e+f-g) (0-a+b-c-d+e-f+g) (b+e+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h084 := pairT (0+a+b-c+d-e+f-g) (0-a-b+c-d+e-f+g) (c+e+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h088 := pairT (0+a+b+c-d-e+f-g) (0-a-b-c+d+e-f+g) (d+e+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h096 := pairP (0+a+b+c+d+e-f-g) (0-a-b-c-d-e+f+g) (f+g) (by linarith only [he]) (by ring)
  have h097 := pairT (0-a+b+c+d+e-f-g) (0+a-b-c-d-e+f+g) (a+f+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h098 := pairT (0+a-b+c+d+e-f-g) (0-a+b-c-d-e+f+g) (b+f+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h100 := pairT (0+a+b-c+d+e-f-g) (0-a-b+c-d-e+f+g) (c+f+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h104 := pairT (0+a+b+c-d+e-f-g) (0-a-b-c+d-e+f+g) (d+f+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  have h112 := pairT (0+a+b+c+d-e-f-g) (0-a-b-c-d+e+f+g) (e+f+g) (by linarith only [he]) (by ring) (by linarith only [ha,hb,hc,hd,he',hf,hg,he,hw])
  unfold D
  linear_combination
    h000 + h001 + h002 + h003 + h004 + h005 + h006 + h007 + h008 + h009 + h010 + h011 + h012 + h013 + h014 + h016 + h017 + h018 + h019 + h020 + h021 + h022 + h024 + h025 + h026 + h028 + h032 + h033 + h034 + h035 + h036 + h037 + h038 + h040 + h041 + h042 + h044 + h048 + h049 + h050 + h052 + h056 + h064 + h065 + h066 + h067 + h068 + h069 + h070 + h072 + h073 + h074 + h076 + h080 + h081 + h082 + h084 + h088 + h096 + h097 + h098 + h100 + h104 + h112 +
    (50/7 - 6*(a+b+c+d+e+f+g))*he

private theorem firstMono {a : ℝ} (ha : 0 ≤ a) : Monotone (D a Q) := by
  intro x y h
  unfold D
  by_cases hy : y ≤ a
  · have e (z : ℝ) (hz : z ≤ 0) : Q z = 0 := by simp [Q,max_eq_right hz]
    rw [e (x-a) (by linarith),e (y-a) (by linarith)]
    exact sub_le_sub (qm (by linarith)) le_rfl
  have step (z : ℝ) (hz : a ≤ z) : Q (z+a) - Q (z-a) = 4*a*z := by
    unfold Q
    rw [max_eq_left (by linarith : 0 ≤ z+a),max_eq_left (by linarith : 0 ≤ z-a)]
    ring
  rw [step y (by linarith)]
  rcases le_total a x with hx|hx
  · rw [step x hx]; gcongr
  · have hh := qm (show x+a ≤ a+a by linarith)
    have hh' : Q (a-a) = 0 := by simp [Q]
    nlinarith [step a le_rfl,show 0 ≤ Q (x-a) from sq_nonneg _]

private theorem profile {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Monotone (D b (D a Q)) ∧ ∀ t, 0 ≤ D b (D a Q) t ∧ D b (D a Q) t ≤ 8*a*b := by
  let F := D b (D a Q)
  have fr (t : ℝ) : F t + F (-t) = 8*a*b := by
    unfold F D
    have u := symQ (t+b+a)
    have v := symQ (t+b-a)
    have w := symQ (t-b+a)
    have z := symQ (t-b-a)
    rw [show -(t+b+a) = -t-b-a by ring] at u
    rw [show -(t+b-a) = -t-b+a by ring] at v
    rw [show -(t-b+a) = -t+b-a by ring] at w
    rw [show -(t-b-a) = -t+b+a by ring] at z
    linarith only [u,v,w,z]
  have nonneg (t : ℝ) : 0 ≤ F t :=
    sub_nonneg.mpr (firstMono ha (show t-b ≤ t+b by linarith))
  have fl (t : ℝ) (ht : t ≤ 0) : F t = D a Q (t+b) := by
    change D a Q (t+b)-D a Q (t-b) = _
    have e (z : ℝ) (h : z ≤ 0) : Q z = 0 := by simp [Q,max_eq_right h]
    have z : D a Q (t-b) = 0 := by
      unfold D
      rw [e _ (by linarith),e _ (by linarith),sub_zero]
    rw [z,sub_zero]
  have lm (t u : ℝ) (h : t ≤ u) (hu : u ≤ 0) : F t ≤ F u := by
    rw [fl t (h.trans hu),fl u hu]
    exact firstMono ha (by linarith)
  have rm (t u : ℝ) (h : t ≤ u) (ht : 0 ≤ t) : F t ≤ F u := by
    linarith [lm (-u) (-t) (by linarith) (by linarith),fr t,fr u]
  constructor
  · intro t u h
    rcases le_total u 0 with hu|hu
    · exact lm t u h hu
    rcases le_total t 0 with ht|ht
    · exact (lm t 0 ht le_rfl).trans (rm 0 u hu le_rfl)
    · exact rm t u h ht
  · intro t
    change 0 ≤ F t ∧ F t ≤ _
    exact ⟨nonneg _,by linarith [nonneg (-t),fr t]⟩

-- Three differences of a monotone function with values in [0,M] lie in [-2M,M].
-- Pair the two-minus vertices of the sign cube with adjacent one-minus vertices.
private theorem three {F : ℝ → ℝ} {M : ℝ} (hm : Monotone F)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ M) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (t : ℝ) :
    -2*M ≤ D x (D y (D z F)) t ∧ D x (D y (D z F)) t ≤ M := by
  unfold D
  constructor
  · linarith only [
      hm (show t+x+y-z ≤ t+x+y+z by linarith),
      hm (show t-x-y-z ≤ t+x-y-z by linarith),
      (hF (t+x-y+z)).2,(hF (t-x+y+z)).2,
      (hF (t-x+y-z)).1,(hF (t-x-y+z)).1]
  · linarith only [
      hm (show t+x-y-z ≤ t+x+y-z by linarith),
      hm (show t-x+y-z ≤ t-x+y+z by linarith),
      hm (show t-x-y+z ≤ t+x-y+z by linarith),
      (hF (t+x+y+z)).2,(hF (t-x-y-z)).1]


private theorem outer (a b c d e f g : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (hd : c ≤ d) (he : d ≤ e) (hf : e ≤ f) (hg : f ≤ g) :
    V a b c d e f g ≤ 48*a*b := by
  have comm (x y : ℝ) (F : ℝ → ℝ) : D y (D x F) = D x (D y F) := by
    funext t
    unfold D
    rw [show t+y+x = t+x+y by ring,show t+y-x=t-x+y by ring,
      show t-y+x=t+x-y by ring,show t-y-x=t-x-y by ring]
    ring
  have eq : [a,b,c,d,e,f,g].foldr D Q = [g,f,e,d,c,b,a].foldr D Q :=
    (List.reverse_perm [a,b,c,d,e,f,g]).symm.foldr_eq' (fun x _ y _ => comm x y) Q
  have hpr := profile ha hb
  have h := three hpr.1 hpr.2 (show 0 ≤ e by linarith) (show 0 ≤ d by linarith)
    (show 0 ≤ c by linarith)
  change [a,b,c,d,e,f,g].foldr D Q 0 ≤ _
  rw [eq]
  let G := D e (D d (D c (D b (D a Q))))
  change G (0+g+f) - G (0+g-f) - (G (0-g+f)-G (0-g-f)) ≤ _
  linarith only [(h (0+g+f)).2,(h (0+g-f)).1,(h (0-g+f)).1,(h (0-g-f)).2]

end
end PeakDiff
open PeakDiff
set_option maxHeartbeats 950000 in

theorem Conjectures.Goldbach.RoughSevenSharpPeak : (by
  classical
  exact
    ∀ a b c d e f g : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f → f ≤ g →
      a+b+c+d+e+f+g = 1 →
      let xs := [a,b,c,d,e,f,g]
      let V := (xs.foldr
        (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x))
        (fun t : ℝ => (max t 0)^2)) 0
      let σ := (xs.map (fun x => (x-1/7)^2)).sum
      (e+f+g ≤ 4/7 → V ≤ 4/7 - 4*σ) ∧
      (4/7 < e+f+g → max V 0 < 27/49) ∧
      max V 0 ≤ 4/7 ∧
      (max V 0 = 4/7 ↔ a = g)) := by
  intro a b c d e f g ha hb hc hd he hf hg hs xs z σ
  have eq : σ = sig a b c d e f g := by
    unfold σ xs sig
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  have nn : 0 ≤ σ := by rw [eq]; unfold sig; positivity
  have mn (h : e+f+g ≤ 4/7) : z ≤ 4/7-4*σ := by
    rw [eq]
    exact central a b c d e f g ha hb hc hd he hf hg hs h
  have mx (h : 4/7 < e+f+g) : max z 0 < 27/49 := by
    refine max_lt ?_ (by norm_num)
    have hp : 0 ≤ a+b := by linarith
    have hh : a+b < 3/14 := by linarith
    have hu : z ≤ 48*a*b := outer a b c d e f g ha hb hc hd he hf hg
    nlinarith [sq_nonneg (a-b),mul_pos (sub_pos.mpr hh) (show 0 < 3/14 + (a+b) by linarith)]
  have up : max z 0 ≤ 4/7 := by
    rcases le_or_gt (e+f+g) (4/7) with h|h
    · exact max_le (by linarith [mn h]) (by norm_num)
    · linarith [mx h]
  refine ⟨mn,mx,up,?_,?_⟩
  · intro h
    have wh : e+f+g ≤ 4/7 := by by_contra! p; linarith [mx p]
    have hv : z = 4/7 := by rw [max_def] at h; split at h <;> linarith
    have iz : σ = 0 := by linarith [mn wh]
    rw [eq] at iz
    unfold sig at iz
    by_contra hne
    have hdif : 0 < (a-g)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith [sq_nonneg (a-g), sq_nonneg (a+g-2/7),sq_nonneg (b-1/7),
      sq_nonneg (c-1/7),sq_nonneg (d-1/7),sq_nonneg (e-1/7),sq_nonneg (f-1/7)]
  · intro h
    change max (V a b c d e f g) 0 = 4/7
    rw [show a = 1/7 by linarith, show b = 1/7 by linarith, show c = 1/7 by linarith,
        show d = 1/7 by linarith, show e = 1/7 by linarith, show f = 1/7 by linarith,
        show g = 1/7 by linarith]
    norm_num [V,D,Q,max_def]
