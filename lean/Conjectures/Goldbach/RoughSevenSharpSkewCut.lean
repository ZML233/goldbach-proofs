import Mathlib

private noncomputable def sbQ (x : ℝ) := (max x 0)^2

private noncomputable def sbD (a : ℝ) (F : ℝ → ℝ) (t : ℝ) := F (t+a) - F (t-a)

private noncomputable def sbH (a b x : ℝ) :=
  sbQ x - sbQ (x-2*a) - sbQ (x-2*b) + sbQ (x-2*a-2*b)

private theorem sbSwap (a b : ℝ) (F : ℝ → ℝ) :
    sbD a (sbD b F) = sbD b (sbD a F) := by
  funext t
  simp only [sbD]
  rw [show t+a+b = t+b+a by ring, show t+a-b = t-b+a by ring,
      show t-a+b = t+b-a by ring, show t-a-b = t-b-a by ring]
  ring

private theorem sbZero {x : ℝ} (hx : x ≤ 0) : sbQ x = 0 := by
  simp [sbQ, max_eq_right hx]

private theorem sbMono {x y : ℝ} (h : x ≤ y) : sbQ x ≤ sbQ y :=
  pow_le_pow_left₀ (le_max_right x 0) (max_le_max h le_rfl) 2

private theorem sbReflect (a b x : ℝ) :
    sbH a b x + sbH a b (2*a+2*b-x) = 8*a*b := by
  have k (u : ℝ) : sbQ u + sbQ (-u) = u^2 := by
    rcases le_total u 0 with h|h
    · rw [sbZero h]
      simp [sbQ, max_eq_left (neg_nonneg.mpr h)]
    · rw [sbZero (neg_nonpos.mpr h)]
      simp [sbQ, max_eq_left h]
  unfold sbH
  rw [show 2*a+2*b-x-2*a-2*b = -x by ring,
      show 2*a+2*b-x-2*b = -(x-2*a) by ring,
      show 2*a+2*b-x-2*a = -(x-2*b) by ring,
      show 2*a+2*b-x = -(x-2*a-2*b) by ring]
  linarith only [k x, k (x-2*a), k (x-2*b), k (x-2*a-2*b)]

private theorem sbSmall {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ≤ 2*b) :
    sbH a b x = sbQ x - sbQ (x-2*a) := by
  unfold sbH
  rw [sbZero (show x-2*b ≤ 0 by linarith),
      sbZero (show x-2*a-2*b ≤ 0 by linarith)]
  ring

private theorem sbBound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    0 ≤ sbH a b x ∧ sbH a b x ≤ 8*a*b ∧ sbH a b x ≤ sbQ x - sbQ (x-2*a) := by
  have top (y : ℝ) : sbH a b y ≤ sbQ y - sbQ (y-2*a) := by
    unfold sbH
    linarith only [sbMono (show y-2*a-2*b ≤ y-2*b by linarith)]
  have low (y : ℝ) : 0 ≤ sbH a b y := by
    rcases le_total y (2*b) with h|h
    · rw [sbSmall ha hab h]
      exact sub_nonneg.mpr (sbMono (by linarith))
    · have hq := sbMono (show 2*a+2*b-y ≤ 2*a by linarith)
      have hn : 0 ≤ sbQ (2*a+2*b-y-2*a) := sq_nonneg _
      rw [show sbQ (2*a) = (2*a)^2 by unfold sbQ; rw [max_eq_left (by linarith)]] at hq
      nlinarith only [hq, hn, top (2*a+2*b-y), sbReflect a b y,
        mul_le_mul_of_nonneg_left hab ha, sq_nonneg a]
  exact ⟨low x, by linarith only [sbReflect a b x, low (2*a+2*b-x)], top x⟩

set_option maxHeartbeats 1200000 in
private theorem sbTriple {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    let F := sbD a (sbD b (sbD c sbQ))
    let s := a+b+c
    (∀ t, F (-t) = F t) ∧
    (∀ t, 0 ≤ F t ∧ F t ≤ min (8*a*b) (sbQ (s-|t|) - sbQ (s-|t|-2*a))) ∧
    (∀ t, s ≤ t → F t = 0) := by
  let F := sbD a (sbD b (sbD c sbQ))
  let s := a+b+c
  have form (t : ℝ) : F t = sbH a b (s+t) - sbH a b (s+t-2*c) := by
    simp only [F, sbD, sbH]
    rw [show t+a+b+c = s+t by unfold s; ring]
    rw [show t+a+b-c = s+t-2*c by unfold s; ring]
    rw [show t+a-b+c = s+t-2*b by unfold s; ring]
    rw [show t+a-b-c = s+t-2*c-2*b by unfold s; ring]
    rw [show t-a+b+c = s+t-2*a by unfold s; ring]
    rw [show t-a+b-c = s+t-2*c-2*a by unfold s; ring]
    rw [show t-a-b+c = s+t-2*a-2*b by unfold s; ring]
    rw [show t-a-b-c = s+t-2*c-2*a-2*b by unfold s; ring]
    ring
  have ev (t : ℝ) : F (-t) = F t := by
    rw [form, form]
    have i := sbReflect a b (s+t)
    have j := sbReflect a b (s+t-2*c)
    rw [show 2*a+2*b-(s+t) = s + -t - 2*c by unfold s; ring] at i
    rw [show 2*a+2*b-(s+t-2*c) = s + -t by unfold s; ring] at j
    linarith only [i,j]
  have rep (t : ℝ) : F t = sbH a b (s-|t|) - sbH a b (s-|t|-2*c) := by
    have eq : F t = F (-|t|) := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h, ev]
      · rw [abs_of_nonpos h, neg_neg]
    exact eq.trans (by simpa only [sub_eq_add_neg] using form (-|t|))
  have vanish (y : ℝ) (hy : y ≤ 0) : sbH a b y = 0 := by
    rw [sbSmall ha hab (by linarith : y ≤ 2*b), sbZero hy,
        sbZero (show y-2*a ≤ 0 by linarith), sub_zero]
  refine ⟨ev, ?_, ?_⟩
  · intro t
    change 0 ≤ F t ∧ F t ≤ min (8*a*b) (sbQ (s-|t|) - sbQ (s-|t|-2*a))
    rw [rep]
    let x := s-|t|
    obtain ⟨hx, ht, hq⟩ := sbBound ha hab x
    have hy := sbBound ha hab (x-2*c)
    refine ⟨?_, le_trans (sub_le_self _ hy.1) (le_min ht hq)⟩
    apply sub_nonneg.mpr
    change sbH a b (x-2*c) ≤ sbH a b x
    by_cases h : x ≤ 2*c
    · rw [vanish _ (sub_nonpos.mpr h)]
      exact hx
    · have h₁ := sbMono (show 2*a+2*b-x ≤ 2*a by linarith)
      have h₂ := sbMono (show x-2*c ≤ 2*a by unfold x s; linarith [abs_nonneg t])
      have hv : sbQ (2*a) = (2*a)^2 := by unfold sbQ; rw [max_eq_left (by linarith)]
      rw [hv] at h₁ h₂
      have h₃ : 0 ≤ sbQ (2*a+2*b-x-2*a) := sq_nonneg _
      have h₄ : 0 ≤ sbQ (x-2*c-2*a) := sq_nonneg _
      nlinarith only [h₁, h₂, h₃, h₄, hy.2.2, (sbBound ha hab (2*a+2*b-x)).2.2,
        sbReflect a b x, mul_le_mul_of_nonneg_left hab ha]
  · intro t ht
    change s ≤ t at ht
    change F t = 0
    rw [rep, vanish (s-|t|) (by linarith [le_abs_self t]),
        vanish (s-|t|-2*c) (by linarith [le_abs_self t]), sub_zero]

set_option maxHeartbeats 1500000 in
private theorem sbFour (F : ℝ → ℝ) (ev : ∀ t, F (-t) = F t)
    (d e f g : ℝ) (hz : F (g+f+e+d) = 0) :
    sbD g (sbD f (sbD e (sbD d F))) 0 =
      2*(F (g+d-e-f) + F (g+e-d-f) + F (g+f-d-e) - F (g-f-e-d) - F (g+f+e-d) - F (g+f-e+d) - F (g-f+e+d)) := by
  simp only [sbD, zero_add, zero_sub]
  rw [show g+f-e-d = g+f-d-e by ring]
  rw [show g-f+e-d = g+e-d-f by ring]
  rw [show g-f-e+d = g+d-e-f by ring]
  rw [show -g+f+e+d = -(g-f-e-d) by ring, ev]
  rw [show -g+f+e-d = -(g+d-e-f) by ring, ev]
  rw [show -g+f-e+d = -(g+e-d-f) by ring, ev]
  rw [show -g+f-e-d = -(g-f+e+d) by ring, ev]
  rw [show -g-f+e+d = -(g+f-d-e) by ring, ev]
  rw [show -g-f+e-d = -(g+f-e+d) by ring, ev]
  rw [show -g-f-e+d = -(g+f+e-d) by ring, ev]
  rw [show -g-f-e-d = -(g+f+e+d) by ring, ev]
  linarith only [hz]

set_option maxHeartbeats 1500000 in

private theorem skForm {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (t : ℝ) :
    sbD a (sbD b (sbD c sbQ)) t =
    sbH a b (a+b+c-t) - sbH a b (a+b+c-t-2*c) := by
  let F := sbD a (sbD b (sbD c sbQ))
  let s := a+b+c
  have form (t : ℝ) : F t = sbH a b (s+t) - sbH a b (s+t-2*c) := by
    simp only [F, sbD, sbH]
    rw [show t+a+b+c = s+t by unfold s; ring]
    rw [show t+a+b-c = s+t-2*c by unfold s; ring]
    rw [show t+a-b+c = s+t-2*b by unfold s; ring]
    rw [show t+a-b-c = s+t-2*c-2*b by unfold s; ring]
    rw [show t-a+b+c = s+t-2*a by unfold s; ring]
    rw [show t-a+b-c = s+t-2*c-2*a by unfold s; ring]
    rw [show t-a-b+c = s+t-2*a-2*b by unfold s; ring]
    rw [show t-a-b-c = s+t-2*c-2*a-2*b by unfold s; ring]
    ring
  have ev : F (-t) = F t := (sbTriple ha hab hbc).1 t
  change F t = sbH a b (s-t) - sbH a b (s-t-2*c)
  rw [← ev]
  simpa only [sub_eq_add_neg] using form (-t)

private noncomputable def skV (a b c d e f g : ℝ) :=
  sbD a (sbD b (sbD c (sbD d (sbD e (sbD f (sbD g sbQ)))))) 0

private theorem skExpand {a b c d e f g : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g) :
    let F := sbD a (sbD b (sbD c sbQ))
    skV a b c d e f g = 2*(F (g+d-e-f) + F (g+e-d-f) + F (g+f-d-e) -
      F (g-f-e-d) - F (g+f+e-d) - F (g+f-e+d) - F (g-f+e+d)) := by
  unfold skV
  rw [sbSwap f g, sbSwap e g, sbSwap d g, sbSwap c g, sbSwap b g, sbSwap a g,
      sbSwap e f, sbSwap d f, sbSwap c f, sbSwap b f, sbSwap a f,
      sbSwap d e, sbSwap c e, sbSwap b e, sbSwap a e,
      sbSwap c d, sbSwap b d, sbSwap a d]
  obtain ⟨ev, _, vanish⟩ := sbTriple ha hab hbc
  exact sbFour _ ev d e f g (vanish _ (by change a+b+c ≤ g+f+e+d; linarith))

private theorem skQ {x : ℝ} (hx : 0 ≤ x) : sbQ x = x^2 := by
  unfold sbQ
  rw [max_eq_left hx]

private theorem skInc {a x y : ℝ} (ha : 0 ≤ a) (h : x ≤ y) :
    sbQ x - sbQ (x-2*a) ≤ sbQ y - sbQ (y-2*a) := by
  by_cases l : x-2*a ≤ 0
  · rw [sbZero l, sub_zero]
    by_cases r : y-2*a ≤ 0
    · rw [sbZero r, sub_zero]
      exact sbMono h
    · refine (sbMono (by linarith : x ≤ 2*a)).trans ?_
      rw [skQ (by linarith : 0 ≤ 2*a), skQ (by linarith : 0 ≤ y), skQ (by linarith : 0 ≤ y-2*a)]
      nlinarith [mul_nonneg ha (by linarith : 0 ≤ y-2*a)]
  · rw [skQ (by linarith : 0 ≤ x), skQ (by linarith : 0 ≤ x-2*a),
        skQ (by linarith : 0 ≤ y), skQ (by linarith : 0 ≤ y-2*a)]
    nlinarith [mul_le_mul_of_nonneg_left h ha]

private noncomputable def skR := (8 - 2 * Real.sqrt 6) / 5

private theorem skRoot : 3/5 ≤ skR ∧ skR ≤ 1 ∧ 8 - 16*skR + 5*skR^2 = 0 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have p := Real.sqrt_nonneg 6
  unfold skR
  refine ⟨?_,?_,?_⟩ <;> nlinarith

set_option maxHeartbeats 1500000 in
private theorem skQuad {a b x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hxb : x ≤ a+b-skR*b)
    (hy : 2*b ≤ y) (hyl : x+2*skR*b ≤ y) (hyu : y ≤ 2*a+2*b-x) :
    3*(sbQ x - sbQ (x-2*a)) ≤ 8*a*b - (2*a+2*b-y)^2 - (y-2*b)^2 := by
  let B := b-skR*b
  have hb := ha.trans hab
  have hB : 0 ≤ B := sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_right skRoot.2.1 hb)
  have hB' : B ≤ 2*b/5 := by unfold B; linarith only [mul_le_mul_of_nonneg_right skRoot.1 hb]
  have xB : x ≤ a+B := by unfold B; linarith only [hxb]
  have low : 8*a*b-4*a^2 ≤ 8*a*b - (2*a+2*b-y)^2 - (y-2*b)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2*a+2*b-y by linarith)]
  rw [skQ hx]
  rcases le_total (2*a) x with h|h
  · rw [skQ (by linarith : 0 ≤ x-2*a)]
    refine le_trans ?_ low
    nlinarith only [mul_le_mul_of_nonneg_left xB ha, mul_le_mul_of_nonneg_left hB' ha,
      mul_le_mul_of_nonneg_left (show a ≤ B by linarith) ha, mul_nonneg ha hb]
  rw [sbZero (by linarith : x-2*a ≤ 0), sub_zero]
  by_cases small : a ≤ b/2
  · refine le_trans ?_ low
    nlinarith only [mul_self_le_mul_self hx h, mul_le_mul_of_nonneg_left small ha]
  by_cases tiny : x ≤ a
  · refine le_trans ?_ low
    nlinarith only [mul_self_le_mul_self hx tiny, mul_le_mul_of_nonneg_left hab ha, sq_nonneg a]
  let z := x-a
  have hz : 0 ≤ z := by unfold z; linarith
  have hz' : z ≤ B := by unfold z; linarith
  have bound : (y-2*b-a)^2 ≤ (2*B-z)^2 := by
    have lo : -(2*B-z) ≤ y-2*b-a := by unfold B z; linarith only [hyl]
    have hi : y-2*b-a ≤ 2*B-z := by unfold z; linarith only [hyu,hB]
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have eq : 5*B^2 = 3*b^2 - 6*b*B := by
    unfold B
    have h0 := congrArg (fun w : ℝ => w*b^2) skRoot.2.2
    change (8-16*skR+5*skR^2)*b^2 = 0*b^2 at h0
    linarith only [h0]
  have edge : 3*(a+B)^2 + 2*B^2 + 2*a^2 ≤ 8*a*b := by
    nlinarith only [eq, mul_nonneg (sub_nonneg.mpr hab)
      (show 0 ≤ 5*a-3*b+6*B by
        have j : b/5 ≤ B := by
          unfold B
          have r : skR ≤ 4/5 := by
            unfold skR
            nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6), Real.sqrt_nonneg 6]
          linarith only [mul_le_mul_of_nonneg_right r hb]
        linarith)]
  have rem : 3*(a+z)^2 + 2*(2*B-z)^2 ≤ 3*(a+B)^2 + 2*B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 6*a-3*B+5*z by linarith)]
  unfold z at bound rem
  linarith only [edge,bound,rem]

set_option maxHeartbeats 1500000 in
private theorem skMain {a b c x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : 0 ≤ x) (hxb : x ≤ a+b-skR*b)
    (hyl : x+2*skR*b ≤ y) (hyu : y ≤ 2*a+2*b-x) :
    3*(sbQ x - sbQ (x-2*a)) ≤ sbH a b y - sbH a b (y-2*c) := by
  have hR := mul_le_mul_of_nonneg_right skRoot.1 (ha.trans hab)
  have ht : sbH a b (y-2*c) ≤ sbQ (y-2*b) := by
    refine (sbBound ha hab _).2.2.trans ?_
    exact (sub_le_self _ (show 0 ≤ sbQ (y-2*c-2*a) from sq_nonneg _)).trans (sbMono (by linarith))
  refine le_trans ?_ (sub_le_sub_left ht (sbH a b y))
  rcases le_total y (2*b) with hy|hy
  · rw [sbZero (by linarith : y-2*b ≤ 0), sub_zero, sbSmall ha hab hy, skQ hx,
        skQ (by linarith : 0 ≤ y)]
    rcases le_total y (2*a) with h|h
    · rw [sbZero (by linarith : x-2*a ≤ 0), sbZero (by linarith : y-2*a ≤ 0)]
      nlinarith only [mul_self_le_mul_self (by linarith : 0 ≤ 2*x) (by linarith : 2*x ≤ y), sq_nonneg x]
    rw [skQ (by linarith : 0 ≤ y-2*a)]
    rcases le_total x (2*a) with j|j
    · rw [sbZero (by linarith : x-2*a ≤ 0)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr j) (by linarith : 0 ≤ 2*y-2*a-x),
        mul_nonneg hx (by linarith : 0 ≤ y-2*x)]
    · rw [skQ (by linarith : 0 ≤ x-2*a)]
      nlinarith only [mul_nonneg ha (by linarith : 0 ≤ y-3*x+2*a)]
  · have r := sbReflect a b y
    rw [sbSmall ha hab (by linarith : 2*a+2*b-y ≤ 2*b),
        sbZero (by linarith : 2*a+2*b-y-2*a ≤ 0),
        skQ (by linarith : 0 ≤ 2*a+2*b-y)] at r
    rw [skQ (by linarith : 0 ≤ y-2*b)]
    linarith only [r, skQuad ha hab hx hxb hy hyl hyu]

set_option maxHeartbeats 1700000 in
private theorem skCut {a b c d e f g : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f) (hfg : f ≤ g)
    (hp : 0 < skV a b c d e f g) : g < e+f+skR*b := by
  by_contra h
  let F := sbD a (sbD b (sbD c sbQ))
  let x := a+b+c-(g+d-e-f)
  have hR := mul_le_mul_of_nonneg_right skRoot.1 (ha.trans hab)
  have hxb : x ≤ a+b-skR*b := by unfold x; linarith
  have hu : ∀ t, g+d-e-f ≤ t → F t ≤ sbQ x - sbQ (x-2*a) := by
    intro t ht
    unfold F
    rw [skForm ha hab hbc]
    refine (sub_le_self _ (sbBound ha hab _).1).trans ?_
    exact (sbBound ha hab _).2.2.trans (skInc ha (by unfold x; linarith))
  have nn (t : ℝ) : 0 ≤ F t := ((sbTriple ha hab hbc).2.1 t).1
  have key : 3*(sbQ x - sbQ (x-2*a)) ≤ F (g-f-e-d) := by
    rcases le_total x 0 with hx|hx
    · rw [sbZero hx, sbZero (by linarith : x-2*a ≤ 0)]
      linarith only [nn (g-f-e-d)]
    · unfold F
      have ev := (sbTriple ha hab hbc).1 (g-f-e-d)
      rw [← ev, skForm ha hab hbc]
      apply skMain ha hab hbc hx hxb
      · unfold x; linarith
      · unfold x; linarith
  have main : 0 < 2*(F (g+d-e-f) + F (g+e-d-f) + F (g+f-d-e) -
      F (g-f-e-d) - F (g+f+e-d) - F (g+f-e+d) - F (g-f+e+d)) :=
    lt_of_lt_of_eq hp (skExpand ha hab hbc hcd hde hef hfg)
  linarith only [main,key,hu (g+d-e-f) le_rfl,hu (g+e-d-f) (by linarith),
    hu (g+f-d-e) (by linarith),nn (g+f+e-d),nn (g+f-e+d),nn (g-f+e+d)]

set_option maxHeartbeats 1200000 in
private theorem skExample {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hka : k ≤ a) :
    skV a a a a a a (2*a+k) = 2*(8*a^2-16*a*k+5*k^2) := by
  let F := sbD a (sbD a (sbD a sbQ))
  have ht := skExpand ha le_rfl le_rfl le_rfl le_rfl le_rfl (show a ≤ 2*a+k by linarith)
  have zero : F (2*a+k+a+a-a) = 0 :=
    (sbTriple ha le_rfl le_rfl).2.2 _ (by change a+a+a ≤ 2*a+k+a+a-a; linarith)
  have p : F (2*a+k+a-a-a) = (2*a-k)^2 := by
    unfold F
    rw [skForm ha le_rfl le_rfl, show a+a+a-(2*a+k+a-a-a) = 2*a-k by ring]
    rw [sbSmall ha le_rfl (by linarith : 2*a-k ≤ 2*a),
        sbSmall ha le_rfl (by linarith : 2*a-k-2*a ≤ 2*a),
        sbZero (by linarith : 2*a-k-2*a ≤ 0), sbZero (by linarith : 2*a-k-2*a-2*a ≤ 0),
        skQ (by linarith : 0 ≤ 2*a-k)]
    ring
  have q : F (2*a+k-a-a-a) = 8*a^2-(2*a-k)^2-k^2 := by
    unfold F
    rw [skForm ha le_rfl le_rfl, show a+a+a-(2*a+k-a-a-a) = 4*a-k by ring]
    have r := sbReflect a a (4*a-k)
    rw [show 2*a+2*a-(4*a-k) = k by ring, sbSmall ha le_rfl (by linarith : k ≤ 2*a),
      sbZero (by linarith : k-2*a ≤ 0), skQ hk] at r
    rw [show 4*a-k-2*a = 2*a-k by ring, sbSmall ha le_rfl (by linarith : 2*a-k ≤ 2*a),
      sbZero (by linarith : 2*a-k-2*a ≤ 0), skQ (by linarith : 0 ≤ 2*a-k)]
    linarith only [r]
  change skV a a a a a a (2*a+k) = 2*(F (2*a+k+a-a-a) + F (2*a+k+a-a-a) +
    F (2*a+k+a-a-a) - F (2*a+k-a-a-a) - F (2*a+k+a+a-a) - F (2*a+k+a-a+a) -
    F (2*a+k-a+a+a)) at ht
  rw [show 2*a+k+a-a+a = 2*a+k+a+a-a by ring,
      show 2*a+k-a+a+a = 2*a+k+a+a-a by ring] at ht
  linarith only [ht, p, q, zero]

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.RoughSevenSharpSkewCut : (by
  classical
  exact
    let V := fun xs : List ℝ =>
      (xs.foldr (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x))
        (fun t : ℝ => (max t 0)^2)) 0
    let ρ := (8 - 2 * Real.sqrt 6) / 5
    (∀ a b c d e f g : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f → f ≤ g →
      0 < V [a,b,c,d,e,f,g] → g < e + f + ρ*b) ∧
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      V [1,1,1,1,1,1,2+y] = 2*(8-16*y+5*y^2)) ∧
    (∀ r : ℝ, r < ρ → ∃ a b c d e f g : ℝ,
      0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ f ∧ f ≤ g ∧
      a+b+c+d+e+f+g = 1 ∧ e+f+r*b ≤ g ∧ 0 < V [a,b,c,d,e,f,g])) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d e f g ha hab hbc hcd hde hef hfg hp
    exact skCut ha hab hbc hcd hde hef hfg hp
  · intro y hy hy'
    change skV 1 1 1 1 1 1 (2+y) = 2*(8-16*y+5*y^2)
    simpa using skExample (by norm_num : (0:ℝ) ≤ 1) hy hy'
  · intro r hr
    change r < skR at hr
    obtain ⟨y, hlow, hhigh⟩ := exists_between (max_lt hr
      (by linarith [skRoot.1] : 0 < skR))
    obtain ⟨ry, hy⟩ := max_lt_iff.mp hlow
    have hy' := hhigh.le.trans skRoot.2.1
    let a := (8+y)⁻¹
    have ha : 0 < a := by unfold a; positivity
    have hp : 0 < 8-16*y+5*y^2 := by
      have hd : 0 < 16-5*(skR+y) := by linarith [skRoot.2.1]
      nlinarith only [skRoot.2.2, mul_pos (sub_pos.mpr hhigh) hd]
    have mul : (8+y)*a = 1 := mul_inv_cancel₀ (by positivity)
    have bound : y*a ≤ a := by simpa using mul_le_mul_of_nonneg_right hy' ha.le
    have nn := mul_nonneg hy.le ha.le
    refine ⟨a,a,a,a,a,a,2*a+y*a,ha,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,
      by linarith,by linarith only [mul],by linarith only [mul_le_mul_of_nonneg_right ry.le ha.le],?_⟩
    change 0 < skV a a a a a a (2*a+y*a)
    rw [skExample ha.le nn bound]
    linarith only [mul_pos hp (sq_pos_of_pos ha)]
