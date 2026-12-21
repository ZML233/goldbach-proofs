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
private theorem sbFour (F : ℝ → ℝ) (ev : ∀ t, F (-t) = F t) (nn : ∀ t, 0 ≤ F t)
    (d e f g : ℝ) (hz : F (g+f+e+d) = 0) :
    sbD g (sbD f (sbD e (sbD d F))) 0 ≤
      2*(F (g+d-e-f) + F (g+e-d-f) + F (g+f-d-e)) := by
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
  linarith only [hz, nn (g+f+e-d), nn (g+f-e+d), nn (g-f+e+d), nn (g-f-e-d)]

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.RoughSevenSupportBands : (by
  classical
  exact
    let V := fun xs : List ℝ =>
      (xs.foldr (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x))
        (fun t : ℝ => (max t 0)^2)) 0
    ∀ a b c d e f g : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f → f ≤ g →
      let s := a+b+c
      let h := (s+d+e+f+g)/2
      let z := max (V [a,b,c,d,e,f,g]) 0
      let R := fun t : ℝ => min (8*a*b)
        ((max (s - |t|) 0)^2 - (max (s - |t| - 2*a) 0)^2)
      let I := fun t : ℝ => if t < h then (1 : ℝ) else 0
      z ≤ 2*(R (g+d-e-f) + R (g+e-d-f) + R (g+f-d-e)) ∧
      2*(R (g+d-e-f) + R (g+e-d-f) + R (g+f-d-e)) ≤
        16*a*b*(I (max (d+g) (e+f)) + I (e+g) + I (f+g)) ∧
      (0 < z → d+g < h ∧ e+f < h)) := by
  classical
  refine fun a b c d e f g ha hab hbc hcd hde hef hfg => ?_
  let F := sbD a (sbD b (sbD c sbQ))
  let s := a+b+c
  let h := (s+d+e+f+g)/2
  let R := fun t : ℝ => min (8*a*b) (sbQ (s-|t|) - sbQ (s-|t|-2*a))
  let I := fun t : ℝ => if t < h then (1 : ℝ) else 0
  let z := max (sbD a (sbD b (sbD c (sbD d (sbD e (sbD f (sbD g sbQ)))))) 0) 0
  let B := 2*(R (g+d-e-f) + R (g+e-d-f) + R (g+f-d-e))
  let J := 16*a*b*(I (max (d+g) (e+f)) + I (e+g) + I (f+g))
  change z ≤ B ∧ B ≤ J ∧ (0 < z → d+g < h ∧ e+f < h)
  obtain ⟨ev, bounds, vanish⟩ := sbTriple ha hab hbc
  have low (t : ℝ) : 0 ≤ F t := (bounds t).1
  have up (t : ℝ) : F t ≤ R t := (bounds t).2
  have pos (t : ℝ) : 0 ≤ R t := (low t).trans (up t)
  have hz : z ≤ B := by
    unfold z B
    apply max_le
    · rw [sbSwap f g, sbSwap e g, sbSwap d g, sbSwap c g, sbSwap b g, sbSwap a g,
          sbSwap e f, sbSwap d f, sbSwap c f, sbSwap b f, sbSwap a f,
          sbSwap d e, sbSwap c e, sbSwap b e, sbSwap a e,
          sbSwap c d, sbSwap b d, sbSwap a d]
      have v : F (g+f+e+d) = 0 := vanish _ (by change a+b+c ≤ g+f+e+d; linarith)
      refine (sbFour F ev low d e f g v).trans ?_
      linarith only [up (g+d-e-f), up (g+e-d-f), up (g+f-d-e)]
    · linarith only [pos (g+d-e-f), pos (g+e-d-f), pos (g+f-d-e)]
  have cap (t u : ℝ) (k : h ≤ u → s ≤ |t|) : R t ≤ 8*a*b * I u := by
    unfold I
    split
    · rw [mul_one]
      exact min_le_left _ _
    · rename_i hu
      have ht := k (le_of_not_gt hu)
      rw [mul_zero]
      unfold R
      refine (min_le_right _ _).trans ?_
      rw [sbZero (sub_nonpos.mpr ht), sbZero (show s-|t|-2*a ≤ 0 by linarith)]
      exact sub_nonpos.mpr le_rfl
  have hB : B ≤ J := by
    have i := cap (g+d-e-f) (max (d+g) (e+f)) (by
      unfold h
      intro hu
      rcases le_max_iff.mp hu with hh|hh
      · linarith [le_abs_self (g+d-e-f)]
      · linarith [neg_le_abs (g+d-e-f)])
    have j := cap (g+e-d-f) (e+g) (by
      unfold h
      intro hu
      linarith [le_abs_self (g+e-d-f)])
    have k := cap (g+f-d-e) (f+g) (by
      unfold h
      intro hu
      linarith [le_abs_self (g+f-d-e)])
    unfold B J
    linarith only [i,j,k]
  refine ⟨hz, hB, ?_⟩
  intro hp
  have hj := lt_of_lt_of_le hp (hz.trans hB)
  suffices hm : max (d+g) (e+f) < h from max_lt_iff.mp hm
  by_contra bad
  have he : h ≤ e+g := (le_of_not_gt bad).trans (max_le (by linarith) (by linarith))
  have hf : h ≤ f+g := by linarith
  unfold J I at hj
  rw [if_neg bad, if_neg (not_lt.mpr he), if_neg (not_lt.mpr hf)] at hj
  linarith only [hj]
