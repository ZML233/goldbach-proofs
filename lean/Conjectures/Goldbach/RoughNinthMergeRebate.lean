import Mathlib

namespace SkewDiff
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


private theorem qp {x : ℝ} (h : 0 ≤ x) : Q x = x^2 := by simp [Q,max_eq_left h]
private theorem qn {x : ℝ} (h : x ≤ 0) : Q x = 0 := by simp [Q,max_eq_right h]
private def H (a t : ℝ) := Q t - Q (t-2*a)
private theorem hm {a : ℝ} (ha : 0 ≤ a) : Monotone (H a) := by
  intro x y h
  have hh := firstMono ha (show x-a ≤ y-a by linarith)
  unfold D at hh
  rw [sub_add_cancel,sub_add_cancel,show x-a-a = x-2*a by ring,
    show y-a-a = y-2*a by ring] at hh
  exact hh
private theorem hsmall {a t : ℝ} (h : 0 ≤ t) (h' : t ≤ 2*a) : H a t = t^2 := by
  unfold H
  rw [qp h,qn (by linarith),sub_zero]
private theorem hlarge {a t : ℝ} (ha : 0 ≤ a) (h : 2*a ≤ t) : H a t = 4*a*(t-a) := by
  unfold H
  rw [qp (by linarith),qp (by linarith)]
  ring

private def F (a b : ℝ) := D b (D a Q)
private def U (a b c : ℝ) := D c (F a b)
private theorem evenU (a b c t : ℝ) : U a b c (-t) = U a b c t := by
  have fr (x : ℝ) : F a b x + F a b (-x) = 8*a*b := by
    unfold F D
    have u := symQ (x+b+a)
    have v := symQ (x+b-a)
    have w := symQ (x-b+a)
    have z := symQ (x-b-a)
    rw [show -(x+b+a) = -x-b-a by ring] at u
    rw [show -(x+b-a) = -x-b+a by ring] at v
    rw [show -(x-b+a) = -x+b-a by ring] at w
    rw [show -(x-b-a) = -x+b+a by ring] at z
    linarith only [u,v,w,z]
  unfold U D
  have x := fr (t+c)
  have y := fr (t-c)
  rw [show -(t+c) = -t-c by ring] at x
  rw [show -(t-c) = -t+c by ring] at y
  linarith only [x,y]

private theorem calcF {a b t : ℝ} (ha : 0 ≤ a) (_hb : a ≤ b) (ht : t ≤ b) :
    F a b t = H a (a+b+t) - Q (a+b+t-2*b) := by
  unfold F D H
  rw [qn (show t-b-a ≤ 0 by linarith), sub_zero,show t+b+a=a+b+t by ring,
    show t+b-a=a+b+t-2*a by ring,show t-b+a=a+b+t-2*b by ring]
private theorem calcU {a b c t : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (ht : 0 ≤ t) :
    U a b c t = F a b (c-t) - Q (a+b-c-t) := by
  rw [← evenU]
  change F a b (-t+c) - F a b (-t-c) = _
  rw [calcF ha hb (by linarith : -t-c ≤ b)]
  unfold H
  rw [qn (show a+b+(-t-c)-2*a ≤ 0 by linarith), qn (show a+b+(-t-c)-2*b ≤ 0 by linarith),
    sub_zero,sub_zero,show -t+c=c-t by ring,show a+b+(-t-c)=a+b-c-t by ring]

private theorem tailU {a b c t : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (ht : c ≤ t) :
    U a b c t = H a (a+b+c-t) := by
  rw [calcU ha hb hc (by linarith),calcF ha hb (by linarith),
    qn (show a+b+(c-t)-2*b ≤ 0 by linarith),qn (show a+b-c-t ≤ 0 by linarith),
    sub_zero,sub_zero,← add_sub_assoc]

private theorem support {a b c t : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (ht : a+b+c ≤ t) : U a b c t = 0 := by
  rw [tailU ha hb hc (by linarith)]
  unfold H
  rw [qn (by linarith),qn (by linarith),sub_zero]

private theorem expand (a b c d e f g : ℝ) :
    [a,b,c,d,e,f,g].foldr D Q 0 = 2 * (
      U a b c (g+f+e+d) + U a b c (g+d-e-f) + U a b c (g+e-d-f) + U a b c (g+f-d-e)
      - U a b c (g-d-e-f) - U a b c (g+d+e-f) - U a b c (g+d+f-e) - U a b c (g+e+f-d)) := by
  have comm (x y : ℝ) (P : ℝ → ℝ) : D y (D x P) = D x (D y P) := by
    funext t
    unfold D
    rw [show t+y+x = t+x+y by ring,show t+y-x=t-x+y by ring,
      show t-y+x=t+x-y by ring,show t-y-x=t-x-y by ring]
    ring
  have eq : [a,b,c,d,e,f,g].foldr D Q = [g,f,e,d,c,b,a].foldr D Q :=
    (List.reverse_perm [a,b,c,d,e,f,g]).symm.foldr_eq' (fun x _ y _ => comm x y) Q
  rw [eq]
  change D g (D f (D e (D d (U a b c)))) 0 = _
  unfold D
  simp only [zero_add,zero_sub]
  rw [
    show -g+f+e+d = -(g-d-e-f) by ring,
    show g-f+e+d = g+d+e-f by ring,
    show -g-f+e+d = -(g+f-d-e) by ring,
    show g+f-e+d = g+d+f-e by ring,
    show -g+f-e+d = -(g+e-d-f) by ring,
    show g-f-e+d = g+d-e-f by ring,
    show -g-f-e+d = -(g+e+f-d) by ring,
    show g+f+e-d = g+e+f-d by ring,
    show -g+f+e-d = -(g+d-e-f) by ring,
    show g-f+e-d = g+e-d-f by ring,
    show -g-f+e-d = -(g+d+f-e) by ring,
    show g+f-e-d = g+f-d-e by ring,
    show -g+f-e-d = -(g+d+e-f) by ring,
    show g-f-e-d = g-d-e-f by ring,
    show -g-f-e-d = -(g+f+e+d) by ring]
  simp only [evenU]
  ring


private theorem earn {a b c z : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (hz : 0 ≤ z) :
    let h := max ((a+b+c-z)/2) 0
    3*min a h*min b h + 3*Q (a+b-c-z) ≤ U a b c z := by
  intro h
  rw [calcU ha hb hc hz]
  rcases le_total (a+b+c-z) (2*b) with l|l
  · have eq : Q (a+b-c-z) = 0 := qn (by linarith)
    rw [eq,calcF ha hb (by linarith),qn (by linarith)]
    have e : H a (a+b+(c-z)) = H a (2*h) := by
      unfold h
      rcases le_total 0 ((a+b+c-z)/2) with j|j
      · rw [max_eq_left j,show 2*((a+b+c-z)/2) = a+b+(c-z) by ring]
      · rw [max_eq_right j]
        unfold H
        rw [qn (by linarith),qn (by linarith),qn (by linarith),qn (by linarith)]
    have h' : h ≤ b := max_le (by linarith) (by linarith)
    rw [e,min_eq_right h']
    rcases le_total a h with t|t
    · rw [min_eq_left t,hlarge ha (by linarith)]
      nlinarith
    · rw [min_eq_right t,hsmall (by unfold h; positivity) (by linarith)]
      nlinarith [sq_nonneg h]
  · have h' : b ≤ h := le_max_of_le_left (by linarith)
    rw [min_eq_left (hb.trans h'),min_eq_left h']
    let v := max (a+b-c-z) 0
    have v0 : 0 ≤ v := le_max_right _ _
    have va : v ≤ a := max_le (by linarith) ha
    have vlo : v+b-a ≤ c-z := by
      have : v ≤ c-z-b+a := max_le (by linarith) (by linarith)
      linarith
    have hu : F a b (v+b-a) ≤ F a b (c-z) := (profile ha hb).1 vlo
    rw [calcF ha hb (by linarith),hlarge ha (by linarith),
      show a+b+(v+b-a)-2*b=v by ring,qp v0] at hu
    change 3*a*b+3*v^2 ≤ F a b (c-z) - v^2
    nlinarith only [hu,mul_le_mul_of_nonneg_left hb ha,
      mul_nonneg (sub_nonneg.mpr va) (show 0 ≤ a+5*v by linarith)]

private theorem rebate {a b c d e f g : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (hd : c ≤ d) (he : d ≤ e) (hf : e ≤ f) (hg : d+e+f ≤ g) :
    let h := max ((a+b+c+d+e+f-g)/2) 0
    [a,b,c,d,e,f,g].foldr D Q 0 ≤ -6*min a h*min b h := by
  intro h
  let z := g-d-e-f
  have hz : 0 ≤ z := by unfold z; linarith
  have th := earn ha hb hc hz
  dsimp only at th
  rw [show a+b+c-z = a+b+c+d+e+f-g by unfold z;ring] at th
  have up (x : ℝ) (hx : z+2*c ≤ x) : U a b c x ≤ Q (a+b-c-z) := by
    rw [tailU ha hb hc (by linarith)]
    exact (sub_le_self _ (show 0 ≤ Q _ from sq_nonneg _)).trans (qm (by linarith))
  rw [expand,support ha hb hc (by linarith),support (t:=g+d+e-f) ha hb hc (by linarith),
    support (t:=g+d+f-e) ha hb hc (by linarith),support (t:=g+e+f-d) ha hb hc (by linarith)]
  change 2 * (_ + _ + _ + _ - U a b c z - _ - _ - _) ≤ _
  unfold h
  linarith only [th,up (g+d-e-f) (by unfold z;linarith),up (g+e-d-f) (by unfold z;linarith),
    up (g+f-d-e) (by unfold z;linarith)]

private theorem rev (xs : List ℝ) : xs.foldr D Q = xs.reverse.foldr D Q := by
  have comm (x y : ℝ) (P : ℝ → ℝ) : D y (D x P) = D x (D y P) := by
    funext t
    unfold D
    rw [show t+y+x = t+x+y by ring,show t+y-x=t-x+y by ring,
      show t-y+x=t+x-y by ring,show t-y-x=t-x-y by ring]
    ring
  exact (List.reverse_perm xs).symm.foldr_eq' (fun x _ y _ => comm x y) Q
private theorem join (G : ℝ → ℝ) (u v w : ℝ) :
    let l := u+v+w
    D w (D v (D u G)) 0 = D l G 0 + D (2*u-l) G 0 + D (2*v-l) G 0 + D (2*w-l) G 0 := by
  dsimp only [D]
  ring_nf
private theorem combine (a b c d e f u v w : ℝ) :
    let L := u+v+w
    let B := fun t => [a,b,c,d,e,f,t].foldr D Q 0
    [a,b,c,d,e,f,u,v,w].foldr D Q 0 = B L + B (2*u-L) + B (2*v-L) + B (2*w-L) := by
  dsimp only
  rw [rev,rev [a,b,c,d,e,f,_],rev [a,b,c,d,e,f,2*u-_],
    rev [a,b,c,d,e,f,2*v-_],rev [a,b,c,d,e,f,2*w-_]]
  exact join ([f,e,d,c,b,a].foldr D Q) u v w

private theorem dc {F : ℝ → ℝ → ℝ} {x : ℝ → ℝ} (hx : Continuous x)
    (hf : ∀ y : ℝ → ℝ, Continuous y → Continuous (fun t => F t (y t))) :
    ∀ y : ℝ → ℝ, Continuous y → Continuous (fun t => D (x t) (F t) (y t)) := by
  intro y hy
  exact (hf _ (hy.add hx)).sub (hf _ (hy.sub hx))

private theorem vc (a b c d e f g : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (he : Continuous e) (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun t => [a t,b t,c t,d t,e t,f t,g t].foldr D Q 0 := by
  have hq : ∀ y : ℝ → ℝ, Continuous y → Continuous (fun t => Q (y t)) := by
    intro y hy; unfold Q; fun_prop
  exact dc ha (dc hb (dc hc (dc hd (dc he (dc hf (dc hg (F:=fun _ => Q) hq)))))) _ continuous_const
end
end SkewDiff
open SkewDiff Filter Topology
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.RoughNinthMergeRebate : (by
  classical
  exact
    let V := fun xs : List ℝ =>
      (xs.foldr (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x)-F (t-x))
        (fun t : ℝ => (max t 0)^2)) 0
    (∀ a b c d e f u v w : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e →
        e ≤ f → f ≤ u → u ≤ v → v ≤ w →
      let L := u+v+w
      let h := max ((a+b+c+d+e+f-L)/2) 0
      let B := fun t => V [a,b,c,d,e,f,t]
      B L ≤ -6 * min a h * min b h ∧
      V [a,b,c,d,e,f,u,v,w] = B L + B (2*u-L) + B (2*v-L) + B (2*w-L) ∧
      max (V [a,b,c,d,e,f,u,v,w]) 0 ≤
        max (B (2*u-L) + B (2*v-L) + B (2*w-L) - 6 * min a h * min b h) 0) ∧
    (∀ r : ℝ, (∀ a b c d e f u v w : ℝ, 0 < a → a < b → b < c → c < d → d < e →
      e < f → f < u → u < v → v < w → a+b+c+d+e+f+u+v+w=1 →
      let h := max ((a+b+c+d+e+f-(u+v+w))/2) 0
      V [a,b,c,d,e,f,u+v+w] ≤ -r * min a h * min b h) → r ≤ 6)) := by
  intro V
  constructor
  · intro a b c d e f u v w ha hb hc hd he hf hu hv hw L h B
    have h1 : B L ≤ -6*min a h*min b h := rebate ha hb hc hd he hf (g:=L) (by unfold L; linarith)
    have h2 : V [a,b,c,d,e,f,u,v,w] = B L + B (2*u-L) + B (2*v-L) + B (2*w-L) :=
      combine a b c d e f u v w
    exact ⟨h1,h2,max_le_max (by linarith only [h1,h2]) le_rfl⟩
  · intro r hr
    let x : ℝ := 1/9
    let A := fun t : ℝ => [x-4*t,x-3*t,x-2*t,x-t,x,x+t,x+2*t+(x+3*t)+(x+4*t)].foldr D Q 0
    let H := fun t : ℝ => max ((x-4*t+(x-3*t)+(x-2*t)+(x-t)+x+(x+t)-
        (x+2*t+(x+3*t)+(x+4*t)))/2) 0
    let C := fun t : ℝ => -r * min (x-4*t) (H t) * min (x-3*t) (H t)
    have ac : Continuous A := by unfold A; apply vc <;> fun_prop
    have cc : Continuous C := by unfold C H; fun_prop
    have le : A 0 ≤ C 0 := by
      apply le_of_tendsto_of_tendsto (ac.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
        (cc.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/100))] with t ht hs
      change 0 < t at ht
      change t < 1/100 at hs
      apply hr (x-4*t) (x-3*t) (x-2*t) (x-t) x (x+t) (x+2*t) (x+3*t) (x+4*t) <;>
        unfold x <;> linarith
    unfold A C H x at le
    simp only [mul_zero,add_zero,sub_zero] at le
    rw [expand] at le
    norm_num [U,F,D,Q,max_def,min_def] at le
    linarith
