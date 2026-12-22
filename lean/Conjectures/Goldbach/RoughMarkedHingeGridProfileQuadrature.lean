import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Hr
open Finset
noncomputable section
def J (n : ℕ) := Finset.Icc 1 (n / 2)
def K (e u s t : ℝ) :=
  let x := min u (max s 0)
  let y := min u (max t 0)
  (min x y - e * max (x+y-u) 0) / 2
def D (z : ℝ) (F : ℝ → ℝ → ℝ) (s t : ℝ) :=
  F s t - F (s-z) t - F s (t-z) + F (s-z) (t-z)
def mix (n : ℕ) (a b : ℕ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∑ s ∈ J n, ∑ t ∈ J n, a s * b t * F s t
def U (n : ℕ) (σ : ℝ) (a b : ℕ → ℝ) (z : ℝ) :=
  mix n a b (D z (K (-σ) (n-z)))
def V (n : ℕ) (σ : ℝ) (a b : ℕ → ℝ) (z w : ℝ) :=
  mix n a b (D z (D w (K σ (max ((n:ℝ)-z-w) 0))))
def H (n : ℕ) (c : ℕ → ℝ) (z : ℝ) :=
  ∑ s ∈ J n, c s * min (s:ℝ) (min z (n-z))
def tail (n : ℕ) (c : ℕ → ℝ) (l : ℕ) :=
  ∑ s ∈ J n, if l ≤ 2*s then c s else 0
def one (n : ℕ) (c : ℕ → ℝ) (i l : ℕ) := tail n c l - tail n c (l+i)
def two (n : ℕ) (c : ℕ → ℝ) (i j l : ℕ) :=
  one n c i l - one n c i (l+j)
def pair (e : ℝ) (h : ℕ) (x y : ℕ → ℝ) :=
  (∑ l ∈ Finset.Icc 1 h, x l * (y l - e * y (h+1-l))) / 4
def A (n : ℕ) (σ : ℝ) (a b : ℕ → ℝ) (i : ℕ) :=
  pair (-σ) (2*n-2*i) (one n a (2*i)) (one n b (2*i))
def B (n : ℕ) (σ : ℝ) (a b : ℕ → ℝ) (i j : ℕ) :=
  pair σ (2*n-i-j) (two n a i j) (two n b i j)
end
end Hr

namespace Hr
noncomputable section
def basis (x y A B C D E : ℝ) := E + (A-E)*max (1-x-y) 0 + (B-E)*max (x-y) 0 +
    (C-E)*max (y-x) 0 + (D-E)*max (x+y-1) 0
def agree (a b c : ℝ) : Prop := (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0)
def val (p q r a b c : ℝ) := p*a+q*b+r*c
end
end Hr

namespace Hr
def Tri (i j : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
    ∀ (x y z w : ℝ), (x=0 ∨ x=1) → (y=0 ∨ y=1) → (z=0 ∨ z=1) → (w=0 ∨ w=1) →
      (x=z ∨ y=w) → ∀ (p q r : ℝ), 0≤p → 0≤q → 0≤r → p+q+r=1 →
      f (i+val p q r x z (1/2)) (j+val p q r y w (1/2)) =
      val p q r (f (i+x) (j+y)) (f (i+z) (j+w)) (f (i+1/2) (j+1/2))
end Hr

namespace Hr
private lemma intPt (x : ℝ) (h : x = 1 ∨ x = 0 ∨ x = -1) : ∃ m : ℤ, x = m := by
  rcases h with rfl|rfl|rfl
  · exact ⟨1,by norm_num⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨-1,by norm_num⟩
private lemma cut (r : ℝ) (h : ∃ m : ℤ, r = m) : r ≤ -1 ∨ r = 0 ∨ 1 ≤ r := by
  obtain ⟨m,rfl⟩ := h
  exact_mod_cast (show m ≤ -1 ∨ m = 0 ∨ 1 ≤ m by omega)
private lemma cslope (a u p : ℝ) (ha : a = 1 ∨ a = 0 ∨ a = -1) (hu : u=0 ∨ u=1) :
    -(1/2) ≤ a*(p+u)-a*(p+1/2) ∧ a*(p+u)-a*(p+1/2) ≤ 1/2 := by
  rcases ha with rfl|rfl|rfl <;> rcases hu with rfl|rfl <;> constructor <;> linarith
private lemma near (r s t : ℝ)
    (hr : r ≤ -1 ∨ r = 0 ∨ 1 ≤ r) (hs : s ≤ -1 ∨ s = 0 ∨ 1 ≤ s)
    (h1 : -1 ≤ r - t ∧ r - t ≤ 1) (h2 : -1 ≤ s - t ∧ s - t ≤ 1)
    (h3 : -1 ≤ r - s ∧ r - s ≤ 1) : agree r s t := by
  rcases hr with h|rfl|h
  · right; exact ⟨by linarith,by linarith,by linarith⟩
  · rcases hs with j|rfl|j
    · right; exact ⟨le_rfl,by linarith,by linarith⟩
    · rcases le_total 0 t with e|e
      · exact Or.inl ⟨le_rfl,le_rfl,e⟩
      · exact Or.inr ⟨le_rfl,le_rfl,e⟩
    · left; exact ⟨le_rfl,by linarith,by linarith⟩
  · left; exact ⟨by linarith,by linarith,by linarith⟩
lemma signs (i j s t : ℕ) (a b : ℝ) (ha : a = 1 ∨ a = 0 ∨ a = -1)
    (hb : b = 1 ∨ b = 0 ∨ b = -1) (x y z w : ℝ) (hx : x=0 ∨ x=1)
    (hy : y=0 ∨ y=1) (hz : z=0 ∨ z=1) (hw : w=0 ∨ w=1) (hadj : x=z ∨ y=w) :
    let F := fun (u v:ℝ) => (s:ℝ)-t + a*(i+u) + b*(j+v)
    agree (F x y) (F z w) (F (1/2) (1/2)) := by
  intro F
  have ht (u v : ℝ) (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) : ∃ m : ℤ, F u v = m := by
    obtain ⟨A,hA⟩ := intPt a ha
    obtain ⟨B,hB⟩ := intPt b hb
    obtain ⟨U,hU⟩ := intPt u (hu.elim (fun h => .inr (.inl h)) Or.inl)
    obtain ⟨V,hV⟩ := intPt v (hv.elim (fun h => .inr (.inl h)) Or.inl)
    refine ⟨(s:ℤ) - t + A*(i+U) + B*(j+V),?_⟩
    simp [F,hA,hB,hU,hV]
  have ex := cslope a x i ha hx
  have ez := cslope a z i ha hz
  have ey := cslope b y j hb hy
  have ew := cslope b w j hb hw
  apply near _ _ _ (cut _ (ht x y hx hy)) (cut _ (ht z w hz hw))
  · unfold F; constructor <;> linarith only [ex,ey]
  · unfold F; constructor <;> linarith only [ez,ew]
  · unfold F
    rcases hadj with rfl|rfl
    · constructor <;> linarith only [ey,ew]
    · constructor <;> linarith only [ex,ez]
end Hr

namespace Hr
lemma reflection (a x u : ℝ) (ha : a ≤ u) (hx : x ≤ u) :
    max (max a 0 + max x 0 - max u 0) 0 = max (a+x-u) 0 := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right h, zero_add, max_eq_right (sub_nonpos.mpr (max_le_max hx le_rfl)),
      max_eq_right (by linarith : a+x-u ≤ 0)]
  rcases le_total x 0 with g|g
  · rw [max_eq_right g, add_zero, max_eq_right (sub_nonpos.mpr (max_le_max ha le_rfl)),
      max_eq_right (by linarith : a+x-u ≤ 0)]
  rw [max_eq_left g, max_eq_left h, max_eq_left (h.trans ha)]

lemma affK (e u a x : ℝ) :
    K e (max u 0) a x =
      (max (min (min a x) u) 0 - e * max (min a u + min x u - u) 0)/2 := by
  have h : min (min a u) (min x u) = min (min a x) u := by
    rw [min_assoc a u, min_left_comm u x, min_self, min_assoc a x]
  unfold K
  dsimp only
  rw [min_comm (max u 0) (max a 0), min_comm (max u 0) (max x 0),
    ← max_min_distrib_right, ← max_min_distrib_right, ← max_min_distrib_right, h,
    reflection _ _ _ (min_le_right _ _) (min_le_right _ _)]

lemma mcAff {a b c x y z : ℝ} (h : agree (a-x) (b-y) (c-z)) :
    (min a x = x ∧ min b y = y ∧ min c z = z) ∨
    (min a x = a ∧ min b y = b ∧ min c z = c) := by
  rcases h with ⟨u,v,w⟩|⟨u,v,w⟩
  · exact Or.inl ⟨min_eq_right (sub_nonneg.mp u),min_eq_right (sub_nonneg.mp v),
      min_eq_right (sub_nonneg.mp w)⟩
  · exact Or.inr ⟨min_eq_left (sub_nonpos.mp u),min_eq_left (sub_nonpos.mp v),
      min_eq_left (sub_nonpos.mp w)⟩

lemma aff (e p q r u v w a b c x y z : ℝ) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r)
    (hu : agree u v w) (ha : agree a b c) (hx : agree x y z)
    (hau : agree (a-u) (b-v) (c-w)) (hxu : agree (x-u) (y-v) (z-w))
    (hax : agree (a-x) (b-y) (c-z)) (hs : agree (a+x-u) (b+y-v) (c+z-w)) :
    K e (max (val p q r u v w) 0) (val p q r a b c) (val p q r x y z) =
      val p q r (K e (max u 0) a x) (K e (max v 0) b y) (K e (max w 0) c z) := by
  have mono {A B C X Y Z : ℝ} (i : A ≤ X) (j : B ≤ Y) (k : C ≤ Z) :
      val p q r A B C ≤ val p q r X Y Z :=
    by
      unfold val
      linarith only [mul_le_mul_of_nonneg_left i hp, mul_le_mul_of_nonneg_left j hq, mul_le_mul_of_nonneg_left k hr]
  have vmax {A B C : ℝ} (h : agree A B C) :
      max (val p q r A B C) 0 = val p q r (max A 0) (max B 0) (max C 0) := by
    have hz : val p q r 0 0 0 = 0 := by simp [val]
    rcases h with ⟨i,j,k⟩|⟨i,j,k⟩
    · rw [max_eq_left (hz ▸ mono i j k : 0 ≤ val p q r A B C), max_eq_left i, max_eq_left j, max_eq_left k]
    · rw [max_eq_right ((mono i j k).trans_eq hz),max_eq_right i,max_eq_right j,max_eq_right k,hz]
  have vmin {A B C X Y Z : ℝ} (h : agree (A-X) (B-Y) (C-Z)) :
      min (val p q r A B C) (val p q r X Y Z) = val p q r (min A X) (min B Y) (min C Z) := by
    rcases h with ⟨i,j,k⟩|⟨i,j,k⟩
    · rw [min_eq_right (mono (sub_nonneg.mp i) (sub_nonneg.mp j) (sub_nonneg.mp k)),
        min_eq_right (sub_nonneg.mp i),min_eq_right (sub_nonneg.mp j),min_eq_right (sub_nonneg.mp k)]
    · rw [min_eq_left (mono (sub_nonpos.mp i) (sub_nonpos.mp j) (sub_nonpos.mp k)),
        min_eq_left (sub_nonpos.mp i),min_eq_left (sub_nonpos.mp j),min_eq_left (sub_nonpos.mp k)]
  have hmu : agree (min a x-u) (min b y-v) (min c z-w) := by
    rcases mcAff hax with ⟨i,j,k⟩|⟨i,j,k⟩ <;> rw [i,j,k]
    · exact hxu
    · exact hau
  have hm : agree (min (min a x) u) (min (min b y) v) (min (min c z) w) := by
    rcases mcAff hmu with ⟨i,j,k⟩|⟨i,j,k⟩ <;> rw [i,j,k]
    · exact hu
    rcases mcAff hax with ⟨i,j,k⟩|⟨i,j,k⟩ <;> rw [i,j,k]
    · exact hx
    · exact ha
  have ht : agree (min a u + min x u - u) (min b v + min y v - v) (min c w + min z w - w) := by
    rcases mcAff hau with ⟨i,j,k⟩|⟨i,j,k⟩ <;>
      rcases mcAff hxu with ⟨l,m,n⟩|⟨l,m,n⟩ <;> rw [i,j,k,l,m,n]
    · simpa only [add_sub_cancel_right] using hu
    · simpa only [add_sub_cancel_left] using hx
    · simpa only [add_sub_cancel_right] using ha
    · exact hs
  have f (A B C X Y Z : ℝ) :
      val p q r A B C + val p q r X Y Z - val p q r u v w =
      val p q r (A+X-u) (B+Y-v) (C+Z-w) := by unfold val; ring
  simp only [affK]
  rw [vmin hax,vmin hmu,vmax hm,vmin hau,vmin hxu,f,vmax ht]
  unfold val
  ring
end Hr

namespace Hr
open Finset
set_option maxHeartbeats 1600000 in
lemma triK (n i j s t : ℕ) (e a b c d : ℝ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1) :
    Tri i j (fun z w => K e (max ((n:ℝ)-z-w) 0) (s-a*z-b*w) (t-c*z-d*w)) := by
  intro x y z w hx hy hz hw hxy p q r hp hq hr hsum
  let u (l m : ℝ) := (n:ℝ)-(i+l)-(j+m)
  let A (l m : ℝ) := (s:ℝ)-a*(i+l)-b*(j+m)
  let X (l m : ℝ) := (t:ℝ)-c*(i+l)-d*(j+m)
  have sgn (f g : ℕ) (k l : ℝ) (hk : k = 1 ∨ k = 0 ∨ k = -1)
      (hl : l = 1 ∨ l = 0 ∨ l = -1) :=
    signs i j f g k l hk hl x y z w hx hy hz hw hxy
  have neg (a : ℝ) (h : a=0 ∨ a=1) : -a=1 ∨ -a=0 ∨ -a = -1 := by rcases h with rfl|rfl <;>norm_num
  have sub (a b : ℝ) (h : a=0 ∨ a=1) (h' : b=0 ∨ b=1) :
      a-b=1 ∨ a-b=0 ∨ a-b = -1 := by rcases h with rfl|rfl <;>rcases h' with rfl|rfl <;>norm_num
  have both (a b : ℝ) (h : a=0 ∨ a=1) (h' : b=0 ∨ b=1) :
      1-a-b=1 ∨ 1-a-b=0 ∨ 1-a-b = -1 := by rcases h with rfl|rfl <;>rcases h' with rfl|rfl <;>norm_num
  have lin (f : ℝ → ℝ → ℝ) (g h l : ℝ) (heq : ∀ x y, f x y = g - h*(i+x) - l*(j+y)) :
      f (val p q r x z (1/2)) (val p q r y w (1/2)) =
        val p q r (f x y) (f z w) (f (1/2) (1/2)) := by
    simp only [heq,val]
    rw [show r=1-p-q by linarith]
    ring
  change K e (max (u _ _) 0) (A _ _) (X _ _) = _
  rw [lin u n 1 1 (by intros;unfold u;ring),lin A s a b (by intros;rfl),lin X t c d (by intros;rfl)]
  apply aff _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hr
  · convert sgn n 0 (-1) (-1) (by norm_num) (by norm_num) using 1 <;> simp [u] <;> ring
  · convert sgn s 0 (-a) (-b) (neg a ha) (neg b hb) using 1 <;> simp [A] <;> ring
  · convert sgn t 0 (-c) (-d) (neg c hc) (neg d hd) using 1 <;> simp [X] <;> ring
  · convert sgn s n (1-a) (1-b) (sub _ _ (.inr rfl) ha) (sub _ _ (.inr rfl) hb) using 1 <;>
      simp [A,u] <;> ring
  · convert sgn t n (1-c) (1-d) (sub _ _ (.inr rfl) hc) (sub _ _ (.inr rfl) hd) using 1 <;>
      simp [X,u] <;> ring
  · convert sgn s t (c-a) (d-b) (sub _ _ hc ha) (sub _ _ hd hb) using 1 <;>
      simp [A,X] <;> ring
  · convert sgn (s+t) n (1-a-c) (1-b-d) (both _ _ ha hc) (both _ _ hb hd) using 1 <;>
      simp [A,X,u] <;> ring
end Hr

namespace Hr
open Finset
lemma tc {i j : ℕ} {f g h k : ℝ → ℝ → ℝ}
    (a : Tri i j f) (b : Tri i j g) (c : Tri i j h) (d : Tri i j k) :
    Tri i j (fun z w => f z w - g z w - h z w + k z w) := by
  intro x y z w hx hy hz hw hxy p q r hp hq hr hs
  dsimp only
  rw [a x y z w hx hy hz hw hxy p q r hp hq hr hs,
    b x y z w hx hy hz hw hxy p q r hp hq hr hs,
    c x y z w hx hy hz hw hxy p q r hp hq hr hs,
    d x y z w hx hy hz hw hxy p q r hp hq hr hs]
  unfold val
  ring
lemma tm (n i j : ℕ) (a b : ℕ → ℝ) (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ s t : ℕ, Tri i j (fun z w => G z w s t)) :
    Tri i j (fun z w => mix n a b (G z w)) := by
  intro x y z w hx hy hz hw hxy p q r hp hq hr hs
  simp only [mix,val,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have eq := h s t x y z w hx hy hz hw hxy p q r hp hq hr hs
  simp only [val] at eq
  rw [eq]
  ring
lemma tv (n i j : ℕ) (σ : ℝ) (a b : ℕ → ℝ) : Tri i j (V n σ a b) := by
  unfold V
  apply tm
  intro s t
  unfold D
  apply tc <;> apply tc
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 0 0 0 0 (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 0 1 0 0 (.inl rfl) (.inr rfl) (.inl rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 0 0 0 1 (.inl rfl) (.inl rfl) (.inl rfl) (.inr rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 0 1 0 1 (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 1 0 0 0 (.inr rfl) (.inl rfl) (.inl rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 1 1 0 0 (.inr rfl) (.inr rfl) (.inl rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 1 0 0 1 (.inr rfl) (.inl rfl) (.inl rfl) (.inr rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 1 1 0 1 (.inr rfl) (.inr rfl) (.inl rfl) (.inr rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 0 0 1 0 (.inl rfl) (.inl rfl) (.inr rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 0 1 1 0 (.inl rfl) (.inr rfl) (.inr rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 0 0 1 1 (.inl rfl) (.inl rfl) (.inr rfl) (.inr rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 0 1 1 1 (.inl rfl) (.inr rfl) (.inr rfl) (.inr rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 1 0 1 0 (.inr rfl) (.inl rfl) (.inr rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 1 1 1 0 (.inr rfl) (.inr rfl) (.inr rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 1 0 1 1 (.inr rfl) (.inl rfl) (.inr rfl) (.inr rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i j s t σ 1 1 1 1 (.inr rfl) (.inr rfl) (.inr rfl) (.inr rfl)
lemma tu (n i : ℕ) (σ : ℝ) (a b : ℕ → ℝ) :
    Tri i 0 (fun z w => mix n a b (D z (K (-σ) (max ((n:ℝ)-z-w) 0)))) := by
  apply tm
  intro s t
  unfold D
  apply tc
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i 0 s t (-σ) 0 0 0 0 (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i 0 s t (-σ) 1 0 0 0 (.inr rfl) (.inl rfl) (.inl rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i 0 s t (-σ) 0 0 1 0 (.inl rfl) (.inl rfl) (.inr rfl) (.inl rfl)
  · simpa only [one_mul,zero_mul,sub_zero] using triK n i 0 s t (-σ) 1 0 1 0 (.inr rfl) (.inl rfl) (.inr rfl) (.inl rfl)
end Hr

namespace Hr
open Finset
noncomputable section
def ind (s d l : ℕ) : ℝ := if l+d ≤ 2*s then 1 else 0

lemma diffCast (a b : ℕ) : ((a-b : ℕ) : ℝ) = max ((a:ℝ)-b) 0 := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have h' : a ≤ b := by omega
    rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h'))]

lemma clipCount (s d h : ℕ) :
    min ((h:ℝ)/2) (max (s-(d:ℝ)/2) 0) = (min h (2*s-d) : ℕ) / (2:ℝ) := by
  have hp : (0:ℝ) ≤ 2 := by norm_num
  rw [Nat.cast_min,diffCast,Nat.cast_mul,Nat.cast_ofNat,
    show (s:ℝ)-d/2 = (2*s-d)/2 by ring, ← min_div_div_right hp, ← max_div_div_right hp, zero_div]

lemma count (s t d f h : ℕ) (e : ℝ) :
    K e ((h:ℝ)/2) (s-(d:ℝ)/2) (t-(f:ℝ)/2) = pair e h (ind s d) (ind t f) := by
  let x := min h (2*s-d)
  let y := min h (2*t-f)
  have pos : (∑ l ∈ Icc 1 h, ind s d l * ind t f l) = (min x y : ℕ) := by
    have seteq : (Icc 1 h).filter (fun l => l+d ≤ 2*s ∧ l+f ≤ 2*t) = Icc 1 (min x y) := by
      ext i
      simp only [mem_filter,mem_Icc,x,y]
      omega
    calc
      _ = ∑ l ∈ Icc 1 h, if l+d ≤ 2*s ∧ l+f ≤ 2*t then (1:ℝ) else 0 := by
        refine sum_congr rfl fun l hl => ?_
        unfold ind
        by_cases hld : l+d ≤ 2*s <;> simp [hld]
      _ = _ := by rw [sum_boole,seteq,Nat.card_Icc,Nat.add_sub_cancel]
  have neg : (∑ l ∈ Icc 1 h, ind s d l * ind t f (h+1-l)) = (↑(x+y-h : ℕ) : ℝ) := by
    have seteq : (Icc 1 h).filter (fun l => l+d ≤ 2*s ∧ h+1-l+f ≤ 2*t) = Icc (h+1-y) x := by
      ext i
      simp only [mem_filter,mem_Icc,x,y]
      omega
    calc
      _ = ∑ l ∈ Icc 1 h, if l+d ≤ 2*s ∧ h+1-l+f ≤ 2*t then (1:ℝ) else 0 := by
        refine sum_congr rfl fun l hl => ?_
        unfold ind
        by_cases hld : l+d ≤ 2*s <;> simp [hld]
      _ = _ := by
        rw [sum_boole,seteq,Nat.card_Icc,show x+1-(h+1-y)=x+y-h by unfold x y; omega]
  have hp : (0:ℝ) ≤ 2 := by norm_num
  unfold pair K
  dsimp only
  simp only [mul_sub, mul_left_comm (ind s d _) e, sum_sub_distrib, ← mul_sum, pos, neg]
  rw [clipCount,clipCount]
  change (min ((x:ℝ)/2) ((y:ℝ)/2) - e * max ((x:ℝ)/2+(y:ℝ)/2-(h:ℝ)/2) 0) / 2 =
    ((min x y : ℕ) - e*↑(x+y-h : ℕ)) / (4:ℝ)
  rw [Nat.cast_min x y, diffCast (x+y) h, Nat.cast_add x y,min_div_div_right hp,
    show (x:ℝ)/2+(y:ℝ)/2-(h:ℝ)/2 = ((x:ℝ)+y-h)/2 by ring,
    show max (((x:ℝ)+y-h)/2) 0 = max ((x:ℝ)+y-h) 0 / 2 by rw [← max_div_div_right hp,zero_div]]
  ring
end
end Hr

namespace Hr
open Finset
noncomputable section

lemma pair_sum (e : ℝ) (h n : ℕ) (a b : ℕ → ℝ) (x y : ℕ → ℕ → ℝ) :
    (∑ s ∈ J n, ∑ t ∈ J n, a s * b t * pair e h (x s) (y t)) =
    pair e h (fun l => ∑ s ∈ J n, a s * x s l) (fun l => ∑ t ∈ J n, b t * y t l) := by
  unfold pair
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  congr 1
  simp only [mul_sum]
  simp_rw [show ∀ (s : ℕ), (∑ t ∈ J n, ∑ l ∈ Icc 1 h,
      a s * b t * (x s l * (y t l - e * y t (h+1-l)))) =
      ∑ l ∈ Icc 1 h, ∑ t ∈ J n,
      a s * b t * (x s l * (y t l - e * y t (h+1-l))) from fun s => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_mul]
  apply sum_congr rfl
  intro s _
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro t _
  ring

lemma pair_sub (e : ℝ) (h : ℕ) (x y u v : ℕ → ℝ) :
    pair e h x y - pair e h u y - pair e h x v + pair e h u v =
    pair e h (fun l => x l - u l) (fun l => y l - v l) := by
  unfold pair
  rw [← sub_div, ← sub_div, ← add_div, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro l _
  ring

def Rep (n : ℕ) (a b : ℕ → ℝ) (e : ℝ) (h : ℕ) (F : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) : Prop :=
  ∀ d f : ℕ, mix n a b (fun s t => F (s-d/2) (t-f/2)) =
    pair e h (fun l => x (l+d)) (fun l => y (l+f))

lemma Rep.diff {n : ℕ} {a b : ℕ → ℝ} {e : ℝ} {h : ℕ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ}
    (r : Rep n a b e h F x y) (i : ℕ) :
    Rep n a b e h (D (i/2) F) (fun l => x l - x (l+i)) (fun l => y l - y (l+i)) := by
  intro d f
  have eq (s : ℝ) (k : ℕ) : s - k/2 - i/2 = s - ((k+i : ℕ):ℝ)/2 := by
    rw [Nat.cast_add]; ring
  unfold mix D
  simp only [eq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  unfold Rep mix at r
  rw [r d f, r (d+i) f,r d (f+i),r (d+i) (f+i),pair_sub]
  simp only [Nat.add_assoc]

lemma Rep.zero {n : ℕ} {a b : ℕ → ℝ} {e : ℝ} {h : ℕ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ}
    (r : Rep n a b e h F x y) : mix n a b F = pair e h x y := by
  simpa using r 0 0

lemma repK (n : ℕ) (a b : ℕ → ℝ) (e : ℝ) (h : ℕ) :
    Rep n a b e h (K e (h/2)) (tail n a) (tail n b) := by
  intro d f
  unfold mix
  simp_rw [count]
  rw [pair_sum]
  simp [tail,ind,mul_ite]

lemma gridA (n : ℕ) (σ : ℝ) (a b : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) :
    U n σ a b i = A n σ a b i := by
  have h := ((repK n a b (-σ) (2*n-2*i)).diff (2*i)).zero
  rw [Nat.cast_sub (by omega : 2*i ≤ 2*n),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      show (2*(n:ℝ)-2*i)/2 = n-i by ring,show 2*(i:ℝ)/2 = i by ring] at h
  exact h

lemma gridB (n : ℕ) (σ : ℝ) (a b : ℕ → ℝ) (i j : ℕ) :
    V n σ a b ((i:ℝ)/2) ((j:ℝ)/2) = B n σ a b i j := by
  have h := (((repK n a b σ (2*n-i-j)).diff i).diff j).zero
  have hh : ((2*n-i-j:ℕ):ℝ)/2 = max ((n:ℝ)-i/2-j/2) 0 := by
    rw [Nat.sub_sub,diffCast,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
      ← max_div_div_right (by norm_num : (0:ℝ) ≤ 2),zero_div]
    congr 1
    ring
  have comm (x y : ℝ) (F : ℝ → ℝ → ℝ) : D x (D y F) = D y (D x F) := by
    funext s t
    unfold D
    rw [sub_right_comm s x y,sub_right_comm t x y]
    ring
  rw [hh,comm] at h
  exact h
end
end Hr

namespace Hr
open MeasureTheory Finset
lemma quadInt (x a b c : ℝ) :
    (∫ z in Set.Ioo x (x+1), a + b*(z-x) + c*(z-x)^2) = a+b/2+c/3 := by
  let F := fun z : ℝ => a*(z-x) + (b/2)*(z-x)^2 + (c/3)*(z-x)^3
  have hd (z : ℝ) : HasDerivAt F (a+b*(z-x)+c*(z-x)^2) z := by
    have h : HasDerivAt (fun t : ℝ => t-x) 1 z := (hasDerivAt_id' z).sub_const _
    have h' := ((h.const_mul a).add ((h.pow 2).const_mul (b/2))).add ((h.pow 3).const_mul (c/3))
    convert h' using 1
    ring
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun z _ => hd z)
      ((by fun_prop : Continuous (fun z : ℝ => a + b*(z-x) + c*(z-x)^2)).intervalIntegrable _ _)]
  dsimp [F]
  ring

lemma intProd (f g : ℝ → ℝ) (x : ℝ)
    (hf : ∀ z ∈ Set.Ioo x (x+1), f z = (1-(z-x))*f x+(z-x)*f (x+1))
    (hg : ∀ z ∈ Set.Ioo x (x+1), g z = (1-(z-x))*g x+(z-x)*g (x+1)) :
    (∫ z in Set.Ioo x (x+1), f z*g z) =
      (2*f x*g x + f x*g (x+1) + f (x+1)*g x + 2*f (x+1)*g (x+1))/6 := by
  refine Eq.trans ?_ ((quadInt x (f x*g x)
    (f x*(g (x+1)-g x) + (f (x+1)-f x)*g x)
    ((f (x+1)-f x)*(g (x+1)-g x))).trans (by ring))
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  dsimp
  rw [hf z hz, hg z hz]
  ring
lemma hlin (n i : ℕ) (a : ℕ → ℝ) (z : ℝ) (hz : z ∈ Set.Ioo (i:ℝ) (i+1)) :
    H n a z = (1-(z-i))*H n a i+(z-i)*H n a (i+1) := by
  unfold H
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have hs' := (mem_Icc.mp hs).2
  have hsn : (s:ℝ) + s ≤ n := by exact_mod_cast (show s+s ≤ n by omega)
  have hz₁ := hz.1
  have hz₂ := hz.2
  by_cases hsi : i < s
  · have hi : (i:ℝ)+1 ≤ s := by exact_mod_cast hsi
    have hl (t : ℝ) (ht : t ≤ (i:ℝ)+1) : min (s:ℝ) (min t (n-t)) = t := by
      rw [min_eq_left (by linarith : t ≤ (n:ℝ)-t), min_eq_right (by linarith : t ≤ (s:ℝ))]
    rw [hl z hz₂.le, hl i (by linarith), hl (i+1) le_rfl]
    ring
  · have hi : (s:ℝ) ≤ i := by exact_mod_cast le_of_not_gt hsi
    by_cases hir : n ≤ i+s
    · have hr : (n:ℝ) ≤ i+s := by exact_mod_cast hir
      have hl (t : ℝ) (ht : (i:ℝ) ≤ t) : min (s:ℝ) (min t (n-t)) = (n:ℝ)-t := by
        rw [min_eq_right (by linarith : (n:ℝ)-t ≤ t), min_eq_right (by linarith : (n:ℝ)-t ≤ s)]
      rw [hl z hz₁.le, hl i le_rfl, hl (i+1) (by linarith)]
      ring
    · have hr : (i:ℝ)+s+1 ≤ n := by exact_mod_cast (show i+s+1 ≤ n by omega)
      have hl (t : ℝ) (ht : (i:ℝ) ≤ t) (ht' : t ≤ (i:ℝ)+1) :
          min (s:ℝ) (min t (n-t)) = s :=
        min_eq_left (le_min (by linarith) (by linarith))
      rw [hl z hz₁.le hz₂.le, hl i le_rfl (by linarith), hl (i+1) (by linarith) le_rfl]
      ring
end Hr

namespace Hr
lemma lastU (n i : ℕ) (σ : ℝ) (a b : ℕ → ℝ) (hi : i<n)
    (h : Tri i 0 (fun z w => mix n a b (D z (K (-σ) (max ((n:ℝ)-z-w) 0))))) :
    (∫ z in Set.Ioo (i:ℝ) (i+1), z*U n σ a b z) =
    ((3*(i:ℝ)+1)*A n σ a b i + (3*(i:ℝ)+2)*A n σ a b (i+1))/6 := by
  have lin (z : ℝ) (hz : z ∈ Set.Ioo (i:ℝ) (i+1)) :
      U n σ a b z = (1-(z-i))*U n σ a b i + (z-i)*U n σ a b (i+1) := by
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    have hh := h 0 0 1 0 (.inl rfl) (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl)
      (1-(z-i)) (z-i) 0 (by linarith [hz.2]) (by linarith [hz.1]) le_rfl (by ring)
    simp only [val, Nat.cast_zero, mul_zero, zero_mul, mul_one, add_zero, zero_add,
      show (i:ℝ)+(z-i) = z by ring, sub_zero] at hh
    rw [max_eq_left (by linarith [hz.2] : 0 ≤ (n:ℝ)-z),
      max_eq_left (by linarith : 0 ≤ (n:ℝ)-i),
      max_eq_left (by linarith : 0 ≤ (n:ℝ)-(i+1))] at hh
    exact hh
  refine (intProd (fun z => z) (U n σ a b) i (by intros; ring) lin).trans ?_
  have ha := gridA n σ a b (i+1) hi
  rw [Nat.cast_add, Nat.cast_one] at ha
  rw [gridA n σ a b i hi.le, ha]
  ring
end Hr

namespace Hr
lemma triBasis (i j : ℕ) (f : ℝ → ℝ → ℝ) (h : Tri i j f) (u v : ℝ)
    (hu : u ∈ Set.Ioo (i:ℝ) (i+1)) (hv : v ∈ Set.Ioo (j:ℝ) (j+1)) :
    f u v = basis (u-i) (v-j) (f i j) (f (i+1) j) (f i (j+1))
      (f (i+1) (j+1)) (f (i+1/2) (j+1/2)) := by
  let x := u - i
  let y := v - j
  have hx0 : 0 < x := sub_pos.mpr hu.1
  have hy0 : 0 < y := sub_pos.mpr hv.1
  have hx1 : x < 1 := by dsimp [x]; linarith [hu.2]
  have hy1 : y < 1 := by dsimp [y]; linarith [hv.2]
  have ht (a b c d : ℝ) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1)
      (hd : d=0 ∨ d=1) (he : a=c ∨ b=d) (p q r : ℝ) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r)
      (hs : p+q+r=1) (hu' : val p q r a c (1/2) = x) (hv' : val p q r b d (1/2) = y) :
      f u v = val p q r (f (i+a) (j+b)) (f (i+c) (j+d)) (f (i+1/2) (j+1/2)) := by
    rw [← h a b c d ha hb hc hd he p q r hp hq hr hs, hu', hv']
    simp [x,y]
  change f u v = basis x y _ _ _ _ _
  unfold basis
  rcases le_total (x+y) 1 with hS | hS
  · rw [max_eq_left (by linarith : 0 ≤ 1-x-y), max_eq_right (by linarith : x+y-1 ≤ 0)]
    rcases le_total y x with hD | hD
    · rw [max_eq_left (sub_nonneg.mpr hD), max_eq_right (sub_nonpos.mpr hD)]
      refine (ht 0 0 1 0 (.inl rfl) (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl)
        (1-x-y) (x-y) (2*y) (by linarith) (by linarith) (by linarith) (by ring)
        (by unfold val; ring) (by unfold val; ring)).trans ?_
      simp only [val,add_zero]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hD), max_eq_right (sub_nonpos.mpr hD)]
      refine (ht 0 0 0 1 (.inl rfl) (.inl rfl) (.inl rfl) (.inr rfl) (.inl rfl)
        (1-x-y) (y-x) (2*x) (by linarith) (by linarith) (by linarith) (by ring)
        (by unfold val; ring) (by unfold val; ring)).trans ?_
      simp only [val,add_zero]
      ring
  · rw [max_eq_right (by linarith : 1-x-y ≤ 0), max_eq_left (by linarith : 0 ≤ x+y-1)]
    rcases le_total y x with hD | hD
    · rw [max_eq_left (sub_nonneg.mpr hD), max_eq_right (sub_nonpos.mpr hD)]
      refine (ht 1 1 1 0 (.inr rfl) (.inr rfl) (.inr rfl) (.inl rfl) (.inl rfl)
        (x+y-1) (x-y) (2*(1-x)) (by linarith) (by linarith) (by linarith) (by ring)
        (by unfold val; ring) (by unfold val; ring)).trans ?_
      simp only [val,add_zero]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hD), max_eq_right (sub_nonpos.mpr hD)]
      refine (ht 1 1 0 1 (.inr rfl) (.inr rfl) (.inl rfl) (.inr rfl) (.inr rfl)
        (x+y-1) (y-x) (2*(1-y)) (by linarith) (by linarith) (by linarith) (by ring)
        (by unfold val; ring) (by unfold val; ring)).trans ?_
      simp only [val,add_zero]
      ring
end Hr

namespace Hr
open MeasureTheory Set
lemma slide (f : ℝ → ℝ) (j : ℝ) :
    (∫ y in Set.Ioo j (j+1), f (y-j)) = ∫ x in (0:ℝ)..1, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (show j ≤ j+1 by linarith),
    intervalIntegral.integral_comp_sub_right f j, sub_self, add_sub_cancel_left]

lemma posdown (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (∫ y in (0:ℝ)..1, max (x-y) 0) = x^2/2 := by
  have hc : Continuous (fun y : ℝ => max (x-y) 0) := by fun_prop
  have h₁ : (∫ y in (0:ℝ)..x, max (x-y) 0) = ∫ y in (0:ℝ)..x, x-y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    exact max_eq_left (sub_nonneg.mpr hy.2)
  have h₂ : (∫ y in x..(1:ℝ), max (x-y) 0) = ∫ _y in x..(1:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.2] at hy
    exact max_eq_right (sub_nonpos.mpr hy.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1), h₁, h₂, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((show Continuous (fun y : ℝ => y) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul]
  ring

lemma posup (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (∫ y in (0:ℝ)..1, max (y-x) 0) = (1-x)^2/2 := by
  have hh := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1)
    (fun t : ℝ => max (1-x-t) 0) 1
  simp only [sub_self, sub_zero, show ∀ t : ℝ, 1-x-(1-t) = t-x by intro t; ring] at hh
  rw [hh, posdown (1-x) ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩]

lemma iadd (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ y in (0:ℝ)..1, f y + g y) = (∫ y in (0:ℝ)..1, f y) + ∫ y in (0:ℝ)..1, g y :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma innerBasis (x A B C D E : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (∫ y in (0:ℝ)..1, basis x y A B C D E) =
    E + (A-E)*((1-x)^2/2) + (B-E)*(x^2/2) + (C-E)*((1-x)^2/2) + (D-E)*(x^2/2) := by
  have h' : 1-x ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  simp (disch := fun_prop) only [basis, show ∀ y : ℝ, x+y-1 = y-(1-x) by intro y; ring,
    iadd, intervalIntegral.integral_const_mul, posdown x hx, posup x hx, posdown (1-x) h',
    posup (1-x) h', intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    sub_sub_cancel]

lemma int2 (f : ℝ → ℝ → ℝ) (i j A B C D E : ℝ)
    (h : ∀ z ∈ Set.Ioo i (i+1), ∀ w ∈ Set.Ioo j (j+1),
      f z w = basis (z-i) (w-j) A B C D E) :
    (∫ z in Set.Ioo i (i+1), ∫ w in Set.Ioo j (j+1), f z w) = (A+B+C+D+2*E)/6 := by
  let F := fun x : ℝ => E + (A-E)*((1-x)^2/2) + (B-E)*(x^2/2) +
    (C-E)*((1-x)^2/2) + (D-E)*(x^2/2)
  have hf : (∫ z in Set.Ioo i (i+1), ∫ w in Set.Ioo j (j+1), f z w) =
      ∫ z in Set.Ioo i (i+1), F (z-i) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have hzi : z-i ∈ Set.Icc 0 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    change (∫ w in Set.Ioo j (j+1), f z w) = F (z-i)
    calc
      _ = ∫ w in Set.Ioo j (j+1), basis (z-i) (w-j) A B C D E :=
        setIntegral_congr_fun measurableSet_Ioo (h z hz)
      _ = ∫ y in (0:ℝ)..1, basis (z-i) y A B C D E :=
        slide (fun y => basis (z-i) y A B C D E) j
      _ = _ := innerBasis (z-i) A B C D E hzi
  have hp : (∫ x in (0:ℝ)..1, x^2/2) = (1:ℝ)/6 := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
  have hm := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1)
    (fun x : ℝ => x^2/2) 1
  simp only [sub_self, sub_zero, hp] at hm
  rw [hf, slide]
  simp (disch := fun_prop) only [F, iadd, intervalIntegral.integral_const_mul,
    hp, hm, intervalIntegral.integral_const, smul_eq_mul]
  ring
end Hr

namespace Hr
open MeasureTheory
lemma lastV (n i j : ℕ) (σ : ℝ) (a b : ℕ → ℝ) (h : Tri i j (V n σ a b)) :
    (∫ z in Set.Ioo (i:ℝ) (i+1), ∫ w in Set.Ioo (j:ℝ) (j+1), V n σ a b z w) =
    (B n σ a b (2*i) (2*j) + B n σ a b (2*i+2) (2*j) +
      B n σ a b (2*i) (2*j+2) + B n σ a b (2*i+2) (2*j+2) +
      2*B n σ a b (2*i+1) (2*j+1))/6 := by
  have q₀ (k : ℕ) : ((2*k:ℕ):ℝ)/2 = k := by push_cast; ring
  have q₁ (k : ℕ) : ((2*k+1:ℕ):ℝ)/2 = (k:ℝ)+1/2 := by push_cast; ring
  have q₂ (k : ℕ) : ((2*k+2:ℕ):ℝ)/2 = (k:ℝ)+1 := by push_cast; ring
  simp only [← gridB, q₀, q₁, q₂]
  apply int2
  exact fun z hz w hw => triBasis i j _ h z w hz hw
end Hr

open Hr in
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.RoughMarkedHingeGridProfileQuadrature : (by
  classical
  exact
    ∀ n : ℕ, 0 < n → ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
    ∀ a b : ℕ → ℝ,
    let J := Finset.Icc 1 (n / 2)
    let K := fun (e u s t : ℝ) =>
      let x := min u (max s 0)
      let y := min u (max t 0)
      (min x y - e * max (x+y-u) 0) / 2
    let D := fun (z : ℝ) (F : ℝ → ℝ → ℝ) (s t : ℝ) =>
      F s t - F (s-z) t - F s (t-z) + F (s-z) (t-z)
    let mix := fun (F : ℝ → ℝ → ℝ) =>
      ∑ s ∈ J, ∑ t ∈ J, a s * b t * F s t
    let U := fun z : ℝ => mix (D z (K (-σ) (n-z)))
    let V := fun z w : ℝ => mix (D z (D w (K σ (max ((n:ℝ)-z-w) 0))))
    let H := fun (c : ℕ → ℝ) (z : ℝ) =>
      ∑ s ∈ J, c s * min (s:ℝ) (min z (n-z))
    let tail := fun (c : ℕ → ℝ) (l : ℕ) =>
      ∑ s ∈ J, if l ≤ 2*s then c s else 0
    let one := fun (c : ℕ → ℝ) (i l : ℕ) => tail c l - tail c (l+i)
    let two := fun (c : ℕ → ℝ) (i j l : ℕ) =>
      one c i l - one c i (l+j)
    let pair := fun (e : ℝ) (h : ℕ) (x y : ℕ → ℝ) =>
      (∑ l ∈ Finset.Icc 1 h, x l * (y l - e * y (h+1-l))) / 4
    let A := fun (i : ℕ) => pair (-σ) (2*n-2*i) (one a (2*i)) (one b (2*i))
    let B := fun (i j : ℕ) => pair σ (2*n-i-j) (two a i j) (two b i j)
    ∀ i j : ℕ, i < n → j < n →
    let x := (i:ℝ)
    let y := (j:ℝ)
    (∫ z in Set.Ioo x (x+1), z * U z) =
        ((3*x+1)*A i + (3*x+2)*A (i+1)) / 6 ∧
    (∫ z in Set.Ioo x (x+1), ∫ w in Set.Ioo y (y+1), V z w) =
        (B (2*i) (2*j) + B (2*i+2) (2*j) + B (2*i) (2*j+2) +
          B (2*i+2) (2*j+2) + 2*B (2*i+1) (2*j+1)) / 6 ∧
    (∫ z in Set.Ioo x (x+1), H a z * H b z) =
        (2*H a x*H b x + H a x*H b (x+1) +
          H a (x+1)*H b x + 2*H a (x+1)*H b (x+1)) / 6) := by
  classical
  intro n hn σ hs a b J₀ K₀ D₀ mix₀ U₀ V₀ H₀ tail₀ one₀ two₀ pair₀ A₀ B₀ i j hi hj x y
  exact ⟨Hr.lastU n i σ a b hi (Hr.tu n i σ a b),
    Hr.lastV n i j σ a b (Hr.tv n i j σ a b),
    Hr.intProd (Hr.H n a) (Hr.H n b) i (Hr.hlin n i a) (Hr.hlin n i b)⟩
