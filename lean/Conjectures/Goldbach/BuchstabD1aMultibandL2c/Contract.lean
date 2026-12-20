import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Chord
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Curve
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Geometry
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.RealRows

section
noncomputable section
namespace L2cAlt
variable {F : ℝ → ℝ} {a b d K u v c e : ℝ} {up : Bool}

/-- The endpoint sum controls the sum on any symmetric interior pair. -/
theorem symmetric (h : Chord F a b) (hd : 0 ≤ d) (hd' : d ≤ b-a) :
    F (a+d) + F (b-d) ≤ F a + F b := by
  rcases eq_or_lt_of_le (by linarith : a ≤ b) with h'|h'
  · obtain rfl : d = 0 := by linarith
    simp
  have ha := h.2 (a+d) (by linarith) (by linarith)
  have hb := h.2 (b-d) (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h')
  linarith only [ha,hb]

/-- A signed excess over a flat price. Its sign encodes the direction in
    which the sieve cost must be controlled. -/
def excess (up : Bool) (K W c : ℝ) : ℝ :=
  if up then c-K*W else K*W-c

def Quote (up : Bool) (K : ℝ) (F : ℝ → ℝ) (a b w c : ℝ) : Prop :=
  2*excess up K w c ≤ K*w*(F a + F b)

theorem quote_leaf (h : Chord F a b) (hab : a ≤ b)
    (hK : 0 ≤ K) (hu : 0 ≤ u)
    (hc : excess up K u c ≤ K*u*F ((a+b)/2)) :
    Quote up K F a b u c := by
  have hmid := symmetric h (d:=(b-a)/2) (by linarith) (by linarith)
  rw [show a+(b-a)/2 = (a+b)/2 by ring, show b-(b-a)/2 = (a+b)/2 by ring] at hmid
  unfold Quote
  linarith only [hc,mul_le_mul_of_nonneg_left hmid (mul_nonneg hK hu)]

theorem quote_join (h : Chord F a b) (hd : 0 ≤ d) (hd' : d ≤ b-a)
    (hK : 0 ≤ K) (hu : 0 ≤ u) (hv : u ≤ v)
    (hc : Quote up K F a (b-d) u c)
    (he : Quote up K F (a+d) b v e) :
    Quote up K F a b (u+v) (c+e) := by
  have h₁ := mul_le_mul_of_nonneg_left (symmetric h hd hd') (mul_nonneg hK hu)
  have h₂ : F (a+d) ≤ F a := by
    rcases eq_or_lt_of_le (by linarith : a ≤ b) with hab|hab
    · obtain rfl : d = 0 := by linarith
      simp
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    linarith only [h.2 (a+d) (by linarith) (by linarith),mul_le_mul_of_nonneg_left h.1 hd]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hK (sub_nonneg.mpr hv))
  have hs : excess up K (u+v) (c+e) = excess up K u c + excess up K v e := by
    cases up <;> simp only [excess,Bool.false_eq_true,ite_true,ite_false] <;> ring
  unfold Quote at hc he ⊢
  rw [hs]
  linarith only [hc,he,h₁,h₃]

theorem quote_upper (hc : Quote true K F a b u c) (hu : 0 ≤ u)
    (h₁ : K*(1+F a) ≤ v) (h₂ : K*(1+F b) ≤ e) :
    c ≤ u*(v+e)/2 := by
  change 2*(c-K*u) ≤ _ at hc
  linarith only [hc,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hu]

theorem quote_lower (hc : Quote false K F a b u c) (hu : 0 ≤ u)
    (h₁ : v ≤ K*(1-F a)) (h₂ : e ≤ K*(1-F b)) :
    u*(v+e)/2 ≤ c := by
  change 2*(K*u-c) ≤ _ at hc
  linarith only [hc,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hu]

/-- A nonnegative concave primitive supplies the weights. The wider
    exponent half has the smaller logarithmic mass. -/
theorem axis_order {L : ℝ → ℝ}
    (h : 2*L ((a+b)/2) ≥ L a + L b) :
    L b-L ((a+b)/2) ≤ L ((a+b)/2)-L a := by linarith

end L2cAlt
end
end

section
noncomputable section
namespace L2cAlt
open WangSieve.Certificate L2cCurve
variable {A : ℝ} {tp tm : ℝ → ℝ} {n : ℕ}

theorem slopes_of_delay (h : DelayData A tm tp)
    (hp : ∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A) :
    Slopes A tm tp := by
  have h2 := h.minus_first 2 le_rfl (by norm_num)
  rw [show (2:ℝ)-1=1 by norm_num,Real.log_one,mul_zero] at h2
  have ht : tm 2 = 1 := by linarith
  refine ⟨h.minus_nonneg,h.plus_nonneg,h.plus_three,ht,?_,?_,?_,?_⟩
  · intro s hs
    exact (h.minus_antitone le_rfl hs).trans ht.le
  · intro x y hx hxy; exact minus_left h hp hx hxy
  · intro x y hx hxy; exact minus_right h hp hx hxy
  · intro x y hx hxy; exact plus_both h hx hxy

theorem upper_price_grid (h : DelayData A tm tp) (hA : 0 < A)
    (hn : 0 < n) (hu : n ≤ 56000) :
    (4/(A*(7/100))) * (1+upperTail A tp ((n:ℝ)/7000)) ≤
      (rate n true:ℝ)/100000000 := by
  rcases lt_or_ge n 21000 with hlt | hge
  · have hs : (n:ℝ)/7000 ≤ 3 := by
      have hq : (n:ℝ) < 21000 := by exact_mod_cast hlt
      linarith
    refine le_trans ?_ (rate_short hn hlt)
    rw [upperTail,ite_eq_left hs]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
    <;> linarith
  have hs : (3:ℝ) ≤ n/7000 := by
    have hq : (21000:ℝ) ≤ n := by exact_mod_cast hge
    linarith
  rw [upperTail]
  split
  · rename_i hle
    have he := hle.antisymm hs
    have eq : A / ((n:ℝ)/7000) - 1 = tp ((n:ℝ)/7000) := by
      rw [he]
      linarith [h.plus_three]
    rw [eq]
    exact rate_upper h hA hge hu
  exact rate_upper h hA hge hu
end L2cAlt
end
end

section
/- Public interface for passing from an ordered, distinct-tuple count
   to the aggregate price. Q already includes the common normalization.
   The repeated-band factorials are applied only in signedRows below. -/
noncomputable section
namespace L2cAlt
open Filter L2cCurve WangSieve.Certificate

def vol (l : Box) : ℝ := (l.map fun w => Real.log (w.2/w.1)).prod

def lowFee (g A : ℝ) (tm tp : ℝ → ℝ) (up : Bool) : ℝ :=
  if up then realFee g A tm tp true
  else if 0.14 ≤ g then realFee g A tm tp false else 0

def localFee (l : Box) (g A : ℝ) (tm tp : ℝ → ℝ) (up mix : Bool) : ℝ :=
  if mix then 0.99899 * realFee g A tm tp up +
    0.00101 * lowFee (0.49478 - center l) A tm tp up
  else realFee g A tm tp up

structure CellInput (Q : ℕ → Box → ℝ) (A : ℝ) (tm tp : ℝ → ℝ) : Prop where
  nonneg : ∀ (N : ℕ), 2 ≤ N → ∀ l : Box, 0 ≤ Q N l
  split : ∀ (N : ℕ), 2 ≤ N → ∀ (pre post : Box) (a b c : ℝ),
    0.07 ≤ a → a < b → b < c → c ≤ 0.3328 →
    Q N (pre ++ [(a,c)] ++ post) =
      Q N (pre ++ [(a,b)] ++ post) + Q N (pre ++ [(b,c)] ++ post)
  estimate : ∀ (l : Box) (g : ℝ) (up mix : Bool), Leaf l g up mix →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      Along up (Q N l) (changed up (localFee l g A tm tp up mix * vol l) ε)

def bandA : Window := (0.07,0.108)
def bandB : Window := (0.108,0.193)
def bandC : Window := (0.193,0.239)
def bandD : Window := (0.239,0.3328)

def signedRows (q : Box → ℝ) : ℝ :=
  (-39*q [bandA] - 30*q [bandB] - 24*q [bandC] - 18*q [bandD] +
   15*q [bandA,bandA] + 21*q [bandA,bandB] + 15*q [bandA,bandC] +
    9*q [bandA,bandD] + 6*q [bandB,bandB] + 6*q [bandB,bandC] -
    7/2*q [bandA,bandA,bandA] - 6*q [bandA,bandA,bandB] -
    4*q [bandA,bandA,bandC] - 3*q [bandA,bandB,bandB]) / 48

/-- Target type for the final pricing lemma. -/
def Target : Prop := ∀ {Q : ℕ → Box → ℝ} {A : ℝ} {tm tp : ℝ → ℝ},
    DelayData A tm tp → 0 < A → (∀ s, 1 < s → s ≤ 3 → s*(1+tp s) = A) →
    CellInput Q A tm tp → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      -11.4999 - ε ≤ signedRows (Q N)

end L2cAlt
end
end

section
noncomputable section
namespace L2cAlt
open Filter L2cCurve
variable {A g h d u v x y e r s : ℝ} {tm tp F : ℝ → ℝ} {up : Bool}

def edgeMean (A : ℝ) (tm tp : ℝ → ℝ) (up : Bool) (g h : ℝ) : ℝ :=
  (realFee g A tm tp up + realFee h A tm tp up)/2

def curve (A : ℝ) (tm tp : ℝ → ℝ) (up : Bool) : ℝ → ℝ :=
  if up then upperTail A tp else tm

def osc (up : Bool) (K t : ℝ) : ℝ :=
  K * (if up then 1+t else 1-t)

def avg (up : Bool) (K : ℝ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (osc up K (F x) + osc up K (F y))/2

theorem quote_mean (up : Bool) (K : ℝ) (F : ℝ → ℝ) (x y u : ℝ) :
    Quote up K F x y u (avg up K F x y * u) := by
  cases up <;> simp only [Quote,excess,avg,osc,Bool.false_eq_true,ite_true,ite_false] <;> exact le_of_eq (by ring)

theorem mean_of_quote {K c : ℝ} (hc : Quote up K F x y u c) (hu : 0 ≤ u) :
    Along up c (avg up K F x y * u) := by
  cases up
  · have hh := quote_lower hc hu le_rfl le_rfl
    change (K*(1-F x)+K*(1-F y))/2*u ≤ c
    linarith only [hh]
  have hh := quote_upper hc hu le_rfl le_rfl
  change c ≤ (K*(1+F x)+K*(1+F y))/2*u
  linarith only [hh]

theorem osc_mean {K : ℝ} (up : Bool)
    (hc : Chord F x y) (hx : x ≤ y) (hK : 0 ≤ K) :
    Along up (osc up K (F ((x+y)/2))) (avg up K F x y) := by
  have hh := mean_of_quote (quote_leaf (up:=up) (c:=osc up K (F ((x+y)/2)))
    hc hx hK zero_le_one (by
      cases up <;> simp only [excess,osc,Bool.false_eq_true,ite_true,ite_false] <;>
        exact le_of_eq (by ring))) zero_le_one
  rwa [mul_one] at hh

theorem osc_join {K : ℝ} (up : Bool)
    (hc : Chord F x y) (hd : 0 ≤ d) (hd' : d ≤ y-x)
    (hK : 0 ≤ K) (hu : 0 ≤ u) (hv : u ≤ v) :
    Along up (avg up K F x (y-d)*u + avg up K F (x+d) y*v) (avg up K F x y*(u+v)) :=
  mean_of_quote (quote_join hc hd hd' hK hu hv (quote_mean ..) (quote_mean ..))
    (add_nonneg hu (hu.trans hv))

theorem fee_osc (up : Bool) (g A : ℝ) (tm tp : ℝ → ℝ) :
    realFee g A tm tp up = osc up (4/(A*(7/100))) (curve A tm tp up (g/(7/100))) := by
  cases up <;> rfl

theorem edge_avg (up : Bool) (g h A : ℝ) (tm tp : ℝ → ℝ) :
    edgeMean A tm tp up g h =
      avg up (4/(A*(7/100))) (curve A tm tp up) (g/(7/100)) (h/(7/100)) := by
  cases up <;> rfl

theorem shape (hs : Slopes A tm tp) (hg : 0 < g) (ho : g ≤ h)
    (hb : up = false → 0.14 ≤ g) :
    Chord (curve A tm tp up) (g/(7/100)) (h/(7/100)) := by
  cases up
  · exact lower_chord hs (by linarith [hb rfl]) (by linarith)
  exact upper_chord hs (by linarith) (by linarith)

theorem midpoint_rate (hs : Slopes A tm tp) (hA : 0 < A)
    (hg : 0 < g) (ho : g ≤ h) (hb : up = false → 0.14 ≤ g) :
    Along up (realFee ((g+h)/2) A tm tp up) (edgeMean A tm tp up g h) := by
  rw [edge_avg,fee_osc,show (g+h)/2/(7/100)=(g/(7/100)+h/(7/100))/2 by ring]
  exact osc_mean up (shape hs hg ho hb) (by linarith) (by positivity)

theorem join_rate (hs : Slopes A tm tp) (hA : 0 < A)
    (hg : 0 < g) (hb : up = false → 0.14 ≤ g)
    (hd : 0 ≤ d) (hd' : d ≤ h-g) (hu : 0 ≤ u) (hv : u ≤ v) :
    Along up (edgeMean A tm tp up g (h-d)*u + edgeMean A tm tp up (g+d) h*v)
      (edgeMean A tm tp up g h * (u+v)) := by
  rw [edge_avg,edge_avg,edge_avg,sub_div,add_div]
  exact osc_join up (shape hs hg (by linarith) hb) (by linarith) (by linarith)
    (by positivity) hu hv

theorem along_add (hx : Along up x y) (hr : Along up r s) : Along up (x+r) (y+s) := by
  cases up <;> exact add_le_add hx hr

theorem along_mul_right (hx : Along up x y) (hr : 0 ≤ r) : Along up (x*r) (y*r) := by
  cases up <;> exact mul_le_mul_of_nonneg_right hx hr

theorem along_mul_left (hx : Along up x y) (hr : 0 ≤ r) : Along up (r*x) (r*y) := by
  cases up <;> exact mul_le_mul_of_nonneg_left hx hr

theorem along_trans (hx : Along up x y) (hr : Along up y r) : Along up x r := by
  cases up
  · exact le_trans hr hx
  exact le_trans hx hr

end L2cAlt
end
end

section
noncomputable section
namespace L2cAlt
open Filter L2cCurve
variable {A g h d u v x y e r s : ℝ} {tm tp F : ℝ → ℝ} {up mix keep : Bool}

/-- If a lower-sieve box reaches across the threshold 2z,
    the small .00101 component can be discarded on the entire box. -/
def Retain (up keep : Bool) (x : ℝ) : Prop :=
  (keep = false → up = false) ∧ (keep = true → up = false → 0.14 ≤ x)

def smallMean (A : ℝ) (tm tp : ℝ → ℝ) (up keep : Bool) (x y : ℝ) : ℝ :=
  if keep then edgeMean A tm tp up x y else 0

def blend (A : ℝ) (tm tp : ℝ → ℝ) (up mix keep : Bool) (g h x y : ℝ) : ℝ :=
  if mix then 0.99899 * edgeMean A tm tp up g h +
    0.00101 * smallMean A tm tp up keep x y
  else edgeMean A tm tp up g h

theorem Retain.mono (hr : Retain up keep x) (hxy : x ≤ y) : Retain up keep y :=
  ⟨hr.1,fun hk hu => (hr.2 hk hu).trans hxy⟩

theorem small_midpoint (hs : Slopes A tm tp) (hA : 0 < A)
    (hx : 0 < x) (ho : x ≤ y) (hr : Retain up keep x) :
    Along up (lowFee ((x+y)/2) A tm tp up) (smallMean A tm tp up keep x y) := by
  cases keep
  · obtain rfl := hr.1 rfl
    change 0 ≤ lowFee ((x+y)/2) A tm tp false
    simp only [lowFee,Bool.false_eq_true,ite_false]
    split
    · rename_i h
      change 0 ≤ 4 / (A*(7/100)) * (1-tm (((x+y)/2)/(7/100)))
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hs.bound _ (by linarith)))
    exact le_rfl
  have hh := midpoint_rate hs hA hx ho (hr.2 rfl)
  cases up
  · simp only [lowFee,Bool.false_eq_true,ite_false,ite_eq_left
      (show 0.14 ≤ (x+y)/2 by linarith [hr.2 rfl rfl])]
    exact hh
  exact hh

theorem blend_leaf {l : Box} (hs : Slopes A tm tp) (hA : 0 < A)
    (hg : 0 < g) (ho : g ≤ h) (hb : up = false → 0.14 ≤ g)
    (hx : 0 < x) (ho' : x ≤ y) (hr : Retain up keep x)
    (he : 0.49478 - center l = (x+y)/2) :
    Along up (localFee l ((g+h)/2) A tm tp up mix)
      (blend A tm tp up mix keep g h x y) := by
  have hh := midpoint_rate hs hA hg ho hb
  cases mix
  · exact hh
  simp only [localFee,blend,ite_true,he]
  exact along_add (along_mul_left hh (by norm_num))
    (along_mul_left (small_midpoint hs hA hx ho' hr) (by norm_num))

theorem blend_join (mix : Bool) (hs : Slopes A tm tp) (hA : 0 < A)
    (hg : 0 < g) (hb : up = false → 0.14 ≤ g)
    (hx : 0 < x) (hr : Retain up keep x)
    (hd : 0 ≤ d) (hd' : d ≤ h-g) (hd'' : d ≤ y-x)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    Along up
      (blend A tm tp up mix keep g (h-d) x (y-d)*u +
       blend A tm tp up mix keep (g+d) h (x+d) y*v)
      (blend A tm tp up mix keep g h x y * (u+v)) := by
  have hi := join_rate hs hA hg hb hd hd' hu hv
  cases mix
  · exact hi
  have lo : Along up
      (smallMean A tm tp up keep x (y-d)*u + smallMean A tm tp up keep (x+d) y*v)
      (smallMean A tm tp up keep x y*(u+v)) := by
    cases keep
    · cases up <;> simp [smallMean,Along]
    exact join_rate hs hA hx (hr.2 rfl) hd hd'' hu hv
  have he := along_add (along_mul_left hi (by norm_num : (0:ℝ) ≤ 0.99899))
    (along_mul_left lo (by norm_num : (0:ℝ) ≤ 0.00101))
  simp only [blend,ite_true]
  convert he using 1 <;> ring

end L2cAlt
end
end

section
noncomputable section
namespace L2cAlt
open Filter L2cCurve
variable {A a b c d x y z : ℝ} {w : Window} {l p q : Box}
  {tm tp : ℝ → ℝ} {Q : ℕ → Box → ℝ} {up : Bool}

def leftEnd (l : Box) : ℝ := (l.map Prod.fst).sum
def rightEnd (l : Box) : ℝ := (l.map Prod.snd).sum
def slot (p q : Box) (a c : ℝ) : Box := p ++ [(a,c)] ++ q

theorem ends (l : Box) : center l = (leftEnd l + rightEnd l)/2 := by
  induction l with
  | nil => simp [center,leftEnd,rightEnd]
  | cons w l ih =>
    simp only [center,leftEnd,rightEnd,List.map_cons,List.sum_cons] at ih ⊢
    linarith

theorem Admissible.le (ha : Admissible l) : leftEnd l ≤ rightEnd l := by
  have hh := ha.2.2
  clear ha
  induction l with
  | nil => exact le_rfl
  | cons w l ih =>
    exact add_le_add (hh w List.mem_cons_self).2.1.le
      (ih fun t ht => hh t (List.mem_cons_of_mem _ ht))

theorem vol_nonneg (h : ∀ w ∈ l, 0.07 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 0.3328) :
    0 ≤ vol l := by
  apply List.prod_nonneg
  intro t ht
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
  have hh := h w hw
  exact Real.log_nonneg ((one_le_div (by linarith [hh.1] : 0 < w.1)).mpr hh.2.1.le)

theorem inside_refl (l : Box) : Inside l l := by
  induction l with
  | nil => exact .nil
  | cons w l ih => exact .cons ⟨le_rfl,le_rfl⟩ ih

theorem inside_slot (p q : Box) (hax : a ≤ x) (hyc : y ≤ c) :
    Inside (slot p q x y) (slot p q a c) := by
  induction p with
  | nil => exact .cons ⟨hax,hyc⟩ (inside_refl _)
  | cons _ _ ih => exact .cons ⟨le_rfl,le_rfl⟩ ih

theorem slot_parts (ha : Admissible (slot p q a c)) :
    0.07 ≤ a ∧ a < c ∧ c ≤ 0.3328 := ha.2.2 (a,c) (by simp [slot])

theorem slot_admissible (ha : Admissible (slot p q a c))
    (hax : a ≤ x) (hxy : x < y) (hyc : y ≤ c) :
    Admissible (slot p q x y) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [slot,List.length_append,List.length_cons,List.length_nil] using ha.1
  · simpa only [slot,List.length_append,List.length_cons,List.length_nil] using ha.2.1
  intro w hw
  simp only [slot,List.mem_append,List.mem_singleton] at hw
  rcases hw with (h|rfl)|h
  · exact ha.2.2 w (by simp [slot,h])
  · exact ⟨(slot_parts ha).1.trans hax,hxy,hyc.trans (slot_parts ha).2.2⟩
  exact ha.2.2 w (by simp [slot,h])

@[simp] theorem left_slot (p q : Box) (a c : ℝ) :
    leftEnd (slot p q a c) = leftEnd p + a + leftEnd q := by
  simp [slot,leftEnd,add_assoc]

@[simp] theorem right_slot (p q : Box) (a c : ℝ) :
    rightEnd (slot p q a c) = rightEnd p + c + rightEnd q := by
  simp [slot,rightEnd,add_assoc]

theorem vol_slot (p q : Box) (a c : ℝ) :
    vol (slot p q a c) = vol p * Real.log (c/a) * vol q := by
  simp [slot,vol,mul_assoc]

theorem vol_split (ha : Admissible (slot p q a c)) (hab : a < b) (hbc : b < c) :
    vol (slot p q b c) + vol (slot p q a b) = vol (slot p q a c) := by
  obtain ⟨ha',_,_⟩ := slot_parts ha
  have hp : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  rw [vol_slot,vol_slot,vol_slot,Real.log_div hc.ne' hb.ne',Real.log_div hb.ne' hp.ne',
    Real.log_div hc.ne' hp.ne']
  ring

theorem vol_order (ha : Admissible (slot p q a c)) (he : b = (a+c)/2) :
    vol (slot p q b c) ≤ vol (slot p q a b) := by
  obtain ⟨ha',hac,_⟩ := slot_parts ha
  have hp : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have h₁ : 0 ≤ vol p := vol_nonneg fun w hw => ha.2.2 w (by simp [slot,hw])
  have h₂ : 0 ≤ vol q := vol_nonneg fun w hw => ha.2.2 w (by simp [slot,hw])
  rw [vol_slot,vol_slot]
  apply mul_le_mul_of_nonneg_right _ h₂
  apply mul_le_mul_of_nonneg_left _ h₁
  apply Real.log_le_log (div_pos hc hb)
  rw [div_le_div_iff₀ hb hp,he]
  linarith only [sq_nonneg (c-a)]

def Bound (Q : ℕ → Box → ℝ) (l : Box) (up : Bool) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    Along up (Q N l) (changed up x ε)

theorem Bound.weaken (h : Bound Q l up x) (hb : Along up x y) : Bound Q l up y := by
  intro ε hε
  refine (h ε hε).mono ?_
  intro N hN hn
  specialize hN hn
  cases up <;> simp only [Along,changed,Bool.false_eq_true,ite_true,ite_false] at * <;>
    linarith only [hN,hb]

theorem Bound.join (h : CellInput Q A tm tp)
    (ha : Admissible (slot p q a c)) (hab : a < b) (hbc : b < c)
    (h₁ : Bound Q (slot p q b c) up x) (h₂ : Bound Q (slot p q a b) up y) :
    Bound Q (slot p q a c) up (x+y) := by
  intro ε hε
  have he : 0 < ε/2 := by linarith
  refine (((h₁ _ he).and (h₂ _ he)).and (eventually_ge_atTop 2)).mono ?_
  intro N hs hn
  have eq := h.split N hs.2 p q a b c (slot_parts ha).1 hab hbc (slot_parts ha).2.2
  change Q N (slot p q a c) = Q N (slot p q a b) + Q N (slot p q b c) at eq
  have hx := hs.1.1 hn
  have hy := hs.1.2 hn
  rw [eq]
  cases up <;> simp only [Along,changed,Bool.false_eq_true,ite_true,ite_false] at hx hy ⊢ <;>
    linarith only [hx,hy]

theorem Bound.zero (h : CellInput Q A tm tp) (l : Box) : Bound Q l false 0 := by
  intro ε hε
  refine (eventually_ge_atTop 2).mono ?_
  intro N hs _
  change 0 - ε ≤ Q N l
  exact le_trans (by linarith : 0 - ε ≤ 0) (h.nonneg N hs l)

end L2cAlt
end
end

section
noncomputable section
namespace L2cAlt
open Filter L2cCurve
variable {A a b c d θ x y z : ℝ} {w : Window} {l p q : Box}
  {tm tp : ℝ → ℝ} {Q : ℕ → Box → ℝ} {up mix keep : Bool}

structure Large (l : Box) (θ : ℝ) (up mix keep : Bool) : Prop where
  adm : Admissible l
  pos : 0 < θ - rightEnd l
  cap : θ - leftEnd l ≤ 0.56
  lower : up = false → 0.14 ≤ θ - rightEnd l
  lowPos : 0 < 0.49478 - rightEnd l
  retain : Retain up keep (0.49478 - rightEnd l)
  single : l.length = 1 → up = true
  mode : Mode l θ mix

def totalPrice (l : Box) (A : ℝ) (tm tp : ℝ → ℝ) (θ : ℝ)
    (up mix keep : Bool) : ℝ :=
  blend A tm tp up mix keep (θ-rightEnd l) (θ-leftEnd l)
    (0.49478-rightEnd l) (0.49478-leftEnd l) * vol l

theorem Large.part (h : Large (slot p q a c) θ up mix keep)
    (hax : a ≤ x) (hxy : x < y) (hyc : y ≤ c) :
    Large (slot p q x y) θ up mix keep := by
  have hr : rightEnd (slot p q x y) ≤ rightEnd (slot p q a c) := by
    rw [right_slot,right_slot]
    linarith
  have hl : leftEnd (slot p q a c) ≤ leftEnd (slot p q x y) := by
    rw [left_slot,left_slot]
    linarith
  exact ⟨slot_admissible h.adm hax hxy hyc,
    by linarith [h.pos], by linarith [h.cap],
    fun he => by linarith [h.lower he], by linarith [h.lowPos],
    h.retain.mono (by linarith),
    fun ht => h.single (by simpa only [slot,List.length_append,List.length_cons,List.length_nil] using ht),
    h.mode.inner (inside_slot p q hax hyc)⟩

theorem Large.leaf (h : Large l θ up mix keep) (hf : Fine l) :
    Leaf l (θ-center l) up mix := by
  have ht := h.adm.le
  have hh := ends l
  exact ⟨h.adm,hf,by linarith [h.pos],by linarith [h.cap],fun he => by linarith [h.lower he],
    by linarith [h.lowPos],h.single,by rw [sub_add_cancel]; exact h.mode⟩

theorem small_bound (h : CellInput Q A tm tp) (hs : Slopes A tm tp) (hA : 0 < A)
    (hl : Large l θ up mix keep) (hf : Fine l) :
    Bound Q l up (totalPrice l A tm tp θ up mix keep) := by
  have ht := hl.adm.le
  have hh := ends l
  apply Bound.weaken (h.estimate l _ _ _ (hl.leaf hf))
  unfold totalPrice
  apply along_mul_right _ (vol_nonneg hl.adm.2.2)
  have he := blend_leaf (l:=l) (mix:=mix) hs hA hl.pos
    (show θ - rightEnd l ≤ θ - leftEnd l by linarith) hl.lower hl.lowPos
    (show 0.49478 - rightEnd l ≤ 0.49478 - leftEnd l by linarith) hl.retain
    (by linarith)
  rwa [show (θ-rightEnd l+(θ-leftEnd l))/2 = θ-center l by linarith] at he

theorem split_cost (hs : Slopes A tm tp) (hA : 0 < A)
    (hl : Large (slot p q a c) θ up mix keep)
    (hab : a < b) (hbc : b < c) (hb : b = (a+c)/2) :
    Along up
      (totalPrice (slot p q b c) A tm tp θ up mix keep +
       totalPrice (slot p q a b) A tm tp θ up mix keep)
      (totalPrice (slot p q a c) A tm tp θ up mix keep) := by
  have ht := (hl.part hab.le hbc le_rfl).adm.le
  have h₁ : leftEnd (slot p q b c) = leftEnd (slot p q a c) + (b-a) := by
    simp only [left_slot]
    ring
  have h₂ : rightEnd (slot p q a b) = rightEnd (slot p q a c) - (b-a) := by
    simp only [right_slot]
    linarith
  have h₃ : rightEnd (slot p q b c) = rightEnd (slot p q a c) := by simp
  have h₄ : leftEnd (slot p q a b) = leftEnd (slot p q a c) := by simp
  have hh := blend_join (h:=θ-leftEnd (slot p q a c)) (y:=0.49478-leftEnd (slot p q a c))
    mix hs hA hl.pos hl.lower hl.lowPos hl.retain (sub_nonneg.mpr hab.le)
    (by linarith) (by linarith)
    (vol_nonneg (hl.part hab.le hbc le_rfl).adm.2.2) (vol_order hl.adm hb)
  rw [vol_split hl.adm hab hbc] at hh
  unfold totalPrice
  have h₅ (r : ℝ) : r - (rightEnd (slot p q a c) - (b-a)) = r - rightEnd (slot p q a c) + (b-a) := by ring
  rw [h₁,h₂,h₃,h₄,← sub_sub,← sub_sub,h₅,h₅]
  exact hh

theorem large_bound (h : CellInput Q A tm tp) (hs : Slopes A tm tp) (hA : 0 < A)
    (hl : Large l θ up mix keep) :
    Bound Q l up (totalPrice l A tm tp θ up mix keep) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((rightEnd l - leftEnd l) * 1000000)
  induction n generalizing l with
  | zero =>
    rw [Nat.cast_zero] at hn
    linarith [hl.adm.le]
  | succ n ih =>
    by_cases hf : Fine l
    · exact small_bound h hs hA hl hf
    obtain ⟨⟨a,c⟩,hw,hh⟩ : ∃ w ∈ l, ¬w.2-w.1 ≤ 0.000002 := by
      by_contra ht
      exact hf fun w hw => by_contra fun hh => ht ⟨w,hw,hh⟩
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hw
    have ee : p ++ (a,c) :: q = slot p q a c := by simp [slot]
    rw [ee] at hl hn ⊢
    change (rightEnd (slot p q a c) - leftEnd (slot p q a c)) * 1000000 < (↑(n+1) : ℝ) at hn
    change ¬c-a ≤ 0.000002 at hh
    let b := (a+c)/2
    have hab : a < b := by dsimp [b]; linarith
    have hbc : b < c := by dsimp [b]; linarith
    have hb : b = (a+c)/2 := rfl
    simp only [right_slot,left_slot,Nat.cast_succ] at hn
    apply Bound.weaken _ (split_cost hs hA hl hab hbc hb)
    apply Bound.join h hl.adm hab hbc
    · exact ih (hl.part hab.le hbc le_rfl) (by rw [right_slot,left_slot]; linarith)
    exact ih (hl.part le_rfl hab hbc.le) (by rw [right_slot,left_slot]; linarith)

end L2cAlt
end
end
