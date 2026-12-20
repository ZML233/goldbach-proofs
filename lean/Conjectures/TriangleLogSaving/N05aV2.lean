import Mathlib
import Conjectures.TriangleLogSaving.N05aV2.Analysis
import Conjectures.TriangleLogSaving.SN13.Part1
import Conjectures.TriangleLogSaving.N03b
import Conjectures.TriangleLogSaving.SN1V2
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

open scoped ContDiff
abbrev Plane := ℝ × ℝ
abbrev Field2 := Plane → ℝ
def box := (Set.Icc (0:ℝ) (1/4)) ×ˢ Set.Icc (1/4:ℝ) 1
def dx (f : Field2) (p : Plane) := fderiv ℝ f p (0,1)
def Smooth (f : Field2) := ∀ p ∈ box, ContDiffAt ℝ ∞ f p
def diff (f : Field2) (z x : ℝ) := (f (z,x) - f (0,x))/z

lemma Smooth.dx' {f : Field2} (hf : Smooth f) : Smooth (dx f) := by
  intro p hp
  exact ((hf p hp).fderiv_right (m := ∞) (by simp)).clm_apply (g := fun _ => ((0,1):Plane))
    contDiffAt_const

lemma Smooth.lim {f : Field2} (hf : Smooth f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z → z ≤ 1/4 →
      ∀ x ∈ Set.Icc (1/4:ℝ) 1, |diff f z x| ≤ C := by
  let g : Plane → ℝ := fun p => fderiv ℝ f p (1,0)
  have hc : ContinuousOn g box := by
    intro p hp
    exact (((hf p hp).fderiv_right (m := ∞) (by simp)).clm_apply (g := fun _ => ((1,0):Plane))
      contDiffAt_const).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (show IsCompact box from isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max C 1,by positivity,?_⟩
  intro z hz hu x hx
  have hd (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) z) :
      HasDerivAt (fun b => f (b,x)) (g (a,x)) a :=
    ((hf (a,x) ⟨⟨ha.1,ha.2.trans hu⟩,hx⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a x))
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun a => g (a,x))
    (fun a ha => (hd a ha).hasDerivWithinAt)
    (fun a ha => hC (a,x) ⟨⟨ha.1,ha.2.le.trans hu⟩,hx⟩) z ⟨hz.le,le_rfl⟩
  rw [diff,abs_div,abs_of_pos hz,div_le_iff₀ hz]
  rw [Real.norm_eq_abs,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hz.le)

lemma Smooth.der {f : Field2} (hf : Smooth f) {z x : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (1/4))
    (hx : x ∈ Set.Icc (1/4:ℝ) 1) :
    HasDerivAt (diff f z) (diff (dx f) z x) x := by
  have h (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) (1/4)) :
      HasDerivAt (fun b => f (w,b)) (dx f (w,x)) x :=
    ((hf (w,x) ⟨hw,hx⟩).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      x ((hasDerivAt_const x w).prodMk (hasDerivAt_id' x))
  exact ((h z hz).sub (h 0 ⟨le_rfl,by norm_num⟩)).div_const z

def Regular (F : ℝ → ℝ) (C : ℝ) :=
  0 < C ∧ (∀ x ∈ Set.Icc (1/4:ℝ) 1, |F x| ≤ C) ∧
  ∃ d : ℝ → ℝ, (∀ x ∈ Set.Icc (1/4:ℝ) 1, HasDerivAt F (d x) x ∧ |d x| ≤ C) ∧
    ∀ x y : ℝ, 1/4 ≤ x → x ≤ y → y ≤ 1 → |d y-d x| ≤ C*(y-x)

lemma mvt {F d : ℝ → ℝ} {C x y : ℝ} (h : ∀ t ∈ Set.Icc x y, HasDerivAt F (d t) t ∧ |d t| ≤ C)
    (hxy : x ≤ y) : |F y-F x| ≤ C*(y-x) := by
  simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment' (f' := d)
    (fun a ha => (h a ha).1.hasDerivWithinAt)
    (fun a ha => by rw [Real.norm_eq_abs]; exact (h a ⟨ha.1,ha.2.le⟩).2) y ⟨hxy,le_rfl⟩

lemma regular_diff {f : Field2} (hf : Smooth f) :
    ∃ C : ℝ, ∀ z : ℝ, 0 < z → z ≤ 1/4 → Regular (diff f z) C := by
  obtain ⟨A,hA,ha⟩ := hf.lim
  obtain ⟨B,hB,hb⟩ := hf.dx'.lim
  obtain ⟨D,hD,hd⟩ := hf.dx'.dx'.lim
  refine ⟨A+B+D,fun z h₁ h₂ => ⟨by positivity,fun x hx => (ha z h₁ h₂ x hx).trans (by linarith),
    diff (dx f) z,fun x hx => ⟨hf.der ⟨h₁.le,h₂⟩ hx,(hb z h₁ h₂ x hx).trans (by linarith)⟩,?_⟩⟩
  intro x y h₃ h₄ h₅
  apply mvt (d := diff (dx (dx f)) z) _ h₄
  intro t ht
  have ht' : t ∈ Set.Icc (1/4:ℝ) 1 := ⟨h₃.trans ht.1,ht.2.trans h₅⟩
  exact ⟨hf.dx'.der ⟨h₁.le,h₂⟩ ht',(hd z h₁ h₂ t ht').trans (by linarith)⟩

def arg (s : ℝ) (p : Plane) := π*(1+2*s+p.1*log (2*p.2))
def denom (b : Bool) (x : ℝ) := if b then x else √x
def profile (s : ℝ) (b : Bool) (p : Plane) :=
  sin (arg s p) / arg s p / denom b p.2
def amp (s : ℝ) (b : Bool) := diff (profile s b)

lemma arg_ne {s : ℝ} (hs : s = 1 ∨ s = -1) {p : Plane} (hp : p ∈ box) : arg s p ≠ 0 := by
  obtain ⟨⟨hz,hu⟩,hx,hx'⟩ := hp
  have h : 0 < 2*p.2 := by linarith
  have h1 := log_le_sub_one_of_pos h
  have h2 := one_sub_inv_le_log_of_pos h
  have h3 : (2*p.2)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ h).mpr (by linarith)
  unfold arg
  apply mul_ne_zero pi_ne_zero
  rcases hs with rfl|rfl <;> nlinarith

lemma profile_smooth {s : ℝ} (hs : s = 1 ∨ s = -1) (b : Bool) : Smooth (profile s b) := by
  intro p hp
  have hx : 0 < p.2 := by linarith [hp.2.1]
  have ha : ContDiffAt ℝ ∞ (arg s) p := by
    unfold arg
    fun_prop (disch := positivity)
  have h := arg_ne hs hp
  unfold profile denom
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop (disch := first | exact h | positivity)

lemma amp_zero {s : ℝ} (hs : s = 1 ∨ s = -1) (b : Bool) (z : ℝ) :
    amp s b z (1/2) = 0 := by
  rcases hs with rfl|rfl <;> norm_num [amp,diff,profile,arg]
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)


variable {F : ℝ → ℝ} {C : ℝ} {N j : ℕ}

lemma Regular.lip (hr : Regular F C) {x y : ℝ} (hx : x ∈ Set.Icc (1/4:ℝ) 1)
    (hy : y ∈ Set.Icc (1/4:ℝ) 1) : |F y-F x| ≤ C*|y-x| := by
  obtain ⟨_,_,d,hd,_⟩ := hr
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact mvt (fun t ht => hd t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩) h
  rw [abs_sub_comm,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h)]
  exact mvt (fun t ht => hd t ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩) h

lemma Regular.second (hr : Regular F C) {x h : ℝ} (hx : 1/4 ≤ x) (hh : 0 ≤ h) (hu : x+h+h ≤ 1) :
    |(F (x+h+h)-F (x+h))-(F (x+h)-F x)| ≤ C*h*h := by
  obtain ⟨_,_,d,hd,hl⟩ := hr
  have hf (t : ℝ) (ht : t ∈ Set.Icc x (x+h)) :
      HasDerivAt (fun u => F (u+h)-F u) (d (t+h)-d t) t ∧ |d (t+h)-d t| ≤ C*h := by
    obtain ⟨h1,h2⟩ := ht
    have a := (hd (t+h) ⟨by linarith,by linarith⟩).1
    have b := (hd t ⟨by linarith,by linarith⟩).1
    refine ⟨?_,by simpa using hl t (t+h) (by linarith) (by linarith) (by linarith)⟩
    have he : HasDerivAt (fun u => F (u+h)) (d (t+h)) t := by
      simpa using! a.comp t ((hasDerivAt_id' t).add_const h)
    exact he.sub b
  simpa using mvt (F := fun u => F (u+h)-F u) (d := fun u => d (u+h)-d u) hf (by linarith)

def extW (N : ℕ) (F : ℝ → ℝ) (j : ℕ) :=
  if j ≤ N then F (j/N:ℝ) else F 1*((2*N-j)/N:ℝ)
def inc (p : ℕ → ℝ) (j : ℕ) := p (j+1)-p j

lemma ext_hi (F : ℝ → ℝ) (hn : 0 < (N:ℝ)) (hj : N ≤ j) :
    extW N F j = F 1*((2*N-j)/N:ℝ) := by
  unfold extW
  split
  · rename_i h
    obtain rfl := le_antisymm h hj
    rw [div_self hn.ne',show (2*(j:ℝ)-j) = j by ring,div_self hn.ne',mul_one]
  rfl

lemma ext_end (F : ℝ → ℝ) (hn : 0 < (N:ℝ)) : extW N F (2*N) = 0 := by
  rw [ext_hi F hn (by omega)]
  push_cast;ring

lemma in_box (hn : 0 < (N:ℝ)) (hl : (N:ℝ)/4 ≤ j) (hu : j ≤ N) :
    (j/N:ℝ) ∈ Set.Icc (1/4:ℝ) 1 :=
  ⟨(le_div_iff₀ hn).mpr (by linarith),(div_le_one hn).mpr (by exact_mod_cast hu)⟩

lemma ext_bd (hr : Regular F C) (hn : 0 < (N:ℝ)) (hl : (N:ℝ)/4 ≤ j) (hu : j ≤ 2*N) :
    |extW N F j| ≤ C := by
  by_cases hj : j ≤ N
  · rw [extW,ite_eq_left hj]
    exact hr.2.1 _ (in_box hn hl hj)
  rw [ext_hi F hn (by omega),abs_mul]
  have h₁ : (N:ℝ) ≤ j := by exact_mod_cast (by omega : N ≤ j)
  have h₂ : (j:ℝ) ≤ 2*N := by exact_mod_cast hu
  rw [abs_of_nonneg (div_nonneg (by linarith : 0 ≤ 2*(N:ℝ)-j) hn.le)]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hn).mpr (by linarith))).trans
    (hr.2.1 _ ⟨by norm_num,le_rfl⟩)

lemma inc_hi (F : ℝ → ℝ) (hn : 0 < (N:ℝ)) (hj : N ≤ j) :
    inc (extW N F) j = -F 1/N := by
  rw [inc,ext_hi F hn (by omega),ext_hi F hn hj]
  push_cast;ring

lemma inc_bd (hr : Regular F C) (hn : 0 < (N:ℝ)) (hl : (N:ℝ)/4 ≤ j) :
    |inc (extW N F) j| ≤ C/N := by
  by_cases hj : N ≤ j
  · rw [inc_hi F hn hj,abs_div,abs_neg,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (hr.2.1 _ ⟨by norm_num,le_rfl⟩) hn.le
  have hu : j+1 ≤ N := by omega
  have hh : (N:ℝ)/4 ≤ (↑(j+1:ℕ):ℝ) := by push_cast;linarith
  rw [inc,extW,extW,ite_eq_left hu,ite_eq_left (by omega : j ≤ N)]
  refine (hr.lip (in_box hn hl (by omega)) (in_box hn hh hu)).trans_eq ?_
  rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_pos (by positivity)]
  ring

lemma inc2_bd (hr : Regular F C) (hn : 0 < (N:ℝ)) (hl : (N:ℝ)/4 ≤ j) :
    |inc (inc (extW N F)) j| ≤ C*(1/N)*(1/N) + (if j = N-1 then 2*C/N else 0) := by
  have hp := hr.1
  by_cases he : j = N-1
  · rw [ite_eq_left he,inc]
    have h1 : (N:ℝ)/4 ≤ (↑(j+1:ℕ):ℝ) := by push_cast; linarith
    exact (abs_sub _ _).trans ((add_le_add (inc_bd hr hn h1) (inc_bd hr hn hl)).trans
      (by rw [← two_mul, ← mul_div_assoc]; exact le_add_of_nonneg_left (by positivity)))
  rw [ite_eq_right he,add_zero,inc]
  by_cases hu : N ≤ j
  · rw [inc_hi F hn hu,inc_hi F hn (by omega),sub_self,abs_zero]
    positivity
  have hj : j+1+1 ≤ N := by omega
  rw [inc,inc,extW,extW,extW,ite_eq_left hj,ite_eq_left (by omega : j+1 ≤ N),
    ite_eq_left (by omega : j ≤ N)]
  push_cast
  have hb := (in_box hn hl (by omega)).1
  have hx : ((j:ℝ)+1+1) ≤ N := by exact_mod_cast hj
  simp only [add_div]
  apply hr.second hb (by positivity)
  rw [← add_div,← add_div]
  exact (div_le_one hn).mpr hx

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

open Complex (I)

def edge (t : ℝ) := ‖1-(t:ℂ)*I‖⁻¹
lemma edge_one (t : ℝ) : edge t ≤ 1 := by
  apply inv_le_one_of_one_le₀
  simpa using Complex.re_le_norm (1-(t:ℂ)*I)
lemma edge_mul (t : ℝ) : edge t * |t| ≤ 1 := by
  have h : 1 ≤ ‖1-(t:ℂ)*I‖ := by simpa using Complex.re_le_norm (1-(t:ℂ)*I)
  rw [edge, inv_mul_le_iff₀ (by linarith),mul_one]
  simpa using Complex.abs_im_le_norm (1-(t:ℂ)*I)

structure Packet (N : ℕ) where
  G : Finset ℝ
  y : ℝ → ℝ
  a : ℝ → ℂ
  hy : ∀ i ∈ G, |y i| ≤ N
  mass : ∑ i ∈ G, ‖a i‖ ≤ 1
  hbell : ∀ v, (∑ i ∈ G, ‖a i‖*bell (v+y i)) ≤ 200*log N/√N
  hedge : ∀ v, (∑ i ∈ G, ‖a i‖*edge (v+y i)) ≤ 100000*log N^2/√N

variable {N m : ℕ}

def Packet.val (p : Packet N) (n : ℕ) :=
  (vonMangoldt n:ℂ) * (∑ i ∈ p.G, p.a i*osc (p.y i) n)
def Packet.tw (p : Packet N) (v : ℝ) (n : ℕ) := p.val n * phase v (log n)
lemma Packet.zero (p : Packet N) (v : ℝ) : p.tw v 0 = 0 := by simp [Packet.tw,Packet.val]
lemma Packet.bd (p : Packet N) (v : ℝ) {n : ℕ} (hi : n ∈ J N) :
    ‖p.tw v n‖ ≤ 2*(N:ℝ) := by
  rw [Packet.tw,norm_mul,phase_abs,mul_one,Packet.val,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg]
  refine (mul_le_of_le_one_right vonMangoldt_nonneg ((norm_sum_le _ _).trans ?_)).trans (simple_cap hi)
  simp only [norm_mul,osc,e_norm,mul_one]
  exact p.mass

lemma Packet.eq (p : Packet N) (v : ℝ) (n : ℕ) :
    p.tw v n = ∑ i ∈ p.G, p.a i * lam (2*π*v+p.y i) n := by
  rw [Packet.tw,Packet.val,phase_eq,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [lam,osc,osc,osc,neg_add,add_mul,e_add]
  ring

lemma Packet.sharp_eq (p : Packet N) (v : ℝ) (m : ℕ) :
    (∑ n ∈ range (m+1), p.tw v n) =
    ∑ i ∈ p.G, p.a i * raw m (2*π*v+p.y i) := by
  simp_rw [p.eq,raw,Finset.mul_sum]
  rw [sum_comm]

def tent (f : Sq) (m : ℕ) := ∑ n ∈ range (m+1), f n*((m:ℂ)-n)

lemma Packet.tri_eq (p : Packet N) (v : ℝ) (m : ℕ) :
    tent (p.tw v) m = ∑ i ∈ p.G, p.a i * tri m (2*π*v+p.y i) := by
  simp only [tent,p.eq,Finset.sum_mul,tri,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

lemma aggregate (p : Packet N) (F M : ℝ → ℂ) (b : ℝ → ℝ) {E S : ℝ} (he : 0 ≤ E)
    (h1 : ∀ i ∈ p.G, ‖F i-M i‖ ≤ E) (h2 : ∀ i ∈ p.G, ‖M i‖ ≤ b i)
    (h3 : (∑ i ∈ p.G, ‖p.a i‖ * b i) ≤ S) :
    ‖∑ i ∈ p.G, p.a i*F i‖ ≤ E + S := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ p.G, (‖p.a i‖*E+‖p.a i‖*b i) := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [h1 i hi,h2 i hi,norm_sub_norm_le (F i) (M i)]) (norm_nonneg _)
    _ ≤ _ := by rw [sum_add_distrib,← sum_mul];exact add_le_add (mul_le_of_le_one_left he p.mass) h3

def peak := 2*rawC + 200000
def bulk := 52*smoothC + 12800
lemma peak_pos : 0 < peak := by unfold peak;have := rc_pos;positivity
lemma bulk_pos : 0 < bulk := by unfold bulk;have := sc_pos;positivity

lemma Packet.raw_bd (rh : RiemannHypothesis) (p : Packet N) (hn : (64:ℝ) ≤ N)
    {v : ℝ} (hv : |v| ≤ (N:ℝ)^8) (hm : 1 ≤ m) (hu : m ≤ 2*N) :
    ‖∑ n ∈ range (m+1), p.tw v n‖ ≤ peak*√N*log N^2 := by
  have hn0 : (0:ℝ) < N := by linarith
  have hm' : (m:ℝ) ≤ 2*N := by exact_mod_cast hu
  have hs : √((m:ℝ)+1) ≤ 2*√N := sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt hn0.le];linarith⟩
  have hl := base hn
  have hr := rc_pos
  rw [p.sharp_eq]
  refine (aggregate p _ (fun i => sharp m (2*π*v+p.y i)) (fun i => edge (2*π*v+p.y i)*(m:ℝ))
    (by positivity : 0 ≤ rawC*√((m:ℝ)+1)*log N^2) ?_ ?_
    (S := 100000*log N^2/√N*(m:ℝ)) ?_).trans ?_
  · intro i hi
    exact NA5.raw_bd rh hn hu hm (freq_bd hn hv (p.hy i hi))
  · intro i _
    rw [sharp,norm_div,edge,div_eq_mul_inv,mul_comm _ (m:ℝ)]
    have h : 0 < (m:ℝ) := by positivity
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos h]
    simp
  · simp only [← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (p.hedge (2*π*v)) (Nat.cast_nonneg _)
  unfold peak
  have eq : 100000*log N^2/√N*(2*N) = 200000*√N*log N^2 := by
    field_simp
    <;> ring_nf
    <;> rw [sq_sqrt hn0.le]
  linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ rawC*log N^2),
    mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 100000*log N^2/√N)]

lemma Packet.tent_bd (rh : RiemannHypothesis) (p : Packet N) (hn : (64:ℝ) ≤ N)
    {v : ℝ} (hv : |v| ≤ (N:ℝ)^8) (hm : 1 ≤ m) (hu : m ≤ 2*N) :
    ‖tent (p.tw v) m‖ ≤ bulk*N*√N*log N := by
  have hn0 : (0:ℝ) < N := by linarith
  have hm' : (m:ℝ) ≤ 2*N := by exact_mod_cast hu
  have hs : √m ≤ 2*√N := sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt hn0.le];linarith⟩
  have hl := base hn
  have hr := sc_pos
  rw [p.tri_eq]
  refine (aggregate p _ (fun i => sm m (2*π*v+p.y i)) (fun i => 16*(m:ℝ)^2*bell (2*π*v+p.y i))
    (by positivity : 0 ≤ 13*smoothC*((m:ℝ)*√m)*log N) ?_ (fun i _ => sm_bd hm _)
    (S := 16*(m:ℝ)^2*(200*log N/√N)) ?_).trans ?_
  · intro i hi
    exact tri_bd rh hn hu hm (freq_bd hn hv (p.hy i hi))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.hbell (2*π*v)) (by positivity : 0 ≤ 16*(m:ℝ)^2))
    rw [Finset.mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  have eq : 16*(2*(N:ℝ))^2*(200*log N/√N) = 12800*N*√N*log N := by
    field_simp
    <;> ring_nf
    <;> rw [sq_sqrt hn0.le]
  unfold bulk
  have h1 : (m:ℝ)*√m ≤ (2*N)*(2*√N) := by gcongr
  have h2 : 16*(m:ℝ)^2*(200*log N/√N) ≤ 16*(2*(N:ℝ))^2*(200*log N/√N) := by gcongr
  linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 13*smoothC*log N)]
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N a : ℕ} {F : ℝ → ℝ} {C : ℝ}

lemma twice (w : Sq) (j : ℕ) :
    (∑ k ∈ range j, ∑ n ∈ range (k+1), w n) = tent w j := by
  induction j with
  | zero => simp [tent]
  | succ j ih =>
    rw [sum_range_succ,ih,tent,tent,sum_range_succ _ (j+1),sub_self,mul_zero,add_zero,← sum_add_distrib]
    exact sum_congr rfl fun n _ => by push_cast;ring

lemma twice_abel (w : Sq) (q : ℕ → ℝ) (ha : a < 2*N) (hq : q (2*N) = 0) :
    (∑ n ∈ Ico a (2*N+1), (q n:ℂ)*w n) =
      -(q a:ℂ)*(∑ n ∈ range a, w n) -
      ((inc q (2*N-1):ℂ)*tent w (2*N) - (inc q a:ℂ)*tent w a -
        ∑ i ∈ Ico a (2*N-1), (inc (inc q) i:ℂ)*tent w (i+1)) := by
  have h1 := sum_Ico_by_parts (fun n => (q n:ℂ)) w (show a < 2*N+1 by omega)
  have h2 := sum_Ico_by_parts (fun n => (inc q n:ℂ)) (fun k => ∑ n ∈ range (k+1), w n) ha
  simp only [smul_eq_mul,Nat.add_sub_cancel,hq,Complex.ofReal_zero,zero_mul,zero_sub] at h1
  simp only [smul_eq_mul,twice,inc,Complex.ofReal_sub] at h2
  rw [h1]
  simp only [inc,Complex.ofReal_sub]
  rw [h2,neg_mul]

structure Cut (N a : ℕ) : Prop where
  large : 100 ≤ N
  lo : (N:ℝ)/4 ≤ a
  hi : a ≤ N
  near : |(a/N:ℝ)-1/2| * log N ≤ 2

lemma Cut.hn (h : Cut N a) : (64:ℝ) ≤ N := by exact_mod_cast (by have := h.large; omega : 64 ≤ N)
lemma Cut.npos (h : Cut N a) : (0:ℝ) < N := by linarith [h.hn]
lemma Cut.a2 (h : Cut N a) : 2 ≤ a := by
  exact_mod_cast (by linarith [h.hn,h.lo] : (2:ℝ) ≤ a)

lemma variation (h : Cut N a) (hr : Regular F C) :
    (∑ j ∈ Ico a (2*N-1), |inc (inc (extW N F)) j|) ≤ 4*C/N := by
  have hn := h.npos
  have hc := hr.1
  refine (sum_le_sum (s := Ico a (2*N-1)) (fun j hj => inc2_bd hr hn
    (h.lo.trans (Nat.cast_le.mpr (mem_Ico.mp hj).1)))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',Nat.card_Ico]
  have hb : (↑(2*N-1-a:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (by omega : 2*N-1-a ≤ 2*N)
  have ht : (↑(2*N-1-a:ℕ):ℝ)*(C*(1/N)*(1/N)) ≤ 2*C/N :=
    (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ C*(1/N)*(1/N))).trans_eq (by field_simp)
  split <;> linarith [show 0 ≤ 2*C/N by positivity,show 4*C/N = 2*(2*C/N) by ring]

def leftSeq (p : Packet N) (F : ℝ → ℝ) (a : ℕ) (n : ℕ) :=
  if a ≤ n then (extW N F n:ℂ)*p.val n else 0
lemma tf_left (h : Cut N a) (p : Packet N) (F : ℝ → ℝ) (v : ℝ) :
    tf N (leftSeq p F a) 0 v = ∑ n ∈ Ico a (2*N+1), (extW N F n:ℂ)*p.tw v n := by
  have he : (J N).filter (fun n => a ≤ n) = Ico a (2*N+1) := by
    ext n
    simp only [J,mem_filter,mem_Icc,mem_Ico]
    have := h.a2
    omega
  simp only [tf,Pi.zero_apply,zero_mul,integral_zero,sub_zero,leftSeq,ite_mul,Packet.tw,mul_assoc]
  rw [← sum_filter,he]

def leftFactor (C : ℝ) := 2*C*peak + 6*C*bulk

lemma left_bound (rh : RiemannHypothesis) (h : Cut N a) (hr : Regular F C) (hz : F (1/2) = 0)
    (p : Packet N) {v : ℝ} (hv : |v| ≤ (N:ℝ)^8) :
    ‖tf N (leftSeq p F a) 0 v‖ ≤ leftFactor C * √N * log N := by
  have hn := h.npos
  have ha := h.hi
  have h2 := h.a2
  have hl := base h.hn
  have hc := hr.1
  have hp := peak_pos
  have hb := bulk_pos
  let q := extW N F
  let w := p.tw v
  let R := bulk*N*√N*log N
  have hR : 0 ≤ R := by unfold R;positivity
  have ht (j : ℕ) (hj : a ≤ j) (hu : j ≤ 2*N) : ‖tent w j‖ ≤ R :=
    p.tent_bd rh h.hn hv (by omega) hu
  have hu (j : ℕ) (hj : a ≤ j) (hj' : j ≤ 2*N) :
      ‖(inc q j:ℂ)*tent w j‖ ≤ C/N*R := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (inc_bd hr hn (h.lo.trans (Nat.cast_le.mpr hj))) (ht _ hj hj')
      (norm_nonneg _) (by positivity)
  have htop : ‖(inc q (2*N-1):ℂ)*tent w (2*N)‖ ≤ C/N*R := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (inc_bd hr hn (h.lo.trans (Nat.cast_le.mpr (by omega : a ≤ 2*N-1))))
      (ht _ (by omega) le_rfl) (norm_nonneg _) (by positivity)
  have hs : ‖∑ i ∈ Ico a (2*N-1), (inc (inc q) i:ℂ)*tent w (i+1)‖ ≤ 4*C/N*R := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (variation h hr) hR))
    rw [Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨h1,h2'⟩ := mem_Ico.mp hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ht _ (by omega) (by omega)) (abs_nonneg _)
  have hq : |q a| ≤ 2*C/log N := by
    have ht' := hr.lip (x := 1/2) ⟨by norm_num,by norm_num⟩ (in_box hn h.lo ha)
    rw [hz,sub_zero] at ht'
    rw [show q a = F (a/N:ℝ) by simp [q,extW,ha]]
    exact ht'.trans ((le_div_iff₀ (by linarith : 0 < log N)).mpr
      (by linarith [mul_le_mul_of_nonneg_left h.near hc.le]))
  have hw : ‖-(q a:ℂ)*(∑ n ∈ range a,w n)‖ ≤ 2*C/log N*(peak*√N*log N^2) := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    have hw' := p.raw_bd rh h.hn hv (by omega : 1 ≤ a-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hw'
    exact mul_le_mul hq hw' (norm_nonneg _) (by positivity)
  rw [tf_left h,twice_abel _ _ (by omega) (ext_end _ hn)]
  refine (norm_sub_le _ _).trans ((add_le_add hw ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add htop
    (hu _ le_rfl (by omega)))) hs))).trans_eq ?_)
  unfold R leftFactor
  field_simp
  <;> ring
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N a : ℕ} {F : ℝ → ℝ} {C : ℝ}

lemma left_spec (rh : RiemannHypothesis) (h : Cut N a) (hr : Regular F C) (hz : F (1/2) = 0)
    (hC : 4*C ≤ N) (p : Packet N) :
    Spectral N (leftSeq p F a) (leftFactor C) := by
  refine ⟨leftSeq p F a,0,integrable_zero _ _ _,?_,?_,fun _ => left_bound rh h hr hz p⟩
  · intro x hx
    rw [pref_log _ _ _ hx]
    simp
  intro v
  rw [tf_left h]
  have hu (n : ℕ) (hi : n ∈ Ico a (2*N+1)) :
      ‖(extW N F n:ℂ)*p.tw v n‖ ≤ C*(2*N) := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (ext_bd hr h.npos (h.lo.trans (Nat.cast_le.mpr h₁)) (by omega))
      (p.bd v (mem_Icc.mpr ⟨by have := h.a2;omega,by omega⟩)) (norm_nonneg _) hr.1.le
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hu).trans ?_)
  rw [nsmul_eq_mul,Nat.card_Ico]
  have h1 : (↑(2*N+1-a:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (by have := h.a2;omega : 2*N+1-a ≤ 2*N)
  have hc := hr.1
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C*(2*N))).trans ?_
  have hh : 4*C ≤ (N:ℝ)^2 := by nlinarith [h.hn]
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (N:ℝ))]

lemma left_energy (rh : RiemannHypothesis) (h : Cut N a) (hr : Regular F C) (hz : F (1/2) = 0)
    (hC : 4*C ≤ N) (p : Packet N) :
    en N (leftSeq p F a) ≤ leftC (leftFactor C)*N*log N^3 := by
  have hc := hr.1
  have hp := peak_pos
  have hb := bulk_pos
  refine en_left h.hn (by unfold leftFactor;positivity) (left_spec rh h hr hz hC p) ?_
  intro n _ hn
  simp [leftSeq,show ¬ a ≤ n from fun h' => hn.not_ge (h.lo.trans (Nat.cast_le.mpr h'))]

def term (N a : ℕ) (f : Sq) := ∑ n ∈ Ico a N, f n*(E (N-n):ℂ)

lemma make_term (h : Cut N a) (p : Packet N) (F : ℝ → ℝ) :
    term N a (leftSeq p F a) =
      ∑ n ∈ J N, ∑ m ∈ (J N).filter (fun m => n+m ≤ N), leftSeq p F a n * prime N m := by
  have h1 := h.a2
  have hh (n : ℕ) (hn : n ∈ J N) :
      (J N).filter (fun m => n+m ≤ N) = Icc 1 (N-n) := by
    ext m
    simp only [mem_filter,J,mem_Icc]
    omega
  have hu (n : ℕ) :
      (∑ m ∈ Icc 1 (N-n), prime N m) = (E (N-n):ℂ) := by
    rw [E,Complex.ofReal_sum]
    refine sum_congr rfl fun m hm => proj _ _ ?_ (mem_Icc.mp hm).1
    have := (mem_Icc.mp hm).2
    omega
  trans ∑ n ∈ J N, leftSeq p F a n * (E (N-n):ℂ)
  · refine sum_subset (fun i hi => ?_) ?_
    · obtain ⟨ha,hb⟩ := mem_Ico.mp hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    intro n _ hn
    by_cases ht : a ≤ n
    · have he : N-n = 0 := by rw [mem_Ico] at hn;omega
      simp [E,he]
    simp [leftSeq,ht]
  exact sum_congr rfl fun n hn => by rw [hh n hn,← Finset.mul_sum,hu]

def finalC (C : ℝ) := 24*√(leftC (leftFactor C))*√(rightC costB)

theorem term_bound (rh : RiemannHypothesis) (h : Cut N a) (hr : Regular F C) (hz : F (1/2) = 0)
    (hC : 4*C ≤ N) (p : Packet N) :
    ‖term N a (leftSeq p F a)‖ ≤ finalC C * N * log N^3 * √(log N) := by
  have hn := h.npos
  have hl := base h.hn
  have ha : 0 < leftC (leftFactor C) := mul_pos (by norm_num) (block_pos _)
  have hb : 0 < rightC costB := add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (block_pos _)) (by positivity)
  let x := √(leftC (leftFactor C))*√N*log N*√(log N)
  let y := √(rightC costB)*√N*log N^2
  have hx : en N (leftSeq p F a) ≤ x^2 := by
    refine (left_energy rh h hr hz hC p).trans_eq ?_
    unfold x
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt ha.le,sq_sqrt hn.le,sq_sqrt (by linarith : 0 ≤ log N)]
    ring
  have hy : en N (prime N) ≤ y^2 := by
    refine (energy_B rh h.hn).trans_eq ?_
    unfold y
    rw [mul_pow,mul_pow,sq_sqrt hb.le,sq_sqrt hn.le]
    ring
  rw [make_term h]
  refine (pair_energy (X := (N:ℝ)/16) (by linarith [h.hn]) (by ring) (J N)
    _ _ (by unfold x;positivity : 0 < x) (by unfold y;positivity : 0 < y) hx hy).trans_eq ?_
  unfold x y finalC
  linear_combination (24*√(leftC (leftFactor C))*√(rightC costB)*log N^3*√(log N)) * sq_sqrt hn.le
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

def L (N : ℕ) := log ((N:ℝ)/2)
def rot (N : ℕ) (y : ℝ) := e (-2*y*L N)

structure Block (N : ℕ) where
  A : ℝ
  B : ℝ
  G : Finset ℝ
  ha : 10 ≤ A
  hla : 12 ≤ log A
  hab : A ≤ B
  hb : B ≤ N
  hg : ∀ y, y ∈ G ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y
  ne : G.Nonempty
  cap : (∑ y ∈ G, (sn13ZnM y:ℝ)) ≤ √N/4
  hn : 100 ≤ N
  small : 3*log N ≤ √N

variable {N : ℕ} {s : ℝ}
lemma Block.npos (b : Block N) : (0:ℝ) < N := by have := b.hn; positivity
lemma Block.logs (b : Block N) : 1 ≤ log N := base (by exact_mod_cast (by have := b.hn; omega : 64 ≤ N))

lemma Block.local_bd (Z : sn13ZnZ) (rh : RiemannHypothesis) (b : Block N) (x : ℝ) :
    (∑ y ∈ b.G.filter (fun y => x ∈ Set.Ioc y (y+1)), (sn13ZnM y:ℝ)) ≤ 15*log N := by
  have h := sn13IntervalMult Z rh b.G b.ha b.hla b.hab b.hb b.hg
    (u := x-5/4) (v := x) (by linarith)
  refine le_trans ?_ (h.trans_eq (by ring))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro y hy
  obtain ⟨ha,h1,h2⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨ha,by linarith,h1.le⟩

lemma Block.main_bell (Z : sn13ZnZ) (rh : RiemannHypothesis) (b : Block N)
    (hs : s = 1 ∨ s = -1) (v : ℝ) :
    (∑ y ∈ b.G, (sn13ZnM y:ℝ)*bell (v+s*y)) ≤ 200*log N := by
  have hl := b.logs
  have h := local_sum b.G id (fun y => (sn13ZnM y:ℝ)) (-s*v) (15*log N) (fun _ _ => by positivity)
    (by positivity) (b.local_bd Z rh)
  have he (y : ℝ) : bell (v+s*y) = bell (id y - -s*v) := by
    unfold bell
    rcases hs with rfl|rfl <;> simp [id] <;> ring_nf
  simp_rw [he]
  exact h.trans (by linarith)

lemma Block.main_edge (Z : sn13ZnZ) (rh : RiemannHypothesis) (b : Block N)
    (hs : s = 1 ∨ s = -1) (v : ℝ) :
    (∑ y ∈ b.G, (sn13ZnM y:ℝ)*edge (v+s*y)) ≤ 100000*log N^2 := by
  obtain ⟨z,hz,hm⟩ := Finset.exists_min_image b.G (fun y => |v+s*y|) b.ne
  have hb := sn13ShellPairSum Z rh b.G b.hn b.ha b.hla b.hab b.hb (η:=1) zero_lt_one
    le_rfl (N:=N) b.hg (S:=b.G) (by exact fun _ h => h) hz
  refine le_trans ?_ (hb.trans (by nlinarith [sq_nonneg (log N)]))
  refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  · linarith [edge_one (v+s*y)]
  rename_i hh
  have hp : 0 < |z-y| := by norm_num at hh;linarith
  have h : |z-y| ≤ 2*|v+s*y| := by
    have he : |z-y| = |(v+s*z)-(v+s*y)| := by
      rcases hs with rfl|rfl
      · simp
      rw [show v+-1*z-(v+-1*y) = -(z-y) by ring,abs_neg]
    rw [he]
    exact (abs_sub _ _).trans (by linarith [hm y hy])
  have he : 0 ≤ edge (v+s*y) := by unfold edge;positivity
  rw [le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left h he, edge_mul (v+s*y)]

def coeff (N : ℕ) (y : ℝ) := (sn13ZnM y:ℂ)*rot N y/(√N:ℂ)
def PacketA (Z : sn13ZnZ) (rh : RiemannHypothesis) (b : Block N)
    (hs : s = 1 ∨ s = -1) : Packet N where
  G := b.G
  y := fun y => s*y
  a := coeff N
  hy := by
    intro y hy
    obtain ⟨h1,h2,_⟩ := (b.hg y).mp hy
    rw [abs_mul,show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,
      abs_of_pos (by linarith [b.ha] : 0 < y),one_mul]
    exact h2.trans b.hb
  mass := by
    have := b.npos
    simp only [coeff,rot,norm_div,norm_mul,e_norm,mul_one,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr (by linarith [b.cap, sqrt_nonneg (N:ℝ)])
  hbell := by
    intro v
    have := b.npos
    simp only [coeff,rot,norm_div,norm_mul,e_norm,mul_one,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),div_mul_eq_mul_div,← Finset.sum_div]
    exact div_le_div_of_nonneg_right (b.main_bell Z rh hs v) (sqrt_nonneg _)
  hedge := by
    intro v
    simp only [coeff,rot,norm_div,norm_mul,e_norm,mul_one,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),div_mul_eq_mul_div,← Finset.sum_div]
    exact div_le_div_of_nonneg_right (b.main_edge Z rh hs v) (sqrt_nonneg _)

def correction (b : Block N) := (∑ y ∈ b.G, (sn13ZnM y:ℂ)^2*rot N y)/(N:ℂ)

lemma corr_bound (Z : sn13ZnZ) (rh : RiemannHypothesis) (b : Block N) :
    ‖correction b‖ ≤ 3*log N/√N := by
  have hn := b.npos
  have hl := b.logs
  have hm (y : ℝ) (hy : y ∈ b.G) : (sn13ZnM y:ℝ) ≤ 12*log N := by
    have ht := sn13IntervalMult Z rh b.G b.ha b.hla b.hab b.hb b.hg (u := y-1) (v := y) (by linarith)
    rw [sub_sub_cancel,mul_one] at ht
    exact le_trans (single_le_sum (f := fun z => (sn13ZnM z:ℝ))
      (fun _ _ => by positivity) (mem_filter.mpr ⟨hy,by linarith,le_rfl⟩)) ht
  rw [correction,norm_div,Complex.norm_natCast,div_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y ∈ b.G, 12*log N*(sn13ZnM y:ℝ) := by
      refine sum_le_sum fun y hy => ?_
      rw [norm_mul,rot,e_norm,mul_one,norm_pow,Complex.norm_natCast,sq]
      exact mul_le_mul_of_nonneg_right (hm y hy) (by positivity)
    _ ≤ 12*log N*(√N/4) := by rw [← Finset.mul_sum];exact mul_le_mul_of_nonneg_left b.cap (by positivity)
    _ = _ := by field_simp <;> ring_nf <;> rw [sq_sqrt hn.le]

def PacketB (Z : sn13ZnZ) (rh : RiemannHypothesis) (b : Block N) : Packet N where
  G := {0}
  y := fun _ => 0
  a := fun _ => correction b
  hy := by simp
  mass := by
    have := b.npos
    rw [sum_singleton]
    exact (corr_bound Z rh b).trans ((div_le_one (by positivity)).mpr b.small)
  hbell := by
    intro v
    rw [sum_singleton]
    refine (mul_le_of_le_one_right (norm_nonneg _) (show bell (v+0) ≤ 1 from
      inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (v+0)]))).trans ((corr_bound Z rh b).trans ?_)
    exact div_le_div_of_nonneg_right (by linarith [b.logs]) (sqrt_nonneg _)
  hedge := by
    intro v
    rw [sum_singleton]
    refine (mul_le_of_le_one_right (norm_nonneg _) (edge_one _)).trans ((corr_bound Z rh b).trans ?_)
    exact div_le_div_of_nonneg_right (by nlinarith [b.logs]) (sqrt_nonneg _)

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N : ℕ}

def stepH (N : ℕ) := 2*π/L N
def ν (_p : Block N) (c y : ℝ) := stepH N*((⌊y/stepH N-c+1/2⌋:ℝ)+c)-y
def Δ (p : Block N) (c : ℝ) (a : ℕ) : ℂ := ↑(
  -2/√a * (∑ y ∈ p.G, (sn13ZnM y:ℝ) *
    (sn13E ((y+ν p c y)*log a)-sn13E (y*log a)).re)
  + 2/(a:ℝ) * (∑ y ∈ p.G, (sn13ZnM y:ℝ)^2*(1-cos (ν p c y*log a))) : ℝ)
def W := Set.Ico (0:ℝ) 1
def valD (p : Block N) (n : ℕ) (c : ℝ) := Δ p c n * sn13E (-4*π*c)

theorem ν_meas (p : Block N) (y : ℝ) : Measurable (fun c => ν p c y) := by
  have hm : Measurable (fun c : ℝ => y/stepH N-c+1/2) := by fun_prop
  have hf : Measurable (fun c : ℝ => (⌊y/stepH N-c+1/2⌋:ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp hm)
  exact (measurable_const.mul (hf.add measurable_id)).sub_const y

theorem delta_meas (p : Block N) (n : ℕ) : Measurable (fun c => Δ p c n) := by
  unfold Δ sn13E
  have h := ν_meas p
  fun_prop

theorem delta_bdd (p : Block N) (n : ℕ) : ∃ M : ℝ, ∀ c, ‖Δ p c n‖ ≤ M := by
  let a := ∑ y ∈ p.G, (sn13ZnM y:ℝ)*2
  let b := ∑ y ∈ p.G, (sn13ZnM y:ℝ)^2*2
  refine ⟨|-2/√n| * a + |2/(n:ℝ)| * b,fun c => ?_⟩
  rw [Δ,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (abs_nonneg _)
    intro y _
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _ |>.trans ?_) (by positivity)
    exact (norm_sub_le _ _).trans (by rw [sn13En,sn13En]; norm_num)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (abs_nonneg _)
  intro y _
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _ |>.trans (by simp; linarith [abs_cos_le_one (ν p c y*log n)] ) : |1 + -cos (ν p c y*log n)| ≤ 2)


theorem integrable_D (p : Block N) (n : ℕ) : IntegrableOn (valD p n) W := by
  obtain ⟨A,ha⟩ := delta_bdd p n
  have hm : Measurable (valD p n) := (delta_meas p n).mul (by unfold sn13E;fun_prop)
  have hi : IntegrableOn (fun _ : ℝ => A) W := integrableOn_const (show volume W < ⊤ from measure_Ico_lt_top).ne
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards with c
  rw [valD,norm_mul,sn13En,mul_one]
  exact ha c

def co (N n : ℕ) (s : ℝ) :=
  let x := stepH N*log n+2*π*(2*s)
  if x = 0 then 1 else sin (x/2)/(x/2)
def side (b : Block N) (n : ℕ) (s : ℝ) := ∑ y ∈ b.G, (sn13ZnM y:ℂ)*rot N y*osc (s*y) n
def cm (b : Block N) := ∑ y ∈ b.G, (sn13ZnM y:ℂ)^2*rot N y

lemma revE (x : ℝ) : sn13E x = e x := by unfold e sn13E;rw [mul_comm]
lemma e_star (x : ℝ) : star (e x) = e (-x) := by
  change (starRingEnd ℂ) _ = _
  rw [e,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,e]
  simp
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N : ℕ}

def V (x t : ℝ) := Complex.exp (Complex.I * (t:ℂ) * (log x:ℂ))

lemma V_eq (x t : ℝ) : V x t = sn13E (t*log x) := by
  unfold V sn13E
  rw [Complex.ofReal_mul,mul_assoc]

set_option maxHeartbeats 1200000 in
theorem fourier (b : Block N) (n : ℕ) (hn : 0 < (n:ℝ)) :
    (∫ c in W, valD b n c) =
      -(1/(√n:ℂ)) * ((co N n (-1):ℂ)*side b n (-1)+(co N n 1:ℂ)*side b n 1) -
      (1/(n:ℂ))*((co N n (-1)+co N n 1:ℝ):ℂ)*cm b := by
  let X := (N:ℝ)/2
  have hN : 2 < (N:ℝ) := by exact_mod_cast (by have := b.hn;omega : 2 < N)
  have hx : 1 < X := by unfold X;linarith
  have hx' : 0 < X := by linarith
  have hst : 0 < stepH N := div_pos (by positivity) (log_pos hx)
  let γ (i : Fin b.G.card) := (b.G.equivFin.symm i).val
  let m (i : Fin b.G.card) := (sn13ZnM (γ i):ℝ)
  have reind {R : Type} [AddCommMonoid R] (f : ℝ → R) :
      ∑ i, f (γ i) = ∑ y ∈ b.G, f y := by
    rw [← sum_coe_sort b.G f]
    exact Fintype.sum_equiv b.G.equivFin.symm _ _ fun _ => rfl
  let r (c y : ℝ) := y-stepH N*(y/stepH N-c-(⌊y/stepH N-c+1/2⌋:ℝ))
  let d (c : ℝ) : ℝ := if (n:ℝ) < n then 0 else
    -2/√n * (∑ i, m i * (V n (r c (γ i))-V n (γ i)).re)
    + 2/(n:ℝ) * (∑ i, (m i)^2*(1-cos ((r c (γ i)-γ i)*log n)))
  let Z (x : ℝ) := ∑ i, (m i:ℂ)*V x (γ i)
  let M (k : ℤ) :=
    let t := stepH N*log n+2*π*k
    if t = 0 then 1 else sin (t/2)/(t/2)
  let k := (2:ℤ)
  let H (c : ℝ) := Complex.exp (-2*π*Complex.I*(k:ℂ)*(c:ℂ))
  have h : (∫ c in (0:ℝ)..1, (d c:ℂ)*H c) =
      -(1/(√n:ℂ))*((M (-k):ℂ)*Z (n*X^(-(k:ℝ)))+(M k:ℂ)*star (Z (n*X^(k:ℝ)))) -
      (1/(n:ℂ))*((M (-k)+M k:ℝ):ℂ)*(∑ i, (m i:ℂ)^2*V X (-(k:ℝ)*γ i)) :=
    (Conjectures.TriangleLogSaving.N03b N n k _ γ m n hN hn hn (by decide)).2 le_rfl
  have hr (c y : ℝ) : r c y = y+ν b c y := by
    unfold r ν
    generalize (⌊y/stepH N-c+1/2⌋:ℝ) = a
    field_simp
    ring
  have hd (c : ℝ) : (d c:ℂ)*H c = valD b n c := by
    have hH : H c = sn13E (-4*π*c) := by
      unfold H sn13E k
      congr 1
      push_cast
      ring
    unfold valD
    rw [hH]
    congr 1
    simp only [d,if_neg (lt_irrefl _),Δ,m,hr,V_eq,add_sub_cancel_left]
    rw [reind (fun y => (sn13ZnM y:ℝ)*(sn13E ((y+ν b c y)*log n)-sn13E (y*log n)).re),
        reind (fun y => (sn13ZnM y:ℝ)^2*(1-cos (ν b c y*log n)))]
  have hZ (x : ℝ) : Z x = ∑ y ∈ b.G, (sn13ZnM y:ℂ)*V x y := by
    simpa only [Z,m,Complex.ofReal_natCast] using reind (fun y => ((sn13ZnM y:ℝ):ℂ)*V x y)
  have h1 : Z (n*X^(-(k:ℝ))) = side b n (-1) := by
    rw [hZ,side]
    refine sum_congr rfl fun y _ => ?_
    rw [V_eq,revE,rot,osc,mul_assoc,← e_add,log_mul hn.ne' (rpow_pos_of_pos hx' _).ne',log_rpow hx']
    unfold k
    change _ = _ * e (-2*y*log X+_)
    push_cast
    congr 2
    ring
  have h2 : star (Z (n*X^(k:ℝ))) = side b n 1 := by
    rw [hZ,star_sum,side]
    refine sum_congr rfl fun y _ => ?_
    rw [star_mul,mul_comm (star _),star_natCast,V_eq,revE,e_star,rot,osc,mul_assoc,← e_add,
      log_mul hn.ne' (rpow_pos_of_pos hx' _).ne',log_rpow hx']
    unfold k
    change _ = _ * e (-2*y*log X+_)
    push_cast
    congr 2
    ring
  have hc : (∑ i, (m i:ℂ)^2*V X (-(k:ℝ)*γ i)) = cm b := by
    simp only [m,Complex.ofReal_natCast]
    rw [reind (fun y => (sn13ZnM y:ℂ)^2*V X (-(k:ℝ)*y)),cm]
    refine sum_congr rfl fun y _ => ?_
    rw [V_eq,revE,rot]
    norm_num [k,X,L]
  have hm : M (-k) = co N n (-1) := by norm_num [M,co,k]
  have hp : M k = co N n 1 := by norm_num [M,co,k]
  simp_rw [hd,h1,h2,hc,hm,hp] at h
  rw [W, integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact h

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N n a : ℕ} {s C : ℝ}

lemma Regular.mono {F : ℝ → ℝ} {D : ℝ} (h : Regular F C) (hle : C ≤ D) :
    Regular F D := by
  obtain ⟨hc,hf,d,hd,hl⟩ := h
  exact ⟨hc.trans_le hle,fun x hx => (hf x hx).trans hle,d,
    fun x hx => ⟨(hd x hx).1,(hd x hx).2.trans hle⟩,
    fun x y hx hxy hy => (hl x y hx hxy hy).trans
      (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hxy))⟩

def Uniform (C : ℝ) := ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ d : Bool,
  ∀ z : ℝ, 0 < z → z ≤ 1/4 → Regular (amp s d z) C

lemma uniform_exists : ∃ C, Uniform C := by
  have hu (s : ℝ) (h : s = 1 ∨ s = -1) : ∃ C, ∀ d : Bool,
      ∀ z : ℝ, 0 < z → z ≤ 1/4 → Regular (amp s d z) C := by
    obtain ⟨P,hp⟩ := regular_diff (profile_smooth h true)
    obtain ⟨Q,hq⟩ := regular_diff (profile_smooth h false)
    refine ⟨max P Q, fun d z hz hz' => ?_⟩
    cases d
    · exact (hq z hz hz').mono (le_max_right _ _)
    exact (hp z hz hz').mono (le_max_left _ _)
  obtain ⟨P,hp⟩ := hu 1 (Or.inl rfl)
  obtain ⟨Q,hq⟩ := hu (-1) (Or.inr rfl)
  refine ⟨max P Q, fun s hs d z hz hz' => ?_⟩
  rcases hs with rfl|rfl
  · exact (hp d z hz hz').mono (le_max_left _ _)
  exact (hq d z hz hz').mono (le_max_right _ _)

lemma amp_val (hs : s = 1 ∨ s = -1) (d : Bool) (hl : 4 ≤ L N)
    (hn : (0:ℝ) < n) (hN : (0:ℝ) < N) (hx : (n/N:ℝ) ∈ Set.Icc (1/4:ℝ) 1) :
    amp s d (L N)⁻¹ (n/N:ℝ) = L N * co N n s / denom d (n/N:ℝ) := by
  have hp : 0 < L N := by linarith
  have hq : (L N)⁻¹ ≤ 1/4 := by rw [← one_div,div_le_div_iff₀ hp (by norm_num)];linarith
  have h0 : profile s d (0,(n/N:ℝ)) = 0 := by
    rcases hs with rfl|rfl <;> norm_num [profile,arg]
    left
    rw [mul_comm,Real.sin_three_mul,Real.sin_pi]
    norm_num
  have he : arg s ((L N)⁻¹,(n/N:ℝ)) = (stepH N*log n+2*π*(2*s))/2 := by
    have hh : log (2*((n:ℝ)/N)) = log n-L N := by
      rw [L,log_div hN.ne' (by norm_num),log_mul (by norm_num) (by positivity),log_div hn.ne' hN.ne']
      ring
    unfold arg stepH
    dsimp only
    rw [hh]
    field_simp
    ring
  have ht : stepH N*log n+2*π*(2*s) ≠ 0 := by
    intro h
    apply arg_ne hs (show ((L N)⁻¹,(n/N:ℝ)) ∈ box from ⟨⟨by dsimp; positivity,hq⟩,hx⟩)
    rw [he,h,zero_div]
  unfold amp diff
  rw [h0,sub_zero,profile,he]
  simp only [co,if_neg ht,div_inv_eq_mul]
  ring

variable (Z : sn13ZnZ) (rh : RiemannHypothesis) (b : Block N)
def seq (a : ℕ) (hs : s = 1 ∨ s = -1) (d : Bool) :=
  leftSeq (if d then PacketB Z rh b else PacketA Z rh b hs)
    (amp s d (L N)⁻¹) a

lemma main_val (hs : s = 1 ∨ s = -1) :
    (PacketA Z rh b hs).val n = (vonMangoldt n:ℂ)*(side b n s/(√N:ℂ)) := by
  simp only [Packet.val,PacketA,coeff,side,div_mul_eq_mul_div,Finset.sum_div]

lemma corr_val :
    (PacketB Z rh b).val n = (vonMangoldt n:ℂ)*(cm b/(N:ℂ)) := by
  simp [Packet.val,PacketB,correction,cm,osc,e]

lemma seq_main (hs : s = 1 ∨ s = -1) (hl : 4 ≤ L N) (h : Cut N a)
    (ha : a ≤ n) (hu : n ≤ N) :
    seq Z rh b a hs false n =
    (L N:ℂ)*(vonMangoldt n:ℂ)*(co N n s:ℂ)*side b n s/(√n:ℂ) := by
  have hN := b.npos
  have hle := h.lo.trans (Nat.cast_le.mpr ha)
  have hn : (0:ℝ) < n := by linarith
  simp only [seq,leftSeq,if_pos ha,extW,if_pos hu,Bool.false_eq_true,if_false,main_val,
    amp_val hs false hl hn hN (in_box hN hle hu),denom,sqrt_div (Nat.cast_nonneg _)]
  push_cast
  have hn' : (√n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.2 hn).ne'
  have hN' : (√N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.2 hN).ne'
  field_simp

lemma seq_corr (hs : s = 1 ∨ s = -1) (hl : 4 ≤ L N) (h : Cut N a)
    (ha : a ≤ n) (hu : n ≤ N) :
    seq Z rh b a hs true n =
    (L N:ℂ)*(vonMangoldt n:ℂ)*(co N n s:ℂ)*cm b/(n:ℂ) := by
  have hN := b.npos
  have hle := h.lo.trans (Nat.cast_le.mpr ha)
  have hn : (0:ℝ) < n := by linarith
  simp only [seq,leftSeq,if_pos ha,extW,if_pos hu,if_true,corr_val,
    amp_val hs true hl hn hN (in_box hN hle hu),denom]
  push_cast
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

-- Growth estimates adapted from SN13.
private lemma sn13Large  :
    ∀ᶠ N : ℕ in atTop, 200 ≤ N ∧
      let A := (N : ℝ) ^ (1 / 4 : ℝ)
      let X := (N : ℝ) / 2
      let η := (N : ℝ) ^ (-1 / 10 : ℝ)
      12 ≤ A ∧ 12 ≤ Real.log A ∧ A + 10 ≤ Real.sqrt (N : ℝ) / 4 ∧
      4 ≤ X ∧ 4 ≤ Real.log X ∧ 1 ≤ Real.log (N : ℝ) ∧ η ≤ 1 / 4 ∧ 1 ≤ η * X ∧
      η * Real.log (N : ℝ) ≤ 1 := by
  
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hA : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hn
  have hηX : Tendsto (fun N : ℕ => (N : ℝ) ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop 200, hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hηX.eventually_ge_atTop 2,
    hn.eventually hs] with N hN ha hal hxl hnl het hxp h
  have h0 : (0 : ℝ) < N := by positivity
  have h1 : (200 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hN, by linarith, hal, by nlinarith, by linarith, hxl, hnl, ?_, ?_, ?_⟩
  · rw [neg_div]
    exact le_of_lt het
  · have hmul : (N : ℝ) ^ (-1 / 10 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) ^ (9 / 10 : ℝ) / 2 := by
      have hpow : (N : ℝ) ^ (-1 / 10 : ℝ) * (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add h0]
        norm_num
      linarith
    rw [hmul]
    linarith

  norm_num [Real.norm_eq_abs,abs_of_pos (show 0 < log N by linarith),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  rw [neg_div, Real.rpow_neg h0.le,inv_mul_le_iff₀ (by positivity),mul_one]
  exact h

lemma growth (K ε C : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 200 ≤ N ∧
      let A := (N : ℝ) ^ (1 / 4 : ℝ)
      let X := (N : ℝ) / 2
      let η := (N : ℝ) ^ (-1 / 10 : ℝ)
      10 ≤ A ∧ 12 ≤ log A ∧ A + 10 ≤ √N / 4 ∧
      4 ≤ X ∧ 4 ≤ log X ∧ 1 ≤ log N ∧ η ≤ 1 / 4 ∧ 1 ≤ η * X ∧
      η * log N ≤ 1 ∧ 3*log N ≤ √N ∧ 4*C ≤ N ∧ 16*K ≤ ε*√(log N) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hn)
  filter_upwards [sn13Large,hn.eventually_ge_atTop (4*C),ht.eventually_ge_atTop (16*K/ε)] with N h hc hk
  obtain ⟨hN,ha,hl,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨hN,by linarith,hl,h1,h2,h3,h4,h5,h6,h7,?_,hc,(div_le_iff₀' hε).mp hk⟩
  have h0 : (0:ℝ) < N := by positivity
  have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlog := log_le_sub_one_of_pos (rpow_pos_of_pos h0 (1/4:ℝ))
  rw [log_rpow h0] at hlog
  nlinarith

lemma cut_create {N : ℕ} {η : ℝ} (hn : 200 ≤ N) (he : 0 < η) (he' : η ≤ 1/4)
    (hex : 1 ≤ η*(N/2:ℝ)) (hl : η*log N ≤ 1) :
    let x := (N/2:ℝ)*(1-η)
    let a := ⌈x⌉₊
    Cut N a ∧ (Ico 1 N).filter (fun n : ℕ => x ≤ (n:ℝ)) = Ico a N := by
  intro x a
  have hN : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have hlo : (N:ℝ)/4 ≤ x := by unfold x;nlinarith
  have ha : x ≤ a := Nat.le_ceil x
  have hu : (a:ℝ) ≤ N/2 := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    unfold a x at *
    linarith
  have h1 : 1 ≤ a := Nat.one_le_ceil_iff.mpr (by linarith)
  constructor
  · refine ⟨by omega,hlo.trans ha,by exact_mod_cast (by linarith : (a:ℝ) ≤ N),?_⟩
    have hle : (a/N:ℝ) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    have hge : (1-η)/2 ≤ (a/N:ℝ) := (le_div_iff₀ hp).mpr (by unfold x at ha;linarith)
    rw [abs_of_nonpos (by linarith : (a/N:ℝ)-1/2 ≤ 0)]
    have := log_pos (by linarith : 1 < (N:ℝ))
    nlinarith
  ext n
  simp only [mem_filter,mem_Ico,a, Nat.ceil_le]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  exact fun h => ⟨⟨h1.trans (Nat.ceil_le.mpr h.1),h.2⟩,h.1⟩
end
end NA5

namespace NA5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

variable {N n a : ℕ} {s C ε : ℝ}
variable (Z : sn13ZnZ) (rh : RiemannHypothesis) (b : Block N)

def total (b : Block N) (a : ℕ) :=
  ∑ n ∈ Ico a N, (vonMangoldt n:ℂ)*(∫ c in W, valD b n c)*(E (N-n):ℂ)

include Z rh in
theorem total_eq (hl : 4 ≤ L N) (h : Cut N a) :
    (L N:ℂ)*total b a =
      -((term N a (seq Z rh b a (s:=-1) (.inr rfl) false) +
         term N a (seq Z rh b a (s:=1) (.inl rfl) false)) +
        (term N a (seq Z rh b a (s:=-1) (.inr rfl) true) +
         term N a (seq Z rh b a (s:=1) (.inl rfl) true))) := by
  simp only [total,term,Finset.mul_sum,← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨ha,hN⟩ := mem_Ico.mp hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by have := h.a2; omega : 0 < n)
  rw [fourier b n hp,seq_main Z rh b _ hl h ha hN.le,seq_main Z rh b _ hl h ha hN.le,
    seq_corr Z rh b _ hl h ha hN.le,seq_corr Z rh b _ hl h ha hN.le,Complex.ofReal_add]
  ring

include Z rh in
theorem total_bd (hl : 4 ≤ L N) (h : Cut N a) (hc : Uniform C) (hh : 4*C ≤ N)
    (he : 0 < ε) (hk : 16*finalC C ≤ ε*√(log N)) :
    ‖2*total b a‖ ≤ ε*(N:ℝ)*log N^3 := by
  have hp : 0 < L N := by linarith
  have hq : (L N)⁻¹ ≤ 1/4 := by rw [← one_div,div_le_div_iff₀ hp (by norm_num)];linarith
  let M := finalC C * N * log N^3 * √(log N)
  have hb {s : ℝ} (hs : s = 1 ∨ s = -1) (d : Bool) :
      ‖term N a (seq Z rh b a hs d)‖ ≤ M :=
    term_bound rh h (hc s hs d _ (by positivity) hq) (amp_zero hs d _) hh _
  have ht : L N*‖total b a‖ ≤ 4*M := by
    have hl' : ‖(L N:ℂ)‖ = L N := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    rw [← hl',← norm_mul,total_eq Z rh b hl h,norm_neg]
    rw [show 4*M = (M+M)+(M+M) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _)))
      ((norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))))
  have hn := h.npos
  have hlog : 0 < log N := by linarith [b.logs]
  have hhalf : log N ≤ 2*L N := by
    have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have heq : L N = log N-log 2 := log_div hn.ne' (by norm_num)
    linarith
  rw [norm_mul,Complex.norm_ofNat]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 8*M := by linarith
    _ = (16*finalC C)*√(log N)*(N*log N^3/2) := by unfold M;ring
    _ ≤ ε*√(log N)*√(log N)*(N*log N^3/2) := by gcongr
    _ = log N/2*(ε*(N:ℝ)*log N^3) := by rw [mul_assoc ε, mul_self_sqrt hlog.le];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end NA5

open Filter Real Finset MeasureTheory NA5
set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.N05aV2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let takeBlock : ℝ → ℕ → ℝ → Finset ℝ → Prop := fun A cap B Γ =>
  full (Set.Ioc A B) Γ ∧ B ∈ Γ ∧ (∑ y ∈ Γ, mult y) ≤ cap ∧
  ∃ d : ℝ, B < d ∧ 0 < mult d ∧ (∀ y : ℝ, B < y → y < d → mult y = 0) ∧
    cap < (∑ y ∈ Γ, mult y) + mult d
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let A := (N:ℝ)^(1/4:ℝ)
let x₀ := X*(1-(N:ℝ)^(-1/10:ℝ))
let cap := ⌊Real.sqrt x₀/4⌋₊
∃ (B : ℝ) (Γ : Finset ℝ), takeBlock A cap B Γ ∧
let h := 2*Real.pi/L
let ν : ℝ → ℝ → ℝ := fun c y => h*((⌊y/h-c+1/2⌋:ℝ)+c)-y
let Δ : ℝ → ℕ → ℝ := fun c a =>
  -2/Real.sqrt a * (∑ y ∈ Γ, (mult y:ℝ) *
    (e ((y+ν c y)*Real.log a)-e (y*Real.log a)).re)
  + 2/(a:ℝ) * (∑ y ∈ Γ, (mult y:ℝ)^2*(1-Real.cos (ν c y*Real.log a)))
let W := Set.Ico (0:ℝ) 1
let mang : ℕ → ℂ := fun a => (ArithmeticFunction.vonMangoldt a:ℂ)
let I := (Finset.Ico 1 N).filter (fun a : ℕ => x₀ ≤ (a:ℝ))
let E : ℕ → ℝ := fun n => ∑ b ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt b-1)
let D : ℕ → ℝ → ℂ := fun a c => (Δ c a:ℂ)*e (-4*Real.pi*c)
(∀ a ∈ I, MeasureTheory.IntegrableOn (D a) W) ∧
‖2 * ∑ a ∈ I, mang a * (∫ c in W, D a c) * (E (N-a):ℂ)‖ ≤ ε*(N:ℝ)*(Real.log N)^3) := by
  intro rh ρ mult full takeBlock e ε hε
  have zc : sn13ZnZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  obtain ⟨C,hC⟩ := uniform_exists
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (growth (finalC C) ε C hε)
  obtain ⟨N₁,h100,hh⟩ := Conjectures.TriangleLogSaving.SN1V2 rh
  refine ⟨max N₀ N₁, le_trans h100 (le_max_right _ _), ?_⟩
  intro N hN X L A x₀ cap
  obtain ⟨h200,ha,hla,hc,hx,hl4,hlog,he1,hex,helog,hsmall,hcN,hk⟩ :=
    hN₀ N ((le_max_left _ _).trans hN)
  obtain ⟨B,⟨Γ,hg,hB,hm,hnext⟩,_⟩ := (hh N ((le_max_right _ _).trans hN)).1
  refine ⟨B,Γ,⟨hg,hB,hm,hnext⟩,?_⟩
  intro h ν Δ W mang I E D
  let η := (N:ℝ)^(-1/10:ℝ)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/4 := he1
  have hX : X = (N:ℝ)/2 := rfl
  have hx' : 4 ≤ X := hx
  have hx0 : x₀ = X*(1-η) := rfl
  have hAB : A ≤ B := ((hg B).mp hB).1.1.le
  have hg' : ∀ y, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y := by
    intro y
    rw [hg y]
    exact and_assoc
  have hcap : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ √N/4 := by
    have h1 : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ cap := Nat.cast_le.mpr hm
    have h2 : (cap:ℝ) ≤ √x₀/4 := Nat.floor_le (by positivity)
    have h3 : √x₀ ≤ √N := sqrt_le_sqrt (by nlinarith)
    linarith
  have hb := sn13YnCap zc rh Γ ha hla hAB hg' hcap hc
  have hcap' : (∑ y ∈ Γ, (sn13ZnM y:ℝ)) ≤ √N/4 := by simpa using hcap
  have hbn : B ≤ (N:ℝ) := by
    have hn : (200:ℝ) ≤ N := by exact_mod_cast h200
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  let b : NA5.Block N := ⟨A,B,Γ,ha,hla,hAB,hbn,hg',⟨B,hB⟩,hcap',by omega,hsmall⟩
  obtain ⟨hcut,hi⟩ := cut_create h200 he he' hex helog
  constructor
  · intro n _
    exact integrable_D b n
  have heq : I = Ico ⌈x₀⌉₊ N := hi
  rw [heq]
  exact total_bd zc rh b hl4 hcut hC hcN hε hk
