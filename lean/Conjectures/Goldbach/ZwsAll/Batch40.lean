import Conjectures.Goldbach.ZwsAll.Batch28
import Conjectures.Goldbach.ZwsAll.Batch19
import Conjectures.Goldbach.ZwsAll.Batch12
import Conjectures.Goldbach.ZwsAll.Batch30
import Conjectures.Goldbach.ZwsAll.Batch16
import Conjectures.Goldbach.ZwsAll.Batch13
import Conjectures.Goldbach.ZwsAll.Batch20
import Conjectures.Goldbach.ZwsAll.Batch08
import Conjectures.Goldbach.ZwsAll.Batch37
import Conjectures.Goldbach.ZwsAll.Batch17
import Conjectures.Goldbach.ZwsAll.Batch11

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolventMicroAmplitude -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Finset SignedStep
open SpectralChen.Intervals.Rows.Ordered
open Middle (rest mask_split)

def anchor (I : List ℕ) := if I = I.dropLast ++ [3] then 3 else 1
def term (R : Tariff) (G u y : ℝ) (i : ℕ) :=
  R.moment (u + log i) *
    (√R.S*exp (-y) + (√R.W*exp (-G/2))/√i * exp (-y/2))
def charge (R : Tariff) (M G u y : ℝ) (I : List ℕ) :=
  (1.00001*1.5*R.H/(v I*M)) * expand (term R G u y) (rest I) (anchor I)

variable {c : Cell} {N : ℕ} {R : Tariff} {P I J A : List ℕ} {C M key t w G u : ℝ}

theorem payment {d i : ℕ} {y : ℝ} (h : R.Nonneg) (hn : 0 < N) (hd : 0 < d)
    (ht : t ≤ log N/2) (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d)
    (hC : 0 ≤ C) (hM : 0 < M) (hv : 0 < v I) (hu : 0 ≤ u) :
    (1.00001 / v I * (d/(C*M))) * scaled R c N u C i d ≤
      (1.00001*1.5*R.H/(v I*M)) * term R G u y i := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hm := h.positive (add_nonneg hu (log_natCast_nonneg i))
  have hH := h.height
  have hW := h.spacing
  have hmul := add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg R.S))
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ √R.W / √i))
  unfold term scaled Tariff.kernel
  have he : √(R.W*exp (c.b-2*c.Y)/i/d) = √R.W/√i * √(exp (c.b-2*c.Y)/d) := by
    rw [show R.W*exp (c.b-2*c.Y)/i/d = (R.W/i)*(exp (c.b-2*c.Y)/d) by ring,
      sqrt_mul (by positivity),sqrt_div (by positivity)]
  rw [he]
  rw [show -(G+y)/2 = -G/2 + -y/2 by ring,exp_add] at hmul
  by_cases hc : C = 0
  · rw [hc]
    simp only [zero_mul,div_zero,mul_zero]
    positivity
  have hC' := hC.lt_of_ne (Ne.symm hc)
  have hs := mul_le_mul_of_nonneg_left hmul
    (show 0 ≤ 1.00001*1.5*R.H/(v I*M)*R.moment (u+log i) by positivity)
  apply le_trans _ (hs.trans_eq (by ring))
  apply le_of_eq
  field_simp
  <;> ring

namespace Input
variable {F : ℕ → ℝ} (h : Input c N P C M)
include h

theorem amplitude {K : List ℕ} (hL : 21 ≤ log N)
    (hb : ProductBound N (restrictBy (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K)) (prefixMask N I)) A F)
    (hf : ModulusCost F) (he : P = J ++ (I ++ K)) (ha : A.Sublist J) :
    |value (reflectedSample c N P key C) (M / 0.2814) (I ++ K) A| ≤
      (1.00001 / v (I ++ K) * (A.prod / (C*M))) * F A.prod := by
  let D := reflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have ht : (A ++ I ++ K).Sublist P := by rw [he,List.append_assoc]; exact ha.append (List.Sublist.refl _)
  have hs := (List.sublist_append_left (A++I) K).trans ht
  have hi : (I ++ K).Sublist P := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist P := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v (I ++ K) := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=[]) (J:=[]) hf D h.large (by simp)
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hA) (by simp) 1
  simp only [restrictBy_apply,bits,List.map_nil,List.prod_nil,mul_one,prefixMask,List.length_nil,
    pow_zero,one_mul] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 21 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / (C*0.2814) := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v (I ++ K) * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mask_split I K]
  have hu' : |(reflection c N - reflectedRef c N P) (fun ω => (prefixMask N I ω * prefixMask N K ω) * packet (hit N) g D.lam 1 A ω)| ≤ (1 + 4 * D.lam 1) * F A.prod := by
    refine le_trans (le_of_eq ?_) hu
    congr 2
    funext ω
    ring
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu' (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)

theorem cost_bound (r : Prices R c N P C)
    (he : P = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (reflectedSample c N P key C) t w A k)
    (ht : t ≤ log N/2) (hg : G ≤ t-c.b+2*c.Y) (hu : t-k*w ≤ u) :
    |value (reflectedSample c N P key C) (M/0.2814) I A| ≤ charge R M G u (k*w) I := by
  have hA : A.Sublist P := by rw [he]; exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have hlog : log A.prod ≤ u := by linarith only [hk,hu]
  have hu' := (log_natCast_nonneg _).trans hlog
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have hi : I.Sublist P := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hs : ∃ K, (K = [] ∨ K = [3]) ∧ I = rest I ++ K ∧ anchor I = K.prod := by
    unfold rest anchor
    split
    · exact ⟨[3],Or.inr rfl,by assumption,by simp⟩
    · exact ⟨[],Or.inl rfl,by simp,by simp⟩
  obtain ⟨K,hK,he',hd⟩ := hs
  have hfull : P = J ++ (rest I ++ K) := by rw [←he',he]
  have hf : ∀ i, ModulusCost (scaled R c N u C i) :=
    fun i => scale_cost (r.nonneg.cost c N i hu') hC.le
  have hm : (rest I).Sublist P := by
    rw [hfull]; exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hb := h.amplitude (key:=key) r.large
    (expand_product (h.nodup.sublist hm) hf (fun L X => h.measured (L:=L) (X:=X) r hfull ha hlog hK))
    (bundle_cost hf _ _) hfull ha
  rw [←he'] at hb
  apply hb.trans
  unfold charge bundle
  rw [hd]
  exact expand_le (by positivity)
    (fun j _ => payment r.nonneg h.positive hpos ht hg hk hC.le hM hv hu')
    (by rcases hK with rfl|rfl <;> simp)
    (fun p hp => (h.primes p (hm.subset hp)).1.pos)

end Input
end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroRateData -/
section
namespace SpectralChen.Resolvent.Finite.Micro
open Lanes
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
open Middle (rest)

def Million := 1000000
def Grid := 32000000

def pair : ℕ → ℕ × ℕ
  | 3 => (1098613,577351)
  | 5 => (1609438,447214)
  | 7 => (1945911,377965)
  | 11 => (2397896,301512)
  | 13 => (2564950,277351)
  | 17 => (2833214,242536)
  | 19 => (2944439,229416)
  | 23 => (3135495,208515)
  | _ => (0,0)

def shift0 (a b c p r : ℕ) :=
  ceilQuot ((a*Grid^2+b*p*Grid+c*p^2)*r) (Grid^2*Million)
def shift1 (b c p r : ℕ) :=
  ceilQuot ((b*Grid+2*c*p)*r) (Grid*Million)
def shift2 (c r : ℕ) := ceilQuot (c*r) Million
def Fee.shift (F : Fee) (p : ℕ) : Fee :=
  let l := (pair p).1
  let r := (pair p).2
  ⟨shift0 F.a F.c F.e l Million,shift0 F.b F.d F.f l r,
   shift1 F.c F.e l Million,shift1 F.d F.f l r,
   shift2 F.e Million,shift2 F.f r⟩
def Fee.add (F G : Fee) : Fee :=
  ⟨F.a+G.a,F.b+G.b,F.c+G.c,F.d+G.d,F.e+G.e,F.f+G.f⟩
def Fee.iterate (F : Fee) : List ℕ → Fee
  | [] => F
  | p::I =>
    let G := F.iterate I
    G.add (G.shift p)

def gap (p : Row) := p.lo + 100*p.iy - 2*p.hi
def short (p : Row) := Nat.sqrt (p.s*S^2 / 10^9)+1
def space (p : Row) := Nat.sqrt (p.o*(S*prec)^2 / (10^9*(lower (gap p) 1600)^2))+1

def poly0 (b j : ℕ) := 259*b^2 + 1296*b*j + 1884*j^2
def poly1 (b j : ℕ) := (518*b*j+1296*j^2)*32
def poly2 (j : ℕ) := 259*j^2*32^2

def startFee (p : Row) (m : ℕ) (I : List ℕ) : Fee :=
  let f := 100001*3*p.hi*vDen I*S
  let d := 100000*2*400*vNum I*m*10^21
  let x := f*short p
  let y := f*space p
  let a := poly0 p.deficit p.t
  let c := poly1 p.deficit p.t
  let e := poly2 p.t
  ⟨ceilQuot (x*a) d,ceilQuot (y*a) d,ceilQuot (x*c) d,ceilQuot (y*c) d,
    ceilQuot (x*e) d,ceilQuot (y*e) d⟩

def refFee (p : Row) (m : ℕ) (I : List ℕ) : Fee :=
  let F := (startFee p m I).iterate (if I = I.dropLast ++ [3] then I.dropLast else I)
  if I = I.dropLast ++ [3] then F.shift 3 else F

def reflected (p : Row) (m : ℕ) : Table :=
  ⟨p.hi*2/25,count p.iz,true,false,(List.range 9).map (fun i => refFee p m (Lower.segment i))⟩

def coeffCheck (p : Row) : Bool :=
  decide (2*p.hi ≤ p.lo+100*p.iy ∧
     p.s*S^2 ≤ (short p)^2 * 10^9 ∧
     p.o*(S*prec)^2 ≤ (space p*lower (gap p) 1600)^2*10^9)

end SpectralChen.Resolvent.Finite.Micro
end

/- SpectralChen.Transfer.GlobalResolventMicroShift -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Lanes Real

def gentle (p : ℕ) := 0 < p ∧ p*prec ≤ lower (pair p).1 Million ∧
  Million^2 ≤ (pair p).2^2*p

def eval3 (a b c : ℕ) (x : ℝ) := (a:ℝ)+b*x+c*x^2

def Fee.eval (F : Fee) (x z y : ℝ) :=
  eval3 F.a F.c F.e x / S * exp (-y) + eval3 F.b F.d F.f x / S * z * exp (-y/2)

variable {a b c p l r : ℕ} {x y z : ℝ}

theorem eval3_pos (a b c : ℕ) (hx : 0 ≤ x) : 0 ≤ eval3 a b c x := by
  unfold eval3; positivity

theorem eval3_mono (a b c : ℕ) (hx : 0 ≤ x) (h : x ≤ y) :
    eval3 a b c x ≤ eval3 a b c y := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) (Nat.cast_nonneg _))

theorem shift_bound (a b c l r : ℕ) (hx : 0 ≤ x) :
    eval3 a b c (x+l/(Grid:ℝ))*(r/(Million:ℝ)) ≤
      eval3 (shift0 a b c l r) (shift1 b c l r) (shift2 c r) x := by
  have h₀ := rounded ((a*Grid^2+b*l*Grid+c*l^2)*r) (by decide : 0 < Grid^2*Million)
  have h₁ := rounded ((b*Grid+2*c*l)*r) (by decide : 0 < Grid*Million)
  have h₂ := rounded (c*r) (by decide : 0 < Million)
  apply le_trans _ (add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_right h₁ hx))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
  unfold eval3 Grid Million
  push_cast
  exact le_of_eq (by ring)

theorem Fee.eval_add (F G : Fee) (x z y : ℝ) :
    (F.add G).eval x z y = F.eval x z y + G.eval x z y := by
  simp only [Fee.eval,Fee.add,eval3,Nat.cast_add]
  ring

theorem Fee.eval_shift (F : Fee) (hp : gentle p) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    F.eval (x+log p/32) (z/√p) y ≤ (F.shift p).eval x z y := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have hm : (0:ℝ) < Million := by norm_num [Million]
  have hl : x + log p/32 ≤ x + (pair p).1/(Grid:ℝ) := by
    have hh := log_bound h₁ (by decide : 0 < Million) h₂
    unfold Grid
    norm_num [Million] at hh ⊢
    linarith only [hh]
  have hq : 1/√p ≤ (pair p).2/(Million:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm,one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast h₃
  have hx' := add_nonneg hx (div_nonneg (log_natCast_nonneg p) (by norm_num : (0:ℝ) ≤ 32))
  have h₄ := shift_bound F.a F.c F.e (pair p).1 Million hx
  rw [div_self hm.ne',mul_one] at h₄
  have h₅ := shift_bound F.b F.d F.f (pair p).1 (pair p).2 hx
  have h₆ := mul_le_mul (eval3_mono F.b F.d F.f hx' hl) hq
    (by positivity) (eval3_pos _ _ _ (hx'.trans hl))
  have hS := scale_pos
  unfold Fee.eval Fee.shift
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((eval3_mono _ _ _ hx' hl).trans h₄) hS.le) (exp_pos _).le
  · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (h₆.trans h₅) hS.le) hz)

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroIterate -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes
open Middle (rest)
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
variable {d k : ℕ} {P I J : List ℕ} {F : Fee} {A y x : ℝ} {f : ℕ → ℝ}

theorem many_rates
    (h : ∀ d : ℕ, 0 < d → A*f d ≤ F.eval (x+log d/32) (1/√d) y)
    (hx : 0 ≤ x) (hi : ∀ p ∈ I, gentle p) (hd : 0 < d) :
    A*expand f I d ≤ (F.iterate I).eval (x+log d/32) (1/√d) y := by
  induction I generalizing d with
  | nil => exact h d hd
  | cons p I ih =>
    have hp := hi p List.mem_cons_self
    have hi' := fun q hq => hi q (List.mem_cons_of_mem p hq)
    have hl := ih hi' hd
    have hu := ih hi' (Nat.mul_pos hp.1 hd)
    rw [expand,mul_add,Fee.iterate,Fee.eval_add]
    apply add_le_add hl
    apply hu.trans
    have hp' := hp.1
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),sqrt_mul (by positivity),
      show x+(log p+log d)/32 = x + log d/32 + log p/32 by ring,
      show 1/(√p*√d) = (1:ℝ)/√d/√p by ring]
    exact Fee.eval_shift _ hp (add_nonneg hx (div_nonneg (log_natCast_nonneg _) (by norm_num)))
      (by positivity)

theorem all_gentle {i : ℕ} (hi : i ≤ 8) :
    ∀ p ∈ Lower.segment i, gentle p := by
  have test : ∀ p ∈ Lower.segment 8, gentle p := by
    unfold gentle
    decide +kernel
  exact fun p hp => test p (List.drop_sublist_drop_left opening (by omega : 29-8 ≤ 29-i) |>.subset hp)

theorem suffix (h : Lower.segment k = J ++ I) : Lower.segment I.length = I := by
  have hsub : I <:+ opening := by
    have hk : I <:+ Lower.segment k := ⟨J,h.symm⟩
    exact hk.trans (List.drop_suffix _ _)
  obtain ⟨L,hl⟩ := hsub
  have hlen : opening.length = 29 := rfl
  unfold Lower.segment
  rw [←hl] at hlen ⊢
  rw [List.length_append] at hlen
  rw [show 29-I.length=L.length by omega,List.drop_left]

theorem fee_cover {p : Row} {m : ℕ} (hi : ∀ q ∈ I, gentle q) (hx : 0 ≤ x)
    (h : ∀ d : ℕ, 0 < d → A*f d ≤ (startFee p m I).eval (x+log d/32) (1/√d) y) :
    A*expand f (rest I) (anchor I) ≤ (refFee p m I).eval x 1 y := by
  have he : ∀ q ∈ rest I, gentle q := by
    unfold rest
    split
    · rename_i hI
      exact fun q hq => hi q (by rw [hI]; exact List.mem_append_left _ hq)
    · exact hi
  have hr {d : ℕ} (hd : 0 < d) := many_rates h hx he hd
  unfold rest at hr
  unfold anchor refFee rest
  split
  · rename_i he
    have hm : gentle 3 := by unfold gentle; decide +kernel
    have ht := hr (by decide : 0 < 3)
    rw [ite_eq_left he] at ht
    exact ht.trans (Fee.eval_shift _ hm hx zero_le_one)
  · rename_i he
    have ht := hr (by decide : 0 < 1)
    rw [ite_eq_right he] at ht
    simpa using ht

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroWindow -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Finset
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)

variable {p : Row} {P : List ℕ} {N u : ℕ} {c : Ordered.Cell} {M x : ℝ}

def margins (p : Row) := 11600 ≤ p.lo ∧ p.hi ≤ 17200 ∧ 20*p.hi ≤ 21*p.lo ∧
  40 ≤ p.iz ∧ p.iz ≤ 69 ∧ p.iz+1 ≤ p.iy ∧ 25 ∣ p.hi ∧
  (13200 ≤ p.lo ∨ p.iz ≤ 62)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem margins_ok (hp : p ∈ Ordered.Micro.current) : margins p := by
  have h : Ordered.Micro.current.all (fun a => decide (11600 ≤ a.lo ∧ a.hi ≤ 17200 ∧
    20*a.hi ≤ 21*a.lo ∧ 40 ≤ a.iz ∧ a.iz ≤ 69 ∧ a.iz+1 ≤ a.iy ∧ 25 ∣ a.hi ∧
    (13200 ≤ a.lo ∨ a.iz ≤ 62))) = true := by decide +kernel
  unfold margins
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem prob_scale (hd : P.Nodup) (ho : ∀ r ∈ P, 3 ≤ r)
    (h3 : 3 ∈ P) (hN : 3 ∣ N) : 2*v P ≤ prob N P := by
  induction P with
  | nil => simp at h3
  | cons q P ih =>
    have hd' := (List.nodup_cons.mp hd).2
    have hu := fun p hp => ho p (List.mem_cons_of_mem q hp)
    rw [v,prob_cons hd]
    rcases List.mem_cons.mp h3 with hq|hm
    · subst q
      rw [ite_eq_left hN,one_mul]
      have hv := (prob_range (N:=N) hd' hu).1
      norm_num [g] at *
      linarith only [hv]
    · have hg := g_pos (ho q List.mem_cons_self)
      have h₀ := mul_le_mul_of_nonneg_left (ih hd' hu hm) (sub_nonneg.mpr hg.2.le)
      rw [mul_left_comm] at h₀
      apply h₀.trans
      have hv := prob_range (N:=N) hd' hu
      exact mul_le_mul_of_nonneg_right (by split <;> linarith only [hg.1]) (hv.2.2.le.trans hv.1)

theorem prob_match (hd : P.Nodup) (hv : ∀ r, r ∈ P ↔ r.Prime ∧ 3 ≤ r ∧ (r:ℝ) ≤ c.z)
    (hN : u.Coprime (2*Cell.P c.z)) : prob (N*u) P = prob N P := by
  have he : P.toFinset.filter (fun p => ¬ p ∣ N*u) = P.toFinset.filter (fun p => ¬p ∣ N) := by
    ext p
    by_cases hp : p ∈ P
    · obtain ⟨hp',ho,hz⟩ := (hv p).mp hp
      have h : p ∣ Cell.P c.z := Finset.dvd_prod_of_mem (fun x : ℕ => x) (s:=Cell.primes c.z)
        (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz)),hp',ho⟩)
      have hc := hp'.coprime_iff_not_dvd.mp ((hN.of_dvd_right (dvd_mul_of_dvd_right h 2)).symm)
      simp [hp'.dvd_mul,hc]
    · simp [hp]
  rw [prob,prob,independent_mask hd,independent_mask hd,he]

theorem Input.root_value (h : Input c N P (V N c.z / v P) M)
    (hn : 4 ≤ N) (ht : log N ≤ c.b) (hb : c.b ≤ 43) (hz : c.z ≤ 240)
    (ho : 33 ≤ log N ∨ c.z ≤ 53)
    (hs : ∀ q ∈ P, (q:ℝ) ≤ c.z)
    (hV : 1/7 ≤ V N c.z)
    (hr : reflection c N (prefixMask N P) ≤ (V N c.z / v P)*v P*M*x) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤ 1/10^8 + M*x := by
  let F := fun u => prefixMask N P (residue N u)
  let D := if c.z ≤ 53 then (0:ℝ) else c.z
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [joint,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u P []
  have ht' : c.Target N D F := by
    intro t hm hy _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    have hy' : c.z < (t:ℝ) := by
      unfold D at hy
      split at hy
      · exact lt_of_le_of_lt (by assumption) (by exact_mod_cast hrow.2.2.2.1 rfl)
      · exact hy
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact hy'.not_ge (hpt ▸ hs p hpr)
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hv := V_pos N c.z
  have hP := (prob_range (N:=N) h.nodup (fun q hq => (h.primes q hq).2)).2.2
  rw [reflection_eq,div_mul_cancel₀ _ hP.ne'] at hr
  have hD : 0 ≤ D := by unfold D; split; exact le_rfl; exact (exp_pos _).le
  have hh := c.nonnegative_test ht hD hpos ht'
  apply (div_le_div_of_nonneg_right hh (B_pos hn _ _).le).trans
  rw [add_div]
  apply add_le_add
  · rw [div_le_iff₀ (B_pos hn _ _)]
    unfold D
    split
    · rw [mul_zero]
      exact mul_nonneg (by norm_num) (B_pos hn _ _).le
    · rename_i hl
      have he : 100000000000000 ≤ (N:ℝ) := by
        have hlog := log_bound (a:=33) (b:=1) (x:=100000000000000) (by decide)
          (by decide) (by decide +kernel)
        norm_num at hlog
        exact (log_le_log_iff (by norm_num) hN).mp (hlog.trans (ho.resolve_right hl))
      rw [B]
      have hu := mul_le_mul hb hz (exp_pos _).le (by norm_num)
      linarith only [hu,he,mul_le_mul_of_nonneg_left hV hN.le]
  · rw [B]
    rw [show (N:ℝ)*V N c.z/6=(N:ℝ)/6*V N c.z by ring]
    rw [← div_div,div_le_iff₀ hv]
    exact hr.trans_eq (by ring)

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroPoly -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
variable {p : Row} {I : List ℕ} {m : ℕ} {x y : ℝ}

def price (p : Row) : Tariff :=
  ⟨p.hi/400,p.deficit/10^9,p.t/10^9,p.s/10^9,p.o/10^9⟩

theorem price_nn (p : Row) : (price p).Nonneg := by
  constructor <;> unfold price <;> simp only <;> positivity

theorem roots (h : coeffCheck p = true) :
    √(price p).S ≤ (short p:ℝ)/S ∧
    √(price p).W * exp (-((gap p:ℝ)/800)/2) ≤ (space p:ℝ)/S := by
  simp only [coeffCheck,decide_eq_true_eq] at h
  have hS := scale_pos
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    change (p.s:ℝ)/10^9 ≤ _
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h.2.1
  have hprec := prec_pos
  have he := lower_le (gap p) (by decide : 0 < 1600)
  have hb : (p.o:ℝ)*(S*(prec:ℝ))^2 ≤ ((space p:ℝ)*lower (gap p) 1600)^2*10^9 := by
    exact_mod_cast h.2.2
  have hw : √((p.o:ℝ)/10^9) * (S*prec:ℝ) ≤ (space p:ℝ)*lower (gap p) 1600 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hb
  have hh := hw.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  change √((p.o:ℝ)/10^9) * _ ≤ _
  rw [show -((gap p:ℝ)/800)/2 = -((gap p:ℝ)/↑(1600:ℕ)) by push_cast; ring,exp_neg]
  field_simp at hh ⊢
  linarith only [hh]

theorem polynomial (p : Row) (x : ℝ) :
    (price p).moment (32*x) =
      eval3 (poly0 p.deficit p.t) (poly1 p.deficit p.t) (poly2 p.t) x / 10^21 := by
  unfold Tariff.moment SpectralChen.Intervals.Rows.Ordered.Moment.price
    price eval3 poly0 poly1 poly2
  push_cast
  ring

def pref (p : Row) (I : List ℕ) (m : ℕ) : ℝ :=
  1.00001*1.5*(price p).H/(v I*(m/(S:ℝ)))

def factor (p : Row) (I : List ℕ) := 100001*3*p.hi*vDen I*S
def divisor (I : List ℕ) (m : ℕ) := 100000*2*400*vNum I*m*10^21

theorem project (p : Row) (hm : 0 < m) (ho : ∀ q ∈ I, 3 ≤ q)
    (a b c w : ℕ) (hx : 0 ≤ x) :
    pref p I m * (eval3 a b c x / 10^21) * ((w:ℝ)/S) ≤
      eval3 (ceilQuot (factor p I*w*a) (divisor I m))
        (ceilQuot (factor p I*w*b) (divisor I m))
        (ceilQuot (factor p I*w*c) (divisor I m)) x / S := by
  obtain ⟨hn,hd,hv⟩ := ratio ho
  have hs := scale_pos
  have hpos : 0 < divisor I m := by unfold divisor; positivity
  have h₀ := rounded (factor p I*w*a) hpos
  have h₁ := rounded (factor p I*w*b) hpos
  have h₂ := rounded (factor p I*w*c) hpos
  apply le_trans _ (div_le_div_of_nonneg_right (add_le_add
    (add_le_add h₀ (mul_le_mul_of_nonneg_right h₁ hx))
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) hs.le)
  unfold pref factor divisor eval3 price
  rw [hv]
  push_cast
  exact le_of_eq (by field_simp; ring)

theorem origin {d : ℕ} (h : coeffCheck p = true) (hm : 0 < m)
    (ho : ∀ q ∈ I, 3 ≤ q) (hx : 0 ≤ x) :
    pref p I m * term (price p) ((gap p:ℝ)/800) (32*x) y d ≤
      (startFee p m I).eval (x+log d/32) (1/√d) y := by
  have hx' := add_nonneg hx (div_nonneg (log_natCast_nonneg d) (by norm_num : (0:ℝ) ≤ 32))
  let X := x + log d/32
  have ht : 0 ≤ (price p).moment (32*X) :=
    (price_nn _).positive (mul_nonneg (by norm_num) hx')
  have hpf : 0 ≤ pref p I m := by
    obtain ⟨_,_,hv⟩ := ratio ho
    unfold pref price
    rw [hv]
    positivity
  have hbound (w : ℕ) := project p hm ho (poly0 p.deficit p.t) (poly1 p.deficit p.t)
    (poly2 p.t) w hx'
  rw [←polynomial] at hbound
  have hm' := mul_nonneg hpf ht
  have h₀ := (mul_le_mul_of_nonneg_left (roots h).1 hm').trans (hbound (short p))
  have h₁ := (mul_le_mul_of_nonneg_left (roots h).2 hm').trans (hbound (space p))
  have he := add_le_add (mul_le_mul_of_nonneg_right h₀ (exp_pos (-y)).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ 1/√d)) (exp_pos (-y/2)).le)
  apply le_trans _ he
  unfold term
  rw [show 32*x+log d = 32*X by unfold X; ring]
  exact le_of_eq (by unfold X; ring)

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroReady -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
variable {p : Row} {m k N : ℕ} {I J : List ℕ} {c : Cell} {C t key : ℝ}

theorem time (h : 25 ∣ p.hi) :
    ((reflected p m).H:ℝ)/32 = (price p).H := height (iz:=p.iz) (mark:=false) h

theorem seed_reflected (p : Row) (m : ℕ) :
    val (reflected p m).seed = 20*(((reflected p m).H:ℝ)/32) := by
  norm_num [Table.seed,reflected,val,S]
  ring

theorem lookup (he : (reflected p m).primes = J ++ I) (hl : I.length ≤ 8) :
    (reflected p m).entry I = refFee p m I := by
  have hh := suffix (k:=count p.iz) he
  change (((List.range 9).map (fun i => refFee p m (Lower.segment i)))[I.length]?).getD default = _
  rw [List.getElem?_map,List.getElem?_eq_getElem
    (show I.length < (List.range 9).length by simp; omega),List.getElem_range]
  change refFee p m (Lower.segment I.length) = _
  rw [hh]

theorem price_bound (h : coeffCheck p = true) (hm : 0 < m)
    (he : (reflected p m).primes = J ++ I) (hl : I.length ≤ 8)
    (ho : ∀ q ∈ I, 3 ≤ q) (k : ℕ) :
    let T := reflected p m
    charge (price p) (m/S) (gap p/800) (32 * rem T.m k) (k*(1/64)) I ≤
      (T.entry I).amount T.m k := by
  have hh := suffix (k:=count p.iz) he
  have hi : ∀ q ∈ I, gentle q := hh ▸ all_gentle hl
  let x := rem (reflected p m).m k
  have hx : 0 ≤ x := by unfold x rem; positivity
  have hcost := fee_cover (I:=I) (p:=p) (m:=m) (A:=pref p I m)
    (f:=term (price p) (gap p/800) (32*x) (k*(1/64))) (y:=k*(1/64))
    hi hx (fun _ _ => origin h hm ho hx)
  dsimp only
  rw [lookup he hl]
  apply hcost.trans
  unfold Fee.eval eval3 Fee.amount x
  rw [show -(k*(1/(64:ℝ))) = -(k:ℝ)/64 by ring,
    show -(k:ℝ)/64/2 = -(k:ℝ)/128 by ring]
  exact le_of_eq (by ring)

theorem full_ready (h : (reflected p m).check = true) (ht : 25 ∣ p.hi)
    (hc : coeffCheck p = true) (hm : 0 < m)
    (hl : t ≤ log N/2) (hu : log N ≤ c.b)
    (hg : (gap p:ℝ)/800 ≤ t-c.b+2*c.Y)
    (hr : Input c N (reflected p m).primes C (m/S))
    (hp : Prices (price p) c N (reflected p m).primes C) :
    Ready (reflected p m) (reflectedSample c N (reflected p m).primes key C)
      ((m/S)/0.2814) 1.015 t := by
  let T := reflected p m
  have hT : t ≤ ((T.H:ℝ)/32)/2 := by rw [time ht]; linarith only [hl,hu,hp.height]
  have hs := scale_pos
  refine ⟨h,by positivity,hT,fun q hq => (hr.primes q hq).2,hr.finite_product_cap.cap_bound,
    by norm_num,?_,?_,?_⟩
  · norm_num [Table.capInt,reflected,val,ceilQuot,S]
  · rw [seed_reflected,time ht]
    exact hr.product_seed hp.height
  · intro J I A k he ha hfit hlen _
    have hh : t - k*(1/64) ≤ 32*rem T.m k := by
      have h₁ : (T.H:ℝ) ≤ ((T.H-k:ℕ):ℝ) + k := by exact_mod_cast (show T.H ≤ T.H-k+k by omega)
      rw [show T.m = T.H by rfl,rem]
      linarith only [hT,h₁]
    exact (hr.cost_bound hp he ha hfit hl hg hh).trans
      (price_bound hc hm he hlen (fun q hq => (hr.primes q (by rw [he]; simp [hq])).2) k)

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventMicroFinal -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Micro
open Real SignedReflection.Targets
open Lanes (spos view)
open SpectralChen.Intervals.Rows (B V tripleWeight)
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered (Cell)
open SpectralChen.Intervals.Rows.Ordered.Lower (Row)
variable {p : Row} {m N k : ℕ} {c : Ordered.Cell}

set_option maxHeartbeats 1800000 in
theorem triple_bound (g : GRH) (hp : p ∈ Ordered.Micro.current)
    (hc : Ordered.Micro.Matches c p) (hn : 4 ≤ N)
    (ha : (p.lo:ℝ)/400 ≤ log N) (hb : log N ≤ (p.hi:ℝ)/400)
    (hm : Lanes.S ≤ 8*m)
    (hmass : c.L N (fun _ => 1) ≤ (N:ℝ)/6 * ((m:ℝ)/Lanes.S))
    (hr : coeffCheck p = true) (h : (reflected p m).check = true)
    (hk : k*(1/(64:ℝ)) ≤ (p.lo:ℝ)/800) :
    let T := reflected p m
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      1/10^8 + (m/(Lanes.S:ℝ))*(1+(view T.n 1.015 T.initial k).1) := by
  let T := reflected p m
  let P := T.primes
  let C := V N c.z / v P
  obtain ⟨hlo,hhi,hstep,hz,hz',hy,hmul,hcut⟩ := margins_ok hp
  have ⟨hh,hb',hy',hz''⟩ := hc
  have hL : 29 ≤ log N := by
    have : (11600:ℝ) ≤ p.lo := by exact_mod_cast hlo
    linarith only [ha,this]
  have hU : c.b ≤ 43 := by
    have : (p.hi:ℝ) ≤ 17200 := by exact_mod_cast hhi
    linarith only [hb',this]
  have hshort : c.b ≤ 1.05 * log N := by
    have : 20*(p.hi:ℝ) ≤ 21*p.lo := by exact_mod_cast hstep
    linarith only [ha,hb',this]
  have hwidth : c.Z ≤ c.Y-c.h := by
    have : (p.iz:ℝ)+1 ≤ p.iy := by exact_mod_cast hy
    linarith only [hy',hz'',hh,this]
  have ht : (p.lo:ℝ)/800 ≤ log N/2 := by linarith only [ha]
  have hg : (gap p:ℝ)/800 ≤ p.lo/800-c.b+2*c.Y := by
    simp only [coeffCheck,decide_eq_true_eq] at hr
    have he := hr.1
    rw [gap,Nat.cast_sub he,hb',hy']
    push_cast
    linarith only
  have hm' : 0 < m := by have := spos; omega
  have hl : 0.125 ≤ (m:ℝ)/Lanes.S := by
    have hu : (Lanes.S:ℝ) ≤ 8*m := by exact_mod_cast hm
    rw [le_div_iff₀ scale_pos]
    linarith
  have hseg := segment_ok hz hz'
  rw [←hz''] at hseg
  obtain ⟨h12,h240,hd,hpr,hv⟩ := hseg
  have hd' : P.Nodup := hd
  have hcover : ∀ p, p ∈ P ↔ Nat.Prime p ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z := hpr
  have ho := fun q hq => ((hcover q).mp hq).2.1
  have hv' : 3 ≤ 21*v P := hv
  have h3 : 3 ≤ c.z := by change 3 ≤ exp c.Z; linarith
  have hp' := prob_range (N:=N) hd' ho
  have hprob : prob N P = V N c.z := by
    simpa [primeReference,prob] using reference_value (N:=N) (q:=1) hd' hcover
  have hV : 1/7 ≤ V N c.z := by linarith only [hprob,hv',hp'.1]
  have hC : 1 ≤ C := (one_le_div hp'.2.2).mpr (hp'.1.trans_eq hprob)
  have heven : 3 ∣ N → 2 ≤ C := by
    intro hN
    apply (le_div_iff₀ hp'.2.2).mpr
    exact (prob_scale hd' ho ((hcover _).mpr ⟨Nat.prime_three,le_rfl,by simpa using h3⟩)
      hN).trans_eq hprob
  have hi : Input c N P C (m/(Lanes.S:ℝ)) := by
    refine ⟨by omega,by linarith only [hL],hshort,hl,by linarith only [h3],hwidth,
      hd',fun q hq => ⟨((hcover q).mp hq).1,ho q hq⟩,?_,hC,hmass.trans_eq (mul_comm _ _),?_⟩
    · linarith only [hv',mul_le_mul_of_nonneg_right hL hp'.2.2.le]
    · intro a hmem _
      rw [prob_match hd' hcover (c.sample_unit (by linarith only [h3]) hwidth hmem).2,
        hprob,show C*v P = V N c.z by exact div_mul_cancel₀ _ hp'.2.2.ne']
  have hbound : ∀ q ∈ P, (q:ℝ) ≤ c.z := fun q hq => ((hcover q).mp hq).2.2
  have hdata : Prices (price p) c N P C := by
    obtain ⟨hs,hw⟩ := Ordered.Micro.T9 g hp hc N
    exact ⟨price_nn p,by linarith only [hL],hb'.le,hbound,hs,Ordered.Micro.T5' g hp hc,
      hw,h3,heven⟩
  have hcut' : 33 ≤ log N ∨ c.z ≤ 53 := by
    rcases hcut with hcut|hcut
    · have hu : (13200:ℝ) ≤ p.lo := by exact_mod_cast hcut
      exact Or.inl (by linarith only [hu,ha])
    right
    have hZ : c.Z ≤ (62:ℝ)/16 := by
      have : (p.iz:ℝ) ≤ 62 := by exact_mod_cast hcut
      linarith only [this,hz'']
    apply (exp_le_exp.mpr hZ).trans
    have hel : exp (62/16) ≤ (53:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 53)
      rw [←exp_nat_mul,show (↑(16:ℕ):ℝ)*(62/16) = ↑(62:ℕ)*1 by norm_num,exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le) _).trans (by norm_num)
    exact hel
  have hready := full_ready (key:=0) h hmul hr hm' ht (hb.trans_eq hb'.symm) hg hi hdata
  exact hi.root_value hn (hb.trans_eq hb'.symm) hU h240 hcut' hbound hV
    (hi.reflected_reading hready.covers hk)

end SpectralChen.Resolvent.Finite.Micro

end
end

/- SpectralChen.Transfer.GlobalResolventOrdinary -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (V V_pos S B)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_seven)
open SignedReflection.Packets.FinitePrime
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset SignedStep
open SpectralChen.Lanes (outerList view shift_time)

def Transfer (N : ℕ) (Z t : ℝ) (z : OpeningGroup) (W : Bounds) : Prop :=
  ∀ {q : ℕ}, Covers (data N q (exp Z) 0 (P Z)) 1 t (1/z.K)
      (outerList Z) opening (view z.n 1.0005 (z.initial false)) →
    Cap (data N q (exp Z) 0 (P Z)) 1 1.0005 (P Z ++ seven) →
    Covers (data N q (exp Z) 0 (P Z)) 1 t (1/z.K) [] (P Z ++ seven) W

structure Ordinary (N : ℕ) (Z Y t : ℝ) (i j : ℕ) (z : OpeningGroup) (W : Bounds) : Prop where
  geo : Corrections.Geometry N Z Y
  even : Even N
  grh : GRH
  valid : z.valid = true
  checked : z.certificate = true
  upper : log N ≤ z.H
  half : t ≤ log N / 2
  width : Y ≤ t
  budget : i/(z.K:ℝ) = t
  cutoff : j/(z.K:ℝ) = Y
  transfer : Transfer N Z t z W

namespace Ordinary
variable {N q b i j k : ℕ} {Z Y t X : ℝ} {z : OpeningGroup} {W : Bounds}
    (h : Ordinary N Z Y t i j z W)
include h

theorem grid_pos : 0 < z.K := (OpeningGroup.tables h.checked).pos

theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.geo.hn; omega, by linarith only [h.geo.low],
    exp_le_exp.mpr h.geo.zmax,P_seven_nodup _,fun _ => mem_P_seven h.geo.zmin,
    hq,hu,hb,hv,hc⟩

theorem base_one : Base N 1 1 (exp Z) (P Z) := by
  apply h.base (by decide) (by simp) (by decide)
  · exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  · simp

theorem base_power {u : ℝ} (hq : q ∈ activeBand N (exp Z) u)
    {e : ℕ} (he : 0 < e) : Base N (q^e) q (exp Z) (P Z) := by
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hs⟩ := mem_filter.mp (mem_filter.mp hq').1
  apply h.base (pow_pos hp.pos e) ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
    (dvd_pow_self _ he.ne')
  · exact fun p hpr hd => (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
  · intro p hm
    obtain ⟨hpr,_,hle⟩ := (mem_P_seven h.geo.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)

theorem read (hb : Base N q b (exp Z) (P Z)) (hk : k*(1/(z.K:ℝ)) ≤ t - log q) :
    B .first N (exp Z) * (1-(W k).2) / q.totient ≤ starred N (exp Z) q ∧
    starred N (exp Z) q ≤ B .first N (exp Z) * (1+(W k).1) / q.totient := by
  have hz := h.geo.zmin
  have hmin : 6 ≤ log N * v (P Z ++ seven) := by
    have hd := SpectralChen.Intervals.Rows.Ordered.Grid.v_lower h.grh hz
    have hL := h.geo.low
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [h.geo.zmax,hL]
  have hi := OpeningGroup.prime_initial (key:=0) h.valid h.checked hb h.grh
    h.half h.upper (Lanes.split hz) hmin
  have hc := finite_prime_cap (key:=0) hb.hn hb.positive
    (by linarith only [hb.low]) hb.nodup hb.cover hb.clear hmin
  exact prime_reading h.geo.hn h.even hb.positive hb.nodup hb.cover
    (h.transfer hi hc.cap_bound) hk

theorem index {l : ℕ} (hq : log q ≤ l*(1/(z.K:ℝ))) (hl : l ≤ j) :
    ((i-l:ℕ):ℝ)*(1/(z.K:ℝ)) ≤ t - log q := by
  have hp := h.grid_pos
  have hji : j ≤ i := by
    have hle : j/(z.K:ℝ) ≤ i/(z.K:ℝ) := by rw [h.cutoff,h.budget]; exact h.width
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hle
  rw [Nat.cast_sub (hl.trans hji),sub_mul,←div_eq_mul_one_div,h.budget]
  linarith only [hq]

theorem marked : ∀ q ∈ activeBand N (exp Z) (exp Y),
    starred N (exp Z) q ≤ B .first N (exp Z) * (1+(W (i-Lanes.shift z.K q)).1) / ((q:ℝ)-1) := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1
  have hb : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have hl : Lanes.shift z.K q ≤ j := (Lanes.shift_le h.grid_pos hp.pos).mpr (by rwa [h.cutoff])
  have hh := (h.read hb (h.index (shift_time h.grid_pos q) hl)).2
  rwa [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh

theorem square : ∀ q ∈ activeBand N (exp Z) (exp (Y/2)),
    starred N (exp Z) (q^2) ≤ B .first N (exp Z)*(1+(W (i-j)).1)/(q^2 : ℕ).totient := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1.pos
  have hv : log ((q^2:ℕ):ℝ) ≤ j*(1/(z.K:ℝ)) := by
    rw [←div_eq_mul_one_div,h.cutoff,Nat.cast_pow,log_pow,Nat.cast_ofNat]
    have hh := (log_le_iff_le_exp (by positivity : 0 < (q:ℝ))).mpr hle
    linarith
  exact (h.read (h.base_power hq (by decide : 0 < 2)) (h.index hv le_rfl)).2

theorem unmarked : B .first N (exp Z) * (1-(W i).2-0.0000001) ≤ S .first N (exp Z) 1 := by
  apply h.geo.unmarked
  have hh := (h.read h.base_one (k:=i) (by
    rw [←div_eq_mul_one_div,h.budget]; simp)).1
  simpa using hh

theorem ordinary (hu : 0 ≤ (W (i-j)).1)
    (h1 : (∑ q ∈ activeBand N (exp Z) (exp Y), starred N (exp Z) q) ≤ B .first N (exp Z)*X) :
    SpectralChen.Intervals.Rows.debit .first N (exp Z) (exp Y) ≤
      B .first N (exp Z) * (X/2 + (1+(W (i-j)).1)*(2/exp Z) + 0.0002 + 0.0000001) :=
  h.geo.ordinary hu h1 h.square

end Ordinary
end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventForRow -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09 SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Clock (P)
open SpectralChen.Intervals.Rows (V V_pos)
open Real SignedStep

theorem ordinary_row {r : Row} (hr : r ∈ rows) {N : ℕ} (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) {W : Bounds}
    (htransfer : Transfer N (r.iz/128) (r.lo/256) (s09Group (groupIndex r)) W) :
    let z := s09Group (groupIndex r)
    Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.lo*z.K/256)
      (r.iy*z.K/128) z W := by
  intro z
  obtain ⟨hi,h⟩ := row_entry hr
  have hz := h.zmin
  have hu := (Grid.v_lower G hz).trans (Grid.v_le_V hz N)
  rw [div_le_iff₀ (by linarith : 0 < (r.iz:ℝ)/128),mul_comm] at hu
  have hgeo : Corrections.Geometry N (r.iz/128) (r.iy/128) :=
    ⟨hn,h.low.trans ha,hz,by linarith only [h.zmax,ha],by linarith only [h.ymin,hb],
      by linarith only [h.sum,ha],hu⟩
  exact ⟨hgeo,he,G,OpeningGroup.all_valid _ hi,OpeningGroup.all_checked _ hi,
    hb.trans h.hi,by linarith only [ha],by linarith only [h.sum,hz],
    h.i_eq,h.j_eq,htransfer⟩

theorem group_dvd {i : ℕ} (hi : i < 10) : (s09Group i).K ∣ 32 := by
  interval_cases i <;> decide +kernel

theorem ordinary_result {r : Row} (hr : r ∈ rows) {N : ℕ} (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) {m R : ℕ} :
    let z := s09Group (groupIndex r)
    let u := r.iz*z.K/128
    Lanes.accept z false m R = true → u ≤ R → Lanes.pays (Grid.extra z.K u) = true →
    Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.lo*z.K/256)
      (r.iy*z.K/128) z (Lanes.result z false m u) := by
  intro z u hv hle hp
  obtain ⟨hi,h⟩ := row_entry hr
  apply ordinary_row hr hn he G ha hb
  intro q h₀ hc
  have hmax : (r.lo:ℝ)/256 ≤ z.H/2 := by
    change (r.lo:ℝ)/256 ≤ ((s09Group (groupIndex r)).H:ℝ)/2
    linarith only [ha,hb,h.hi]
  exact Lanes.transfer G (OpeningGroup.all_valid _ hi) (OpeningGroup.all_checked _ hi)
    (group_dvd hi) h.zmin h.z_eq.symm hmax hv hle hp (by norm_num) h₀ hc

end SpectralChen.Resolvent.Finite

end
end

/- Chen.Intervals.S09.S09Budget -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open Real
variable {r : Row} {z : OpeningGroup}

structure Fact (r : Row) (z : OpeningGroup) : Prop where
  prime : accept z false (depth z) (lastPrime z) = true
  product : accept z true (depth z) (lastProduct z) = true
  low : r.lower z ≤ lastPrime z
  high : r.refl z ≤ lastProduct z
  band : r.lower z < r.upper z
  top : r.upper z ≤ r.k z
  fits : r.k z < z.n
  anchor : 19*z.K ≤ r.refl z
  positive : 0 < r.refl z
  cover : r.hi ≤ r.iz+3*r.iy
  late : pays (extra z.K (r.lower z)) = true
  last : pays (extra z.K (r.refl z)) = true
  anti : antiCheck z.n (r.one z) = true
  square : r.plus z ≤ 3*S
  budget : fitsBudget (r.minus z) (r.debit z) (r.tr z) r.m r.iz z.K (r.refl z) = true

theorem verify_row (hv : verify z = true) (hr : r ∈ rows) (hh : applies z r = true) : Fact r z := by
  simp only [verify,Bool.and_eq_true] at hv
  have h := List.all_eq_true.mp hv.2 r hr
  simp only [hh,Bool.not_true,Bool.false_or,Row.check,Row.indices,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hu,hb,ht,hf,ha,hp,hc⟩,ha'⟩,hb'⟩,hd⟩,hs⟩,he⟩ := h
  exact ⟨hv.1.1.2,hv.1.2,hl,hu,hb,ht,hf,ha,hp,hc,ha',hb',hd,hs,he⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem home (r : Row) (hr : r ∈ rows) : applies (s09Group (groupIndex r)) r = true := by
  have hu : rows.all (fun s => applies (s09Group (groupIndex s)) s) = true := by decide +kernel
  exact List.all_eq_true.mp hu r hr

theorem booked {D X A M Z K T : ℕ} (hk : 0 < K) (ht : 0 < T)
    (hb : fitsBudget D X A M Z K T = true) :
    val D + units X / 2 +
      1.001*0.743/0.738*val M*((Z:ℝ)/128)/((T:ℝ)*(1/K))*(1+val A) ≤ 0.997 := by
  rw [fitsBudget,decide_eq_true_eq] at hb
  have hc : (1000:ℝ)*(2*D*S+X)*(738*128*T) + 2*1001*743*M*Z*K*((S:ℝ)+A)
      ≤ 2*997*(S:ℝ)^2*(738*128*T) := by exact_mod_cast hb
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]

theorem small_square (hz : 9.875 ≤ (r.iz:ℝ)/128) (h : Fact r z) :
    (1 + val (r.plus z)) * (2/exp ((r.iz:ℝ)/128)) ≤ 0.00044 := by
  have hu : val (r.plus z) ≤ 3 := by
    rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    exact_mod_cast h.square
  have he : 18500 ≤ exp ((r.iz:ℝ)/128) := by
    have hl := log_bound (a:=79) (b:=8) (x:=18500) (by decide) (by decide) (by decide +kernel)
    norm_num at hl
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 18500)).mp (by linarith only [hl,hz])
  rw [←mul_div_assoc,div_le_iff₀ (exp_pos _)]
  linarith

end SignedReflection.Reciprocal.S09
end
end

/- Chen.Intervals.S09.S09Amount -/
section
noncomputable section
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows (B B_pos)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open SpectralChen.Lanes
open SignedReflection.Targets
open Finset Real
variable {r : Row} {z : OpeningGroup} {N : ℕ}

def ordinaryReading (r : Row) (z : OpeningGroup) :=
  result z false (depth z) (r.lower z)

theorem level (h : Fact r z) (i : ℕ) :
    (ordinaryReading r z (r.k z-i)).1 = val (lane (r.one z).u (r.k z-i)) :=
  congrArg Prod.fst (view_at _ _ ((Nat.sub_le _ i).trans_lt h.fits))

theorem amount (G : GRH) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (h : Fact r z)
    (ho : Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z (ordinaryReading r z)) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), starred N (exp (r.iz/128)) q)
      ≤ B .first N (exp (r.iz/128))*units (r.debit z) := by
  let s := activeBand N (exp (r.iz/128)) (exp (r.iy/128))
  let W := fun i => 1 + (ordinaryReading r z (r.k z-i)).1
  have hB : 0 ≤ B .first N (exp (r.iz/128)) := (B_pos hn _ _).le
  have hs : ∀ p ∈ s, Nat.Prime p ∧ exp ((r.lower z:ℝ)/z.K) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((r.upper z:ℝ)/z.K) := by
    intro p hp
    obtain ⟨hp,-⟩ := mem_filter.mp hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨-,hpr,hl⟩ := mem_filter.mp hp
    rw [Row.lower,Row.upper,hr.z_eq,hr.j_eq]
    exact ⟨hpr,hl,hu⟩
  have hW : ∀ i, 0 ≤ W i := by
    intro i
    exact add_nonneg zero_le_one (view_valid _ (limit_nonneg false) (r.one z) _).1
  have hm : Monotone W := by
    intro i j hij
    have ht := anti_spec (limit_nonneg false) h.anti (Nat.sub_le_sub_left hij (r.k z))
    exact add_le_add le_rfl ht.1
  have hL : 9.875 ≤ (r.lower z:ℝ)/z.K := by rw [Row.lower,hr.z_eq]; exact hr.zmin
  have hpay := marked_bound G hk hr.hk hL h.band s hs W hW hm
  have hsum : (∑ q ∈ s, starred N (exp (r.iz/128)) q) ≤
      B .first N (exp (r.iz/128)) * (∑ p ∈ s, W (shift z.K p) / ((p:ℝ)-1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [←mul_div_assoc]
    exact ho.marked q hq
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply hpay.trans
  unfold W
  simp_rw [level h]
  exact (charge_cost _ _ _ _ _ h.band.le).le

theorem ordinary_book (G : GRH) (he : Even N) (hn : 4 ≤ N)
    (hm : r ∈ rows) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (h : Fact r (s09Group (groupIndex r))) :
    let z := s09Group (groupIndex r)
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (r.minus z) - 0.0000001) ≤
        SpectralChen.Intervals.Rows.S .first N (exp (r.iz/128)) 1 ∧
    SpectralChen.Intervals.Rows.debit .first N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (r.debit z)/2 + 0.0006401) := by
  intro z b
  obtain ⟨hi,hr⟩ := row_entry hm
  have hh : Ordinary N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z (ordinaryReading r z) :=
    ordinary_result hm hn he G ha hb h.prime h.low h.late
  have hsum := amount G hn (group_dvd hi) hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (ordinaryReading r z (r.k z)).2 ≤ val (r.minus z) := by
    rw [Row.minus,fetch_lane,ordinaryReading,result,view_at _ _ h.fits]
    exact min_le_right _ _
  have hsq := small_square hr.zmin h
  have hl : 0 ≤ (ordinaryReading r z (r.k z-r.upper z)).1 :=
    (view_valid _ (limit_nonneg false) (r.one z) _).1
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · apply (hh.ordinary hl hsum).trans
    apply mul_le_mul_of_nonneg_left _ h₀
    rw [level h]
    rw [Row.plus,fetch_lane] at hsq
    linarith only [hsq]

end SignedReflection.Reciprocal.S09
end
end

/- SpectralChen.Transfer.GlobalResolventReflectRoot -/
section
noncomputable section
namespace SpectralChen.Resolvent
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos tripleWeight)
open Real

namespace ReflectInput
variable {c : Cell} {N : ℕ} {P : List ℕ} {C key : ℝ}
    (h : ReflectInput c N P C)
include h

theorem endpoint (hl : 4600 ≤ log N) (hz : c.Z = 0.089 * log N) :
    c.b * exp (0.19 * log N) ≤ 0.000001 * B .first N c.z := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hw := Cell.weak_survival N h.cutoff
  have hv := V_pos N c.z
  have h1 : 6000000 * log N ≤ exp (0.721 * log N) := by
    have h2 : (2:ℝ)^34 ≤ exp (0.72 * log N) := by
      have hh : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
      apply (pow_le_pow_left₀ (by norm_num) hh 34).trans
      rw [← exp_nat_mul,exp_le_exp]
      norm_num
      linarith only [hl]
    have h3 : 0.001 * log N ≤ exp (0.001 * log N) := by
      linarith only [add_one_le_exp (0.001 * log N)]
    rw [show 0.721 * log N = 0.001 * log N + 0.72 * log N by ring,exp_add]
    exact le_trans (by norm_num; linarith only [hl])
      (mul_le_mul h3 h2 (by norm_num) (exp_pos _).le)
  have ha : 6000000 * log N * exp (0.19*log N) * c.z ≤ N := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
      (show 0 ≤ c.z from (exp_pos _).le)).trans
    rw [Cell.z,hz,←exp_add,←exp_add,show 0.721 * log N + 0.19 * log N + 0.089 * log N =
      log N by ring,exp_log hn]
  rw [h.height,B]
  have he : 0 ≤ log N * exp (0.19*log N) :=
    mul_nonneg (log_natCast_nonneg _) (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right ha hv.le,
    mul_le_mul_of_nonneg_left hw he]

theorem main_bound (hest : (reflectedSample c N P key C).Estimates)
    (hclock : key / v (P ++ seven) ≤ 1.005 * (0.19 * log N))
    (hratio : 0.2814 * C * v (P ++ seven) ≤ 0.134 * V N c.z) :
    reflection c N (prefixMask N (P ++ seven)) ≤ 0.192448 * V N c.z := by
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) h.nodup
    (fun p hm => (h.primes p hm).2)).2.2
  have hk : 0 < key := hest.positive
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hL := h.large
  have hs : x 81 ≤ ((reflectedSample c N P key C).node P []).1 := by
    change x 81 ≤ (0.485*log N - (log (1:ℕ) + 0)) / (key/v (P++seven))
    rw [le_div_iff₀ (by positivity)]
    norm_num [x]
    linarith only [hL,hclock]
  have hp := hest.root (b:=false) (i:=81) (by decide) (by decide) hs
  have hpt : points false 81 = 434008401 := by decide +kernel
  rw [hpt] at hp
  have ha := h.reference_main (I:=P) (J:=[]) (A:=[]) (by simp) (by simp)
  have he : Sample.mixed N P [] = prefixMask N (P++seven) := by
    funext ω; simp [Sample.mixed,bits]
  rw [he,List.map_nil,List.prod_nil,mul_one] at ha
  let D := reflectedSample c N P key C
  have hf : D.factor [] = 1 / (C * 0.2814) := by
    change (↑(Nat.totient 1):ℝ) / (C * 0.2814) * 1 = _
    simp
  change D.E P [] / (1.005*v (P++seven)) ≤ (434008401:ℕ)/ (1000000000:ℝ) at hp
  simp only [Sample.E,SignedStep.measure,hf,SignedStep.packet,mul_one,LinearMap.sub_apply] at hp
  change 1 / (C*0.2814) * (reflection c N (prefixMask N (P ++ seven)) -
    reflectedRef c N P (prefixMask N (P ++ seven))) / (1.005*v (P++seven)) ≤ _ at hp
  norm_num at hp
  field_simp at hp
  linarith only [hp,ha,hratio,V_pos N c.z]

theorem triple_bound (hl : 4600 ≤ log N) (hz : c.Z = 0.089 * log N)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp (0.19*log N))
    (hest : (reflectedSample c N P key C).Estimates)
    (hclock : key / v (P ++ seven) ≤ 1.005 * (0.19 * log N))
    (hratio : 0.2814 * C * v (P ++ seven) ≤ 0.134 * V N c.z) :
    tripleWeight .first N c.z c.y ≤ 0.192449 * B .first N c.z := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [Sample.mixed,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u P []
  have ht : c.Target N (exp (0.19*log N)) F := by
    intro t hm ht _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact ht.not_ge (hpt ▸ hcover p hpr)
  have hmain := h.main_bound hest hclock hratio
  rw [reflection_eq,div_le_iff₀ (by have := h.positive; positivity)] at hmain
  apply (c.nonnegative_test (le_of_eq h.height.symm) (exp_pos _).le hpos ht).trans
  have hh := h.endpoint hl hz
  change c.L N F ≤ _ at hmain
  unfold B at hh ⊢
  linarith only [hh,hmain]

end ReflectInput
end SpectralChen.Resolvent

end
end

/- Chen.Tail.HalfReflected -/
section
noncomputable section
namespace SignedReflection.Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open High Real

variable {N : ℕ}

def referenceScale (N : ℕ) : ℝ :=
  1.001 * V N (halfZ N) / v (P (rad N) ++ seven)

theorem reflect_inputs (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) :
    ReflectInput (Cell.infinite (log N) hL) N (P (spanR N)) (referenceScale N) := by
  let c := Cell.infinite (log N) hL
  have hy : c.Z ≤ c.Y - c.h := by
    change 0.089 * log N ≤ log N / 3 - 1
    linarith only [hL]
  have hr : 15 ≤ spanR N := by linarith only [spanR_ge hL]
  have hs : 15 ≤ rad N := by linarith only [rad_ge hL]
  have hbig (p : ℕ) := (mem_P_seven (p:=p) hr)
  have hsmall (p : ℕ) := (mem_P_seven (p:=p) hs)
  have h₁ : 3 ≤ log N * v (P (spanR N) ++ seven) := by
    have hv := v_lower G hr
    rw [div_le_iff₀ (by linarith only [hr] : 0 < spanR N)] at hv
    unfold spanR at hv ⊢
    linarith only [hv]
  have h₂ : 1 ≤ referenceScale N := by
    have hv := v_pos (p_odd (r:=rad N))
    have hu : v (P (rad N) ++ seven) ≤ V N (halfZ N) := v_le_V hs N
    exact (one_le_div hv).mpr (by linarith only [hu,hv])
  refine ⟨by omega, by linarith only [hL],rfl,Cell.infinite_z _ hL,hy,P_seven_nodup _,
    ?_,?_,h₁,h₂,?_,?_⟩
  · intro p hp
    obtain ⟨hp',h₀,_⟩ := (hbig p).mp hp
    exact ⟨hp',h₀⟩
  · exact fun p hp => le_trans (by decide) (mem_P.mp hp).2.1
  · rw [mul_comm]
    exact Reciprocal.Main.infinite_main G hL
  · exact reflected_survival hL rfl (Cell.infinite_z _ hL) hy
      (P_seven_nodup _) (P_seven_nodup _) hbig hsmall

theorem product_estimates (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) :
    (productData N hL (referenceScale N)).Estimates := by
  have hr := spanR_ge hL
  have h := reflect_inputs G hn hL
  constructor
  · exact lt_trans (by norm_num) (P_base G hr)
  · exact p_odd
  · exact P_scale G hr
  · intro J I A hIJ ha hact _
    exact h.lattice hIJ ha hact
  · intro A ha _ hs
    exact product_spectrum G hn hL h.scale ha hs

theorem reflected_rows (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) :
    tripleWeight .first N (halfZ N) (halfY N) ≤ 0.192449 * B .first N (halfZ N) := by
  have h := reflect_inputs G hn hL
  have hr := spanR_ge hL
  have hs := product_estimates G hn hL
  refine h.triple_bound hL rfl ?_ hs (key_root hr p_odd).le ?_
  · exact fun p hp => ((mem_P_seven (by linarith only [hr] : 15 ≤ spanR N)).mp hp).2.2
  · have hv := v_pos (p_odd (r:=rad N))
    have hV := V_pos N (halfZ N)
    have hq : 1.001 * 0.2814 * v (P (spanR N) ++ seven) ≤
        0.134 * v (P (rad N) ++ seven) := v_ratio G hL
    change 0.2814 * (1.001 * V N (halfZ N) / v (P (rad N) ++ seven)) *
      v (P (spanR N) ++ seven) ≤ 0.134 * V N (halfZ N)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hv]
    linarith only [mul_le_mul_of_nonneg_right hq hV.le]

end SignedReflection.Packets.HalfLine
end
end

/- Chen.Tail.HalfLine -/
section
noncomputable section
namespace SignedReflection
namespace Packets.HalfLine
open SpectralChen.Intervals.Rows
open SignedReflection.Targets
open Quantitative High Real

variable {N : ℕ}

theorem bounds (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    High.BoundsAt N (halfZ N) (halfY N) 0.000616 (0.797727+0.192449) := by
  obtain ⟨hs,ho⟩ := prime_rows G hn hL he
  exact ⟨hs,by rw [add_mul]; exact add_le_add ho (reflected_rows G hn hL)⟩

theorem retained (G : GRH) (hn : 4 ≤ N) (hL : 4600 ≤ log N) (he : Even N) :
    0.009208 * B .first N (halfZ N) ≤ representationWeight .first N (halfZ N) := by
  obtain ⟨hs,hc⟩ := bounds G hn hL he
  have hu := comparison (N:=N) (w:=.first) (z:=halfZ N) (y:=halfY N) (cut_tail hn)
  simp only [correction,reduceCtorEq,ite_false,add_zero] at hu
  linarith only [hs,hc,hu]

theorem large_four (hL : 4600 ≤ log N) : 4 ≤ N := by
  have h := Early.above (N:=N) (by linarith only [hL] : 21 < log N)
  omega

theorem quantitative (G : GRH) (N : ℕ) (he : Even N) (hL : 4600 ≤ log N) :
    (N:ℝ) / (20 * (log N)^2) < Rstar N := by
  have hn := large_four hL
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [hL]
  have hv : 0.738 / (0.089 * log N) ≤ V N (halfZ N) :=
    Reciprocal.Product.V_lower G (by linarith only [hL]) N
  rw [div_le_iff₀ (by positivity)] at hv
  have hw := (retained G hn hL he).trans (weight_card N (halfZ N))
  rw [B] at hw
  apply (div_lt_iff₀ (by positivity : 0 < 20 * (log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv hn'.le,mul_le_mul_of_nonneg_right hw hl.le,hn']

theorem common_bound (G : GRH) (N : ℕ) (he : Even N) (hL : 4600 ≤ log N) :
    (N:ℝ) / (1000 * (log N)^2) < Rstar N :=
  (div_le_div_of_nonneg_left (by positivity)
    (by have : 0 < log N := by linarith only [hL]
        positivity : 0 < 20*(log N)^2)
    (by linarith only [sq_nonneg (log N)])).trans_lt (quantitative G N he hL)

end Packets.HalfLine

open Packets.Quantitative Targets

theorem solution_of_count {N : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : x < Rstar N) :
    solution N := by
  classical
  have hc : 0 < (representations N).card := by
    change 0 < Rstar N
    exact_mod_cast hx.trans_lt h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  obtain ⟨ht,ha,hb⟩ := Finset.mem_filter.mp hp
  have hn := (Finset.mem_range.mp ht).le
  refine ⟨p,ha,?_⟩
  rcases hb with hb | ⟨q,r,hq,hr,_,hm⟩
  · exact Or.inl ⟨N-p,hb,(Nat.add_sub_of_le hn).symm⟩
  · exact Or.inr ⟨q,r,hq,hr,by rw [← hm,Nat.add_sub_of_le hn]⟩

theorem chen_above_4600 (G : GRH) (N : ℕ) (he : Even N) (hL : 4600 ≤ Real.log N) :
    solution N :=
  solution_of_count (by positivity) (Packets.HalfLine.quantitative G N he hL)

end SignedReflection
end
end
