import Conjectures.Goldbach.ZwsAllSpectral.PartC10
import Conjectures.Goldbach.ZwsAllSpectral.PartB03b
import Conjectures.Goldbach.ZwsAllSpectral.PartB02
import Conjectures.Goldbach.ZwsAllSpectral.PartB03
import Conjectures.Goldbach.ZwsAllSpectral.PartB17
import Conjectures.Goldbach.ZwsAllSpectral.Reflect38
import Conjectures.Goldbach.ZwsAllSpectral.Reflect39
import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.PartB16

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Wide36Shape -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Real Finset ChenLoghat
structure Sheet where
  z : ℕ
  k : ℕ
  u : ℕ
  h : ℕ
  U : ℕ
  lo : ℕ
  hi : ℕ
  C : ℕ
  low : ℕ
  high : ℕ
  tab : ℕ
namespace Sheet
variable {x : Sheet} {i p m d : ℕ}
def a (x : Sheet) : ℕ := 4*x.z
def n (x : Sheet) : ℕ := x.hi-x.a-x.u-x.u+1
def L (x : Sheet) := lane32 x.low
def H (x : Sheet) := lane32 x.high
def due (x : Sheet) := lane32 x.tab
def Legal (x : Sheet) : Prop :=
  192 ≤ x.a ∧ x.k ≤ 1042 ∧ 96 ≤ x.u ∧ 0 < x.h ∧ x.hi ≤ 64*x.C
def base (i : ℕ) := lane32
  0x1930000018d00000187000001800000017a000001750000016f00000169000001640000015e00000159000001530000014e00000149000001440000013f0000013a00000135000001300000012b00000127000001220000011e0000011900000115000001100000010c000001080000010400000100000000fc000000f8000000f4000000f0000000ed000000e9000000e5000000e2000000de000000db000000d7000000d4000000d1000000ce000000ca000000c7000000c4000000c1000000be000000bb000000b8000000b5000000b3000000b0000000ad000000aa000000a8000000a5000000a2000000a00000009d0000009b000000990000009600000094000000920000008f0000008d0000008b00000089000000870000008500000082000000800000007e0000007c0000007b0000007900000077000000750000007300000071000000700000006e0000006c0000006a0000006900000067000000660000006400000062000000610000005f0000005e0000005c0000005b0000005a000000580000005700000055000000540000005300000051000000500000004f0000004e0000004c0000004b0000004a0000004900000048000000470000004600000045000000430000004200000041000000400000003f0000003e0000003d0000003c0000003b0000003b0000003a0000003900000038000000370000003600000035000000340000003400000033000000320000003100000030000000300000002f0000002e0000002d0000002d0000002c0000002b0000002b0000002a0000002900000029000000280000002700000027000000260000002600000025000000240000002400000023000000230000002200000022000000210000002100000020000000200000001f0000001f0000001e0000001e0000001d0000001d0000001c0000001c0000001b0000001b0000001b0000001a0000001a0000001900000019000000180000001800000018000000170000001700000017000000160000001600000016000000150000001500000015000000140000001400000014
  (min i 384-192)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem valid : ∀ j : Fin 193, let i := 192+j.val
    let n := base i
    2 ≤ n ∧ 2^n.log2 ≤ n ∧
      64*Small.hiLog n n.log2 ≤ i*SpectralChen.Intervals.Rows.Ordered.Grid.scale := by
  decide +kernel
lemma base_interval (hi : 192 ≤ i) : 2 ≤ base i ∧ (base i:ℝ) ≤ exp ((i:ℝ)/64) := by
  have hv := valid ⟨min i 384-192,by omega⟩
  dsimp only at hv
  rw [show 192+(min i 384-192)=min i 384 by omega,
      show base (min i 384) = base i by simp [base]] at hv
  exact ⟨hv.1,WindowWide.Space.interval_low hv.2.1
    (hv.2.2.trans (Nat.mul_le_mul_right _ (min_le_left _ _)))⟩
lemma ceiling (hd : 0<d) : m ≤ ((m+(d-1))/d)*d := by
  have ht := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((m+(d-1))/d))
  rw [Nat.succ_mul] at ht
  omega
def den (i : ℕ) := base i-1
def qrate (x : Sheet) (i : ℕ) :=
  if x.k ≤ i then 0 else if x.U≤base i then rawEx i
  else (rawEx i * (den i+1) + (den i-1))/den i
def rrate (x : Sheet) (i : ℕ) :=
  if x.u+i<1042 then (rawEx (x.u+i)*min x.h (i+1)+(x.h-1))/x.h
  else price (x.u+i)
def Q (x : Sheet) : Grid := ⟨fun i => x.qrate (x.a+i),x.k-x.a,0⟩
def R (x : Sheet) : Grid := ⟨x.rrate,1042-x.u,4300000⟩
end Sheet
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- Wide36Short -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
open Real Finset ChenLoghat
variable {x : Sheet} {N p i : ℕ}
def boost (x : Sheet) (p : ℕ) : ℝ :=
  if p ≤ x.U then ((p:ℝ)-1)/((p:ℝ)-2) else 1
def shorts (x : Sheet) (N : ℕ) : Source :=
  ⟨Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),x.a,fun p => (E:ℝ)*x.boost p/p,by
    intro p hp
    have hq := (mem_filter.mp (mem_filter.mp hp).1).2.1
    have hl : 2 ≤ (p:ℝ) := by exact_mod_cast hq.two_le
    refine div_nonneg (mul_nonneg E_pos.le ?_) (Nat.cast_nonneg _)
    unfold boost
    split
    · exact div_nonneg (by linarith) (by linarith)
    exact zero_le_one⟩
lemma short_spec (hp : p ∈ (x.shorts N).S) : p.Prime ∧ x.a ≤ bin p ∧ bin p < x.k := by
  obtain ⟨hn,hh,_⟩ := mem_filter.mp hp
  obtain ⟨_,hp,hz⟩ := mem_filter.mp hn
  have hl := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0<(p:ℝ))).mpr hz
  have hu := bin_log hp
  have ht : (x.a:ℝ) < (bin p:ℝ)+1 := by unfold a; push_cast; linarith only [hl,hu.2]
  have ht' : (bin p:ℝ) < x.k := by linarith only [hh,hu.1]
  exact ⟨hp,Nat.le_of_lt_succ (by exact_mod_cast ht),by exact_mod_cast ht'⟩
lemma above_q (x : Sheet) (N : ℕ) : Above (x.shorts N).S x.a :=
  fun _ hp => ⟨(short_spec hp).1,(short_spec hp).2.1⟩
lemma prime_above (hp : p.Prime) (hi : 192 ≤ bin p) : base (bin p) < p := by
  exact_mod_cast (base_interval hi).2.trans_lt (bin_exp hp).1
lemma frac_bound {a b : ℝ} (h : 0 < b) (h' : b+2 ≤ a) :
    (a-1)/(a-2)*b ≤ b+1 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<a-2)]
  nlinarith
lemma boost_le (hp : p.Prime) (hi : 192 ≤ bin p) :
    x.boost p ≤ ((den (bin p):ℝ)+1)/(den (bin p):ℝ) := by
  have h₁ := prime_above hp hi
  have h₂ := (base_interval hi).1
  have hd : (0:ℝ) < den (bin p) := by exact_mod_cast (by unfold den;omega : 0 < den (bin p))
  rw [boost,le_div_iff₀ hd]
  split
  · have hs : den (bin p) + 2 ≤ p := by unfold den;omega
    have hs' : (den (bin p):ℝ)+2 ≤ p := by exact_mod_cast hs
    exact frac_bound hd hs'
  rw [one_mul]
  exact le_add_of_nonneg_right zero_le_one
lemma weighted (hx : x.Legal) (hg : x.a+i < x.k) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ p ∈ group (x.shorts N).S x.a i, x.boost p ≤ w) :
    (x.shorts N).value i ≤ (rawEx (x.a+i):ℝ)*w := by
  obtain ⟨hx₁,hx₂,_⟩ := hx
  have hr := supply (by omega) (hg.trans_le hx₂)
    (group (x.shorts N).S x.a i) (fun _ hp => group_spec (above_q x N) hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_div_iff₀ E_pos).mp hr) hw)
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun p hp => ?_
  change (E:ℝ)*x.boost p/p ≤ _
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h p hp) E_pos.le)
    (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
theorem short_bound (hx : x.Legal) (N : ℕ) : (x.shorts N).Bound x.Q := by
  refine Source.bound_point ?_
  intro i
  change (x.shorts N).value i ≤ (x.qrate (x.a+i):ℝ)
  have h₀ := above_q x N
  have h₁ : 192 ≤ x.a+i := hx.1.trans (Nat.le_add_right _ _)
  by_cases hg : x.k ≤ x.a+i
  · have hn : group (x.shorts N).S x.a i = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      have hb := (group_spec h₀ hp).2
      have ht := (short_spec (mem_filter.mp hp).1).2.2
      omega
    rw [Source.value,show (x.shorts N).y = x.a from rfl,hn,sum_empty]
    positivity
  have ht := lt_of_not_ge hg
  rw [qrate,ite_eq_right hg]
  split
  · rename_i hU
    refine le_trans (weighted hx (N:=N) ht zero_le_one ?_) (by rw [mul_one])
    intro p hp
    obtain ⟨hp,hb⟩ := group_spec h₀ hp
    have hq := prime_above hp (by omega)
    rw [hb] at hq
    exact (show x.boost p = 1 by rw [boost,ite_eq_right (by omega : ¬ p ≤ x.U)]).le
  have hd : 0 < den (x.a+i) := by have := (base_interval h₁).1; unfold den; omega
  have hd' : (0:ℝ) < den (x.a+i) := by exact_mod_cast hd
  refine (weighted hx (N:=N) ht (w:=((den (x.a+i):ℝ)+1)/(den (x.a+i):ℝ))
    (by positivity) ?_).trans ?_
  · intro p hp
    obtain ⟨hp',hh⟩ := group_spec h₀ hp
    rw [←hh]
    exact boost_le hp' (by omega)
  rw [←mul_div_assoc,div_le_iff₀ hd']
  exact_mod_cast ceiling (m:=rawEx (x.a+i) * (den (x.a+i)+1)) hd
end SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
end
end

/- Wide36Long -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
open Real Finset ChenLoghat SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {x : Sheet} {c : Cell} {p i : ℕ}
structure Follows (x : Sheet) (c : Cell) : Prop where
  start : c.Y = ((x.u+x.h:ℕ):ℝ)/64
  width : c.h = (x.h:ℝ)/64
def longs (x : Sheet) (c : Cell) : Source :=
  ⟨c.long,x.u,fun p => (E:ℝ)*c.G (log p)/p,
    fun _ _ => div_nonneg (mul_nonneg E_pos.le (c.G_bounds _).1) (Nat.cast_nonneg _)⟩
lemma above_r (h : Follows x c) : Above c.long x.u := by
  intro p hp
  obtain ⟨_,hp,hl,_⟩ := mem_filter.mp hp
  rw [h.start,h.width] at hl
  push_cast at hl
  have ht : (x.u:ℝ) < (bin p:ℝ)+1 := by linarith only [hl,(bin_log hp).2]
  exact ⟨hp,Nat.le_of_lt_succ (by exact_mod_cast ht)⟩
lemma ramp_le (h : Follows x c) (hp : p.Prime) (hb : bin p = x.u+i) :
    c.G (log p) ≤ (min x.h (i+1):ℕ)/(x.h:ℝ) := by
  have hw : 0 < (x.h:ℝ) := by have := c.hpos; rw [h.width] at this; linarith
  rcases le_total x.h (i+1) with h₁|h₁
  · rw [min_eq_left h₁,div_self hw.ne']
    exact (c.G_bounds _).2
  rw [min_eq_right h₁]
  have he := (bin_log hp).2
  rw [hb] at he
  push_cast at he ⊢
  unfold Cell.G
  refine max_le (by positivity) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_))
  rw [h.start,h.width,div_le_div_iff₀ (by positivity) hw]
  push_cast
  apply le_of_sub_nonneg
  nlinarith only [mul_le_mul_of_nonneg_right he hw.le]
lemma long_low (hx : x.Legal) (h : Follows x c) (hi : i < 1042-x.u) :
    (x.longs c).value i ≤ (x.rrate i:ℝ) := by
  obtain ⟨_,_,hx,hh,_⟩ := hx
  have ht : x.u+i<1042 := by omega
  have hs := above_r h
  have hu := supply (by omega) ht (group c.long x.u i) (fun _ hp => group_spec hs hp)
  have hl : rawEx (x.u+i)*min x.h (i+1) ≤ x.rrate i*x.h := by
    rw [rrate,ite_eq_left ht]
    exact ceiling hh
  have hl' := (Nat.cast_le (α:=ℝ)).mpr hl
  push_cast at hl'
  change ∑ p ∈ group c.long x.u i, (E:ℝ)*c.G (log p)/p ≤ _
  calc
    _ ≤ (∑ p ∈ group c.long x.u i, 1/(p:ℝ))*E*((min x.h (i+1):ℕ)/(x.h:ℝ)) := by
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hb⟩ := group_spec hs hp
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ramp_le h hp hb) E_pos.le) (Nat.cast_nonneg _)).trans
        (le_of_eq (by ring))
    _ ≤ rawEx (x.u+i)*((min x.h (i+1):ℕ)/(x.h:ℝ)) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ E_pos).mp hu) (by positivity)
    _ ≤ _ := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      simpa only [Nat.cast_min,Nat.cast_add,Nat.cast_one] using hl'
lemma long_le (i : ℕ) : (x.longs c).value i ≤ mass c.long x.u i := by
  rw [mass,sum_mul]
  refine sum_le_sum fun p _ => ?_
  change (E:ℝ)*c.G (log p)/p ≤ _
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right E_pos.le (c.G_bounds _).2) (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
theorem long_bound (g : GRH) (hx : x.Legal) (h : Follows x c) : (x.longs c).Bound x.R := by
  refine Source.bound_split (fun _ hi => long_low hx h hi) ?_
  intro a b ha hab
  change 1042-x.u ≤ a at ha
  refine (sum_le_sum fun i _ => long_le i).trans
    ((range_bound35 g (above_r h) (by omega) hab).trans ?_)
  change _ ≤ (∑ i ∈ Ico a b, (x.rrate i:ℝ)) + (↑(4300000:ℕ):ℝ)
  rw [Nat.cast_ofNat]
  refine le_of_eq (congrArg (· + (4300000:ℝ)) (sum_congr rfl fun i hi => ?_))
  have := (mem_Ico.mp hi).1
  rw [rrate,ite_eq_right (by omega : ¬ x.u+i < 1042)]
end SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
end
end

/- Wide36Billing -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
variable {x : Sheet} {k d : ℕ}
def qF (x : Sheet) := x.Q.fast x.n
def rF (x : Sheet) := x.R.fast x.n
def top (f g : ℕ → ℕ) (i : ℕ) := max (f i) (g i)
def rr (x : Sheet) := top (x.rF (x.rF x.L)) (x.rF (x.rF x.H))
def rq (x : Sheet) := top (x.rF (x.qF x.L)) (x.rF (x.qF x.H))
def quote (x : Sheet) (k : ℕ) := x.qF x.rr k + 3*x.rF x.rq k
def Suitable (x : Sheet) :=
  x.Q.Ready x.n x.L ∧ x.Q.Ready x.n x.H ∧ x.R.Ready x.n x.L ∧ x.R.Ready x.n x.H ∧
  x.R.Ready x.n (x.qF x.L) ∧ x.R.Ready x.n (x.qF x.H) ∧
  x.R.Ready x.n (x.rF x.L) ∧ x.R.Ready x.n (x.rF x.H) ∧
  x.Q.Ready x.n x.rr ∧ x.R.Ready x.n x.rq
theorem quote_eq (h : x.Suitable) (hk : k<x.n) :
    budget x.Q x.R x.L x.H k = x.quote k := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := h
  have xl : Align x.n x.L x.L := Align.same _ _
  have xu : Align x.n x.H x.H := Align.same _ _
  have hq : Align x.n
      (x.Q.run (fun t => max (x.R.run (x.R.run x.L) t) (x.R.run (x.R.run x.H) t)))
      (x.qF x.rr) :=
    ((((xl.run c).run g).sup ((xu.run d).run h)).run i)
  have hr : Align x.n
      (x.R.run (fun t => max (x.R.run (x.Q.run x.L) t) (x.R.run (x.Q.run x.H) t)))
      (x.rF x.rq) :=
    ((((xl.run a).run e).sup ((xu.run b).run f)).run j)
  exact congrArg₂ Nat.add (hq k hk) (congrArg (3 * ·) (hr k hk))
def Prices (x : Sheet) := ∀ i : Fin (x.hi-x.lo+1),
    3*(x.lo+i.val)*x.quote (x.lo+i.val-x.a-x.u-x.u)*1000000 ≤ 8*64*E^4*x.due i.val
structure Certified (x : Sheet) : Prop where
  legal : x.Legal
  fees : x.Suitable
  pays : x.Prices
theorem Certified.pay (h : x.Certified) (hd : x.lo ≤ d) (hd' : d ≤ x.hi) :
    3*d*budget x.Q x.R x.L x.H (d-x.a-x.u-x.u)*1000000 ≤ 8*64*E^4*x.due (d-x.lo) := by
  have hp := h.pays ⟨d-x.lo,by omega⟩
  simp only [show x.lo+(d-x.lo)=d by omega] at hp
  rw [quote_eq h.fees (by unfold n;omega)]
  exact hp
end SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
end
end

/- Wide36APLine -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.Box
open Real Finset Second.Frames
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (prec prec_pos lower lower_le)
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
variable {N p i : ℕ} {z : ℝ} {w : Plan}
def A (t : Line) (i : ℕ) : ℕ :=
  let m := lower i 64
  (t.base*m+(m-prec-1))/(m-prec)
def D (t : Line) (i : ℕ) : ℕ :=
  let d := 64 * negLower (i+1) 64
  (prec*(t.slope*(i+1)+t.cost*64)+(d-1))/d
def GoodAt (t : Line) (i : ℕ) : Prop :=
  10000000000 ≤ t.base ∧ prec < lower i 64 ∧ 0 < negLower (i+1) 64
lemma frac {a b x y p : ℝ} (hx : 0 < x) (hy : y ≤ x*p) (hxy : x < y)
    (hb : 0 ≤ b) (h : a*y ≤ b*(y-x)) : a*p ≤ b*(p-1) := by
  have ha : a ≤ b := le_of_mul_le_mul_right
    (h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hx.le) hb)) (hx.trans hxy)
  apply le_of_mul_le_mul_left _ hx
  linarith only [h,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha)]
lemma slope {a b d x y p m l : ℝ} (_hx : 0 < x) (hy : p*y ≤ x)
    (hy₀ : 0 < y) (ha : 0 ≤ a) (hm : 0 ≤ m) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hl : l ≤ m/64) (h : x*(a*m+b*64) ≤ d*(64*y)) :
    p*(a*l+b) ≤ d := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 64*y)
  have he : p*(a*l+b) ≤ p*(a*(m/64)+b) := by gcongr
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 64*y)).trans ?_
  linarith only [h,mul_le_mul_of_nonneg_right hy (show 0 ≤ a*m+b*64 by positivity)]
lemma bounds {t : Line} (h : GoodAt t i) (hp : p.Prime) (hi : bin p = i) :
    (t.base:ℝ)*p ≤ A t i*((p:ℝ)-1) ∧
    (p:ℝ)*(t.slope*log p+t.cost) ≤ D t i := by
  obtain ⟨hl,hu⟩ := bin_exp hp
  rw [hi] at hl hu
  constructor
  · have he := (lower_le i (by decide : 0 < 64)).trans
      (mul_le_mul_of_nonneg_left hl.le prec_pos.le)
    have hb : t.base*lower i 64 ≤ A t i*(lower i 64-prec) :=
      Sheet.ceiling (Nat.sub_pos_of_lt h.2.1)
    have hc := (Nat.cast_le (α:=ℝ)).mpr hb
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.2.1.le] at hc
    exact frac prec_pos he (Nat.cast_lt.mpr h.2.1) (Nat.cast_nonneg _) hc
  have he : (p:ℝ)*negLower (i+1) 64 ≤ prec := by
    refine (mul_le_mul hu (negLower_le (i+1) (by decide : 0 < 64)) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    push_cast
    rw [neg_div,exp_neg]
    have := exp_pos (((i:ℝ)+1)/64)
    field_simp
    exact le_rfl
  have hd : prec*(t.slope*(i+1)+t.cost*64) ≤ D t i*(64*negLower (i+1) 64) :=
    Sheet.ceiling (Nat.mul_pos (by decide) h.2.2)
  have hc := (Nat.cast_le (α:=ℝ)).mpr hd
  have hr := (bin_log hp).2
  rw [hi] at hr
  push_cast at hc
  exact slope prec_pos he (Nat.cast_pos.mpr h.2.2) (Nat.cast_nonneg _)
    (by positivity : (0:ℝ) ≤ (i:ℝ)+1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by linarith only [hr]) hc
end ChenLoghat.Wide.Allowance.Box
end
end

/- Wide36Entry -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
open Real Finset ChenLoghat ChenLoghat.WindowWide SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Targets
variable {x : Sheet} {N d v : ℕ}
set_option maxHeartbeats 960000 in
lemma tri_eq (N : ℕ) (c : Cell) (μ : ℕ → ℝ)
    (hμ : ∀ q ∈ Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),
      μ q = if q ≤ x.U then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    4*(E:ℝ)^4/N * (∑ q ∈ Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),
      μ q * Blend.flow1 c q (fun m => WindowWide.kernel c.b ((m:ℝ)/N))) =
    tri (x.shorts N) (x.longs c) (x.longs c) (Beam.lhs c.b N) := by
  simp only [tri,shorts,longs,Blend.flow1,mul_sum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (short_spec (x:=x) (N:=N) hp).1.pos
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (mem_filter.mp hq).2.1.pos
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1.pos
  rw [show μ p = x.boost p from hμ p hp]
  unfold Beam.lhs
  push_cast
  field_simp
theorem Certified.primary (h : x.Certified) (hv : Checked x.C x.low x.high v)
    (g : GRH) (hN : 0 < N) (c : Cell) (hc : Follows x c)
    (hd : x.lo ≤ d) (hd' : d ≤ x.hi) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),
      μ q = if q ≤ x.U then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N ((x.z:ℝ)/16) ((x.k:ℝ)/64),
      μ q * Blend.flow1 c q (fun m => WindowWide.kernel c.b ((m:ℝ)/N))) ≤
      (x.due (d-x.lo):ℝ)/1000000 := by
  have hbc : c.b ≤ (x.C:ℝ) := by
    have h' := hd'.trans h.legal.2.2.2.2
    have h₁ : (d:ℝ) ≤ 64*x.C := by exact_mod_cast h'
    linarith
  refine normalized E_pos c.bpos.le hb ?_ (h.pay hd hd')
  rw [tri_eq (x:=x) N c μ hμ]
  exact hv.total hN c.bpos hbc (short_bound h.legal N) (long_bound g h.legal hc)
    (above_q x N) (above_r hc) h.fees.1.1 h.fees.2.1.1 hi hl
end SignedReflection.Reciprocal.Micro.Joint.Beam.Sheet
end
end

/- Wide36Point -/
section
noncomputable section
namespace ChenLoghat.WindowWide.Space.Arc
open Real Finset SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam
lemma transfer {x q t d v : ℝ} (hx : 0 < x) (hq : 0 < q) (ht : 0 < t)
    (he : x^2=q/t) (hd : d ≤ t) (hv : 4*(D:ℝ)^2*(x-x^2) ≤ v) :
    4*(D:ℝ)^2*(√(d/q)-1) ≤ 1/q*(v*t) := by
  have hs : √(d/q) ≤ 1/x := by
    rw [sqrt_le_left (by positivity),div_pow,one_pow,he,one_div,inv_div]
    exact div_le_div_of_nonneg_right hd hq.le
  have he' : x^2*t=q := (eq_div_iff ht.ne').mp he
  calc
    _ ≤ 4*(D:ℝ)^2*(1/x-1) := by gcongr
    _ = 1/q*((4*(D:ℝ)^2*(x-x^2))*t) := by rw [←he'];field_simp
    _ ≤ _ := by gcongr
lemma point {k p i : ℕ} (hp : p.Prime) (hb : bin p=i) (hi : i < k) :
    4*(D:ℝ)^2*(√((⌊exp ((k:ℝ)/64)⌋₊:ℝ)/p)-1) ≤
    1/(p:ℝ)*((rate (k-i):ℝ)*exp ((k:ℝ)/64)) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  let x := exp ((log p-(k:ℝ)/64)/2)
  have he : x^2 = (p:ℝ)/exp ((k:ℝ)/64) := by
    unfold x
    rw [sq,←exp_add,add_halves,exp_sub,exp_log h]
  refine transfer (exp_pos _) h (exp_pos _) he (Nat.floor_le (exp_pos _).le) (price ?_ ?_)
  · rw [Nat.cast_sub hi.le]
    exact exp_le_exp.mpr (by rw [←hb];linarith only [(bin_log hp).1])
  rw [Nat.cast_sub (by omega : 1 ≤ k-i),Nat.cast_sub hi.le,Nat.cast_one]
  exact exp_le_exp.mpr (by rw [←hb];linarith only [(bin_log hp).2])
lemma slice {k i : ℕ} (hl : 96 ≤ i) (hi : i < k) (hk : k ≤ 1042)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ bin p=i) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (rawEx i:ℝ)/E ∧
    4*(D:ℝ)^2*(∑ p ∈ s, (√((⌊exp ((k:ℝ)/64)⌋₊:ℝ)/p)-1)) ≤
      (rawEx i * rate (k-i):ℕ)/(E:ℝ)*exp ((k:ℝ)/64) := by
  have hq := supply hl (hi.trans_le hk) s hs
  refine ⟨hq,?_⟩
  rw [mul_sum]
  refine (sum_le_sum (fun p hp => point (hs p hp).1 (hs p hp).2 hi)).trans ?_
  rw [←sum_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans (le_of_eq (by ring))
end ChenLoghat.WindowWide.Space.Arc
end
end

/- Wide36Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet36a : Sheet :=
  ⟨53,632,738,44,41,2241,2267,36,lo36,hi36,
    0x36fe800036d8900036b29000368c90003666800036406000361a300035f4000035cdc00035a7700035811000355ab00035344000350dc00034e7400034c0b000349a100034736000344cb0003425f00033ff200033d8400033b16000338a700033637000333c700033155⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified36a : sheet36a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet36b : Sheet :=
  ⟨53,632,752,42,43,2268,2304,36,lo36,hi36,
    0x37c7000037a21000377d1000375800003732f000370dd00036e8a00036c36000369e20003678e00036538000362e20003608b00035e3300035bdb0003598200035729000354ce000352730003501800034dbb00034b5e00034900000346a200034442000341e200033f8200033d2000033abe0003385c000335f8000333940003312f00032eca00032c63000329fc00032794⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified36b : sheet36b.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- Wide36APPrime -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.Box
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
variable {N p i j H Y : ℕ} {z : ℝ} {w : Plan} {c : Cell}
lemma envelope {a b A D p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (ha : a*p ≤ A*(p-1))
    (hb : p*b ≤ D) :
    a/10000000000/(p-1)+r*(b/10000000000) ≤ 1/p*(A/10000000000+r*(D/10000000000)) := by
  rw [mul_add,mul_left_comm (1/p) r]
  apply add_le_add
  · rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by linarith only [hp]) (by linarith only [hp])]
    linarith only [ha]
  refine mul_le_mul_of_nonneg_left ?_ hr
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by linarith only [hp])]
  linarith only [hb]
set_option maxHeartbeats 1200000 in
lemma marked (h : GoodAt (w.menu j) i) (F : Good w z) (hn : 4 ≤ N) (hl : 21 ≤ log N)
    (hz₁ : 11 ≤ z) (hz : z ≤ exp (log N/8)) (hp : p ∈ outer N z)
    (hu : log p ≤ log N/2) (hi : bin p=i) :
    markDue N z p ≤ 1/(p:ℝ)*bill N z (A (w.menu j) i) (D (w.menu j) i) := by
  obtain ⟨_,hp,hp'⟩ := mem_filter.mp hp
  have hp₁ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp₂ : 11 ≤ p := by exact_mod_cast (hz₁.trans hp'.le)
  let t := w.menu j
  have hm : markDue N z p ≤ B .first N z * ((t.base:ℝ)/10000000000/((p:ℝ)-1)+
      rho N * (((t.slope:ℝ)*log p+t.cost)/10000000000)) := by
    unfold markDue
    by_cases hd : p ∣ N
    · rw [ite_eq_left hd,inactive_sieve hp hd,zero_add]
      apply mul_le_mul_of_nonneg_left _ (B_pos hn _ _).le
      refine le_add_of_le_of_nonneg (div_le_div_of_nonneg_right ?_ (by linarith only [hp₁])) ?_
      · rw [le_div_iff₀ (by norm_num),one_mul]
        exact_mod_cast h.1
      have hp₀ := log_nonneg hp₁.le
      unfold rho
      positivity
    rw [ite_eq_right hd,mul_zero,add_zero]
    have hf := F.pays j hl hz hp hp₂ hp' hu (Or.inl rfl)
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one] at hf
    exact hf
  obtain ⟨ha,hb⟩ := bounds h hp hi
  rw [bill,mul_left_comm]
  exact hm.trans (mul_le_mul_of_nonneg_left (envelope hp₁ (by unfold rho;positivity) ha hb)
    (B_pos hn _ _).le)
lemma ramp_price (hy : c.Y = (Y:ℝ)/64) (hh : c.h = (H:ℝ)/64)
    (hp : p.Prime) (hi : bin p=i) (hi' : i<Y) :
    (H:ℝ)*(1-Blend.ramp c p) ≤ (min H (Y-i):ℕ) := by
  have h₀ : 0 < (H:ℝ) := by have := c.hpos;rw [hh] at this;linarith
  rw [Nat.cast_min,Nat.cast_sub hi'.le]
  have hr := (bin_log hp).1
  rw [hi] at hr
  have ht : (i:ℝ) ≤ Y := by exact_mod_cast hi'.le
  rw [Blend.ramp,hy,hh]
  apply le_min
  · exact mul_le_of_le_one_right h₀.le (sub_le_self _ (le_max_left _ _))
  have hb : ((i:ℝ)-Y+H)/H ≤ max (0:ℝ) (min 1 ((log p-Y/64+H/64)/(H/64))) := by
    refine le_trans (le_min ?_ ?_) (le_max_right _ _)
    · rw [div_le_iff₀ h₀]
      linarith only [ht]
    have he : (log p-Y/64+H/64)/(H/64)=(64*log p-Y+H)/H := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [hr]) h₀.le
  rw [div_le_iff₀ h₀] at hb
  linarith only [hb]
end ChenLoghat.Wide.Allowance.Box
end
end

/- Wide36APSlice -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.Box
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam (rawEx supply)
variable {N p i j H Y : ℕ} {z : ℝ} {w : Plan} {c : Cell} {s : Finset ℕ}
def debit (N : ℕ) (z : ℝ) (c : Cell) (p : ℕ) := (1-Blend.ramp c p)*markDue N z p
lemma due_nonneg (hn : 4≤N) (hp : p.Prime) : 0 ≤ markDue N z p := by
  refine add_nonneg (hS_nonneg _ _ _) (mul_nonneg (B_pos hn _ _).le ?_)
  split
  · exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  exact le_rfl
lemma upper_log (hp : p.Prime) (he : bin p=i) (hi : i<Y)
    (hy : c.Y = (Y:ℝ)/64) : log p ≤ c.Y := by
  have hh := (bin_log hp).2
  rw [he] at hh
  have hh' : (i:ℝ)+1 ≤ Y := by exact_mod_cast hi
  rw [hy]
  linarith only [hh,hh']
set_option maxHeartbeats 1600000 in
lemma slice (F : Good w z) (hn : 4 ≤ N) (hl : 21 ≤ log N)
    (hz₁ : 11 ≤ z) (hz : z ≤ exp (log N/8)) (hy : c.Y = (Y:ℝ)/64)
    (hh : c.h = (H:ℝ)/64) (hu : c.Y ≤ log N/2) (hY : Y ≤ 1042)
    (hi : 96 ≤ i) (hi' : i < Y) (h : GoodAt (w.menu j) i)
    (hs : ∀ p ∈ s, p ∈ outer N z ∧ bin p=i) :
    (H:ℝ)*E*(∑ p ∈ s, debit N z c p) ≤
      bill N z (rawEx i*min H (Y-i)*A (w.menu j) i) (rawEx i*min H (Y-i)*D (w.menu j) i) := by
  let t := w.menu j
  let k := min H (Y-i)
  have hb := (B_pos hn .first z).le
  have hr : 0 ≤ rho N := by unfold rho;positivity
  have he := E_pos
  have hq : 0 ≤ bill N z (A t i) (D t i) := by unfold bill;positivity
  have hsup := supply hi (hi'.trans_le hY) s (fun p hp =>
      ⟨(mem_filter.mp (hs p hp).1).2.1,(hs p hp).2⟩)
  have hbound : (H:ℝ)*(∑ p ∈ s, debit N z c p) ≤
      ((rawEx i:ℝ)/E)*(k*bill N z (A t i) (D t i)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hsup (by positivity))
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,hp'⟩ := hs p hp
    have hpr := (mem_filter.mp hp).2.1
    have ht := marked h F hn hl hz₁ hz hp ((upper_log hpr hp' hi' hy).trans hu) hp'
    rw [debit,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ramp_price hy hh hpr hp' hi') (due_nonneg hn hpr)).trans
      ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k)).trans (le_of_eq (by dsimp [t];ring)))
  rw [mul_comm (H:ℝ),mul_assoc]
  apply (mul_le_mul_of_nonneg_left hbound he.le).trans
  rw [←mul_assoc,mul_div_cancel₀ _ he.ne']
  simp only [bill,k,t,Nat.cast_mul]
  exact le_of_eq (by ring)
end ChenLoghat.Wide.Allowance.Box
end
end

/- LoghatWingBand -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {c : Cell} {i j p t : ℕ}
def charge (x : Beam.Sheet) (j i : ℕ) :=
  (lane (Seq.boxes29 (x.u+i)) j * min x.h (i+1) + (x.h - 1)) / x.h
class Panel (len : outParam ℕ) where
  x : Beam.Sheet
  floorK : 152 ≤ x.k
  floorU : 152 ≤ x.u
  hpos : 0 < x.h
  ceilU : x.u + len ≤ 1042
  ceilK : x.hi ≤ 2*x.u + 1042
  reach : x.hi ≤ x.k + 2*x.u + len + 17
  fit : len + 18 ≤ 256
  budget : vec 1 (fun j => vec 1 (charge x j) len) 105 ≤ 20000000000
variable {span : ℕ} [a : Panel span]
structure Profile (c : Cell) : Prop extends a.x.Follows c where
  upper : c.b ≤ (a.x.C:ℝ)
def frac (i : ℕ) := min a.x.h (i+1)
def rate (j i : ℕ) := charge a.x j i
def mask (t i : ℕ) := ∑ j ∈ range 105, if pass t j then rate j i else 0
def strip (j : ℕ) := vec R (rate j) span
def shifted (t : ℕ) := vec 1 (fun j => if pass t j then strip j else 0) 105
def bank := vec 1 (fun j => vec 1 (rate j) span) 105
theorem bank_ok : bank ≤ 20000000000 := a.budget
theorem funds (hj : j < 105) : vec 1 (rate j) span ≤ 20000000000 :=
  (sum_cap (fun k => vec 1 (rate k) span) hj).trans bank_ok
theorem shifted_spec (t : ℕ) :
    shifted t = vec R (mask t) span ∧ vec 1 (mask t) span ≤ 20000000000 := by
  constructor
  · rw [shifted,vec_one,vec_sum]
    simp only [mask,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases ht : pass t j
    · simp only [ht,ite_true,strip,vec_sum]
    · simp [ht]
  · refine le_trans ?_ bank_ok
    rw [bank,vec_one,vec_one]
    simp only [mask,vec_one]
    rw [sum_comm]
    exact sum_le_sum fun j _ => sum_le_sum fun i _ => by split <;> simp
variable (h : Profile c)
include h
theorem profile_long (hp : p ∈ c.long) : p.Prime ∧ a.x.u ≤ bin p := by
  exact Beam.Sheet.above_r h.toFollows p hp
theorem ramp_le (hp : p.Prime) (hb : bin p = a.x.u + i) :
    c.G (log p) ≤ (frac i : ℝ)/(a.x.h:ℝ) :=
  Beam.Sheet.ramp_le h.toFollows hp hb
set_option maxHeartbeats 1800000 in
theorem band (hi : i < span) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ cls p = j ∧ bin p = a.x.u+i) :
    (∑ p ∈ s, c.G (log p)/(p:ℝ)) ≤ (rate j i:ℝ)/E := by
  have := a.floorU
  have := a.ceilU
  have hw := a.hpos
  have hb := Seq.boxes29_band (i:=a.x.u+i) (by omega) (by omega) j s (by
    intro p hp
    obtain ⟨hp,hj,he⟩ := hs p hp
    rw [←he]
    exact ⟨hp,hj,bin_exp hp⟩)
  have hr : lane (Seq.boxes29 (a.x.u+i)) j * frac i ≤ rate j i * a.x.h := by
    exact Beam.Sheet.ceiling hw
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  push_cast at hr'
  calc
    _ ≤ ∑ p ∈ s, ((frac i:ℝ)/a.x.h) * (1/(p:ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      rw [←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (ramp_le h (hs p hp).1 (hs p hp).2.2) (Nat.cast_nonneg _)
    _ ≤ ((frac i:ℝ)/a.x.h) * ((lane (Seq.boxes29 (a.x.u+i)) j:ℝ)/10000000000) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by
      have he := E_pos
      rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) he]
      norm_num [E]
      linarith only [hr']
set_option maxHeartbeats 2200000 in
theorem masked_bound (hi : i < span) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ pass t (cls p) ∧ bin p = a.x.u+i) :
    (∑ p ∈ s, c.G (log p)/(p:ℝ)) ≤ (mask t i:ℝ)/E := by
  rw [mask,Nat.cast_sum,sum_div,←sum_fiberwise_of_maps_to (t:=range 105)
    (g:=cls) (fun p _ => mem_range.mpr (Nat.mod_lt p (by decide : 0 < 105)))]
  refine sum_le_sum fun j _ => ?_
  split
  · refine band h hi j _ ?_
    intro p hp
    obtain ⟨hp,hj⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1,hj,(hs p hp).2.2⟩
  · rename_i hn
    have he : s.filter (fun p => cls p = j) = ∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨hp,rfl⟩
      exact hn (hs p hp).2.1
    simp [he]
end SignedReflection.Reciprocal.Micro.Joint.Stretch
end
end

/- LoghatWingSieve -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {span : ℕ} [a : Panel span]
variable {c : Cell} {k t w i j : ℕ}
def packet (w t : ℕ) := shifted t * vec R (lane32 w) 128
theorem packet_limit (t : ℕ) (w : ℕ) :
    Cmp.Limited 256 limit (packet w t) := by
  have hs := shifted_spec t
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  intro i _
  unfold packet
  rw [hs.1]
  change atN R _ _ ≤ _
  rw [vec_prod (by decide : 0 < R) _ _ _ _ _ (hc.trans_lt (by decide : limit < R))]
  apply le_trans _ hc
  rw [vec_one,vec_one,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
theorem packet_eq (t : ℕ) (hz : lane32 w 0 = 0) (k : ℕ) :
    Cmp.lane (packet w t) k =
      ∑ i ∈ range span, mask t i * W w (k-i) := by
  have hs := shifted_spec t
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  rw [packet,hs.1,conv_lane _ _ _ _ _ hz (hc.trans_lt (by decide : limit < R))]
  rfl
theorem packet_zero (t : ℕ) (hz : lane32 w 0 = 0) :
    Cmp.lane (packet w t) 0 = 0 := by
  rw [packet_eq t hz]
  simp [W,cutoff,hz]
set_option maxHeartbeats 2100000 in
theorem initial (h : Profile c) (hz : lane32 w 0 = 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a.x.u ≤ bin p ∧ bin p < (a.x.u+span) ∧ pass t (cls p)) :
    (∑ p ∈ s, c.G (log p)/(p:ℝ) * (W w (k-(bin p-a.x.u)):ℝ)) * E ≤
      Cmp.lane (packet w t) k := by
  rw [packet_eq t hz,Nat.cast_sum,←sum_fiberwise_of_maps_to
    (t:=range span) (g:=fun p => bin p-a.x.u)
    (fun p h => mem_range.mpr (by have := hs p h; omega)),sum_mul]
  refine sum_le_sum fun i hi => ?_
  let U := group s a.x.u i
  have hu' (p : ℕ) (hp : p ∈ U) : p.Prime ∧ pass t (cls p) ∧ bin p = a.x.u+i := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hy,_,hp'⟩ := hs p hp
    exact ⟨hp,hp',by omega⟩
  have hb : (∑ p ∈ U, c.G (log p)/(p:ℝ)) * E ≤ (mask t i:ℝ) :=
    (le_div_iff₀ E_pos).mp (masked_bound h (mem_range.mp hi) U hu')
  rw [Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [mul_right_comm (∑ p ∈ U, c.G (log p)/(p:ℝ))]
  simp only [sum_mul]
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp hp).2]
def planned (w t : ℕ) := Cmp.trim 256 (Cmp.peak 256 (packet w t) 3)
theorem planned_limit (w t : ℕ) : Cmp.Limited 256 small (planned w t) :=
  Cmp.trim_le (Cmp.peak_bound (packet_limit t w) (by decide) 3) (by decide)
theorem planned_zero (hz : lane32 w 0 = 0) (t : ℕ) :
    Cmp.lane (planned w t) 0 = 0 := by
  have hm := packet_limit t w
  have hs := (Cmp.peak_bound hm (by decide) 3).small (by decide)
  rw [planned,Cmp.trim_eq hs (by decide : 0 < 256),
    Cmp.peak_zero hm (by decide) (by decide : 0 < 256) (packet_zero t hz)]
  decide
theorem planned_spec (hz : lane32 w 0 = 0) (t : ℕ) (hk : k < 256) (hj : i ≤ 3) :
    Cmp.lane (packet w t) (k-i) ≤ Cmp.lane (planned w t) k * Cmp.unit := by
  by_cases hj' : i ≤ k
  · have hw := packet_limit t w
    have hs := (Cmp.peak_bound hw (by decide) 3).small (by decide)
    exact (Cmp.peak_lower hw (by decide) hk hj hj').trans (Cmp.trim_lo hs hk)
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ i),packet_zero t hz]
  exact Nat.zero_le _
variable {n H : ℕ}
def jointAtom (w t j : ℕ) := strip j * Cmp.clip 256 (planned w (turn t j))
theorem term_eq (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < 256) (t : ℕ) :
    Cmp.lane (jointAtom w t j) k =
      ∑ i ∈ range span, rate j i * Cmp.lane (planned w (turn t j)) (k-i) := by
  let x := planned w (turn t j)
  have hx : Cmp.Limited 256 small x := planned_limit w (turn t j)
  have ha : vec 1 (Cmp.lane x) 256 ≤ 256 * small := by
    rw [vec_one]
    exact (sum_le_sum (s:=range 256) (fun i hi => hx i (mem_range.mp hi))).trans
      (by simp)
  have hb := Nat.mul_le_mul (funds hj) ha
  rw [jointAtom,strip,Ext.clipped,conv_lane _ _ _ _ _ (planned_zero hz (turn t j))
    (hb.trans_lt ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right small (by decide : 256 ≤ 1024))).trans_lt
      (by decide : 20000000000 * (1024 * small) < R)))]
  exact sum_congr rfl fun i _ => by rw [cutoff,ite_eq_left (by omega)]
theorem atom_bound (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < 256) (t : ℕ) :
    Cmp.lane (jointAtom w t j) k ≤ singleCap := by
  rw [term_eq hj hz hk]
  refine le_trans ?_ (Nat.mul_le_mul_right small (funds hj))
  rw [vec_one,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (planned_limit w (turn t j) _ (by omega))
def joint (w t : ℕ) := vec 1 (jointAtom w t) 105
theorem joint_eq
    (hz : lane32 w 0 = 0) (hk : k < 256) (t : ℕ) :
    Cmp.lane (joint w t) k =
      ∑ j ∈ range 105, ∑ i ∈ range span,
        rate j i * Cmp.lane (planned w (turn t j)) (k-i) := by
  rw [joint,(Ext.lane_sum (fun _ hj _ hi => atom_bound hj hz hi t) le_rfl hk).1]
  exact sum_congr rfl fun _ hj => term_eq (mem_range.mp hj) hz hk t
theorem joint_cap
    (hz : lane32 w 0 = 0) (hk : k < 256) (t : ℕ) :
    Cmp.lane (joint w t) k * 15 < Cmp.guard :=
  (Nat.mul_le_mul_right 15 (Ext.lane_sum
    (f:=jointAtom w t) (fun _ hj _ hi => atom_bound hj hz hi t) le_rfl hk).2).trans_lt
    (by decide)
structure Sieve (w n H : ℕ) : Prop where
  len : n ≤ 256
  zero : lane32 w 0 = 0
  cap : vec 1 (atN R H) n * 48 < Cmp.guard
  bound : ∀ t : Fin 105, Cmp.below n (joint w t.val * 15) (H * score t.val) = true
theorem Sieve.spec (h : Sieve w n H) (ht : t < 105) (hk : k < n) :
    Cmp.lane (joint w t) k * 15 ≤ atN R H k * score t := by
  have hp : ∀ i < n, Cmp.lane (joint w t) i * 15 < Cmp.guard :=
    fun _ hi => joint_cap h.zero (hi.trans_le h.len) t
  have hs : ∀ i < n, Cmp.lane H i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R H) hi) (score_range t).2).trans_lt h.cap
  have hx : Cmp.Small n (joint w t * 15) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hp i hi).trans Cmp.guard_lt)]
    exact hp _ hu
  have hy : Cmp.Small n (H * score t) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hs i hi).trans Cmp.guard_lt)]
    exact hs _ hu
  have he := Cmp.below_spec hx hy (h.bound ⟨t,ht⟩) hk
  rw [Cmp.lane_mul hk (fun i hi => (hp i hi).trans Cmp.guard_lt),
    Cmp.lane_mul hk (fun i hi => (hs i hi).trans Cmp.guard_lt)] at he
  exact he
theorem Sieve.outer (hc' : Profile c) (h : Sieve w n H) (ht : t < 105) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ a.x.u ≤ bin r ∧ bin r < (a.x.u+span)) :
    (∑ r ∈ s, c.G (log r)/(r:ℝ) * (Cmp.lane (planned w (turn t (cls r))) (k-(bin r-a.x.u)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k) := by
  have he := h.spec ht hk
  have hc : (Cmp.lane (joint w t) k:ℝ) * 15 ≤ (atN R H k:ℝ) * score t := by
    exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (Cmp.lane (joint w t) k:ℝ) ≤ (score t:ℝ)/15 * atN R H k by linarith only [hc])
    (by positivity : (0:ℝ) ≤ 1/(E:ℝ)))
  rw [joint_eq h.zero (hk.trans_le h.len),Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls)
      (fun r _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 105)))]
  refine sum_le_sum fun j hj => ?_
  let A := s.filter fun r => cls r = j
  have hA (r : ℕ) (hr : r ∈ A) := hs r (mem_filter.mp hr).1
  have hm : ∀ r ∈ A, bin r-a.x.u ∈ range span :=
    fun r hr => mem_range.mpr (by have := hA r hr; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range span) (g:=fun r => bin r-a.x.u) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-a.x.u=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=a.x.u+i := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact ⟨(hA r hr).1,(mem_filter.mp hr).2,by have := hA r hr; omega⟩
  have hb : ∑ r ∈ U, c.G (log r)/(r:ℝ) ≤ (rate j i:ℝ)/E := by
    exact band hc' (mem_range.mp hi) j U hu
  rw [Nat.cast_mul,←mul_assoc,one_div,inv_mul_eq_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [(hu r hr).2.1,(mem_filter.mp hr).2]
theorem Sieve.inner (hc : Profile c) (h : Sieve w n H) (hk : k < 256) (hj : j ≤ 3)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a.x.u ≤ bin p ∧ bin p < (a.x.u+span) ∧ pass t (cls p)) :
    (∑ p ∈ s, c.G (log p)/(p:ℝ) * (W w (k-j-(bin p-a.x.u)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned w t) k := by
  have he := planned_spec h.zero t hk hj
  have hv := initial (k:=k-j) hc h.zero s hs
  have hm := hv.trans (Nat.cast_le.mpr he)
  rw [Nat.cast_mul,mul_comm _ (Cmp.unit:ℝ)] at hm
  rw [div_mul_eq_mul_div,le_div_iff₀ E_pos]
  exact hm
end SignedReflection.Reciprocal.Micro.Joint.Stretch
end
end

/- LoghatWingPair -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {span : ℕ} [a : Panel span]
variable {d w v H N q r s : ℕ} {c : Cell}
def chosen (c : Cell) := c.long.filter fun p => bin p < (a.x.u+span)
structure Control (c : Cell) (d w v H : ℕ) : Prop where
  support : d ≤ a.x.hi
  ramp : Profile c
  sieve : Sieve w (span+18) H
  checked : Fine.Verified a.x.C w v
variable (h : Control c d w v H)
include h
theorem Control.selected (hr : r ∈ chosen c) : r.Prime ∧ a.x.u ≤ bin r ∧ bin r < (a.x.u+span) := by
  obtain ⟨hr,hb⟩ := mem_filter.mp hr
  exact ⟨(profile_long h.ramp hr).1,(profile_long h.ramp hr).2,hb⟩
set_option maxHeartbeats 5000000 in
theorem Control.pair (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1)
    (hq : q.Prime) (hz : a.x.k ≤ bin q) (hr : r ∈ chosen c) :
    (∑ s ∈ chosen c, c.G (log s) * (Sharp.kernel a.x.C (arg N q r s) * test N (q*r*s))) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (planned w (turn (turn N q) (cls r)))
          (d-bin q-2*a.x.u-(bin r-a.x.u))) := by
  obtain ⟨hr,hy,-⟩ := h.selected hr
  have := a.floorK
  have := a.floorU
  have ht := (turn_spec N q r hq (prime_seven hq (by omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := Seq.Long.fine_shift (u:=1) hh (by norm_num; exact hsl) hq hr
  let k := d-bin q-2*a.x.u-(bin r-a.x.u)
  let t := turn N (q*r)
  let A := (chosen c).filter (fun s => pass N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.x.u ≤ bin s ∧ bin s < (a.x.u+span) ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.selected hs
    exact ⟨hp,hb,hb',ht s hs'⟩
  have hk : k < 256 := by have := h.support; have := a.reach; have := a.fit; unfold k; omega
  have hm₁ (e : ℕ) (he : e ≤ 3) :
      (∑ s ∈ A, c.G (log s)/(s:ℝ) * (W w (k-e-(bin s-a.x.u)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned w t) k :=
    Sieve.inner h.ramp h.sieve hk he A ha
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : (∑ s ∈ A, c.G (log s)/(s:ℝ) * ((1-θ)*(W w (k-e-(bin s-a.x.u)):ℝ) +
      θ*(W w (k-(e+1)-(bin s-a.x.u)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned w t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s : ℕ, c.G (log s) * (Sharp.kernel a.x.C (arg N q r s) * test N (q*r*s)) =
      if pass N (q*r*s) then c.G (log s) * Sharp.kernel a.x.C (arg N q r s) else 0 := by
    intro s
    simp only [test,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity) hb₀
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.x.u) by unfold k; omega,
    show k-e-(bin s-a.x.u)-1 = k-(e+1)-(bin s-a.x.u) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hh (c.G_bounds (log s)).1]
set_option maxHeartbeats 2600000 in
theorem Control.short (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1)
    (hp : q.Prime) (hz : a.x.k ≤ bin q) :
    (∑ r ∈ chosen c, ∑ s ∈ chosen c,
      c.G (log r) * c.G (log s) * (Sharp.kernel a.x.C (arg N q r s) * test N (q*r*s))) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-a.x.k-2*a.x.u-(bin q-a.x.k))) := by
  have he : d-a.x.k-2*a.x.u-(bin q-a.x.k) = d-bin q-2*a.x.u := by omega
  have hk : d-bin q-2*a.x.u < (span+18) := by have := h.support; have := a.reach; have := a.fit; omega
  have hm := Sieve.outer h.ramp h.sieve (turn_lt N q) hk (chosen c)
    (fun _ hr => h.selected hr)
  have := a.floorK
  rw [turn_score N hp (prime_seven hp (by omega))] at hm
  rw [he]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) by positivity)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    have h₁ := mul_le_mul_of_nonneg_left (h.pair hh hsl hp hz hr) (c.G_bounds (log r)).1
    refine le_trans (le_of_eq ?_) (h₁.trans_eq (by ring))
    rw [mul_sum]
    exact sum_congr rfl fun s _ => mul_assoc _ _ _
  have hE := E_pos
  have := hp.pos
  field_simp
end SignedReflection.Reciprocal.Micro.Joint.Stretch
end
end

/- LoghatWingSums -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch
variable {span : ℕ} [a : Panel span]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def cached (w t : ℕ) :=
  vec 1 (fun j => strip j * Cmp.clip 256
    (Multi.remember 105 (planned w) (turn t j))) 105
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma cached_eq (w t : ℕ) : cached w t = joint w t := by
  unfold cached joint jointAtom
  simp only [Multi.remember_eq _ _ _ (turn_lt _ _)]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def covers (w H t : ℕ) := Cmp.below (span+18) (cached w t * 15) (H * score t)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem combine {w H : ℕ} (hz : lane32 w 0 = 0) (hc : vec 1 (atN R H) (span+18) * 48 < Cmp.guard)
    (auditA : ∀ t : Fin 35, covers w H t.val = true)
    (auditB : ∀ t : Fin 35, covers w H (t.val+35) = true)
    (auditC : ∀ t : Fin 35, covers w H (t.val+70) = true) :
    Sieve w (span+18) H := by
  refine ⟨a.fit,hz,hc,?_⟩
  intro t
  rw [←cached_eq]
  by_cases h : t.val < 35
  · exact auditA ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := auditB ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := auditC ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Stretch
end
end

/- LoghatWingNet -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {span : ℕ} [a : Panel span]
variable {d w v H N q r s : ℕ} {c : Cell}
set_option maxHeartbeats 1800000 in
lemma vanish (hh : Within N d) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hd : d ≤ bin q + bin r + bin s + 18) : Sharp.kernel a.x.C (arg N q r s) = 0 := by
  by_contra hk
  have := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : 0 < arg N q r s := by unfold arg; positivity
  have hlog : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hy := ChenLoghat.shape_support (show ChenLoghat.shape (1-arg N q r s) ≠ 0 from
    fun h => hk (by simp [Sharp.kernel,h]))
  have h₃ := log_le_log hx (show arg N q r s ≤ 1-1/4 by linarith)
  have h₄ := Cell.log_four (show (0:ℝ)≤1/4 by norm_num) (by norm_num)
  unfold Cell.correction at h₄
  have h₅ : (d:ℝ) ≤ bin q + (bin r:ℝ) + bin s + 18 := by
    exact_mod_cast hd
  linarith only [h₃,h₄,h₅,hlog,hh.high,(bin_log hq).1,(bin_log hr).1,(bin_log hs).1]
def total (z n H : ℕ) := vec 1 (fun i => Beam.rawEx (z+i) * atN R H (n-1-i)) (n-1)
lemma mass_ext {y i : ℕ} {S : Finset ℕ} (hlo : 96 ≤ y) (hi : y+i < 1042) (hs : Above S y) :
    mass S y i ≤ (Beam.rawEx (y+i):ℝ) := by
  rw [mass,←le_div_iff₀ E_pos]
  exact Beam.supply (by omega) hi _ fun _ hp => group_spec hs hp
variable (h : Control c d w v H)
include h
set_option maxHeartbeats 2800000 in
theorem Control.restrict (hh : Within N d) {S : Finset ℕ} (hs : Above S a.x.k) :
    (∑ q ∈ S, ∑ r ∈ c.long, ∑ s ∈ c.long,
      c.G (log r) * c.G (log s) * (Sharp.kernel a.x.C (arg N q r s) * test N (q*r*s))) =
    ∑ q ∈ S.filter (fun q => bin q < d-2*a.x.u), ∑ r ∈ chosen c, ∑ s ∈ chosen c,
      c.G (log r) * c.G (log s) * (Sharp.kernel a.x.C (arg N q r s) * test N (q*r*s)) := by
  have hd := h.support
  have hreach := a.reach
  have he (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ c.long) (s : ℕ) (hs' : s ∈ c.long)
      (he' : ¬bin q < d-2*a.x.u ∨ ¬bin r < (a.x.u+span) ∨ ¬bin s < (a.x.u+span)) :
      Sharp.kernel a.x.C (arg N q r s) = 0 := by
    obtain ⟨hp,hq'⟩ := hs q hq
    obtain ⟨hr,hr'⟩ := profile_long h.ramp hr
    obtain ⟨hs,hs''⟩ := profile_long h.ramp hs'
    exact vanish hh hp hr hs (by omega)
  simp only [chosen,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases hq' : bin q < d-2*a.x.u
  · rw [ite_eq_left hq']
    refine sum_congr rfl fun r hr => ?_
    by_cases hr' : bin r < (a.x.u+span)
    · rw [ite_eq_left hr']
      refine sum_congr rfl fun s hs' => ?_
      by_cases ht : bin s < (a.x.u+span)
      · rw [ite_eq_left ht]
      rw [ite_eq_right ht,he q hq r hr s hs' (Or.inr (Or.inr ht)),zero_mul,mul_zero]
    rw [ite_eq_right hr']
    exact sum_eq_zero fun s hs' => by rw [he q hq r hr s hs' (Or.inr (Or.inl hr')),zero_mul,mul_zero]
  rw [ite_eq_right hq']
  exact sum_eq_zero fun r hr => sum_eq_zero fun s hs' => by
    rw [he q hq r hr s hs' (Or.inl hq'),zero_mul,mul_zero]
set_option maxHeartbeats 2500000 in
theorem Control.net (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1)
    {S : Finset ℕ} (hs : Above S a.x.k) :
    (∑ q ∈ S, ∑ r ∈ c.long, ∑ s ∈ c.long,
      c.G (log r) * c.G (log s) * (Sharp.kernel a.x.C (arg N q r s) * test N (q*r*s))) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * total a.x.k (d-a.x.k-2*a.x.u+1) H := by
  have hhi := h.support
  have hlow := a.floorK
  have htop := a.ceilK
  let T := S.filter (fun q => bin q < d-2*a.x.u)
  have hs' : Above T a.x.k := fun q hq => hs q (mem_filter.mp hq).1
  have ht : ∀ q ∈ T, bin q-a.x.k < d-a.x.k-2*a.x.u+1-1 := by
    intro q hq
    have := (hs' q hq).2
    have := (mem_filter.mp hq).2
    omega
  have ham := mass_fiber hs' ht 1 (fun i => (atN R H (d-a.x.k-2*a.x.u-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [h.restrict hh hs]
  refine le_trans (sum_le_sum fun q hq => h.short hh hsl (hs' q hq).1 (hs' q hq).2) ?_
  rw [←mul_sum,ham,total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_ext (by omega) (by have := mem_range.mp hi; omega) hs') (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Stretch
end
end

/- LoghatWingBridge -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)
open ChenLoghat.Blend
variable {c : Cell} {d m N : ℕ} {Z u : ℝ}
variable {span : ℕ} [a : Panel span] {H w v : ℕ}
def billed (H d m : ℕ) :=
  6 * a.x.C * 8192 * Cmp.unit * total a.x.k (d-a.x.k-2*a.x.u+1) H * 1000000000 ≤
    4 * 1785 * E^4 * m
lemma bill_read (hb : billed H d m) :
    (a.x.C:ℝ)/4*((Cmp.unit:ℝ)/E^4)*total a.x.k (d-a.x.k-2*a.x.u+1) H ≤
      ((m:ℝ)/1000000000) * ((1785:ℝ)/8192) / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hp
  have he := E_pos
  field_simp
  linarith only [hp]
lemma short_above (N : ℕ) (Z u : ℝ) : Above (wing N Z (a.x.k/64) u) a.x.k := by
  intro q hq
  obtain ⟨hq,hb⟩ := mem_filter.mp hq
  have hp : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2.1
  refine ⟨hp,?_⟩
  have ht : (a.x.k:ℝ) < (bin q:ℝ) + 1 := by linarith only [hb,(bin_log hp).2]
  exact Nat.le_of_lt_succ (by exact_mod_cast ht)
lemma envelope (h : Profile c) (x : ℝ) (hx : 0 ≤ x) :
    ChenLoghat.WindowWide.kernel c.b x ≤ Sharp.kernel a.x.C x := by
  unfold ChenLoghat.WindowWide.kernel Sharp.kernel
  apply mul_le_mul_of_nonneg_left _ (ChenLoghat.shape_nonneg _)
  exact sub_le_sub_left (div_le_div_of_nonneg_left
    (by unfold Cell.correction; positivity) c.bpos h.upper) _
set_option maxHeartbeats 4000000 in
theorem pay (h : Control c d w v H)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N+1) (hz : Z ≤ 53/16)
    (hb : billed H d m) :
    moment c N (wing N Z (a.x.k/64) u) (test N) ≤
      ((m:ℝ)/1000000000) * B .first N (exp Z) := by
  have h₀ := h.net hh hsl (short_above N Z u)
  have h₁ := mul_le_mul_of_nonneg_left (bill_read hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left (Wing.product_lower N hz)
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000000)*(N:ℝ)/6)
  rw [moment_eq]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ a.x.C/4)).trans ?_)
  · have hF (x : ℕ) : 0 ≤ test N x := by unfold test; split <;> norm_num
    refine mul_le_mul (div_le_div_of_nonneg_right h.ramp.upper (by norm_num)) ?_ ?_ (by positivity)
    · unfold flow flow1
      refine sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (envelope h.ramp _ (by positivity)) (hF _))
        (mul_nonneg (c.G_bounds _).1 (c.G_bounds _).1)
    unfold flow flow1
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    exact mul_nonneg (mul_nonneg (c.G_bounds _).1 (c.G_bounds _).1)
      (mul_nonneg (ChenLoghat.WindowWide.kernel_nonneg c.bmin.le _) (hF _))
  change _ ≤ (m:ℝ)/1000000000 * ((N:ℝ)*V N (exp Z)/6)
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Stretch
end
end

/- Wide36APCollect -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance.Box
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam (rawEx)
variable {N p i L H Y a d code : ℕ} {z : ℝ} {w : Plan} {c : Cell} {s T : Finset ℕ}
def pick (w : Plan) (code j : ℕ) : Line := w.menu (code / 2^(8*j) % 256)
def load (L Y H j : ℕ) := rawEx (L+j)*min H (Y-(L+j))
def acc (f : Line → ℕ → ℕ) (w : Plan) (L Y H code : ℕ) :=
  vec 1 (fun j => load L Y H j * f (pick w code j) (L+j)) (Y-L)
lemma tally {a d : ℕ → ℕ} {n : ℕ} :
    ∑ j ∈ range n, bill N z (a j) (d j) =
      bill N z (vec 1 a n) (vec 1 d n) := by
  simp only [bill,vec_one,Nat.cast_sum,mul_sum,sum_div,mul_add,sum_add_distrib]
lemma round_down {a' d' : ℕ} (hn : 4≤N) (ha : a' ≤ H*E*a) (hd : d' ≤ H*E*d) :
    bill N z a' d' ≤ (H:ℝ)*E*bill N z a d := by
  refine le_trans (b:=bill N z (H*E*a) (H*E*d)) ?_ ?_
  · unfold bill
    apply mul_le_mul_of_nonneg_left _ (B_pos hn _ _).le
    have hm : 0 ≤ rho N := by unfold rho;positivity
    gcongr
  simp only [bill,Nat.cast_mul]
  exact le_of_eq (by ring)
lemma zero_price (hp : p.Prime) (hy : c.Y = (Y:ℝ)/64) (hu : Y ≤ bin p) :
    debit N z c p = 0 := by
  have hu' : (Y:ℝ) ≤ bin p := by exact_mod_cast hu
  have hl : c.Y ≤ log p := by rw [hy];linarith only [hu',(bin_log hp).1]
  have h₀ : 1 ≤ (log p-c.Y+c.h)/c.h :=
    (le_div_iff₀ c.hpos).mpr (by linarith only [hl])
  rw [debit,Blend.ramp,min_eq_left h₀,max_eq_right zero_le_one,sub_self,zero_mul]
lemma inactive (hn : 4 ≤ N) (hs : s ⊆ outer N z)
    (hT : T ⊆ s) (ht : ∀ p ∈ T, log p ≤ c.Y-c.h) :
    (∑ p ∈ s, (1-Blend.ramp c p)*hS N z p) + B .first N z * inactiveMark N T ≤
      ∑ p ∈ s, debit N z c p := by
  simp only [debit,markDue,mul_add,sum_add_distrib,inactiveMark,mul_sum]
  apply add_le_add le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hT ?_)
  · apply sum_le_sum
    intro p hp
    have he : Blend.ramp c p = 0 := by
      by_contra ht'
      exact not_lt.mpr (ht p hp) (Blend.ramp_live ht')
    rw [he,sub_zero,one_mul]
  intro p hp _
  have hh : 1 < (p:ℝ) := by exact_mod_cast (mem_filter.mp (hs hp)).2.1.one_lt
  refine mul_nonneg (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)))
    (mul_nonneg (B_pos hn _ _).le ?_)
  exact ite_nonneg (div_nonneg zero_le_one (sub_pos.mpr hh).le) le_rfl
end ChenLoghat.Wide.Allowance.Box
end
end

/- LoghatWingFor36b -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch.For36b
open Rates36
open Real ChenLoghat.Blend SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
local instance panel : Panel 151 :=
  ⟨Beam.sheet36b, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def roof : ℕ := 0x170ea15403d5840000000016d1ca1d2d8449200000001694cd5981049e900000001657ae1331079540000000161a684f941aeb8000000015dcfa1414afa2a0000000159f66b0851c10a00000001561ac6b13fd03d00000001523c9a9c2d8f55000000014e5c0b6d127714000000014a791d9ab62554000000014693bf50dd65e20000000142ac050b2348d8000000013ec1f53604a1ae000000013ad568ecb2bc500000000136e6a9b54655810000000132f599c4375439000000012f023e430febf2000000012b0ca0ac77dc48000000012714e47a81afa100000001231afa5dd27678000000011f1eefa4d2a53b000000011b20d34ca8fc31000000011720a56736d7c000000001131e7e478a5391000000010f1a469d00b7d7000000010b141a6758198d00000001070bd5ff3836a7000000010301b95a66ef0400000000fef5e0f566b19000000000fae85313ec59aa00000000f6d922cab7b81200000000f2c877d1c95d7300000000eeb63d856c3dc300000000eaa298751dd57e00000000e68da0d512a35800000000e2776abb57267800000000de6033a06b706900000000da480d094566d700000000d62f2fa46ec8e900000000d215dd19aed4f600000000cdfc43ce9475e800000000c9e279089f730600000000c5c897ac21b8ce00000000c1af1214ff36e800000000bd9628554afa0f00000000b97deb876645dc00000000b566d35ad27eed00000000b1512be9dcca0e00000000ad3d28ab4b401900000000a92b2c182989ee00000000a51b9e423014e700000000a10edc505da61e000000009d054776676db90000000098ff243edbbd990000000094fd0773a244860000000090ff6dc733edb7000000008d06bb2fa62a2f0000000089137a452da9a50000000085261b7a5c84dd00000000813f34becd2d43000000007d5f45d80550ba000000007986f68e9ed7b90000000075b6e151605fda0000000071ef74eeffe3b1000000006e314d9a6e04d3000000006a7d06fef77e0a0000000066d38fcc212941000000006335403394fb4e000000005fa297a11cf04f000000005c1c1be4587a990000000058a262a84aa95300000000553620baefe5410000000051d7db34012478000000004e881716afab92000000004b475a33353e5d00000000481629653e8a430000000044f51370a414d80000000041e48c1e71eff1000000003ee4fdd8669a3a000000003bf6d45fa81dfa00000000391a887c24a04a0000000036506db11e18fb00000000339905a1b1c86b0000000030f48141066f20000000002e6340963a35b3000000002be592538fdb6200000000297baa00c7ec36000000002725be42c86b300000000024e3f24f8e141f0000000022b67434238ca300000000209d47fd99768f000000001e9874b0bcb2ad000000001ca7fc31d01a62000000001acbcfcf2cbf4f000000001903db04c6e8c900000000174ffeade90b3e0000000015b005e75a34e2000000001423c4d2f1bacc0000000012aaf8c643d5940000000011454af680c71a000000000ff2607d7a9aec000000000eb1d8da741c38000000000d833fee657b49000000000c6626f5ec8b6f000000000b5a0fa028a00a000000000a5e72fd350a9e000000000972c3718f36200000000008967150b165440000000007c8eab4adaaf3000000000709948fc19b75000000000657e0b84f7e060000000005b342fb6861ea00000000051b2522fb122200000000048eea85e0ee3500000000040e04e08a4140000000000397dd14c296ce00000000032be4b57e04910000000002c98dbc8aa6c100000000027054795dacb000000000021fa9489cd5cc0000000001d70a281686f8000000000195f0d42e6c8700000000015bd8c0b424650000000001283e8542d49d0000000000faa614c414200000000000d2965ebf25e00000000000af9842dcab43000000000091385d38f57a0000000000770743b8b0520000000000609c57e7f6a200000000004d9597b7b34b00000000003d93571bf6aa0000000000303d2702002f0000000000253ecbb379f100000000001c4ba708b2550000000000151ca8f6fdd200000000000f6f76e3bced00000000000b0635d1a90c000000000007aa64089fcf0000000000052a48048cbb0000000000035a2aad6baa00000000000213896fe2e8000000000001372b010c76000000000000a9c669be7e00000000000054aa9b30bf00000000000025534289c20000000000000ddbf44c4000000000000003d6e489ce0000000000000098b817030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def toll (i : ℕ) := lane32 0x7b7e24007902e600768dbf00741eb60071b5d2006f5319006cf691006aa04200685032006606670063c2e9006185bd005f4eeb005d1e7a005af46f0058d0d20056b3a900549cfb00528cce00508329004e8011004c838e004a8da600489e5f0046b5bf0044d3cc0042f88c00412406003f5641003d8f40003bcf0c003a15a80038631c0036b76b0035129c003374b30031ddb6 i
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem paid : ∀ i : Fin 37, billed roof (2268+i.val) (toll i.val) := by
  unfold billed
  decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers Rates36.fee roof t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers Rates36.fee roof (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers Rates36.fee roof (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem accepted : Sieve Rates36.fee (151+18) roof :=
  combine (by decide +kernel) (by decide +kernel) auditA auditB auditC
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem high_cell {c : Cell} {Z v : ℝ} {d N : ℕ} (hn : 28 ≤ N) (hlo : 64*log N ≤ d)
    (hhi : (d:ℝ) ≤ 64*log N+1) (hd₀ : 2268 ≤ d) (hd : d ≤ 2304) (hz : Z ≤ 53/16)
    (hy : c.Y = 794/64) (ht : c.h = 42/64) (hb : c.b ≤ 36) :
    moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
      ((toll (d-2268):ℝ)/1000000000) * B .first N (exp Z) := by
  have hpf : Profile c := by
    constructor
    · constructor
      · change c.Y = ((752+42:ℕ):ℝ)/64
        norm_num [hy]
      · change c.h = ((42:ℕ):ℝ)/64
        norm_num [ht]
    change c.b ≤ ((36:ℕ):ℝ)
    simpa using hb
  have hm := paid ⟨d-2268, by omega⟩
  dsimp only at hm
  rw [Nat.add_sub_of_le hd₀] at hm
  have gg : Control c d Rates36.fee Rates36.coeff roof := ⟨hd,hpf,accepted,Rates36.verified⟩
  exact pay gg ⟨by linarith,hlo,by omega⟩ hhi hz hm
end SignedReflection.Reciprocal.Micro.Joint.Stretch.For36b
end
end

/- LoghatWingFor36a -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch.For36a
open Rates36
open Real ChenLoghat.Blend SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
local instance panel : Panel 142 :=
  ⟨Beam.sheet36a, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def roof : ℕ := 0x15140eec1360c9a000000014d3a718f63d3c9000000014931ac0bd60c750000000145267e43b4d0a9000000014118eb77aaea29000000013d091fe3a0f76f0000000138f6e188a7ede10000000134e246b07493f00000000130cb74eea1045e000000012cb25f8b395ef9000000012896fd76f307f1000000012479752a2b4991000000012059a604638871000000011c37ab828b3f14000000011813989ae9bddb0000000113ed802f092746000000010fc5641a50ec51000000010b9b2f6be5dc7900000001076f20a993621300000001034158c0c8660f00000000ff11e8ccfc9af400000000fae0ec2cfa0ca400000000f6ae6b6c59447700000000f27aaa92fd1acd00000000ee45bcb41c7ace00000000ea0fc889455cba00000000e5d8f651e47df100000000e1a15d376f6a7200000000dd69255e8ec21a00000000d9308450a3c5b200000000d4f7f005900a1500000000d0bf6cdbadd7e900000000cc87177515c45d00000000c84f0bd5145d8e00000000c417a5d7a4a3e000000000bfe1454e5c2d3800000000bbac2c886da9d000000000b7789edf30feca00000000b346f4522239e000000000af17a7585db44a00000000aaeb17cf46e9c900000000a6c19f0cb8a2da00000000a29b9e9a9aa0a6000000009e796ccedc68a0000000009a5b9654d77023000000009642a89352a3da00000000922f51605c3291000000008e21ec6d4521b0000000008a1af5136efe8800000000861afa44840ce50000000082228e552f978a000000007e3258137c7890000000007a4ad6c372691d00000000766c92776398420000000072981dcd708a7a000000006ece527d33e28c000000006b0f6d19d9705f00000000675bf3328d929b0000000063b4900831bc2d000000006019cd997c82f2000000005c8c3c3c6bc03a00000000590c596c0a316000000000559aee75fb648d0000000052386b84487f33000000004ee511650bfeaf000000004ba1701c91b74100000000486dd9d239111400000000454b06d1e87bf20000000042394e60ec1003000000003f38ee64f8f840000000003c4a4d4123d8ac00000000396dcd1795caf30000000036a3e4590273960000000033ece836ede48100000000314937e072a310000000002eb8ffbf60a792000000002c3c875d76df770000000029d3f64573838500000000277f7bf5740a0500000000253f3181cf72c100000000231330c380082a0000000020fb8626f2063b000000001ef82ee35309ec000000001d0927ab4f4411000000001b2e64eb9e5fb3000000001967b6ef425fbb0000000017b50a4a64246c00000000161615ec8bac2c00000000148ab61dab93c80000000013127ee386eead0000000011ad0c52e81095000000001059faab831a7c000000000f18f7d738a5dc000000000de997572ffb15000000000ccb4f56350b9d000000000bbda50ecb71a5000000000ac0247ee6d48d0000000009d2522dc792a60000000008f3869e07454a0000000008233d2cfac13b000000000760df4f63acd30000000006abdababe7817000000000603a8b5487698000000000567cf612639470000000004d7b6e9ebc534000000000452c96177a95d0000000003d88a99aa5508000000000368679b6b0afe000000000301e42a97ba150000000002a47b67c437a100000000024fb2d7bc3eec0000000002030630cd99240000000001bdfaf32e5602000000000180178b980204000000000148e351441def000000000117da9b029e0d0000000000ec8f15dba8090000000000c689c61275560000000000a55812687a440000000000888e6fc1928e00000000006fc439a28fac00000000005a950fbb7838000000000048a52f50d3d300000000003995a0cdbfb800000000002d0e87892bfe000000000022bff48167c300000000001a5f4a588510000000000013a854098fe800000000000e5b8ceb263400000000000a3f63522f3b0000000000071f114f3f6b000000000004cc253631f70000000000031d0f106452000000000001ee7de78ed10000000000012223eb7ed90000000000009eac4d5d7c0000000000004f2a7cc9b200000000000022e646fa380000000000000cd7c00c6100000000000003854cea0c000000000000008affdc1a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def toll (i : ℕ) := lane32 0x6538620062ef380060aca0005e70a2005c3b42005a0c890057e47c0055c3240053a886005194a8004f8793004d814c004b81d9004989420047978d0045acc10043c8e30041ebfa0040160d003e4721003c7f3c003abe640039049f003751f10035a660003401f0003264a6 i
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem paid : ∀ i : Fin 27, billed roof (2241+i.val) (toll i.val) := by
  unfold billed
  decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers Rates36.fee roof t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers Rates36.fee roof (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers Rates36.fee roof (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem accepted : Sieve Rates36.fee (142+18) roof :=
  combine (by decide +kernel) (by decide +kernel) auditA auditB auditC
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem high_cell {c : Cell} {Z v : ℝ} {d N : ℕ} (hn : 28 ≤ N) (hlo : 64*log N ≤ d)
    (hhi : (d:ℝ) ≤ 64*log N+1) (hd₀ : 2241 ≤ d) (hd : d ≤ 2267) (hz : Z ≤ 53/16)
    (hy : c.Y = 782/64) (ht : c.h = 44/64) (hb : c.b ≤ 36) :
    moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
      ((toll (d-2241):ℝ)/1000000000) * B .first N (exp Z) := by
  have hpf : Profile c := by
    constructor
    · constructor
      · change c.Y = ((738+44:ℕ):ℝ)/64
        norm_num [hy]
      · change c.h = ((44:ℕ):ℝ)/64
        norm_num [ht]
    change c.b ≤ ((36:ℕ):ℝ)
    simpa using hb
  have hm := paid ⟨d-2241, by omega⟩
  dsimp only at hm
  rw [Nat.add_sub_of_le hd₀] at hm
  have gg : Control c d Rates36.fee Rates36.coeff roof := ⟨hd,hpf,accepted,Rates36.verified⟩
  exact pay gg ⟨by linarith,hlo,by omega⟩ hhi hz hm
end SignedReflection.Reciprocal.Micro.Joint.Stretch.For36a
end
end

/- Wide36AP -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open Box
variable {N p i L H Y a d code : ℕ} {z : ℝ} {w : Plan}
def BoxBill (w : Plan) (L Y H code a d : ℕ) : Prop :=
  96 ≤ L ∧ Y ≤ 1042 ∧
  (∀ j : Fin (Y-L), GoodAt (pick w code j.val) (L+j.val)) ∧
  acc A w L Y H code ≤ H*E*a ∧ acc D w L Y H code ≤ H*E*d
set_option maxHeartbeats 1800000 in
theorem BoxBill.bound (hc : BoxBill w L Y H code a d) (F : Good w z)
    (hn : 4≤N) (hl : 21≤log N) (hz₁ : 11≤z) (hz : z≤exp (log N/8))
    (c : Cell) (hy : c.Y=(Y:ℝ)/64) (hh : c.h=(H:ℝ)/64) (hu : c.Y≤log N/2)
    (s T : Finset ℕ) (hs : s ⊆ outer N z)
    (hb : ∀ p∈s, exp ((L:ℝ)/64)<p) (hT : T ⊆ s) (ht : ∀ p∈T, log p ≤ c.Y-c.h) :
    (∑ p ∈ s, (1-Blend.ramp c p)*hS N z p) + B .first N z * inactiveMark N T ≤
    bill N z a d := by
  obtain ⟨hL,hY,hp,ha,hd⟩ := hc
  apply (inactive hn hs hT ht).trans
  let t := s.filter fun p => bin p < Y
  have hcut : ∑ p ∈ s, debit N z c p = ∑ p ∈ t, debit N z c p := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hm h₀
    exact zero_price (mem_filter.mp (hs hm)).2.1 hy
      (le_of_not_gt (fun h => h₀ (mem_filter.mpr ⟨hm,h⟩)))
  have hg : ∀ p∈s, L ≤ bin p := by
    intro p hm
    have hpr := (mem_filter.mp (hs hm)).2.1
    have hb' := (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : 0 < (p:ℝ))).mpr (hb p hm)
    have h' : (L:ℝ) < (bin p:ℝ)+1 := by linarith only [hb',(bin_log hpr).2]
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  have hf : ∀ p∈t, bin p-L ∈ range (Y-L) := by
    intro p hm
    obtain ⟨hm,hi⟩ := mem_filter.mp hm
    exact mem_range.mpr (by have := hg _ hm; omega)
  have hh' : 0 < (H:ℝ) := by have := c.hpos;rw [hh] at this;linarith
  apply le_of_mul_le_mul_left _ (mul_pos hh' E_pos)
  refine le_trans ?_ (round_down hn ha hd)
  rw [hcut,←sum_fiberwise_of_maps_to hf,mul_sum,acc,acc,←tally]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  exact slice F hn hl hz₁ hz hy hh hu hY (hL.trans (Nat.le_add_right L j)) (by omega)
    (hp ⟨j,hj'⟩) (fun p h => by
      obtain ⟨hm,he⟩ := mem_filter.mp h
      have hq := (mem_filter.mp hm).1
      exact ⟨hs hq,by have := hg _ hq;omega⟩)
theorem BoxBill.full (hc : BoxBill w L Y H code a d) (F : Good w z)
    (hn : 4≤N) (hl : 21≤log N) (hz₁ : 11≤z) (hz : z≤exp (log N/8))
    (c : Cell) (hy : c.Y=(Y:ℝ)/64) (hh : c.h=(H:ℝ)/64) (hu : c.Y≤log N/2)
    (T : Finset ℕ) (hb : exp ((L:ℝ)/64) ≤ z) (hT : T ⊆ outer N z)
    (ht : ∀ p∈T, log p ≤ c.Y-c.h) :
    (∑ p ∈ outer N z, (1-Blend.ramp c p)*hS N z p) + B .first N z * inactiveMark N T ≤
    bill N z a d :=
  hc.bound F hn hl hz₁ hz c hy hh hu _ T (Subset.refl _)
    (fun _ hp => hb.trans_lt (mem_filter.mp hp).2.2) hT ht
end ChenLoghat.Wide.Allowance
end
end

/- Wide36Space -/
section
noncomputable section
namespace ChenLoghat.WindowWide.Space.Arc
open Real Finset SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam SpectralChen.Intervals
def M (a k : ℕ) := vec 1 (fun i => rawEx (a+i)) (k-a)
def S (a k : ℕ) := vec 1 (fun i => rawEx (a+i)*rate (k-(a+i))) (k-a)
set_option maxHeartbeats 1200000 in
theorem total {a k : ℕ} (ha : 96 ≤ a) (hk : k ≤ 1042) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a ≤ bin p ∧ bin p < k) :
    Fourier.mass s ≤ (M a k:ℝ)/E ∧
    2*(D:ℝ)^2*Fourier.spacing s ⌊exp ((k:ℝ)/64)⌋₊ ≤
      (S a k:ℝ)/E*exp ((k:ℝ)/64) := by
  have hm : ∀ p ∈ s, bin p-a ∈ range (k-a) := by
    intro p hp
    have := hs p hp
    exact mem_range.mpr (by omega)
  have hb (i : ℕ) (hi : i ∈ range (k-a)) :=
    slice (ha.trans (Nat.le_add_right a i)) (by have := mem_range.mp hi;omega : a+i<k)
      hk (s.filter fun p => bin p-a=i) (by
        intro p hp
        obtain ⟨hp,hb⟩ := mem_filter.mp hp
        have := hs p hp
        exact ⟨this.1, by omega⟩)
  constructor
  · rw [Fourier.mass,←sum_fiberwise_of_maps_to hm,M,vec_one,Nat.cast_sum,sum_div]
    exact sum_le_sum fun i hi => (hb i hi).1
  rw [Fourier.spacing,←sum_fiberwise_of_maps_to hm,←mul_assoc,show 2*(D:ℝ)^2*2=4*D^2 by ring,
    mul_sum,S,vec_one,Nat.cast_sum,sum_div,sum_mul]
  exact sum_le_sum fun i hi => (hb i hi).2
def Bill (z k m b : ℕ) : Prop :=
  96 ≤ 4*z ∧ k ≤ 1042 ∧ M (4*z) k * 1000000 ≤ m*E ∧
    S (4*z) k * 1000000 ≤ b*2*D^2*E
theorem Bill.apply {z k m b : ℕ} (h : Bill z k m b) (N : ℕ) :
    Fourier.mass (Blend.shortPrimes N ((z:ℝ)/16) ((k:ℝ)/64)) ≤ (m:ℝ)/1000000 ∧
    Fourier.spacing (Blend.shortPrimes N ((z:ℝ)/16) ((k:ℝ)/64)) ⌊exp ((k:ℝ)/64)⌋₊ ≤
      (b:ℝ)/1000000*exp ((k:ℝ)/64) := by
  obtain ⟨ha,hk,hm,hb⟩ := h
  let x : Sheet := ⟨z,k,0,0,0,0,0,0,0,0,0⟩
  obtain ⟨hu,hv⟩ := total ha hk (Blend.shortPrimes N ((z:ℝ)/16) ((k:ℝ)/64))
    (fun _ hp => Sheet.short_spec (N:=N) (x:=x) hp)
  have hd := D_pos
  have he := E_pos
  constructor
  · refine hu.trans ?_
    rw [div_le_div_iff₀ he (by norm_num)]
    exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(D:ℝ)^2)
  refine hv.trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [←mul_div_assoc,div_le_div_iff₀ he (by norm_num)]
  have hb' := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hb'
  linarith only [hb']
end ChenLoghat.WindowWide.Space.Arc
end
end

/- Wide36AP58 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
def boxPlan58 : Plan := ⟨41,fun
  | 0 => ⟨14348330598,98250784575,238855510045⟩
  | 1 => ⟨13328473766,155628211262,482385661579⟩
  | 2 => ⟨12695459181,232797626705,845746163594⟩
  | 3 => ⟨18990437556,34813270126,19052194002⟩
  | 4 => ⟨13082301428,176000421187,634628724491⟩
  | 5 => ⟨12310814902,276523738672,1181488459350⟩
  | 6 => ⟨11690988121,405719652245,1928220166340⟩
  | 7 => ⟨11231812768,565983772036,2909573895034⟩
  | 8 => ⟨10901860767,759069948395,4161021533629⟩
  | 9 => ⟨10616513229,983317811049,5659804307902⟩
  | 10 => ⟨10396307352,1240922544039,7452836086396⟩
  | 11 => ⟨15825364630,58022116876,88193236383⟩
  | 12 => ⟨10130946727,1754395011852,12303155746546⟩
  | 13 => ⟨10052653261,2546924567035,20879838932164⟩
  | 14 => ⟨10019682562,3635514648149,34261574455422⟩
  | _ => ⟨10007104759,5056072015929,54035379178416⟩⟩
def choice39a : ℕ := 0x3030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101040404040404040404040404040404040404040405050505050505050505050505050505050505050505050505050505050606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070707080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box39a : BoxBill boxPlan58 232 847 42 choice39a 14234008388 42426749719294404 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice39b : ℕ := 0x303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101040404040404040404040404040404040404040205050505050505050505050505050505050505050505050505050505050606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070707080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box39b : BoxBill boxPlan58 232 852 42 choice39b 14292694946 45432821297882154 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice39c : ℕ := 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010104040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505050606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070708080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box39c : BoxBill boxPlan58 232 856 40 choice39c 14332785741 49272476017741463 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice39d : ℕ := 0x303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010101040404040404040404040404040404040404040405050505050505050505050505050505050505050505050505050505050606060606060606060606060606060606060606060606060606060606060606060707070707070707070707070707070707070707070707070707070707070707080808080808080808080808080808080808080909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box39d : BoxBill boxPlan58 232 864 40 choice39d 14430745494 54756362279360377 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice39e : ℕ := 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101040404040404040404040404040404040404040405050505050505050505050505050505050505050505050505050505050606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070707080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box39e : BoxBill boxPlan58 232 873 40 choice39e 14524733637 62363011904548641 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice40a : ℕ := 0x3030303030303030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101040404040404040404040404040404040404040405050505050505050505050505050505050505050505050505050505050606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070707080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box40a : BoxBill boxPlan58 232 871 40 choice40a 14361590667 67510918086184404 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice40b : ℕ := 0x303030303030303030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010104040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505050606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070708080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box40b : BoxBill boxPlan58 232 882 40 choice40b 14482076334 78805191033862872 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice40c : ℕ := 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010104040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505050606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070707080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box40c : BoxBill boxPlan58 232 893 40 choice40c 14590992758 92730209302221590 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice41a : ℕ := 0x30303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010404040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505060606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070708080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box41a : BoxBill boxPlan58 232 897 38 choice41a 14542449848 108202583850412285 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice41b : ℕ := 0x3030303030303030303030303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010404040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505060606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070708080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box41b : BoxBill boxPlan58 232 913 38 choice41b 14701361057 136903849512856934 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice42a : ℕ := 0x303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010404040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505060606060606060606060606060606060606060606060606060606060606060606070707070707070707070707070707070707070707070707070707070707070708080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box42a : BoxBill boxPlan58 232 917 36 choice42a 14635823067 163141833973470263 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice42b : ℕ := 0x30303030303030303030303030303030303030303030b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010404040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505060606060606060606060606060606060606060606060606060606060606060607070707070707070707070707070707070707070707070707070707070707070708080808080808080808080808080808080808090909090909090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box42b : BoxBill boxPlan58 232 933 36 choice42b 14791101802 206814414722052852 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide36AP61 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
def boxPlan61 : Plan := ⟨47,fun
  | 0 => ⟨15075169109,103227841205,250954119372⟩
  | 1 => ⟨14003649736,163511816711,506820695093⟩
  | 2 => ⟨19952429702,36576794129,20016301390⟩
  | 3 => ⟨13745007129,184916014755,666775883143⟩
  | 4 => ⟨12934439672,290531507798,1241337705883⟩
  | 5 => ⟨12283214536,426272054892,2025896347374⟩
  | 6 => ⟨11800778894,594654619775,3056962178647⟩
  | 7 => ⟨11454112625,797521897000,4371803975295⟩
  | 8 => ⟨11154310334,1033129407481,5946510079597⟩
  | 9 => ⟨10922949564,1303783535951,7830370860003⟩
  | 10 => ⟨10728580724,1608847260039,10015957417845⟩
  | 11 => ⟨10555343989,1947768844788,12492259946788⟩
  | 12 => ⟨16627024752,60961323547,92659798076⟩
  | 13 => ⟨10202549150,2839261211763,21138569688476⟩
  | 14 => ⟨10091409204,4301734002069,37324260443903⟩
  | 15 => ⟨10040180256,6481371972658,64630329450273⟩
  | 16 => ⟨10018176381,9674994719975,109815211569884⟩
  | _ => ⟨10007424397,14083788829430,179448532431309⟩⟩
def choice43a : ℕ := 0x2020202020202020202020c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101010303030303030303030303030303030303030303040404040404040404040404040404040404040404040404040404040404050505050505050505050505050505050505050505050505050505050505050506060606060606060606060606060606060606060606060606060606060606060607070707070707070707070707070707070708080808080808080808080808080808080808080808080808090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box43a : BoxBill boxPlan61 244 937 36 choice43a 14577435260 271703779846925695 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice43b : ℕ := 0x202020202020202020202020c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101030303030303030303030303030303030303030303040404040404040404040404040404040404040404040404040404040404050505050505050505050505050505050505050505050505050505050505050506060606060606060606060606060606060606060606060606060606060606060607070707070707070707070707070707070708080808080808080808080808080808080808080808080808090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box43b : BoxBill boxPlan61 244 953 36 choice43b 14725521475 344368367284387142 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice44a : ℕ := 0x202020202020c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101030303030303030303030303030303030303030303040404040404040404040404040404040404040404040404040404040404050505050505050505050505050505050505050505050505050505050505050506060606060606060606060606060606060606060606060606060606060606060607070707070707070707070707070707070708080808080808080808080808080808080808080808080808090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101111111111111111
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box44a : BoxBill boxPlan61 244 963 36 choice44a 14761791875 421036168119128944 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice44b : ℕ := 0x20202020202020c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101010101030303030303030303030303030303030303030303040404040404040404040404040404040404040404040404040404040404050505050505050505050505050505050505050505050505050505050505050506060606060606060606060606060606060606060606060606060606060606060607070707070707070707070707070707070708080808080808080808080808080808080808080808080808090909090909090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101111111111111111111111111111111111111111111111
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box44b : BoxBill boxPlan61 244 979 36 choice44b 14905755667 534468308608291583 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide36AP64 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
def boxPlan64 : Plan := ⟨59,fun
  | 0 => ⟨15712333119,107590848001,261560049472⟩
  | 1 => ⟨14595525128,170422773670,528241029482⟩
  | 2 => ⟨14325950785,192731637166,694956850753⟩
  | 3 => ⟨13481124050,302811053007,1293802985827⟩
  | 4 => ⟨12802374366,444288782266,2111521622186⟩
  | 5 => ⟨12299548197,619788170153,3186166270729⟩
  | 6 => ⟨11938229804,831229794172,4556580901484⟩
  | 7 => ⟨11625756130,1076795443439,6197843211501⟩
  | 8 => ⟨11384616713,1358888983876,8161326865851⟩
  | 9 => ⟨11182032720,1676846468851,10439288977553⟩
  | 10 => ⟨11001473997,2030092843892,13020254402055⟩
  | 11 => ⟨10847379871,2419603864091,15931306214746⟩
  | 12 => ⟨17329779175,63537902363,96575292810⟩
  | 13 => ⟨10633768003,2959264844678,22032007300581⟩
  | 14 => ⟨10442567176,3567932955098,27195722336726⟩
  | 15 => ⟨10280672874,4238231250848,33010645475559⟩
  | 16 => ⟨10136245085,6610197630215,59772103168102⟩
  | 17 => ⟨10065845581,10319024731220,106999386196576⟩
  | 18 => ⟨10033508618,16106067641762,190029782327625⟩
  | _ => ⟨10016161174,24788137643111,328788422256484⟩⟩
def choice45a : ℕ := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010102020202020202020202020202020202020202020203030303030303030303030303030303030303030303030303030303030404040404040404040404040404040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505050505060606060606060606060606060606060606060707070707070707070707070707070707070707070707070708080808080808080808080808080808080808090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121313131313131313131313131313
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box45a : BoxBill boxPlan64 256 985 34 choice45a 14784772147 700498335030468680 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice45b : ℕ := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010202020202020202020202020202020202020202020203030303030303030303030303030303030303030303030303030303030404040404040404040404040404040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505050505060606060606060606060606060606060606060707070707070707070707070707070707070707070707070708080808080808080808080808080808080809090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121313131313131313131313131313131313131313131313131313131313
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box45b : BoxBill boxPlan64 256 1001 34 choice45b 14923871328 888601813123829543 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide36AP67 -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
def boxPlan67 : Plan := ⟨67,fun
  | 0 => ⟨16258970935,111333972953,270659123450⟩
  | 1 => ⟨15103308785,176351844297,546618032292⟩
  | 2 => ⟨14824355852,199436841313,719133957960⟩
  | 3 => ⟨13950137287,313345960293,1338814169098⟩
  | 4 => ⟨13247773652,459745751498,2184981535893⟩
  | 5 => ⟨12727453978,641350827277,3297013464805⟩
  | 6 => ⟨12353565185,860148582729,4715105321785⟩
  | 7 => ⟨12030220438,1114257550749,6413467747852⟩
  | 8 => ⟨11780691692,1406165228631,8445261716670⟩
  | 9 => ⟨11571059728,1735184570800,10802474963391⟩
  | 10 => ⟨11384219301,2100720516427,13473233118987⟩
  | 11 => ⟨11224764184,2503782767481,16485561488943⟩
  | 12 => ⟨17932688531,65748409225,99934486761⟩
  | 13 => ⟨11003720681,3062218750961,22798508196855⟩
  | 14 => ⟨10805867908,3692062647559,28141870767709⟩
  | 15 => ⟨10638341244,4385680866176,34159097209321⟩
  | 16 => ⟨10494090776,5143208866356,40864612849765⟩
  | 17 => ⟨10359801729,5963003867526,48206480689298⟩
  | 18 => ⟨10183477576,9496415479520,88787982346555⟩
  | 19 => ⟨10094275488,15198458361666,162511776404718⟩
  | 20 => ⟨10051530152,24454419953474,297074362501568⟩
  | _ => ⟨10027294589,39041439669218,532871579657169⟩⟩
def choice46a : ℕ := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101010202020202020202020202020202020202020202020203030303030303030303030303030303030303030303030303030303030404040404040404040404040404040404040404040404040404040404040404040505050505050505050505050505050505050505050505050505050505050505060606060606060606060606060606060606060707070707070707070707070707070707070707070707070708080808080808080808080808080808080809090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f10101010101010101010111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111112121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121213131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141515151515151515151515151515151515151515
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box46a : BoxBill boxPlan67 268 1003 34 choice46a 14744791260 1117685823054975393 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
def choice46b : ℕ := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010202020202020202020202020202020202020202020303030303030303030303030303030303030303030303030303030303030404040404040404040404040404040404040404040404040404040404040404050505050505050505050505050505050505050505050505050505050505050505060606060606060606060606060606060606060707070707070707070707070707070707070707070707070708080808080808080808080808080808080809090909090909090909090909090a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0b0b0b0b0d0d0d0d0d0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f10101010101010101011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111112121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121213131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313131313141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141414141515151515151515151515151515151515151515151515151515151515151515151515
set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65536 in
theorem box46b : BoxBill boxPlan67 268 1019 34 choice46b 14882890206 1422490912879739231 := by
  unfold BoxBill Box.GoodAt
  decide +kernel
end ChenLoghat.Wide.Allowance
end
end

/- Wide36Space672 -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc672 : Space.Arc.Bill 53 672 1114383 250470 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short38_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (53/16) (672/64)) ≤ 1.114383 := by
  have h := (arc672.apply N).1
  norm_num at h ⊢
  exact h
theorem short38_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (53/16) (672/64)) ⌊exp (672/64)⌋₊ ≤
    0.250470 * exp (672/64) := by
  have h := (arc672.apply N).2
  norm_num at h ⊢
  exact h
theorem short38_ceiling : exp (672/64) ≤ 36316 := by
  have h := Space.interval_high (u:=672) (n:=36316) (k:=16)
    (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
end ChenLoghat.WindowWide
end
end

/- Wide37Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet37a : Sheet :=
  ⟨53,632,764,42,53,2305,2336,37,lo37,hi37,
    0x383820003813f00037efc00037cb800037a730003782e000375e7000373a10003715900036f1100036cc800036a7f00036835000365ea0003639e0003615200035f0500035cb700035a690003581a000355cb0003537a0003512900034ed700034c8500034a32000347de0003458900034334000340de00033e8800033c30⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified37a : sheet37a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet37b : Sheet :=
  ⟨53,632,780,42,59,2337,2368,37,lo37,hi37,
    0x3734b0003711200036ed800036c9e00036a6300036827000365eb000363ae0003617000035f3200035cf300035ab40003587400035633000353f1000351af00034f6d00034d2900034ae5000348a10003465b00034415000341cf00033f8700033d3f00033af7000338ad0003366300033419000331cd00032f8100032d35⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified37b : sheet37b.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- Wide38Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet38a : Sheet :=
  ⟨53,672,789,40,61,2369,2400,38,lo38,hi38,
    0x3a13800039ede00039c8300039a28000397cb0003956f00039311000390b300038e5400038bf50003899400038733000384d2000382700003800d00037da900037b45000378e00003767a00037414000371ad00036f4600036cdd00036a740003680a000365a000036335000360c900035e5d00035bf00003598200035713⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified38a : sheet38a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet38b : Sheet :=
  ⟨53,672,802,40,71,2401,2432,38,lo38,hi38,
    0x3a20700039fb900039d6a00039b1a000398ca0003967900039427000391d500038f8200038d2e00038ada0003888500038630000383da0003818300037f2b00037cd300037a7a00037821000375c70003736c0003711100036eb500036c58000369fa0003679c0003653e000362de0003607e00035e1d00035bbc0003595a⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified38b : sheet38b.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end
