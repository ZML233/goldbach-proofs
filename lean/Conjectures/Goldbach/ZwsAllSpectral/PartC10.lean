import Conjectures.Goldbach.ZwsAllSpectral.Reflect38
import Conjectures.Goldbach.ZwsAllSpectral.Reflect09
import Conjectures.Goldbach.ZwsAllSpectral.PartB02
import Conjectures.Goldbach.ZwsAllSpectral.PartB03b
import Conjectures.Goldbach.ZwsAllSpectral.Reflect39
import Conjectures.Goldbach.ZwsAllSpectral.Reflect04
import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.PartB05
import Conjectures.Goldbach.ZwsAllSpectral.Common02
import Conjectures.Goldbach.ZwsAllSpectral.PartB07
import Conjectures.Goldbach.ZwsAllSpectral.PartB10
import Conjectures.Goldbach.ZwsAllSpectral.Common01
import Conjectures.Goldbach.ZwsAllSpectral.Reflect37
import Conjectures.Goldbach.ZwsAllSpectral.PartB03p
import Conjectures.Goldbach.ZwsAllSpectral.PartB06

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- WideOperator -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Finset Real
structure Grid where
  coeff : ℕ → ℕ
  cut : ℕ
  err : ℕ
def Grid.run (g : Grid) (f : ℕ → ℕ) (k : ℕ) :=
  vec 1 (fun i => g.coeff i * f (k-i)) k + g.err * upcost f (k-g.cut)
lemma Grid.run_zero (g : Grid) (f : ℕ → ℕ) : g.run f 0 = 0 := by
  simp [Grid.run,upcost,vec]
structure Source where
  S : Finset ℕ
  y : ℕ
  w : ℕ → ℝ
  nonneg : ∀ p ∈ S, 0 ≤ w p
namespace Source
variable {X : Source} {g : Grid}
def value (X : Source) (i : ℕ) := ∑ p ∈ group X.S X.y i, X.w p
def offset (X : Source) (p : ℕ) := bin p-X.y
def price (X : Source) (f : ℕ → ℕ) (k : ℕ) :=
  ∑ p ∈ X.S, X.w p * f (k-X.offset p)
def Bound (X : Source) (g : Grid) : Prop :=
  ∀ a b : ℕ, a ≤ b → ∑ i ∈ Ico a b, (X.value i - g.coeff i) ≤
    if b ≤ g.cut then (0:ℝ) else (g.err:ℝ)
lemma bound_split (h₁ : ∀ i < g.cut, X.value i ≤ (g.coeff i:ℝ))
    (h₂ : ∀ a b, g.cut ≤ a → a ≤ b →
      (∑ i ∈ Ico a b, X.value i) ≤ (∑ i ∈ Ico a b, (g.coeff i:ℝ)) + g.err) :
    X.Bound g := by
  have lower (a b : ℕ) (hb : b ≤ g.cut) :
      ∑ i ∈ Ico a b, (X.value i - g.coeff i) ≤ (0:ℝ) :=
    sum_nonpos fun _ hi => sub_nonpos.mpr (h₁ _ ((mem_Ico.mp hi).2.trans_le hb))
  have upper (a b : ℕ) (ha : g.cut ≤ a) (hab : a ≤ b) :
      ∑ i ∈ Ico a b, (X.value i - g.coeff i) ≤ (g.err:ℝ) := by
    rw [sum_sub_distrib]
    exact sub_le_iff_le_add'.mpr (h₂ a b ha hab)
  intro a b hab
  split
  · exact lower _ _ (by assumption)
  by_cases h : g.cut ≤ a
  · exact upper _ _ h hab
  rw [←sum_Ico_consecutive _ (le_of_not_ge h) (by omega : g.cut ≤ b)]
  exact add_le_of_nonpos_of_le (lower _ _ le_rfl) (upper _ _ le_rfl (by omega))
lemma bound_point (h : ∀ i, X.value i ≤ (g.coeff i:ℝ)) : X.Bound g := by
  intro a b _
  exact le_trans (sum_nonpos fun i _ => sub_nonpos.mpr (h i)) (by split <;> positivity)
lemma sum_eq (X : Source) (f : ℕ → ℕ) (fz : f 0 = 0) (k : ℕ) :
    X.price f k = ∑ i ∈ range k, X.value i * f (k-i) := by
  simp only [price,offset,value,group,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : bin p-X.y < k
  · simp [hp]
  simp [hp,Nat.sub_eq_zero_of_le (le_of_not_gt hp),fz]
theorem Bound.apply (h : X.Bound g) (f : ℕ → ℕ) (fz : f 0 = 0) (k : ℕ) :
    X.price f k ≤ (g.run f k:ℝ) := by
  have hv := variation_bound (n:=k) (J:=g.cut) (d:=fun i => X.value i - g.coeff i)
    f fz (Nat.cast_nonneg g.err) (fun a b hab _ => h a b hab) (le_refl k)
  rw [sum_eq _ _ fz,Grid.run,vec_one,Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
  simp only [sub_mul,sum_sub_distrib] at hv
  simp only [Nat.cast_mul]
  linarith only [hv]
end Source
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideBlend -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Finset Real
variable {X Y Z : Source} {Q R S : Grid} {L H : ℕ → ℕ} {k : ℕ}
def lerp (L H : ℕ → ℕ) (a : ℝ) (j : ℕ) : ℝ := (1-a)*L j + a*H j
def cap (Q R S : Grid) (L H : ℕ → ℕ) (k : ℕ) : ℕ :=
  Q.run (fun j => max (R.run (S.run L) j) (R.run (S.run H) j)) k
def budget (Q R : Grid) (L H : ℕ → ℕ) (k : ℕ) := cap Q R R L H k + 3*cap R R Q L H k
def tri (X Y Z : Source) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ X.S, X.w p * ∑ q ∈ Y.S, Y.w q * ∑ r ∈ Z.S, Z.w r * f p q r
lemma tri_add (X Y Z : Source) (f g : ℕ → ℕ → ℕ → ℝ) :
    tri X Y Z (fun p q r => f p q r + g p q r) = tri X Y Z f + tri X Y Z g := by
  simp only [tri,mul_add,sum_add_distrib]
lemma tri_mono {f g : ℕ → ℕ → ℕ → ℝ} (h : ∀ p ∈ X.S, ∀ q ∈ Y.S, ∀ r ∈ Z.S,
    f p q r ≤ g p q r) : tri X Y Z f ≤ tri X Y Z g :=
  sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_left (h p hp q hq r hr) (Z.nonneg r hr)) (Y.nonneg q hq))
      (X.nonneg p hp)
lemma tri_cycle (X Y Z : Source) (f : ℕ → ℕ → ℕ → ℝ) :
    tri X Y Z f = tri Y Z X (fun q r p => f p q r) := by
  simp only [tri,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun p _ => ?_
  ring
lemma pair_bound (hY : Y.Bound R) (hZ : Z.Bound S) (hL : L 0 = 0) (k : ℕ) :
    (∑ q ∈ Y.S, Y.w q * ∑ r ∈ Z.S, Z.w r * L (k-Y.offset q-Z.offset r)) ≤
      (R.run (S.run L) k:ℝ) :=
  le_trans (sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (hZ.apply _ hL _) (Y.nonneg q hq))
      (hY.apply _ (S.run_zero L) _)
lemma tri_bound (hX : X.Bound Q) (hY : Y.Bound R) (hZ : Z.Bound S) (hL : L 0 = 0)
    (hH : H 0 = 0) (k : ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ X.S, 0 ≤ a p ∧ a p ≤ 1) :
    tri X Y Z (fun p q r => lerp L H (a p) (k-X.offset p-Y.offset q-Z.offset r)) ≤
    (cap Q R S L H k:ℝ) := by
  unfold cap
  refine le_trans ?_ (hX.apply _ (by simp only [Grid.run_zero,max_self]) _)
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (X.nonneg p hp)
  let j := k-X.offset p
  let M := max (R.run (S.run L) j) (R.run (S.run H) j)
  obtain ⟨h₁,h₂⟩ := ha p hp
  have hl := (pair_bound hY hZ hL j).trans
    (Nat.cast_le.mpr (show R.run (S.run L) j ≤ M from le_max_left _ _))
  have hh := (pair_bound hY hZ hH j).trans
    (Nat.cast_le.mpr (show R.run (S.run H) j ≤ M from le_max_right _ _))
  have hu := add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h₂))
    (mul_le_mul_of_nonneg_left hh h₁)
  rw [← add_mul,sub_add_cancel,one_mul] at hu
  simp only [mul_sum] at hu
  simp only [lerp,mul_add,sum_add_distrib,mul_sum]
  unfold j at hu
  refine le_trans (le_of_eq ?_) hu
  congr 1 <;> refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_ <;> ring
def part (X Y Z : Source) (L H : ℕ → ℕ) (k : ℕ) (d : ℕ → ℝ) (z : ℝ) (p q r : ℕ) :=
  let j := k-X.offset p-Y.offset q-Z.offset r
  lerp L H (d p) j + lerp L H (d q) j + lerp L H (d r) j + lerp L H z j
theorem tri_cost (hX : X.Bound Q) (hY : Y.Bound R) (hL : L 0 = 0) (hH : H 0 = 0)
    (k : ℕ) (d : ℕ → ℝ) (hd : ∀ p ∈ X.S, 0 ≤ d p ∧ d p ≤ 1)
    (he : ∀ p ∈ Y.S, 0 ≤ d p ∧ d p ≤ 1) (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) :
    tri X Y Y (part X Y Y L H k d z) ≤ (budget Q R L H k:ℝ) := by
  have e₁ := tri_bound hX hY hY hL hH k d hd
  have e₂ := tri_bound hY hY hX hL hH k d he
  have e₃ := tri_bound hY hY hX hL hH k (fun _ => z) (fun _ _ => hz)
  unfold part
  rw [tri_add,tri_add,tri_add,budget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [show ∀ a b : ℝ, a+3*b = a+b+b+b from fun _ _ => by ring]
  refine add_le_add (add_le_add (add_le_add e₁ ?_) ?_) ?_
  · rw [tri_cycle]
    exact le_trans (tri_mono fun p _ q _ r _ => le_of_eq (by
      apply congrArg (lerp L H (d p)); omega)) e₂
  · rw [tri_cycle]
    refine le_trans (le_of_eq ?_) e₂
    simp only [tri,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun p _ => ?_
    rw [show k-X.offset p-Y.offset r-Y.offset q = k-Y.offset q-Y.offset r-X.offset p by omega]
    ring
  · rw [tri_cycle]
    exact le_trans (tri_mono fun p _ q _ r _ => le_of_eq (by
      apply congrArg (lerp L H z); omega)) e₃
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideSupply -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Finset Real
variable {s : Finset ℕ} {i y : ℕ}
def rawEx (k : ℕ) := if k < 834 then raw k else Seq.boxes29 k % (chunk-1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 25000000 in
theorem raw_ext : ∀ j : Fin 208,
    rawEx (834+j.val) = vec 1 (lane (Seq.boxes29 (834+j.val))) 105 := by decide +kernel
theorem supply (hi : 96 ≤ i) (ht : i < 1042) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ bin p = i) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (rawEx i:ℝ)/E := by
  by_cases h : i < 834
  · rw [rawEx,ite_eq_left h]
    refine raw_bound hi h s fun p hp => ?_
    obtain ⟨hp,rfl⟩ := hs p hp
    exact ⟨hp,bin_exp hp⟩
  have he := raw_ext ⟨i-834,by omega⟩
  simp only [show 834+(i-834)=i by omega,vec_one] at he
  rw [he,Nat.cast_sum,sum_div,←sum_fiberwise_of_maps_to (t:=range 105)
    (g:=cls) (fun p _ => mem_range.mpr (Nat.mod_lt p (by decide : 0 < 105)))]
  refine sum_le_sum fun j _ => Seq.boxes29_band hi ht j _ ?_
  intro p hp
  obtain ⟨hp,hj⟩ := mem_filter.mp hp
  obtain ⟨hp,rfl⟩ := hs p hp
  exact ⟨hp,hj,bin_exp hp⟩
def den (k : ℕ) : ℕ :=
  if k<216 then 27 else if k<220 then 29 else if k<232 then 35 else 39
def shortCoeff (k : ℕ) :=
  if 632 ≤ k then 0 else if k < 238 then
    (raw k * (den k + 1) + (den k-1))/den k else raw k
def longCoeff (k : ℕ) :=
  if k<1042 then (rawEx k * min 44 (k-734+1) + 43)/44 else price k
def qs : Grid := ⟨fun i => shortCoeff (212+i),420,0⟩
def rs : Grid := ⟨fun i => longCoeff (734+i),308,4300000⟩
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideFast -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Finset
variable {n k B : ℕ} {f F : ℕ → ℕ} {Q : Grid}
def radix : ℕ := 2^160
lemma lane_product {h : ℕ → ℕ} (h₀ : h 0 = 0) (hk : k < n)
    (hl : vec 1 f n * vec 1 h n < radix) :
    atN radix (vec radix f n * vec radix h n) k =
      vec 1 (fun i => f i * h (k-i)) k := by
  rw [vec_prod (by decide : 0 < radix) _ _ _ _ _ hl,vec_one]
  have aux (i : ℕ) : (∑ j ∈ range n, if i+j=k then f i * h j else 0) = f i * h (k-i) := by
    rw [sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega))]
    · split
      · rfl
      · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ i),h₀,mul_zero]
    intro j _ hj
    exact ite_eq_right (by omega)
  simp_rw [aux]
  refine (sum_subset (range_mono hk.le) ?_).symm
  intro i _ hi
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hi)),h₀,mul_zero]
def rise (f : ℕ → ℕ) (i : ℕ) := f (i+1)-f i
def positive (i : ℕ) := if i=0 then 0 else 1
lemma lane_rise (hk : k < n) (hl : vec 1 (rise f) n * vec 1 positive n < radix) :
    atN radix (vec radix (rise f) n * vec radix positive n) k = upcost f k := by
  rw [lane_product (by rfl) hk hl,upcost,vec_one,vec_one]
  refine sum_congr rfl fun i hi => ?_
  rw [positive,ite_eq_right (Nat.sub_pos_of_lt (mem_range.mp hi)).ne',mul_one]
  rfl
def Grid.fast (Q : Grid) (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  atN radix (vec radix Q.coeff n * vec radix f n) k +
    Q.err * atN radix (vec radix (rise f) n * vec radix positive n) (k-Q.cut)
def Grid.Ready (Q : Grid) (n : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ vec 1 Q.coeff n * vec 1 f n < radix ∧
    vec 1 (rise f) n * vec 1 positive n < radix
lemma Grid.fast_eq (hr : Q.Ready n f) (hk : k < n) : Q.fast n f k = Q.run f k := by
  rw [fast,run,lane_product hr.1 hk hr.2.1,lane_rise (by omega : k-Q.cut<n) hr.2.2]
def Align (n : ℕ) (f F : ℕ → ℕ) : Prop := ∀ k < n, f k = F k
lemma Align.same (n : ℕ) (f : ℕ → ℕ) : Align n f f := fun _ _ => rfl
lemma Align.run (hf : Align n f F) (hr : Q.Ready n F) : Align n (Q.run f) (Q.fast n F) := by
  intro k hk
  rw [Grid.fast_eq hr hk,Grid.run,Grid.run,upcost,upcost,vec_one,vec_one,vec_one,vec_one]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [hf (k-i) (by omega)]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [hf i (by omega),hf (i+1) (by omega)]
lemma Align.sup {g G : ℕ → ℕ} (hf : Align n f F) (hg : Align n g G) :
    Align n (fun i => max (f i) (g i)) (fun i => max (F i) (G i)) := by
  intro i hi
  simp only [hf i hi,hg i hi]
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideTriangle -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Finset Real ChenLoghat SpectralChen.Intervals.Rows.Ordered
variable {N p q r d C L H v : ℕ} {b : ℝ} {X Y : Source} {Q R : Grid}
def shift (p : ℕ) : ℝ := 64*log p - bin p
lemma shift_range (hp : p.Prime) : 0 ≤ shift p ∧ shift p ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := bin_log hp
  unfold shift
  constructor <;> linarith
def lhs (b : ℝ) (N p q r : ℕ) :=
  let x := ((p*q*r:ℕ):ℝ)/N
  4 * ((E:ℝ)*x*WindowWide.kernel b x)
set_option maxHeartbeats 1000000 in
lemma Checked.shifted (h : Checked C L H v) (hN : 0<N) (hb : 0<b) (hC : b≤C)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1) :
    lhs b N p q r ≤
    (let j := d-(bin p+bin q+bin r)
     let f := fun a => lerp (lane32 L) (lane32 H) a j
     f (shift p)+f (shift q)+f (shift r)+f (d-64*log N)) := by
  obtain ⟨hp₀,hp₁⟩ := shift_range hp
  obtain ⟨hq₀,hq₁⟩ := shift_range hq
  obtain ⟨hr₀,hr₁⟩ := shift_range hr
  have hpp := hp.pos
  have hqq := hq.pos
  have hrr := hr.pos
  let z := shift p+shift q+shift r+(d-64*log N)
  have h₀ : 0 ≤ z := by unfold z; linarith
  have h₁ : z ≤ 4 := by unfold z; linarith
  have he : 64*log (((p*q*r:ℕ):ℝ)/N) = ((bin p+bin q+bin r:ℕ):ℝ)+z-d := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    unfold z shift
    ring
  have hw := h.win (by positivity) hb hC h₀ h₁ he
  refine le_trans (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4)) ?_
  dsimp only [lerp,z]
  exact le_of_eq (by ring)
theorem Checked.total (h : Checked C L H v) (hN : 0<N) (hb : 0<b) (hC : b≤C)
    (hX : X.Bound Q) (hY : Y.Bound R) (hp : Above X.S X.y) (hq : Above Y.S Y.y)
    (hL : lane32 L 0 = 0) (hH : lane32 H 0 = 0)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1) :
    tri X Y Y (lhs b N) ≤
      (budget Q R (lane32 L) (lane32 H) (d-X.y-Y.y-Y.y):ℝ) := by
  refine le_trans ?_ (tri_cost hX hY hL hH _ shift (fun p h => shift_range (hp p h).1)
    (fun p h => shift_range (hq p h).1) (d-64*log N) ⟨sub_nonneg.mpr hi,by linarith⟩)
  refine tri_mono fun p h₁ q h₂ r h₃ => ?_
  obtain ⟨hp,h₁⟩ := hp p h₁
  obtain ⟨hq',h₂⟩ := hq q h₂
  obtain ⟨hr,h₃⟩ := hq r h₃
  have hu := h.shifted hN hb hC hp hq' hr hi hl
  have he : d-X.y-Y.y-Y.y-X.offset p-Y.offset q-Y.offset r = d-(bin p+bin q+bin r) := by
    unfold Source.offset
    omega
  unfold part
  rw [he]
  exact hu
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideBilling -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Finset
def lb := lane32 lo35
def ub := lane32 hi35
def qF := qs.fast 561
def rF := rs.fast 561
def top (f g : ℕ → ℕ) (i : ℕ) := max (f i) (g i)
def rr := top (rF (rF lb)) (rF (rF ub))
def rq := top (rF (qF lb)) (rF (qF ub))
def quote (k : ℕ) := qF rr k + 3*rF rq k
def Suitable :=
  qs.Ready 561 lb ∧ qs.Ready 561 ub ∧ rs.Ready 561 lb ∧ rs.Ready 561 ub ∧
  rs.Ready 561 (qF lb) ∧ rs.Ready 561 (qF ub) ∧
  rs.Ready 561 (rF lb) ∧ rs.Ready 561 (rF ub) ∧
  qs.Ready 561 rr ∧ rs.Ready 561 rq
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 65536 in
theorem feasible : Suitable := by
  unfold Suitable Grid.Ready
  decide +kernel
theorem quote_eq {k : ℕ} (hk : k<561) :
    budget qs rs lb ub k = quote k := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := feasible
  have xl : Align 561 lb lb := Align.same _ _
  have xu : Align 561 ub ub := Align.same _ _
  have hq : Align 561 (qs.run (fun t => max (rs.run (rs.run lb) t) (rs.run (rs.run ub) t)))
      (qF rr) :=
    ((((xl.run c).run g).sup ((xu.run d).run h)).run i)
  have hr : Align 561 (rs.run (fun t => max (rs.run (qs.run lb) t) (rs.run (qs.run ub) t)))
      (rF rq) :=
    ((((xl.run a).run e).sup ((xu.run b).run f)).run j)
  exact congrArg₂ Nat.add (hq k hk) (congrArg (3 * ·) (hr k hk))
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideShortWeights -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Real Finset ChenLoghat ChenLoghat.WindowWide.Space
variable {N p i k : ℕ}
def boost (p : ℕ) : ℝ := if p ≤ 41 then ((p:ℝ)-1)/((p:ℝ)-2) else 1
def shorts (N : ℕ) : Source :=
  ⟨Blend.shortPrimes N (53/16) (632/64),212,fun p => (E:ℝ)*boost p/p,by
    intro p hp
    have hl : 28 ≤ (p:ℝ) := by exact_mod_cast (short35 N p hp).2.1
    refine div_nonneg (mul_nonneg E_pos.le ?_) (Nat.cast_nonneg _)
    unfold boost
    split
    · exact div_nonneg (by linarith) (by linarith)
    exact zero_le_one⟩
lemma short_spec (hp : p ∈ (shorts N).S) : p.Prime ∧ 212≤bin p ∧ bin p<632 := by
  obtain ⟨hn,hh,_⟩ := mem_filter.mp hp
  obtain ⟨_,hp,hz⟩ := mem_filter.mp hn
  have hl := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0<(p:ℝ))).mpr hz
  have hu := bin_log hp
  have ht : (212:ℝ) < (bin p:ℝ)+1 := by linarith only [hl,hu.2]
  have ht' : (bin p:ℝ) < 632 := by linarith only [hh,hu.1]
  exact ⟨hp,Nat.le_of_lt_succ (by exact_mod_cast ht),by exact_mod_cast ht'⟩
lemma den_pos (i : ℕ) : 0 < den i := by unfold den; split_ifs <;> decide
lemma gate {k u n p : ℕ} (hp : p.Prime) (hk : u ≤ bin p)
    (he : (n:ℝ) ≤ exp ((u:ℝ)/64)) (hl : k=n+1) : k ≤ p := by
  have hx : (u:ℝ) ≤ bin p := by exact_mod_cast hk
  have hn : (n:ℝ) < p := he.trans_lt ((exp_le_exp.mpr (by linarith)).trans_lt (bin_exp hp).1)
  rw [hl]
  exact_mod_cast hn
lemma tiny_primes (hp : p.Prime) (hl : 28≤p) (hu : p≤41) :
    p=29 ∨ p=31 ∨ p=37 ∨ p=41 := by
  have h : ∀ a : Fin 42, (a.val).Prime → 28 ≤ a.val →
      a.val=29 ∨ a.val=31 ∨ a.val=37 ∨ a.val=41 := by decide +kernel
  exact h ⟨p,by omega⟩ hp hl
lemma boost_le (hp : p.Prime) (hl : 28 ≤ p) :
    boost p ≤ ((den (bin p):ℝ)+1)/(den (bin p):ℝ) := by
  have hd : (0:ℝ) < den (bin p) := by exact_mod_cast den_pos _
  rw [boost,le_div_iff₀ hd]
  split
  · rename_i hu
    have h₀ : 216 ≤ bin p → 30 ≤ p := fun hh =>
      gate hp hh (interval_low (k:=4) (n:=29) (by decide) (by decide +kernel)) rfl
    have h₁ : 220 ≤ bin p → 32 ≤ p := fun hh =>
      gate hp hh (interval_low (k:=4) (n:=31) (by decide) (by decide +kernel)) rfl
    have h₂ : 232 ≤ bin p → 38 ≤ p := fun hh =>
      gate hp hh (interval_low (k:=5) (n:=37) (by decide) (by decide +kernel)) rfl
    have hp' := tiny_primes hp hl hu
    have hs : den (bin p) + 2 ≤ p := by unfold den; split_ifs <;> omega
    have hs' : (den (bin p):ℝ)+2 ≤ p := by exact_mod_cast hs
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<(p:ℝ)-2)]
    nlinarith
  simp
lemma boost_off (hp : p.Prime) (hh : 238 ≤ bin p) : boost p = 1 := by
  have hu : 42 ≤ p :=
    gate hp hh (interval_low (k:=5) (n:=41) (by decide) (by decide +kernel)) rfl
  rw [boost,ite_eq_right (by omega : ¬ p ≤ 41)]
lemma rate_round (k : ℕ) (hu : k<238) :
    raw k * (den k+1) ≤ shortCoeff k * den k := by
  rw [shortCoeff,ite_eq_right (by omega : ¬ 632 ≤ k),ite_eq_left hu]
  unfold den
  split_ifs <;> omega
lemma weighted (hg : 212+i<632) {w : ℝ} (hw : 0≤w)
    (h : ∀ p ∈ group (shorts N).S 212 i, boost p ≤ w) :
    (shorts N).value i ≤ (raw (212+i):ℝ)*w := by
  have h₀ : Above (shorts N).S 212 :=
    fun _ hp => ⟨(short_spec hp).1,(short_spec hp).2.1⟩
  have hr := mass_bound (by omega) (by omega : 212+i<834) h₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hw)
  rw [mass,sum_mul,sum_mul]
  refine sum_le_sum fun p hp => ?_
  change (E:ℝ)*boost p/p ≤ _
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h p hp) E_pos.le)
    (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
theorem short_bound (N : ℕ) : (shorts N).Bound qs := by
  refine Source.bound_point ?_
  intro i
  change (shorts N).value i ≤ (shortCoeff (212+i):ℝ)
  have h₀ : Above (shorts N).S 212 :=
    fun _ hp => ⟨(short_spec hp).1,(short_spec hp).2.1⟩
  by_cases hg : 632 ≤ 212+i
  · have hn : group (shorts N).S 212 i = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      have hb := (group_spec h₀ hp).2
      have ht := (short_spec (mem_filter.mp hp).1).2.2
      omega
    rw [Source.value,show (shorts N).y = 212 from rfl,hn,sum_empty]
    positivity
  have ht := lt_of_not_ge hg
  by_cases hs : 212+i<238
  · have hd : (0:ℝ) < den (212+i) := by exact_mod_cast den_pos _
    refine (weighted (N:=N) ht (w:=((den (212+i):ℝ)+1)/(den (212+i):ℝ))
      (by positivity) ?_).trans ?_
    · intro p hp
      obtain ⟨hp',hh⟩ := group_spec h₀ hp
      rw [←hh]
      exact boost_le hp' (short35 N p (mem_filter.mp hp).1).2.1
    · rw [←mul_div_assoc,div_le_iff₀ hd]
      exact_mod_cast rate_round _ hs
  rw [shortCoeff,ite_eq_right hg,ite_eq_right hs]
  refine le_trans (weighted (N:=N) ht zero_le_one ?_) (by rw [mul_one])
  intro p hp
  obtain ⟨hp,hh⟩ := group_spec h₀ hp
  exact (boost_off hp (by omega)).le
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WideLong35 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
open Real Finset ChenLoghat SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {K a b k : ℕ} {s : Finset ℕ} {c : Cell}
set_option maxHeartbeats 1800000 in
theorem range_bound35 (G : GRH) (hs : Above s K) (hK : 1042 ≤ K+a) (h : a ≤ b) :
    (∑ i ∈ Ico a b, mass s K i) ≤ (∑ i ∈ Ico a b, (price (K+i):ℝ)) + 4300000 := by
  have hl : (1042:ℝ) ≤ K+a := by exact_mod_cast hK
  have hb : (a:ℝ) ≤ b := by exact_mod_cast h
  have hu : 1042/64 ≤ ((K:ℝ)+a)/64 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hv : ((K:ℝ)+a)/64 ≤ ((K:ℝ)+b)/64 := by linarith
  rw [mass_range hs]
  have hh' : (3400:ℝ) ≤ exp (1042/64/2) := by
    have hr := WindowWide.Space.interval_low (u:=521) (n:=3400) (k:=11)
      (by decide) (by decide +kernel)
    norm_num at hr ⊢
    exact hr
  have hh := SignedReflection.Reciprocal.S09.t2_thresholds G (by linarith) hv
    (by norm_num) (by norm_num) hu (hu.trans hv) (by norm_num) (by norm_num) hh' hh'
    (s.filter (fun p => bin p-K ∈ Ico a b)) (by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_Ico.mp he
      obtain ⟨hp,hy⟩ := hs p hp
      have h₁ : (K:ℝ)+a ≤ bin p := by exact_mod_cast (by omega : K+a ≤ bin p)
      have h₂ : (bin p:ℝ)+1 ≤ K+(b:ℝ) := by exact_mod_cast (by omega : bin p+1 ≤ K+b)
      exact ⟨hp,(exp_le_exp.mpr (by linarith)).trans (bin_exp hp).1.le,
        (bin_exp hp).2.trans (exp_le_exp.mpr (by linarith))⟩)
  apply (mul_le_mul_of_nonneg_right hh E_pos.le).trans
  have hu' : ((K:ℝ)+a)/64 ≠ 0 := by linarith
  have hv' : ((K:ℝ)+b)/64 ≠ 0 := by linarith
  rw [Real.log_div hv' hu',add_mul]
  exact add_le_add (price_sum (by omega : 0 < K+a) h) (by norm_num [E])
def longs (c : Cell) : Source :=
  ⟨c.long,734,fun p => (E:ℝ) * c.G (log p) / p,
    fun _ _ => div_nonneg (mul_nonneg E_pos.le (c.G_bounds _).1) (Nat.cast_nonneg _)⟩
lemma long_low (h : Wing.Profile c) {i : ℕ} (hi : i < 308) :
    (longs c).value i ≤ (longCoeff (734+i):ℝ) := by
  have ht : 734+i<1042 := by omega
  have hs : Above c.long 734 := fun _ hp => Wing.profile_long h hp
  have hu := supply (by omega) ht (group c.long 734 i) (fun _ hp => group_spec hs hp)
  have hl : rawEx (734+i)*Wing.frac i ≤ longCoeff (734+i)*44 := by
    rw [longCoeff,ite_eq_left ht,show 734+i-734=i by omega]
    unfold Wing.frac
    omega
  have hl' := (Nat.cast_le (α:=ℝ)).mpr hl
  push_cast at hl'
  change ∑ p ∈ group c.long 734 i, (E:ℝ)*c.G (log p)/p ≤ _
  calc
    _ ≤ (∑ p ∈ group c.long 734 i, 1/(p:ℝ)) * E * ((Wing.frac i:ℝ)/44) := by
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hb⟩ := group_spec hs hp
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Wing.ramp_le h hp hb) E_pos.le) (Nat.cast_nonneg _)).trans
        (le_of_eq (by ring))
    _ ≤ rawEx (734+i) * ((Wing.frac i:ℝ)/44) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ E_pos).mp hu) (by positivity)
    _ ≤ _ := by linarith only [hl']
lemma long_le (i : ℕ) : (longs c).value i ≤ mass c.long 734 i := by
  rw [mass,sum_mul]
  refine sum_le_sum fun p _ => ?_
  change (E:ℝ)*c.G (log p)/p ≤ _
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right E_pos.le (c.G_bounds _).2) (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
theorem long_bound (G : GRH) (h : Wing.Profile c) : (longs c).Bound rs := by
  refine Source.bound_split (fun _ hi => long_low h hi) ?_
  intro a b ha hab
  change 308 ≤ a at ha
  have hs : Above c.long 734 := fun _ hp => Wing.profile_long h hp
  refine (sum_le_sum fun i _ => long_le i).trans ((range_bound35 G hs (by omega) hab).trans ?_)
  change _ ≤ (∑ i ∈ Ico a b, (longCoeff (734+i):ℝ)) + (↑(4300000:ℕ):ℝ)
  rw [Nat.cast_ofNat]
  refine le_of_eq (congrArg (· + (4300000:ℝ)) (sum_congr rfl fun i hi => ?_))
  have := (mem_Ico.mp hi).1
  rw [longCoeff,ite_eq_right (by omega : ¬ 734+i < 1042)]
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- WidePrices -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam
def price35 (i : ℕ) : ℕ :=
  lane32 0x000345e4000343750003410500033e9400033c23000339b00003373d000334ca0003325500032fe000032d6a00032af30003287c000326040003238b0003211100031e9600031c1b0003199f00031723000314a50003122700030fa900030d2900030aa900030828000305a700030324000300a10002fe1e0002fb990002f9150002f68f0002f4090002f1820002eefb0002ec730002e9ea0002e7610002e4d70002e24d0002dfc20002dd370002daab0002d81f0002d5930002d3060002d0780002cdea0002cb5c0002c8ce0002c63f0002c3b00002c1200002be910002bc010002b9710002b6e10002b4500002b1c00002af2f0002ac9f0002aa0e0002a77d i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem prices_ok : ∀ i : Fin 64,
    3 * (2177+i.val) * Beam.quote (497+i.val) * 1000000 ≤ 8*64*E^4 * price35 i.val := by
  decide +kernel
set_option maxRecDepth 32768 in
lemma price_bound {d : ℕ} (hd : 2177 ≤ d) (hd' : d ≤ 2240) :
    3*d*budget qs rs lb ub (d-212-734-734)*1000000 ≤ 8*64*E^4 * price35 (d-2177) := by
  have h := prices_ok ⟨d-2177,by omega⟩
  simp only [show 2177+(d-2177)=d by omega,show 497+(d-2177)=d-212-734-734 by omega] at h
  rw [quote_eq (by omega)]
  exact h
end ChenLoghat.WindowWide
end
end

/- WidePrimary35 -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Beam
variable {N d : ℕ}
set_option maxHeartbeats 960000 in
lemma to_tri (N : ℕ) (c : Cell) (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (53/16) (632/64),
    μ q = if q≤41 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    4*(E:ℝ)^4/N * (∑ q ∈ Blend.shortPrimes N (53/16) (632/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) =
    tri (shorts N) (longs c) (longs c) (Beam.lhs c.b N) := by
  simp only [tri,shorts,longs,Blend.flow1,mul_sum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Space.short35 N p hp).1.pos
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (mem_filter.mp hq).2.1.pos
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (mem_filter.mp hr).2.1.pos
  rw [show μ p = boost p from hμ p hp]
  unfold Beam.lhs
  push_cast
  field_simp
lemma normalized {b N X : ℝ} {f e m d : ℕ} (he : (0:ℝ)<e) (hb : 0≤b)
    (hd : b≤(d:ℝ)/64) (hx : 4*(e:ℝ)^4/N*X ≤ f)
    (h : 3*d*f*1000000 ≤ 8*64*e^4*m) :
    1.5*b/N*X ≤ (m:ℝ)/1000000 := by
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at h'
  calc
    _ = 3*b/(8*(e:ℝ)^4)*(4*(e:ℝ)^4/N*X) := by field_simp;ring
    _ ≤ 3*b/(8*(e:ℝ)^4)*f := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ 3*((d:ℝ)/64)/(8*(e:ℝ)^4)*f := by gcongr
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h']
theorem primary35_row (g : GRH) (hN : 0 < N) (c : Cell)
    (hy : c.Y = 778/64) (hh : c.h = 44/64)
    (hd : 2177 ≤ d) (hd' : d ≤ 2240) (hb : c.b ≤ (d:ℝ)/64)
    (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1)
    (μ : ℕ → ℝ) (hμ : ∀ q ∈ Blend.shortPrimes N (53/16) (632/64),
        μ q = if q≤41 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (53/16) (632/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤
        (price35 (d-2177):ℝ)/1000000 := by
  have hd₁ : (d:ℝ) ≤ 2240 := by exact_mod_cast hd'
  have hp : Wing.Profile c := ⟨hy,hh,by linarith⟩
  refine normalized E_pos c.bpos.le hb ?_ (price_bound hd hd')
  rw [to_tri N c μ hμ]
  exact checked35.total hN c.bpos (by norm_num;exact hp.upper) (short_bound N)
    (long_bound g hp) (fun _ h => ⟨(short_spec h).1,(short_spec h).2.1⟩)
    (fun _ h => Wing.profile_long hp h) (by decide +kernel) (by decide +kernel) hi hl
theorem primary35 (g : GRH) (hN : 0<N) (c : Cell) (hy : c.Y=778/64)
    (hh : c.h=44/64) (hb : c.b≤35)
    (hi : 64*log N≤2240) (hl : (2240:ℝ) ≤ 64*log N+1) (μ : ℕ → ℝ)
    (hμ : ∀ q ∈ Blend.shortPrimes N (53/16) (632/64),
        μ q = if q≤41 then ((q:ℝ)-1)/((q:ℝ)-2) else 1) :
    1.5*c.b/N * (∑ q ∈ Blend.shortPrimes N (53/16) (632/64),
      μ q * Blend.flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) ≤ 0.214500 := by
  have h := primary35_row g hN c hy hh (d:=2240) (by decide) le_rfl
    (by norm_num; exact hb) (by norm_cast) (by norm_cast) μ hμ
  rw [show price35 (2240-2177) = 214500 by decide +kernel] at h
  exact h.trans (by norm_num)
end ChenLoghat.WindowWide
end
end

/- LoghatFrameBoard35 -/
section
noncomputable section
namespace Second.Frames.Window.Proof35
open Finset Real ChenLoghat.WindowWide SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro.Joint.Beam (tiny_primes)
variable {N q : ℕ}
lemma ps_ok (p : ℕ) (hp : p ∈ ps) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ 41 ∧ p ∉ small.toFinset := by
  change p ∈ [41,37,31,29,23,19,17,13] at hp
  simp only [List.mem_cons,
    List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> decide +kernel
lemma ps_min (p : ℕ) (hp : p ∈ ps) : 3 ≤ p := (ps_ok p hp).2.1
def board (c : Cell) : Board where
  window := c
  origin := 53/16
  endpoint := 632/64
  gain := fun q => min 1 (adjust ps q / (28/27))
  valid q := ⟨le_min zero_le_one
    (div_nonneg (zero_le_one.trans (adjust_at_least ps_min q)) (by norm_num)),min_le_left _ _⟩
theorem zstart (c : Cell) : 2 ≤ (board c).z :=
  (by norm_num : (2:ℝ) ≤ 27).trans Space.lower35
theorem zupper (c : Cell) : (board c).z < 28 := by
  have h := Space.interval_high (u:=212) (n:=28) (k:=5)
    (by decide) (by decide) (by decide +kernel)
  norm_num at h
  exact h
lemma mask_nat (p : ℕ) : p ∈ inside++small ↔ p.Prime ∧ 3≤p ∧ p<28 := by
  have h : ∀ a : Fin 28, a.val ∈ inside++small ↔ a.val.Prime ∧ 3≤a.val := by decide +kernel
  by_cases hp : p < 28
  · exact (h ⟨p,hp⟩).trans (by simp only [hp,and_true])
  change p ∈ [23,19,17,13,11,7,5,3] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,
    or_false]
  omega
theorem frame (c : Cell) : ChenLoghat.Wide.Frame (board c).z (inside++small) := by
  refine ⟨(zupper c).le.trans (by norm_num),by decide +kernel,?_⟩
  intro p
  rw [mask_nat]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro hp
    have hu : p ≤ 27 := by omega
    exact (show (p:ℝ) ≤ 27 by exact_mod_cast hu).trans Space.lower35
  · intro hp
    exact_mod_cast hp.trans_lt (zupper c)
theorem npos (hl : 34 ≤ log N) : 0 < N := by
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,log_zero] at hl
  norm_num at hl
theorem short_adjust (c : Cell) (hq : q ∈ (board c).short N) :
    adjust ps q = if q ≤ 41 then ((q:ℝ)-1)/((q:ℝ)-2) else 1 := by
  rw [adjust]
  obtain ⟨hp,hl,_⟩ := Space.short35 N q hq
  have hi : q ∈ ps ↔ q ≤ 41 := by
    refine ⟨fun h => (ps_ok _ h).2.2.1,fun h => ?_⟩
    rcases tiny_primes hp hl h with h|h|h|h <;> subst q <;> decide +kernel
  simp only [hi]
theorem short_gain (c : Cell) (hq : q ∈ (board c).short N) :
    (28/27) * (board c).gain q = adjust ps q := by
  obtain ⟨hp,hl,_⟩ := Space.short35 N q hq
  have hmin : 29 ≤ q := by
    by_cases h : q≤41
    · have := tiny_primes hp hl h
      omega
    omega
  have hmin' : (29:ℝ) ≤ q := by exact_mod_cast hmin
  have hu : adjust ps q ≤ 28/27 :=
    adjust_bound ps_min (by norm_num) (fun _ => by linarith only [hmin'])
  change (28/27)*min 1 (adjust ps q/(28/27)) = _
  rw [min_eq_right ((div_le_one (by norm_num : (0:ℝ)<28/27)).mpr hu)]
  ring
theorem setup (hl : 34 ≤ log N) (c : Cell) (hy : c.Y=778/64) (hh : c.h=44/64) :
    Setup (board c) N small.toFinset ps 41 (28/27) := by
  refine ⟨by decide +kernel,ps_ok,?_,?_,?_,by norm_num,fun _ hq => short_gain c hq⟩
  · intro p hp
    have hm := ((frame c).exact_mask p).mp
      (List.mem_append_right _ (List.mem_toFinset.mp hp))
    have ht : p < 28 := by exact_mod_cast hm.2.2.trans_lt (zupper c)
    exact ⟨hm.1,hm.2.1,by omega,hm.2.2⟩
  · change (↑(41:ℕ):ℝ) ≤ exp (c.Y-c.h)
    rw [hy,hh]
    norm_num
    exact (by norm_num : (41:ℝ) ≤ 19438).trans
      (Space.at35.1.trans (exp_le_exp.mpr (by norm_num)))
  · have hN : (0:ℝ)<N := by exact_mod_cast npos hl
    have h : (164:ℝ) ≤ N := (by norm_num : (164:ℝ) ≤ 19438).trans
      (Space.at35.1.trans ((exp_le_exp.mpr (by linarith only [hl])).trans_eq (exp_log hN)))
    exact_mod_cast h
end Second.Frames.Window.Proof35
end
end

/- LoghatFrameBoard35Price -/
section
noncomputable section
namespace Second.Frames.Window.Proof35
open Finset Real ChenLoghat.WindowWide SpectralChen.Intervals.Rows.Ordered
open ChenLoghat.Blend (flow1 shadow)
open SpectralChen.Intervals.Fourier (mass spacing)
open SignedReflection.Targets
open Second.Early ShortBesselRow
variable {N d : ℕ}
open SpectralChen.Resolvent (v g)
theorem to_base : small.toFinset = shortBase := by decide +kernel
theorem v_in_exact : v inside = 595/768 := by norm_num [v,g,inside]
theorem v_out_exact : v outside = 1131/1280 := by norm_num [v,g,outside]
theorem v_in : 0.774739 ≤ v inside := by rw [v_in_exact]; norm_num
theorem v_out : 0.8 ≤ v outside := by rw [v_out_exact]; norm_num
lemma principal_eq (c : Cell) (N : ℕ) :
    28/27*((board c).L N (fun _ => 1)/((N:ℝ)/6)) =
    1.5*c.b/N * (∑ q ∈ (board c).short N,
      adjust ps q * flow1 c q (fun m => kernel c.b ((m:ℝ)/N))) := by
  rw [Board.expand,sum_div,mul_sum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [←short_gain c hp]
  change 28/27*((board c).gain p * flow1 c p (shadow c N (fun _ => 1))/((N:ℝ)/6)) = _
  simp only [ChenLoghat.Blend.flow1,ChenLoghat.Blend.shadow,mul_one,mul_sum,sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring
theorem primary (g : GRH) (hN : 0<N) (c : Cell)
    (hy : c.Y=778/64) (hh : c.h=44/64) (hd : 2177≤d) (hd' : d≤2240)
    (hb : c.b ≤ (d:ℝ)/64) (hi : 64*log N ≤ d) (hl : (d:ℝ) ≤ 64*log N+1) :
    28/27*((board c).L N (fun _ => 1)/((N:ℝ)/6)) ≤ (price35 (d-2177):ℝ)/1000000 := by
  rw [principal_eq]
  exact primary35_row g hN c hy hh hd hd' hb hi hl (adjust ps)
    (fun _ hq => short_adjust (N:=N) c hq)
theorem datum_H : (datum.H:ℝ) = 0.3006 := by norm_num [ShortBesselRow.H,datum]
theorem datum_C : (datum.C:ℝ) = 0.9024 := by norm_num [C,datum]
theorem datum_S : (datum.S:ℝ) = 1.052986 := by norm_num [S,datum]
theorem datum_T : (datum.T:ℝ) = 0.26108 := by norm_num [T,datum]
theorem endpoint (c : Cell) : (board c).endpoint = (datum.endLog:ℝ) := by
  change 632/64 = (datum.endLog:ℝ)
  norm_num [endLog,datum]
theorem control (g : GRH) (c : Cell) (hy : c.Y=778/64) (hh : c.h=44/64)
    (hv : c.hi≤20.61925) (h : c.Y≤c.U) (d : ℕ) :
    (board c).T5 d (datum.H:ℝ) (datum.C:ℝ) := by
  rw [datum_H,datum_C]
  exact c.wide_T5_35 g hy hh hv h d
theorem mass_le (c : Cell) (N : ℕ) : mass ((board c).short N) ≤ (datum.S:ℝ) := by
  rw [datum_S]
  exact short35_mass N
theorem spacing_le (c : Cell) (N : ℕ) :
    spacing ((board c).short N) (board c).Q ≤ (datum.T:ℝ)*exp (board c).endpoint := by
  rw [datum_T]
  exact short35_spacing N
end Second.Frames.Window.Proof35
end
end

/- LoghatFrameShort -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Rows
open ChenLoghat (inactiveMark rho)
open ChenLoghat.Blend (flow1 shortPrimes)
open ChenLoghat.WindowWide (price35)
open SignedReflection.Targets (GRH)
namespace Proof35
variable {d : ℕ} {w : Cell}
set_option maxHeartbeats 2100000 in
structure Band (N d : ℕ) : Prop where
  start : 2225 ≤ d
  stop : d ≤ 2240
  lo : (d:ℝ) ≤ 64*log N + 1
  hi : 64*log N ≤ d
set_option maxHeartbeats 2100000 in
def due (N d : ℕ) := limit N ((price35 (d-2177):ℝ)/1000000)
namespace Band
variable (x : Band N d)
include x
set_option maxHeartbeats 2100000 in
theorem logs : 34.75 ≤ log N ∧ log N ≤ 35 := by
  have a : (2225:ℝ) ≤ d := by exact_mod_cast x.start
  have b : (d:ℝ) ≤ 2240 := by exact_mod_cast x.stop
  constructor <;> linarith only [a,b,x.lo,x.hi]
set_option maxHeartbeats 2100000 in
theorem size : 28 ≤ N := by
  have hlog : 34 ≤ log N := by linarith only [x.logs.1]
  have he := add_one_le_exp (34:ℝ)
  have ha := exp_le_exp.mpr hlog
  rw [exp_log (by have := npos hlog; positivity)] at ha
  exact_mod_cast (show (28:ℝ) ≤ N by linarith only [he,ha])
set_option maxHeartbeats 2100000 in
theorem short_bound (g : GRH) (hy : w.Y = 778/64) (hh : w.h = 44/64)
    (hv : w.hi ≤ 20.61925) (hY : w.Y ≤ w.U) (hb : w.b ≤ (d:ℝ)/64)
    (hp : due N d ≤ 0.4) :
    (∑ q ∈ (board w).short N, flow1 w q (bill (board w) N small.toFinset ps q)) ≤
      B .first N (exp (53/16)) * (due N d + inactiveMark N outside.toFinset/2) := by
  have hl : 34 ≤ log N := by linarith only [x.logs.1]
  have hn := npos hl
  have hu : (board w).b ≤ 35 := by
    change w.b ≤ 35
    have hd : (d:ℝ) ≤ 2240 := by exact_mod_cast x.stop
    linarith only [hd,hb]
  have ht := setup hl w hy hh
  have hf := known_shelf certified hn (zstart w) (le_refl _)
    (control g w hy hh hv hY) (mass_le w N) (spacing_le w N)
  have ham := primary g hn w hy hh (le_trans (by decide) x.start) x.stop hb x.hi x.lo
  have hcost := funded (by positivity)
    (show Setup (board w) N shortBase ps 41 (28/27) by rw [to_base] at ht; exact ht)
    (endpoint w) hu v_in hf ham
  rw [← to_base] at hcost
  have hm : 2*due N d ≤ SpectralChen.Resolvent.v outside := by linarith only [hp,v_out]
  exact calibrated (le_trans (by decide) x.size) ht (frame w) hm hcost
set_option maxHeartbeats 2100000 in
def pane (x : Band N d) : Cell where
  Z := 2.912
  Y := 778/64
  b := (d:ℝ)/64
  h := 44/64
  hpos := by norm_num
  bmin := by
    have h : (2225:ℝ) ≤ d := by exact_mod_cast x.start
    linarith
  zy := by norm_num
end Band
end Proof35
end Second.Frames.Window
end
end

/- LoghatFrameTriple -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open SpectralChen.Intervals.Rows
open ChenLoghat (inactiveMark)
open ChenLoghat.Blend (charge ramp Region wing moment)
open SignedReflection.Targets (GRH)
namespace Proof35
variable {d : ℕ}
set_option maxHeartbeats 2100000 in
def high (d : ℕ) : ℕ :=
  if d ≤ 2228 then 2748605 else if d ≤ 2232 then 3138657 else
    if d ≤ 2236 then 3557558 else 4005027
set_option maxHeartbeats 2100000 in
def reflected (N d : ℕ) := due N d + (high d:ℝ)/1000000000
namespace Band
variable (x : Band N d)
set_option maxHeartbeats 2100000 in
theorem upper : x.pane.b ≤ 35 := by
  have hh : (d:ℝ) ≤ 2240 := by exact_mod_cast x.stop
  change (d:ℝ)/64 ≤ 35
  linarith
set_option maxHeartbeats 2100000 in
theorem control_ok : x.pane.hi ≤ 20.61925 ∧ x.pane.Y ≤ x.pane.U := by
  have h₀ : (2225:ℝ) ≤ d := by exact_mod_cast x.start
  have h₁ : (d:ℝ) ≤ 2240 := by exact_mod_cast x.stop
  simp only [Cell.hi,Cell.U,pane]
  constructor <;> linarith
set_option maxHeartbeats 2100000 in
theorem zone : Region x.pane N (53/16) (832/64) := by
  constructor
  · change log N ≤ (d:ℝ)/64
    linarith only [x.hi]
  · norm_num [pane]
  · have h₁ : (d:ℝ) ≤ 2240 := by exact_mod_cast x.stop
    simp only [pane]
    linarith
  · norm_num [pane]
set_option maxHeartbeats 2100000 in
theorem tail :
    ChenLoghat.Blend.moment x.pane N (wing N (53/16) (632/64) (832/64))
      (SignedReflection.Reciprocal.Micro.test N) ≤
      (high d:ℝ)/1000000000 * B .first N (exp (53/16)) := by
  have hl : 34 ≤ log N := by linarith only [x.logs.1]
  unfold high
  split
  · rename_i h
    have he : (d:ℝ) ≤ 2228 := by exact_mod_cast h
    simp only [Nat.cast_ofNat]
    convert ChenLoghat.Blend.high35_2228 (v:=832/64) (Z:=53/16) (c:=x.pane) x.size hl (by linarith only [he,x.hi]) le_rfl rfl rfl x.upper using 1; norm_num
  split
  · rename_i h
    have he : (d:ℝ) ≤ 2232 := by exact_mod_cast h
    simp only [Nat.cast_ofNat]
    convert ChenLoghat.Blend.high35_2232 (v:=832/64) (Z:=53/16) (c:=x.pane) x.size hl (by linarith only [he,x.hi]) le_rfl rfl rfl x.upper using 1; norm_num
  split
  · rename_i h
    have he : (d:ℝ) ≤ 2236 := by exact_mod_cast h
    simp only [Nat.cast_ofNat]
    convert ChenLoghat.Blend.high35_2236 (v:=832/64) (Z:=53/16) (c:=x.pane) x.size hl (by linarith only [he,x.hi]) le_rfl rfl rfl x.upper using 1; norm_num
  simp only [Nat.cast_ofNat]
  convert ChenLoghat.Blend.high35_2240 (v:=832/64) (Z:=53/16) (c:=x.pane) x.size hl (by linarith only [x.logs.2]) le_rfl rfl rfl x.upper using 1; norm_num
set_option maxHeartbeats 2100000 in
theorem triple (g : GRH) (hp : due N d ≤ 0.4) :
    charge N (exp (53/16)) (ramp x.pane) ≤
      B .first N (exp (53/16)) * (reflected N d + inactiveMark N {29,31,37,41}/2) := by
  have hl : 34 ≤ log N := by linarith only [x.logs.1]
  have setup₁ := setup hl x.pane rfl rfl
  have h₀ := x.zone.local_split
    (w:=632/64) (K:=bill (board x.pane) N small.toFinset ps)
    (by norm_num) (fun q _ n => setup₁.bill_nonneg q n)
    (fun _ ht _ hq _ hr _ hs => setup₁.covers x.zone.upper ht hq hr hs)
    (ChenLoghat.Blend.high35_target x.size _)
  have charge₁ := x.short_bound (w:=x.pane) g rfl rfl x.control_ok.1
    x.control_ok.2 le_rfl hp
  have hP : outside.toFinset = {29,31,37,41} := by decide +kernel
  rw [hP] at charge₁
  refine h₀.trans ((add_le_add charge₁ x.tail).trans_eq ?_)
  unfold reflected
  ring
end Band
end Proof35
end Second.Frames.Window
end
end

/- LoghatFrameBudget -/
section
noncomputable section
namespace Second.Frames.Window
open Finset Real
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (g g_pos)
open ChenLoghat.Wide.Mixed (poly poly_zero poly_sandwich main)
open scoped Classical
variable {p q n m N : ℕ} {s : Finset ℕ} {P : List ℕ} {c : Board}
open ChenLoghat.WindowWide (price35)
open ChenLoghat (rho)
open SpectralChen.Resolvent.Finite
namespace Proof35
set_option maxHeartbeats 2100000 in
def pay (d : ℕ) := 88985 * price35 (d-2177) + 100 * high d
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 65536 in
theorem checked : (List.range' 2225 16).all (fun d =>
    decide (pay d ≤ 28501300000 ∧
      349942800000000000*prec ≤ (28501300000-pay d)*lower (d-1) 128)) = true := by decide +kernel
namespace Band
variable {d : ℕ} (x : Band N d)
include x
set_option maxHeartbeats 2100000 in
theorem budget : 477398*rho N + reflected N d ≤ 0.285013 := by
  have hd := x.start
  have hu := x.stop
  have hm : d ∈ List.range' 2225 16 := by simp; omega
  have h := List.all_eq_true.mp checked d hm
  simp only [decide_eq_true_eq] at h
  have h₁ := inverse_bound (a:=d-1) (b:=128) (by decide) h.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(d-1:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith only [x.lo]
  have hn := x.size
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub h.1] at h₁
  unfold pay at h₁
  push_cast at h₁
  unfold reflected due limit
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 349942800000000000),h₁]
set_option maxHeartbeats 2100000 in
theorem under : due N d ≤ 0.4 := by
  have ha : 0 ≤ rho N := by unfold rho; positivity
  have h := x.budget
  unfold reflected at h
  linarith only [h,ha,Nat.cast_nonneg (α:=ℝ) (high d)]
end Band
end Proof35
end Second.Frames.Window
end
end

/- LoghatUpper35 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open Wide (z53)
open Second.Frames.Window.Proof35 (Band reflected)
open SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 1200000 in
theorem upper35 {d : ℕ} (x : Band N d) (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hA := Wide.gross53 he (by linarith only [x.logs.1] : 27 ≤ log N)
  have hn : 4 ≤ N := le_trans (by decide) x.size
  have hB := Wide.ordinary35B Wide.Allowance.good34 hn x.logs.1 x.logs.2 x.pane rfl rfl
  have hC := x.triple ChenTent.lines x.under
  change Blend.charge N z53 (Blend.ramp x.pane) ≤
    B .first N z53 * (reflected N d + inactiveMark N {29,31,37,41}/2) at hC
  have hE := mul_le_mul_of_nonneg_left x.budget (B_pos hn .first z53).le
  have hY : x.pane.Y - x.pane.h = 734/64 := by
    change (778:ℝ)/64 - 44/64 = 734/64
    norm_num
  have hg := Blend.ramp_gate x.pane (by rw [hY];norm_num)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcut : 1 ≤ z53 ∧ z53 ≤ exp (x.pane.Y-x.pane.h) ∧
      3*(N:ℝ)/4 ≤ z53*exp (x.pane.Y-x.pane.h)^3 := by
    rw [hY]
    refine ⟨by linarith only [Wide.z53_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    apply le_trans (show 3*(N:ℝ)/4 ≤ N by linarith only [hp])
    rw [z53,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [x.logs.2]
  apply Blend.of_net (δ:=0.0074) (κ:=0.68) hg (by omega) (by linarith only [x.logs.1])
    (by norm_num) (by linarith only [x.logs.2]) hcut _ (by norm_num) (Wide.density53 N)
    (by linarith only [x.logs.1])
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatTop35 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open Second.Frames.Window.Proof35 (Band)
set_option maxHeartbeats 1200000 in
theorem effective35top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 35) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  let d := max 2225 ⌈64*log N⌉₊
  have hd : Band N d := by
    constructor
    · exact le_max_left _ _
    · refine max_le (by decide) (Nat.ceil_le.mpr ?_)
      norm_num
      linarith only [hu]
    · unfold d
      rw [Nat.cast_max]
      refine max_le ?_ (Nat.ceil_lt_add_one (by linarith only [hl] : 0 ≤ 64*log N)).le
      norm_num
      linarith only [hl]
    exact (Nat.le_ceil (64*log N)).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact upper35 hd he
end ChenLoghat
end
end

/- S03Final16 -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Sharp
open Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
variable {z y d w v H N n i K : ℕ} {c : Cell}
set_option maxHeartbeats 1800000 in
theorem Frame.reflection (h : Frame c z y d K n w v H)
    {C M : ℝ} (hM : 0 ≤ M) (hn : 28 ≤ N)
    (hu : c.b ≤ K) (hl : log N ≤ c.b) (hh : Within N d)
    (hv : C * ((score N:ℝ)/15) ≤ V N c.z)
    (hp : c.b/4 * ((Cmp.unit:ℝ)/E^4) * total z (d-z-2*y+1) H ≤ M * C/6) :
    Cell.hTripleWeight N c.z c.y ≤ M * B .first N c.z := by
  refine (c.qTest h.checked.1 hn hu hl).trans ?_
  rw [Cell.qL_eq]
  refine (mul_le_mul_of_nonneg_left (h.net hh) (by have := c.bpos; positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hp
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ M*(N:ℝ)/6)
  change _ ≤ M*((N:ℝ)*V N c.z/6)
  linarith only [h₁,h₂]
lemma size28_sharp (hn : 4 ≤ N) (ha : 21 ≤ log N) : 28 ≤ N := by
  by_contra! h
  have h₁ := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2^5 by exact_mod_cast (by omega : N ≤ 2^5))
  rw [log_pow] at h₁
  push_cast at h₁
  linarith only [h₁,ha,Real.log_two_lt_d9]
theorem price16 (hi : i < 16) :
    (cell16 i).b/4*((Cmp.unit:ℝ)/E^4)*total 152 (d16 i-152-2*436+1) J436 ≤
      ((ChenLoghat.bounds i:ℝ)/1000000) * 0.3125 / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr (paid16 ⟨i,hi⟩)
  dsimp only at hp
  push_cast at hp
  have he := E_pos
  rw [←d16_eq i] at hp
  field_simp
  linarith only [hp]
end SignedReflection.Reciprocal.Micro.Joint.Sharp
namespace ChenLoghat
open Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal.Micro SignedReflection.Reciprocal.Micro.Joint
open SignedReflection.Reciprocal.Micro.Joint.Sharp
theorem reflected16 {N i : ℕ} (hn : 4 ≤ N) (hi : i < 16)
    (hl : 21+(i:ℝ)/16 ≤ log N) (hu : log N ≤ 21+((i:ℝ)+1)/16) :
    (∑ p ∈ rows .first N (exp (38/16)), ChenLoghat.weight N p * triples (exp (109/16)) (N-p) / 2) ≤
      ((bounds i:ℝ)/1000000) * B .first N (exp (38/16)) := by
  have hv := vbase_lower N (i:=38) (by decide)
  have hv' : 0.3125 * ((score N:ℝ)/15) ≤ V N (cell16 i).z := by
    rw [mul_div_assoc _ (score N:ℝ) 15] at hv
    norm_num [vbase,Cell.z,cell16] at hv ⊢
    exact hv
  have hh : Within N (d16 i) := by
    constructor
    · rw [←d16_eq]
      dsimp [cell16]
      linarith
    · rw [←d16_eq]
      dsimp [cell16]
      linarith
    · omega
  have hc : (cell16 i).b ≤ (↑(22:ℕ):ℝ) := by
    dsimp [cell16]
    linarith [show (i:ℝ) ≤ 15 by exact_mod_cast (by omega : i ≤ 15)]
  have hn' := size28_sharp hn (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  exact (frame16 hi).reflection (by positivity) hn' hc hu hh hv' (price16 hi)
end ChenLoghat
end
end

/- LoghatSettle -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Prices (Y₀)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts : (List.range 16).all (fun j =>
    decide (bounds j ≤ 389100 ∧
      6408000000*prec ≤ (389100-bounds j)*lower (336+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price (hi : i < 16) (hl : 21+(i:ℝ)/16 ≤ log N) :
    1068 * rho N + (bounds i:ℝ)/1000000 ≤ 0.3891 := by
  have hh := List.all_eq_true.mp accounts i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=336+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(336+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6408000000),h₁]
set_option maxHeartbeats 1200000 in
lemma index16 {x : ℝ} (x₀ : ℝ) (hl : x₀ ≤ x) (hu : x ≤ x₀ + 1) :
    ∃ i : ℕ, i < 16 ∧ x₀ + (i:ℝ)/16 ≤ x ∧ x ≤ x₀ + ((i:ℝ)+1)/16 := by
  let j := ⌊16*(x-x₀)⌋₊
  have h₁ : (j:ℝ) ≤ 16*(x-x₀) := Nat.floor_le (by linarith)
  have h₂ : 16*(x-x₀) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases h : j < 16
  · exact ⟨j,h,by linarith,by linarith⟩
  · have h₃ : (16:ℝ) ≤ j := by exact_mod_cast not_lt.mp h
    exact ⟨15,by decide,by norm_num;linarith,by norm_num;linarith⟩
set_option maxHeartbeats 1200000 in
theorem effective22 (N : ℕ) (he : Even N) (hl : 21 ≤ log N) (hu : log N ≤ 22) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hn : 4 ≤ N := le_trans (by decide) (start_size hl)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 21 hl (by linarith only [hu])
  have hA := gross_lower he hl
  have hB := Prices.ordinary hn he hl hu
  have hC := reflected16 hn hi h₁ h₂
  have hD := closing_price hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first Z₀).le
  have hcut : 1 ≤ Z₀ ∧ Z₀ ≤ Y₀ ∧ (N:ℝ) ≤ Z₀*Y₀^3 := by
    refine ⟨by linarith only [cut_size.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [Z₀,Y₀,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.0087) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (density N) (by linarith only [hl])
  change hTriple N Z₀ Y₀ ≤ ((bounds i:ℝ)/1000000)*B .first N Z₀ at hC
  change hDebit N Z₀ Y₀ ≤ B .first N Z₀ * (0.6022 + rho N * 1055) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle23 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y23 z40)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts23 : (List.range 16).all (fun j =>
    decide (bounds23 j ≤ 387200 ∧
      11490000000*prec ≤ (387200-bounds23 j)*lower (352+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price23 (hi : i < 16) (hl : 22+(i:ℝ)/16 ≤ log N) :
    1915 * rho N + (bounds23 i:ℝ)/1000000 ≤ 0.3872 := by
  have hh := List.all_eq_true.mp accounts23 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=352+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(352+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 11490000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective23 (N : ℕ) (he : Even N) (hl : 22 ≤ log N) (hu : log N ≤ 23) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 22 hl (by linarith only [hu])
  have hA := Wide.gross40 he hL
  have hB := Wide.ordinary23 hn he hl hu
  have hC := reflected23 hn hi h₁ h₂
  have hD := closing_price23 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z40).le
  have hcut : 1 ≤ z40 ∧ z40 ≤ y23 ∧ (N:ℝ) ≤ z40*y23^3 := by
    refine ⟨by linarith only [Wide.z40_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z40,y23,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.0092) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density40 N) (by linarith only [hl])
  change hTriple N z40 y23 ≤ ((bounds23 i:ℝ)/1000000)*B .first N z40 at hC
  change hDebit N z40 y23 ≤ B .first N z40 * (0.6036 + rho N * 1884) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle24 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y24 z40)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts24 : (List.range 16).all (fun j =>
    decide (bounds24 j ≤ 373900 ∧
      17052000000*prec ≤ (373900-bounds24 j)*lower (368+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price24 (hi : i < 16) (hl : 23+(i:ℝ)/16 ≤ log N) :
    2842 * rho N + (bounds24 i:ℝ)/1000000 ≤ 0.3739 := by
  have hh := List.all_eq_true.mp accounts24 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=368+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(368+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 17052000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective24 (N : ℕ) (he : Even N) (hl : 23 ≤ log N) (hu : log N ≤ 24) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 23 hl (by linarith only [hu])
  have hA := Wide.gross40 he hL
  have hB := Wide.ordinary24 hn he hl hu
  have hC := reflected24 hn hi h₁ h₂
  have hD := closing_price24 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z40).le
  have hcut : 1 ≤ z40 ∧ z40 ≤ y24 ∧ (N:ℝ) ≤ z40*y24^3 := by
    refine ⟨by linarith only [Wide.z40_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z40,y24,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.0088) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density40 N) (by linarith only [hl])
  change hTriple N z40 y24 ≤ ((bounds24 i:ℝ)/1000000)*B .first N z40 at hC
  change hDebit N z40 y24 ≤ B .first N z40 * (0.6173 + rho N * 2811) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end
