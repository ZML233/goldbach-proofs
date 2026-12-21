import Mathlib
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate.Tally

/- The integer certificates bound each cell separately in units of 10^(-23).
   On the middle branch the variable (x-1)/(x+1) lies in [0,1/3].
   The upper polynomial used here has a nonnegative derivative gap on this interval. -/
open Finset
namespace TwinLog7
noncomputable section
def poly (t : ℝ) := 2*(t+t^3/3+t^5/5+t^7/7+t^9/9+9*t^11/88)
def dif (t : ℝ) := poly t - (Real.log (1+t) - Real.log (1-t))
def slope (t : ℝ) := (1-9*t^2)*t^10/(4*(1-t)*(1+t))
lemma tangent (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/3)) : HasDerivAt dif (slope x) x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hn : 0 < 1-x := by linarith [hx.2]
  have h := hasDerivAt_id' x
  have a := (((((h.add ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)).add
    ((h.pow 7).div_const 7)).add ((h.pow 9).div_const 9)).add
    (((h.pow 11).const_mul 9).div_const 88)).const_mul 2
  have g := ((h.const_add 1).log hp.ne').sub ((h.const_sub 1).log hn.ne')
  convert a.sub g using 1
  · rfl
  unfold slope
  field_simp
  ring

lemma price (t : ℝ) (h : 0 ≤ t) (h' : t ≤ 1/3) :
    Real.log ((1+t)/(1-t)) ≤ poly t := by
  have H : MonotoneOn dif (Set.Icc 0 (1/3)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Icc _ _)
    · exact fun x hx => (tangent x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (tangent x (interior_subset hx)).hasDerivWithinAt
    intro x hx
    obtain ⟨h0,h1⟩ := Set.mem_Icc.mp (interior_subset hx)
    have ht : 0 ≤ 1 - 9*x^2 := by nlinarith
    have hm : 0 < 1-x := by linarith
    unfold slope
    positivity
  have hp : 0 < 1+t := by linarith
  have hn : 0 < 1-t := by linarith
  rw [Real.log_div hp.ne' hn.ne']
  have y := H (show (0:ℝ) ∈ Set.Icc 0 (1/3) by norm_num) ⟨h,h'⟩ h
  rw [show dif 0 = 0 by simp [dif,poly],dif] at y
  exact sub_nonneg.mp y

lemma pq (x y : ℕ) (hy : 0 < y) :
    1 + poly ((x:ℝ)/y) = (P x y : ℝ)/Q y := by
  unfold poly P Q
  push_cast
  field_simp
  ring

lemma middle (i d : ℕ) (hd : 0 < d) (h : 2*d ≤ i) (k : i+1 ≤ 3*d) :
    1 + Real.log (((i:ℝ)+1-d)/d) ≤ (P (i+1-2*d) (i+1):ℝ)/Q (i+1) := by
  rw [← pq _ _ (by omega),Nat.cast_sub (by omega : 2*d ≤ i+1)]
  push_cast
  have h' : (2:ℝ)*d ≤ i := by exact_mod_cast h
  have k' : (i:ℝ)+1 ≤ 3*d := by exact_mod_cast k
  let t := ((i:ℝ)+1-2*d)/(i+1)
  have h0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have h1 : t ≤ 1/3 := (div_le_iff₀ (by positivity : (0:ℝ) < i+1)).mpr (by linarith)
  have e : ((i:ℝ)+1-d)/d = (1+t)/(1-t) := by
    rw [eq_div_iff (by linarith : 1-t≠0)]
    unfold t
    field_simp
    ring
  rw [e]
  exact add_le_add_right (price _ h0 h1) _

end

noncomputable section

def rho (i d : ℕ) : ℝ :=
  let top : ℝ := 71/(125*(d:ℝ))
  if i+1 ≤ 2*d then 1/(i:ℝ)
  else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
  else max (1/(i:ℝ)) top

lemma rho_le {i d : ℕ} (hi : 0 < i) (hd : 0 < d) :
    0 ≤ rho i d ∧ rho i d ≤ (up i d:ℝ)/(dn i d:ℝ) ∧ 0 < dn i d := by
  have hp : 0 < Q (i+1) := by unfold Q; positivity
  unfold rho up dn
  dsimp only
  split
  · exact ⟨by positivity, by simp, hi⟩
  split
  · rename_i he
    obtain ⟨h,k⟩ := he
    have hx : (2:ℝ)*d ≤ i := by exact_mod_cast h
    have hh := Real.log_nonneg (show (1:ℝ) ≤ ((i:ℝ)+1-d)/d from
      (le_div_iff₀ (by positivity)).mpr (by linarith))
    refine ⟨le_min (by positivity) (by positivity),?_,by positivity⟩
    rw [Nat.cast_min,le_div_iff₀ (by positivity)]
    apply le_min
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq ?_
      push_cast
      field_simp
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
      have hmid := (le_div_iff₀ (by positivity : (0:ℝ) < Q (i+1))).mp (middle i d hd h k)
      simp only [Nat.cast_mul,Nat.cast_ofNat]
      calc
        _ = 125*(d:ℝ)*((1+Real.log (((i:ℝ)+1-d)/d))*Q (i+1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmid (by positivity)
  · refine ⟨le_max_of_le_left (by positivity),?_,by positivity⟩
    rw [Nat.cast_max,le_div_iff₀ (by positivity),max_mul_of_nonneg _ _ (by positivity)]
    push_cast
    exact le_of_eq (congrArg₂ max (by field_simp) (by field_simp))

def ink (C K : ℝ) (S : ℕ → ℝ) (i j : ℕ) (a b : ℕ) :=
  let u := ((j:ℝ)+a)/7200
  let v := ((i:ℝ)+b)/7200
  |(u-C)*(v-C)-S j*(v-1/3)-S i*(u-1/3)-K|

lemma corner_eq (c k s t i j a b : ℕ) (S : ℕ → ℝ)
    (C K : ℝ) (hc : C = (c:ℝ)/36000) (hk : (C^2-K)*(51840000*1000000000) = k)
    (hi : 2400 ≤ i) (hj : 2400 ≤ j)
    (hs : S i = ((s:ℝ)-shift)/(scale*7200)) (ht : S j = ((t:ℝ)-shift)/(scale*7200)) :
    ink C K S i j a b = (corner c k s t (j+a) (i+b) : ℝ)/(scale*51840000) := by
  have aux (x y : ℕ) : (((x-y)+(y-x) : ℕ):ℝ) = |(x:ℝ)-y| := by
    rcases le_total x y with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  unfold ink corner
  dsimp only
  rw [hs,ht,aux,← abs_of_pos (by norm_num [scale] : 0 < (scale:ℝ)*51840000),← abs_div]
  congr 1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 2400 ≤ i+b),
    Nat.cast_sub (by omega : 2400 ≤ j+a),Nat.cast_ofNat,scale,shift]
  rw [← hk,hc]
  ring

end

noncomputable section
def cell (C K : ℝ) (S : ℕ → ℝ) (i j : ℕ) : ℝ :=
  let A := 7200-2*(j+1)
  let B := 7200-2*(i+1)
  let corners := ∑ a ∈ range 2, ∑ b ∈ range 2, ink C K S i j a b
  6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))

lemma rounded (n d : ℕ) (hd : 0 < d) :
    (n:ℝ)/(d:ℝ) ≤ (((n+d-1)/d:ℕ):ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have h := Nat.lt_div_mul_add (a := n+d-1) hd
  exact_mod_cast (show n ≤ (n+d-1)/d*d by omega)

lemma cell_le (b c k i j : ℕ) (S : ℕ → ℝ)
    (C K : ℝ) (hc : C = (c:ℝ)/36000) (hk : (C^2-K)*(51840000*1000000000) = k)
    (hi : 2400 ≤ i) (hi' : i < 3420)
    (hj : 2400 ≤ j) (hj' : j < 3420)
    (hs : S i = ((stair b c i:ℝ)-shift)/(scale*7200))
    (ht : S j = ((stair b c j:ℝ)-shift)/(scale*7200)) :
    cell C K S i j ≤ (term b c k i j:ℝ) / prec := by
  let A := 7198-2*j
  let B := 7198-2*i
  have ha : 0 < A := by unfold A; omega
  have hb : 0 < B := by unfold B; omega
  obtain ⟨ni,ei,di⟩ := rho_le (i:=i) (by omega) ha
  obtain ⟨nj,ej,dj⟩ := rho_le (i:=j) (by omega) hb
  have hd : 0 < den i j := by
    change 0 < 125*scale*dn i A*dn j B*A^2*(if i=j then 2 else 1)
    unfold scale
    split <;> positivity
  have cc : (∑ a ∈ range 2, ∑ r ∈ range 2, ink C K S i j a r) =
      (total b c k i j:ℝ)/(scale*51840000) := by
    simp only [sum_range_succ,sum_range_zero,zero_add,corner_eq c k _ _ i j _ _ S C K hc hk hi hj hs ht]
    simp only [total,Nat.cast_add,add_zero,← add_div]
  refine le_trans (b := (num b c k i j:ℝ)/den i j/prec) ?_
    (div_le_div_of_nonneg_right (rounded _ _ hd) (Nat.cast_nonneg _))
  unfold cell
  dsimp only
  rw [show 7200-2*(j+1) = A by unfold A; omega,show 7200-2*(i+1) = B by unfold B;omega,cc]
  have nw : 0 ≤ (total b c k i j:ℝ)/(scale*51840000) := by positivity
  have np : 0 ≤ (A:ℝ)^2*(if i=j then (2:ℝ) else 1) := by split <;> positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left ei (by positivity)) ej nj (by positivity)) np).trans_eq ?_
  change _ = (↑(426*total b c k i j*up i A*up j B*prec : ℕ):ℝ)/
    (↑(125*scale*dn i A*dn j B*A^2*(if i=j then 2 else 1):ℕ):ℝ) / prec
  have pr : (prec:ℝ) ≠ 0 := by norm_num [prec]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ite,Nat.cast_one,Nat.cast_ofNat]
  rw [mul_div_assoc,div_right_comm _ _ (prec:ℝ),mul_div_cancel_right₀ _ pr]
  ring

end

noncomputable section

def mark (r t : ℝ) := max (1/3+2/7200) (min (9/20) (1/3+r*(t-1/3)))
def height (r C : ℝ) (i : ℕ) : ℝ :=
  let t := ((i:ℝ)+1)/7200
  let m := mark r t
  10^9*7200*(t-C)*(m-C)/(m-1/3)
def step (r C : ℝ) (i : ℕ) : ℝ :=
  if 8*(i+1) ≥ 3*7200 then 0 else (⌊height r C i⌋:ℝ)/(10^9*7200)
lemma stair_floor (r : ℝ) (x y d : ℕ) (hd : 0 < d)
    (hy : y ≤ x) (eq : (x:ℝ) - y = (r+shift)*d) :
    (⌊r⌋:ℝ) = (((x-y)/d:ℕ):ℝ) - shift := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let z := (x-y)/d
  have hz : ⌊r+(shift:ℝ)⌋ = (z:ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [Int.cast_natCast]
    constructor
    · apply le_of_mul_le_mul_right _ hd'
      rw [← eq,← Nat.cast_sub hy]
      exact_mod_cast Nat.div_mul_le_self (x-y) d
    apply lt_of_mul_lt_mul_right _ hd'.le
    rw [← eq,← Nat.cast_sub hy,mul_comm (_ + 1)]
    exact_mod_cast Nat.lt_mul_div_succ (x-y) hd
  rw [Int.floor_add_natCast] at hz
  rw [eq_sub_of_add_eq hz]
  push_cast
  rfl


lemma cap_eq (r : ℝ) (b i : ℕ) (hr : r = (b:ℝ)/2) (hi : 2400 ≤ i) :
    (cap b i : ℝ) = 14400 * mark r (((i:ℝ)+1)/7200) := by
  rw [cap,mark,Nat.cast_max,Nat.cast_min,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 14400),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 14400),hr]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 2400 ≤ i+1),Nat.cast_one,Nat.cast_ofNat]
  congr 2 <;> ring

lemma step_eq (b c i : ℕ) (r C : ℝ) (hr : r = (b:ℝ)/2) (hc : C = (c:ℝ)/36000)
    (hc1 : 14076 ≤ c) (hc2 : c ≤ 15408) (hi : 2400 ≤ i) :
    step r C i = ((stair b c i:ℝ) - shift) / (scale*7200) := by
  by_cases h : 2699 ≤ i
  · simp [step,stair,h,show 8*(i+1) ≥ 3*7200 by omega]
  have hlo : 4804 ≤ cap b i := le_max_left _ _
  have hhi : cap b i ≤ 6480 := max_le (by decide) (min_le_left _ _)
  have hd : 0 < 25*(cap b i-4800) := by omega
  have hy : scale*(c-5*(i+1))*(5*cap b i) ≤ shift*(25*(cap b i-4800)) := by
    unfold scale shift
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show c-5*(i+1) ≤ 3403 by omega))
      (Nat.mul_le_mul_left 5 hhi)).trans ?_
    omega
  rw [step,ite_eq_right (show ¬8*(i+1) ≥ 3*7200 by omega),stair,ite_eq_right h]
  dsimp only
  congr 1
  · refine stair_floor _ _ _ _ hd (hy.trans (Nat.le_add_right _ _)) ?_
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 4800 ≤ cap b i),
      Nat.cast_sub (by omega : 5*(i+1) ≤ c),Nat.cast_ofNat,Nat.cast_one,cap_eq r b i hr hi]
    have hh := (show (4804:ℝ) ≤ cap b i by exact_mod_cast hlo)
    rw [cap_eq r b i hr hi] at hh
    rw [height,hc]
    generalize mark r (((i:ℝ)+1)/7200) = z at hh ⊢
    have hne : z-1/3 ≠ 0 := by linarith
    norm_num only [shift,scale,Nat.cast_ofNat]
    field_simp [show z * 3 - 1 ≠ 0 by linarith, show 3*z-1 ≠ 0 by linarith, hne]
    ring
  · norm_num [scale]

end

noncomputable section
open scoped Classical

def band := Ico 2400 3420
def base := (band ×ˢ band).filter fun p => p.2 ≤ p.1
def live (keep : ℕ → ℕ → Prop) := base.filter fun p => keep p.1 p.2

lemma split_sum (keep : ℕ → ℕ → Prop) (f : ℕ → ℕ → ℕ) :
    (∑ p ∈ live keep, f p.1 p.2) =
      ∑ i ∈ band, ∑ j ∈ Ico 2400 (i+1), if keep i j then f i j else 0 := by
  unfold live base
  rw [sum_filter,sum_filter,sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  rw [band,mem_Ico] at hi
  ext j
  simp only [mem_filter,band,mem_Ico]
  omega

set_option maxRecDepth 10000 in
lemma grid (keep : ℕ → ℕ → Prop) (b c k L : ℕ) (r C K : ℝ)
    (hflag : ∀ i j, keep i j ↔ flag b i j = true)
    (hr : r = (b:ℝ)/2) (hc : C = (c:ℝ)/36000)
    (hc1 : 14076 ≤ c) (hc2 : c ≤ 15408)
    (hk : (C^2-K)*(51840000*1000000000) = k)
    (hv : acc (row b c k) 2400 1020 = L) :
    (∑ p ∈ live keep, cell C K (step r C) p.1 p.2) ≤ (L:ℝ)/prec := by
  have ht : (∑ p ∈ live keep, term b c k p.1 p.2) = L := by
    rw [split_sum]
    simp only [hflag]
    change (∑ i ∈ band, ∑ j ∈ Ico 2400 (i+1), part b c k i j) = L
    simp only [acc_Ico]
    change (∑ i ∈ Ico 2400 3420, row b c k i) = L
    rw [acc_Ico]
    exact hv
  rw [← ht,Nat.cast_sum,sum_div]
  refine sum_le_sum fun p hp => ?_
  simp only [live,base,band,mem_filter,mem_product,mem_Ico] at hp
  obtain ⟨hi,hj⟩ := hp.1.1
  exact cell_le b c k _ _ _ C K hc hk hi.1 hi.2 hj.1 hj.2
    (step_eq b c _ r C hr hc hc1 hc2 hi.1) (step_eq b c _ r C hr hc hc1 hc2 hj.1)

end

end TwinLog7
open TwinLog7

set_option maxRecDepth 10000 in
theorem Conjectures.TwinPrimes.OddtwinSpectralGridCertificate : (by
  classical
  exact
        let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 391/1000
    let k : ℝ := 1247157000031/4320000000000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(7/2)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let keep := fun i j : ℕ =>
      let N : ℕ := 7200
      let x := N-2*(j+1)
      ¬ (50*j ≥ 17*N ∧ 2*i+3*j>2*N ∧ 4*i+3*j>3*N ∧ 9*i+2*j>5*N ∧ N+2*j>3*(i+1)) ∧
      ¬ (4*x>N ∧ i+2*x>N) ∧ 7*j ≤ 3*N ∧ 2*i+5*j ≤ 3*N ∧ 5*i+2*j ≤ 3*N
    let live := grid.filter (fun p => keep p.1 p.2)
    let rho := fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
      else max (1/(i:ℝ)) top
    let cost : ℝ := ∑ x ∈ live,
      let i := x.1
      let j := x.2
      let A := 7200-2*(j+1)
      let B := 7200-2*(i+1)
      let w := fun (u v : ℝ) => |(u-c)*(v-c) - step j*(v-1/3) - step i*(u-1/3) - k|
      let corners := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, w (((j:ℝ)+a)/7200) (((i:ℝ)+b)/7200)
      6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))
    cost ≤ (383830131653603708912388797612005611726719152760548000000000 : ℝ) / 100000000000000000000000000000000000000000000000000000000000000) := by
  classical
  intro _grid C K _step keep _live _rho _cost
  have bits : ∀ i j, keep i j ↔ flag 7 i j = true := by
    intro i j
    simp [keep,flag,and_assoc,or_assoc]
    omega
  have hg := TwinLog7.grid keep 7 14076 7910385155999628 383829890857770984879 (7/2) C K bits
    (by norm_num) (by norm_num [C]) (by decide) (by decide) (by norm_num [C,K]) computed
  have eq : live keep = _live := by
    ext p
    simp only [live,base,band,_live,_grid,Finset.mem_filter]
  rw [eq] at hg
  unfold cell ink rho step height mark at hg
  exact le_trans hg (by norm_num [prec])
