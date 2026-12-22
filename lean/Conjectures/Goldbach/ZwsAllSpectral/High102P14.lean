import Conjectures.Goldbach.ZwsAllSpectral.High102P13

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
abbrev SpectralChen.highNaturalOdd (n : ℕ) : Prop := Odd n
namespace SpectralChen.Resolvent.Finite.Central4
section
open Central3 (Plan three_trace amplitude)
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
open Middle (other other_coprime rest mask_split)
section
variable {c : Cell} {N : ℕ} {P I J A K : List ℕ} {ξ t H S G m M w C key u : ℝ}
variable (h : MidInput c N P C M) (r : Plan c N P ξ t H S G m M)
include h r
set_option maxHeartbeats 5000000 in
theorem cost (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ u/2)
    {L : List ℕ} (hl : L.Nodup) (hL : L ⊆ A ++ I)
    {R : ℕ} (hc : R.Coprime L.prod) :
    |c.tL N (Cell.residue R L.prod) - c.tL N (Cell.reference L.prod)| / ((N:ℝ)/6) ≤
      kernel (spacedCell c) N H S u L.prod := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  have hsub := List.Subset.trans hL hs.subset
  have hpr := fun p hm => hp p (hL hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hl hL)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ u/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hl
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  exact kernel_T9 r.length h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc (r.long _) r.short r.height hb r.spacing
set_option maxHeartbeats 5000000 in
theorem product_cost (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J)
    (ht : log A.prod + log (I ++ K).prod ≤ u/2) (hK : K = [] ∨ K = [3]) :
    ProductBound N (restrictBy (tReflection c N - tReflectedRef c N P) (prefixMask N K))
      (A ++ I) (kernel (spacedCell c) N H S u) := by
  have hs : (A ++ I ++ K).Sublist (P ++ seven) := by
    rw [he,List.append_assoc]
    exact ha.append (List.Sublist.refl _)
  have hp := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hp p (List.mem_append_left _ (hl hm))).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  have hsub : L ⊆ A ++ (I ++ K) := by
    rw [← List.append_assoc]
    exact fun _ hm => List.mem_append_left _ (hl hm)
  have h₀ : |(tReflection c N - tReflectedRef c N P) (bits N L)| ≤ kernel (spacedCell c) N H S u L.prod := by
    have hs' : L ⊆ A ++ I ++ K := fun _ hm => List.mem_append_left _ (hl hm)
    rw [tReflected_trace h.nodup hd (List.Subset.trans hs' hs.subset)
      (fun p hm => hp p (hs' hm)) ha',abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
    exact cost h r he ha ht hd hsub hc
  rcases hK with rfl|rfl
  · simpa only [restrictBy_apply,prefixMask,one_mul] using h₀
  by_cases h3 : 3 ∣ N
  · simpa only [restrictBy_apply,prefixMask,extend,hit,ite_eq_left h3,sub_zero,one_mul]
      using h₀
  have h3' : 3 ∉ A ++ I := by
    have hnd := h.nodup.sublist hs
    exact fun hm => (List.nodup_append.mp hnd).2.2 3 hm 3 (by simp) rfl
  have hc3 := head_coprime Nat.prime_three (fun hL => h3' (hl hL))
    (fun p hm => hp p (List.mem_append_left _ (hl hm)))
  have hs' : 3::L ⊆ A ++ I ++ [3] := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hL
    · simp
    exact List.mem_append_left _ (hl hL)
  have hd' := List.nodup_cons.mpr ⟨show 3 ∉ L from fun hm => h3' (hl hm),hd⟩
  have hot : ∀ p ∈ 3::L, ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact ha' p hm
  rw [three_trace r.z3 h.support h.nodup hd' (List.Subset.trans hs' hs.subset)
    (fun p hm => hp p (hs' hm)) hot,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  have hk := cost h r he ha ht hd' (by rw [← List.append_assoc]; exact hs')
    (R:=other N L.prod) (by rw [List.prod_cons]; exact other_coprime h3 hc3 hc)
  rw [List.prod_cons] at hk
  exact hk.trans ((kernel_cost (spacedCell c) N S (c.bpos.le.trans r.height)
    (show 0 ≤ u by linarith only [ht,log_natCast_nonneg A.prod,
      log_natCast_nonneg (I ++ [3]).prod])).down 3 _ le_rfl)
end
section
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem bound {ξ H S G m u : ℝ} (r : Plan c N P ξ t H S G m M)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (tReflectedSample c N P key C) t w A k)
    (hl : log I.prod + (H-u)/2 ≤ k*w) :
    |value (tReflectedSample c N P key C) (M / 0.2814) I A| ≤
      2^(rest I).length / v I * debit H S G m u (k*w) := by
  have hA : A.Sublist (P ++ seven) := by rw [he]; exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have ht : log A.prod + log I.prod ≤ u/2 := by
    linarith only [hl,hk,r.time,r.within,r.height]
  have hH := c.bpos.le.trans r.height
  have hu : 0 ≤ u := by linarith only [ht, log_natCast_nonneg A.prod,log_natCast_nonneg I.prod]
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hs : ∃ K, (K = [] ∨ K = [3]) ∧ I = rest I ++ K := by
    unfold rest
    split
    · exact ⟨[3],Or.inr rfl,by assumption⟩
    · exact ⟨[],Or.inl rfl,by simp⟩
  obtain ⟨K,hK,he'⟩ := hs
  have hb := amplitude h (key:=key) r.length (product_cost h r (he.trans (congrArg (J ++ ·) he'))
    ha (u:=u) (by rw [← he']; exact ht) hK) (kernel_cost (spacedCell c) N S hH hu)
    (he.trans (congrArg (J ++ ·) he')) ha
  rw [← he'] at hb
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (kernel_payment (S:=S) h.positive hpos hH hu r.time r.positive r.lower r.gap hk)
    (by positivity : 0 ≤ 2^(rest I).length / v I))
  exact le_of_eq (by ring)
end
end
section
open Lanes
section
def assemble (f : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0, _, _, _ => (0, true)
  | n+1, k, x, y =>
    let p := f k (HMod.hMod x B) (HMod.hMod y B)
    let next := assemble f n (k+1) (x/B) (y/B)
    (p + B*next.1, decide (p < Lanes.guard) && next.2)
variable {f : ℕ → ℕ → ℕ → ℕ} {n k x y i : ℕ}
set_option maxHeartbeats 5000000 in
theorem assemble_at (h : (assemble f n k x y).2 = true) (hi : i < n) :
    lane (assemble f n k x y).1 i = f (k+i) (lane x i) (lane y i) ∧
    lane (assemble f n k x y).1 i < Lanes.guard := by
  induction n generalizing k x y i with
  | zero => omega
  | succ n ih =>
    simp only [assemble,Bool.and_eq_true,decide_eq_true_eq] at h
    have hs := h.1.trans guard_lt
    cases i with
    | zero =>
      simp only [assemble,lane_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs,Nat.add_zero]
      exact ⟨trivial,h.1⟩
    | succ i =>
      simp only [assemble,lane_succ,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hs,Nat.zero_add]
      rw [show k+i.succ = k+1+i by omega]
      exact ih h.2 (Nat.succ_lt_succ_iff.mp hi)
def bank (f : ℕ → ℕ → ℕ → ℕ) (n x y : ℕ) := (assemble f n 0 x y).1
def checks (f : ℕ → ℕ → ℕ → ℕ) (n x y : ℕ) := (assemble f n 0 x y).2
theorem bank_at (h : checks f n x y = true) (hi : i < n) :
    lane (bank f n x y) i = f i (lane x i) (lane y i) := by
  simpa only [bank,Nat.zero_add] using (assemble_at (k:=0) h hi).1
theorem bank_small (h : checks f n x y = true) : Small n (bank f n x y) :=
  fun _ hi => (assemble_at (k:=0) h hi).2
def newton (r t : ℕ) := ceilQuot (r+t*t) (2*t)
def upper (x y : ℕ) :=
  let r := x*x+y*y
  let a := newton r (x+y)
  let b := newton r a
  let c := newton r b
  if r ≤ c*c then c else x+y
theorem upper_sq (x y : ℕ) : x*x + y*y ≤ upper x y * upper x y := by
  unfold upper
  dsimp only
  split
  · assumption
  · nlinarith
noncomputable section
open Real
theorem hyp_upper (x y : ℕ) : hyp x y ≤ upper x y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [sq]
  exact_mod_cast upper_sq x y
theorem ceil_bound (x y : ℕ) (hy : 0 < y) :
    (x:ℝ)/y ≤ (ceilQuot x y:ℝ) := by
  have h : x ≤ ceilQuot x y * y := by
    unfold ceilQuot
    have := Nat.mod_add_div (x+(y-1)) y
    have := Nat.mod_lt (x+(y-1)) hy
    rw [mul_comm]
    omega
  rw [div_le_iff₀ (by positivity : (0:ℝ)<y)]
  exact_mod_cast h
end
end
section
open Middle (rest)
def poly (K u : ℕ) :=
  let x := max (8640*K) (2170*K+144*u)
  let y := 288*K
  2*(259*x^2 + 1296*x*y + 1884*y^2)
def time (z : OpeningGroup) (I : List ℕ) (k : ℕ) := z.H*z.K-2*(k-z.gate I)
def numerator (z : OpeningGroup) (I : List ℕ) (k : ℕ) :=
  let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
  2^i * vDen I * 100001 * 3 * z.H * S * poly z.K (time z I k)
def denominator (z : OpeningGroup) (I : List ℕ) :=
  vNum I * 100000 * 2 * z.m * (1000000000*z.K^2)
def digit (z : OpeningGroup) (I : List ℕ) (k x y : ℕ) :=
  ceilQuot (numerator z I k * upper (z.a*x) (z.b*y)) (denominator z I * expUnit)
noncomputable section
open Real
variable {z : OpeningGroup} {K n k x y : ℕ} {I : List ℕ}
set_option maxHeartbeats 5000000 in
theorem moment_poly (hk : 0 < K) (u : ℕ) :
    Central3.moment (u/(K:ℝ)) = (poly K u:ℝ)/(1000000000*K^2) := by
  have hK : 0 < (K:ℝ) := by positivity
  have hx : max 8640 (2170+144*((u:ℝ)/K)) =
      max (8640*(K:ℝ)) (2170*K+144*u)/K := by
    rw [show 2170+144*((u:ℝ)/K) = (2170*K+144*u)/K by field_simp]
    rcases le_total (8640*(K:ℝ)) (2170*K+144*u) with hh|hh
    · rw [max_eq_right hh,max_eq_right ((le_div_iff₀ hK).mpr hh)]
    · rw [max_eq_left hh,max_eq_left ((div_le_iff₀ hK).mpr hh)]
      field_simp
  unfold Central3.moment poly SpectralChen.Intervals.Rows.Ordered.Moment.price
  push_cast
  rw [hx]
  field_simp
  ring
def height (z : OpeningGroup) (I : List ℕ) (k : ℕ) := (time z I k:ℝ)/z.K
theorem time_credit (hk : 0 < z.K) (hg : z.gate I ≤ k)
    (hb : log I.prod ≤ z.gate I/(z.K:ℝ)) :
    log I.prod + ((z.H:ℝ)-height z I k)/2 ≤ k*(1/(z.K:ℝ)) := by
  have h₁ : (z.H:ℝ)*z.K ≤ time z I k + 2*((k:ℝ)-z.gate I) := by
    rw [← Nat.cast_sub hg]
    exact_mod_cast (show z.H*z.K ≤ time z I k + 2*(k-z.gate I) by unfold time; omega)
  have hK : 0 < (z.K:ℝ) := by positivity
  apply le_trans (add_le_add_left hb _)
  unfold height
  field_simp
  linarith only [h₁]
theorem factor_eq (hv : z.valid = true) (ho : ∀ p ∈ I, 3 ≤ p) (hk : 0 < z.K) (k : ℕ) :
    Central3.prefactor z.H (height z I k) (val z.m) I =
      (numerator z I k:ℝ)/(denominator z I:ℝ) := by
  have hm := (z.valid_spec hv).1
  obtain ⟨hn,hd,he⟩ := ratio ho
  have hS := scale_pos
  have hi : (if I = I.dropLast ++ [3] then I.dropLast.length else I.length) =
      (rest I).length := by simp [rest,apply_ite List.length]
  unfold Central3.prefactor height numerator denominator val
  rw [moment_poly hk,he]
  dsimp only
  rw [hi]
  push_cast
  field_simp
  ring
set_option maxHeartbeats 5000000 in
theorem hyp_price (hv : z.valid = true)
    (ht : Tables z.K z.n x y) (hk : k < z.n) :
    hyp (√(val z.W) * exp (-(k*(1/(z.K:ℝ)))))
      (√2 * exp (-((z.G:ℝ)/z.d + k*(1/(z.K:ℝ)))/2)) ≤
      (upper (z.a * lane x k) (z.b * lane y k):ℝ)/(S*expUnit) := by
  obtain ⟨_,hd,hW,hb,_⟩ := z.valid_spec hv
  have hs := scale_pos
  have hW' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
    have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hW
    unfold val
    field_simp
    exact hw
  have hx : √(val z.W) ≤ z.a/(S:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow]
    exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr hW'⟩
  obtain ⟨L,r,hK,hf⟩ := ht.main
  obtain ⟨_,ht'⟩ := ht.aux
  have h₁ : exp (-(k*(1/(z.K:ℝ)))) ≤ lane x k / (expUnit:ℝ) := by
    rw [hK,Nat.cast_mul,Nat.cast_ofNat,
      show -(k*(1/(2*(L:ℝ)))) = -(k*(1/(L:ℝ)))/2 by ring]
    exact hf.half hk
  have he := expUnit_pos
  have h₂ := ht'.half hk
  have h₃ := Finite.gap_factor hd le_rfl hb
  rw [show -((z.G:ℝ)/z.d + k*(1/(z.K:ℝ)))/2 =
    -((z.G:ℝ)/z.d)/2 + -(k*(1/(z.K:ℝ)))/2 by ring,exp_add,←mul_assoc]
  apply le_trans (hyp_mono (by positivity) (by positivity)
    (mul_le_mul hx h₁ (by positivity) (by positivity))
    (mul_le_mul h₃ h₂ (by positivity) (by positivity)))
  apply le_trans _ (div_le_div_of_nonneg_right
    (hyp_upper (z.a * lane x k) (z.b * lane y k)) (by positivity : 0 ≤ (S:ℝ)*expUnit))
  rw [div_eq_inv_mul (hyp _ _),mul_hyp (by positivity)]
  push_cast
  exact le_of_eq (by congr 1 <;> ring)
set_option maxHeartbeats 5000000 in
theorem digit_price (hv : z.valid = true) (ht : Tables z.K z.n x y)
    (ho : ∀ p ∈ I, 3 ≤ p) (hk : k < z.n) :
    2^(rest I).length / v I *
      debit z.H (val z.W) (z.G/z.d) (val z.m) (height z I k) (k*(1/(z.K:ℝ))) ≤
      val (digit z I k (lane x k) (lane y k)) := by
  have hs := scale_pos
  have he := expUnit_pos
  have hm := (z.valid_spec hv).1
  have hn := (ratio ho).1
  have hK := ht.pos
  have hd : 0 < denominator z I := by unfold denominator; positivity
  rw [debit,← mul_assoc]
  have hfac := factor_eq hv ho hK k
  unfold Central3.prefactor at hfac
  rw [hfac]
  apply le_trans (mul_le_mul_of_nonneg_left (hyp_price hv ht hk) (by positivity))
  apply le_trans _ (div_le_div_of_nonneg_right
    (ceil_bound (numerator z I k * upper (z.a * lane x k) (z.b * lane y k))
      (denominator z I * expUnit) (by unfold expUnit; positivity)) hs.le)
  push_cast
  exact le_of_eq (by ring)
end
end
end
section
open Lanes OpeningGroup
variable (z : OpeningGroup) (ref : Bool) (x y : ℕ)
def revise (I : List ℕ) (X : Pair) :=
  Lanes.head z.n (z.gate I) (bank (digit z I) z.n x y) X
def checkPrice (I : List ℕ) :=
  decide (I.prod*prec ≤ lower (z.gate I) z.K) && checks (digit z I) z.n x y
def replay : List ℕ → Pair
  | [] => revise z x y [] (Lanes.start z.n (capInt ref) (z.seed ref))
  | p::I =>
    let Y := z.next ref p (replay I)
    if p ≤ 19 then revise z x y (p::I) Y else Y
def initial := replay z ref (fast z.K z.n) (slow z.K z.n) opening
def check : List ℕ → Bool
  | [] => checkPrice z x y []
  | p::I =>
    check I && (replay z ref x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then checkPrice z x y (p::I) else true)
def verified :=
  check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening &&
    (initial z ref).check z.n && antiCheck z.n (initial z ref)
theorem antitone {z : OpeningGroup} {ref : Bool} {cap : ℝ}
    (h : verified z ref = true) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref)) :=
  anti_spec hc (Bool.and_eq_true _ _ |>.mp h).2
end
section
open Real Lanes
open OpeningGroup (capInt rate cap_le)
variable {z : OpeningGroup} {ref : Bool} {x y : ℕ}
    {D : Sample} {a t cap seed : ℝ} {L J I : List ℕ} {X : Pair}
structure Ready (z : OpeningGroup) (ref : Bool) (x y : ℕ) (D : Sample)
    (a t cap seed : ℝ) (L : List ℕ) : Prop where
  valid : z.valid = true
  tables : Tables z.K z.n x y
  coeff : 0 < a
  time : t ≤ z.H/2
  odd : ∀ p ∈ L, 3 ≤ p
  bound : Cap D a cap L
  pos : 0 ≤ cap
  top : cap ≤ val (capInt ref)
  seed_le : seed ≤ val (z.seed ref)
  start : Covers D a t (1/z.K) L [] (fun _ => (seed,cap))
  charge : ∀ {J I A k}, L = J ++ I → A.Sublist J → Finite.Fits D t (1/z.K) A k →
    k < z.n → z.gate I ≤ k → log I.prod ≤ (z.gate I:ℝ)/z.K →
    |value D a I A| ≤ val (digit z I k (lane x k) (lane y k))
namespace Ready
variable (h : Ready z ref x y D a t cap seed L)
include h
set_option maxHeartbeats 5000000 in
theorem update (he : L = J ++ I) (hx : X.wide z.n)
    (hc : Covers D a t (1/z.K) J I (view z.n cap X))
    (hp : checkPrice z x y I = true) :
    (revise z x y I X).wide z.n ∧
    Covers D a t (1/z.K) J I (view z.n cap (revise z x y I X)) := by
    simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at hp
    have hh {k : ℕ} (hk : k < z.n) :=
      lane_head hk hx (bank_small hp.2) (z.gate I)
    constructor
    · constructor
      · intro k hk
        rw [revise,(hh hk).1]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hx.1 k hk)
        · exact hx.1 k hk
      · intro k hk
        rw [revise,(hh hk).2]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hx.2 k hk)
        · exact hx.2 k hk
    intro T ha hact k hk
    have ho : ∀ p ∈ I, 3 ≤ p := fun p hm => h.odd p (by rw [he]; exact List.mem_append_right _ hm)
    have hp' : 0 < I.prod := by
      clear * - ho
      induction I with
      | nil => simp
      | cons p I ih =>
        have := ho p List.mem_cons_self
        rw [List.prod_cons]
        exact Nat.mul_pos (by omega) (ih fun p hm => ho p (List.mem_cons_of_mem _ hm))
    have hn : 0 ≤ D.logProduct T := by
      unfold Sample.logProduct
      apply add_nonneg (log_natCast_nonneg _)
      clear * - T
      induction T with
      | nil => simp
      | cons p T ih => simpa using add_nonneg (log_natCast_nonneg p) ih
    have hi := z.covers_range h.valid h.tables k
      (hk.trans ((sub_le_self _ hn).trans h.time))
    have hv := hc T ha hact k hk
    rw [view_at _ _ hi] at hv
    rw [revise,view_at _ _ hi,(hh hi).1,(hh hi).2]
    by_cases hj : z.gate I ≤ k
    · have hb := h.charge he ha hk hi hj (log_bound hp' h.tables.pos hp.1)
      rw [ite_eq_left hj,ite_eq_left hj,val_min,val_min,bank_at hp.2 hi]
      exact ⟨le_min hv.1 ((le_abs_self _).trans hb),le_min (hv.2.trans (min_le_left _ _))
        (le_min (hv.2.trans (min_le_right _ _)) ((neg_le_abs _).trans hb))⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact hv
set_option maxHeartbeats 5000000 in
theorem replay_ok (he : L = J ++ I) (hc : check z ref x y I = true) :
    Covers D a t (1/z.K) J I (view z.n cap (replay z ref x y I)) := by
  have hc' : capInt ref < lim := by cases ref <;> decide
  induction I generalizing J with
  | nil =>
    have hb : z.seed ref < lim := by
      obtain ⟨_,_,_,_,_,h₁,h₂⟩ := z.valid_spec h.valid
      cases ref
      · exact h₂
      · exact h₁
    have hx : (Lanes.start z.n (capInt ref) (z.seed ref)).bounded z.n :=
      ⟨fits_fill _ hb,fits_fill _ hc'⟩
    rw [List.append_nil] at he
    subst J
    exact (h.update (by simp) hx.wide
      (h.start.guards h.time (guards_start hc' hb h.top h.seed_le
        (z.covers_range h.valid h.tables))) hc).2
  | cons p I ih =>
    simp only [check,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := z.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid z.n h.pos (replay z ref x y I)
    obtain ⟨ha,hj⟩ := hr.bounds h.tables.pos
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hc' hr.upper h.top (z.covers_range h.valid h.tables) (z.shift p))
    rw [replay]
    split
    · rename_i hp
      rw [ite_eq_left hp] at hc
      exact (h.update he (step_wide hx hx.wide hc' hr.upper _) h₂ hc.2).2
    · exact h₂
end Ready
end
section
open Central3 (Plan)
open Lanes Real SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
variable {z : OpeningGroup} {P J : List ℕ} {N : ℕ} {t key ξ C M : ℝ} {c : Cell}
set_option maxHeartbeats 5000000 in
theorem reflected_plan (hv : z.valid = true)
    (htab : checkTables z.K z.n = true) (h : verified z true = true)
    (hs : MidInput c N P C M)
    (r : Plan c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (initial z true)) := by
  have hc := hs.finite_product_cap (key:=key)
  have hp : Ready z true (fast z.K z.n) (slow z.K z.n) (tReflectedSample c N P key C)
      (M/0.2814) t 1.007 (13*z.H) (P ++ seven) := by
    refine ⟨hv,tables_spec htab,hc.coeff,by linarith only [r.time,r.within,r.height],hc.odd,
      hc.cap_bound,by norm_num,OpeningGroup.cap_le true,(z.seed_val true).symm.le,
      hs.product_seed r.height,?_⟩
    intro K I A k he' ha hk hi hj hh
    have ho : ∀ p ∈ I, 3 ≤ p := fun p hm => hc.odd p (by rw [he']; exact List.mem_append_right _ hm)
    exact (bound hs r he' ha hk (time_credit (tables_spec htab).pos hj hh)).trans
      (digit_price hv (tables_spec htab) ho hi)
  simp only [verified,Bool.and_eq_true] at h
  exact hp.replay_ok he h.1.1
end
section
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.Clock (P)
open SignedReflection.Targets
open Real
def accept (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  validStream z.n (OpeningGroup.capInt ref) m z.K (initial z ref) (lengthTo z.K r)
def terminal (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  finish z.n (OpeningGroup.capInt ref) m z.K (initial z ref) r
def result (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  view z.n (limit ref) (terminal z ref m r)
variable {z : OpeningGroup} {ref : Bool} {r R m : ℕ} {Z t s : ℝ} {D : Sample}
theorem initial_bound (htab : checkTables z.K z.n = true) (hZ : 4.875 ≤ Z)
    (he : Z = (r:ℝ)/z.K) : firstBin z.K ≤ r := by
  have h := (tables_spec htab).pos
  have hk : (0:ℝ) < z.K := by positivity
  have hz : (153:ℝ)/32 ≤ (r:ℝ)/z.K := by linarith
  rw [div_le_div_iff₀ (by norm_num) hk] at hz
  have hh : z.K*153 ≤ r*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
  unfold firstBin
  exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])
set_option maxHeartbeats 5000000 in
theorem transfer (G : GRH) (hvalid : z.valid = true) (htab : checkTables z.K z.n = true)
    (hi : verified z ref = true)
    (hh : z.K ∣ 32) (hZ : 4.875 ≤ Z) (he : Z = (r:ℝ)/z.K)
    (ht : t ≤ z.H/2) (hv : accept z ref m R = true) (hle : r ≤ R)
    (hp : pays (extra z.K r) = true) (hs : 0 < s)
    (h0 : Covers D s t (1/z.K) (outerList Z) opening (view z.n (limit ref) (initial z ref)))
    (hc : Cap D s (limit ref) (P Z ++ seven)) :
    Covers D s t (1/z.K) [] (P Z ++ seven) (result z ref m r) := by
  have hT := tables_spec htab
  have hK := hT.pos
  have hR := initial_bound htab hZ he
  have hmax := z.covers_range hvalid hT
  have hce : OpeningGroup.capInt ref < lim := by cases ref <;> decide
  have hL := limit_nonneg ref
  have hl : lengthTo z.K r ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (OpeningGroup.cap_le ref) hmax hR hv hl hp
  have hodd : ∀ p ∈ P Z ++ seven, 3 ≤ p := fun _ h =>
    ((Intervals.Rows.Ordered.Grid.mem_P_base hZ).mp h).2.1
  have h' := Covers.guarded (J:=[]) (B:=outerList Z) h0 hs (Lanes.split_base hZ)
    hodd hc (view_valid _ hL _) (Central4.antitone hi hL)
    (fun p _ => shift_time hK p) (shift_sorted_base hZ _) hguard
    (transport_mass_base G hh hK hZ he hR) (by positivity) ht
  rw [← Lanes.split_base hZ] at h'
  exact h'
end
end SpectralChen.Resolvent.Finite.Central4
namespace SignedReflection.Reciprocal.S09.RootCell
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (b : Bool) : ℝ := if b then 1.00073 else 1.00090
def scaler (b : Bool) (N : ℕ) (c : Cell) := if b then scale105 N c else scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
def priceCode (b : Bool) (H : ℕ) :=
  if b then ChenTent.Late.Edge.priceCode H else ChenTent.Late.Edge99.priceCode H 23
def feeAt (b : Bool) (H : ℕ) : ℝ := priceCode b H / 100000
def allowance (b : Bool) : ℝ := (if b then (1301:ℕ) else 1240)/ (1000:ℝ)
lemma feeAt_pos (b : Bool) (H : ℕ) : 0.20 ≤ feeAt b H := by
  cases b
  · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
    exact ChenTent.Late.Edge99.feeAt_pos H (j:=23) (by decide)
  · simp only [feeAt,priceCode,ite_true]
    exact ChenTent.Late.Edge.feeAt_pos H
lemma fee_pos (b : Bool) (H : ℕ) : 0 < feeAt b H := lt_of_lt_of_le (by norm_num) (feeAt_pos b H)
variable {b : Bool}
structure Scene (b : Bool) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 99 ≤ log N
  limited : log N ≤ 119
  top : c.b = log N
  width : c.h = 1/64
  start : 0.091 * log N ≤ c.Z
  stop : c.Z ≤ 0.10 * log N
  zmin : 9.875 ≤ c.Z
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  small : b = false → log N ≤ 106 ∧ 290/3000 * log N ≤ c.Z
  high : b = true → 116 ≤ log N ∧ c.Z ≤ 0.092 * log N
namespace Scene
variable (d : Scene b N c ξ)
include d
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ allowance b := by
  have hu : log N / 3 ≤ c.Y := by linarith only [d.floor,d.width]
  cases b
  · exact (ChenTent.Late.Edge99.short_mass_290 G c d.top d.large d.zmin
      (d.small rfl).2 hu).trans (by norm_num [allowance])
  · exact (ChenTent.Late.Edge99.short_mass G c d.top d.large d.zmin
      d.start hu).trans (by norm_num [allowance])
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) {H : ℕ} (hh : log N ≤ H) : MidInput c N (P ξ) (scaler b N c) (feeAt b H) := by
  have hL := d.large
  have hn : 0 < N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [hL]); omega
  have hz : 9.875 ≤ c.Z := d.zmin
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],feeAt_pos b H,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · cases b
    · exact S09.scaleLow_pos G c hz N
    · exact S09.scale105_pos G c (by linarith only [d.start,(d.high rfl).1]) N
  · rw [mul_comm]
    cases b
    · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
      exact ChenTent.Late.Edge99.edge_price G hL (by linarith only [(d.small rfl).1]) hh c
        d.top hz (j:=23) (by decide) (by
          unfold ChenTent.Medium.edge ChenTent.Medium.num
          norm_num
          linarith only [(d.small rfl).2]) d.floor
    · simp only [feeAt,priceCode,ite_true]
      exact ChenTent.Late.Edge.edge_price G (by linarith only [(d.high rfl).1])
        (by linarith only [d.limited]) hh c d.top d.start d.floor
  · cases b
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
    · exact reflected_survival105 d.top.ge (by linarith only [d.start,(d.high rfl).1]) (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end
section
variable {b : Bool}
section
def ratioCode (b : Bool) : ℕ := if b then 100073 else 100090
lemma m_repr (b : Bool) (H : ℕ) : (priceCode b H:ℝ) = feeAt b H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : Bool) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  cases b <;> norm_num [ratioFee,ratioCode]
def discount (b : Bool) : ℝ := if b then 0.997583 else 0.99729
lemma discount_nonneg (b : Bool) : 0 ≤ discount b := by cases b <;> norm_num [discount]
lemma gain (d : Scene b N c ξ) : log N - 0.28768 ≤ discount b * c.b := by
  cases b
  · norm_num [discount]
    linarith only [d.top,(d.small rfl).1]
  · norm_num [discount]
    linarith only [d.top,d.limited]
set_option maxHeartbeats 5000000 in
lemma fee_weight {M A : ℝ} (d : Scene b N c ξ) (G : GRH) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    discount b * (scaler b N c * v (P ξ ++ seven) * M * (1+A) / V N c.z) ≤
      ratioFee b*M*c.Z/ξ*(1+A) := by
  have hz : 9.875 ≤ c.Z := d.zmin
  have hξ := d.above
  have hp : 0 ≤ M*c.Z/ξ*(1+A) := by
    have hx : 0 ≤ ξ := by linarith
    have hy : 0 ≤ c.Z := by linarith
    positivity
  cases b
  · apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
      (discount_nonneg false)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
  · have hz₁ : 10.5 ≤ c.Z := by linarith only [d.start,(d.high rfl).1]
    apply (mul_le_mul_of_nonneg_left (S09.scale105_ratio G c hz₁ hξ hm ha N)
      (discount_nonneg true)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
def Adequate (b : Bool) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt b z.H ∧ allowance b ≤ val z.W ∧ 106 ≤ z.H
theorem adequate_low (hn : 100000*z.m ≤ priceCode b z.H*S ∧
    (if b then 1301 else 1240)*S ≤ 1000*z.W ∧ 106 ≤ z.H) :
    Adequate b N z := by
  have he : (100000:ℝ)*z.m ≤ priceCode b z.H*S := by exact_mod_cast hn.1
  have hw : ((if b then (1301:ℕ) else 1240):ℝ)*S ≤ 1000*z.W := by exact_mod_cast hn.2.1
  rw [m_repr] at he
  refine ⟨?_,?_,hn.2.2⟩
  · rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
  · rw [allowance,val,le_div_iff₀ SpectralChen.Lanes.positive]
    cases b <;> norm_num at hw ⊢ <;> linarith only [hw]
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma foundation (G : GRH) (e : Central3.Entry r (normal z)) (hl : r.left ≤ log N)
    (hu : log N ≤ (r.hi:ℝ)/128) (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W)
    (hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875)
    (hm : 0 < val z.m) (hM : Adequate b N z) :
    Central3.Plan c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m) (feeAt b z.H) := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  refine Central3.Plan.of_grh G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ ?_ ?_ hm hM.1
  · unfold Cell.lo; linarith [d.floor]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · linarith [d.top,d.ceil]
  · linarith [d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y+3.21875
    have hh := e.gap
    change ((normal z).G:ℝ)/z.d ≤ _ at hh
    linarith only [hg,hh,d.top,hu,hy]
end Scene
end
section
def tr (z : OpeningGroup) (k t : ℕ) := fetch (Central4.terminal z true (depth z) t).u k
def certificate4 (z : OpeningGroup) := checkTables z.K z.n && Central4.verified z true
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem adjusted {R : ℕ} (G : GRH) (e : Central3.Entry r (normal z))
    (hv : z.valid = true) (hi : (certificate4 z) = true) (hd : z.K ∣ 32) (hz : z.d = 256)
    (ha : Central4.accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene b N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(feeAt b z.H)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hN : log N ≤ (z.H:ℝ) := hu.trans (show (r.hi:ℝ)/128 ≤ z.H from e.hi)
  have h := d.input G hN
  have hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875 := by
    have hs : (z.G:ℝ) ≤ (↑(normal z).G:ℝ)+824 := by
      exact_mod_cast (show z.G ≤ (normal z).G+824 by unfold normal; simp; omega)
    rw [hz,Nat.cast_ofNat]
    linarith only [hs]
  have p := d.foundation G e hl hu hy hS hg e.hm hpay
  obtain ⟨htab,hcert⟩ := Bool.and_eq_true _ _ |>.mp hi
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (scaler b N c)) ((feeAt b z.H)/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (Central4.initial z true)) :=
    Central4.reflected_plan hv htab hcert h p (SpectralChen.Lanes.split hx)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [hN,hl]
  have htrans := Central4.transfer (ref := true) G hv htab hcert hd
    (by linarith only [hx] : 4.875 ≤ (t:ℝ)/z.K) (r:=t) rfl ht
    ha hle hp (div_pos (fee_pos b z.H) (by norm_num) : (0:ℝ) < (feeAt b z.H)/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.cut_triple99 hn d.large (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [Central4.result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos b z.H).le (val_nonneg _))
end
end
section
def limitCost (strong : Bool) : ℕ := if strong then 9932550 else 9999560
def paid (D X A Z K T H : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*priceCode strong H*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T H : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T H b = true) :
    val D + units X / 2 +
      ratioFee b*feeAt b H*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(1000*128*T) + 2*(ratioCode b:ℝ)*priceCode b H*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(1000*128*T) := by exact_mod_cast hb
  rw [m_repr,ratio_repr] at hc
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (b : Bool) (N : ℕ) : Prop :=
  if b then (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
  else 0 < ChenMiddle.count N
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene b N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*(log N-0.6931)/3)) : claim b N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := d.zmin
  have hv : 0.738 / c.Z ≤ V N c.z := Grid.V_lower ChenTent.lines hz N
  rw [div_le_iff₀ (by linarith only [hz])] at hv
  cases b
  · change 0 < ChenMiddle.count N
    have hp := B_pos hn .first c.z
    by_contra! hh
    have e : ChenMiddle.count N = 0 := by omega
    rw [e, Nat.cast_zero,zero_mul] at h
    norm_num [limitCost] at h
    linarith only [h,hp]
  · change (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
    have hv' : 0.738 ≤ V N c.z * (0.092*log N) :=
      hv.trans (mul_le_mul_of_nonneg_left (d.high rfl).2 (V_pos _ _).le)
    have h₀ := mul_le_mul_of_nonneg_left
      (show log N-0.6931 ≤ 0.99418 * log N by linarith only [d.limited])
      (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
    have h₁ : (1-(limitCost true:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
        (ChenMiddle.count N:ℝ)*(2*0.99418*log N/3) := by linarith only [h,h₀]
    rw [Rows.B] at h₁
    norm_num [limitCost] at h₁
    apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
      mul_le_mul_of_nonneg_right h₁ hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 1240*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate4 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central4.accept z true (depth z) R
def shape (b : Bool) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 99*128 ≤ r.lo ∧ r.hi ≤ 119*128 ∧ 91*r.hi ≤ 1000*r.iz ∧ 1000*r.iz ≤ 100*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ (b = false → r.hi ≤ 106*128 ∧ 290*r.hi ≤ 3000*r.iz) ∧
      (b = true → 116*128 ≤ r.lo ∧ 1000*r.iz ≤ 92*r.lo))
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  Central3.chkAux it.1 (normal z) && RootCell.shape b z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (TFlex.one it.1 z (height z)) && receipt z it.1 it.2 b
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def prJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt false,depth z,z.K,TFlex.initial z (height z)⟩
def refJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt true,depth z,z.K,Central4.initial z true⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  Central3.chkAux r (normal z) && RootCell.shape b z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t z.H b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (prJob z).len (r.lower z) ∧ j ≤ (refJob z).len t) &&
      localRead z L R b r t ((prJob z).resume i x (r.lower z))
        ((refJob z).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (prJob z).Point i x) (hq : (refJob z).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
theorem RowsOK.join (f : RowsOK z L R b xs) (g : RowsOK z L R b ys) :
    RowsOK z L R b (xs ++ ys) := by
  rw [RowsOK, List.all_append, Bool.and_eq_true]
  exact ⟨f,g⟩
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (refJob z).Point ((refJob z).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1240*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate4 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end SignedReflection.Reciprocal.S09.RootCell
namespace SpectralChen
namespace Intervals
namespace Fourier.Rectangle
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
variable (X : Rectangle) {N n d D : ℕ}
private lemma signed_norm {ι : Type*} {s t : Finset ι} (h : s ⊆ t) (f : ι → ℂ) :
    ‖4 * ∑ i ∈ s, f i - 2 * ∑ i ∈ t, f i‖ ≤ 2 * ∑ i ∈ t, ‖f i‖ := by
  have h₁ := sum_sdiff h (f:=f)
  have h₂ := sum_sdiff h (f:=fun i => ‖f i‖)
  rw [← h₁,← h₂]
  rw [show 4 * ∑ i ∈ s, f i - 2 * (∑ i ∈ t \ s, f i + ∑ i ∈ s, f i) =
    2 * (∑ i ∈ s, f i - ∑ i ∈ t \ s, f i) by ring, norm_mul]
  norm_num
  linarith only [norm_sub_le (∑ i ∈ s, f i) (∑ i ∈ t \ s, f i),
    norm_sum_le s f,norm_sum_le (t \ s) f]
private lemma centered_expansion [NeZero n] (hN : N.Coprime n)
    (hl : ∀ p ∈ X.long, p.Coprime n) :
    (n.totient : ℂ) * (X.original N n - X.main n) =
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ n), X.wave N χ := by
    have hu : (n.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
    rw [mul_sub, ← X.orthogonality hN, main, mul_div_cancel₀ _ hu, ← X.principal_wave hN hl,
      ← add_sum_erase _ (X.wave N) (mem_univ 1), add_sub_cancel_left]
set_option maxHeartbeats 5000000 in
private lemma long_norm [NeZero n] (R : ℕ) (hn : Odd n)
    (hl : ∀ p ∈ X.long, p.Coprime n) (hs : ∀ p ∈ X.short, Odd p)
    (hd : ∀ p ∈ X.short, p ≤ D)
    (hw : ∀ p ∈ X.short, ‖X.u p‖ ≤ 1 / Real.sqrt p)
    {V : ℝ} (hV : ∀ f ∈ n.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist X.long X.v χ‖ ≤ V) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ n), ‖X.wave R χ‖) ≤
      (n.totient : ℝ) * (Real.sqrt (mass X.short + spacing X.short D / n) * V ^ 2) := by
  have long_bound (χ : DirichletCharacter ℂ n) (hχ : χ ≠ 1) : ‖twist X.long X.v χ‖ ≤ V := by
    have hc : χ.conductor ∈ n.divisors.erase 1 :=
      mem_erase.mpr ⟨mt eq_one_iff_conductor_eq_one.mpr hχ,
        Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩⟩
    have he := twist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hl X.v
    rw [changeLevel_primitiveCharacter] at he
    rw [he]
    exact hV _ hc _ (mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩)
  have h₀ : Real.sqrt ((1 - 1 / (n.totient : ℝ)) * centeredEnergy X.short X.u n) ≤
      Real.sqrt (mass X.short + spacing X.short D / n) := by
    apply Real.sqrt_le_sqrt
    exact (mul_le_of_le_one_left (centeredEnergy_nonneg _ _)
      (sub_le_self _ (by positivity))).trans (centeredEnergy_le hn hs hd hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₀ (sq_nonneg V)) (by positivity : (0:ℝ) ≤ n.totient))
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (nonprincipal_mean _ _) (sq_nonneg _))
  have hδ : (fun a b : DirichletCharacter ℂ n => FunLike.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [sum_mul, hδ]
  refine Finset.sum_le_sum (s:=univ.erase (1 : DirichletCharacter ℂ n))
    (f:=fun χ => ‖X.wave R χ‖) (g:=fun χ => ‖twist X.short X.u χ‖ * V^2) ?_
  intro χ hχ
  rw [wave, norm_mul, norm_mul, norm_pow, Complex.norm_conj, mul_comm ‖twist X.short X.u χ‖ (V^2)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)).trans
    (by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (long_bound χ (mem_erase.mp hχ).1) 2)
set_option maxHeartbeats 5000000 in
lemma wave_five (h : d ∣ 5*d) (χ : DirichletCharacter ℂ d) (hN : N.Coprime (5*d))
    (hl : ∀ p ∈ X.long, p.Coprime (5*d)) (hs : ∀ p ∈ X.short, p.Coprime 5) :
    X.wave N (changeLevel h χ) = X.wave N χ := by
  have he : twist X.short X.u (changeLevel h χ) = twist X.short X.u χ := by
    refine sum_congr rfl fun p hp => ?_
    by_cases hu : p.Coprime d
    · rw [changeLevel_unit h χ ((Nat.coprime_mul_iff_right).mpr ⟨hs p hp,hu⟩)]
    · have hv : ¬ p.Coprime (5*d) := fun hh => hu (hh.of_dvd_right h)
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p (5*d)).mp hv),
          MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p d).mp hu)]
  rw [wave,changeLevel_unit h χ hN,twist_changeLevel h χ hl,he,wave]
set_option maxHeartbeats 5000000 in
theorem signed_five [NeZero d] (hc : Nat.Coprime 5 d) (hn : SpectralChen.highNaturalOdd (5*d))
    (hN : N.Coprime (5*d))
    (hl : ∀ p ∈ X.long, p.Coprime (5*d)) (h5 : ∀ p ∈ X.short, p.Coprime 5)
    (hs : ∀ p ∈ X.short, Odd p) (hd : ∀ p ∈ X.short, p ≤ D)
    (hw : ∀ p ∈ X.short, ‖X.u p‖ ≤ 1 / Real.sqrt p)
    {V : ℝ} (hV : ∀ f ∈ (5*d).divisors.erase 1, ∀ χ ∈ primitives f, ‖twist X.long X.v χ‖ ≤ V) :
    ‖(X.original N d - X.main d) - 2 * (X.original N (5*d) - X.main (5*d))‖ ≤
      2 * (Real.sqrt (mass X.short + spacing X.short D / (5*d:ℕ)) * V ^ 2) := by
  have hm : d ∣ 5*d := dvd_mul_left _ _
  have ht : 0 < ((5*d).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos (5*d))
  let χs := (univ.erase (1 : DirichletCharacter ℂ d))
  let s := χs.image (fun χ => changeLevel hm χ)
  have hs₀ : s ⊆ univ.erase (1 : DirichletCharacter ℂ (5*d)) := by
    intro χ hχ
    obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp hχ
    refine mem_erase.mpr ⟨fun hh => (mem_erase.mp hψ).1 ?_,mem_univ _⟩
    apply changeLevel_injective hm
    rw [hh,map_one]
  have hx : (d.totient : ℂ) * (X.original N d-X.main d) =
      ∑ χ ∈ s, X.wave N χ := by
    rw [X.centered_expansion (hN.of_dvd_right hm) (fun p hp => (hl p hp).of_dvd_right hm)]
    unfold s
    rw [sum_image (changeLevel_injective hm).injOn]
    exact sum_congr rfl (fun χ _ => (X.wave_five hm χ hN hl h5).symm)
  have hr : ((5*d).totient:ℂ) = 4 * (d.totient:ℂ) := by
    rw [Nat.totient_mul hc,Nat.totient_prime (by decide : Nat.Prime 5)]
    norm_num
  have e : ((5*d).totient:ℂ) *
      ((X.original N d-X.main d) - 2*(X.original N (5*d)-X.main (5*d))) =
      4 * ∑ χ ∈ s, X.wave N χ -
      2 * ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ (5*d)), X.wave N χ := by
    rw [← hx,← X.centered_expansion hN hl,hr]
    ring
  apply le_of_mul_le_mul_left _ ht
  rw [← Complex.norm_natCast (5*d).totient,←norm_mul,e,Complex.norm_natCast]
  apply (signed_norm hs₀ (X.wave N)).trans
  rw [mul_left_comm ((5*d).totient:ℝ)]
  exact mul_le_mul_of_nonneg_left (X.long_norm N hn hl hs hd hw hV) (by norm_num)
end Fourier.Rectangle
namespace Rows.Ordered.Cell
open Finset Real MeasureTheory ChenTent.Late SpectralChen.Intervals.Fourier
variable (c : Cell) {D J B₁ : ℝ} {N R d : ℕ}
set_option maxHeartbeats 5000000 in
theorem tFive_mellin (ha : Band (alpha N)) (hn : 0 < N) (hz : 5 ≤ c.z)
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : 5*d ∣ P D) (hc : R.Coprime (5*d)) (h5 : Nat.Coprime 5 d)
    {K : ℝ → ℝ}
    (ht : ∀ τ, ∀ f ∈ (5*d).divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖tTransform N τ‖)) :
    |(c.tL N (residue R d) - c.tL N (reference d)) -
       2*(c.tL N (residue R (5*d)) - c.tL N (reference (5*d)))| ≤
      c.b / 4 * (2*c.cost N (5*d)) * tEnergy N K := by
  have ho := modulus_odd hd
  have : NeZero d := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  have h5s : ∀ p ∈ c.short N, p.Coprime 5 := by
    intro p hp
    obtain ⟨_,hpr,hp',_⟩ := mem_filter.mp hp
    have hn5 : p ≠ 5 := by intro h; subst p; norm_num at hp'; linarith
    exact (Nat.coprime_primes hpr (by decide : Nat.Prime 5)).mpr hn5
  let F := residue R d - reference d - (residue R (5*d)-reference (5*d)) -
    (residue R (5*d)-reference (5*d))
  have he : c.tL N F = (c.tL N (residue R d) - c.tL N (reference d)) -
       2*(c.tL N (residue R (5*d)) - c.tL N (reference (5*d))) := by
    simp only [tL,F,Pi.sub_apply,mul_sub,sum_sub_distrib]
    ring
  have hτ (τ : ℝ) : c.tIntegrand N F τ =
      (((c.rectangle N τ).original R d - (c.rectangle N τ).main d) -
       2*((c.rectangle N τ).original R (5*d) - (c.rectangle N τ).main (5*d))) * tTransform N τ := by
    rw [two_mul,sub_mul,sub_mul,add_mul,sub_mul,
      ← c.tResidueTarget_eq,← c.tReference_eq N d τ
        (c.long_unit hD hY ((dvd_mul_left _ _).trans hd)),
      ← c.tResidueTarget_eq,← c.tReference_eq N (5*d) τ (c.long_unit hD hY hd)]
    simp only [tIntegrand,F,multiplier,Pi.sub_apply,mul_sub,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    ring
  have hpt (τ : ℝ) :
      ‖c.tIntegrand N F τ‖ ≤ (2*c.cost N (5*d)) * (K τ ^ 2 * ‖tTransform N τ‖) := by
    rw [hτ τ,norm_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_assoc]
    exact (c.rectangle N τ).signed_five h5 ho hc (c.long_unit hD hY hd) h5s
      (c.short_odd (by linarith) N) (c.short_le N) (fun p _ => (Fourier.mellin_norm τ p).le)
      (ht τ)
  have hi' := norm_integral_le_of_norm_le (hi.const_mul (2*c.cost N (5*d)))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hi'
  have hb := c.bpos
  rw [← he,← Real.norm_eq_abs,← Complex.norm_real,c.tL_mellin (tConvergence_of hn ha),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi'
    (by positivity : (0:ℝ) ≤ 1/(2*π))) (by positivity : 0 ≤ c.b / 4)).trans_eq ?_
  unfold tEnergy
  ring
set_option maxHeartbeats 5000000 in
theorem tFive_T9 (c : Cell) {D J B₁ C : ℝ} (ha : Band (alpha N)) (hn : 0 < N)
    (hz : 5 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : 5*d ∣ P D) (hc : R.Coprime (5*d)) (h5 : Nat.Coprime 5 d) (hj : 0 ≤ J) (_hb : 0 ≤ B₁) (ht : c.T5 (5*d) J B₁)
    (hL : 30*J ≤ C) (hC : B₁+J*log (5*d:ℕ) ≤ C) :
    |(c.tL N (residue R d) - c.tL N (reference d)) -
       2*(c.tL N (residue R (5*d)) - c.tL N (reference (5*d)))| ≤
      c.b / 4 * (2*c.cost N (5*d)) * ((√(N:ℝ)*2) * Moment.price C J) := by
  have he := tKernel_energy_two ha hn hj hL
  have hl : ∀ τ, ∀ f ∈ (5*d).divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ Moment.major C J τ := by
    intro τ f hf χ hχ
    have hfd := Finset.mem_erase.mp hf
    have hd0 := (Nat.mem_divisors.mp hfd.2).2
    have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hfd.2
    have hfd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hfd.2)
    have hlog := log_le_log hf0 (by exact_mod_cast hfd' : (f:ℝ) ≤ (5*d:ℕ))
    refine (ht τ f hf χ hχ).trans ?_
    rw [log_mul hf0.ne' (by positivity),Moment.major]
    linarith only [hC,mul_le_mul_of_nonneg_left hlog hj]
  refine (c.tFive_mellin ha hn hz hD hY hd hc h5 hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left he.2 (by unfold cost; positivity)
end Rows.Ordered.Cell
end Intervals
namespace Resolvent.Finite.Central5
section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
open Central4 (hyp hyp_pos hyp_mono)
def kernel (c : Cell) (N : ℕ) (H S u : ℝ) (d : ℕ) :=
  (41/40) * Central4.kernel c N H ((60/41)^2*S) u d
def debit (H S G m u y : ℝ) :=
  (41/40) * Central4.debit H ((60/41)^2*S) G m u y
variable {c : Cell} {N d : ℕ} {H G S M m t u : ℝ}
theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) :
    ModulusCost (kernel c N H S u) := by
  have h := Central4.kernel_cost c N ((60/41)^2*S) hH hu
  have hp : (0:ℝ) ≤ 41/40 := by norm_num
  refine ⟨fun d => mul_nonneg hp (h.pos d),
    fun p d hpd => mul_le_mul_of_nonneg_left (h.down p d hpd) hp, ?_⟩
  intro p d hpd
  unfold kernel
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.up p d hpd) hp
theorem kernel_le (hH : 0 ≤ H) (hu : 0 ≤ u) (hS : 0 ≤ S) :
    Central4.kernel c N H S u d ≤ kernel c N H S u d := by
  unfold kernel
  apply le_trans _ (le_mul_of_one_le_left
    ((Central4.kernel_cost c N ((60/41)^2*S) hH hu).pos d) (by norm_num))
  have hv := Central3.moment_nonneg hu
  unfold Central4.kernel
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hyp_mono (sqrt_nonneg _) (sqrt_nonneg _)
    (sqrt_le_sqrt (le_mul_of_one_le_left hS (by norm_num))) le_rfl
theorem kernel_payment {y : ℝ} (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * kernel c N H S u d / M) ≤ debit H S G m u y := by
  have h := Central4.kernel_payment (S:=(60/41)^2*S) hn hd hH hu ht hm hM hg hk
  unfold debit kernel
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by norm_num))
theorem cost_box {T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    0.5 * √(S+T) + √(S+T/5) ≤ 41/40 * hyp (√((60/41)^2*S)) (√T) := by
  unfold hyp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt hT]
  nlinarith only [sq_nonneg (√(S+T) - √(S+T/5)),
    sq_sqrt (add_nonneg hS hT),sq_sqrt (show 0 ≤ S+T/5 by positivity),hT]
private lemma abs_pair {x y a b : ℝ} (h₁ : |x| ≤ a) (h₂ : |x-2*y| ≤ b) :
    |x-y| ≤ 0.5*a + 0.5*b := by
  rw [abs_le] at *
  constructor <;> linarith
open SpectralChen.Intervals SmoothingLimit
set_option maxHeartbeats 5000000 in
theorem kernel_T9 {R : ℕ} (hL : 42 ≤ log N) (hn : 0 < N) (hz : 5 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : 5*d ∣ Cell.P D) (hc : R.Coprime (5*d)) (h5 : Nat.Coprime 5 d)
    (ht : ∀ j : ℕ, c.T5 j 0.288 2.17) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log (5*d:ℕ) ≤ u/2)
    (hsp : spacing (c.short N) c.Q ≤ 2*exp ((spacedCell c).b-2*(spacedCell c).Y)) :
    |(c.tL N (Cell.residue R d) - c.tL N (Cell.reference d)) -
    (c.tL N (Cell.residue R (5*d)) - c.tL N (Cell.reference (5*d)))| / ((N:ℝ)/6) ≤
      kernel (spacedCell c) N H S u d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hu : 0 ≤ u := by linarith only [hd',log_natCast_nonneg (5*d)]
  have hmin : (30:ℝ) * 0.288 ≤ max 8640 (2170+144*u) / 1000 := by
    linarith only [le_max_left (8640:ℝ) (2170+144*u)]
  have hmax : (2.17:ℝ) + 0.288*log (5*d:ℕ) ≤ max 8640 (2170+144*u) / 1000 := by
    linarith only [le_max_right (8640:ℝ) (2170+144*u),hd']
  have h₀ : d ∣ 5*d := dvd_mul_left _ _
  have hl : log d ≤ log (5*d:ℕ) := by
    have : 0 < d := by obtain ⟨k,hk⟩ := Cell.modulus_odd hd; omega
    exact log_le_log (by positivity) (by exact_mod_cast (show d ≤ 5*d by omega))
  have hA := c.tT8_T9_target (ChenTent.Late.band (spaced_large hn hL)) hn (by linarith)
    hD hY (h₀.trans hd) (hc.of_dvd_right h₀) (by norm_num) (by norm_num) (ht d)
    hmin (by linarith only [hl,hmax])
  have hB := c.tFive_T9 (ChenTent.Late.band (spaced_large hn hL)) hn hz hD hY hd hc h5
    (by norm_num) (by norm_num) (ht (5*d)) hmin hmax
  let T := 2*exp ((spacedCell c).b-2*(spacedCell c).Y)/d
  have hcost : 0.5*c.cost N d + c.cost N (5*d) ≤
      41/40 * hyp (√((60/41)^2*S)) (√T) := by
    apply le_trans _ (cost_box hS' (show 0 ≤ T by unfold T; positivity))
    unfold Cell.cost
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (add_le_add hS (div_le_div_of_nonneg_right hsp (by positivity))))
        (by norm_num)
    · apply sqrt_le_sqrt
      apply add_le_add hS
      refine le_trans (div_le_div_of_nonneg_right hsp (by positivity)) (le_of_eq ?_)
      unfold T
      rw [Nat.cast_mul,Nat.cast_ofNat]
      ring
  apply (div_le_div_of_nonneg_right (abs_pair hA hB) (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Central3.moment u * (0.5*c.cost N d + c.cost N (5*d))
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    unfold Central3.moment
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ 0.5*c.cost N d + c.cost N (5*d) := by unfold Cell.cost; positivity
  have h₃ := Central3.moment_nonneg hu
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) h₃)
    hcost h₁ (by positivity))
  exact le_of_eq (by unfold T kernel Central4.kernel; ring)
end
section
open Central3 (Plan three_trace amplitude)
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
open Middle (other other_coprime rest mask_split)
section
variable {c : Cell} {N : ℕ} {P I J A K : List ℕ} {ξ t H S G m M w C key u : ℝ}
variable (h : MidInput c N P C M) (r : Plan c N P ξ t H S G m M)
private lemma residue_five (N d : ℕ) : Cell.residue (other N d) (3*d) =
    Cell.residue (other N (5*d)) (3*d) := by
  have h : other N (5*d) = other N d + (3*d)*(8*d*N) := by unfold other; ring
  funext a
  have he : (other N (5*d) : ZMod (3*d)) = other N d := by
    rw [h,Nat.cast_add,Nat.cast_mul (3*d),ZMod.natCast_self,zero_mul,add_zero]
  rw [Cell.residue,Cell.residue,he]
private lemma mask_five (X : Average) (N : ℕ) (L : List ℕ) :
    restrictBy X (prefixMask N [5,3]) (bits N L) =
    restrictBy X (prefixMask N [3]) (bits N L) -
      restrictBy X (prefixMask N [3]) (bits N (5::L)) := by
  rw [restrictBy_apply,restrictBy_apply,restrictBy_apply,←map_sub]
  congr 1
  funext ω
  simp only [prefixMask,extend,bits,List.map_cons,List.prod_cons,Pi.sub_apply]
  ring
include h r
set_option maxHeartbeats 5000000 in
theorem cost (hz : 5 ≤ c.z) (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ u/2)
    {T : List ℕ} (hl : (5::T).Nodup) (hL : 5::T ⊆ A ++ I)
    {R : ℕ} (hc : R.Coprime (5*T.prod)) :
    |(c.tL N (Cell.residue R T.prod) - c.tL N (Cell.reference T.prod)) -
      (c.tL N (Cell.residue R (5*T.prod)) - c.tL N (Cell.reference (5*T.prod)))| /
      ((N:ℝ)/6) ≤ kernel (spacedCell c) N H S u T.prod := by
  let L := 5::T
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  have hsub := List.Subset.trans hL hs.subset
  have hpr := fun p hm => hp p (hL hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hl hL)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ u/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e (K : List ℕ) (hl : K.Nodup) : K.prod = ∏ p ∈ K.toFinset, p := by
      clear * - hl
      induction K with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e L hl]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  have h5 := head_coprime (by decide : Nat.Prime 5) (List.nodup_cons.mp hl).1
    (fun p hm => hp p (hL (List.mem_cons_of_mem _ hm)))
  exact kernel_T9 r.length h.positive hz r.upper (exp_le_exp.mpr r.width)
    hdiv hc h5 r.long r.short r.height hb r.spacing
set_option maxHeartbeats 5000000 in
theorem product_cost (hz : 5 ≤ c.z) (he : P ++ seven = J ++ (I ++ [5,3])) (ha : A.Sublist J)
    (ht : log A.prod + log (I ++ [5,3]).prod ≤ u/2) :
    ProductBound N (restrictBy (tReflection c N - tReflectedRef c N P)
      (prefixMask N [5,3])) (A ++ I) (kernel (spacedCell c) N H S u) := by
  have hs : (A ++ I ++ [5,3]).Sublist (P ++ seven) := by
    rw [he,List.append_assoc]
    exact ha.append (List.Sublist.refl _)
  have hp := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hp p (List.mem_append_left _ (hl hm))).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  have hu : 0 ≤ u := by
    linarith only [ht, log_natCast_nonneg A.prod,log_natCast_nonneg (I ++ [5,3]).prod]
  have hH := c.bpos.le.trans r.height
  have hS : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) r.short
  by_cases h5 : 5 ∣ N
  · have e : (I++[5])++[3] = I++[5,3] := by simp
    have ht' := Central4.product_cost h r (I:=I++[5]) (K:=[3]) (u:=u)
      (by rw [e]; exact he) ha (by rw [e]; exact ht) (Or.inr rfl)
    have h₀ := ht' L hd (by rw [← List.append_assoc]; exact fun _ hm => List.mem_append_left _ (hl hm)) ha'
    have heq : prefixMask N [5,3] = prefixMask N [3] := by
      funext ω
      simp [prefixMask,extend,hit,h5]
    rw [heq]
    exact h₀.trans (kernel_le hH hu hS)
  have hnd := (List.nodup_append.mp (h.nodup.sublist hs)).2.2
  have h5' : 5 ∉ L := fun hm => hnd 5 (hl hm) 5 (by simp) rfl
  have h3' : 3 ∉ L := fun hm => hnd 3 (hl hm) 3 (by simp) rfl
  have hl5 : 5::L ⊆ A ++ I ++ [5,3] := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · simp
    exact List.mem_append_left _ (hl hm)
  have hl0 : L ⊆ A ++ I ++ [5,3] := fun _ hm => List.mem_append_left _ (hl hm)
  have hd5 := List.nodup_cons.mpr ⟨h5',hd⟩
  have ha5 : ∀ p ∈ 5::L, ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h5
    exact ha' p hm
  have hc5 : N.Coprime (5*L.prod) :=
    Nat.coprime_mul_iff_right.mpr ⟨((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm,hc⟩
  rw [mask_five]
  by_cases h3 : 3 ∣ N
  · have e : prefixMask N [3] = fun _ => (1:ℝ) := by
      funext ω
      simp [prefixMask,extend,hit,h3]
    simp only [e,restrictBy_apply,one_mul]
    rw [tReflected_trace h.nodup hd (List.Subset.trans hl0 hs.subset)
        (fun p hm => hp p (hl0 hm)) ha',
      tReflected_trace h.nodup hd5 (List.Subset.trans hl5 hs.subset)
        (fun p hm => hp p (hl5 hm)) ha5,
      List.prod_cons,← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
    exact cost h r hz he ha ht hd5 (by rw [← List.append_assoc]; exact hl5) hc5
  have hd3 := List.nodup_cons.mpr ⟨h3',hd⟩
  have hd35 := List.nodup_cons.mpr ⟨show 3 ∉ 5::L by simp [h3'],hd5⟩
  have hl3 : 3::L ⊆ A ++ I ++ [5,3] := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · simp
    exact hl0 hm
  have hl35 : 3::5::L ⊆ A ++ I ++ [5,3] := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · simp
    exact hl5 hm
  have ha3 : ∀ p ∈ 3::L, ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact ha' p hm
  have ha35 : ∀ p ∈ 3::5::L, ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact ha5 p hm
  have hc35 := head_coprime Nat.prime_three (List.nodup_cons.mp hd35).1
    (fun p hm => hp p (hl5 hm))
  have hh := other_coprime h3 hc35 hc5
  rw [List.prod_cons,mul_left_comm] at hh
  rw [three_trace r.z3 h.support h.nodup hd3 (List.Subset.trans hl3 hs.subset)
      (fun p hm => hp p (hl3 hm)) ha3,
    three_trace r.z3 h.support h.nodup hd35 (List.Subset.trans hl35 hs.subset)
      (fun p hm => hp p (hl35 hm)) ha35,
    residue_five, List.prod_cons, mul_left_comm 3 5,
    ← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  have hd53 := List.nodup_cons.mpr ⟨show 5 ∉ 3::L by simp [h5'],hd3⟩
  have hl53 : 5::3::L ⊆ A ++ (I ++ [5,3]) := by
    rw [← List.append_assoc]
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · simp
    exact hl3 hm
  have hk := cost h r hz he ha ht hd53 hl53 (R:=other N (5*L.prod))
    (by rw [List.prod_cons]; exact hh)
  rw [List.prod_cons] at hk
  exact hk.trans ((kernel_cost (spacedCell c) N S hH hu).down 3 _ le_rfl)
end
end
section
open Central3 (Plan amplitude)
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
section
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem bound (hz : 5 ≤ c.z) {ξ H S G m u : ℝ} (r : Plan c N P ξ t H S G m M)
    (he : P ++ seven = J ++ (I ++ [5,3])) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (tReflectedSample c N P key C) t w A k)
    (hl : log (I ++ [5,3]).prod + (H-u)/2 ≤ k*w) :
    |value (tReflectedSample c N P key C) (M / 0.2814) (I ++ [5,3]) A| ≤
      2^I.length / v (I ++ [5,3]) * debit H S G m u (k*w) := by
  have hA : A.Sublist (P ++ seven) := by rw [he]; exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have ht : log A.prod + log (I ++ [5,3]).prod ≤ u/2 := by
    linarith only [hl,hk,r.time,r.within,r.height]
  have hH := c.bpos.le.trans r.height
  have hu : 0 ≤ u := by linarith only [ht, log_natCast_nonneg A.prod,log_natCast_nonneg (I ++ [5,3]).prod]
  have hi : (I ++ [5,3]).Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hb := amplitude h (key:=key) r.length (product_cost h r hz he ha ht)
    (kernel_cost (spacedCell c) N S hH hu) he ha
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (kernel_payment (S:=S) h.positive hpos hH hu r.time r.positive r.lower r.gap hk)
    (by positivity : 0 ≤ 2^I.length / v (I ++ [5,3])))
  exact le_of_eq (by ring)
end
end
section
open Lanes
open Middle (rest)
open Central4 (time denominator numerator height upper hyp hyp_mono hyp_upper mul_hyp ceil_bound factor_eq)
def digit5 (z : OpeningGroup) (I : List ℕ) (k x y : ℕ) :=
  ceilQuot (numerator z I k * upper (60*z.a*x) (41*z.b*y)) (denominator z I * expUnit * 80)
def digit (z : OpeningGroup) (I : List ℕ) :=
  if I = I.dropLast.dropLast ++ [5,3] then digit5 z I else Central4.digit z I
noncomputable section
open Real
variable {z : OpeningGroup} {K n k x y : ℕ} {I : List ℕ}
set_option maxHeartbeats 5000000 in
theorem hyp_price (hv : z.valid = true)
    (ht : Tables z.K z.n x y) (hk : k < z.n) :
    hyp (60*(√(val z.W) * exp (-(k*(1/(z.K:ℝ))))))
      (41*(√2 * exp (-((z.G:ℝ)/z.d + k*(1/(z.K:ℝ)))/2))) ≤
      (upper (60*z.a * lane x k) (41*z.b * lane y k):ℝ)/(S*expUnit) := by
  obtain ⟨_,hd,hW,hb,_⟩ := z.valid_spec hv
  have hs := scale_pos
  have hW' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
    have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hW
    unfold val
    field_simp
    exact hw
  have hx : √(val z.W) ≤ z.a/(S:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow]
    exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr hW'⟩
  obtain ⟨L,r,hK,hf⟩ := ht.main
  obtain ⟨_,ht'⟩ := ht.aux
  have h₁ : exp (-(k*(1/(z.K:ℝ)))) ≤ lane x k / (expUnit:ℝ) := by
    rw [hK,Nat.cast_mul,Nat.cast_ofNat,
      show -(k*(1/(2*(L:ℝ)))) = -(k*(1/(L:ℝ)))/2 by ring]
    exact hf.half hk
  have he := expUnit_pos
  have h₂ := ht'.half hk
  have h₃ := Finite.gap_factor hd le_rfl hb
  rw [show -((z.G:ℝ)/z.d + k*(1/(z.K:ℝ)))/2 =
    -((z.G:ℝ)/z.d)/2 + -(k*(1/(z.K:ℝ)))/2 by ring,exp_add,←mul_assoc (√2)]
  apply le_trans (hyp_mono (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul hx h₁ (by positivity) (by positivity)) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul h₃ h₂ (by positivity) (by positivity)) (by norm_num)))
  apply le_trans _ (div_le_div_of_nonneg_right
    (hyp_upper (60*z.a * lane x k) (41*z.b * lane y k)) (by positivity : 0 ≤ (S:ℝ)*expUnit))
  rw [div_eq_inv_mul (hyp _ _),mul_hyp (by positivity)]
  push_cast
  exact le_of_eq (by congr 1 <;> ring)
private lemma drop_last_one (I : List ℕ) (a : ℕ) : (I ++ [a]).dropLast = I := by
  induction I with
  | nil => rfl
  | cons i I ih => cases I <;> simp_all [List.dropLast]
private lemma rest_five (I : List ℕ) : (rest (I ++ [5,3])).length = I.length+1 := by
  have he : I ++ [5,3] = (I ++ [5]) ++ [3] := by simp
  rw [he]
  simp [rest]
set_option maxHeartbeats 5000000 in
theorem digit_price (hv : z.valid = true) (ht : Tables z.K z.n x y)
    (ho : ∀ p ∈ I ++ [5,3], 3 ≤ p) (hk : k < z.n) :
    2^I.length / v (I ++ [5,3]) *
      debit z.H (val z.W) (z.G/z.d) (val z.m) (height z (I ++ [5,3]) k) (k*(1/(z.K:ℝ))) ≤
      val (digit z (I ++ [5,3]) k (lane x k) (lane y k)) := by
  have hs := scale_pos
  have he := expUnit_pos
  have hm := (z.valid_spec hv).1
  have hn := (ratio ho).1
  have hK := ht.pos
  have hd : 0 < denominator z (I ++ [5,3]) := by unfold denominator; positivity
  let J := I ++ [5,3]
  have hfac := factor_eq hv ho hK k
  have hdi : digit z J = digit5 z J := by
    have hdrop : J.dropLast.dropLast = I := by
      rw [show J = (I ++ [5]) ++ [3] by simp [J], drop_last_one,
        drop_last_one]
    have : J = J.dropLast.dropLast ++ [5,3] := by rw [hdrop]
    exact ite_eq_left this
  rw [hdi]
  trans (numerator z J k:ℝ)/(denominator z J:ℝ) / 80 *
    hyp (60*(√(val z.W) * exp (-(k*(1/(z.K:ℝ))))))
      (41*(√2 * exp (-((z.G:ℝ)/z.d + k*(1/(z.K:ℝ)))/2)))
  · apply le_of_eq
    rw [show (numerator z J k:ℝ)/(denominator z J:ℝ) =
      Central3.prefactor z.H (height z J k) (val z.m) J from hfac.symm]
    unfold debit Central4.debit Central3.prefactor
    rw [sqrt_mul (by positivity : (0:ℝ) ≤ (60/41)^2),sqrt_sq (by norm_num : (0:ℝ) ≤ 60/41)]
    rw [show (rest J).length = I.length + 1 from rest_five I,pow_succ]
    rw [show hyp (60 * (√(val z.W) * exp (-(k*(1/(z.K:ℝ))))))
      (41 * (√2 * exp (-((z.G:ℝ)/z.d + k*(1/(z.K:ℝ)))/2))) =
      41 * hyp (60/41 * √(val z.W) * exp (-(k*(1/(z.K:ℝ)))))
      (√2 * exp (-((z.G:ℝ)/z.d + k*(1/(z.K:ℝ)))/2)) by
        rw [mul_hyp (by norm_num : (0:ℝ) ≤ 41)]
        congr 1
        ring]
    unfold J
    ring
  apply le_trans (mul_le_mul_of_nonneg_left (hyp_price hv ht hk) (by positivity))
  apply le_trans _ (div_le_div_of_nonneg_right
    (ceil_bound (numerator z J k * upper (60*z.a * lane x k) (41*z.b * lane y k))
      (denominator z J * expUnit * 80) (by unfold expUnit; positivity)) hs.le)
  push_cast
  exact le_of_eq (by ring)
end
end
section
open Lanes OpeningGroup
open Central4 (bank checks)
variable (z : OpeningGroup) (ref : Bool) (x y : ℕ)
def revise (I : List ℕ) (X : Pair) :=
  Lanes.head z.n (z.gate I) (bank (digit z I) z.n x y) X
def checkPrice (I : List ℕ) :=
  decide (I.prod*prec ≤ lower (z.gate I) z.K) && checks (digit z I) z.n x y
def replay : List ℕ → Pair
  | [] => revise z x y [] (Lanes.start z.n (capInt ref) (z.seed ref))
  | p::I =>
    let Y := z.next ref p (replay I)
    if p ≤ 19 then revise z x y (p::I) Y else Y
def initial := replay z ref (fast z.K z.n) (slow z.K z.n) opening
def check : List ℕ → Bool
  | [] => checkPrice z x y []
  | p::I =>
    check I && (replay z ref x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then checkPrice z x y (p::I) else true)
def verified :=
  check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening &&
    (initial z ref).check z.n && antiCheck z.n (initial z ref)
theorem antitone {z : OpeningGroup} {ref : Bool} {cap : ℝ}
    (h : verified z ref = true) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref)) :=
  anti_spec hc (Bool.and_eq_true _ _ |>.mp h).2
end
section
open Real Lanes
open Central4 (bank_at bank_small)
open OpeningGroup (capInt rate cap_le)
variable {z : OpeningGroup} {ref : Bool} {x y : ℕ}
    {D : Sample} {a t cap seed : ℝ} {L J I : List ℕ} {X : Pair}
structure Ready (z : OpeningGroup) (ref : Bool) (x y : ℕ) (D : Sample)
    (a t cap seed : ℝ) (L : List ℕ) : Prop where
  valid : z.valid = true
  tables : Tables z.K z.n x y
  coeff : 0 < a
  time : t ≤ z.H/2
  odd : ∀ p ∈ L, 3 ≤ p
  bound : Cap D a cap L
  pos : 0 ≤ cap
  top : cap ≤ val (capInt ref)
  seed_le : seed ≤ val (z.seed ref)
  start : Covers D a t (1/z.K) L [] (fun _ => (seed,cap))
  charge : ∀ {J I A k}, L = J ++ I → A.Sublist J → Finite.Fits D t (1/z.K) A k →
    k < z.n → z.gate I ≤ k → log I.prod ≤ (z.gate I:ℝ)/z.K →
    |value D a I A| ≤ val (digit z I k (lane x k) (lane y k))
namespace Ready
variable (h : Ready z ref x y D a t cap seed L)
include h
set_option maxHeartbeats 5000000 in
theorem update (he : L = J ++ I) (hx : X.wide z.n)
    (hc : Covers D a t (1/z.K) J I (view z.n cap X))
    (hp : checkPrice z x y I = true) :
    (revise z x y I X).wide z.n ∧
    Covers D a t (1/z.K) J I (view z.n cap (revise z x y I X)) := by
    simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at hp
    have hh {k : ℕ} (hk : k < z.n) :=
      lane_head hk hx (bank_small hp.2) (z.gate I)
    constructor
    · constructor
      · intro k hk
        rw [revise,(hh hk).1]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hx.1 k hk)
        · exact hx.1 k hk
      · intro k hk
        rw [revise,(hh hk).2]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hx.2 k hk)
        · exact hx.2 k hk
    intro T ha hact k hk
    have ho : ∀ p ∈ I, 3 ≤ p := fun p hm => h.odd p (by rw [he]; exact List.mem_append_right _ hm)
    have hp' : 0 < I.prod := by
      clear * - ho
      induction I with
      | nil => simp
      | cons p I ih =>
        have := ho p List.mem_cons_self
        rw [List.prod_cons]
        exact Nat.mul_pos (by omega) (ih fun p hm => ho p (List.mem_cons_of_mem _ hm))
    have hn : 0 ≤ D.logProduct T := by
      unfold Sample.logProduct
      apply add_nonneg (log_natCast_nonneg _)
      clear * - T
      induction T with
      | nil => simp
      | cons p T ih => simpa using add_nonneg (log_natCast_nonneg p) ih
    have hi := z.covers_range h.valid h.tables k
      (hk.trans ((sub_le_self _ hn).trans h.time))
    have hv := hc T ha hact k hk
    rw [view_at _ _ hi] at hv
    rw [revise,view_at _ _ hi,(hh hi).1,(hh hi).2]
    by_cases hj : z.gate I ≤ k
    · have hb := h.charge he ha hk hi hj (log_bound hp' h.tables.pos hp.1)
      rw [ite_eq_left hj,ite_eq_left hj,val_min,val_min,bank_at hp.2 hi]
      exact ⟨le_min hv.1 ((le_abs_self _).trans hb),le_min (hv.2.trans (min_le_left _ _))
        (le_min (hv.2.trans (min_le_right _ _)) ((neg_le_abs _).trans hb))⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact hv
set_option maxHeartbeats 5000000 in
theorem replay_ok (he : L = J ++ I) (hc : check z ref x y I = true) :
    Covers D a t (1/z.K) J I (view z.n cap (replay z ref x y I)) := by
  have hc' : capInt ref < lim := by cases ref <;> decide
  induction I generalizing J with
  | nil =>
    have hb : z.seed ref < lim := by
      obtain ⟨_,_,_,_,_,h₁,h₂⟩ := z.valid_spec h.valid
      cases ref
      · exact h₂
      · exact h₁
    have hx : (Lanes.start z.n (capInt ref) (z.seed ref)).bounded z.n :=
      ⟨fits_fill _ hb,fits_fill _ hc'⟩
    rw [List.append_nil] at he
    subst J
    exact (h.update (by simp) hx.wide
      (h.start.guards h.time (guards_start hc' hb h.top h.seed_le
        (z.covers_range h.valid h.tables))) hc).2
  | cons p I ih =>
    simp only [check,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := z.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid z.n h.pos (replay z ref x y I)
    obtain ⟨ha,hj⟩ := hr.bounds h.tables.pos
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hc' hr.upper h.top (z.covers_range h.valid h.tables) (z.shift p))
    rw [replay]
    split
    · rename_i hp
      rw [ite_eq_left hp] at hc
      exact (h.update he (step_wide hx hx.wide hc' hr.upper _) h₂ hc.2).2
    · exact h₂
end Ready
end
end Resolvent.Finite.Central5
end SpectralChen
namespace SignedReflection.Reciprocal.S09.Finer
namespace FinerExtend142
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨142,143,32,2289,1516587174517012,5859183115209017,6822,256,5136868199044128,10415533875⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p264:CPX p:=by
 have h:=prep p256 8
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q480:CPX q:=by
 have h:=prep q448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q501:CPX q:=by
 have h:=prep q480 21
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 5 18176 0x12428e00a828e02a428c022428b022428a
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 417 654 true block0 :=
  restart p256.ok q480.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 417 654 true table = true :=
  b0.entire p264.ok q501.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FinerExtend142
namespace FinerExtend145
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨145,146,32,2337,1517713074423855,5859183115209017,6948,256,5136868199044128,8143373945⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p273:CPX p:=by
 have h:=prep p256 17
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q517:CPX q:=by
 have h:=prep q512 5
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 7 18560 0x12829e01a429d012829c0124a9c01a429b012429a0124299
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 426 670 true block0 :=
  restart p256.ok q512.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 426 670 true table = true :=
  b0.entire p273.ok q517.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FinerExtend145
namespace FinerExtend143
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨143,144,32,2305,1516587174517012,5859183115209017,6864,256,5136868199044128,9595239438⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p267:CPX p:=by
 have h:=prep p256 11
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q480:CPX q:=by
 have h:=prep q448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q507:CPX q:=by
 have h:=prep q480 27
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 10 18304 0x1242940124a93012429200a4292012829100a4291012429000a8290012428f00a428f
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 420 660 true block0 :=
  restart p256.ok q480.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 420 660 true table = true :=
  b0.entire p267.ok q507.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FinerExtend143
end SignedReflection.Reciprocal.S09.Finer
end
