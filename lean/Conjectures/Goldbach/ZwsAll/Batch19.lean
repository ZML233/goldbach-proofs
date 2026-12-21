import Conjectures.Goldbach.ZwsAll.Batch16
import Conjectures.Goldbach.ZwsAll.Batch12
import Conjectures.Goldbach.ZwsAll.Batch13

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolventMiddleSpectrum -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open SpectralChen.Intervals.Rows.Ordered
open Real SignedStep

def rest (I : List ℕ) := if I = I.dropLast ++ [3] then I.dropLast else I

theorem mask_split (I K : List ℕ) (N : ℕ) (ω : Outcome) :
    prefixMask N (I ++ K) ω = prefixMask N I ω * prefixMask N K ω := by
  induction I with
  | nil => simp [prefixMask]
  | cons p I ih =>
    rw [List.cons_append,prefixMask,prefixMask]
    simp only [extend,ih]
    ring

namespace Input
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : Input c N P C M)
include h

theorem amplitude {K : List ℕ} (hL : 42 ≤ log N)
    (hb : ProductBound N (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K)) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J) :
    |value (reflectedSample c N P key C) (M / 0.2814) (I ++ K) A| ≤
      1.00001 * 2 ^ I.length / v (I ++ K) * (A.prod * F A.prod / M) := by
  let D := reflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have ht : (A ++ I ++ K).Sublist (P ++ seven) := by rw [he,List.append_assoc]; exact ha.append (List.Sublist.refl _)
  have hs := (List.sublist_append_left (A++I) K).trans ht
  have hi : (I ++ K).Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist (P ++ seven) := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v (I ++ K) := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=I) (J:=[]) hf D h.large (fun p hm => ho p (List.mem_append_left _ hm))
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hs) (by simp) 1
  rw [restrictBy_apply] at hu
  simp only [bits,List.map_nil,List.prod_nil,mul_one] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 42 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / 0.2814 := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith only [h.scale]))
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v (I ++ K) * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mask_split I K]
  have hu' : |(reflection c N - reflectedRef c N P) (fun ω => (prefixMask N I ω * prefixMask N K ω) * packet (hit N) g D.lam 1 A ω)| ≤ (1 + 4 * D.lam 1) * (2^I.length * F A.prod) := by
    refine le_trans (le_of_eq ?_) hu
    congr 2
    funext ω
    ring
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu' (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ 2 ^ I.length * F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)

theorem bound {ξ H S G m u : ℝ} (r : PriceInput c N P ξ t H S G m M)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (reflectedSample c N P key C) t w A k)
    (hl : log I.prod + (H-u)/2 ≤ k*w) :
    |value (reflectedSample c N P key C) (M / 0.2814) I A| ≤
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
  have hb := h.amplitude (key:=key) r.length (h.product_cost r (he.trans (congrArg (J ++ ·) he'))
    ha (u:=u) (by rw [← he']; exact ht) hK) (kernel_cost c N S hH hu)
    (he.trans (congrArg (J ++ ·) he')) ha
  rw [← he'] at hb
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (kernel_payment (S:=S) h.positive hpos hH hu r.time r.positive r.lower r.gap hk)
    (by positivity : 0 ≤ 2^(rest I).length / v I))
  exact le_of_eq (by ring)

end Input
end SpectralChen.Resolvent.Finite.Middle

end
end

/- SpectralChen.Transfer.GlobalResolventMiddleRates -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open Real Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)

def RefPay (H u m a b : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  let f := 2^(rest I).length * vDen I * 100001 * 3 * H * S * poly u
  let d := vNum I * 100000 * 2 * m * 1000000000
  f*a ≤ A*d ∧ f*b ≤ B*d

variable {n K k x y r t H u A B m a b j : ℕ} {I : List ℕ} {G σ μ : ℝ}

theorem moment_poly (u : ℕ) : moment u = (poly u:ℝ)/1000000000 := by
  unfold moment poly SpectralChen.Intervals.Rows.Ordered.Moment.price
  push_cast
  ring

def prefactor (H u μ : ℝ) (I : List ℕ) :=
  2^(rest I).length / v I * (1.00001 * (1.5 * H / μ * moment u))

theorem product_factor (ho : ∀ p ∈ I, 3 ≤ p) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ)
    (h : 2^(rest I).length * vDen I * 100001 * 3 * H * S * poly u * a ≤
      A * (vNum I * 100000 * 2 * m * 1000000000)) :
    prefactor H u μ I * (a/(S:ℝ)) ≤ A/(S:ℝ) := by
  have h' : (2:ℝ)^(rest I).length * vDen I * 100001 * 3 * H * S * poly u * a ≤
      (A:ℝ) * (vNum I * 100000 * 2 * m * 1000000000) := by exact_mod_cast h
  obtain ⟨hn,hd,hv⟩ := ratio ho
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold prefactor
  rw [moment_poly,hv]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hμ)
      (by positivity)) (by positivity)) (by positivity)) (by positivity))
  field_simp
  linarith only [h']

theorem gap_factor {d : ℕ} (hd : 0 < d) (hg : j/(d:ℝ) ≤ G)
    (h : 12*(S*prec)^2 ≤ 100*(b*lower j (2*d))^2) :
    √0.12 * exp (-G/2) ≤ b/(S:ℝ) := by
  have h' : 12*((S:ℝ)*prec)^2 ≤ 100*((b:ℝ)*lower j (2*d))^2 := by exact_mod_cast h
  have he : √0.12 * ((S:ℝ)*prec) ≤ (b:ℝ) * lower j (2*d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.12)]
    linarith only [h']
  have hb : (b:ℝ)*lower j (2*d) ≤ (b:ℝ)*(prec*exp (G/2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (lower_le j (by positivity : 0 < 2*d)).trans
    apply mul_le_mul_of_nonneg_left _ prec_pos.le
    rw [exp_le_exp,Nat.cast_mul,Nat.cast_ofNat,show (j:ℝ)/(2*d) = (j/(d:ℝ))/2 by ring]
    exact div_le_div_of_nonneg_right hg (by norm_num)
  rw [show -G/2 = -(G/2) by ring,exp_neg,←div_eq_mul_inv,div_le_div_iff₀
    (exp_pos _) scale_pos]
  apply le_of_mul_le_mul_right _ prec_pos
  linarith only [he,hb]

def productPrice (w H u σ G μ : ℝ) : Price := fun I k =>
  2^(rest I).length / v I * debit H σ G μ u (k*w)

theorem major_product {g₀ d : ℕ} (K H u : ℕ) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ) (hσ : σ * (S:ℝ)^2 ≤ (a:ℝ)^2)
    (hd : 0 < d) (hg : g₀/(d:ℝ) ≤ G)
    (hb : 12*(S*prec)^2 ≤ 100*(b*lower g₀ (2*d))^2) :
    Major K (productPrice (1/K) H u σ G μ) (RefPay H u m a b) := by
  intro I A B ho hp k
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  obtain ⟨hn,hd',hv⟩ := ratio ho
  have hnn : 0 ≤ prefactor H u μ I := by
    have hM := moment_nonneg (show 0 ≤ (u:ℝ) by positivity)
    unfold prefactor
    rw [hv]
    positivity
  have hx : √σ ≤ a/(S:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow]
    exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr hσ⟩
  have hA := (mul_le_mul_of_nonneg_left hx hnn).trans (product_factor ho hm hμ hp.1)
  have hB := (mul_le_mul_of_nonneg_left (gap_factor hd hg hb) hnn).trans
    (product_factor ho hm hμ hp.2)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hA (exp_pos _).le)
    (mul_le_mul_of_nonneg_right hB (exp_pos _).le))
  unfold productPrice debit prefactor
  rw [show -(G+ k*(1/(K:ℝ)))/2 = -G/2 + -(k*(1/(K:ℝ)))/2 by ring,exp_add]
  exact le_of_eq (by ring)

end SpectralChen.Resolvent.Finite.Middle

end
end

/- SpectralChen.Transfer.GlobalResolventMiddleCheck -/
section
namespace SpectralChen.Resolvent.Finite.Middle
open Real Lanes
variable (z : OpeningGroup) {fast slow : ℕ}

def valid := decide (0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    12*(S*prec)^2 ≤ 100*(z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ z.seed true < lim ∧ z.seed false < lim)

theorem valid_spec (h : valid z = true) :
    0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    12*(S*prec)^2 ≤ 100*(z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ z.seed true < lim ∧ z.seed false < lim :=
  of_decide_eq_true h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_valid (i : ℕ) (hi : i < 7) : valid (groups i) = true := by
  interval_cases i <;> decide +kernel

theorem covers_range (h : valid z = true) (ht : Tables z.K z.n fast slow)
    (k : ℕ) (hk : k*(1/(z.K:ℝ)) ≤ z.H/2) : k < z.n := by
  have hm : (z.H:ℝ)*z.K < 2*z.n := by exact_mod_cast (valid_spec z h).2.2.2.2.1
  have hp := ht.pos
  rw [←div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)] at hk
  exact_mod_cast (show (k:ℝ) < z.n by linarith)

variable (ref : Bool) (x y : ℕ)
def pay (s : ℕ) : Rule :=
  if ref then RefPay z.H (z.H-2*s) z.m z.a z.b else PrimePay (z.H-2*s)

def checkPay (s : ℕ) (I : List ℕ) (A B : ℕ) : Bool :=
  let u := z.H-2*s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    decide (f*z.a ≤ A*d ∧ f*z.b ≤ B*d)
  else decide (S*6*100001*2^I.length*(25000*u+601*193) ≤ A*(100000*193000))

def checkPrice (I : List ℕ) (s : ℕ) :=
  let P := coeff z ref s I
  decide (P.1 < 2^98 ∧ P.2 < 2^98 ∧ I.prod*prec ≤ lower (z.gate I) z.K) &&
    checkPay z ref s I P.1 P.2

def check : List ℕ → Bool
  | [] => saves.all (checkPrice z ref [])
  | p::I =>
    check I && (replay z ref x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then saves.all (checkPrice z ref (p::I)) else true)

def verified :=
  check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening &&
    (initial z ref).check z.n && antiCheck z.n (initial z ref)

def certificate := checkTables z.K z.n && verified z true && verified z false

theorem pay_ok {I : List ℕ} {A B s : ℕ} (h : checkPay z ref s I A B = true) :
    pay z ref s I A B := by
  cases ref <;> simpa [checkPay,pay,PrimePay,RefPay,rest,apply_ite List.length] using h

theorem price_ok {I : List ℕ} {s : ℕ} (h : checkPrice z ref I s = true) :
    QuoteOk z.K (pay z ref s) I (z.gate I) (coeff z ref s I).1 (coeff z ref s I).2 := by
  simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,pay_ok z ref h.2,h.1.2.2⟩

variable {z ref} {cap : ℝ}
theorem tables (h : certificate z = true) :
    Tables z.K z.n (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) := by
  simp only [certificate,Bool.and_eq_true] at h
  exact tables_spec h.1.1

theorem head_ok (h : certificate z = true) (ref : Bool) :
    check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening = true ∧
    (initial z ref).check z.n = true ∧ antiCheck z.n (initial z ref) = true := by
  simp only [certificate,verified,Bool.and_eq_true] at h
  cases ref
  · exact ⟨h.2.1.1,h.2.1.2,h.2.2⟩
  · exact ⟨h.1.2.1.1,h.1.2.1.2,h.1.2.2⟩

theorem bounded (h : certificate z = true) (ref : Bool) :
    (initial z ref).bounded z.n :=
  Pair.check_spec (head_ok h ref).2.1

theorem antitone (h : certificate z = true) (ref : Bool) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref)) :=
  anti_spec hc (head_ok h ref).2.2

end SpectralChen.Resolvent.Finite.Middle
end

/- SpectralChen.Transfer.GlobalResolventMiddleReplay -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open Real Lanes
open OpeningGroup (capInt rate cap_le)

variable {z : OpeningGroup} {ref : Bool} {x y : ℕ}
    {D : Sample} {a t cap seed : ℝ} {L J I : List ℕ} {X : Pair} {prices : ℕ → Price}

structure Ready (z : OpeningGroup) (ref : Bool) (x y : ℕ) (D : Sample)
    (a t cap seed : ℝ) (L : List ℕ) (prices : ℕ → Price) : Prop where
  valid : Middle.valid z = true
  tables : Tables z.K z.n x y
  coeff : 0 < a
  time : t ≤ z.H/2
  odd : ∀ p ∈ L, 3 ≤ p
  bound : Cap D a cap L
  pos : 0 ≤ cap
  top : cap ≤ val (capInt ref)
  seed_le : seed ≤ val (z.seed ref)
  start : Covers D a t (1/z.K) L [] (fun _ => (seed,cap))
  major : ∀ u, Major z.K (prices u) (pay z ref u)
  charge : ∀ {J I A k}, L = J ++ I → A.Sublist J → Finite.Fits D t (1/z.K) A k →
    ∀ u : ℕ, log I.prod + u ≤ k*(1/(z.K:ℝ)) → |value D a I A| ≤ prices u I k

namespace Ready
variable (h : Ready z ref x y D a t cap seed L prices)
include h

theorem update (he : L = J ++ I) (hx : X.wide z.n)
    (hc : Covers D a t (1/z.K) J I (view z.n cap X))
    (l : List ℕ) (hp : l.all (checkPrice z ref I) = true) :
    (readjust z ref x y I X l).wide z.n ∧
    Covers D a t (1/z.K) J I (view z.n cap (readjust z ref x y I X l)) := by
  induction l with
  | nil => exact ⟨hx,hc⟩
  | cons u l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨hw,hs⟩ := ih hp.2
    let X' := readjust z ref x y I X l
    let A := (Middle.coeff z ref u I).1
    let B := (Middle.coeff z ref u I).2
    let j := z.gate I + u*z.K
    have hu := price_ok z ref hp.1
    have hh {k : ℕ} (hk : k < z.n) :=
      lane_head hk hw (quote_small z.n A B x y) j
    rw [readjust]
    change (refresh z.n j A B x y X').wide z.n ∧
      Covers D a t (1/z.K) J I (view z.n cap (refresh z.n j A B x y X'))
    constructor
    · constructor
      · intro k hk
        rw [refresh,(hh hk).1]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hw.1 k hk)
        · exact hw.1 k hk
      · intro k hk
        rw [refresh,(hh hk).2]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hw.2 k hk)
        · exact hw.2 k hk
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
    have hi := covers_range z h.valid h.tables k
      (hk.trans ((sub_le_self _ hn).trans h.time))
    have hv := hs T ha hact k hk
    rw [view_at _ _ hi] at hv
    rw [refresh,view_at _ _ hi,(hh hi).1,(hh hi).2]
    by_cases hj : j ≤ k
    · have hk' : log I.prod + u ≤ k*(1/(z.K:ℝ)) := by
        have hpos := h.tables.pos
        apply le_trans (add_le_add_left (log_bound hp' hpos hu.shift) _)
        rw [← div_eq_mul_one_div]
        have hj' : (z.gate I:ℝ) + u*z.K ≤ k := by exact_mod_cast hj
        field_simp
        linarith only [hj']
      have hb := (h.charge he ha hk u hk').trans
        ((h.major u).quote_bound h.tables ho hu.charge hu.sizeA hu.sizeB hi)
      rw [ite_eq_left hj,ite_eq_left hj,val_min,val_min]
      exact ⟨le_min hv.1 ((le_abs_self _).trans hb),le_min (hv.2.trans (min_le_left _ _))
        (le_min (hv.2.trans (min_le_right _ _)) ((neg_le_abs _).trans hb))⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact hv

theorem replay_ok (he : L = J ++ I) (hc : check z ref x y I = true) :
    Covers D a t (1/z.K) J I (view z.n cap (replay z ref x y I)) := by
  have hc' : capInt ref < lim := by cases ref <;> decide
  induction I generalizing J with
  | nil =>
    have hb : z.seed ref < lim := by
      obtain ⟨_,_,_,_,_,h₁,h₂⟩ := valid_spec z h.valid
      cases ref
      · exact h₂
      · exact h₁
    have hx : (Lanes.start z.n (capInt ref) (z.seed ref)).bounded z.n :=
      ⟨fits_fill _ hb,fits_fill _ hc'⟩
    rw [List.append_nil] at he
    subst J
    exact (h.update (by simp) hx.wide
      (h.start.guards h.time (guards_start hc' hb h.top h.seed_le
        (covers_range z h.valid h.tables))) saves hc).2
  | cons p I ih =>
    simp only [check,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := z.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid z.n h.pos (replay z ref x y I)
    obtain ⟨ha,hj⟩ := hr.bounds h.tables.pos
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hc' hr.upper h.top (covers_range z h.valid h.tables) (z.shift p))
    rw [replay]
    split
    · rename_i hp
      rw [ite_eq_left hp] at hc
      exact (h.update he (step_wide hx hx.wide hc' hr.upper _) h₂ saves hc.2).2
    · exact h₂

end Ready
end SpectralChen.Resolvent.Finite.Middle

end
end

/- SpectralChen.Transfer.GlobalResolventEarlierCost -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Earlier
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset

variable {c : Cell} {N d : ℕ} {H G S M m t u : ℝ}

def kernel (c : Cell) (N : ℕ) (H S u : ℝ) (d : ℕ) := 1.265 * Middle.kernel c N H S u d

theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) :
    ModulusCost (kernel c N H S u) := by
  have h := Middle.kernel_cost c N S hH hu
  refine ⟨fun d => mul_nonneg (by norm_num) (h.pos d),
    fun p d hp => mul_le_mul_of_nonneg_left (h.down p d hp) (by norm_num),?_⟩
  intro p d hp
  rw [kernel,kernel,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.up p d hp) (by norm_num)

private theorem cost_comparison {m S a t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hs : 0.741*m ≤ S) (ha : a ≤ 0.162*t) :
    1.088 * √(m + a) ≤ 1.265 * (√S + √(0.12*t)) := by
  have hs' : 0 ≤ S := by linarith
  have h : 1.088 * √(m + a) ≤ 1.088 * √(m + 0.162*t) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add le_rfl ha)) (by norm_num)
  apply h.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,add_sq,sq_sqrt (by positivity),sq_sqrt hs',sq_sqrt (by positivity)]
  linarith only [hm,hs,ht,show 0 ≤ 2*√S*√(0.12*t) by positivity]

private theorem moment_comparison {J : ℝ} (hj : 0 ≤ J) (hJ : J ≤ 0.465)
    (hd : log d ≤ u/2) :
    Moment.price (0.962+J*log d) J ≤ 1.088 * Middle.moment u := by
  have hl := log_natCast_nonneg d
  have hu : 0 ≤ u := by linarith
  have ha := add_le_add (le_refl (0.962:ℝ)) (mul_le_mul hJ hd hl (by norm_num))
  have hb := pow_le_pow_left₀ (by positivity) ha 2
  have hc := mul_le_mul ha hJ hj (by positivity)
  have hJ' := pow_le_pow_left₀ hj hJ 2
  unfold Middle.moment Moment.price
  linarith only [hb,hc,hJ',hu,sq_nonneg u]

open SpectralChen.Intervals SmoothingLimit

theorem kernel_T9 {R : ℕ} (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : R.Coprime d)
    {J : ℝ} (hj : 0 ≤ J) (hJ : J ≤ 0.465)
    (ht : c.T5 d J 0.962) (hS : 0.741 * Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ u/2)
    (hsp : spacing (c.short N) c.Q ≤ 0.162*exp (c.b-2*c.Y)) :
    |c.L N (Cell.residue R d) - c.L N (Cell.reference d)| / ((N:ℝ)/6) ≤
      kernel c N H S u d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ Fourier.mass (c.short N) := by unfold Fourier.mass; positivity
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hu : 0 ≤ u := by linarith only [hd',log_natCast_nonneg d]
  have hm := c.T8_T9_target hn hz hD hY hd hc hj (by norm_num) ht
  have hmo := moment_comparison hj hJ hd'
  have hcost : 1.088 * c.cost N d ≤ 1.265 * (√S + √(0.12*exp (c.b-2*c.Y)/d)) := by
    rw [mul_div_assoc]
    apply cost_comparison hS' (by positivity) hS
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsp (by positivity)
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Moment.price (0.962+J*log d) J * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.962+J*log d) J := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := Middle.moment_nonneg hu

  let k := 3*H/(2*√(N:ℝ))
  have hk : 0 ≤ k := by unfold k; positivity
  have h₄ := mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity : 0 ≤ 2*√(N:ℝ))) hmo h₂ hk
  apply (mul_le_mul_of_nonneg_right h₄ h₁).trans
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left hcost
    (by positivity : 0 ≤ k * Middle.moment u)) ?_)
  · exact le_of_eq (by unfold k; ring)
  · exact le_of_eq (by unfold kernel Middle.kernel k; ring)

end SpectralChen.Resolvent.Finite.Earlier

end
end

/- SpectralChen.Transfer.GlobalResolventMiddleCert -/
section
namespace SpectralChen.Resolvent.Finite.Middle
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert0 : certificate (groups 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert1 : certificate (groups 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert2 : certificate (groups 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert3 : certificate (groups 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert4 : certificate (groups 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert5 : certificate (groups 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert6 : certificate (groups 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem all_checked (i : ℕ) (hi : i < 7) : certificate (groups i) = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6

end SpectralChen.Resolvent.Finite.Middle
end

/- SpectralChen.Transfer.GlobalResolventEarlierOpening -/
section
namespace SpectralChen.Resolvent.Finite.Earlier
open Lanes
open OpeningGroup (capInt)
open Middle (coeff checkPrice valid valid_spec)
def groups : ℕ → OpeningGroup
  | 0 => ⟨56,57,32,913,679809640936312,4152385720401415,2960,256,4324428607700490,4812662691598⟩
  | 1 => ⟨57,58,32,929,696975785851861,4201826541233244,3016,256,4350097061603742,4314042955238⟩
  | 2 => ⟨58,59,32,945,690288106131612,4185568827178192,3072,256,4341673204009404,3867083112251⟩
  | 3 => ⟨59,60,32,961,706998432009636,4245269849241686,3120,256,4372527382548001,3521019242022⟩
  | 4 => ⟨60,61,32,977,696071724654972,4186061538074315,3176,256,4341928739975066,3156221250000⟩
  | 5 => ⟨61,62,32,993,708630122321487,4243900095912045,3232,256,4371821918896870,2829218443359⟩
  | 6 => ⟨62,64,32,1025,684877906959200,4191544458643243,3280,256,4344771347499496,2576032707286⟩
  | _ => ⟨64,67,32,1073,693662566495436,4214596319655240,3376,256,4356702240768402,2135606123725⟩

def saves : List ℕ := List.range 16
variable (z : OpeningGroup) (ref : Bool) (x y : ℕ)

def replay : List ℕ → Pair
  | [] => Middle.readjust z ref x y [] (Lanes.start z.n (capInt ref) (z.seed ref)) saves
  | p::I =>
    let Y := z.next ref p (replay I)
    if p ≤ 19 then Middle.readjust z ref x y (p::I) Y saves else Y

def first := replay z ref x y opening
def initial := first z ref (fast z.K z.n) (slow z.K z.n)

def check : List ℕ → Bool
  | [] => saves.all (checkPrice z ref [])
  | p::I =>
    check I && (replay z ref x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then saves.all (checkPrice z ref (p::I)) else true)

def verified :=
  check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening &&
    (initial z ref).check z.n && antiCheck z.n (initial z ref)

def certificate := checkTables z.K z.n && verified z true && verified z false

variable {z ref} {cap : ℝ}
theorem tables (h : certificate z = true) :
    Tables z.K z.n (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) := by
  simp only [certificate,Bool.and_eq_true] at h
  exact tables_spec h.1.1

theorem head_ok (h : certificate z = true) (ref : Bool) :
    check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening = true ∧
    (initial z ref).check z.n = true ∧ antiCheck z.n (initial z ref) = true := by
  simp only [certificate,verified,Bool.and_eq_true] at h
  cases ref
  · exact ⟨h.2.1.1,h.2.1.2,h.2.2⟩
  · exact ⟨h.1.2.1.1,h.1.2.1.2,h.1.2.2⟩

theorem bounded (h : certificate z = true) (ref : Bool) :
    (initial z ref).bounded z.n :=
  Pair.check_spec (head_ok h ref).2.1

theorem antitone (h : certificate z = true) (ref : Bool) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref)) :=
  anti_spec hc (head_ok h ref).2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_valid (i : ℕ) (hi : i < 8) : valid (groups i) = true := by
  interval_cases i <;> decide +kernel

end SpectralChen.Resolvent.Finite.Earlier
end

/- SpectralChen.Transfer.GlobalResolventMiddleInitial -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Middle
open Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)
variable {z : OpeningGroup}

private theorem credit (H u : ℕ) : (H:ℝ) - 2*u ≤ ↑(H-2*u:ℕ) := by
  have hp : (H:ℝ) ≤ ↑(H-2*u:ℕ) + 2*u := by exact_mod_cast (show H ≤ H-2*u + 2*u by omega)
  linarith

open Real SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_initial (hv : valid z = true) (h : certificate z = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ opening)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J opening
      (view z.n 1.0005 (initial z false)) :=
by
  have hc := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  let ps := fun u : ℕ => primePrice (1/z.K) ↑(z.H-2*u:ℕ)
  have hp : Ready z false (fast z.K z.n) (slow z.K z.n) (data N q cutoff key P)
      1 t 1.0005 (2*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [hr,htime],hc.odd,hc.cap_bound,
      by norm_num,OpeningGroup.cap_le false,(z.seed_val false).symm.le,
      prime_seed hc hr,fun _ => major_prime _ _,?_⟩
    intro K I A k he' ha hk u hu
    have hm := B.price G he' ha htime hr le_rfl
      (show log I.prod ≤ k*(1/(z.K:ℝ)) by linarith only [hu,Nat.cast_nonneg (α:=ℝ) u]) hk
    apply hm.trans
    unfold raw ps primePrice
    have hη : 0 ≤ eta := by unfold eta; norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [hu,credit z.H u]) hη) le_rfl) (by positivity))
      (exp_pos _).le
  exact hp.replay_ok he (head_ok h false).1

theorem reflected_initial (hv : valid z = true) (h : certificate z = true)
    (hs : Input c N P C M)
    (r : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (initial z true)) :=
by
  have hc := hs.finite_product_cap (key:=key)
  let ps := fun u : ℕ => productPrice (1/z.K) z.H ↑(z.H-2*u:ℕ)
    (val z.W) (z.G/z.d) (val z.m)
  have hp : Ready z true (fast z.K z.n) (slow z.K z.n) (reflectedSample c N P key C)
      (M/0.2814) t 1.007 (13*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [r.time,r.within,r.height],hc.odd,
      hc.cap_bound,by norm_num,OpeningGroup.cap_le true,(z.seed_val true).symm.le,
      hs.product_seed r.height,?_,?_⟩
    · intro u
      obtain ⟨hm,hd,hW,hb,_⟩ := valid_spec z hv
      have hW' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
        have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hW
        have := positive
        unfold val
        field_simp
        exact hw
      exact major_product _ _ _ hm le_rfl hW' hd le_rfl hb
    · intro K I A k he' ha hk u hu
      exact hs.bound r he' ha hk (u:=↑(z.H-2*u:ℕ)) (by linarith only [hu,credit z.H u])
  exact hp.replay_ok he (head_ok h true).1

end SpectralChen.Resolvent.Finite.Middle

end
end

/- SpectralChen.Transfer.GlobalResolventEarlierRows -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Earlier
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep

open Middle (Input rest debit)

structure PriceInput (c : Cell) (N : ℕ) (P : List ℕ) (ξ t H S G m M : ℝ) : Prop where
  length : 42 ≤ log N
  height : c.b ≤ H
  within : log N ≤ c.b
  time : t ≤ log N / 2
  upper : 2 ≤ exp ξ
  width : ξ ≤ c.Y-c.h
  range : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ
  short : 0.741 * Fourier.mass (c.short N) ≤ S
  long : ∃ α : ℝ, 0 ≤ α ∧ α ≤ 0.465 ∧ ∀ d : ℕ, c.T5 d α 0.962
  gap : G ≤ t-c.b+2*c.Y
  positive : 0 < m
  lower : m ≤ M/1.265

  z3 : 3 ≤ c.z
  spacing : Fourier.spacing (c.short N) c.Q ≤ 0.162 * exp (c.b-2*c.Y)

namespace PriceInput
variable {c : Cell} {N : ℕ} {P I J A K : List ℕ} {ξ t H S G m M w C key u : ℝ}
variable (h : Input c N P C M) (r : PriceInput c N P ξ t H S G m M)
include h r

theorem cost (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ u/2)
    {L : List ℕ} (hl : L.Nodup) (hL : L ⊆ A ++ I)
    {R : ℕ} (hc : R.Coprime L.prod) :
    |c.L N (Cell.residue R L.prod) - c.L N (Cell.reference L.prod)| / ((N:ℝ)/6) ≤
      kernel c N H S u L.prod := by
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
  obtain ⟨α,hα,hα',ht₀⟩ := r.long
  exact kernel_T9 h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc hα hα' (ht₀ _) r.short r.height hb r.spacing

theorem product_cost (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J)
    (ht : log A.prod + log (I ++ K).prod ≤ u/2) (hK : K = [] ∨ K = [3]) :
    ProductBound N (restrictBy (reflection c N - reflectedRef c N P) (prefixMask N K))
      (A ++ I) (kernel c N H S u) := by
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
  have h₀ : |(reflection c N - reflectedRef c N P) (bits N L)| ≤ kernel c N H S u L.prod := by
    have hs' : L ⊆ A ++ I ++ K := fun _ hm => List.mem_append_left _ (hl hm)
    rw [reflected_trace h.nodup hd (List.Subset.trans hs' hs.subset)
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
  rw [Middle.three_trace r.z3 h.support h.nodup hd' (List.Subset.trans hs' hs.subset)
    (fun p hm => hp p (hs' hm)) hot,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  have hk := cost h r he ha ht hd' (by rw [← List.append_assoc]; exact hs')
    (R:=Middle.other N L.prod) (by rw [List.prod_cons]; exact Middle.other_coprime h3 hc3 hc)
  rw [List.prod_cons] at hk
  exact hk.trans ((kernel_cost c N S (c.bpos.le.trans r.height)
    (show 0 ≤ u by linarith only [ht,log_natCast_nonneg A.prod,
      log_natCast_nonneg (I ++ [3]).prod])).down 3 _ le_rfl)

theorem bound
    (he : P ++ seven = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (reflectedSample c N P key C) t w A k)
    (hl : log I.prod + (H-u)/2 ≤ k*w) :
    |value (reflectedSample c N P key C) (M / 0.2814) I A| ≤
      2^(rest I).length / v I * Middle.debit H S G m u (k*w) := by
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
  have hb := h.amplitude (key:=key) r.length (product_cost h r (he.trans (congrArg (J ++ ·) he'))
    ha (u:=u) (by rw [← he']; exact ht) hK) (kernel_cost c N S hH hu)
    (he.trans (congrArg (J ++ ·) he')) ha
  rw [← he'] at hb
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Middle.kernel_payment (S:=S) h.positive hpos hH hu r.time r.positive r.lower r.gap hk)
    (by positivity : 0 ≤ 2^(rest I).length / v I))
  exact le_of_eq (by unfold kernel; ring)

end PriceInput
end SpectralChen.Resolvent.Finite.Earlier

end
end

/- SpectralChen.Transfer.GlobalResolventEarlierCert -/
section
namespace SpectralChen.Resolvent.Finite.Earlier
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert0 : certificate (groups 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert1 : certificate (groups 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert2 : certificate (groups 2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert3 : certificate (groups 3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert4 : certificate (groups 4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert5 : certificate (groups 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert6 : certificate (groups 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert7 : certificate (groups 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem all_checked (i : ℕ) (hi : i < 8) : certificate (groups i) = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7

end SpectralChen.Resolvent.Finite.Earlier
end

/- SpectralChen.Transfer.GlobalResolventEarlierInitial -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite.Earlier
open Real Lanes
open OpeningGroup (capInt rate cap_le)
open Middle (Ready valid_spec covers_range Input)
variable {z : OpeningGroup} {ref : Bool} {x y : ℕ}
    {D : Sample} {a t cap seed : ℝ} {L J I : List ℕ} {X : Pair} {prices : ℕ → Price}

section
variable (h : Ready z ref x y D a t cap seed L prices)
include h

theorem replay_ok (he : L = J ++ I) (hc : check z ref x y I = true) :
    Covers D a t (1/z.K) J I (view z.n cap (replay z ref x y I)) := by
  have hc' : capInt ref < lim := by cases ref <;> decide
  induction I generalizing J with
  | nil =>
    have hb : z.seed ref < lim := by
      obtain ⟨_,_,_,_,_,h₁,h₂⟩ := valid_spec z h.valid
      cases ref
      · exact h₂
      · exact h₁
    have hx : (Lanes.start z.n (capInt ref) (z.seed ref)).bounded z.n :=
      ⟨fits_fill _ hb,fits_fill _ hc'⟩
    rw [List.append_nil] at he
    subst J
    exact (h.update (by simp) hx.wide
      (h.start.guards h.time (guards_start hc' hb h.top h.seed_le
        (covers_range z h.valid h.tables))) saves hc).2
  | cons p I ih =>
    simp only [check,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := z.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid z.n h.pos (replay z ref x y I)
    obtain ⟨ha,hj⟩ := hr.bounds h.tables.pos
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hc' hr.upper h.top (covers_range z h.valid h.tables) (z.shift p))
    rw [replay]
    split
    · rename_i hp
      rw [ite_eq_left hp] at hc
      exact (h.update he (step_wide hx hx.wide hc' hr.upper _) h₂ saves hc.2).2
    · exact h₂

end
open SpectralChen.Intervals.Rows.Quadratic (eta)
private theorem credit (H u : ℕ) : (H:ℝ) - 2*u ≤ ↑(H-2*u:ℕ) := by
  have hp : (H:ℝ) ≤ ↑(H-2*u:ℕ) + 2*u := by exact_mod_cast (show H ≤ H-2*u + 2*u by omega)
  linarith

open Real SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_initial (hv : Middle.valid z = true) (h : certificate z = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ opening)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J opening
      (view z.n 1.0005 (initial z false)) :=
by
  have hc := finite_prime_cap (key:=key) B.hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  let ps := fun u : ℕ => primePrice (1/z.K) ↑(z.H-2*u:ℕ)
  have hp : Ready z false (fast z.K z.n) (slow z.K z.n) (data N q cutoff key P)
      1 t 1.0005 (2*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [hr,htime],hc.odd,hc.cap_bound,
      by norm_num,OpeningGroup.cap_le false,(z.seed_val false).symm.le,
      prime_seed hc hr,fun _ => major_prime _ _,?_⟩
    intro K I A k he' ha hk u hu
    have hm := B.price G he' ha htime hr le_rfl
      (show log I.prod ≤ k*(1/(z.K:ℝ)) by linarith only [hu,Nat.cast_nonneg (α:=ℝ) u]) hk
    apply hm.trans
    unfold raw ps primePrice
    have hη : 0 ≤ eta := by unfold eta; norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [hu,credit z.H u]) hη) le_rfl) (by positivity))
      (exp_pos _).le
  exact replay_ok hp he (head_ok h false).1

theorem reflected_initial (hv : Middle.valid z = true) (h : certificate z = true)
    (hs : Input c N P C M)
    (r : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (initial z true)) :=
by
  have hc := hs.finite_product_cap (key:=key)
  let ps := fun u : ℕ => Middle.productPrice (1/z.K) z.H ↑(z.H-2*u:ℕ)
    (val z.W) (z.G/z.d) (val z.m)
  have hp : Ready z true (fast z.K z.n) (slow z.K z.n) (reflectedSample c N P key C)
      (M/0.2814) t 1.007 (13*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables h,hc.coeff,by linarith only [r.time,r.within,r.height],hc.odd,
      hc.cap_bound,by norm_num,OpeningGroup.cap_le true,(z.seed_val true).symm.le,
      hs.product_seed r.height,?_,?_⟩
    · intro u
      obtain ⟨hm,hd,hW,hb,_⟩ := valid_spec z hv
      have hW' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
        have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hW
        have := positive
        unfold val
        field_simp
        exact hw
      exact Middle.major_product _ _ _ hm le_rfl hW' hd le_rfl hb
    · intro K I A k he' ha hk u hu
      exact PriceInput.bound hs r he' ha hk (u:=↑(z.H-2*u:ℕ)) (by linarith only [hu,credit z.H u])
  exact replay_ok hp he (head_ok h true).1

end SpectralChen.Resolvent.Finite.Earlier

end
end

/- SpectralChen.Transfer.GlobalResolventLowerLadder -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open Real Finset DirichletCharacter SpectralChen.Resolvent
open scoped Classical
local instance weiRootsGlobalResolventLowerLadder (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m

variable {p d N : ℕ} {w : ℕ → ℝ} {M ε : ℝ}

theorem mean_norm {X Y Z : ℂ} {f e e' : ℝ} (hf : 1 ≤ f)
    (he : Z + X = (f:ℂ) * (X-Y)) (hx : ‖X‖ ≤ e) (hz : ‖Z‖ ≤ (f-1)*e') :
    ‖Y‖ ≤ (2*(1-1/f))*((e+e')/2) := by
  have hf' : 0 < f := by linarith only [hf]
  have h : (f:ℂ) * Y = ((f-1:ℝ):ℂ) * X - Z := by
    push_cast
    linear_combination he
  have hu := norm_sub_le (((f-1:ℝ):ℂ) * X) Z
  rw [← h,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hf',abs_of_nonneg (sub_nonneg.mpr hf)] at hu
  apply le_of_mul_le_mul_left _ hf'
  have hl : f * (2*(1-1/f)*((e+e')/2)) = (f-1)*(e+e') := by field_simp
  rw [hl]
  linarith only [hu,hz,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hf)]

theorem Band.mix [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    {δ : ℝ} (h' : Band N d w M δ) (hw : Support N (p*d) w) (hc : p.Coprime d) (hN : N.Coprime p)
    (hp : p.Prime) :
    Band N d (off N p w) ((1-g p)*M) (2*(1-g p)*((δ+ε)/2)) := by
  intro χ
  have hf : 1 ≤ (p.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hp.pos)
  have hg : g p = 1/(p.totient:ℝ) := by
    rw [g,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hfn : (p.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  rw [hg]
  refine mean_norm hf ?_ (h' χ) (h.nonprincipal hc χ)
  have ht := modes hw hN χ
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ,ite_eq_left hχ]
    push_cast
    field_simp
    linear_combination ht
  · simpa [hχ] using ht

theorem Band.combine [NeZero d] {δ : ℝ} (h : Band N (p*d) w M ε)
    (h' : Band N d w M δ) (hw : Support N (p*d) w)
    (hc : p.Coprime d) (hp : Nat.Prime p) (ho : 3 ≤ p) (he : 0 ≤ δ) (hs : δ ≤ ε) :
    Band N d (if p ∣ N then w else off N p w)
      ((if p ∣ N then 1 else 1-g p)*M) (2*(1-g p)*((δ+ε)/2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases ha : p ∣ N
  · rw [ite_eq_left ha,ite_eq_left ha,one_mul]
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast ho
    have hg : g p ≤ 1/2 := by
      unfold g
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h'.widen ((show δ ≤ (δ+ε)/2 by linarith).trans
      (le_mul_of_one_le_left (by linarith) (by linarith)))
  · rw [ite_eq_right ha,ite_eq_right ha]
    exact h.mix h' hw hc (hp.coprime_iff_not_dvd.mpr ha).symm hp

theorem Band.ladder {I : List ℕ} [NeZero d] {a b : ℝ} (hd : I.Nodup)
    (hp : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ m, m ∣ I.prod → Band N (m*d) w M (a+b*log m))
    (hw : Support N (I.prod*d) w) :
    Band N d (masked N I w) (prob N I * M) (2^I.length * v I * (a+b*log I.prod/2)) := by
  induction I generalizing w M a b with
  | nil =>
    simpa [mask_empty,prob,independent,prefixMask,v] using h 1 (by simp)
  | cons p I ih =>
    obtain ⟨hpn,hi⟩ := List.nodup_cons.mp hd
    obtain ⟨hprime,ho,hp1⟩ := hp p List.mem_cons_self
    have hp' := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hp2 := head_coprime hprime hpn (fun q hq => (hp' q hq).1)
    have hI := list_primes_pos (J:=I) fun q hq => (hp' q hq).1
    rw [List.prod_cons,mul_assoc] at hw
    have hs : Support N (I.prod*d) (if p ∣ N then w else off N p w) := by
      split
      · exact hw.drop
      · exact hw.exclude
    have hlog := log_natCast_nonneg p
    have hgp : 0 ≤ 1-g p := sub_nonneg.mpr (g_pos ho).2.le
    have hw' : ∀ m, m ∣ I.prod →
        Band N (m*d) (if p ∣ N then w else off N p w)
          ((if p ∣ N then 1 else 1-g p)*M)
          (2*(1-g p)*(a+b*log p/2) + 2*(1-g p)*b * log m) := by
      intro m hm
      have mpos := Nat.pos_of_dvd_of_pos hm hI
      have ppos := hprime.pos
      have : NeZero (m*d) := ⟨(Nat.mul_pos mpos (NeZero.pos _)).ne'⟩
      have h₁ := h m (by rw [List.prod_cons]; exact dvd_mul_of_dvd_right hm p)
      have h₂ := h (p*m) (by rw [List.prod_cons]; exact Nat.mul_dvd_mul_left _ hm)
      rw [mul_assoc,Nat.cast_mul,log_mul (by positivity) (by positivity)] at h₂
      have h₃ : Support N (p*(m*d)) w := fun n hn hc =>
        (hw n hn hc).of_dvd_right (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hm (dvd_refl d)))
      have h₄ := h₂.combine h₁ h₃
        (Nat.coprime_mul_iff_right.mpr ⟨hp2.of_dvd_right hm,hp1⟩)
        hprime ho (add_nonneg ha (mul_nonneg hb (log_natCast_nonneg m)))
        (by linarith only [mul_nonneg hb hlog])
      exact h₄.widen (le_of_eq (by ring))
    have hu := ih hi hp' (by positivity) (by positivity) hw' hs
    rw [prob_cons hd,List.length_cons,pow_succ,v,List.prod_cons,Nat.cast_mul,
      log_mul (by have := hprime.pos; positivity) (by positivity)]
    rw [show (if p ∣ N then 1 else 1-g p)*prob N I*M =
        prob N I * ((if p ∣ N then 1 else 1-g p)*M) by ring]
    exact (hu.congr (fun _ hn => mask_rec N p I w hn)).widen (le_of_eq (by ring))

end SpectralChen.Intervals.Rows.Quadratic.Local

end
end

/- SpectralChen.Transfer.GlobalResolventLowerMark -/
section
noncomputable section
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SignedReflection.Targets
open Finset Real
open scoped Classical

variable {N q b d : ℕ} {z : ℝ} {P J I K : List ℕ}

theorem marked_band (G : GRH) [NeZero d]
    (hD : 3 ≤ log d) (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10)) (h : (d:ℝ) ≤ √N)
    (he : ∀ p, Nat.Prime p → p ∣ d → p ∈ starPrimes N z b) :
    Band N d (starWeight N (starPrimes N z b)) ((N:ℝ)/6)
      (√N * (eta * log d - 0.061)) := by
  intro χ
  have hc := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have hf := (Nat.cast_le.mpr hc).trans h
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hlog := log_le_log (Nat.cast_pos.mpr (NeZero.pos χ.conductor) :
    (0:ℝ) < χ.conductor) (Nat.cast_le.mpr hc)
  rw [induced_star he]
  have hstar := G.quadratic_star hL hz b hf χ.primitiveCharacter_isPrimitive
  have hstar' : ‖starQ N (starPrimes N z b) χ.primitiveCharacter -
      centerTerm N χ.conductor‖ ≤ √N * (eta * log d - 0.061) := by
    apply hstar.trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    unfold C eta delta
    split
    · rename_i he
      rw [he,Nat.cast_one,log_one]
      linarith only [hD]
    · linarith only [hlog]
  by_cases hh : χ = 1 <;>
    simpa [hh, centerTerm,delta,← DirichletCharacter.eq_one_iff_conductor_eq_one] using hstar'

theorem Base.marked_slice (B : Base N q b z P) (G : GRH) (hm : 3 ≤ log q)
    (hR : P ++ seven = K ++ I) (hJ : J.Nodup) (hs : J ⊆ K) (ha : ∀ p ∈ J, ¬ p ∣ N)
    (h : ((I.prod*(q*J.prod):ℕ):ℝ) ≤ √N) :
    |(SpectralChen.Resolvent.primeRows N z q - primeReference P q) (joint N I J)| ≤
       2^I.length * v I * (6/√N * (eta * (log ((q*J.prod:ℕ):ℝ) + log I.prod/2) - 0.061)) := by
  have hk : J ⊆ P ++ seven := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj,hej⟩ := B.arith hk
  obtain ⟨hip,hqi,hei⟩ := B.arith hi
  have hd := B.nodup
  rw [hR] at hd
  obtain ⟨_,hid,hdis⟩ := List.nodup_append.mp hd
  have hh : ∀ p ∈ I, Nat.Prime p ∧ 3 ≤ p ∧ p.Coprime (q * J.prod) := by
    intro p hp
    refine ⟨hip p hp,((B.cover p).mp (hi hp)).2.1, Nat.coprime_mul_iff_right.mpr
        ⟨(B.clear p (hi hp)).symm,head_coprime (hip p hp) ?_ hj⟩⟩
    exact fun h' => hdis p (hs h') p hp rfl
  have hne := Nat.mul_pos B.positive (list_primes_pos hj)
  have hne' := Nat.mul_pos (list_primes_pos hip) hne
  have : NeZero (q * J.prod) := ⟨hne.ne'⟩
  have : NeZero (I.prod*(q*J.prod)) := ⟨hne'.ne'⟩
  have he : ∀ p, Nat.Prime p → p ∣ I.prod*(q*J.prod) → p ∈ starPrimes N z b := by
    intro p hp hv
    rcases hp.dvd_mul.mp hv with hd | hd
    · exact hei p hp hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr (B.single p hp hd),hp⟩)
    · exact hej p hp hd
  have hc := Nat.coprime_mul_iff_right.mpr ⟨B.unit,list_coprime (J:=J)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  have het : 0 ≤ eta := by unfold eta; norm_num
  have hll := log_natCast_nonneg (I.prod*(q*J.prod))
  have hqm : 3 ≤ log ((q*J.prod:ℕ):ℝ) := by
    rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr B.positive.ne')
      (Nat.cast_ne_zero.mpr (list_primes_pos hj).ne')]
    linarith only [hm,log_natCast_nonneg J.prod]
  let e := √N * (eta * log ((q*J.prod:ℕ):ℝ) - 0.061)
  let f := √N * eta
  have hp : 0 ≤ e := by
    apply mul_nonneg (sqrt_nonneg _)
    unfold eta
    linarith only [hqm]
  have hladd : ∀ m, m ∣ I.prod →
      Band N (m*(q*J.prod)) (starWeight N (starPrimes N z b)) ((N:ℝ)/6) (e+f*log m) := by
    intro m hmd
    have hmp := Nat.pos_of_dvd_of_pos hmd (list_primes_pos hip)
    have hm' : m*(q*J.prod) ∣ I.prod*(q*J.prod) := Nat.mul_dvd_mul hmd (dvd_refl _)
    have : NeZero (m*(q*J.prod)) := ⟨(Nat.mul_pos hmp hne).ne'⟩
    have hlog : log ((m*(q*J.prod):ℕ):ℝ) = log m + log ((q*J.prod:ℕ):ℝ) := by
      rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    apply (marked_band G (d:=m*(q*J.prod)) (by linarith only [hlog,hqm,log_natCast_nonneg m]) B.low B.top
      ((Nat.cast_le.mpr (Nat.le_of_dvd hne' hm')).trans h)
      (fun p hp hd => he p hp (hd.trans hm'))).widen
    rw [hlog]
    exact le_of_eq (by unfold e f; ring)
  have hw := (Band.ladder hid hh hp (show 0 ≤ f by unfold f; positivity)
    hladd (star_support he)).ap_bound hc
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : 0 < (J.prod.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (list_primes_pos hj))
  have heq : 1/(q.totient:ℝ) * (prob N I * (J.map g).prod) =
      (prob N I * ((N:ℝ)/6) / (q*J.prod).totient) / ((N:ℝ)/6) := by
    rw [Nat.totient_mul hqj,Nat.cast_mul,← totient_list hJ hj]
    field_simp
  rw [LinearMap.sub_apply,joint_observation B.unit B.rad hqj hJ hj ha,
    joint_reference hR B.nodup hJ hs ha,heq,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  have hsqrt : 0 < √N := by positivity
  apply le_of_eq
  unfold e f
  field_simp
  rw [Real.sq_sqrt hn.le]
  <;> ring

end SignedReflection.Packets.FinitePrime
end
end

/- SpectralChen.Transfer.GlobalResolventLowerPrice -/
section
noncomputable section
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite SpectralChen.SignedStep
open SignedReflection.Targets
open Real

variable {N q b k : ℕ} {z key t h l r : ℝ} {P J I K A : List ℕ}

def marked_raw (j : ℕ) (r l x : ℝ) :=
  6 * 1.00001 * 2^j * (eta * (r/2 - x + l/2) - 0.061) * exp (-x)

theorem Base.marked_price (B : Base N q b z P) (G : GRH) (hq : 3 ≤ log q)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hr : log N ≤ r) (hl : log I.prod ≤ l) (hk : l ≤ k*h)
    (hfit : Fits (data N q z key P) t h A k) :
    |value (data N q z key P) 1 I A| ≤ marked_raw I.length r l (k*h) := by
  let D := data N q z key P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hsi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  have hpa := (B.arith hsub).1
  have hpi := (B.arith hsi).1
  have hamp := list_primes_pos hpa
  have hi := list_primes_pos hpi
  have hm := Nat.mul_pos B.positive hamp
  have hd := B.nodup
  rw [hR] at hd
  have hv := (prob_range (N:=N) (List.nodup_append.mp hd).2.1
    (fun p h' => ((B.cover p).mp (hsi h')).2.1)).2.2
  have hf : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hfit
    rw [logProduct_eq D B.positive hpa] at hfit
    exact hfit
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hf]
  have hshift := shift_scale B.hn hm ht hf
  have het : 0 ≤ eta := by unfold eta; norm_num
  have hlq : log q ≤ log ((q*A.prod:ℕ):ℝ) := by
    rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr B.positive.ne') (by positivity)]
    linarith only [log_natCast_nonneg A.prod]
  have hb : 0 ≤ eta * (r/2-k*h+l/2) - 0.061 := by
    unfold eta
    linarith only [hlq,hq,hfe,ht,hr,hl,log_natCast_nonneg I.prod]
  apply lift_price (D:=D) B.hn B.density hpa hv hshift hb
  have had := (List.nodup_append.mp hd).1.sublist ha
  have hL : 42 ≤ D.L := B.low
  apply packet_price hL had (fun p h' => ((B.cover p).mp (hsub h')).2.1) _ (by positivity)
  intro J hJ hs hact
  have hjs : J ⊆ K := List.Subset.trans hs ha.subset
  have hjp := (B.arith (List.Subset.trans hs hsub)).1
  have hj := Nat.mul_pos B.positive (list_primes_pos hjp)
  obtain ⟨L,hperm,hsub'⟩ := List.subperm_iff.mp (List.subperm_of_subset hJ hs)
  have hdv : J.prod ∣ A.prod := by rw [← hperm.prod_eq]; exact hsub'.prod_dvd_prod
  have hmn := Nat.mul_le_mul_left q (Nat.le_of_dvd hamp hdv)
  have hlog := log_le_log (Nat.cast_pos.mpr hj : (0:ℝ) < ↑(q*J.prod)) (Nat.cast_le.mpr hmn)
  obtain ⟨hcap,hcut⟩ := cutoff B.hn hj hi ht (hlog.trans hfe) hl hk
  apply (B.marked_slice G hq hR hJ hjs hact hcap).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub _ le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith only [hlog,hfe,ht,hr,hl]) het

end SignedReflection.Packets.FinitePrime

end
end
