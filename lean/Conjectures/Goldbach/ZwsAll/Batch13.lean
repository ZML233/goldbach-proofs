import Conjectures.Goldbach.ZwsAll.Batch12
import Conjectures.Goldbach.ZwsAll.Batch11
import Conjectures.Goldbach.ZwsAll.Batch10

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Transfer.GlobalResolventExpTable -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real Lanes

def prec : ℕ := 2^160
def expUnit : ℕ := 2^60

def squares : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => squares n (x*x/prec)

def lower (a b : ℕ) := squares 72 (prec + a*prec / (b*2^72))

variable {n a b K x y k r : ℕ}

theorem prec_pos : 0 < (prec:ℝ) := by unfold prec; positivity
theorem expUnit_pos : 0 < (expUnit:ℝ) := by unfold expUnit; positivity

theorem floor_le {a b : ℕ} (hb : 0 < b) : (↑(a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem squares_le {z : ℝ} (hn : ℕ) (hx : (x:ℝ) ≤ prec * exp z) :
    (squares hn x:ℝ) ≤ prec * exp (z*2^hn) := by
  induction hn generalizing x z with
  | zero => simpa [squares] using hx
  | succ n ih =>
    have hp := prec_pos
    have h : ((↑(x*x/prec:ℕ)):ℝ) ≤ prec * exp (z+z) := by
      apply (floor_le (by exact_mod_cast hp)).trans
      rw [exp_add,Nat.cast_mul,div_le_iff₀ hp]
      exact (mul_le_mul hx hx (by positivity) (by positivity)).trans_eq (by ring)
    rw [squares,show z*2^(n+1) = (z+z)*2^n by ring]
    exact ih h

theorem lower_le (a : ℕ) (hb : 0 < b) :
    (lower a b : ℝ) ≤ prec * exp ((a:ℝ)/b) := by
  let z : ℝ := (a:ℝ)/(b*2^72)
  have h : (↑(prec + a*prec / (b*2^72):ℕ):ℝ) ≤ prec * exp z := by
    have hp := prec_pos
    rw [Nat.cast_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp z) hp.le)
    have h₀ := floor_le (a:=a*prec) (b:=b*2^72) (by positivity)
    apply (add_le_add le_rfl h₀).trans
    simp only [z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  have he := squares_le 72 h
  rwa [show z*2^72 = (a:ℝ)/b by unfold z; field_simp] at he

theorem log_bound (hp : 0 < x) (hb : 0 < b) (h : x*prec ≤ lower a b) :
    log x ≤ (a:ℝ)/b := by
  have ht : (x:ℝ)*prec ≤ prec * exp ((a:ℝ)/b) :=
    (show (x:ℝ)*prec ≤ (lower a b:ℝ) by exact_mod_cast h).trans (lower_le _ hb)
  rw [mul_comm (x:ℝ)] at ht
  exact (log_le_iff_le_exp (by positivity)).mpr (le_of_mul_le_mul_left ht prec_pos)

theorem inverse_bound (hb : 0 < b) (h : y*prec ≤ x*lower a b) :
    y * exp (-((a:ℝ)/b)) ≤ (x:ℝ) := by
  have ht : (y:ℝ)*prec ≤ (x:ℝ)*(prec * exp ((a:ℝ)/b)) :=
    (show (y:ℝ)*prec ≤ (x:ℝ)*(lower a b:ℝ) by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (lower_le _ hb) (by positivity))
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_right _ prec_pos
  exact ht.trans_eq (by ring)

structure ExpTable (K n r x : ℕ) : Prop where
  pos : 0 < K
  rate : expUnit*prec ≤ r*lower 1 (2*K)
  start : expUnit ≤ lane x 0
  step : ∀ i : ℕ, i+1 < n → lane x i * r ≤ lane x (i+1) * expUnit

theorem ExpTable.half (h : ExpTable K n r x) (hk : k < n) :
    exp (-(k*(1/(K:ℝ)))/2) ≤ lane x k / (expUnit:ℝ) := by
  have hp := h.pos
  have hs := expUnit_pos
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,neg_zero,zero_div,exp_zero]
    exact (one_le_div hs).mpr (by exact_mod_cast h.start)
  | succ k ih =>
    have hr : exp (-(1/(2*(K:ℝ)))) ≤ r / (expUnit:ℝ) := by
      rw [le_div_iff₀ hs,mul_comm]
      simpa only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
        inverse_bound (b:=2*K) (by positivity) h.rate
    rw [show -((↑(k+1:ℕ):ℝ)*(1/(K:ℝ)))/2 =
      -(k*(1/(K:ℝ)))/2 + -(1/(2*(K:ℝ))) by push_cast; ring,exp_add]
    apply (mul_le_mul (ih (by omega)) hr (exp_pos _).le (by positivity)).trans
    have ht : (lane x k:ℝ)*r ≤ (lane x (k+1):ℝ)*expUnit := by exact_mod_cast h.step k hk
    field_simp
    simpa only [mul_comm (expUnit:ℝ)] using ht

theorem ExpTable.full (h : ExpTable K n r x) (hk : 2*k < n) :
    exp (-(k*(1/(K:ℝ)))) ≤ lane x (2*k) / (expUnit:ℝ) := by
  have hh := h.half hk
  rwa [show -((↑(2*k:ℕ):ℝ)*(1/(K:ℝ)))/2 =
    -(k*(1/(K:ℝ))) by push_cast; ring] at hh

set_option maxRecDepth 4096 in
theorem table_rates :
    expUnit*prec ≤ 699282240786072832*lower 1 2 ∧
    expUnit*prec ≤ 897896170607674741*lower 1 4 ∧
    expUnit*prec ≤ 1017449656738713796*lower 1 8 ∧
    expUnit*prec ≤ 1083069521826238952*lower 1 16 ∧
    expUnit*prec ≤ 1117449839007427529*lower 1 32 ∧
    expUnit*prec ≤ 1135047113432355402*lower 1 64 ∧
    expUnit*prec ≤ 1143949398276903549*lower 1 128 := by decide +kernel

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventRates -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real Lanes
open SpectralChen.Intervals.Rows.Quadratic (eta)

def vNum (I : List ℕ) : ℕ := (I.map (fun p : ℕ => p-2)).prod
def vDen (I : List ℕ) : ℕ := (I.map (fun p : ℕ => p-1)).prod

def polynomial (H : ℕ) := 259*(12+5*H)^2 + 12960*(12+5*H) + 188400

def PrimePay (H : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  S * 6 * 100001 * 2^I.length * (25000*H + 601*193) ≤ A * (100000*193000)

def ProductPay (H m a b : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  let f := 2^I.length * vDen I * 100001 * 3 * H * S * polynomial H
  let d := vNum I * 100000 * 2 * m * 400000
  f*a ≤ A*d ∧ f*b ≤ B*d

variable {n K k x y r t H A B m a b j : ℕ} {I : List ℕ} {G σ μ : ℝ}

theorem scale_pos : 0 < (S:ℝ) := Nat.cast_pos.mpr spos

theorem ratio (ho : ∀ p ∈ I, 3 ≤ p) :
    0 < vNum I ∧ 0 < vDen I ∧ v I = (vNum I:ℝ)/vDen I := by
  induction I with
  | nil => simp [v,vNum,vDen]
  | cons p I ih =>
    obtain ⟨h₁,h₂,hv⟩ := ih fun p hp => ho p (List.mem_cons_of_mem _ hp)
    have h := ho p List.mem_cons_self
    have hn : vNum (p::I) = (p-2)*vNum I := by simp [vNum]
    have hd : vDen (p::I) = (p-1)*vDen I := by simp [vDen]
    rw [hn,hd]
    refine ⟨Nat.mul_pos (by omega) h₁,Nat.mul_pos (by omega) h₂,?_⟩
    have hp : (3:ℝ) ≤ p := by exact_mod_cast h
    have hp' : 0 < (p:ℝ)-1 := by linarith
    rw [v,hv,g,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 2 ≤ p by omega),
      Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one,Nat.cast_ofNat]
    field_simp
    ring

theorem moment_poly (H : ℕ) : moment H = (polynomial H:ℝ)/400000 := by
  unfold moment polynomial SpectralChen.Intervals.Rows.Ordered.Moment.price
  push_cast
  ring

theorem prime_factor (h : PrimePay H I A B) :
    6*1.00001*2^I.length * (eta*((H:ℝ)/2)+0.601) ≤ A/(S:ℝ) := by
  have hr : (S:ℝ) * 6 * 100001 * 2^I.length * (25000*H + 601*193) ≤
      (A:ℝ) * (100000*193000) := by
    unfold PrimePay at h
    exact_mod_cast h
  unfold eta
  rw [le_div_iff₀ scale_pos]
  linarith only [hr]

def prefactor (H μ : ℝ) (I : List ℕ) :=
  2^I.length / v I * (1.00001 * (1.5 * H / μ * moment H))

theorem product_factor (ho : ∀ p ∈ I, 3 ≤ p) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ)
    (h : 2^I.length * vDen I * 100001 * 3 * H * S * polynomial H * a ≤
      A * (vNum I * 100000 * 2 * m * 400000)) :
    prefactor H μ I * (a/(S:ℝ)) ≤ A/(S:ℝ) := by
  have h' : (2:ℝ)^I.length * vDen I * 100001 * 3 * H * S * polynomial H * a ≤
      (A:ℝ) * (vNum I * 100000 * 2 * m * 400000) := by exact_mod_cast h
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
    (h : 2*(S*prec)^2 ≤ (b*lower j (2*d))^2) :
    √2 * exp (-G/2) ≤ b/(S:ℝ) := by
  have h' : 2*((S:ℝ)*prec)^2 ≤ ((b:ℝ)*lower j (2*d))^2 := by exact_mod_cast h
  have he : √2 * ((S:ℝ)*prec) ≤ (b:ℝ) * lower j (2*d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact h'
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

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventQuote -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real Lanes

structure Tables (K n fast slow : ℕ) : Prop where
  main : ∃ L r, K = 2*L ∧ ExpTable L n r fast
  aux : ∃ r, ExpTable K n r slow
  fast_max : ∀ k < n, lane fast k ≤ Lanes.E
  slow_max : ∀ k < n, lane slow k ≤ Lanes.E

abbrev Rule := List ℕ → ℕ → ℕ → Prop

def Major (K : ℕ) (price : Price) (pay : Rule) : Prop :=
  ∀ I A B, (∀ p ∈ I, 3 ≤ p) → pay I A B → ∀ k : ℕ, price I k ≤
    (A/(S:ℝ))*exp (-(k*(1/(K:ℝ)))) + (B/(S:ℝ))*exp (-(k*(1/(K:ℝ)))/2)

variable {n K k fast slow H A B m a b g₀ d : ℕ} {I : List ℕ} {G σ μ : ℝ}
    {price : Price} {pay : Rule}

theorem Tables.pos (h : Tables K n fast slow) : 0 < K := by
  obtain ⟨_,ht⟩ := h.aux
  exact ht.pos

theorem major_prime (K H : ℕ) :
    Major K (primePrice (1/K) H) (PrimePay H) := by
  intro I A B _ h k
  exact (mul_le_mul_of_nonneg_right (prime_factor h) (exp_pos _).le).trans
    (le_add_of_nonneg_right (by positivity))

theorem major_product (K H : ℕ) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ) (hσ : σ * (S:ℝ)^2 ≤ (a:ℝ)^2)
    (hd : 0 < d) (hg : g₀/(d:ℝ) ≤ G)
    (hb : 2*(S*prec)^2 ≤ (b*lower g₀ (2*d))^2) :
    Major K (productPrice (1/K) H σ G μ) (ProductPay H m a b) := by
  intro I A B ho hp k
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  obtain ⟨hn,hd',hv⟩ := ratio ho
  have hnn : 0 ≤ prefactor H μ I := by
    have hM := moment_nonneg (show 0 ≤ (H:ℝ) by positivity)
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

theorem rounded_ratio (a : ℕ) :
    (a:ℝ)/expUnit ≤ (↑((a+(expUnit-1))/expUnit:ℕ):ℝ) := by
  rw [div_le_iff₀ expUnit_pos]
  have h : a ≤ (a+(expUnit-1))/expUnit * expUnit := by
    have := Nat.mod_add_div (a+(expUnit-1)) expUnit
    have hh := Nat.mod_lt (a+(expUnit-1)) (show 0 < expUnit by decide)
    rw [Nat.mul_comm _ expUnit]
    omega
  exact_mod_cast h

theorem Major.quote_bound (h : Major K price pay) (ht : Tables K n fast slow)
    (ho : ∀ p ∈ I, 3 ≤ p) (hp : pay I A B)
    (ha : A < 2^98) (hb : B < 2^98) (hk : k < n) :
    price I k ≤ lane (quote n A B fast slow) k / (S:ℝ) := by
  have hs := scale_pos
  obtain ⟨L,r,hK,hf⟩ := ht.main
  obtain ⟨_,ht'⟩ := ht.aux
  have h₁ : exp (-(k*(1/(K:ℝ)))) ≤ lane fast k / (expUnit:ℝ) := by
    rw [hK,Nat.cast_mul,Nat.cast_ofNat,
      show -(k*(1/(2*(L:ℝ)))) = -(k*(1/(L:ℝ)))/2 by ring]
    exact hf.half hk
  have h₂ := ht'.half hk
  rw [lane_quote hk ha hb ht.fast_max ht.slow_max]
  apply (h I A B ho hp k).trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  apply le_trans _ (div_le_div_of_nonneg_right
    (rounded_ratio (A*lane fast k + B*lane slow k)) hs.le)
  push_cast
  exact le_of_eq (by ring)

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventGuarded -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real SignedStep

inductive Guarded (cap w H : ℝ) (P : Bounds) : Charges → Bounds → Prop where
  | nil (hp : Valid cap P) : Guarded cap w H P [] P
  | cons {L : Charges} {R Q : Bounds} {M : ℝ} {j : ℕ}
      (hprev : Guarded cap w H P L R) (hM : 0 ≤ M) (hsorted : ∀ a ∈ L, a.1 ≤ j)
      (hq : Valid cap Q) (hblock : Guards w H (block cap (exp M - 1) j R Q) Q) :
      Guarded cap w H P ((j,M)::L) Q

variable {cap w H t s : ℝ} {P Q : Bounds} {L : Charges}

theorem Guarded.paid (hc : Guarded cap w H P L Q) (hw : 0 ≤ w) :
    ∃ Q' : Bounds, Paid cap P L Q' ∧ ∀ k : ℕ, k*w ≤ H/2 → Q' k = Q k := by
  induction hc with
  | nil hp => exact ⟨_,.nil hp,fun _ _ => rfl⟩
  | @cons L R Q M j hprev hM hj hq hb ih =>
    obtain ⟨R',hr',hr⟩ := ih
    let x := exp M-1
    have hx : 0 ≤ x := sub_nonneg.mpr (one_le_exp_iff.mpr hM)
    have hcap : 0 ≤ cap := (hq 0).2.1.trans (hq 0).2.2
    let Q' : Bounds := fun k =>
      if k*w ≤ H/2 then Q k else (bump x (R' k).1 cap,cap)
    have he : ∀ k : ℕ, k*w ≤ H/2 → Q' k = Q k := fun k hk => ite_eq_left hk
    have hv : Valid cap Q' := by
      intro k
      by_cases hk : k*w ≤ H/2
      · rw [he k hk]; exact hq k
      · dsimp only [Q']
        rw [ite_eq_right hk]
        have hpos := (hr'.valid k).1
        exact ⟨add_nonneg hpos (mul_nonneg hx (add_nonneg hpos hcap)),hcap,le_rfl⟩
    refine ⟨Q',.cons hr' hM hj hv ?_,he⟩
    intro k
    by_cases hk : k*w ≤ H/2
    · have hl : ((k-j:ℕ):ℝ)*w ≤ H/2 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k j)) hw).trans hk
      unfold block
      rw [he k hk,hr k hk,he (k-j) hl]
      exact hb k hk
    · have hk' : Q' k = (bump x (R' k).1 cap,cap) := ite_eq_right hk
      unfold block
      rw [hk']
      split
      · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hv (k-j)).2.2) hx),min_le_left _ _⟩
      · exact le_rfl

theorem Covers.guarded {D : Sample} {T J I B : List ℕ} {f : ℕ → ℕ}
    (hc : Covers D s t w (J ++ B) I P) (hs : 0 < s)
    (hr : T = J ++ (B ++ I)) (ho : ∀ p ∈ T, 3 ≤ p) (hc₀ : Cap D s cap T)
    (hp : Valid cap P) (ha : Antitone P)
    (hj : ∀ p ∈ B, log p ≤ f p*w) (hf : B.Pairwise (fun a b => f b ≤ f a))
    (hg : Guarded cap w H P L Q) (ht : ∀ u, tail u (charges f B) ≤ tail u L)
    (hw : 0 ≤ w) (hH : t ≤ H/2) :
    Covers D s t w J (B ++ I) Q := by
  obtain ⟨Q',hpay,hq⟩ := hg.paid hw
  exact (hc.transport hs hr ho hc₀ hp ha hj hf hpay ht).guards hH (fun k hk => (hq k hk).le)

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Clocks.GlobalLaneView -/
section
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent.Finite SpectralChen.SignedStep

def val (x : ℕ) : ℝ := (x:ℝ)/S

def view (n : ℕ) (cap : ℝ) (X : Pair) : Bounds := fun k =>
  if k < n then (val (lane X.u k),min cap (val (lane X.d k))) else (0,0)

variable {X Y : Pair} {cap w H : ℝ} {x y n c a j k : ℕ}

theorem positive : (0:ℝ) < S := Nat.cast_pos.mpr spos
theorem val_nonneg (a : ℕ) : 0 ≤ val a := div_nonneg (Nat.cast_nonneg _) positive.le
theorem val_mono (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) positive.le

theorem val_min (x y : ℕ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,min_eq_left (val_mono h)]
  · rw [min_eq_right h,min_eq_right (val_mono h)]

theorem val_up (x a : ℕ) : val a * val x ≤ val (up x a) := by
  have h : x*a ≤ S * up x a := by
    unfold up
    have hh := Nat.lt_mul_div_succ (x*a+(S-1)) spos
    rw [Nat.mul_add,Nat.mul_one] at hh
    have := spos
    omega
  have hs := positive
  unfold val
  field_simp
  rw [mul_comm (a:ℝ) (x:ℝ)]
  exact_mod_cast h

theorem val_inc (a x y : ℕ) :
    bump (val a) (val x) (val y) ≤ val (inc a x y) := by
  have hi := val_up (x+y) a
  unfold val at hi
  rw [Nat.cast_add,add_div] at hi
  unfold bump
  rw [inc]
  unfold val
  rw [Nat.cast_add,add_div]
  exact add_le_add le_rfl hi

theorem view_valid (n : ℕ) (hc : 0 ≤ cap) (X : Pair) : Valid cap (view n cap X) := by
  intro k
  unfold view
  split
  · exact ⟨val_nonneg _,le_min hc (val_nonneg _),min_le_left _ _⟩
  · exact ⟨le_rfl,le_rfl,hc⟩

theorem view_at (cap : ℝ) (X : Pair) (hk : k < n) : view n cap X k =
    (val (lane X.u k),min cap (val (lane X.d k))) := ite_eq_left hk

theorem view_move (hx : X.bounded n) (hy : Y.wide n) (hc : c < lim) (ha : a ≤ S)
    (hce : cap ≤ val c) (hk : k < n) (j : ℕ) :
    block cap (val a) j (view n cap X) (view n cap Y) k ≤
      view n cap (step n c a j X Y) k := by
  rw [view_at _ _ hk,block,view_at _ X hk,view_at _ Y (Nat.lt_of_le_of_lt (Nat.sub_le k j) hk),
    lane_step_u hx hy hc ha hk,lane_step_d hx hy hc ha hk]
  have h : 0 ≤ val a := val_nonneg _
  by_cases hj : j ≤ k
  · simp only [ite_eq_left hj,val_min]
    constructor
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (min_le_right _ _)) h)).trans (val_inc _ _ _)
    · apply le_min (min_le_left _ _)
      refine le_min ((min_le_left _ _).trans hce) ?_
      apply (min_le_right _ _).trans
      exact (add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left
        (add_le_add (min_le_right _ _) le_rfl) h)).trans (val_inc _ _ _)
  · simp only [ite_eq_right hj]
    constructor
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hce) h)).trans (val_inc _ _ _)
    · exact le_min le_rfl hce

theorem view_step (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S)
    (hce : cap ≤ val c) (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) (j : ℕ) :
    Guards w H (SignedStep.step cap (val a) j (view n cap X))
      (view n cap (step n c a j X X)) :=
  fun k hk => view_move hx hx.wide hc ha hce (hmax k hk) j

end SpectralChen.Lanes
end
end

/- SpectralChen.Transfer.GlobalResolventReceipt -/
section
noncomputable section
namespace SpectralChen.Resolvent.Finite
open Real Lanes

def opening : List ℕ :=
  [113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23] ++ seven

structure RateOk (K p j a : ℕ) : Prop where
  odd : 3 ≤ p
  upper : a ≤ S
  mass : S ≤ (p-2)*a
  shift : p*prec ≤ lower j K

structure QuoteOk (K : ℕ) (pay : Rule) (I : List ℕ) (l A B : ℕ) : Prop where
  sizeA : A < 2^98
  sizeB : B < 2^98
  charge : pay I A B
  shift : I.prod*prec ≤ lower l K

def refresh (n l A B fast slow : ℕ) (X : Pair) :=
  Lanes.head n l (quote n A B fast slow) X

def move (n c a j : ℕ) (X : Pair) := Lanes.step n c a j X X

inductive Receipt (K n c seed fast slow : ℕ) (pay : Rule) : List ℕ → Pair → Prop where
  | nil {A B : ℕ} (h : QuoteOk K pay [] 0 A B) :
      Receipt K n c seed fast slow pay []
        (refresh n 0 A B fast slow (Lanes.start n c seed))
  | cons {I : List ℕ} {X : Pair} {p j a l A B : ℕ}
      (hprev : Receipt K n c seed fast slow pay I X)
      (hx : X.check n = true)
      (hr : RateOk K p j a) (h : QuoteOk K pay (p::I) l A B) :
      Receipt K n c seed fast slow pay (p::I)
        (refresh n l A B fast slow (move n c a j X))
  | plain {I : List ℕ} {X : Pair} {p j a : ℕ}
      (hprev : Receipt K n c seed fast slow pay I X)
      (hx : X.check n = true)
      (hr : RateOk K p j a) :
      Receipt K n c seed fast slow pay (p::I) (move n c a j X)

variable {K n c seed fast slow p j a l A B : ℕ} {cap w H s : ℝ} {pay : Rule}
    {price : Price} {I : List ℕ} {X : Pair} {U : SignedStep.Bounds}

theorem Receipt.odd (h : Receipt K n c seed fast slow pay I X) :
    ∀ p ∈ I, 3 ≤ p := by
  induction h with
  | nil => simp
  | cons _ _ hr _ ih | plain _ _ hr ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hr.odd
    · exact ih q hq

theorem RateOk.bounds (h : RateOk K p j a) (hk : 0 < K) :
    Finite.mass p ≤ val a ∧ log p ≤ j*(1/(K:ℝ)) := by
  have hp := h.odd
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  constructor
  · rw [Finite.mass,val,div_le_div_iff₀ (by linarith) positive,one_mul,mul_comm]
    have he : (S:ℝ) ≤ (↑(p-2:ℕ):ℝ)*a := by exact_mod_cast h.mass
    rwa [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat] at he
  · rw [← div_eq_mul_one_div]
    exact log_bound (by omega) hk h.shift

theorem guards_start (hc : c < lim) (hb : seed < lim)
    (hcap : cap ≤ val c) (hseed : s ≤ val seed)
    (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) :
    Guards w H (fun _ => (s,cap)) (view n cap (Lanes.start n c seed)) := by
  intro k hk
  have hi := hmax k hk
  obtain ⟨hu,hd⟩ := lane_start hi hc hb
  rw [view_at _ _ hi,hu,hd]
  exact ⟨hseed,le_min le_rfl hcap⟩

theorem guards_refresh (hm : Major K price pay) (ht : Tables K n fast slow)
    (h : QuoteOk K pay I l A B) (ho : ∀ p ∈ I, 3 ≤ p)
    (hmax : ∀ k : ℕ, k*(1/(K:ℝ)) ≤ H/2 → k < n)
    (hx : X.wide n) (hu : Guards (1/K) H U (view n cap X)) :
    Guards (1/K) H (cut (1/K) price I U)
      (view n cap (refresh n l A B fast slow X)) := by
  have hp : 0 < I.prod := by
    clear * - ho
    induction I with
    | nil => simp
    | cons p I ih =>
      have hh := ho p List.mem_cons_self
      rw [List.prod_cons]
      exact Nat.mul_pos (by omega) (ih fun p hp => ho p (List.mem_cons_of_mem _ hp))
  have hl := log_bound hp ht.pos h.shift
  intro k hk
  have hi := hmax k hk
  have hv := hu k hk
  rw [view_at _ _ hi] at hv
  obtain ⟨hx₁,hx₂⟩ := lane_head hi hx (quote_small n A B fast slow) l
  rw [refresh,view_at _ _ hi,hx₁,hx₂]
  by_cases hle : l ≤ k
  · have hk' : log I.prod ≤ k*(1/(K:ℝ)) := by
      rw [← div_eq_mul_one_div]
      exact hl.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))
    have hy := hm.quote_bound ht ho h.charge h.sizeA h.sizeB hi
    rw [ite_eq_left hle,ite_eq_left hle,val_min,val_min,cut,ite_eq_left hk']
    exact ⟨min_le_min hv.1 hy,le_min ((min_le_left _ _).trans (hv.2.trans (min_le_left _ _)))
      (min_le_min (hv.2.trans (min_le_right _ _)) hy)⟩
  · rw [ite_eq_right hle,ite_eq_right hle]
    exact (cut_le _ _ _ _ k).trans hv

theorem Receipt.head (h : Receipt K n c seed fast slow pay I X)
    (hm : Major K price pay) (ht : Tables K n fast slow)
    (hc : c < lim) (hb : seed < lim)
    (hc₀ : 0 ≤ cap) (hcap : cap ≤ val c) (hseed : s ≤ val seed)
    (hmax : ∀ k : ℕ, k*(1/(K:ℝ)) ≤ H/2 → k < n) :
    Head cap (1/K) H s price I (view n cap X) := by
  induction h with
  | nil h =>
    have hstart : (Lanes.start n c seed).bounded n := ⟨fits_fill _ hb,fits_fill _ hc⟩
    exact .nil (view_valid _ hc₀ _) (guards_refresh hm ht h (by simp) hmax hstart.wide
      (guards_start hc hb hcap hseed hmax))
  | @cons I X p j a l A B hprev hx hr h ih =>
    obtain ⟨ha,hj⟩ := hr.bounds ht.pos
    have hx' := Pair.check_spec hx
    exact .cons ih ha hj (view_valid _ hc₀ _) (guards_refresh hm ht h
      (Receipt.odd (.cons hprev hx hr h)) hmax (step_wide hx' hx'.wide hc hr.upper j)
      (view_step hx' hc hr.upper hcap hmax j))
  | @plain I X p j a hprev hx hr ih =>
    obtain ⟨ha,hj⟩ := hr.bounds ht.pos
    exact .plain ih ha hj (view_valid _ hc₀ _) (view_step (Pair.check_spec hx)
      hc hr.upper hcap hmax j)

end SpectralChen.Resolvent.Finite

end
end

/- SpectralChen.Transfer.GlobalResolventAntitone -/
section
namespace SpectralChen.Lanes

def desc (n x : ℕ) := below (n-1) (x / B) x

def antiCheck (n : ℕ) (X : Pair) := X.check n && desc n X.u && desc n X.d

variable {n x i : ℕ} {X : Pair} {cap : ℝ}

theorem desc_spec (hx : Fits n x) (h : desc n x = true) (hi : i+1 < n) :
    lane x (i+1) ≤ lane x i := by
  have h₁ : Small (n-1) (x / B) := by
    intro j hj
    rw [←lane_succ]
    exact hx.small _ (by omega)
  have h₂ : Small (n-1) x := fun j hj => hx.small j (by omega)
  rw [lane_succ]
  exact below_spec h₁ h₂ h (by omega)

theorem anti_spec (hc : 0 ≤ cap) (h : antiCheck n X = true) :
    Antitone (view n cap X) := by
  simp only [antiCheck,Bool.and_eq_true] at h
  obtain ⟨⟨hx,hu⟩,hd⟩ := h
  have hs := Pair.check_spec hx
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i+1 < n
  · rw [view_at _ _ hi,view_at _ _ (by omega : i < n)]
    exact ⟨val_mono (desc_spec hs.1 hu hi),min_le_min le_rfl (val_mono (desc_spec hs.2 hd hi))⟩
  · have hv := view_valid n hc X i
    rw [view,ite_eq_right hi]
    exact ⟨hv.1,hv.2.1⟩

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneTables -/
section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent.Finite

def rate (K : ℕ) :=
  (expUnit * prec + lower 1 (2*K) - 1) / lower 1 (2*K)

def fast (K n : ℕ) := power (rate (K/2)) n
def slow (K n : ℕ) := power (rate K) n
def proofRate (K n : ℕ) :=
  decide (0 < K ∧ expUnit * prec ≤ rate K * lower 1 (2*K)) &&
    testPower n (rate K) (slow K n)
def checkTables (K n : ℕ) :=
  decide (K = 2*(K/2)) && proofRate (K/2) n && proofRate K n

variable {K n : ℕ}

theorem checked (h : proofRate K n = true) :
    ExpTable K n (rate K) (slow K n) ∧ ∀ k < n, lane (slow K n) k ≤ Lanes.E := by
  simp only [proofRate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h0,hh,hr⟩ := test_power_ok h.2
  exact ⟨⟨h.1.1,h.1.2,h0,hr⟩,hh⟩

theorem tables_spec (h : checkTables K n = true) : Tables K n (fast K n) (slow K n) := by
  simp only [checkTables,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hh,hf⟩ := checked h.1.2
  obtain ⟨ht,hs⟩ := checked h.2
  exact ⟨⟨_,_,h.1.1,hh⟩,⟨_,ht⟩,hf,hs⟩

end SpectralChen.Lanes
end

/- SpectralChen.Clocks.GlobalLaneGuard -/
section
noncomputable section
namespace SpectralChen.Lanes
open SpectralChen.Resolvent.Finite SpectralChen.SignedStep Real

variable {X Y : Pair} {cap w H z : ℝ} {n c a j k m : ℕ}

theorem view_le (h : Pair.le n X Y) (cap : ℝ) :
    view n cap X ≤ view n cap Y := by
  intro k
  by_cases hk : k < n
  · rw [view_at _ _ hk,view_at _ _ hk]
    exact ⟨val_mono (h k hk).1,min_le_min le_rfl (val_mono (h k hk).2)⟩
  simp [view,hk]

theorem block_bound {X Y : Bounds} (hx : Valid cap X) (hy : Valid cap Y)
    (hz : z ≤ val a) (j : ℕ) :
    block cap z j X Y ≤ block cap (val a) j X Y := by
  intro i
  have hi := hx i
  have hj := hy (i-j)
  have hp := hi.2.1.trans hi.2.2
  unfold block bump
  split
  · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (add_nonneg hi.1 hj.2.1)),
      min_le_min le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hz (add_nonneg hi.2.1 hj.1)))⟩
  · exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (add_nonneg hi.1 hp)),le_rfl⟩

theorem view_cross (hx : X.bounded n) (hc : c < lim) (ha : a ≤ S)
    (hcap : 0 ≤ cap) (hce : cap ≤ val c) (hz : z ≤ val a)
    (hmax : ∀ k : ℕ, k*w ≤ H/2 → k < n) (j m : ℕ) :
    Guards w H (block cap z j (view n cap X) (view n cap (cross n c a j X m)))
      (view n cap (cross n c a j X m)) := by
  intro k hk
  have ht := view_move hx (cross_wide hx hc ha j m) hc ha hce (hmax k hk) j
  exact (block_bound (view_valid n hcap X) (view_valid _ hcap _) hz j k).trans
    (ht.trans (view_le (cross_le hx hc ha j m) cap k))

theorem log_lower {x : ℝ} (hx : 0 ≤ x) : x - x^2/2 ≤ log (1+x) := by
  let f := fun t : ℝ => log (1+t) - (t - t^2/2)
  have fd : ∀ t ∈ Set.Ici (0:ℝ), HasDerivAt f (1/(1+t) - (1-2*t/2)) t := by
    intro t ht
    have hp : 0 < 1+t := by linarith only [show 0 ≤ t from ht]
    have h := (hasDerivAt_id' t)
    convert (((h.const_add 1).log hp.ne').sub (h.sub ((h.pow 2).div_const 2))) using 1
    simp
  have hm : MonotoneOn f (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (fd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (fd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hh : t ∈ Set.Ici (0:ℝ) := interior_subset ht
      have hp : 0 < 1+t := by linarith only [show 0 ≤ t from hh]
      rw [(fd t hh).deriv]
      field_simp
      nlinarith [sq_nonneg t]
  have z := hm (show (0:ℝ) ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr le_rfl) (show x ∈ Set.Ici (0:ℝ) from hx) hx
  simpa [f,sub_nonneg] using z

theorem exp_price (hp : 2*S*m + a^2 ≤ 2*S*a) :
    exp (val m) - 1 ≤ val a := by
  have h : 2*(S:ℝ)*m + (a:ℝ)^2 ≤ 2*(S:ℝ)*a := by exact_mod_cast hp
  have hh : val m ≤ val a - val a^2/2 := by
    have := positive
    unfold val
    field_simp
    nlinarith only [h]
  have hv := (hh.trans (log_lower (val_nonneg a)))
  rw [le_log_iff_exp_le (by linarith [val_nonneg a])] at hv
  linarith

def price (m : ℕ) := m + (m*m + 2*(S-2*m)-1)/(2*(S-2*m))
def pays (m : ℕ) := decide (price m ≤ S ∧ 2*S*m + (price m)^2 ≤ 2*S*price m)

end SpectralChen.Lanes
end
end

/- SpectralChen.Transfer.GlobalResolventOpening -/
section
namespace SpectralChen.Resolvent.Finite
open Lanes

structure OpeningGroup where
  lo : ℕ
  H : ℕ
  K : ℕ
  n : ℕ
  m : ℕ
  W : ℕ
  G : ℕ
  d : ℕ
  a : ℕ
  b : ℕ
  deriving Repr

def proposed (p : ℕ) : ℕ :=
  match p with
  | 3 => 1179625963
  | 5 => 1728120800
  | 7 => 2089405113
  | 11 => 2574720444
  | 13 => 2754093402
  | 17 => 3042139664
  | 19 => 3161567281
  | 23 => 3366711279
  | 29 => 3615606367
  | 31 => 3687215685
  | 37 => 3877193586
  | 41 => 3987417645
  | 43 => 4038557873
  | 47 => 4134064509
  | 53 => 4263068482
  | 59 => 4378222493
  | 61 => 4414017202
  | 67 => 4514754323
  | 71 => 4577017667
  | 73 => 4606845747
  | 79 => 4691658907
  | 83 => 4744693975
  | 89 => 4819636603
  | 97 => 4912058511
  | 101 => 4955447922
  | 103 => 4976502358
  | 107 => 5017411756
  | 109 => 5037296433
  | 113 => 5075994020
  | _ => 0

def proposedPrefix : ℕ → ℕ
  | 1 => 1179625963
  | 2 => 2907746763
  | 3 => 4997151876
  | 4 => 7571872320
  | 5 => 10325965721
  | 6 => 13368105385
  | 7 => 16529672665
  | _ => 0

def ceilQuot (x y : ℕ) := (x+(y-1))/y

namespace OpeningGroup
variable (z : OpeningGroup) (ref : Bool) (fast slow : ℕ)

def capInt := if ref then ceilQuot (1007*S) 1000 else ceilQuot (10005*S) 10000
def seed := (if ref then 13 else 2)*z.H*S
def pay : Rule := if ref then ProductPay z.H z.m z.a z.b else PrimePay z.H

def coeff (I : List ℕ) : ℕ × ℕ :=
  if ref then
    let f := 2^I.length * vDen I * 100001 * 3 * z.H * S * polynomial z.H
    let d := vNum I * 100000 * 2 * z.m * 400000
    (ceilQuot (f*z.a) d,ceilQuot (f*z.b) d)
  else (ceilQuot (S*6*100001*2^I.length*(25000*z.H+601*193)) (100000*193000),0)

def checkPay (I : List ℕ) (A B : ℕ) : Bool :=
  if ref then
    let f := 2^I.length * vDen I * 100001 * 3 * z.H * S * polynomial z.H
    let d := vNum I * 100000 * 2 * z.m * 400000
    decide (f*z.a ≤ A*d ∧ f*z.b ≤ B*d)
  else decide (S*6*100001*2^I.length*(25000*z.H+601*193) ≤ A*(100000*193000))

def shift (p : ℕ) := ceilQuot (z.K*proposed p) (2^30)
def gate (I : List ℕ) := ceilQuot (z.K*proposedPrefix I.length) (2^30)
def rate (p : ℕ) := ceilQuot S (p-2)

def checkRate (p : ℕ) := decide (3 ≤ p ∧ rate p ≤ S ∧ S ≤ (p-2)*rate p ∧
  p*prec ≤ lower (z.shift p) z.K)

def checkPrice (I : List ℕ) :=
  let P := z.coeff ref I
  decide (P.1 < 2^98 ∧ P.2 < 2^98 ∧ I.prod*prec ≤ lower (z.gate I) z.K) &&
    z.checkPay ref I P.1 P.2

def readjust (I : List ℕ) (X : Pair) :=
  let P := z.coeff ref I
  refresh z.n (z.gate I) P.1 P.2 fast slow X

def next (p : ℕ) (X : Pair) := move z.n (capInt ref) (rate p) (z.shift p) X

def replay : List ℕ → Pair × Bool
  | [] =>
    (z.readjust ref fast slow [] (Lanes.start z.n (capInt ref) (z.seed ref)),z.checkPrice ref [])
  | p::I =>
    let R := replay I
    let Y := z.next ref p R.1
    let ok := R.2 && R.1.check z.n && z.checkRate p
    if p ≤ 19 then
      (z.readjust ref fast slow (p::I) Y,ok && z.checkPrice ref (p::I))
    else (Y,ok)

def first := (z.replay ref fast slow opening).1
def check := (z.replay ref fast slow opening).2 && (z.first ref fast slow).check z.n

theorem pay_ok {I : List ℕ} {A B : ℕ} (h : z.checkPay ref I A B = true) : z.pay ref I A B := by
  cases ref <;> simpa [checkPay,pay,PrimePay,ProductPay] using h

theorem price_ok {I : List ℕ} (h : z.checkPrice ref I = true) :
    QuoteOk z.K (z.pay ref) I (z.gate I) (z.coeff ref I).1 (z.coeff ref I).2 := by
  simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,z.pay_ok ref h.2,h.1.2.2⟩

theorem rate_ok {p : ℕ} (h : z.checkRate p = true) :
    RateOk z.K p (z.shift p) (rate p) := by
  simp only [checkRate,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem replay_ok {I : List ℕ} (h : (z.replay ref fast slow I).2 = true) :
    Receipt z.K z.n (capInt ref) (z.seed ref) fast slow (z.pay ref) I
      (z.replay ref fast slow I).1 := by
  induction I with
  | nil =>
    simp only [replay] at h ⊢
    have e : z.gate [] = 0 := by simp [gate,proposedPrefix,ceilQuot]
    have ho := z.price_ok ref h
    rw [readjust,e]
    rw [e] at ho
    exact .nil ho
  | cons p I ih =>
    by_cases hp : p ≤ 19
    · simp only [replay,ite_eq_left hp,Bool.and_eq_true] at h ⊢
      exact .cons (ih h.1.1.1) h.1.1.2 (z.rate_ok h.1.2) (z.price_ok ref h.2)
    · simp only [replay,ite_eq_right hp,Bool.and_eq_true] at h ⊢
      exact .plain (ih h.1.1) h.1.2 (z.rate_ok h.2)

theorem check_ok (h : z.check ref fast slow = true) :
    Receipt z.K z.n (capInt ref) (z.seed ref) fast slow (z.pay ref) opening
      (z.first ref fast slow) ∧ (z.first ref fast slow).bounded z.n :=
  ⟨z.replay_ok ref fast slow (Bool.and_eq_true _ _ |>.mp h).1,
    Pair.check_spec (Bool.and_eq_true _ _ |>.mp h).2⟩

end OpeningGroup
end SpectralChen.Resolvent.Finite
end

/- SpectralChen.Transfer.GlobalResolventGroups -/
section
namespace SpectralChen.Resolvent.Finite
open Real Lanes

def s09Group : ℕ → OpeningGroup
  | 0 => ⟨106,112,32,1793,1056739436767595,5650970340501872,4760,256,5044770353521156,584108143233⟩
  | 1 => ⟨112,122,32,1953,1064232852198692,5673101312075874,4992,256,5054639151818851,371281725536⟩
  | 2 => ⟨122,132,32,2113,1061437560948519,5678856770443000,5376,256,5057202510801553,175381068788⟩
  | 3 => ⟨132,160,32,2561,1068463877262696,5678381526847444,5664,256,5056990896608147,99929120779⟩
  | 4 => ⟨160,228,32,3649,1116868038954272,5777842152131267,6784,256,5101086919798949,11211736625⟩
  | 5 => ⟨228,350,16,2801,1265524203760568,5961691408545326,8704,256,5181608939897205,263674774⟩
  | 6 => ⟨350,502,8,2009,1296888571759562,5998158889879243,13312,256,5197432649045989,32542⟩
  | 7 => ⟨502,900,8,3601,1308752439324421,5970101691511144,18432,256,5185262553936259,3⟩
  | 8 => ⟨900,1600,4,3201,1301602962421843,6014007063186828,34304,256,5204294377605070,2⟩
  | _ => ⟨1600,4600,2,4601,1260105641405294,6010912786669965,61696,256,5202955370383588,2⟩

namespace OpeningGroup
variable (z : OpeningGroup) {fast slow : ℕ}

def valid := decide (0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    2*(S*prec)^2 ≤ (z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ z.seed true < lim ∧ z.seed false < lim)

theorem valid_spec (h : z.valid = true) :
    0 < z.m ∧ 0 < z.d ∧ z.W*S ≤ z.a^2 ∧
    2*(S*prec)^2 ≤ (z.b*lower z.G (2*z.d))^2 ∧
    z.H*z.K < 2*z.n ∧ z.seed true < lim ∧ z.seed false < lim :=
  of_decide_eq_true h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem all_valid (i : ℕ) (hi : i < 10) : (s09Group i).valid = true := by
  interval_cases i <;> decide +kernel

theorem covers_range (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (k : ℕ) (hk : k*(1/(z.K:ℝ)) ≤ z.H/2) : k < z.n := by
  have hm : (z.H:ℝ)*z.K < 2*z.n := by exact_mod_cast (z.valid_spec h).2.2.2.2.1
  have hp := ht.pos
  rw [←div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)] at hk
  exact_mod_cast (show (k:ℝ) < z.n by linarith)

theorem seed_val (ref : Bool) :
    val (z.seed ref) = (if ref then 13 else 2) * (z.H:ℝ) := by
  have hs := positive
  cases ref <;> simp [seed,val,hs.ne',mul_div_cancel_right₀]

theorem cap_le (ref : Bool) :
    (if ref then (1.007:ℝ) else 1.0005) ≤ val (capInt ref) := by
  cases ref <;> norm_num [val,capInt,ceilQuot,S]

theorem prime_receipt (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (hc : z.check false fast slow = true) :
    Head 1.0005 (1/z.K) z.H (2*z.H) (primePrice (1/z.K) z.H)
      opening (view z.n 1.0005 (z.first false fast slow)) :=
  (z.check_ok false fast slow hc).1.head (major_prime _ _) ht (by decide)
    (z.valid_spec h).2.2.2.2.2.2 (by norm_num) (cap_le false)
    (z.seed_val false).symm.le (z.covers_range h ht)

theorem reflected_receipt (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (hc : z.check true fast slow = true) :
    Head 1.007 (1/z.K) z.H (13*z.H)
      (productPrice (1/z.K) z.H (val z.W) (z.G/z.d) (val z.m))
      opening (view z.n 1.007 (z.first true fast slow)) := by
  obtain ⟨hm,hd,hs,hb,_,hseed,_⟩ := z.valid_spec h
  have hs' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
    have hv := positive
    have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hs
    unfold val
    field_simp
    exact hw
  exact (z.check_ok true fast slow hc).1.head
    (major_product _ _ hm le_rfl hs' hd le_rfl hb) ht (by decide) hseed
      (by norm_num) (cap_le true) (z.seed_val true).symm.le (z.covers_range h ht)

open SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered

variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

theorem prime_cover (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (hc : z.check false fast slow = true) (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ opening)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J opening
      (view z.n 1.0005 (z.first false fast slow)) :=
  prime_head B G htime hr he hmin (z.prime_receipt h ht hc)

theorem reflected_cover (h : z.valid = true) (ht : Tables z.K z.n fast slow)
    (hc : z.check true fast slow = true) (hs : ReflectInput c N P C M)
    (r : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (z.first true fast slow)) :=
  reflected_head hs r he (z.reflected_receipt h ht hc)

end OpeningGroup
end SpectralChen.Resolvent.Finite
end

/- SpectralChen.Transfer.GlobalResolventOpeningCheck -/
section
namespace SpectralChen.Resolvent.Finite.OpeningGroup
open Lanes

def initial (z : OpeningGroup) (ref : Bool) := z.first ref (fast z.K z.n) (slow z.K z.n)
def verified (z : OpeningGroup) (ref : Bool) :=
  z.check ref (fast z.K z.n) (slow z.K z.n) && antiCheck z.n (z.initial ref)
def both (z : OpeningGroup) := z.verified true && z.verified false

def certificate (z : OpeningGroup) := checkTables z.K z.n && z.both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert0 : (s09Group 0).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert1 : (s09Group 1).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert2 : (s09Group 2).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert3 : (s09Group 3).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert4 : (s09Group 4).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert5 : (s09Group 5).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert6 : (s09Group 6).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert7 : (s09Group 7).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert8 : (s09Group 8).certificate = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cert9 : (s09Group 9).certificate = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem all_checked (i : ℕ) (hi : i < 10) : (s09Group i).certificate = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9

variable {z : OpeningGroup} {ref : Bool} {cap : ℝ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tables (h : z.certificate = true) :
    Tables z.K z.n (fast z.K z.n) (slow z.K z.n) :=
  tables_spec (Bool.and_eq_true _ _ |>.mp h).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem head_ok (h : z.certificate = true) (ref : Bool) :
    z.check ref (fast z.K z.n) (slow z.K z.n) = true ∧
    antiCheck z.n (z.initial ref) = true := by
  have ha := (Bool.and_eq_true _ _ |>.mp h).2
  have hb := Bool.and_eq_true _ _ |>.mp ha
  cases ref
  · exact (Bool.and_eq_true _ _ |>.mp hb.2)
  · exact (Bool.and_eq_true _ _ |>.mp hb.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem bounded (h : z.certificate = true) (ref : Bool) :
    (z.initial ref).bounded z.n :=
  (z.check_ok _ _ _ (head_ok h ref).1).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem antitone (h : z.certificate = true) (ref : Bool) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (z.initial ref)) :=
  anti_spec hc (head_ok h ref).2

open Real SignedReflection.Packets.FinitePrime SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
variable {P J : List ℕ} {N q b : ℕ} {t key ξ C M cutoff : ℝ} {c : Cell}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem prime_initial (hv : z.valid = true) (h : z.certificate = true)
    (B : Base N q b cutoff P) (G : GRH)
    (htime : t ≤ log N / 2) (hr : log N ≤ z.H) (he : P ++ seven = J ++ opening)
    (hmin : 6 ≤ log N * v (P ++ seven)) :
    Covers (data N q cutoff key P) 1 t (1/z.K) J opening
      (view z.n 1.0005 (z.initial false)) :=
  z.prime_cover hv (tables h) (head_ok h false).1 B G htime hr he hmin

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reflected_initial (hv : z.valid = true) (h : z.certificate = true)
    (hs : ReflectInput c N P C M)
    (r : PriceInput c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (reflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (z.initial true)) :=
  z.reflected_cover hv (tables h) (head_ok h true).1 hs r he

end SpectralChen.Resolvent.Finite.OpeningGroup
end

/- SpectralChen.Transfer.GlobalResolventMicroMap -/
section
namespace SpectralChen.Lanes

def byLane (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0,i,x => f i (clip 1 x)
  | h+1,i,x =>
    let m := 2^h
    clip m (byLane f h i (clip m x)) +
      (byLane f h (i+m) (x >>> (width*m)) <<< (width*m))

variable {i j h x n : Nat}

theorem join_digits (a b m i : Nat) :
    lane (clip m a + (b <<< (width*m))) i =
      if i < m then lane a i else lane b (i-m) := by
  rw [Nat.shiftLeft_eq,Nat.pow_mul,Nat.mul_comm b]
  change lane (clip m a + B^m*b) i = _
  split
  · rename_i hi
    rw [←lane_clip hi,clip_eq m (clip m a + _),Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (clip_lt m a),lane_clip hi]
  · rename_i hi
    rw [lane,show B^i = B^m*B^(i-m) by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)],
      ←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (bn _),
      Nat.div_eq_of_lt (clip_lt m a),Nat.zero_add]
    rfl

theorem high_digits (x i m : Nat) :
    lane (x >>> (width*m)) i = lane x (m+i) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,lane,lane,Nat.div_div_eq_div_mul,Nat.pow_add]
  rfl

theorem byLane_spec {f : Nat → Nat → Nat} (hj : j < 2^h)
    (hb : f (i+j) (lane x j) < B) :
    lane (byLane f h i x) j = f (i+j) (lane x j) := by
  induction h generalizing i j x with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    rw [Nat.add_zero,lane_zero] at hb
    rw [byLane,lane_zero,clip_eq,Nat.pow_one,Nat.mod_eq_of_lt hb,lane_zero,Nat.add_zero]
  | succ h ih =>
    rw [Nat.pow_succ] at hj
    rw [byLane,join_digits]
    split
    · rename_i he
      exact (ih he (by rwa [lane_clip he])).trans (by rw [lane_clip he])
    · rename_i he
      have hle : 2^h ≤ j := by omega
      rw [ih (show j-2^h < 2^h by omega),high_digits,Nat.add_sub_of_le hle,
        Nat.add_assoc,Nat.add_sub_of_le hle]
      rwa [high_digits,Nat.add_sub_of_le hle,Nat.add_assoc,Nat.add_sub_of_le hle]

def falling (n m x : Nat) :=
  byLane (fun i a => ((m-i)*a+2047)/2048) (Nat.log2 n+1) 0 x

theorem falling_spec {m : Nat} (hm : m ≤ 2048) (hx : ∀ j < n, lane x j ≤ E)
    (hj : j < n) :
    lane (falling n m x) j = ((m-j)*lane x j+2047)/2048 ∧ lane (falling n m x) j ≤ E := by
  have h : ((m-j)*lane x j+2047)/2048 ≤ E := by
    have := Nat.mul_le_mul ((Nat.sub_le m j).trans hm) (hx j hj)
    omega
  have hh : j < 2^(Nat.log2 n+1) := Nat.lt_trans hj (Nat.lt_log2_self)
  rw [falling,byLane_spec hh (by simp only [Nat.zero_add]; exact Nat.lt_of_le_of_lt h (by decide))]
  exact ⟨by simp,by simpa⟩

end SpectralChen.Lanes
end

/- SpectralChen.Transfer.GlobalResolventMiddleOpening -/
section
namespace SpectralChen.Resolvent.Finite.Middle
open Lanes OpeningGroup

def groups : ℕ → OpeningGroup
  | 0 => ⟨67,68,32,1089,854334482142483,5332403510047408,3360,256,4900511244843608,2203397539168⟩
  | 1 => ⟨68,70,32,1121,848094280584209,5340167199127939,3424,256,4904077386021630,1944491503479⟩
  | 2 => ⟨70,74,32,1185,858682751009062,5326317443689402,3520,256,4897713880440198,1612040076438⟩
  | 3 => ⟨74,80,32,1281,859108492214612,5338108035717376,3712,256,4903131791061733,1107937861518⟩
  | 4 => ⟨80,89,32,1425,859689088956101,5309714037858945,4032,256,4890074249164879,593036402467⟩
  | 5 => ⟨89,99,32,1585,867440724569445,5302677278410909,4480,256,4886832861385519,247214352476⟩
  | _ => ⟨99,106,32,1697,868864333064218,5303634283268704,4992,256,4887273818995447,90945077839⟩

def poly (u : ℕ) := 259*(962+223*u)^2 + 1296*(962+223*u)*446 + 1884*446^2

def saves : List ℕ := [0,3,6,9,12,15]
variable (z : OpeningGroup) (ref : Bool) (x y : ℕ)

def coeff (s : ℕ) (I : List ℕ) : ℕ × ℕ :=
  let u := z.H-2*s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    (ceilQuot (f*z.a) d,ceilQuot (f*z.b) d)
  else (ceilQuot (S*6*100001*2^I.length*(25000*u+601*193)) (100000*193000),0)

def readjust (I : List ℕ) (X : Pair) : List ℕ → Pair
  | [] => X
  | s::l =>
    let P := coeff z ref s I
    refresh z.n (z.gate I + s*z.K) P.1 P.2 x y (readjust I X l)

def replay : List ℕ → Pair
  | [] => readjust z ref x y [] (Lanes.start z.n (capInt ref) (z.seed ref)) saves
  | p::I =>
    let Y := z.next ref p (replay I)
    if p ≤ 19 then readjust z ref x y (p::I) Y saves else Y

def first := replay z ref x y opening
def initial := first z ref (fast z.K z.n) (slow z.K z.n)

end SpectralChen.Resolvent.Finite.Middle
end

/- SpectralChen.Transfer.GlobalResolventMicroQuad -/
section
namespace SpectralChen.Resolvent.Finite.Micro
open Real Lanes

structure Fee where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving Inhabited

def Fee.ok (F : Fee) : Bool :=
  decide (F.a < 2^98 ∧ F.b < 2^98 ∧ F.c < 2^98 ∧ F.d < 2^98 ∧ F.e < 2^98 ∧ F.f < 2^98)

def Fee.listing (F : Fee) (n m x y : ℕ) :=
  let u := falling n m x
  let v := falling n m y
  quote n F.a F.b x y + quote n F.c F.d u v +
    quote n F.e F.f (falling n m u) (falling n m v)

noncomputable section
def rem (m k : ℕ) : ℝ := ((m-k:ℕ):ℝ)/2048
def Fee.amount (F : Fee) (m k : ℕ) :=
  let t := rem m k
  ((F.a:ℝ)+F.c*t+F.e*t^2)/(S:ℝ)*exp (-(k:ℝ)/64) +
    ((F.b:ℝ)+F.d*t+F.f*t^2)/(S:ℝ)*exp (-(k:ℝ)/128)

variable {n m x y k a b : ℕ} {F : Fee} {u v : ℝ}

def Bound (n x k : ℕ) (u : ℝ) :=
  (∀ i < n, lane x i ≤ Lanes.E) ∧ u ≤ lane x k / (expUnit:ℝ)

theorem Bound.fall (h : Bound n x k u) (hm : m ≤ 2048) (hk : k < n) :
    Bound n (falling n m x) k (rem m k * u) := by
  refine ⟨fun i hi => (falling_spec hm h.1 hi).2,?_⟩
  rw [(falling_spec hm h.1 hk).1]
  have ht : ((m-k:ℕ):ℝ)*lane x k ≤ ((↑(((m-k)*lane x k+2047)/2048:ℕ)):ℝ)*2048 := by
    exact_mod_cast (show (m-k)*lane x k ≤ ((m-k)*lane x k+2047)/2048*2048 by omega)
  apply le_trans (mul_le_mul_of_nonneg_left h.2 (show 0 ≤ rem m k by unfold rem; positivity))
  have := expUnit_pos
  unfold rem
  field_simp
  linarith only [ht]

theorem quoted (hx : Bound n x k u) (hy : Bound n y k v) (hk : k < n)
    (ha : a < 2^98) (hb : b < 2^98) :
    ((a:ℝ)*u+b*v)/S ≤ lane (quote n a b x y) k / (S:ℝ) := by
  have hs := scale_pos
  rw [lane_quote hk ha hb hx.1 hy.1]
  apply div_le_div_of_nonneg_right _ hs.le
  apply (add_le_add (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _))).trans
  apply le_trans _ (rounded_ratio (a*lane x k+b*lane y k))
  push_cast
  exact le_of_eq (by ring)

theorem quoted_max (x y n a b : ℕ) (hk : k < n) : lane (quote n a b x y) k < 2^100 := by
  rw [quote,lane_down hk (by decide),Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact Nat.lt_of_lt_of_le (lane_lt _ _) (by decide)

theorem listing (h : F.ok = true) (ht : Tables 64 n x y) (hm : m ≤ 2048) (hk : k < n) :
    F.amount m k ≤ lane (F.listing n m x y) k / (S:ℝ) ∧ lane (F.listing n m x y) k < guard := by
  let a := falling n m x
  let b := falling n m y
  let X := quote n F.a F.b x y
  let Y := quote n F.c F.d a b
  let Z := quote n F.e F.f (falling n m a) (falling n m b)
  have h₁ (i) (hi : i < n) : lane X i + lane Y i < B :=
    Nat.lt_trans (Nat.add_lt_add (quoted_max _ _ _ _ _ hi) (quoted_max _ _ _ _ _ hi)) (by decide)
  have h₂ (i) (hi : i < n) : lane (X+Y) i + lane Z i < guard := by
    rw [lane_add hi h₁]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add (quoted_max _ _ _ _ _ hi)
      (quoted_max _ _ _ _ _ hi)) (quoted_max _ _ _ _ _ hi)) (by decide)
  change _ ≤ lane (X+Y+Z) k / (S:ℝ) ∧ lane (X+Y+Z) k < guard
  rw [lane_add hk (fun i hi => Nat.lt_trans (h₂ i hi) guard_lt)]
  refine ⟨?_,h₂ k hk⟩
  rw [lane_add hk h₁]
  have hx : Bound n x k (exp (-(k:ℝ)/64)) := by
    obtain ⟨L,r,hK,hf⟩ := ht.main
    have he : L = 32 := by omega
    subst L
    exact ⟨ht.fast_max,by convert hf.half hk using 2; ring⟩
  have hy : Bound n y k (exp (-(k:ℝ)/128)) := by
    obtain ⟨r,hf⟩ := ht.aux
    exact ⟨ht.slow_max,by convert hf.half hk using 2; ring⟩
  have h₃ := hx.fall hm hk
  have h₄ := hy.fall hm hk
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := of_decide_eq_true h
  have hp := add_le_add (add_le_add (quoted hx hy hk ha hb) (quoted h₃ h₄ hk hc hd))
    (quoted (h₃.fall hm hk) (h₄.fall hm hk) hk he hf)
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div]
  apply le_trans _ hp
  unfold Fee.amount
  exact le_of_eq (by ring)

end
end SpectralChen.Resolvent.Finite.Micro
end

/- Chen.GRH.TrueMicro -/
section
noncomputable section
namespace SignedReflection.Targets
open Real Finset SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Resolvent.Finite (log_bound)
namespace Micro
variable {N q p : ℕ} {s : Finset ℕ}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
def weight (p : ℕ) := log p * (1/4 + 1/((p:ℝ)-1))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
theorem short (h : ∀ p ∈ s, p.Prime ∧ p ≤ 240) :
    ∑ p ∈ s, weight p ≤ 123.5 := by
  have hs : s ⊆ (range 241).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h p hp).2),(h p hp).1⟩
  have ht : s.card ≤ 52 := (card_le_card hs).trans (by decide +kernel)
  have he := log_bound (a:=11) (b:=2) (x:=240) (by decide) (by decide) (by decide +kernel)
  norm_num at he
  have hb : ∀ p ∈ s, weight p ≤ 2.375 := by
    intro p hp
    have hq : (1:ℝ) < p := by exact_mod_cast (h p hp).1.one_lt
    have hv : (0:ℝ) < p := by linarith
    have hu := (log_le_log hv (show (p:ℝ) ≤ 240 by exact_mod_cast (h p hp).2)).trans he
    have hr := (div_le_one (sub_pos.mpr hq)).mpr (log_le_sub_one_of_pos hv)
    unfold weight
    rw [mul_add,←div_eq_mul_one_div,←div_eq_mul_one_div]
    linarith only [hu,hr]
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  have hh : (s.card:ℝ) ≤ 52 := by exact_mod_cast ht
  linarith

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
theorem long (hn : 0 < N) (hb : log N ≤ 43) (hq : (q:ℝ) ≤ √N)
    (h : ∀ p ∈ s, Nat.Prime p ∧ 240 < p ∧ (p ∣ N ∨ p = q)) :
    ∑ p ∈ s, weight p ≤ 16.575 := by
  let a := s.erase q
  have hs : a ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hpr,_,hor⟩ := h p hp
    exact hpr.mem_primeFactors (hor.resolve_right hne) hn.ne'
  have hd : (∏ p ∈ a, p) ∣ N :=
    (prod_dvd_prod_of_subset _ _ (fun t : ℕ => t) hs).trans (Nat.prod_primeFactors_dvd N)
  have ha : (∑ p ∈ a, log p) ≤ log N := by
    rw [←exp_le_exp,exp_sum,exp_log (by positivity : (0:ℝ)<N)]
    apply le_trans (b:=∏ p ∈ a, (p:ℝ))
    · apply le_of_eq
      exact prod_congr rfl fun p hp => exp_log
        (by exact_mod_cast (Nat.mem_primeFactors.mp (hs hp)).1.pos)
    rw [←Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn hd)
  have hu : (∑ p ∈ s, log p) ≤ 65 := by
    by_cases hm : q ∈ s
    · have hp : (0:ℝ)<q := by exact_mod_cast (h q hm).1.pos
      have hx := log_le_log hp hq
      rw [log_sqrt (Nat.cast_nonneg _)] at hx
      rw [←add_sum_erase _ _ hm]
      change log q + (∑ p ∈ a, log p) ≤ _
      linarith
    · simp only [a,erase_eq_of_notMem hm] at ha
      linarith
  apply le_trans (b:=∑ p ∈ s, log p * 0.255)
  · apply sum_le_sum
    intro p hp
    have hh : (240:ℝ) < p := by exact_mod_cast (h p hp).2.1
    exact mul_le_mul_of_nonneg_left (by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<200)
        (show 200 ≤ (p:ℝ)-1 by linarith)]) (log_natCast_nonneg _)
  rw [← sum_mul]
  linarith

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
theorem bound [NeZero q] (hN : 0 < N) (hl : 21 ≤ log N) (hu : log N ≤ 43)
    (hf : (q:ℝ) ≤ √N) :
    123.5 + 16.575 + (1/2+(log q+70)*(N:ℝ)^(-(1/4:ℝ))) ≤ √N*0.004 := by
  have hn : (0:ℝ) < N := by positivity
  have he : 36000 ≤ √N := by
    have ht := log_bound (a:=21) (b:=2) (x:=36000) (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    rw [←log_le_log_iff (by norm_num) (by positivity),log_sqrt hn.le]
    linarith
  have hq := log_le_log (by exact_mod_cast NeZero.pos q : (0:ℝ) < q) hf
  rw [log_sqrt hn.le] at hq
  have hx : (N:ℝ)^(-(1/4:ℝ)) ≤ 1/100 := by
    rw [rpow_def_of_pos hn,mul_neg,exp_neg,←one_div]
    have ht := log_bound (a:=5) (b:=1) (x:=100) (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    apply one_div_le_one_div_of_le (by norm_num)
    rw [← log_le_log_iff (by norm_num) (by positivity),log_exp]
    linarith
  have hv := mul_le_mul (show log q+70 ≤ 92 by linarith) hx
    (by positivity : 0 ≤ (N:ℝ)^(-(1/4:ℝ))) (by norm_num)
  linarith

end Micro

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
theorem GRH.quadratic_star_micro {N f : ℕ} [NeZero f] (g : GRH)
    (hl : 21 ≤ log N) (hu : log N ≤ 43) {z : ℝ} (hz : z ≤ 240)
    (q : ℕ) (hq : (q:ℝ) ≤ √N) (hf : (f:ℝ) ≤ √N)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖starQ N (starPrimes N z q) χ - centerTerm N f‖ ≤ √N * (C f + 0.004) := by
  have hn : 0 < N := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  let s := starPrimes N z q
  have hs := starQ_geometric hn (E:=s)
    (fun p h => ((mem_starPrimes hn).mp h).1) χ
  have hc := sum_filter_add_sum_filter_not s (fun p => p ≤ 240) Micro.weight
  have ha := Micro.short (s:=s.filter (fun p => p ≤ 240))
    (fun p h => ⟨((mem_starPrimes hn).mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hb := Micro.long hn hu hq (s:=s.filter (fun p => ¬p ≤ 240)) (by
    intro p h
    obtain ⟨hm,hp⟩ := mem_filter.mp h
    obtain ⟨hpr,hh⟩ := (mem_starPrimes hn).mp hm
    have ht : (240:ℝ) < p := by exact_mod_cast lt_of_not_ge hp
    exact ⟨hpr,lt_of_not_ge hp,hh.resolve_left (by linarith)⟩)
  have hd := add_le_add ha hb
  rw [hc] at hd
  have he := hs.trans hd
  rw [←sub_add_sub_cancel _ (Q N χ) (centerTerm N f)]
  apply le_trans (norm_add_le _ _)
  unfold s at he
  linarith only [g.quadratic hn hp,he,Micro.bound hn hl hu hf]

end SignedReflection.Targets
end
end
