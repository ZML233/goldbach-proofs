import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.Reflect23
import Conjectures.Goldbach.ZwsAllSpectral.Reflect38

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check2A : ∀ t : Fin 35, pays 2 t.val = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check2B : ∀ t : Fin 35, pays 2 (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check2C : ∀ t : Fin 35, pays 2 (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check17p2 (t : Fin 105) : pays 2 t.val = true := by
  by_cases h : t.val < 35
  · exact check2A ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := check2B ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := check2C ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Third
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check7A : ∀ t : Fin 35, pays 7 t.val = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check7B : ∀ t : Fin 35, pays 7 (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check7C : ∀ t : Fin 35, pays 7 (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
theorem check17p7 (t : Fin 105) : pays 7 t.val = true := by
  by_cases h : t.val < 35
  · exact check7A ⟨t.val,h⟩
  by_cases h' : t.val < 70
  · have he := check7B ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := check7C ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Multi.Third
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
def idx (p : ℕ) : ℕ := if p = 29 then 215 else 219
structure Matched (mods : List ℕ) (z : ℕ) (marks : Finset ℕ) : Prop where
  cover : ∀ p ∈ mods, z ≤ bin p → p ∈ marks
  table : ∀ p ∈ marks, 3 ≤ p ∧ idx p = bin p
structure CreditFrame (a : Plan) (c : Cell) (z d C n w v H u : ℕ) (P : ℕ → ℕ) (marks : Finset ℕ) : Prop where
  zlow : 188 ≤ z
  zupper : z ≤ 256
  eligible : Eligible a.prior
  valid : Matched a.prior z marks
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*a.y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ a.y ≤ bin r
  qhi : d ≤ 2*a.y+834
  sieve : Layer a u w n H P
  lim : d-z-2*a.y+1 ≤ n
  checked : Fine.Verified C w v
  full : d ≤ z + 2*a.top + 18
  start : 960 ≤ a.top
  order : a.y ≤ a.top
variable {marks : Finset ℕ} (h : CreditFrame a c z d C n w v H u P marks)
include h
set_option maxHeartbeats 5000000 in
theorem CreditFrame.pair (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss a.prior (N*q) * (∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (P (turn (turn N q) (cls r)))
          (d-bin q-2*a.y-(bin r-a.y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy⟩ := h.long_spec hr
  have hlo := h.sieve.start
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := fine_shift hh hsl hq hr
  let k := d-bin q-2*a.y-(bin r-a.y)
  let t := turn N (q*r)
  let A := (low a c).filter (fun s => passes a.prior N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.y ≤ bin s ∧ bin s < a.top ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hs,hb'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb⟩ := h.long_spec hs
    simp only [passes,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1⟩
  have hk : k < n := by have := h.lim; unfold k; omega
  have hr₁ : 31 < r := by
    have ht : (4:ℝ) < log r := by
      linarith only [(bin_log hr).1,
        show (256:ℝ) ≤ bin r by exact_mod_cast hlo.trans hy]
    have hh := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 6).trans_lt
      (lt_log_iff_exp_lt (by exact_mod_cast hr.pos : (0:ℝ) < r) |>.mp ht)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    exact_mod_cast (show (31:ℝ) < r by linarith)
  have hmod : ∀ d ∈ a.prior, ¬ d ∣ r := by
    intro m hm he
    have hp := (h.eligible.2 m hm).1
    have := (Nat.prime_dvd_prime_iff_eq hp hr).mp he
    have := (h.eligible.2 m hm).2.2.1
    omega
  have hm₁ (e : ℕ) (he : e ≤ u+2) : loss a.prior (N*q) * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (P t) k := by
    refine cross_loss h.eligible hmod A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact he'.2
    intro g hg
    refine h.sieve.inner hg hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : loss a.prior (N*q) * (∑ s ∈ A, 1/(s:ℝ) * ((1-θ)*(W w (k-e-(bin s-a.y)):ℝ) +
      θ*(W w (k-(e+1)-(bin s-a.y)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (P t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s) =
      if passes a.prior N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [tested,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss a.prior (N*q))]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _ _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity) hb₀
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.y) by unfold k; omega,
    show k-e-(bin s-a.y)-1 = k-(e+1)-(bin s-a.y) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem CreditFrame.inside (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior (N*q) * (∑ r ∈ low a c, ∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk (low a c) (fun _ hr => by
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    obtain ⟨hp,hy⟩ := h.long_spec hr
    exact ⟨hp,hy,hl⟩)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hsl hq (mem_filter.mp hr).1) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
variable {marks : Finset ℕ} (h : CreditFrame a c z d C n w v H u P marks)
include h
set_option maxHeartbeats 1800000 in
lemma CreditFrame.outer_high (G : GRH) (ht : Tail a n H H' P F)
    (hq : q ∈ c.short N) {k : ℕ} (hk : k < n) :
    (∑ r ∈ high a c, 1/(r:ℝ) * (Cmp.lane (P (turn (turn N q) (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score N:ℝ)/15 * tailPrice a.top F (k-(a.top-a.y))) := by
  let j := k-(a.top-a.y)
  have hs : Above (high a c) a.top := fun r hr =>
    ⟨(h.long_spec (mem_filter.mp hr).1).1,le_of_not_gt (mem_filter.mp hr).2⟩
  have hb := weighted G hs h.start F ht.zero j
  have hE := E_pos
  have htp : (0:ℝ) ≤ (score N:ℝ)/15 := by positivity
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb htp)
    (show (0:ℝ) ≤ 1/E by positivity)
  refine le_trans ?_ hc
  rw [mul_sum,mul_sum]
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hp',hl⟩ := hs r hr
  have hg : 7 < r := prime_seven hp' (by have := h.start;omega)
  have hq' : 7 < q := prime_seven hp (by have := h.zlow;omega)
  have hm := ht.upper _ (turn_lt (turn N q) (cls r)) (k-(bin r-a.y)) (by omega)
  have he : turn (turn N q) (cls r) = turn (turn N q) r := by
    unfold turn cls
    conv_lhs => rw [Nat.mul_mod,←Nat.pow_mod]
    rw [←Nat.mul_mod]
  rw [he,turn_score _ hp' hg,turn_score _ hp hq',
    show k-(bin r-a.y)=j-(bin r-a.top) by have := h.order; unfold j;omega] at hm
  rw [he,show k-(bin r-a.y)=j-(bin r-a.top) by have := h.order; unfold j;omega]
  have h₁ : (Cmp.lane (P (turn (turn N q) r)) (j-(bin r-a.top)):ℝ)*15 ≤
      (F (j-(bin r-a.top)):ℝ)*score N := by exact_mod_cast hm
  have h₂ := hp'.pos
  field_simp
  linarith only [h₁]
set_option maxHeartbeats 1800000 in
theorem CreditFrame.outside (G : GRH) (ht : Tail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior (N*q) * (∑ r ∈ high a c, ∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * tailPrice a.top F (d-bin q-2*a.y-(a.top-a.y))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.outer_high G ht hq hk
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hsl hq (mem_filter.mp hr).1) ?_
  rw [←mul_sum]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem CreditFrame.short (G : GRH) (ht : Tail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior (N*q) * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H' (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  let f (r s : ℕ) := Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)
  have hs : ∀ r s, f r s = f s r := by
    intro r s
    unfold f arg
    rw [Nat.mul_right_comm q r s]
  have hv : ∀ r ∈ high a c, ∀ s ∈ high a c, f r s = 0 := by
    intro r hr s hS
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    obtain ⟨hS,hS'⟩ := mem_filter.mp hS
    unfold f
    rw [vanish hh h.full hp hz (h.long_spec hr).1 (le_of_not_gt hr')
      (h.long_spec hS).1 (le_of_not_gt hS'),zero_mul]
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have h₁ := h.inside hh hsl hq
  rw [he] at h₁
  have h₂ := h.outside G ht hh hsl hq
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr (ht.join _ hk)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
    (show (0:ℝ) ≤ E/(q:ℝ) by positivity))
    (show (0:ℝ) ≤ (N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15) by positivity)
  change loss a.prior (N*q) * (∑ r ∈ c.long, ∑ s ∈ c.long, f r s) ≤ _
  rw [sym_split a c f hs hv,he]
  unfold f
  linarith only [h₁,h₂,h₄]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {mods : List ℕ} {d N q z : ℕ} {marks : Finset ℕ}
lemma loss_scale (hm : Eligible mods) (hp : q.Prime) (hn : ¬ q ∣ N) :
    loss mods (N*q) = loss mods N * (if q ∈ mods then factor q q else 1) := by
  induction mods with
  | nil => simp [loss]
  | cons p l ih =>
    obtain ⟨hd,hs⟩ := hm
    obtain ⟨hnp,hnd⟩ := List.nodup_cons.mp hd
    have h₁ := ih ⟨hnd, fun d h => hs d (List.mem_cons_of_mem _ h)⟩
    by_cases he : q = p
    · subst p
      have he : factor q (N*q) = factor q q := by simp [factor]
      have hf : factor q N = 1 := by simp [factor,hn]
      simp [loss,h₁,he,hf,hnp]
    · have hl := (hs p List.mem_cons_self).1
      have hh : ¬ p ∣ q := fun h => he ((Nat.prime_dvd_prime_iff_eq hl hp).mp h).symm
      have hg : factor p (N*q) = factor p N := by simp [factor,hl.dvd_mul,hh]
      simp only [loss,h₁,hg,List.mem_cons,he,false_or]
      ring
def toll (q : ℕ) : ℕ := E / (q*(q-2)) + 1
lemma toll_le (h : 3 ≤ q) :
    (E:ℝ)/q * (1/(↑(q-2:ℕ):ℝ)) ≤ toll q := by
  have h₁ : 0 < q-2 := by omega
  have h₂ : 0 < q := by omega
  have hd := Nat.div_add_mod E (q*(q-2))
  have hu := Nat.mod_lt E (Nat.mul_pos h₂ h₁)
  have hi : E ≤ q*(q-2)*toll q := by
    rw [toll,mul_add,mul_one]
    omega
  have h' : (E:ℝ) ≤ q*(↑(q-2:ℕ):ℝ)*toll q := by exact_mod_cast hi
  field_simp
  linarith only [h']
set_option maxHeartbeats 1500000 in
lemma price_toll (hm : Eligible mods) (hr : Matched mods z marks) (hp : q.Prime)
    (hz : z ≤ bin q) (hn : ¬ q ∣ N)
    {x A T : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ T)
    (hx : loss mods (N*q) * x ≤ A * ((E:ℝ)/q * T)) :
    loss mods N * x ≤ A * ((E:ℝ)/q * T + if q ∈ marks then (toll q:ℝ)*T else 0) := by
  rw [loss_scale hm hp hn] at hx
  by_cases h : q ∈ mods
  · have hq := (hm.2 q h).2.1
    rw [ite_eq_left h,factor,ite_eq_left ⟨hq,dvd_refl q⟩] at hx
    rw [ite_eq_left (hr.cover _ h hz)]
    have hn₁ : 0 < q-2 := by omega
    have hn₂ : 0 < q-1 := by omega
    have he : (↑(q-1:ℕ):ℝ) = (↑(q-2:ℕ):ℝ)+1 := by
      exact_mod_cast (show q-1=q-2+1 by omega)
    have hf : (↑(q-2:ℕ):ℝ) / (↑(q-1:ℕ):ℝ) * (1 + 1/(↑(q-2:ℕ):ℝ)) = 1 := by
      field_simp
      linarith
    have ht' := mul_le_mul_of_nonneg_right (toll_le hq) ht
    calc
      _ = loss mods N * ((↑(q-2:ℕ):ℝ)/(↑(q-1:ℕ):ℝ)) * x * (1+1/(↑(q-2:ℕ):ℝ)) := by
        conv_lhs => rw [←mul_one (loss mods N*x),←hf]
        ring
      _ ≤ A * ((E:ℝ)/q * T) * (1+1/(↑(q-2:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht' ha]
  · rw [ite_eq_right h,mul_one] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (ite_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) le_rfl)) ha)
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
def surtax (marks : Finset ℕ) (d y H : ℕ) : ℕ :=
  ∑ p ∈ marks, toll p * atN R H (d-idx p-2*y)
def markedPrice (z d y H : ℕ) (marks : Finset ℕ) : ℕ :=
  Sharp.total z (d-z-2*y+1) H + surtax marks d y H
variable {marks : Finset ℕ} (h : CreditFrame a c z d C n w v H u P marks)
include h
set_option maxHeartbeats 1800000 in
theorem CreditFrame.net (G : GRH) (hb : Tail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) :
    loss a.prior N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * markedPrice z d a.y H' marks := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H' (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  let A := (N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)
  let T := fun q : ℕ => (atN R H' (d-z-2*a.y-(bin q-z)):ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  have localBound (q : ℕ) (hq : q ∈ c.short N) :=
    price_toll h.eligible h.valid (h.short_spec hq).1 (h.short_spec hq).2.1
      (mem_filter.mp hq).2.2.2 ha (show 0 ≤ T q by unfold T; positivity)
      (h.short G hb hh hsl hq)
  rw [mul_sum]
  refine le_trans (sum_le_sum localBound) ?_
  rw [←mul_sum,sum_add_distrib, markedPrice,Nat.cast_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ha
  · unfold T
    rw [ham,Sharp.total,vec_one,Nat.cast_sum]
    have he := E_pos
    refine sum_le_sum fun i hi => ?_
    rw [Nat.cast_mul,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right
      (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
  rw [←sum_filter,surtax,Nat.cast_sum]
  have hsub : (c.short N).filter (· ∈ marks) ⊆ marks := fun _ hq => (mem_filter.mp hq).2
  refine le_trans (b:=∑ q ∈ (c.short N).filter (· ∈ marks),
    ((toll q * atN R H' (d-idx q-2*a.y):ℕ):ℝ)) ?_
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  exact le_of_eq (sum_congr rfl fun q hq => by
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    have := (h.short_spec hq).2.1
    unfold T
    rw [Nat.cast_mul,(h.valid.table q hq').2,
      show d-z-2*a.y-(bin q-z) = d-bin q-2*a.y by omega])
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open Ext (Slice)
open SpectralChen.Intervals.Rows
variable {a : Plan} {b : Slice} {i N r q y j n w v H H' u m A D : ℕ} {P F : ℕ → ℕ}
variable {marks : Finset ℕ}
def markCell (b : Slice) (u i : ℕ) : Cell :=
  ⟨b.z/16,b.y/16,b.base+(u:ℝ)*((i:ℝ)+1)/64,1/100000000,by norm_num,
    by linarith [show (22:ℝ) ≤ b.base by exact_mod_cast b.lo,
      show 0 ≤ (u:ℝ)*((i:ℝ)+1)/64 by positivity],
    by gcongr; exact b.zy⟩
lemma markClock (b : Slice) (u i : ℕ) : 64*(markCell b u i).b = clock b u i := by
  unfold clock markCell
  push_cast
  ring
def markRounding (y j : ℕ) :=
  decide (y < 1024 ∧ 100000000*j*Seq.high y < 99999999*S*S ∧ S*S < (j+1)*Seq.low y)
set_option maxHeartbeats 2200000 in
theorem mark_start (h : markRounding y j = true) (hp : r.Prime)
    (hr : (y:ℝ)/64-1/100000000 < log r) : y ≤ bin r := by
  simp only [markRounding,decide_eq_true_eq] at h
  have hs := mul_pos S_pos S_pos
  have hd := Seq.split_approx h.1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have h₁ : exp (-(1/100000000)) < (r:ℝ)*exp (-(y/64)) := by
    have hh := mul_lt_mul_of_pos_right ((lt_log_iff_exp_lt hr').mp hr) (exp_pos (-(y/64)))
    rw [←exp_add] at hh
    convert hh using 2
    ring
  have h₂ : j < r := by
    by_contra! hf
    have he : (r:ℝ) ≤ j := by exact_mod_cast hf
    have hh := (Real.add_one_le_exp (-(1/100000000))).trans_lt
      (h₁.trans_le (mul_le_mul he hd.2 (exp_pos _).le (by positivity)))
    rw [←mul_div_assoc,lt_div_iff₀ hs] at hh
    have h₃ := (Nat.cast_lt (α:=ℝ)).mpr h.2.1
    push_cast at h₃ hh
    linarith only [h₃,hh]
  have h₃ := (Nat.cast_lt (α:=ℝ)).mpr h.2.2
  have h₄ : 1 < (r:ℝ)*exp (-(y/64)) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul (Nat.cast_le.mpr (Nat.succ_le_of_lt h₂)) hd.1
      (by positivity) (by positivity))
    rw [←mul_div_assoc,lt_div_iff₀ hs,one_mul,←Nat.cast_mul,←Nat.cast_mul]
    exact h₃
  rw [exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _)] at h₄
  have h₅ := (lt_log_iff_exp_lt hr').mpr h₄
  have h₆ : y < bin r+1 := by
    exact_mod_cast (show (y:ℝ) < bin r+1 by linarith [bin_log hp])
  omega
theorem rounding175 : markRounding 700 56246 = true := by decide +kernel
def markBill (b : Slice) (u i H m A D : ℕ) (marks : Finset ℕ) :=
  6*clock b u i*D*Cmp.unit*markedPrice (4*b.z) (clock b u i) (4*b.y) H marks*1000000 ≤
    64*4*A*E^4*m
set_option maxHeartbeats 2000000 in
lemma mark_read (hd : 0 < D) (hb : markBill b u i H m A D marks) :
    (markCell b u i).b/4*((Cmp.unit:ℝ)/E^4)*markedPrice (4*b.z) (clock b u i) (4*b.y) H marks ≤
      ((m:ℝ)/1000000) * ((A:ℝ)/D) / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hp
  have he := E_pos
  rw [←markClock] at hp
  field_simp
  linarith only [hp]
structure CreditPacket (a : Plan) (b : Slice) (j n w v H H' u : ℕ) (P F : ℕ → ℕ) (marks : Finset ℕ) : Prop where
  zlow : 188 ≤ 4*b.z
  zupper : 4*b.z ≤ 256
  eligible : Eligible a.prior
  valid : Matched a.prior (4*b.z) marks
  start : markRounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : 64*(b.base+1) - 4*b.z - 2*a.y + 1 ≤ n
  full : 64*(b.base+1) ≤ 4*b.z + 2*a.top + 18
  qhi : 64*(b.base+1) ≤ 2*a.y+834
  sieve : Layer a u w n H P
  checked : Fine.Verified (b.base+1) w v
  cutoff : 960 ≤ a.top
  order : a.y ≤ a.top
  step : u ≤ 4
  tail : Tail a n H H' P F
variable (h : CreditPacket a b j n w v H H' u P F marks)
include h
lemma CreditPacket.short (hq : q ∈ (markCell b u i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < clock b u i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((markCell b u i).b-2*(markCell b u i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (markCell b u i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := markClock b u i
  dsimp [markCell] at hw hx he
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < clock b u i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < clock b u i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma CreditPacket.long (hr : r ∈ (markCell b u i).long) : r.Prime ∧ a.y ≤ bin r := by
  obtain ⟨_,hp,ha,_⟩ := mem_filter.mp hr
  refine ⟨hp,?_⟩
  rw [h.align]
  apply mark_start h.start hp
  dsimp [markCell] at ha
  push_cast
  linarith
theorem CreditPacket.frame (hi : u*(i+1) ≤ 64) :
    CreditFrame a (markCell b u i) (4*b.z) (clock b u i) (b.base+1) n w v H u P marks := by
  have hm : clock b u i ≤ 64*(b.base+1) := by unfold clock; omega
  refine ⟨h.zlow,h.zupper,h.eligible,h.valid,fun hq => h.short hq,
    fun hr => h.long hr,hm.trans h.qhi,h.sieve,?_,h.checked,hm.trans h.full,h.cutoff,h.order⟩
  have := h.lim
  omega
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open Ext (Slice)
open SpectralChen.Intervals.Rows
variable {a : Plan} {b : Slice} {i N r q y j n w v H H' u m A D : ℕ} {P F : ℕ → ℕ}
variable {marks : Finset ℕ}
def Credit (mods : List ℕ) (z A D : ℕ) (marks : Finset ℕ) (N : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ 375000 →
    ((m:ℝ)/1000000) * (((A:ℝ)/D)*((score N:ℝ)/15)) ≤
      ((m:ℝ)/1000000 + ChenLoghat.inactiveMark N marks / 2) *
        (loss mods N * V N (exp (z/16)))
variable (h : CreditPacket a b j n w v H H' u P F marks)
include h
set_option maxHeartbeats 2600000 in
theorem CreditPacket.reflection (G : GRH)
    (hn : 4 ≤ N) (hi : u*(i+1) ≤ 64) (hd : 0 < D) (hb : markBill b u i H' m A D marks)
    (hm : m ≤ 375000) (hv : Credit a.prior b.z A D marks N)
    (hl : (b.base:ℝ)+(u:ℝ)*(i:ℝ)/64 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+(u:ℝ)*((i:ℝ)+1)/64) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000 + ChenLoghat.inactiveMark N marks / 2) * B .first N (exp (b.z/16)) := by
  have hsl : (clock b u i:ℝ) ≤ 64*log N+u := by
    rw [←markClock]
    dsimp [markCell]
    linarith only [hl]
  have hh : Within N (clock b u i) := by
    constructor
    · have hstep : (u:ℝ) ≤ 4 := by exact_mod_cast h.step
      linarith only [hsl,hstep]
    · rw [←markClock]
      dsimp [markCell]
      linarith only [hu]
    · omega
  have hc : (markCell b u i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [markCell]
    push_cast
    have hi' : (u:ℝ)*((i:ℝ)+1) ≤ 64 := by exact_mod_cast hi
    linarith only [hi']
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size124 hn (by linarith [show (0:ℝ) ≤ (u:ℝ)*(i:ℝ)/64 by positivity])
  have hf := seqTest h.eligible (markCell b u i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu
  rw [Cell.qL_eq] at hf
  refine le_of_mul_le_mul_left ?_ (loss_pos a.prior N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos a.prior N).le) ?_
  rw [mul_left_comm (loss a.prior N) ((markCell b u i).b/4)]
  have hhp := (markCell b u i).bpos
  refine (mul_le_mul_of_nonneg_left ((h.frame hi).net G h.tail hh hsl) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (mark_read hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left (hv m hm)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  change _ ≤ loss a.prior N * (((m:ℝ)/1000000 + ChenLoghat.inactiveMark N marks / 2)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [h.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SpectralChen.Intervals.Rows
open ChenLoghat (inactiveMark)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2600000 in
theorem binMark {p i : ℕ} (hp : p.Prime)
    (hlo : (2.718282:ℝ)^i < (p:ℝ)^64)
    (hhi : (p:ℝ)^64 < (2.718281:ℝ)^(i+1)) : i = bin p := by
  have hp₁ := hp.pos
  have lo : (i:ℝ) < 64*log p := by
    have he : exp (i:ℝ) ≤ (2.718282:ℝ)^i := by
      rw [← mul_one (i:ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
    have hh := (lt_log_iff_exp_lt (by positivity : (0:ℝ)<(p:ℝ)^64)).mpr (he.trans_lt hlo)
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  have hi : 64*log p < (i:ℝ)+1 := by
    have he : (2.718281:ℝ)^(i+1) ≤ exp (↑(i+1:ℕ):ℝ) := by
      rw [← mul_one (↑(i+1:ℕ):ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
    have hh := (log_lt_iff_lt_exp (by positivity : (0:ℝ)<(p:ℝ)^64)).mpr (hhi.trans_le he)
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  obtain ⟨ha,hb⟩ := bin_log hp
  have h₁ : i < bin p+1 := by exact_mod_cast lo.trans_le hb
  have h₂ : bin p < i+1 := by exact_mod_cast ha.trans hi
  omega
set_option maxRecDepth 32768 in
theorem idx29 : idx 29 = bin 29 :=
  binMark (i:=215) (by decide) (by norm_num) (by norm_num)
set_option maxHeartbeats 8000000 in
theorem enabled29x : Eligible [29,23,19,17,13,11] := by decide +kernel
theorem matched29x : Matched [29,23,19,17,13,11] 208 {29} := by
  constructor
  · intro p hp hz
    rcases List.mem_cons.mp hp with hp|hp
    · simp [hp]
    exact False.elim ((lt_irrefl p) (limit52 p hp p (enabled52.2 p hp).1 hz))
  intro p hp
  rw [mem_singleton.mp hp]
  exact ⟨by decide,idx29⟩
theorem credit29x (N : ℕ) : Credit [29,23,19,17,13,11] 52 1785 8192 {29} N := by
  intro m hm
  have h₁ := v52 N
  have h₂ : (m:ℝ) ≤ 375000 := by exact_mod_cast hm
  have h₃ : (m:ℝ)/1000000 ≤ ((m:ℝ)/1000000 + inactiveMark N {29}/2) * factor 29 N := by
    by_cases h : 29 ∣ N <;> norm_num [inactiveMark,factor,h]
    linarith only [h₂]
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (m:ℝ)/1000000 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₃ ((show (0:ℝ) ≤ (1785/8192:ℝ)*((score N:ℝ)/15) by positivity).trans h₁)
  rw [loss]
  push_cast
  linarith only [h₄,h₅]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SignedReflection.Reciprocal.S09
variable {K a b i : ℕ} {s : Finset ℕ}
def slicePrice (i : ℕ) : ℕ := E*1000/(1000*i+499) + 1
lemma slice_round (i : ℕ) :
    (1000/(1000*(i:ℝ)+499))*E ≤ slicePrice i := by
  have h₀ := Nat.div_add_mod (E*1000) (1000*i+499)
  have h₁ := Nat.mod_lt (E*1000) (by omega : 0 < 1000*i+499)
  have hh : E*1000 ≤ (1000*i+499)*slicePrice i := by
    rw [slicePrice,mul_add,mul_one]
    omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hc
  field_simp
  linarith only [hc]
set_option maxHeartbeats 2200000 in
lemma slice_log (hi : 250 ≤ i) :
    (log (((i:ℝ)+1)/64)-log ((i:ℝ)/64))*E ≤ slicePrice i := by
  have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hx : (250:ℝ) ≤ i := by exact_mod_cast hi
  rw [←log_div (by positivity) (by positivity),
    show ((i:ℝ)+1)/64/(i/64) = 1+1/i by field_simp]
  refine le_trans (mul_le_mul_of_nonneg_right
    ((log_le_iff_le_exp (by positivity : (0:ℝ) < 1+1/i)).mpr ?_) E_pos.le) (slice_round i)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ 1000/(1000*(i:ℝ)+499)) 3)
  norm_num [Finset.sum_range_succ,Nat.factorial]
  field_simp
  linarith only [hx]
lemma slice_sum (ha : 250 ≤ K+a) (hab : a ≤ b) :
    (log (((K:ℝ)+b)/64)-log (((K:ℝ)+a)/64))*E ≤ ∑ i ∈ Ico a b, (slicePrice (K+i):ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb,Nat.cast_succ]
    have hh := slice_log (by omega : 250 ≤ K+b)
    rw [Nat.cast_add] at hh
    rw [← add_assoc]
    linarith
def sliceError (b : ℕ) :=
  if b ≤ 48 then 6550000 else if b ≤ 112 then 5740000 else if b ≤ 176 then 5000000 else 4530000
lemma startRoot : (2048:ℝ) ≤ exp (15.25/2) := by
  rw [← log_le_iff_le_exp (by norm_num),show (2048:ℝ) = 2^11 by norm_num,log_pow]
  push_cast
  linarith only [log_two_lt_d9]
set_option maxHeartbeats 2700000 in
lemma slice_t2 {u v : ℝ} (G : GRH) (hu : 15.25 ≤ u) (hv : u ≤ v)
    (hb : 15.25 + (b:ℝ)/64 ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + (sliceError b:ℝ)/E := by
  have est {w t : ℝ} (hw : 2 ≤ w) (hw' : w ≤ v) (ht : 0 < t) (hex : t ≤ exp (w/2)) :=
    t2_thresholds G (by linarith : 13 ≤ u) hv (a:=15.25) (b:=w)
      (by norm_num) hw hu hw' (by norm_num) ht startRoot hex s hs
  unfold sliceError
  split
  · exact (est (by norm_num) (hu.trans hv) (by norm_num) startRoot).trans
      (add_le_add le_rfl (by norm_num [E]))
  rename_i h
  split
  · have ht : (2970:ℝ) ≤ exp (16/2) := by
      simpa only [Nat.cast_ofNat] using Ratio.root_cert 16 2970 (by norm_num)
    have h' : (48:ℝ) ≤ b := by exact_mod_cast (by omega : 48 ≤ b)
    exact (est (w:=16) (by norm_num) (by linarith only [hb,h']) (by norm_num) ht).trans
      (add_le_add le_rfl (by norm_num [E]))
  split
  · have ht : (4900:ℝ) ≤ exp (17/2) := by
      simpa only [Nat.cast_ofNat] using Ratio.root_cert 17 4900 (by norm_num)
    have h' : (112:ℝ) ≤ b := by exact_mod_cast (by omega : 112 ≤ b)
    exact (est (w:=17) (by norm_num) (by linarith only [hb,h']) (by norm_num) ht).trans
      (add_le_add le_rfl (by norm_num [E]))
  · have ht : (8000:ℝ) ≤ exp (18/2) := by
      simpa only [Nat.cast_ofNat] using Ratio.root_cert 18 8000 (by norm_num)
    have h' : (176:ℝ) ≤ b := by exact_mod_cast (by omega : 176 ≤ b)
    exact (est (w:=18) (by norm_num) (by linarith only [hb,h']) (by norm_num) ht).trans
      (add_le_add le_rfl (by norm_num [E]))
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {K a b k : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 1800000 in
theorem gain_range (G : GRH) (hs : Above s K) (hK : 976 ≤ K) (h : a ≤ b) :
    (∑ i ∈ Ico a b, mass s K i) ≤ (∑ i ∈ Ico a b, (slicePrice (K+i):ℝ)) + (sliceError b:ℝ) := by
  have hl : (976:ℝ) ≤ K := by exact_mod_cast hK
  have hb : (a:ℝ) ≤ b := by exact_mod_cast h
  have hu : 15.25 ≤ ((K:ℝ)+a)/64 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hv : ((K:ℝ)+a)/64 ≤ ((K:ℝ)+b)/64 := by linarith
  rw [mass_range hs]
  have hh := slice_t2 G hu hv (b:=b) (by linarith)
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
  exact add_le_add (slice_sum (by omega : 250 ≤ K+a) h) (by rw [div_mul_cancel₀ _ E_pos.ne'])
set_option maxHeartbeats 2000000 in
lemma local_variation {d : ℕ → ℝ} (k : ℕ) (f : ℕ → ℕ) (fz : f 0 = 0)
    (hd : ∀ a b, a ≤ b → (∑ i ∈ Ico a b, d i) ≤ (sliceError b:ℝ)) :
    (∑ i ∈ range k, d i * f (k-i)) ≤
      ∑ i ∈ range k, (sliceError (i+1):ℝ) * (↑(f (k-i) - f (k-(i+1)) : ℕ):ℝ) := by
  suffices aux : ∀ m ≤ k, (∑ i ∈ range m, d i * f (k-i)) ≤ balance d m * f (k-m) +
      ∑ i ∈ range m, (sliceError (i+1):ℝ) * (↑(f (k-i) - f (k-(i+1)) : ℕ):ℝ) by
    simpa [fz] using aux k le_rfl
  intro m hm
  induction m with
  | zero => simp [balance]
  | succ m ih =>
    obtain ⟨hl,j,hj,he⟩ := balance_suffix d (m+1)
    have hu := he.trans_le (hd j (m+1) hj)
    have hd' : balance d m + d m ≤ balance d (m+1) := le_max_right _ _
    have hstep := mul_le_mul_of_nonneg_right hd' (show (0:ℝ) ≤ f (k-m) by positivity)
    have hs : (f (k-m):ℝ) - f (k-(m+1)) ≤ ↑(f (k-m) - f (k-(m+1)) : ℕ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : f (k-m) ≤ f (k-m) - f (k-(m+1)) + f (k-(m+1)))
    have hinc := (mul_le_mul_of_nonneg_left hs hl).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih (by omega),hstep,hinc]
def gainPrice (K : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  vec 1 (fun i => slicePrice (K+i) * f (k-i) +
    sliceError (i+1) * (f (k-i)-f (k-(i+1)))) k
set_option maxHeartbeats 1800000 in
theorem gain_weighted (G : GRH) (hs : Above s K) (hK : 976 ≤ K)
    (f : ℕ → ℕ) (fz : f 0 = 0) (k : ℕ) :
    (∑ p ∈ s, (E:ℝ)/p * f (k-(bin p-K))) ≤ (gainPrice K f k:ℝ) := by
  let t := s.filter fun p => bin p-K < k
  have ht : Above t K := fun p hp => hs p (mem_filter.mp hp).1
  have hz : ∑ p ∈ s, (E:ℝ)/p * f (k-(bin p-K)) =
      ∑ p ∈ t, (E:ℝ)/p * f (k-(bin p-K)) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hno
    have h : k ≤ bin p-K := le_of_not_gt fun h => hno (mem_filter.mpr ⟨hp,h⟩)
    rw [Nat.sub_eq_zero_of_le h,fz,Nat.cast_zero,mul_zero]
  have hf := mass_fiber (n:=k) ht (fun _ hp => (mem_filter.mp hp).2) 1
    (fun i => (f (k-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at hf
  have hh := local_variation (d:=fun i => mass t K i - (slicePrice (K+i):ℝ)) k f fz (by
    intro a b hab
    rw [sum_sub_distrib]
    exact sub_le_iff_le_add'.mpr (gain_range G ht hK hab))
  rw [hz,hf,gainPrice,vec_one,Nat.cast_sum]
  simp only [sub_mul,sum_sub_distrib] at hh
  simp only [Nat.cast_add,Nat.cast_mul,sum_add_distrib]
  linarith only [hh]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
structure GainTail (a : Plan) (n H H' : ℕ) (P F : ℕ → ℕ) : Prop where
  zero : F 0 = 0
  upper : ∀ t < 105, ∀ k < n, Cmp.lane (P t) k * 15 ≤ F k * score t
  join : ∀ k < n, atN R H k + 2*gainPrice a.top F (k-(a.top-a.y)) ≤ atN R H' k
variable {marks : Finset ℕ} (h : CreditFrame a c z d C n w v H u P marks)
include h
set_option maxHeartbeats 1800000 in
lemma CreditFrame.gain_high (G : GRH) (hk₀ : 976 ≤ a.top) (ht : GainTail a n H H' P F)
    (hq : q ∈ c.short N) {k : ℕ} (hk : k < n) :
    (∑ r ∈ high a c, 1/(r:ℝ) * (Cmp.lane (P (turn (turn N q) (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score N:ℝ)/15 * gainPrice a.top F (k-(a.top-a.y))) := by
  let j := k-(a.top-a.y)
  have hs : Above (high a c) a.top := fun r hr =>
    ⟨(h.long_spec (mem_filter.mp hr).1).1,le_of_not_gt (mem_filter.mp hr).2⟩
  have hb := gain_weighted G hs hk₀ F ht.zero j
  have hE := E_pos
  have htp : (0:ℝ) ≤ (score N:ℝ)/15 := by positivity
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb htp)
    (show (0:ℝ) ≤ 1/E by positivity)
  refine le_trans ?_ hc
  rw [mul_sum,mul_sum]
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hp',hl⟩ := hs r hr
  have hg : 7 < r := prime_seven hp' (by have := h.start;omega)
  have hq' : 7 < q := prime_seven hp (by have := h.zlow;omega)
  have hm := ht.upper _ (turn_lt (turn N q) (cls r)) (k-(bin r-a.y)) (by omega)
  have he : turn (turn N q) (cls r) = turn (turn N q) r := by
    unfold turn cls
    conv_lhs => rw [Nat.mul_mod,←Nat.pow_mod]
    rw [←Nat.mul_mod]
  rw [he,turn_score _ hp' hg,turn_score _ hp hq',
    show k-(bin r-a.y)=j-(bin r-a.top) by have := h.order; unfold j;omega] at hm
  rw [he,show k-(bin r-a.y)=j-(bin r-a.top) by have := h.order; unfold j;omega]
  have h₁ : (Cmp.lane (P (turn (turn N q) r)) (j-(bin r-a.top)):ℝ)*15 ≤
      (F (j-(bin r-a.top)):ℝ)*score N := by exact_mod_cast hm
  have h₂ := hp'.pos
  field_simp
  linarith only [h₁]
set_option maxHeartbeats 1800000 in
theorem CreditFrame.gain_outside (G : GRH) (hk₀ : 976 ≤ a.top) (ht : GainTail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior (N*q) * (∑ r ∈ high a c, ∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * gainPrice a.top F (d-bin q-2*a.y-(a.top-a.y))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.gain_high G hk₀ ht hq hk
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hsl hq (mem_filter.mp hr).1) ?_
  rw [←mul_sum]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem CreditFrame.gain_short (G : GRH) (hk₀ : 976 ≤ a.top) (ht : GainTail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior (N*q) * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H' (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  let f (r s : ℕ) := Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)
  have hs : ∀ r s, f r s = f s r := by
    intro r s
    unfold f arg
    rw [Nat.mul_right_comm q r s]
  have hv : ∀ r ∈ high a c, ∀ s ∈ high a c, f r s = 0 := by
    intro r hr s hS
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    obtain ⟨hS,hS'⟩ := mem_filter.mp hS
    unfold f
    rw [vanish hh h.full hp hz (h.long_spec hr).1 (le_of_not_gt hr')
      (h.long_spec hS).1 (le_of_not_gt hS'),zero_mul]
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have h₁ := h.inside hh hsl hq
  rw [he] at h₁
  have h₂ := h.gain_outside G hk₀ ht hh hsl hq
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr (ht.join _ hk)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
    (show (0:ℝ) ≤ E/(q:ℝ) by positivity))
    (show (0:ℝ) ≤ (N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15) by positivity)
  change loss a.prior (N*q) * (∑ r ∈ c.long, ∑ s ∈ c.long, f r s) ≤ _
  rw [sym_split a c f hs hv,he]
  unfold f
  linarith only [h₁,h₂,h₄]
set_option maxHeartbeats 1800000 in
theorem CreditFrame.gain_net (G : GRH) (hk₀ : 976 ≤ a.top) (hb : GainTail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) :
    loss a.prior N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * markedPrice z d a.y H' marks := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H' (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  let A := (N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)
  let T := fun q : ℕ => (atN R H' (d-z-2*a.y-(bin q-z)):ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  have localBound (q : ℕ) (hq : q ∈ c.short N) :=
    price_toll h.eligible h.valid (h.short_spec hq).1 (h.short_spec hq).2.1
      (mem_filter.mp hq).2.2.2 ha (show 0 ≤ T q by unfold T; positivity)
      (h.gain_short G hk₀ hb hh hsl hq)
  rw [mul_sum]
  refine le_trans (sum_le_sum localBound) ?_
  rw [←mul_sum,sum_add_distrib, markedPrice,Nat.cast_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) ha
  · unfold T
    rw [ham,Sharp.total,vec_one,Nat.cast_sum]
    have he := E_pos
    refine sum_le_sum fun i hi => ?_
    rw [Nat.cast_mul,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right
      (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
  rw [←sum_filter,surtax,Nat.cast_sum]
  have hsub : (c.short N).filter (· ∈ marks) ⊆ marks := fun _ hq => (mem_filter.mp hq).2
  refine le_trans (b:=∑ q ∈ (c.short N).filter (· ∈ marks),
    ((toll q * atN R H' (d-idx q-2*a.y):ℕ):ℝ)) ?_
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  exact le_of_eq (sum_congr rfl fun q hq => by
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    have := (h.short_spec hq).2.1
    unfold T
    rw [Nat.cast_mul,(h.valid.table q hq').2,
      show d-z-2*a.y-(bin q-z) = d-bin q-2*a.y by omega])
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open Ext (Slice)
open SpectralChen.Intervals.Rows
variable {a : Plan} {b : Slice} {i N r q y j n w v H H' u m A D : ℕ} {P F : ℕ → ℕ}
variable {marks : Finset ℕ}
theorem rounding182 : markRounding 728 87116 = true := by decide +kernel
structure GainPacket (a : Plan) (b : Slice) (j n w v H H' u : ℕ) (P F : ℕ → ℕ) (marks : Finset ℕ) : Prop where
  zlow : 188 ≤ 4*b.z
  zupper : 4*b.z ≤ 256
  eligible : Eligible a.prior
  valid : Matched a.prior (4*b.z) marks
  start : markRounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : 64*(b.base+1) - 4*b.z - 2*a.y + 1 ≤ n
  full : 64*(b.base+1) ≤ 4*b.z + 2*a.top + 18
  qhi : 64*(b.base+1) ≤ 2*a.y+834
  sieve : Layer a u w n H P
  checked : Fine.Verified (b.base+1) w v
  cutoff : 976 ≤ a.top
  order : a.y ≤ a.top
  step : u ≤ 4
  tail : GainTail a n H H' P F
variable (h : GainPacket a b j n w v H H' u P F marks)
include h
lemma GainPacket.short (hq : q ∈ (markCell b u i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < clock b u i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((markCell b u i).b-2*(markCell b u i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (markCell b u i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := markClock b u i
  dsimp [markCell] at hw hx he
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < clock b u i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < clock b u i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma GainPacket.long (hr : r ∈ (markCell b u i).long) : r.Prime ∧ a.y ≤ bin r := by
  obtain ⟨_,hp,ha,_⟩ := mem_filter.mp hr
  refine ⟨hp,?_⟩
  rw [h.align]
  apply mark_start h.start hp
  dsimp [markCell] at ha
  push_cast
  linarith
theorem GainPacket.frame (hi : u*(i+1) ≤ 64) :
    CreditFrame a (markCell b u i) (4*b.z) (clock b u i) (b.base+1) n w v H u P marks := by
  have hm : clock b u i ≤ 64*(b.base+1) := by unfold clock; omega
  refine ⟨h.zlow,h.zupper,h.eligible,h.valid,fun hq => h.short hq,
    fun hr => h.long hr,hm.trans h.qhi,h.sieve,?_,h.checked,hm.trans h.full,(by decide : 960 ≤ 976).trans h.cutoff,h.order⟩
  have := h.lim
  omega
set_option maxHeartbeats 2600000 in
theorem GainPacket.reflection (G : GRH)
    (hn : 4 ≤ N) (hi : u*(i+1) ≤ 64) (hd : 0 < D) (hb : markBill b u i H' m A D marks)
    (hm : m ≤ 375000) (hv : Credit a.prior b.z A D marks N)
    (hl : (b.base:ℝ)+(u:ℝ)*(i:ℝ)/64 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+(u:ℝ)*((i:ℝ)+1)/64) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000 + ChenLoghat.inactiveMark N marks / 2) * B .first N (exp (b.z/16)) := by
  have hsl : (clock b u i:ℝ) ≤ 64*log N+u := by
    rw [←markClock]
    dsimp [markCell]
    linarith only [hl]
  have hh : Within N (clock b u i) := by
    constructor
    · have hstep : (u:ℝ) ≤ 4 := by exact_mod_cast h.step
      linarith only [hsl,hstep]
    · rw [←markClock]
      dsimp [markCell]
      linarith only [hu]
    · omega
  have hc : (markCell b u i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [markCell]
    push_cast
    have hi' : (u:ℝ)*((i:ℝ)+1) ≤ 64 := by exact_mod_cast hi
    linarith only [hi']
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size124 hn (by linarith [show (0:ℝ) ≤ (u:ℝ)*(i:ℝ)/64 by positivity])
  have hf := seqTest h.eligible (markCell b u i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu
  rw [Cell.qL_eq] at hf
  refine le_of_mul_le_mul_left ?_ (loss_pos a.prior N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos a.prior N).le) ?_
  rw [mul_left_comm (loss a.prior N) ((markCell b u i).b/4)]
  have hhp := (markCell b u i).bpos
  refine (mul_le_mul_of_nonneg_left ((h.frame hi).gain_net G h.cutoff h.tail hh hsl) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (mark_read hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left (hv m hm)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  change _ ≤ loss a.prior N * (((m:ℝ)/1000000 + ChenLoghat.inactiveMark N marks / 2)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [h.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open SpectralChen.Intervals.Rows
open ChenLoghat (inactiveMark)
set_option maxRecDepth 32768 in
theorem idx31 : idx 31 = bin 31 :=
  binMark (i:=219) (by decide) (by norm_num) (by norm_num)
set_option maxHeartbeats 9000000 in
theorem enabled31x : Eligible [31,29,23,19,17,13,11] := by decide +kernel
theorem matched31x : Matched [31,29,23,19,17,13,11] 212 {29,31} := by
  constructor
  · intro p hp hz
    rcases List.mem_cons.mp hp with hp|hp
    · simp [hp]
    have he := matched29x.cover _ hp (by omega)
    simp at he
    simp [he]
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact ⟨by decide,idx29⟩
  · exact ⟨by decide,idx31⟩
set_option maxHeartbeats 2800000 in
theorem v53 (N : ℕ) :
    (1785/8192:ℝ) * ((score N:ℝ)/15) ≤ loss [23,19,17,13,11] N * V N (exp (53/16)) := by
  have hh : exp (53 / (16:ℝ)) < (29:ℕ) := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    have h := (bin_log (show Nat.Prime 29 by decide)).1
    rw [←idx29,show idx 29 = 215 by rfl] at h
    push_cast at h
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Eleven.v_subset11 (N:=N) hh {23,19,17,13,11,3,5,7}
    (by simp) (by decide)) (loss_pos _ N).le)
  rw [cancel (by decide) (by decide), cancel (by decide) (by decide), cancel (by decide) (by decide),
      cancel (by decide) (by decide), cancel (by decide) (by decide)]
  norm_num [prod_insert,score,loss,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num
theorem credit31x (N : ℕ) : Credit [31,29,23,19,17,13,11] 53 1785 8192 {29,31} N := by
  intro m hm
  have h₁ := v53 N
  have h₂ : (m:ℝ) ≤ 375000 := by exact_mod_cast hm
  have h₃ : (m:ℝ)/1000000 ≤ ((m:ℝ)/1000000 + inactiveMark N {29,31}/2) * factor 29 N * factor 31 N := by
    by_cases h : 29 ∣ N <;> by_cases h' : 31 ∣ N <;>
      norm_num [inactiveMark,factor,h,h'] <;> linarith only [h₂]
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (m:ℝ)/1000000 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₃ ((show (0:ℝ) ≤ (1785/8192:ℝ)*((score N:ℝ)/15) by positivity).trans h₁)
  rw [loss,loss]
  push_cast
  linarith only [h₄,h₅]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Wing
def fee : ℕ := 0x9879750164b226023cbcd6032133480412b78e0511f49e061f9ec8073c745e08693e4909a6d0c90af60c2a0c57dd7b0dcd3f8e0f573bcf10f6eb3512ad776c147c1bf1166427541866fcaf1a8614e81cc300771f1f6927219d13d4243de2b62703d75d29f115712d07e535304ab68233bc240a375ef6ed3b362aaa3f44f157438eb85a48172dff4ce246db51f444a45751bd2d5cffa25e63034b5d69627e7b70237c16774d0ba17ee6899186f7f7588f8a0d6698a65002a257261eaca7f45fb7a53b42c35cba5acfdd9892dfcec310e984d30fe5de8156e209b6c6de4f603ad9ef69c6d4d75c3ecef27764c8293259c060c3b2b77a906ead537c38a1c311fe949a7a2685a331cd749d6ddc613e12404b2c1a0831fd3f0e15319e9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def coeff : ℕ := SignedReflection.Reciprocal.Micro.Joint.Multi.Tight.coeff27
def ceiling : ℕ := 0x105ae57ef50e3bd00000001017524e1c968c700000000fd3a60afabb71400000000f8fe36aa7fc38300000000f4c0f63f612b6000000000f08293fdd669c600000000ec42fafe60292500000000e80253d6869cc800000000e3c0e3549db82b00000000df7ecbe842aa6600000000db3c2bdc07602f00000000d6f948f1c5cb8000000000d2b6565adab27b00000000ce73a2b0d5216f00000000ca315faca41fee00000000c5efc4d9fab48d00000000c1aef828a9007700000000bd6f59bdf6231c00000000b931561040e03400000000b4f570a8b98ab400000000b0bbdb83b5b26600000000ac84f21cb9d3ed00000000a8511e386810bd00000000a420d79d9ff1c2000000009ff4b3a1acc0b8000000009bcced94165dcd0000000097aa39c517f4ab00000000938d34ed52dfe6000000008f764c88fab773000000008b65d91cf2ea6900000000875c56da312f4d00000000835a6f2f287eaf000000007f60a924218da9000000007b6f9a60967397000000007787c78b1878210000000073a9ecfe9f4719000000006fd6d46573639d000000006c0ed20560c8290000000068528b183bb9ea0000000064a2648a1442f40000000060ff4b7787dd60000000005d6987fa9b94d80000000059e1775db25973000000005667a9ce19925b0000000052fccfff1bc93c000000004fa14f5593a63a000000004c55afda7b7d2700000000491a676f9f24160000000045efcf26dc38a80000000042d66746370a93000000003fce8fcd415b2d000000003cd8bc7c2d52480000000039f548281883e20000000037248f7757fd0e000000003466e8d6e722c20000000031bc9e9a47a91a000000002f25ff7a054b48000000002ca356df07c71c000000002a34bfe7f9807f0000000027da8ebcced6a0000000002594eb3266d684000000002363d8fcf8fe2800000000214751cd00b26b000000001f3f4461af7846000000001d4ba36498c764000000001b6c7a0dadd8560000000019a1adc6e536410000000017eaf80999c7880000000016482174a5b0e00000000014b9012337b24300000000133d47860fcbf40000000011d4870a39739000000000107e66f911e3cc000000000f3a6cda6dc08b000000000e082309d64e6e000000000ce736615532a8000000000bd7182d0159f4000000000ad745b375d5a00000000009e72d607827020000000009064b73137347000000000833f9b3c64d5400000000076fb3f4a0bcbe0000000006b8e9ba22ed5700000000060f1ba82b3343000000000571af1abd0b0e0000000004e021e51643ae000000000459ee49ca02560000000003de8feb2d0ee900000000036d6fe482637b00000000030616df1113f80000000002a7ff37c6c794000000000252a2d624ccfc00000000020580472121520000000001c01021147a42000000000181d044b554dc00000000014a4957decee2000000000118fd8efc17380000000000ed755760281d0000000000c74283a283ba0000000000a5ef30bcc1bc0000000000890b493523240000000000702a93a2668800000000005aea4ca276a0000000000048ea29fa5028000000000039ced50169fe00000000002d3fbd4cdcb5000000000022ec340badfb00000000001a8810e2a16a000000000013cbf73e9d8100000000000e78d8209a1800000000000a54f53b93830000000000072d7faddcaf000000000004d43ee1fb8500000000000320d7cc5e73000000000001ef79d5409700000000000121cdc58d9d0000000000009dbd4652e50000000000004e55521fd20000000000002252ff45a40000000000000c9a1d485600000000000003854abfa100000000000000943da7d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem verified35 : Fine.Verified 35 fee coeff :=
  ⟨by decide, by decide +kernel⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def billed (d m : ℕ) :=
  6 * 35 * 8192 * Cmp.unit * Sharp.total 632 (d-632-2*734+1) ceiling * 1000000000 ≤
    4 * 1785 * E^4 * m
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem paid35 : ∀ i : Fin 65, billed (2176+i.val) 4005027 := by
  unfold billed
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Wing
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Wing
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {c : Cell} {i j p t : ℕ}
structure Profile (c : Cell) : Prop where
  start : c.Y = 778/64
  width : c.h = 44/64
  upper : c.b ≤ 35
def frac (i : ℕ) := min 44 (i+1)
def rate (j i : ℕ) := (lane (Ext.boxes (734+i)) j * frac i + 43) / 44
def mask (t i : ℕ) := ∑ j ∈ range 105, if pass t j then rate j i else 0
def strip (j : ℕ) := vec R (rate j) 123
def shifted (t : ℕ) := vec 1 (fun j => if pass t j then strip j else 0) 105
def bank := vec 1 (fun j => vec 1 (rate j) 123) 105
set_option maxRecDepth 65536 in
set_option maxHeartbeats 250000000 in
theorem bank_ok : bank ≤ 20000000000 := by decide +kernel
theorem funds (hj : j < 105) : vec 1 (rate j) 123 ≤ 20000000000 :=
  (sum_cap (fun k => vec 1 (rate k) 123) hj).trans bank_ok
theorem shifted_spec (t : ℕ) :
    shifted t = vec R (mask t) 123 ∧ vec 1 (mask t) 123 ≤ 20000000000 := by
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
theorem profile_long (hp : p ∈ c.long) : p.Prime ∧ 734 ≤ bin p := by
  obtain ⟨_,hp,hl,_⟩ := mem_filter.mp hp
  rw [h.start,h.width] at hl
  refine ⟨hp,?_⟩
  have ht : (734:ℝ) < (bin p:ℝ)+1 := by linarith only [hl,(bin_log hp).2]
  exact Nat.le_of_lt_succ (by exact_mod_cast ht)
theorem ramp_le (hp : p.Prime) (hb : bin p = 734 + i) :
    c.G (log p) ≤ (frac i : ℝ)/44 := by
  unfold frac
  rcases le_total 44 (i+1) with h₁|h₁
  · rw [min_eq_left h₁]
    norm_num
    exact (c.G_bounds _).2
  rw [min_eq_right h₁]
  have he := (bin_log hp).2
  rw [hb] at he
  push_cast at he ⊢
  unfold Cell.G
  refine max_le (by positivity) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_))
  rw [h.start,h.width]
  linarith only [he]
set_option maxHeartbeats 1800000 in
theorem band (hi : i < 123) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ cls p = j ∧ bin p = 734+i) :
    (∑ p ∈ s, c.G (log p)/(p:ℝ)) ≤ (rate j i:ℝ)/E := by
  have hb := Ext.boxes_band (i:=734+i) (by omega) (by omega) j s (by
    intro p hp
    obtain ⟨hp,hj,he⟩ := hs p hp
    rw [←he]
    exact ⟨hp,hj,bin_exp hp⟩)
  have hr : lane (Ext.boxes (734+i)) j * frac i ≤ rate j i * 44 := by
    unfold rate
    omega
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  push_cast at hr'
  calc
    _ ≤ ∑ p ∈ s, ((frac i:ℝ)/44) * (1/(p:ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      rw [←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (ramp_le h (hs p hp).1 (hs p hp).2.2) (Nat.cast_nonneg _)
    _ ≤ ((frac i:ℝ)/44) * ((lane (Ext.boxes (734+i)) j:ℝ)/10000000000) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by norm_num [E]; linarith only [hr']
set_option maxHeartbeats 2200000 in
theorem masked_bound (hi : i < 123) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ pass t (cls p) ∧ bin p = 734+i) :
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
end SignedReflection.Reciprocal.Micro.Joint.Wing
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Wing
open Real Finset SpectralChen.Intervals.Rows.Ordered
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
      ∑ i ∈ range 123, mask t i * W w (k-i) := by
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
    (hs : ∀ p ∈ s, p.Prime ∧ 734 ≤ bin p ∧ bin p < 857 ∧ pass t (cls p)) :
    (∑ p ∈ s, c.G (log p)/(p:ℝ) * (W w (k-(bin p-734)):ℝ)) * E ≤
      Cmp.lane (packet w t) k := by
  rw [packet_eq t hz,Nat.cast_sum,←sum_fiberwise_of_maps_to
    (t:=range 123) (g:=fun p => bin p-734)
    (fun p h => mem_range.mpr (by have := hs p h; omega)),sum_mul]
  refine sum_le_sum fun i hi => ?_
  let U := group s 734 i
  have hu' (p : ℕ) (hp : p ∈ U) : p.Prime ∧ pass t (cls p) ∧ bin p = 734+i := by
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
      ∑ i ∈ range 123, rate j i * Cmp.lane (planned w (turn t j)) (k-i) := by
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
      ∑ j ∈ range 105, ∑ i ∈ range 123,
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
    (hs : ∀ r ∈ s, r.Prime ∧ 734 ≤ bin r ∧ bin r < 857) :
    (∑ r ∈ s, c.G (log r)/(r:ℝ) * (Cmp.lane (planned w (turn t (cls r))) (k-(bin r-734)):ℝ)) ≤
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
  have hm : ∀ r ∈ A, bin r-734 ∈ range 123 :=
    fun r hr => mem_range.mpr (by have := hA r hr; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 123) (g:=fun r => bin r-734) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-734=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=734+i := by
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
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 734 ≤ bin p ∧ bin p < 857 ∧ pass t (cls p)) :
    (∑ p ∈ s, c.G (log p)/(p:ℝ) * (W w (k-j-(bin p-734)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned w t) k := by
  have he := planned_spec h.zero t hk hj
  have hv := initial (k:=k-j) hc h.zero s hs
  have hm := hv.trans (Nat.cast_le.mpr he)
  rw [Nat.cast_mul,mul_comm _ (Cmp.unit:ℝ)] at hm
  rw [div_mul_eq_mul_div,le_div_iff₀ E_pos]
  exact hm
end SignedReflection.Reciprocal.Micro.Joint.Wing
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Wing
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {d w v H N q r s : ℕ} {c : Cell}
def chosen (c : Cell) := c.long.filter fun p => bin p < 857
structure Control (c : Cell) (d w v H : ℕ) : Prop where
  support : d ≤ 2240
  ramp : Profile c
  sieve : Sieve w 141 H
  checked : Fine.Verified 35 w v
variable (h : Control c d w v H)
include h
theorem Control.selected (hr : r ∈ chosen c) : r.Prime ∧ 734 ≤ bin r ∧ bin r < 857 := by
  obtain ⟨hr,hb⟩ := mem_filter.mp hr
  exact ⟨(profile_long h.ramp hr).1,(profile_long h.ramp hr).2,hb⟩
set_option maxHeartbeats 5000000 in
theorem Control.pair (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1)
    (hq : q.Prime) (hz : 632 ≤ bin q) (hr : r ∈ chosen c) :
    (∑ s ∈ chosen c, c.G (log s) * (Sharp.kernel 35 (arg N q r s) * test N (q*r*s))) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (planned w (turn (turn N q) (cls r)))
          (d-bin q-2*734-(bin r-734))) := by
  obtain ⟨hr,hy,-⟩ := h.selected hr
  have ht := (turn_spec N q r hq (prime_seven hq (by omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := Seq.Long.fine_shift (u:=1) hh (by norm_num; exact hsl) hq hr
  let k := d-bin q-2*734-(bin r-734)
  let t := turn N (q*r)
  let A := (chosen c).filter (fun s => pass N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ 734 ≤ bin s ∧ bin s < 857 ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.selected hs
    exact ⟨hp,hb,hb',ht s hs'⟩
  have hk : k < 256 := by have := h.support; unfold k; omega
  have hm₁ (e : ℕ) (he : e ≤ 3) :
      (∑ s ∈ A, c.G (log s)/(s:ℝ) * (W w (k-e-(bin s-734)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned w t) k :=
    Sieve.inner h.ramp h.sieve hk he A ha
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : (∑ s ∈ A, c.G (log s)/(s:ℝ) * ((1-θ)*(W w (k-e-(bin s-734)):ℝ) +
      θ*(W w (k-(e+1)-(bin s-734)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned w t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s : ℕ, c.G (log s) * (Sharp.kernel 35 (arg N q r s) * test N (q*r*s)) =
      if pass N (q*r*s) then c.G (log s) * Sharp.kernel 35 (arg N q r s) else 0 := by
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
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-734) by unfold k; omega,
    show k-e-(bin s-734)-1 = k-(e+1)-(bin s-734) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hh (c.G_bounds (log s)).1]
set_option maxHeartbeats 2600000 in
theorem Control.short (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1)
    (hp : q.Prime) (hz : 632 ≤ bin q) :
    (∑ r ∈ chosen c, ∑ s ∈ chosen c,
      c.G (log r) * c.G (log s) * (Sharp.kernel 35 (arg N q r s) * test N (q*r*s))) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-632-2*734-(bin q-632))) := by
  have he : d-632-2*734-(bin q-632) = d-bin q-2*734 := by omega
  have hk : d-bin q-2*734 < 141 := by have := h.support; omega
  have hm := Sieve.outer h.ramp h.sieve (turn_lt N q) hk (chosen c)
    (fun _ hr => h.selected hr)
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
end SignedReflection.Reciprocal.Micro.Joint.Wing
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Wing
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {d w v H N q r s : ℕ} {c : Cell}
set_option maxHeartbeats 1800000 in
lemma vanish (hh : Within N d) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hd : d ≤ bin q + bin r + bin s + 18) : Sharp.kernel 35 (arg N q r s) = 0 := by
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
variable (h : Control c d w v H)
include h
set_option maxHeartbeats 2800000 in
theorem Control.restrict (hh : Within N d) {S : Finset ℕ} (hs : Above S 632) :
    (∑ q ∈ S, ∑ r ∈ c.long, ∑ s ∈ c.long,
      c.G (log r) * c.G (log s) * (Sharp.kernel 35 (arg N q r s) * test N (q*r*s))) =
    ∑ q ∈ S.filter (fun q => bin q < d-2*734), ∑ r ∈ chosen c, ∑ s ∈ chosen c,
      c.G (log r) * c.G (log s) * (Sharp.kernel 35 (arg N q r s) * test N (q*r*s)) := by
  have hd := h.support
  have he (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ c.long) (s : ℕ) (hs' : s ∈ c.long)
      (he' : ¬bin q < d-2*734 ∨ ¬bin r < 857 ∨ ¬bin s < 857) :
      Sharp.kernel 35 (arg N q r s) = 0 := by
    obtain ⟨hp,hq'⟩ := hs q hq
    obtain ⟨hr,hr'⟩ := profile_long h.ramp hr
    obtain ⟨hs,hs''⟩ := profile_long h.ramp hs'
    exact vanish hh hp hr hs (by omega)
  simp only [chosen,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases hq' : bin q < d-2*734
  · rw [ite_eq_left hq']
    refine sum_congr rfl fun r hr => ?_
    by_cases hr' : bin r < 857
    · rw [ite_eq_left hr']
      refine sum_congr rfl fun s hs' => ?_
      by_cases ht : bin s < 857
      · rw [ite_eq_left ht]
      rw [ite_eq_right ht,he q hq r hr s hs' (Or.inr (Or.inr ht)),zero_mul,mul_zero]
    rw [ite_eq_right hr']
    exact sum_eq_zero fun s hs' => by rw [he q hq r hr s hs' (Or.inr (Or.inl hr')),zero_mul,mul_zero]
  rw [ite_eq_right hq']
  exact sum_eq_zero fun r hr => sum_eq_zero fun s hs' => by
    rw [he q hq r hr s hs' (Or.inl hq'),zero_mul,mul_zero]
set_option maxHeartbeats 2500000 in
theorem Control.net (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + 1)
    {S : Finset ℕ} (hs : Above S 632) :
    (∑ q ∈ S, ∑ r ∈ c.long, ∑ s ∈ c.long,
      c.G (log r) * c.G (log s) * (Sharp.kernel 35 (arg N q r s) * test N (q*r*s))) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total 632 (d-632-2*734+1) H := by
  have hhi := h.support
  let T := S.filter (fun q => bin q < d-2*734)
  have hs' : Above T 632 := fun q hq => hs q (mem_filter.mp hq).1
  have ht : ∀ q ∈ T, bin q-632 < d-632-2*734+1-1 := by
    intro q hq
    have := (hs' q hq).2
    have := (mem_filter.mp hq).2
    omega
  have ham := mass_fiber hs' ht 1 (fun i => (atN R H (d-632-2*734-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [h.restrict hh hs]
  refine le_trans (sum_le_sum fun q hq => h.short hh hsl (hs' q hq).1 (hs' q hq).2) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs') (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Wing
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Wing
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)
open ChenLoghat.Blend
variable {c : Cell} {d m N : ℕ} {Z u : ℝ}
lemma missed (P : List ℕ) (N : ℕ) : Seq.loss P N ≤ 1 := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih =>
    rw [Seq.loss]
    refine (mul_le_of_le_one_right (Seq.loss_pos P N).le ?_).trans ih
    unfold Seq.factor
    split
    · rename_i hp
      have ht : 0 < p-1 := by omega
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast (show p-2 ≤ p-1 by omega)
    exact le_rfl
set_option maxHeartbeats 3000000 in
theorem product_lower (N : ℕ) (hz : Z ≤ 53/16) :
    (1785/8192:ℝ) * ((score N:ℝ)/15) ≤ V N (exp Z) := by
  have hh : exp Z < (29:ℕ) := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    have h := log_lower (by norm_num : (0:ℝ)<29) 155
    norm_num at h ⊢
    linarith only [h,hz]
  refine le_trans ?_ (mul_le_of_le_one_left (V_pos N (exp Z)).le (missed [23,19,17,13,11] N))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Eleven.v_subset11 (N:=N) hh {23,19,17,13,11,3,5,7}
    (by simp) (by decide)) (Seq.loss_pos _ N).le)
  rw [Seq.cancel (by decide) (by decide), Seq.cancel (by decide) (by decide),
    Seq.cancel (by decide) (by decide), Seq.cancel (by decide) (by decide),
    Seq.cancel (by decide) (by decide)]
  norm_num [prod_insert,score,Seq.loss,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num
lemma bill_read (hb : billed d m) :
    (35:ℝ)/4*((Cmp.unit:ℝ)/E^4)*Sharp.total 632 (d-632-2*734+1) ceiling ≤
      ((m:ℝ)/1000000000) * ((1785:ℝ)/8192) / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hp
  have he := E_pos
  field_simp
  linarith only [hp]
lemma short_above (N : ℕ) (Z u : ℝ) : Above (wing N Z (632/64) u) 632 := by
  intro q hq
  obtain ⟨hq,hb⟩ := mem_filter.mp hq
  have hp : q.Prime := (mem_filter.mp (mem_filter.mp hq).1).2.1
  refine ⟨hp,?_⟩
  have ht : (632:ℝ) < (bin q:ℝ) + 1 := by linarith only [hb,(bin_log hp).2]
  exact Nat.le_of_lt_succ (by exact_mod_cast ht)
lemma envelope (h : Profile c) (x : ℝ) (hx : 0 ≤ x) :
    ChenLoghat.WindowWide.kernel c.b x ≤ Sharp.kernel 35 x := by
  unfold ChenLoghat.WindowWide.kernel Sharp.kernel
  apply mul_le_mul_of_nonneg_left _ (ChenLoghat.shape_nonneg _)
  exact sub_le_sub_left (div_le_div_of_nonneg_left
    (by unfold Cell.correction; positivity) c.bpos (by norm_num; exact h.upper)) _
set_option maxHeartbeats 4000000 in
theorem pay (h : Control c d fee coeff ceiling)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N+1) (hz : Z ≤ 53/16)
    (hb : billed d m) :
    moment c N (wing N Z (632/64) u) (test N) ≤
      ((m:ℝ)/1000000000) * B .first N (exp Z) := by
  have h₀ := h.net hh hsl (short_above N Z u)
  have h₁ := mul_le_mul_of_nonneg_left (bill_read hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left (product_lower N hz)
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000000)*(N:ℝ)/6)
  rw [moment_eq]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ 35/4)).trans ?_)
  · have hF (x : ℕ) : 0 ≤ test N x := by unfold test; split <;> norm_num
    refine mul_le_mul (div_le_div_of_nonneg_right h.ramp.upper (by norm_num)) ?_ ?_ (by norm_num)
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
end SignedReflection.Reciprocal.Micro.Joint.Wing
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Wing
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def cached (t : ℕ) :=
  vec 1 (fun j => strip j * Cmp.clip 256
    (Multi.remember 105 (planned fee) (turn t j))) 105
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
lemma cached_eq (t : ℕ) : cached t = joint fee t := by
  unfold cached joint jointAtom
  simp only [Multi.remember_eq _ _ _ (turn_lt _ _)]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def covers (t : ℕ) := Cmp.below 141 (cached t * 15) (ceiling * score t)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem sieve35 : Sieve fee 141 ceiling := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,?_⟩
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
end SignedReflection.Reciprocal.Micro.Joint.Wing
end
end
section
noncomputable section
namespace ChenLoghat.Blend
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Micro.Joint.Wing
variable {c : Cell} {N : ℕ} {Z v : ℝ}
theorem high35_target (hn : 28 ≤ N) (Z : ℝ) : Target N (exp Z) (SignedReflection.Reciprocal.Micro.test N) := by
  constructor
  · intro m
    unfold SignedReflection.Reciprocal.Micro.test
    split <;> norm_num
  intro t ht hlt
  obtain ⟨ht,hp,_⟩ := mem_rows.mp ht
  have h7 : 7 < t := by omega
  have h : ∀ p : ℕ, p.Prime → p ≤ 7 → N  %  p ≠ (N-t)  %  p := by
    intro p hpr hl he
    have hd := (Nat.modEq_iff_dvd' (Nat.sub_le N t)).mp (show N-t ≡ N [MOD p] from he.symm)
    rw [Nat.sub_sub_self ht.le] at hd
    have := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hd
    omega
  simp [SignedReflection.Reciprocal.Micro.test,SignedReflection.Reciprocal.Micro.pass,h 3 (by decide) (by decide),h 5 (by decide) (by decide),
    h 7 (by decide) (by decide)]
set_option maxHeartbeats 2000000 in
theorem high35_cell {d m : ℕ} (hn : 28 ≤ N) (hlo : 64*log N ≤ d)
    (hhi : (d:ℝ) ≤ 64*log N+1) (hd : d ≤ 2240) (hz : Z ≤ 53/16)
    (hy : c.Y = 778/64) (ht : c.h = 44/64) (hb : c.b ≤ 35)
    (hm : billed d m) :
    moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
      ((m:ℝ)/1000000000) * B .first N (exp Z) := by
  exact pay ⟨hd,⟨hy,ht,hb⟩,sieve35,verified35⟩ ⟨by linarith,hlo,by omega⟩ hhi hz hm
set_option maxHeartbeats 2000000 in
theorem high35 (hn : 28 ≤ N) (hl : 34 ≤ log N)
    (hu : log N ≤ 35) (hz : Z ≤ 53/16) (hy : c.Y = 778/64) (ht : c.h = 44/64)
    (hb : c.b ≤ 35) : moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
       0.004005027 * B .first N (exp Z) := by
  let d := ⌈64*log N⌉₊
  have hlo : 64*log N ≤ d := Nat.le_ceil _
  have hhi : (d:ℝ) ≤ 64*log N+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hd : d ≤ 2240 := Nat.ceil_le.mpr (by norm_num; linarith only [hu])
  have ht' : 2176 ≤ d := by exact_mod_cast (show (2176:ℝ) ≤ d by linarith only [hl,hlo])
  have hm := paid35 ⟨d-2176,by omega⟩
  dsimp only at hm
  rw [Nat.add_sub_of_le ht'] at hm
  have he := high35_cell (v:=v) hn hlo hhi hd hz hy ht hb hm
  norm_num at he ⊢
  exact he
set_option maxHeartbeats 2100000 in
theorem high35_chunk {k m : ℕ} (hk : k ≤ 2240)
    (hp : ∀ i : Fin 65, 2176+i.val ≤ k → billed (2176+i.val) m)
    (hn : 28 ≤ N) (hl : 34 ≤ log N) (hu : log N ≤ (k:ℝ)/64)
    (hz : Z ≤ 53/16) (hy : c.Y = 778/64) (ht : c.h = 44/64) (hb : c.b ≤ 35) :
    moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
      ((m:ℝ)/1000000000) * B .first N (exp Z) := by
  let d := ⌈64*log N⌉₊
  have hlo : 64*log N ≤ d := Nat.le_ceil _
  have hhi : (d:ℝ) ≤ 64*log N+1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hd : d ≤ k := Nat.ceil_le.mpr (by linarith only [hu])
  have ht' : 2176 ≤ d := by exact_mod_cast (show (2176:ℝ) ≤ d by linarith only [hl,hlo])
  have hm := hp ⟨d-2176,by omega⟩
  dsimp only at hm
  rw [Nat.add_sub_of_le ht'] at hm
  exact high35_cell hn hlo hhi (hd.trans hk) hz hy ht hb (hm hd)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
theorem high35_2228 (hn : 28 ≤ N) (hl : 34 ≤ log N)
    (hu : log N ≤ 2228/64) (hz : Z ≤ 53/16) (hy : c.Y = 778/64) (ht : c.h = 44/64)
    (hb : c.b ≤ 35) : moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
       0.002748605 * B .first N (exp Z) := by
  have hu' : log N ≤ (((2228:ℕ):ℝ))/64 := by push_cast; exact hu
  have he := high35_chunk (v:=v) (m:=2748605) (k:=2228) (by decide)
    (by unfold billed; decide +kernel) hn hl hu' hz hy ht hb
  norm_num at he ⊢
  exact he
set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
theorem high35_2232 (hn : 28 ≤ N) (hl : 34 ≤ log N)
    (hu : log N ≤ 2232/64) (hz : Z ≤ 53/16) (hy : c.Y = 778/64) (ht : c.h = 44/64)
    (hb : c.b ≤ 35) : moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
       0.003138657 * B .first N (exp Z) := by
  have hu' : log N ≤ (((2232:ℕ):ℝ))/64 := by push_cast; exact hu
  have he := high35_chunk (v:=v) (m:=3138657) (k:=2232) (by decide)
    (by unfold billed; decide +kernel) hn hl hu' hz hy ht hb
  norm_num at he ⊢
  exact he
set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
theorem high35_2236 (hn : 28 ≤ N) (hl : 34 ≤ log N)
    (hu : log N ≤ 2236/64) (hz : Z ≤ 53/16) (hy : c.Y = 778/64) (ht : c.h = 44/64)
    (hb : c.b ≤ 35) : moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
       0.003557558 * B .first N (exp Z) := by
  have hu' : log N ≤ (((2236:ℕ):ℝ))/64 := by push_cast; exact hu
  have he := high35_chunk (v:=v) (m:=3557558) (k:=2236) (by decide)
    (by unfold billed; decide +kernel) hn hl hu' hz hy ht hb
  norm_num at he ⊢
  exact he
set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
theorem high35_2240 (hn : 28 ≤ N) (hl : 34 ≤ log N)
    (hu : log N ≤ 2240/64) (hz : Z ≤ 53/16) (hy : c.Y = 778/64) (ht : c.h = 44/64)
    (hb : c.b ≤ 35) : moment c N (wing N Z (632/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
       0.004005027 * B .first N (exp Z) := by
  have hu' : log N ≤ (((2240:ℕ):ℝ))/64 := by push_cast; exact hu
  have he := high35_chunk (v:=v) (m:=4005027) (k:=2240) (by decide)
    (by unfold billed; decide +kernel) hn hl hu' hz hy ht hb
  norm_num at he ⊢
  exact he
end ChenLoghat.Blend
end
end
