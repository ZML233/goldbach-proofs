import Conjectures.Goldbach.ZwsAllSpectral.Common01
import Conjectures.Goldbach.ZwsAll.Batch07

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatWideLadder -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
set_option maxHeartbeats 1200000 in
theorem unused_plain (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8)) :
    Uniform N 1 1 z 0.074 := by
  refine ⟨by norm_num,?_⟩
  intro d inst _ he
  have h₀ : Deletion N z 1 :=
    fun χ => ChenLoghat.star_delete_wide hL hz (by rw [Nat.cast_one,log_one]; linarith) χ
  have hw : theta N 1 1 z = ChenLoghat.starWeight N (starPrimes N z 1) := by
    ext n; simp [theta]
  rw [hw,one_mul,Nat.totient_one,Nat.cast_one,div_one]
  exact bound_plain primitive ChenTent.lines.complete hL he h₀
set_option maxHeartbeats 1200000 in
theorem unused_marked (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8))
    (hp : q.Prime) (hq : 11 ≤ q) (ha : log q ≤ log N/2)
    (he : m=q ∨ m=q^2) (hu : N.Coprime m) : Uniform N m q z (-0.37) := by
  have hm : 11 ≤ m := by rcases he with rfl|rfl <;> nlinarith
  have : NeZero m := ⟨by omega⟩
  have h₀ : Deletion N z q := fun χ => ChenLoghat.star_delete_wide hL hz ha χ
  have h₁ : 1 ≤ log m := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith only [exp_one_lt_d9,show (11:ℝ) ≤ m by exact_mod_cast hm]
  refine ⟨by linarith,?_⟩
  intro d inst hc hd
  have he' : ∀ p, p.Prime → p ∣ m*d → p ∈ starPrimes N z q := by
    intro p hpr hv
    rcases hpr.dvd_mul.mp hv with h|h
    · have h' : p ∣ q := by
        rcases he with e|e <;> rw [e] at h
        · exact h
        · exact hpr.dvd_of_dvd_pow h
      have hh := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h'
      exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr hh,hpr⟩)
    · exact hd p hpr h
  rw [← sub_eq_add_neg]
  exact bound_marked primitive ChenTent.lines.complete hL he' h₀ hm hc hu
set_option maxHeartbeats 1200000 in
structure Frame (z : ℝ) (P : List ℕ) : Prop where
  small : z ≤ 53
  nodup : P.Nodup
  exact_mask : ∀ p, p ∈ P ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z
variable {P : List ℕ}
set_option maxHeartbeats 1200000 in
lemma Frame.full (h : Frame z P) (N : ℕ) : prob N P = V N z := by
  have h₀ := Finite.Micro.reference_value (N:=N) (q:=1) h.nodup h.exact_mask
  simpa [Finite.Micro.primeReference,prob] using h₀
set_option maxHeartbeats 1200000 in
lemma Frame.minimal (h : Frame z P) (N : ℕ) : v P ≤ V N z := by
  rw [← h.full]
  exact (prob_range (N:=N) h.nodup (fun p hp => ((h.exact_mask p).mp hp).2.1)).1
set_option maxHeartbeats 1200000 in
lemma Frame.positive (h : Frame z P) : 0 < v P :=
  (prob_range (N:=1) h.nodup (fun p hp => ((h.exact_mask p).mp hp).2.1)).2.2
set_option maxHeartbeats 1200000 in
theorem init_segment (N : ℕ) (hd : P.Nodup) (hp : ∀ p ∈ P, 3 ≤ p)
    (h : P = J ++ I) : prob N I * v P ≤ prob N P * v I := by
  subst P
  induction J with
  | nil => simp
  | cons a J ih =>
    rw [List.cons_append] at hd hp ⊢
    have hA := hp a List.mem_cons_self
    have hI := ih (List.nodup_cons.mp hd).2 (fun _ h => hp _ (List.mem_cons_of_mem _ h))
    have h₁ : 0 ≤ 1 - g a := sub_nonneg.mpr (g_pos hA).2.le
    rw [v,prob_cons hd]
    split
    · have hP := prob_range (N:=N) (List.nodup_cons.mp hd).2
        (fun _ h => hp _ (List.mem_cons_of_mem _ h))
      have hi : I.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hd).2).2.1
      have hQ := prob_range (N:=N) hi
        (fun _ h => hp _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      linarith only [mul_le_mul_of_nonneg_left hI h₁,
        mul_nonneg (g_pos hA).1.le (mul_nonneg (hP.2.2.le.trans hP.1) hQ.2.2.le)]
    · linarith only [mul_le_mul_of_nonneg_left hI h₁]
end Wide
end ChenLoghat
end
end

/- LoghatWideObserve -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
set_option maxHeartbeats 1200000 in
theorem prime_upper (hqm : q ∣ m) (F : Frame z P) (hi : I ⊆ P) :
    hS N z m ≤ tower N m q z I := by
  unfold hS tower
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show rows .first N z ⊆ range N from filter_subset _ _)
    (fun _ hn _ => (seen (mem_range.mp hn)).1))
  apply sum_le_sum
  intro n ht
  obtain ⟨hn,hp,hc,hs,_,hr⟩ := mem_rows.mp ht
  split
  · rename_i hm
    have hmask : ∀ p ∈ I, p ∣ N ∨ ¬ p ∣ N-n := by
      intro p hh
      obtain ⟨hpr,_,hz⟩ := (F.exact_mask p).mp (hi hh)
      exact Or.inr fun h => (hr p (hpr.mem_primeFactors h (by omega))).not_ge hz
    have hd : ¬ n ∣ N := fun h => hp.not_dvd_one (by
      rw [←hc.gcd_eq_one];exact Nat.dvd_gcd (dvd_refl _) h)
    have hx : n.minFac ∉ starPrimes N z q := by
      rw [hp.minFac_eq,mem_starPrimes (by omega : 0 < N)]
      rintro ⟨_,ha|ha|ha⟩
      · have h : (53:ℝ) < n := by exact_mod_cast hs rfl
        linarith only [ha,F.small,h]
      · exact hd ha
      · apply hd
        exact (Nat.dvd_sub_iff_left hn.le (dvd_refl _)).mp ((dvd_of_eq ha).trans (hqm.trans hm))
    rw [masked,mask_value _ hn,ite_eq_left hmask,mul_one,theta,ite_eq_left hm,
      ChenLoghat.starWeight,ite_eq_right hx,raw,ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact le_rfl
  · exact (seen hn).1
set_option maxHeartbeats 1200000 in
theorem keep_prime (F : Frame z P) (he : Even N) (hn : 216 ≤ N)
    (ht : n < N) (hp : n.Prime) (hc : n.Coprime N)
    (ha : masked N P (theta N 1 1 z) n ≠ 0) :
    n ∈ rows .first N z := by
  rw [masked, mask_value _ ht] at ha
  have hx : theta N 1 1 z n ≠ 0 := left_ne_zero_of_mul ha
  have hw : raw N n ≠ 0 := by
    intro hz; simp [theta,ChenLoghat.starWeight,hz] at hx
  have hh : ChenLoghat.weight N n ≠ 0 := by
    rw [raw,ArithmeticFunction.vonMangoldt_apply_prime hp] at hw
    exact hw
  have hs := weight_support hh
  have hmask : ∀ p ∈ P, p ∣ N ∨ ¬ p ∣ N-n := by
    by_contra hm; rw [ite_eq_right hm,mul_zero] at ha; exact ha rfl
  refine mem_rows.mpr ⟨ht,hp,hc,fun _ => by omega,fun _ => by omega,?_⟩
  intro p h
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
  have hnd : ¬p ∣ N := by
    intro hn'
    have hd' := (Nat.dvd_sub_iff_right ht.le hn').mp hd
    exact hpr.not_dvd_one (by rw [←hc.gcd_eq_one]; exact Nat.dvd_gcd hd' hn')
  have h3 : 3 ≤ p := by
    have h2 : p ≠ 2 := by rintro rfl; exact hnd (even_iff_two_dvd.mp he)
    have := hpr.two_le
    omega
  exact lt_of_not_ge fun hz => ((hmask p ((F.exact_mask p).mpr ⟨hpr,h3,hz⟩)).resolve_left hnd) hd
set_option maxHeartbeats 1200000 in
theorem prime_lower (F : Frame z P) (he : Even N) (hn : 216 ≤ N) (hL : 21 ≤ log N) :
    tower N 1 1 z P - √N ≤ hS N z 1 := by
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (add_le_add le_rfl (raw_prime_unit hL))
  unfold tower hS
  rw [show rows .first N z = (range N).filter (· ∈ rows .first N z) from
      (filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))).symm,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro n hn'
  have ht := mem_range.mp hn'
  have hw := seen (N:=N) (I:=P) (m:=1) (q:=1) (z:=z) ht
  by_cases hr : n ∈ rows .first N z
  · have hh := mem_rows.mp hr
    rw [ite_eq_left hr,ite_eq_left (one_dvd _),ite_eq_left (And.intro hh.2.1 hh.2.2.1)]
    linarith only [hw.2]
  rw [ite_eq_right hr,zero_add]
  split
  · rename_i hp
    have h0 := not_not.mp (mt (keep_prime F he hn ht hp.1 hp.2) hr)
    rw [h0,raw,ArithmeticFunction.vonMangoldt_apply_prime hp.1,ChenLoghat.weight,sub_self]
  · simpa using hw.2
end Wide
end ChenLoghat
end
end

/- LoghatGross -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
lemma start_size (hl : 21 ≤ log N) : 216 ≤ N := by
  have hn : 0 < N := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hl
  have h := Finite.log_bound (a:=6) (b:=1) (x:=216) (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_one,div_one,Nat.cast_ofNat] at h
  have he : log 216 < log N := by linarith
  exact_mod_cast (log_lt_log_iff (by norm_num : (0:ℝ)<216) (by positivity)).mp he |>.le
set_option maxHeartbeats 1200000 in
theorem gross_lower (he : Even N) (hl : 21 ≤ log N) :
    B .first N Z₀ * (1 - rho N * 13) ≤ hS N Z₀ 1 := by
  have hn := start_size hl
  have hp := prime_lower he hn hl
  have ht := (abs_le.mp (tower_bound (unused_plain hl (le_refl Z₀)) (by decide)
    (mask_ok 2).1 (mask_ok 2).2 (Nat.coprime_one_left _))).1
  rw [prob_full,v_full] at ht
  have hlog := Finite.log_bound (a:=47) (b:=10) (x:=105)
    (by decide) (by decide) (by decide +kernel)
  norm_num [maskList] at ht hp
  norm_num only [Nat.cast_ofNat] at hlog
  rw [mul_sub,mul_one,←mul_assoc,gross (by omega),B]
  linarith only [hp,ht,mul_le_mul_of_nonneg_left (density N) (sqrt_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left hlog (sqrt_nonneg (N:ℝ)),sqrt_nonneg (N:ℝ)]
end ChenLoghat
end
end

/- LoghatWideCost -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
set_option maxHeartbeats 1200000 in
lemma gross_eq (hn : 0 < N) (z : ℝ) : B .first N z * rho N = √N * V N z := by
  have hn' : (0:ℝ) < N := by positivity
  rw [B,rho]
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring
set_option maxHeartbeats 1200000 in
def ratio (P I : List ℕ) := v I / v P
set_option maxHeartbeats 1200000 in
def start (P I : List ℕ) (m : ℕ) := ratio P I / (m.totient:ℝ)
set_option maxHeartbeats 1200000 in
def rate (P I : List ℕ) (m : ℕ) := ratio P I * (2:ℝ)^I.length *
  (0.4583*(log m + log I.prod/2) - 0.37)
set_option maxHeartbeats 1200000 in
theorem factor_pos (hm : 11 ≤ m) (I : List ℕ) :
    0 ≤ 0.4583*(log m + log I.prod/2) - 0.37 := by
  have h : 1 ≤ log m := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith only [exp_one_lt_d9,show (11:ℝ) ≤ m by exact_mod_cast hm]
  linarith only [h,log_natCast_nonneg I.prod]
set_option maxHeartbeats 1200000 in
theorem marked (F : Frame z P) (hi : P = J ++ I)
    (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8))
    (hp : q.Prime) (hq : 11 ≤ q) (hzq : z < q) (ha : log q ≤ log N/2)
    (he : m=q ∨ m=q^2) :
    hS N z m ≤ B .first N z * (start P I m + rho N * rate P I m) := by
  have hm : 11 ≤ m := by rcases he with rfl|rfl <;> nlinarith
  have hn := start_size hL
  have hn' : 0 < N := by omega
  have hs : I ⊆ P := by rw [hi]; exact List.subset_append_right _ _
  have hd : I.Nodup := by
    have := F.nodup; rw [hi] at this; exact (List.nodup_append.mp this).2.1
  have hi' : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z :=
    fun p h => (F.exact_mask p).mp (hs h)
  have hv := F.positive
  have hv' := (prob_range (N:=N) hd (fun p h => (hi' p h).2.1)).2.2
  have hrate : 0 ≤ rate P I m :=
    mul_nonneg (by unfold ratio; positivity) (factor_pos hm _)
  by_cases hu : N.Coprime m
  · have hcp : q.Coprime I.prod := by
      apply list_coprime
      intro p hh
      obtain ⟨hpr,_,hb⟩ := hi' p hh
      exact hp.coprime_iff_not_dvd.mpr (fun h => (hb.trans_lt hzq).not_ge
        (Nat.cast_le.mpr (Nat.le_of_dvd hpr.pos h)))
    have hc : m.Coprime I.prod := by
      rcases he with e|e <;> rw [e]
      · exact hcp
      · exact hcp.pow_left 2
    have hdiv : q ∣ m := by rcases he with e|e <;> simp [e]
    have h₀ := unused_marked hL hz hp hq ha he hu
    have h₁ := (abs_le.mp (tower_bound h₀ (by omega) hd hi' hc)).2
    have h₄ := init_segment N F.nodup (fun p h => ((F.exact_mask p).mp h).2.1) hi
    rw [F.full] at h₄
    have ht : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    apply (prime_upper hdiv F hs).trans
    rw [mul_add,←mul_assoc _ (rho N),gross_eq hn']
    have hcost := sub_le_iff_le_add'.mp h₁
    apply hcost.trans
    apply add_le_add
    · rw [B,start,ratio]
      field_simp
      linarith only [h₄]
    · apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (F.minimal N) (sqrt_nonneg _)) hrate)
      unfold rate ratio
      exact le_of_eq (by field_simp; ring)
  · rw [hS_inactive hu]
    apply mul_nonneg (B_pos (by omega) _ _).le
    exact add_nonneg (by unfold start ratio; positivity)
      (mul_nonneg (by unfold rho; positivity) hrate)
set_option maxHeartbeats 1200000 in
theorem main_term (F : Frame z P) (he : Even N) (hl : 21 ≤ log N)
    (hz : z ≤ exp (log N/8)) {c : ℝ} (hc : 0 ≤ c)
    (hb : 2^P.length*v P*(0.074+0.4583*log P.prod/2) + 1 ≤ c*v P) :
    B .first N z * (1 - rho N * c) ≤ hS N z 1 := by
  have hn := start_size hl
  have hp := prime_lower F he hn hl
  have ht := (abs_le.mp (tower_bound (unused_plain hl hz) (by decide) F.nodup
    (fun p => (F.exact_mask p).mp) (Nat.coprime_one_left _))).1
  rw [F.full] at ht
  norm_num only [Nat.totient_one,Nat.cast_one,div_one,log_one,mul_zero,zero_add] at ht
  rw [mul_sub,mul_one,←mul_assoc,gross_eq (by omega),B]
  linarith only [hp,ht,mul_le_mul_of_nonneg_left (F.minimal N)
    (mul_nonneg (sqrt_nonneg (N:ℝ)) hc),mul_le_mul_of_nonneg_left hb (sqrt_nonneg (N:ℝ))]
end Wide
end ChenLoghat
end
end

/- BonfPoly -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
namespace Mixed
variable {R K : List ℕ} {k : ℕ}
set_option maxHeartbeats 1200000 in
def poly : ℕ → List ℝ → ℝ
  | _, [] => 1
  | 0, _ :: _ => 1
  | j+1, x :: L => poly (j+1) L - x * poly j L
set_option maxHeartbeats 1200000 in
def disc : ℕ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | 0, _ :: _ => 0
  | j+1, x :: L => disc (j+1) L - x.1 * disc j L + x.2 * poly j (L.map Prod.fst)
set_option maxHeartbeats 1200000 in
set_option maxHeartbeats 1200000 in
@[simp] lemma poly_zero (L : List ℝ) : poly 0 L = 1 := by cases L <;> rfl
set_option maxHeartbeats 1200000 in
@[simp] lemma disc_zero (L : List (ℝ × ℝ)) : disc 0 L = 0 := by cases L <;> rfl
lemma poly_move (j : ℕ) (x : ℝ) (L Z : List ℝ) :
    poly j (L ++ x::Z) = poly j (x::(L ++ Z)) := by
  induction L generalizing j with
  | nil => rfl
  | cons y L ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.cons_append, poly, ih, ih, List.cons_append]
      cases j <;> simp only [poly,poly_zero] <;> ring
set_option maxHeartbeats 1200000 in
lemma disc_move (j : ℕ) (x : ℝ × ℝ) (L Z : List (ℝ × ℝ)) :
    disc j (L ++ x::Z) = disc j (x::(L ++ Z)) := by
  induction L generalizing j with
  | nil => rfl
  | cons y L ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.cons_append, disc, ih, ih, List.cons_append,
        List.map_append, List.map_cons, poly_move, ← List.map_append]
      cases j <;> simp only [disc,disc_zero,List.map_cons,poly,poly_zero] <;> ring
set_option maxHeartbeats 1200000 in
lemma poly_bounds (j : ℕ) (L : List ℝ) (h : ∀ x ∈ L, 0 ≤ x) (hs : L.sum ≤ 1) :
    1 - L.sum ≤ poly j L ∧ poly j L ≤ 1 := by
  induction L generalizing j with
  | nil => simp [poly]
  | cons x L ih =>
    have hx := h x (by simp)
    have hl : ∀ y ∈ L, 0 ≤ y := fun y hy => h y (by simp [hy])
    have hls : 0 ≤ L.sum := List.sum_nonneg hl
    rw [List.sum_cons] at hs ⊢
    have ha := fun i => ih i hl (by linarith)
    cases j with
    | zero => rw [poly_zero]; constructor <;> linarith
    | succ j =>
      rw [poly]
      have hu := mul_le_mul_of_nonneg_left (ha j).2 hx
      have hn := mul_nonneg hx (show 0 ≤ poly j L by linarith [(ha j).1])
      constructor <;> linarith [(ha (j+1)).1,(ha (j+1)).2]
set_option maxHeartbeats 1200000 in
lemma poly_sandwich (L : List ℝ) (h : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1) :
    let t := (L.map (fun y => 1-y)).prod
    0 ≤ t ∧ t ≤ poly 0 L ∧ poly 1 L ≤ t ∧ t ≤ poly 2 L ∧ poly 3 L ≤ t := by
  induction L with
  | nil => norm_num [poly]
  | cons x L ih =>
    obtain ⟨hx,hx'⟩ := h x (by simp)
    obtain ⟨ht,h0,h1,h2,h3⟩ := ih (fun y hy => h y (by simp [hy]))
    have h0' := mul_le_mul_of_nonneg_left h0 hx
    have h1' := mul_le_mul_of_nonneg_left h1 hx
    have h2' := mul_le_mul_of_nonneg_left h2 hx
    simp only [List.map_cons, List.prod_cons, poly_zero, poly] at *
    refine ⟨mul_nonneg (sub_nonneg.mpr hx') ht, ?_, ?_, ?_, ?_⟩
    · linarith [mul_nonneg hx ht]
    · linarith
    · linarith
    · linarith
set_option maxHeartbeats 1200000 in
def main (k : ℕ) (J : List ℕ) := poly k (J.map g)
set_option maxHeartbeats 1200000 in
def alpha (k : ℕ) (J : List ℕ) := poly k (J.map fun p => 2*g p-1)
set_option maxHeartbeats 1200000 in
def beta (k : ℕ) (J : List ℕ) :=
  disc k (J.map fun p => (2*g p-1,(1-g p)*log p))
set_option maxHeartbeats 1200000 in
def rate (I J : List ℕ) (k m : ℕ) (c : ℝ) :=
  (2:ℝ)^I.length * (alpha k J * (0.4583*(log m + log I.prod/2)+c) + 0.4583*beta k J)
end Mixed
end Wide
end ChenLoghat
end
end

/- BonfBand -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
namespace Mixed
variable {R K : List ℕ} {k : ℕ}
open DirichletCharacter
local instance band_roots (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m := complex_roots m
variable {w w' : ℕ → ℝ} {M ε ε' a b : ℝ}
set_option maxHeartbeats 1200000 in
def trim (N n p : ℕ) : ℝ := if p ∣ N then g p else if p ∣ N-n then 1 else 0
set_option maxHeartbeats 1200000 in
lemma center [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    (hw : Support N (p*d) w) (hc : p.Coprime d) (hp : p.Prime) :
    Band N d (fun n => (g p - trim N n p) * w n) 0 ((1-g p)*ε) := by
  intro χ
  have hf : 1 ≤ (p.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hp.pos)
  have hg : g p = 1/(p.totient:ℝ) := by
    rw [g,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have hfn : (p.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  simp only [Complex.ofReal_zero,ite_self,sub_zero]
  by_cases hd : p ∣ N
  · have he : 0 ≤ ε := (norm_nonneg _).trans (h 1)
    have h₁ : 0 ≤ 1-g p := by
      rw [hg,sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < p.totient)]
      linarith
    simpa [transform,trim,hd] using mul_nonneg h₁ he
  have hn := (hp.coprime_iff_not_dvd.mpr hd).symm
  have ht : transform N (fun n => (g p - trim N n p) * w n) χ =
      transform N (off N p w) χ - (1-(g p:ℂ)) * transform N w χ := by
    unfold transform
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hr : p ∣ N-n <;> simp [trim,hd,off,hr] <;> ring
  rw [ht,hg]
  have hm := modes hw hn χ
  have hu := h.nonprincipal hc χ
  have hx : (p.totient:ℂ) * (transform N (off N p w) χ -
      (1-((1/(p.totient:ℝ):ℝ):ℂ)) * transform N w χ) = -other N w p χ := by
    push_cast
    field_simp
    linear_combination hm
  have ht' : 0 < (p.totient:ℝ) := by linarith
  apply le_of_mul_le_mul_left _ ht'
  rw [← mul_assoc (p.totient:ℝ) _ ε,show (p.totient:ℝ)*(1-1/(p.totient:ℝ)) = (p.totient:ℝ)-1 by field_simp]
  have ht₀ := congrArg (fun z => ‖z‖) hx
  rw [norm_mul, Complex.norm_natCast, norm_neg] at ht₀
  exact ht₀.le.trans hu
set_option maxHeartbeats 1200000 in
lemma addzero (h : Band N d w M ε) (h' : Band N d w' 0 ε') :
    Band N d (fun n => w n + w' n) M (ε+ε') := by
  intro χ
  have he := h' χ
  simp only [Complex.ofReal_zero,ite_self,sub_zero] at he
  simp only [transform,Complex.ofReal_add,add_mul,sum_add_distrib] at *
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (h χ) he)
set_option maxHeartbeats 1200000 in
lemma scale (h : Band N d w M ε) (ha : 0 ≤ a) :
    Band N d (fun n => w n*a) (M*a) (a*ε) := by
  intro χ
  have ht : transform N (fun n => w n*a) χ = (a:ℂ)*transform N w χ := by
    unfold transform
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Complex.ofReal_mul]
    ring
  have hm : (if χ = 1 then ((M*a:ℝ):ℂ) else 0) =
      (a:ℂ)*(if χ = 1 then (M:ℂ) else 0) := by
    by_cases hχ : χ = 1 <;> simp [hχ,mul_comm]
  rw [ht,hm,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (h χ) ha
end Mixed
end Wide
end ChenLoghat
end
end

/- BonfShift -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
namespace Mixed
variable {R K : List ℕ} {k : ℕ}
set_option maxHeartbeats 1200000 in
def smooth (k : ℕ) (J R : List ℕ) (x : ℕ → ℝ) : ℝ := poly k (J.map x ++ R.map g)
set_option maxHeartbeats 1200000 in
def A (k : ℕ) (J R : List ℕ) := smooth k J R (fun p => 2*g p-1)
set_option maxHeartbeats 1200000 in
def D (k : ℕ) (J R : List ℕ) :=
  disc k ((J.map fun p => (2*g p-1,(1-g p)*log p)) ++ (R.map fun p => (g p,0)))
set_option maxHeartbeats 1200000 in
lemma smooth_step (k : ℕ) (J R : List ℕ) (x : ℕ → ℝ) (p : ℕ) :
    smooth (k+1) (p::J) R x =
      smooth (k+1) J (p::R) x + (g p-x p) * smooth k J R x := by
  unfold smooth
  rw [List.map_cons,List.cons_append,poly,List.map_cons,poly_move,poly]
  ring
set_option maxHeartbeats 1200000 in
lemma A_step (k : ℕ) (J R : List ℕ) (p : ℕ) :
    A (k+1) (p::J) R = A (k+1) J (p::R) + (1-g p)*A k J R := by
  rw [A, smooth_step, A, A]
  ring
set_option maxHeartbeats 1200000 in
lemma D_step (k : ℕ) (J R : List ℕ) (p : ℕ) :
    D (k+1) (p::J) R = D (k+1) J (p::R) + (1-g p)*(D k J R + log p*A k J R) := by
  unfold D A smooth
  rw [List.map_cons,List.cons_append,disc,List.map_cons,disc_move,disc]
  simp only [List.map_append,List.map_map,Function.comp_def]
  ring
set_option maxHeartbeats 1200000 in
lemma D_nil (k : ℕ) (R : List ℕ) : D k [] R = 0 := by
  induction R generalizing k with
  | nil => simp [D,disc]
  | cons p R ih =>
    unfold D at *
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.map_nil,List.nil_append,List.map_cons,disc] at *
      rw [ih,ih]
      ring
set_option maxHeartbeats 1200000 in
lemma main_nonneg (k : ℕ) (hR : ∀ p ∈ R, 3 ≤ p) (hs : (R.map g).sum ≤ 1) :
    0 ≤ main k R := by
  apply (sub_nonneg.mpr hs).trans
  apply (poly_bounds k (R.map g) _ hs).1
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact (g_pos (hR p hp)).1.le
set_option maxHeartbeats 1200000 in
lemma alpha_step (k : ℕ) (J : List ℕ) (p : ℕ) :
    alpha (k+1) (p::J) = alpha (k+1) J + (1-2*g p)*alpha k J := by
  unfold alpha
  rw [List.map_cons,poly]
  ring
set_option maxHeartbeats 1200000 in
lemma beta_step (k : ℕ) (J : List ℕ) (p : ℕ) :
    beta (k+1) (p::J) = beta (k+1) J + (1-2*g p)*beta k J + (1-g p)*log p*alpha k J := by
  unfold beta alpha
  rw [List.map_cons,disc]
  simp only [List.map_map,Function.comp_def]
  ring
end Mixed
end Wide
end ChenLoghat
end
end

/- BonfPass -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
namespace Mixed
variable {R K : List ℕ} {k : ℕ}
variable {w : ℕ → ℝ} {M a b : ℝ}
set_option maxHeartbeats 1200000 in
structure Source (N : ℕ) (w : ℕ → ℝ) (J : List ℕ) (d : ℕ) (M a b : ℝ) : Prop where
  supp : Support N (J.prod*d) w
  estimate : ∀ e : ℕ, e ∣ J.prod → Band N (e*d) w M (a + b*log e)
set_option maxHeartbeats 1200000 in
lemma Source.base (h : Source N w J d M a b) : Band N d w M a := by
  simpa using h.estimate 1 (one_dvd _)
set_option maxHeartbeats 1200000 in
lemma Source.tail (h : Source N w (p::J) d M a b) : Source N w J d M a b := by
  constructor
  · have hs := h.supp
    rw [List.prod_cons,mul_assoc] at hs
    exact hs.drop
  · intro e he
    exact h.estimate e (by rw [List.prod_cons]; exact dvd_mul_of_dvd_right he p)
set_option maxHeartbeats 1200000 in
lemma Source.raise (h : Source N w (p::J) d M a b) (hp : 0 < p) (hj : 0 < J.prod) :
    Source N w J (p*d) M (a+b*log p) b := by
  constructor
  · have hs := h.supp
    rw [List.prod_cons,mul_comm p,mul_assoc] at hs
    exact hs
  · intro e he
    have hpos := Nat.pos_of_dvd_of_pos he hj
    have hu := h.estimate (e*p) (by
      rw [List.prod_cons,mul_comm p]; exact Nat.mul_dvd_mul_right he p)
    rw [mul_assoc,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hu
    exact hu.widen (le_of_eq (by ring))
set_option maxHeartbeats 1200000 in
def W (N : ℕ) (w : ℕ → ℝ) (k : ℕ) (J R : List ℕ) :=
  fun n => w n * smooth k J R (trim N n)
set_option maxHeartbeats 1200000 in
lemma pass [NeZero d] (h : Source N w J d M a b) (hd : J.Nodup)
    (hc : ∀ p ∈ J, p.Prime ∧ 3 ≤ p ∧ p.Coprime d) (hR : ∀ p ∈ R, 3 ≤ p)
    (hs : (J.map g).sum + (R.map g).sum ≤ 1) (k : ℕ) :
    Band N d (W N w k J R) (M * smooth k J R g) (A k J R*a + D k J R*b) := by
  induction J generalizing k d a R with
  | nil =>
    have he := scale h.base (main_nonneg k hR (by simpa using hs))
    rw [D_nil,zero_mul,add_zero]
    unfold W
    simpa [A,smooth,main] using he
  | cons p J ih =>
    cases k with
    | zero => unfold W; simpa [A,smooth,D] using h.base
    | succ k =>
      obtain ⟨hp,hop,hcp⟩ := hc p (by simp)
      have hi : ∀ t ∈ J, t.Prime ∧ 3 ≤ t ∧ t.Coprime d :=
        fun t ht => hc t (List.mem_cons_of_mem _ ht)
      obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
      have ht := ih h.tail hnd hi (R:=p::R)
        (by simpa using And.intro hop hR)
        (by simp only [List.map_cons,List.sum_cons] at *; linarith only [hs]) (k+1)
      have : NeZero p := ⟨hp.ne_zero⟩
      have hu : ∀ t ∈ J, t.Prime ∧ 3 ≤ t ∧ t.Coprime (p*d) := by
        intro t hmem
        obtain ⟨he,ho,hc'⟩ := hi t hmem
        refine ⟨he,ho,Nat.coprime_mul_iff_right.mpr ⟨?_,hc'⟩⟩
        exact (Nat.coprime_primes he hp).mpr (fun eq => hne (eq ▸ hmem))
      have hpos := list_primes_pos (fun t ht => (hi t ht).1)
      have hv := h.raise hp.pos hpos
      have hs' : (J.map g).sum + (R.map g).sum ≤ 1 := by
        simp only [List.map_cons,List.sum_cons] at hs
        linarith only [hs,(g_pos hop).1]
      have hz := ih hv hnd hu hR hs' k
      have hw : Support N (p*d) (W N w k J R) := by
        intro n hn hne
        exact hv.supp.drop n hn (fun he => hne (by simp [W,he]))
      have hm := addzero ht (center hz hw hcp hp)
      rw [A_step,D_step,smooth_step,sub_self,zero_mul,add_zero]
      have eq : W N w (k+1) (p::J) R = fun n => W N w (k+1) J (p::R) n +
          (g p-trim N n p)*W N w k J R n := by
        funext n
        unfold W
        rw [smooth_step]
        ring
      rw [eq]
      exact hm.widen (le_of_eq (by ring))
end Mixed
end Wide
end ChenLoghat
end
end

/- BonfInput -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
namespace Mixed
variable {R K : List ℕ} {k : ℕ}
set_option maxHeartbeats 1200000 in
def chargeI (I : List ℕ) (N m : ℕ) (c : ℝ) : ℝ :=
  2^I.length * v I * √N * (0.4583*(log m + log I.prod/2) + c)
set_option maxHeartbeats 1200000 in
def slopeI (I : List ℕ) (N : ℕ) : ℝ :=
  2^I.length * v I * √N * 0.4583
set_option maxHeartbeats 1200000 in
theorem inlet (h : Uniform N m q z c) (hm : 0 < m)
    (hd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : m.Coprime (J ++ I).prod) :
    Source N (masked N I (theta N m q z)) J 1 (prob N I * ((N:ℝ)/6/m.totient))
      (chargeI I N m c) (slopeI I N) := by
  have hdiv : ∀ p, Nat.Prime p → p ∣ (J ++ I).prod → p ∈ starPrimes N z q := by
    intro p hpr ht
    have hs := (hp p (prime_of_list_dvd hpr (fun a ha => (hp a ha).1) ht)).2.2
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hs)),hpr⟩))
  have hsup : Support N (J ++ I).prod (theta N m q z) := by
    intro n hn hw
    exact support hdiv n hn (fun e => hw (by simp [theta,e]))
  rw [List.prod_append,mul_comm] at hsup
  constructor
  · rw [mul_one]
    exact fun n hn hw => hsup.drop n hn (left_ne_zero_of_mul hw)
  · intro e he
    rw [mul_one]
    have hi : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z :=
      fun p hh => hp p (List.mem_append_right _ hh)
    have hj : ∀ p ∈ J, p.Prime := fun p hh => (hp p (List.mem_append_left _ hh)).1
    have hI := list_primes_pos (fun p hh => (hi p hh).1)
    have hepos := Nat.pos_of_dvd_of_pos he (list_primes_pos hj)
    have : NeZero e := ⟨hepos.ne'⟩
    have hs : Support N (I.prod*e) (theta N m q z) :=
      fun n hn hw => (hsup n hn hw).of_dvd_right (Nat.mul_dvd_mul_left _ he)
    obtain ⟨_,hnd,hdis⟩ := List.nodup_append.mp hd
    have hi' : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime e := by
      intro p ht
      obtain ⟨h₁,h₂,_⟩ := hi p ht
      exact ⟨h₁,h₂,(head_coprime h₁ (fun hh => hdis p hh p ht rfl) hj).of_dvd_right he⟩
    have hb : 0 ≤ √N*(0.4583*(log m + log e)+c) := by
      apply mul_nonneg (sqrt_nonneg _)
      linarith only [h.pos, log_natCast_nonneg e]
    have hlocal : ∀ d : ℕ, d ∣ I.prod → Band N (d*e) (theta N m q z)
        ((N:ℝ)/6/m.totient) (√N*(0.4583*(log m + log e)+c) + √N*0.4583 * log d) := by
      intro d ht
      have hpos := Nat.pos_of_dvd_of_pos ht hI
      have : NeZero (d*e) := ⟨(Nat.mul_pos hpos hepos).ne'⟩
      have hv : d*e ∣ (J ++ I).prod := by
        rw [List.prod_append,mul_comm J.prod]
        exact Nat.mul_dvd_mul ht he
      apply (h.estimate (d*e) (hc.of_dvd_right hv)
        (fun p hv' hg => hdiv p hv' (hg.trans hv))).widen
      rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity)]
      exact le_of_eq (by ring)
    apply (Band.ladder hnd hi' hb (show 0 ≤ √N*0.4583 by positivity) hlocal hs).widen
    unfold chargeI slopeI
    exact le_of_eq (by ring)
set_option maxHeartbeats 1200000 in
def mass (N m q : ℕ) (z : ℝ) (I J : List ℕ) (k : ℕ) : ℝ :=
  ∑ n ∈ range N, W N (masked N I (theta N m q z)) k J [] n
set_option maxHeartbeats 1200000 in
lemma mix_bound (h : Uniform N m q z c) (hm : 0 < m)
    (hd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : m.Coprime (J ++ I).prod) (hs : (J.map g).sum ≤ 1) (k : ℕ) :
    |mass N m q z I J k - prob N I * ((N:ℝ)/6/m.totient) * main k J| ≤
      v I * √N * rate I J k m c := by
  have hu := inlet h hm hd hp hc
  have hh : ∀ p ∈ J, p.Prime ∧ 3 ≤ p ∧ p.Coprime 1 := by
    intro p h'
    obtain ⟨h₁,h₂,_⟩ := hp p (List.mem_append_left _ h')
    exact ⟨h₁,h₂,Nat.coprime_one_right _⟩
  have hm' := pass hu (List.nodup_append.mp hd).1 hh (R:=[]) (by simp) (by simpa using hs) k
  have hb := hm'.ap_bound (Nat.coprime_one_right N)
  have he : |mass N m q z I J k - prob N I * ((N:ℝ)/6/m.totient) * main k J| ≤
      alpha k J * chargeI I N m c + beta k J * slopeI I N := by
    simpa [ap,mass,main,alpha,beta,A,D,smooth] using hb
  apply he.trans
  unfold chargeI slopeI rate
  exact le_of_eq (by ring)
set_option maxHeartbeats 1200000 in
lemma cost_nonneg (hJ : ∀ p ∈ J, 3 ≤ p) (k : ℕ) : 0 ≤ alpha k J ∧ 0 ≤ beta k J := by
  induction J generalizing k with
  | nil => simp [alpha,beta,poly,disc]
  | cons p J ih =>
    cases k with
    | zero => simp [alpha,beta]
    | succ k =>
      have hp := hJ p List.mem_cons_self
      have hh := fun i => ih (fun q h => hJ _ (List.mem_cons_of_mem _ h)) i
      have hg : 0 ≤ 1-2*g p := by
        have ht : (3:ℝ) ≤ p := by exact_mod_cast hp
        rw [sub_nonneg,g,←mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < p-1)]
        linarith
      rw [alpha_step,beta_step]
      refine ⟨add_nonneg (hh _).1 (mul_nonneg hg (hh _).1), add_nonneg (add_nonneg (hh _).2 (mul_nonneg hg (hh _).2)) ?_⟩
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (g_pos hp).2.le) (log_natCast_nonneg p)) (hh k).1
set_option maxHeartbeats 1200000 in
lemma rate_nonneg (hJ : ∀ p ∈ J, 3 ≤ p)
    (ha : 0 ≤ 0.4583*(log m + log I.prod/2)+c) (k : ℕ) : 0 ≤ rate I J k m c := by
  have hh := cost_nonneg hJ k
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hh.1 ha) (mul_nonneg (by norm_num) hh.2))
end Mixed
end Wide
end ChenLoghat
end
end

/- BonfWindow -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent Local
variable {I J : List ℕ} {c y : ℝ}
variable {i : ℕ}
namespace Wide
variable {P : List ℕ}
namespace Mixed
variable {R K : List ℕ} {k : ℕ}
set_option maxHeartbeats 1200000 in
lemma v_mul (J I : List ℕ) : v (J ++ I) = v J * v I := by
  induction J with
  | nil => simp [v]
  | cons p J ih => rw [List.cons_append,v,ih,v,mul_assoc]
set_option maxHeartbeats 1200000 in
lemma prob_mul (N : ℕ) (hd : (J ++ I).Nodup) :
    prob N (J ++ I) = prob N J * prob N I := by
  induction J with
  | nil => simp [prob,independent,prefixMask]
  | cons p J ih =>
    have h₁ := (List.nodup_append.mp hd).1
    rw [List.cons_append] at hd ⊢
    rw [prob_cons hd,ih (List.nodup_cons.mp hd).2,prob_cons h₁,mul_assoc]
set_option maxHeartbeats 1200000 in
lemma identity (J I : List ℕ) (hd : J.Nodup) (hn : n < N) (w : ℕ → ℝ) :
    v J * masked N (J ++ I) w n =
    prob N J * (masked N I w n * ((J.map (trim N n)).map (fun y => 1-y)).prod) := by
  induction J with
  | nil => simp [v,prob,independent,prefixMask]
  | cons p J ih =>
    have hi := ih (List.nodup_cons.mp hd).2
    have hf : masked N ((p::J) ++ I) w n =
        (if p ∣ N ∨ ¬ p ∣ N-n then 1 else 0) * masked N (J ++ I) w n := by
      rw [masked,masked,mask_value _ hn,mask_value _ hn,List.cons_append]
      by_cases hp : p ∣ N ∨ ¬ p ∣ N-n
      · simp [hp]
      · simp [hp]
    rw [v,hf,prob_cons hd,List.map_cons,List.map_cons,List.prod_cons]
    have ho : (1-g p) * (if p ∣ N ∨ ¬p ∣ N-n then (1:ℝ) else 0) =
        (if p ∣ N then 1 else 1-g p) * (1-trim N n p) := by
      by_cases hp : p ∣ N <;> by_cases hq : p ∣ N-n <;> simp [hp,hq,trim]
    rw [mul_mul_mul_comm,hi,ho]
    ring
set_option maxHeartbeats 1200000 in
lemma sandwich (hJ : ∀ p ∈ J, 3 ≤ p) (hd : J.Nodup) :
    (v J * tower N m q z (J ++ I) ≤ prob N J * mass N m q z I J 2) ∧
    (prob N J * mass N m q z I J 3 ≤ v J * tower N m q z (J ++ I)) ∧
    (v J * tower N m q z (J ++ I) ≤ prob N J * mass N m q z I J 0) ∧
    (prob N J * mass N m q z I J 1 ≤ v J * tower N m q z (J ++ I)) := by
  have hp := prob_range (N:=N) hd hJ
  have hprob := hp.2.2.le.trans hp.1
  have hmain (n : ℕ) (hn : n ∈ range N) :
      let w := masked N I (theta N m q z)
      let t := v J * masked N (J ++ I) (theta N m q z) n
      t ≤ prob N J * W N w 2 J [] n ∧ prob N J * W N w 3 J [] n ≤ t ∧
      t ≤ prob N J * W N w 0 J [] n ∧ prob N J * W N w 1 J [] n ≤ t := by
    have hn' := mem_range.mp hn
    have hw := (seen (N:=N) (I:=I) (m:=m) (q:=q) (z:=z) hn').1
    have hh : ∀ x ∈ J.map (trim N n), 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
      unfold trim
      split
      · exact ⟨(g_pos (hJ _ hp')).1.le,(g_pos (hJ _ hp')).2.le⟩
      · split <;> norm_num
    obtain ⟨_,h₀,h₁,h₂,h₃⟩ := poly_sandwich _ hh
    dsimp only
    rw [identity J I hd hn']
    simp only [W,smooth,List.map_nil,List.append_nil]
    exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hw) hprob,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hw) hprob,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hw) hprob,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hw) hprob⟩
  simp only [tower,mass,mul_sum]
  exact ⟨sum_le_sum fun n hn => (hmain n hn).1,
    sum_le_sum fun n hn => (hmain n hn).2.1,
    sum_le_sum fun n hn => (hmain n hn).2.2.1,
    sum_le_sum fun n hn => (hmain n hn).2.2.2⟩
set_option maxHeartbeats 1200000 in
lemma lower_half (F : Frame z P) (he : Even N) (hn : 216 ≤ N) (hL : 21 ≤ log N) :
    tower N 1 1 z P - 0.5 * √N ≤ hS N z 1 := by
  apply sub_le_iff_le_add.mpr
  apply le_trans _ (add_le_add le_rfl (raw_prime_half hL))
  unfold tower hS
  rw [show rows .first N z = (range N).filter (· ∈ rows .first N z) from
      (filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))).symm,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro n hn'
  have ht := mem_range.mp hn'
  have hw := seen (N:=N) (I:=P) (m:=1) (q:=1) (z:=z) ht
  by_cases hr : n ∈ rows .first N z
  · have hh := mem_rows.mp hr
    rw [ite_eq_left hr,ite_eq_left (one_dvd _),ite_eq_left (And.intro hh.2.1 hh.2.2.1)]
    linarith only [hw.2]
  rw [ite_eq_right hr,zero_add]
  split
  · rename_i hp
    have h0 := not_not.mp (mt (keep_prime F he hn ht hp.1 hp.2) hr)
    rw [h0,raw,ArithmeticFunction.vonMangoldt_apply_prime hp.1,ChenLoghat.weight,sub_self]
  · simpa using hw.2
end Mixed
end Wide
end ChenLoghat
end
end

/- QuarterShift -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Shift
open Real Filter Finset SmoothingLimit DirichletPoisson
open scoped Topology Classical
variable {q : ℕ}
lemma radial_quarter {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y = x + 0.75) (t : ℝ) :
    -(0.09375 / (x*y)) ≤ x/(x^2+t^2)-y/(y^2+t^2) := by
  rw [←neg_div]
  field_simp
  have h₁ := sq_nonneg (t^2-3*x*y)
  have h₂ := mul_nonneg (sq_nonneg (x-y)) (sq_nonneg t)
  rw [hyx] at h₁ h₂ ⊢
  linarith only [h₁,h₂]
lemma term_quarter (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (t : ℝ) (j : ℕ) :
    -(0.09375 / (1.25+2*(j:ℝ))^2) ≤ (trivialTerm χ 1.25 2 t j).re := by
  have hκ : 0 ≤ parity χ := by unfold parity; split <;> norm_num
  have he : GoldbachR581.dirichletTrivialZero χ j = -((parity χ + 2*(j:ℝ):ℝ):ℂ) := by
    by_cases h : χ.Even <;> simp [GoldbachR581.dirichletTrivialZero,hq,h,parity,add_comm]
  have hi (p : ℝ) :
      (((p:ℂ)-atHeight t (GoldbachR581.dirichletTrivialZero χ j))⁻¹).re =
      (p+parity χ+2*j)/((p+parity χ+2*j)^2+t^2) := by
    rw [Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,height_re,height_im,he]
    simp [pow_two,div_eq_mul_inv]
    ring
  rw [trivialTerm,poisson_kernel,Complex.sub_re,hi,hi]
  refine le_trans ?_ (radial_quarter (by positivity) (by positivity) (by ring) t)
  apply neg_le_neg
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
lemma sum_quarter (hq : q ≠ 1) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    -0.10 ≤ ∑' j, (trivialTerm χ 1.25 2 t j).re := by
  have hs : Summable (fun j => (trivialTerm χ 1.25 2 t j).re) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
      (trivial_sum χ (by norm_num : (1:ℝ)<1.25) (by norm_num : (1.25:ℝ)≤2) t)
  have part (n : ℕ) : -0.10 + 0.05/(1.25+2*(n:ℝ)) ≤
      ∑ j ∈ range (n+1), (trivialTerm χ 1.25 2 t j).re := by
    induction n with
    | zero =>
      have h := term_quarter hq χ t 0
      norm_num at h ⊢
      linarith only [h]
    | succ n ih =>
      have hstep (x : ℝ) (hx : 0 < x) :
          0.05/(x+2) ≤ 0.05/x - 0.09375/(x+2)^2 := by
        field_simp
        linarith only [hx]
      have h := term_quarter hq χ t (n+1)
      rw [sum_range_succ]
      push_cast at h ⊢
      rw [show 1.25+2*((n:ℝ)+1) = 1.25+2*n+2 by ring] at h ⊢
      linarith only [h,ih,hstep (1.25+2*n) (by positivity)]
  apply ge_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact (le_add_of_nonneg_right (by positivity)).trans (part m)
variable [NeZero q] {χ : DirichletCharacter ℂ q}
theorem height_signed_two (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ (2-1/2) t + (euler χ 2 t).re ≤ (log q-log (2*π))/2 + log (4+|t|)/2 := by
  have he := Complex.continuous_re.continuousAt.tendsto.comp (euler_limit χ t)
  have hm := (center_limit hp t).add he
  change Tendsto _ _ (𝓝 ((log q-log (2*π))/2 + (0:ℂ).re)) at hm
  rw [Complex.zero_re,add_zero] at hm
  apply ge_of_tendsto (hm.add_const (log (4+|t|)/2))
  filter_upwards [eventually_ge_atTop 2] with A hA
  have h := mass_difference hq hp grh (by norm_num : (1:ℝ)<2) (by linarith : 2 ≤ A+2) t
  simp only [Function.comp_apply]
  have h₂ := correction hq χ le_rfl hA t
  rw [show (2:ℝ)+2=4 by norm_num] at h₂
  linarith only [h,h₂,mass_compare hp (by linarith : 1≤A) t]
theorem height_shift_quarter (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 0.75 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + ‖euler χ 1.25 t‖ - 0.81 := by
  have h := mass_difference hq hp grh (by norm_num : (1:ℝ)<1.25)
    (by norm_num : (1.25:ℝ) ≤ 2) t
  rw [show (1.25:ℝ)-1/2=0.75 by norm_num] at h
  have hq₀ : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq₀.ne' (by positivity)]
  linarith only [h,height_signed_two hq hp grh t,sum_quarter hq χ t,log_pi,
    (neg_le_abs _).trans (Complex.abs_re_le_norm (euler χ 1.25 t))]
end SpectralChen.Intervals.Rows.Ordered.Shift
end
end
