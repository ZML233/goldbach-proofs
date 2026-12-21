import Conjectures.Goldbach.RoughProfileMajorApproximation.Progressions
import Conjectures.Goldbach.RoughProfileMajorApproximation.Variation
import Conjectures.Goldbach.RoughProfileMajorApproximation.Slice

/-! # Prime tuples in each unit class and uniform comparison of cumulative sums -/

section RPWindowPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real

lemma disc_ae (X q a : ℕ) : ∀ᵐ x ∂(disc X q a), x ∈ Set.Icc (bot X) (top X) := by
  rw [ae_iff,← measureReal_eq_zero_iff,disc_real]
  rw [Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro p hp
  split
  next h => exact False.elim (h (Set.Ioc_subset_Icc_self (point_mem hp)))
  next => rfl

lemma cont_ae (X q : ℕ) : ∀ᵐ x ∂(cont X q), x ∈ Set.Icc (bot X) (top X) := by
  apply ae_iff.mpr
  rw [cont,smul_apply,smul_eq_mul]
  exact mul_eq_zero_of_right _ (ae_iff.mp ((ae_restrict_mem measurableSet_Ioc).mono
    (fun _ hy => Set.Ioc_subset_Icc_self hy)))

lemma cont_tot {X q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) :
    (cont X q).real Set.univ ≤ 2 * log (X:ℝ) := by
  rw [cont_real _ _ _ MeasurableSet.univ, Set.inter_univ,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr (bot_le hX))]
  have hm : 1 ≤ (q.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq : 1 ≤ q.totient)
  have hh := inv_le_one_of_one_le₀ hm
  have hb : 0 ≤ bot X := div_nonneg (log_natCast_nonneg _) (by norm_num)
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (bot_le hX)) hh).trans (by linarith [top_le hX])

lemma disc_tot : ∀ᶠ X : ℕ in atTop, ∀ q a : ℕ, 1 ≤ q →
    (q:ℝ) ≤ log (X:ℝ)^500 → a.Coprime q →
    (disc X q a).real Set.univ ≤ 3 * log (X:ℝ) := by
  filter_upwards [discrepancy 0, log_large 4, eventually_ge_atTop 2] with X hs hL hx
  intro q a hq hqL ha
  have ht := (abs_le.mp (hs q a hq hqL ha (top X))).2
  rw [pow_zero,div_one] at ht
  have hm : (disc X q a).real Set.univ = (disc X q a).real (Set.Iic (top X)) := by
    apply measureReal_congr
    filter_upwards [disc_ae X q a] with t h
    exact ⟨fun _ => h.2, fun _ => trivial⟩
  rw [hm]
  linarith [cont_tot hx hq, measureReal_mono (μ:=cont X q) (Set.subset_univ (Set.Iic (top X)))]

def weighted {k : ℕ} (i X q : ℕ) (B : ℝ) (a : Fin (k+1) → ℕ) :=
  ∫ u, kernel i (mid X) B u ∂Measure.pi (fun j => disc X q (a j))

def li (X : ℕ) (B : ℝ) : ℝ := ∫ t in Set.Ioc (mid X) B, exp t / t

lemma window_price {k : ℕ} (hk : k ≤ 2) {X B L : ℝ} (hx : 0 ≤ X)
    (hb : exp B ≤ 2 * X) (hl : 10^17 ≤ L) (n : ℕ) :
    (k+1:ℝ) * ((3*L)^k * (3 * (10^12 * exp B + 10^12 * exp B) * (4 / L^(n+3)))) ≤
      X / L^n := by
  have hp : 0 < L := by linarith
  have hs : (k:ℝ) + 1 ≤ 3 := by exact_mod_cast (show k + 1 ≤ 3 by omega)
  calc
    _ ≤ 3 * ((3*L)^2 * (3 * (10^12 * (2*X) + 10^12 * (2*X)) * (4 / L^(n+3)))) := by
      gcongr
      · linarith
    _ = (1296*10^12 / L) * (X / L^n) := by rw [pow_add];field_simp;ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hp).mpr (by linarith))

lemma window (n : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 1 ≤ q →
    (q:ℝ) ≤ log (X:ℝ)^500 → ∀ k : ℕ, k ≤ 2 → ∀ (i : ℕ) (B : ℝ), B ≤ top X →
    ∀ a : Fin (k+1) → ℕ, (∀ j, (a j).Coprime q) →
    |weighted i X q B a - ((q.totient:ℝ)⁻¹)^(k+1) * (li X B * mass k i)| ≤
      (X:ℝ) / log (X:ℝ)^n := by
  filter_upwards [disc_tot, discrepancy (n+3), log_large (10^17), bot_large 1,
    eventually_ge_atTop 2] with X hm hd hL hl hX
  intro q hq hqL k hk i B hb a ha
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hb' : exp B ≤ 2 * (X:ℝ) := by
    exact (le_log_iff_exp_le (by positivity)).mp hb
  have hu (u : Fin (k+1) → ℝ) (hu' : Box (bot X) (top X) u) :=
    kernel_abs hk i (mid X) B u (fun j => hl.trans (hu' j).1)
  have hc := kernel_measurable (k := k) i (mid X) B
  unfold weighted li
  rw [← kernel_cont q hl hb hc hu]
  refine le_trans ?_ (window_price hk hx.le hb' hL n)
  exact product_cdf (bot_le hX) (by positivity) (by positivity)
    (by have : 0 < log (X:ℝ) := by linarith
        positivity) hc hu (fun j => disc_ae X q (a j)) (fun _ => cont_ae X q)
    (fun j => hm q _ hq hqL (ha j)) (fun _ => (cont_tot hX hq).trans (by linarith))
    (fun j => hd q _ hq hqL (ha j))
    (fun j u hv => kernel_bv hk hl i _ _ u hv j)

end RPM
end

end RPWindowPart

section RPAtomsPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real Finset
open scoped ENNReal

def grid {k : ℕ} (X q : ℕ) (a : Fin (k+1) → ℕ) :=
  Fintype.piFinset (fun j => pts X q (a j))

def lp {k : ℕ} (p : Fin (k+1) → ℕ) := fun j => log (p j : ℝ)

lemma disc_pi {k : ℕ} (X q : ℕ) (a : Fin (k+1) → ℕ) :
    Measure.pi (fun j => disc X q (a j)) =
      ∑ p ∈ grid X q a, ENNReal.ofReal (∏ j, pw (p j)) • Measure.dirac (lp p) := by
  apply Measure.pi_eq
  intro s _
  simp only [disc,sum_apply]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro p _
  rw [smul_apply,smul_eq_mul,ENNReal.ofReal_prod_of_nonneg (fun _ _ => pw_nonneg _)]
  simp only [smul_apply,smul_eq_mul,prod_mul_distrib,Measure.dirac_apply,Set.indicator,
    Pi.one_apply,prod_boole,Set.mem_pi,Set.mem_univ,forall_const,mem_univ,lp]

lemma disc_eval {k : ℕ} (X q : ℕ) (a : Fin (k+1) → ℕ)
    (g : (Fin (k+1) → ℝ) → ℝ) :
    (∫ u, g u ∂Measure.pi (fun j => disc X q (a j))) =
      ∑ p ∈ grid X q a, (∏ j, pw (p j)) * g (lp p) := by
  rw [disc_pi,integral_finsetSum_measure]
  · apply sum_congr rfl
    intro p _
    rw [integral_smul_measure,smul_eq_mul,integral_dirac,ENNReal.toReal_ofReal
      (prod_nonneg fun j _ => pw_nonneg _)]
  · intro p _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

lemma log_total {k : ℕ} {p : Fin (k+1) → ℕ} (hp : ∀ j, (p j).Prime) :
    (∑ j, lp p j) = log (∏ j, p j : ℕ) := by
  rw [Nat.cast_prod, log_prod (fun i _ => by exact_mod_cast (hp i).ne_zero)]
  rfl

lemma atom_val {k : ℕ} (i X : ℕ) (B : ℝ) {p : Fin (k+1) → ℕ} (hp : ∀ j, (p j).Prime) :
    (∏ j, pw (p j)) * kernel i (mid X) B (lp p) = part i X B p := by
  unfold kernel part
  simp only [log_total hp]
  have hpos (j) : 1 < (p j:ℝ) := by exact_mod_cast (hp j).one_lt
  have hp0 : 0 < ∏ j, (p j:ℝ) := prod_pos fun j _ => zero_lt_one.trans (hpos j)
  have hl : 0 < ∏ j, log (p j:ℝ) := prod_pos fun j _ => log_pos (hpos j)
  split
  · unfold PrimeShape.shape
    simp only [pw,prod_mul_distrib,prod_inv_distrib,lp,Nat.cast_prod,exp_log hp0]
    field_simp
  · simp

lemma weighted_eq {k : ℕ} (i X q : ℕ) (B : ℝ) (a : Fin (k+1) → ℕ) :
    weighted i X q B a = ∑ p ∈ grid X q a, part i X B p := by
  rw [weighted,disc_eval]
  apply sum_congr rfl
  intro p hp
  exact atom_val i X B (fun j => (mem_pts.mp (Fintype.mem_piFinset.mp hp j)).2.1)

end RPM
end

end RPAtomsPart

section RPGridPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real Finset

lemma part_ne {k : ℕ} {p : Fin (k+1) → ℕ} {i X : ℕ} {B : ℝ} (hne : part i X B p ≠ 0) :
    (mid X < log (∏ j, p j : ℕ) ∧ log (∏ j, p j : ℕ) ≤ B) ∧
    ∀ j, a₀ ≤ PrimeShape.shape k p j := by
  unfold part at hne
  dsimp only at hne
  split at hne
  next h =>
    refine ⟨h,?_⟩
    by_contra hn
    simp [shape,hn] at hne
  next => exact False.elim (hne rfl)

lemma grid_mem {k : ℕ} {p : Fin (k+1) → ℕ} {i X : ℕ} {B : ℝ} (hl : 1 ≤ bot X)
    (hb : B ≤ top X) (hne : part i X B p ≠ 0) {q : ℕ} {a : Fin (k+1) → ℕ} :
    p ∈ grid X q a ↔ p ∈ PrimeShape.T k a₀ (2*X) ∧ ∀ j, p j ≡ a j [MOD q] := by
  obtain ⟨⟨hm,ht⟩,hs⟩ := part_ne hne
  have hx : 0 < (X:ℝ) := by
    have hx0 : X ≠ 0 := by intro h; norm_num [bot,h] at hl
    positivity
  have et : exp (top X) = (2*X:ℕ) := by
    rw [top,exp_log (by positivity)]
    push_cast; rfl
  rw [grid,Fintype.mem_piFinset,PrimeShape.T,mem_filter,Fintype.mem_piFinset]
  constructor
  · intro hp
    have pr (j) := (mem_pts.mp (hp j)).2.1
    have hprod : 0 < (∏ j, p j : ℕ) := prod_pos fun j _ => (pr j).pos
    refine ⟨⟨fun j => ?_,fun j => pr j,?_,hs⟩,fun j => (mem_pts.mp (hp j)).2.2⟩
    · have hj := (mem_pts.mp (hp j)).1.2
      rw [et] at hj
      exact mem_Icc.mpr ⟨(pr j).pos,by exact_mod_cast hj⟩
    · have he := (log_le_iff_le_exp (by exact_mod_cast hprod : (0:ℝ) < (∏ j, p j:ℕ))).mp (ht.trans hb)
      rw [et] at he
      exact_mod_cast he
  · rintro ⟨⟨hg,pr,_,_⟩,ha⟩ j
    refine mem_pts.mpr ⟨⟨?_,?_⟩,pr j,ha j⟩
    · have htot : 0 < log (∏ j, p j : ℕ) := by unfold bot at hl;unfold mid at hm;linarith
      have hu := (le_div_iff₀ htot).mp (show a₀ ≤ log (p j:ℝ) / log (∏ j, p j : ℕ) from hs j)
      apply (lt_log_iff_exp_lt (show (0:ℝ) < p j by exact_mod_cast (pr j).pos)).mp
      unfold bot at *
      unfold a₀ at hu
      unfold mid at hm
      linarith
    · rw [et];exact_mod_cast (mem_Icc.mp (hg j)).2

lemma weighted_sub {k q : ℕ} [NeZero q] (i X : ℕ) (B : ℝ) (hl : 1 ≤ bot X)
    (hb : B ≤ top X) (a : Fin (k+1) → (ZMod q)ˣ) :
    weighted i X q B (fun j => (a j : ZMod q).val) =
      ∑ p ∈ (PrimeShape.T k a₀ (2*X)).filter
        (fun p => ∀ j, (p j : ZMod q) = (a j : ZMod q)), part i X B p := by
  rw [weighted_eq]
  have he (p : Fin (k+1) → ℕ) (hp : part i X B p ≠ 0) :
      p ∈ grid X q (fun j => (a j : ZMod q).val) ↔
      p ∈ (PrimeShape.T k a₀ (2*X)).filter
        (fun p => ∀ j, (p j : ZMod q) = (a j : ZMod q)) := by
    rw [grid_mem hl hb hp,mem_filter]
    simp only [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  exact sum_congr_of_eq_on_inter
    (fun p hg ht => by_contra fun hp => ht ((he p hp).mp hg))
    (fun p ht hg => by_contra fun hp => hg ((he p hp).mpr ht))
    (fun _ _ _ => rfl)

end RPM
end

end RPGridPart

section RPClassesPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Finset

variable {k q : ℕ} [NeZero q]

def extend (u : (ZMod q)ˣ) (a : Fin k → (ZMod q)ˣ) : Fin (k+1) → (ZMod q)ˣ :=
  Fin.snoc (α := fun _ => (ZMod q)ˣ) a ((∏ i, a i)⁻¹ * u)

omit [NeZero q] in
lemma extend_prod (u : (ZMod q)ˣ) (a : Fin k → (ZMod q)ˣ) :
    ∏ j, extend u a j = u := by
  rw [Fin.prod_univ_castSucc]
  simp [extend]

omit [NeZero q] in
lemma extend_exists (u : (ZMod q)ˣ) (p : Fin (k+1) → ℕ) :
    (∏ j, p j : ℕ) = (u : ZMod q) ↔
    ∃ a : Fin k → (ZMod q)ˣ, ∀ j, (p j : ZMod q) = extend u a j := by
  have hprod (v : Fin (k+1) → (ZMod q)ˣ) :
      (↑(∏ j, v j) : ZMod q) = ∏ j, (↑(v j) : ZMod q) :=
    map_prod (Units.coeHom (ZMod q)) _ _
  constructor
  · intro h
    have ht := (ZMod.isUnit_iff_coprime (∏ j, p j) q).mp (h.symm ▸ u.isUnit)
    let v : Fin (k+1) → (ZMod q)ˣ :=
      fun j => ZMod.unitOfCoprime (p j) (ht.of_dvd_left (dvd_prod_of_mem p (mem_univ j)))
    have hv (j) : (v j : ZMod q) = p j := ZMod.coe_unitOfCoprime _ _
    have hvu : ∏ j, v j = u := by
      apply Units.ext
      simp_rw [hprod,hv]
      rw [← Nat.cast_prod]
      exact h
    let a := fun j : Fin k => v j.castSucc
    have ha : extend u a = v := by
      rw [Fin.prod_univ_castSucc] at hvu
      unfold extend
      rw [show (∏ j, a j)⁻¹ * u = v (Fin.last k) from by
        rw [← hvu];exact inv_mul_cancel_left _ _]
      exact Fin.snoc_init_self v
    exact ⟨a, fun j => by rw [ha,hv]⟩
  · rintro ⟨a,ha⟩
    rw [Nat.cast_prod]
    simp_rw [ha]
    rw [← hprod, extend_prod]

lemma one_class (u : (ZMod q)ˣ) (p : Fin (k+1) → ℕ) (w : ℝ) :
    (∑ a : Fin k → (ZMod q)ˣ, if ∀ j, (p j : ZMod q) = extend u a j then w else 0) =
      if (↑(∏ j, p j : ℕ) : ZMod q) = u then w else 0 := by
  split
  next h =>
    obtain ⟨a,ha⟩ := (extend_exists u p).mp h
    rw [sum_eq_single a]
    · exact ite_eq_left ha
    · intro b _ hba
      refine ite_eq_right (fun hb => hba ?_)
      funext j
      have hj := Units.ext ((hb j.castSucc).symm.trans (ha j.castSucc))
      simpa [extend] using hj
    · simp
  next h =>
    apply sum_eq_zero
    intro a _
    exact ite_eq_right (fun ha => h ((extend_exists u p).mpr ⟨a,ha⟩))

lemma Tu_classes (i X : ℕ) (B : ℝ) (hl : 1 ≤ bot X) (hb : B ≤ top X)
    (b : ℕ) (hc : b.Coprime q) :
    Tu k i X B (fun t => t ≡ b [MOD q]) =
      ∑ a : Fin k → (ZMod q)ˣ,
        weighted i X q B (fun j => ((extend (ZMod.unitOfCoprime b hc) a j : ZMod q)).val) := by
  unfold Tu
  simp_rw [weighted_sub i X B hl hb,sum_filter]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro p _
  simp only [one_class,ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff]

omit [NeZero q] in
lemma class_budget {X L : ℝ} (hx : 0 ≤ X) (hl : 1 ≤ L)
    (hq : (q:ℝ) ≤ L^500) (hk : k ≤ 2) (n : ℕ) :
    (q.totient:ℝ)^k * (X / L^(n+1000)) ≤ X / L^n := by
  have hq' : (q.totient:ℝ) ≤ L^500 :=
    (show (q.totient:ℝ) ≤ q by exact_mod_cast Nat.totient_le q).trans hq
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hk' : (q.totient:ℝ)^k ≤ L^1000 := by
    calc
      _ ≤ (L^500)^k := pow_le_pow_left₀ (by positivity) hq' _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hl (by omega)
  calc
    _ ≤ L^1000 * (X / L^(n+1000)) := mul_le_mul_of_nonneg_right hk' (by positivity)
    _ = _ := by rw [pow_add];field_simp

lemma tuple_ap (n : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 1 ≤ q →
    (q:ℝ) ≤ Real.log (X:ℝ)^500 → ∀ k : ℕ, k ≤ 2 → ∀ (i : ℕ) (B : ℝ), B ≤ top X →
    ∀ b : ℕ, b.Coprime q →
    |Tu k i X B (fun t => t ≡ b [MOD q]) - mass k i / q.totient * li X B| ≤
      (X:ℝ)/Real.log (X:ℝ)^n := by
  filter_upwards [window (n+1000),bot_large 1,log_large 1] with X hw hl hL
  intro q hq hqL k hk i B hb b hc
  have hz : NeZero q := ⟨by omega⟩
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have count : ((Finset.univ : Finset (Fin k → (ZMod q)ˣ)).card:ℝ) = (q.totient:ℝ)^k := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card_units_eq_totient,Nat.cast_pow]
  have he : mass k i / q.totient * li X B =
      ∑ _ : Fin k → (ZMod q)ˣ, ((q.totient:ℝ)⁻¹)^(k+1) * (li X B * mass k i) := by
    rw [sum_const,nsmul_eq_mul,count,pow_succ,inv_pow]
    field_simp
  rw [Tu_classes i X B hl hb b hc, he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ =>
    hw q hq hqL k hk i B hb _ (fun j => ZMod.val_coe_unit_coprime _))).trans ?_)
  rw [sum_const,nsmul_eq_mul,count]
  exact class_budget (by positivity) hL hqL hk n

end RPM
end

end RPClassesPart

section RPLiPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real Finset

def nums (N : ℕ) := ∑ n ∈ Finset.Icc 2 N, (log (n:ℝ))⁻¹

lemma log_weight_anti : AntitoneOn (fun t : ℝ => (log t)⁻¹) (Set.Ici 2) := by
  intro x hx y _ hxy
  have h : 1 < x := one_lt_two.trans_le hx
  exact inv_anti₀ (log_pos h) (log_le_log (zero_lt_one.trans h) hxy)

lemma nums_price {N : ℕ} (hN : 2 ≤ N) :
    |nums N - ∫ x in (2:ℝ)..N, (log x)⁻¹| ≤ 2 := by
  have h := log_weight_anti.mono (show Set.Icc ((2:ℕ):ℝ) N ⊆ Set.Ici 2 by
    intro x hx;simpa using hx.1)
  have h₁ := h.sum_le_integral_Ico hN
  have h₂ := h.integral_le_sum_Ico hN
  let w := fun n : ℕ => (log (n:ℝ))⁻¹
  change ∑ j ∈ Ico 2 N, w (j+1) ≤ _ at h₁
  rw [sum_Ico_add'] at h₁
  change _ ≤ ∑ j ∈ Ico 2 N, w j at h₂
  rw [← sum_Ico_succ_sub_top w hN] at h₂
  have h3 := sum_eq_sum_Ico_succ_bot (show 2 < N+1 by omega) w
  have hw : w 2 ≤ 2 := by
    simp only [w,Nat.cast_ofNat]
    rw [inv_le_iff_one_le_mul₀ (log_pos one_lt_two)]
    linarith [log_two_gt_d9]
  have hw0 : 0 ≤ w N := inv_nonneg.mpr (log_natCast_nonneg N)
  rw [nums,show Icc 2 N = Ico 2 (N+1) by ext; simp only [mem_Ico,mem_Icc]; omega]
  change |(∑ j ∈ Ico 2 (N+1), w j) - _| ≤ _
  rw [Nat.cast_ofNat] at h₁ h₂
  rw [abs_le]; constructor <;> linarith

lemma short_price {z : ℝ} (hz : 2 ≤ z) :
    |∫ t in (2:ℝ)..z, (log t)⁻¹| ≤ 2*z := by
  apply (intervalIntegral.abs_integral_le_integral_abs hz).trans
  have hs : ContinuousOn (fun t : ℝ => (log t)⁻¹) (Set.Icc 2 z) :=
    (continuousOn_id.log (fun x hx => by change x ≠ 0;linarith [hx.1])).inv₀
      (fun x hx => (log_pos (one_lt_two.trans_le hx.1)).ne')
  refine (intervalIntegral.integral_mono_on hz
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hz).mpr hs.abs.integrableOn_Icc)
    (intervalIntegrable_const (c:=(2:ℝ))) ?_).trans ?_
  · intro x hx
    simp only [abs_of_pos (inv_pos.mpr (log_pos (one_lt_two.trans_le hx.1)))]
    apply (log_weight_anti (Set.mem_Ici.mpr le_rfl) hx.1 hx.1).trans
    rw [inv_le_iff_one_le_mul₀ (log_pos one_lt_two)]
    linarith [log_two_gt_d9]
  · rw [intervalIntegral.integral_const,smul_eq_mul]
    linarith

lemma li_convert {X : ℕ} {B : ℝ} (hm : log 2 ≤ mid X) (hb : mid X ≤ B) :
    li X B = ∫ t in exp (mid X)..exp B, (log t)⁻¹ := by
  have he : ContinuousOn (fun x : ℝ => (log x)⁻¹) (exp '' Set.uIcc (mid X) B) := by
    apply ContinuousOn.inv₀
    · apply continuousOn_id.log
      rintro _ ⟨x,_,rfl⟩
      exact (exp_pos x).ne'
    · rintro _ ⟨x,hx,rfl⟩
      rw [Set.uIcc_of_le hb] at hx
      change log (exp x) ≠ 0
      rw [log_exp]
      exact ((log_pos one_lt_two).trans_le (hm.trans hx.1)).ne'
  have h := intervalIntegral.integral_comp_mul_deriv'
    (fun x _ => hasDerivAt_exp x) continuous_exp.continuousOn he
  simp only [Function.comp_apply,log_exp,inv_mul_eq_div] at h
  rw [li, ← intervalIntegral.integral_of_le hb, h]

lemma log_integrable {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (log t)⁻¹) volume a b := by
  have hp {x : ℝ} (hx : x ∈ Set.Icc a b) := one_lt_two.trans_le (ha.trans hx.1)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
  exact ((continuousOn_id.log fun x hx => (zero_lt_one.trans (hp hx)).ne').inv₀
    (fun x hx => (log_pos (hp hx)).ne')).integrableOn_Icc

lemma li_price {X N : ℕ} (hm : log 2 ≤ mid X) (hN : 2 ≤ N) :
    |nums N - li X (log (N:ℝ))| ≤ 3 * exp (mid X) := by
  have ht := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp hm
  have hu : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have h1 := (nums_price hN)
  refine (abs_sub_le _ (∫ x in (2:ℝ)..N, (log x)⁻¹) _).trans (add_le_add (d:=2 * exp (mid X)) h1 ?_ |>.trans ?_)
  · by_cases hb : mid X ≤ log (N:ℝ)
    · have he := (le_log_iff_exp_le hp).mp hb
      rw [li_convert hm hb, exp_log hp, ← intervalIntegral.integral_add_adjacent_intervals
        (log_integrable le_rfl ht) (log_integrable ht he), add_sub_cancel_right]
      exact short_price ht
    · rw [li, Set.Ioc_eq_empty_of_le (not_le.mp hb).le,setIntegral_empty,sub_zero]
      exact (short_price hu).trans (by gcongr; exact (log_le_iff_le_exp hp).mp (not_le.mp hb).le)
  · linarith

lemma li_small (n : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ N : ℕ, 2 ≤ N → |nums N - li X (log (N:ℝ))| ≤ (X:ℝ) / log (X:ℝ)^n := by
  have hh := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (exp_saving (1/2) (by norm_num) (n+1))
  filter_upwards [hh,log_large 3,log_large (2*log 2),eventually_ge_atTop 1] with X hs hl hm hx
  intro N hN
  refine (li_price (X:=X) (by unfold mid;linarith) hN).trans ?_
  have hp : 0 < log (X:ℝ) := by linarith
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  change log (X:ℝ)^(n+1) * exp (-(1/2) * log (X:ℝ)) ≤ 1 at hs
  rw [show -(1/2)*log (X:ℝ) = -mid X by unfold mid;ring,exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,pow_succ] at hs
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (log (X:ℝ)^n * 3) * exp (mid X) := by ring
    _ ≤ exp (mid X) * exp (mid X) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hl (by positivity)).trans hs) (by positivity)
    _ = _ := by rw [← exp_add,mid,add_halves,exp_log hx']

end RPM
end

end RPLiPart
