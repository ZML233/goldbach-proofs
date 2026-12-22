import Conjectures.Goldbach.ZwsAllSpectral.PartB03
import Conjectures.Goldbach.ZwsAllSpectral.PartB02
import Conjectures.Goldbach.ZwsAll.Batch21
import Conjectures.Goldbach.ZwsAllSpectral.Blend01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatFrameSkeleton -/
section
noncomputable section
namespace Second.Frames.Window
open Second.Early ShortBesselRow
open SpectralChen.Resolvent
open SpectralChen.Intervals.Rows
open ChenLoghat.Wide.Mixed (main)
open Real Finset
open scoped Classical
namespace Proof35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
def datum : ShortBesselRow := ⟨632,19439,1052986000,261080000,300600000,902400000,#[1080216896409, 1455031032001, 1578839715370, 1737684849989, 1948519077032, 2107267896945, 2231113169952, 2598584422660],#[1218962104152, 2238546139648, 2614230222477, 3134549146312, 3995696987865, 4634782040637, 5175052434813, 7031854412101]⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
def inside : List ℕ := [23,19,17,13]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
def outside : List ℕ := [41,37,31,29]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
def small : List ℕ := [11,7,5,3]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
def ps := outside ++ inside
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
theorem certified : datum.good := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
theorem price_one : datum.cost 1 ≤ 252041/1000 := by decide +kernel
end Proof35
end Second.Frames.Window
end
end

/- LoghatFrameMean -/
section
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_mean_bound (r : ShortBesselRow) (i : Fin 8) (power : ℕ) :
    (∑ ψ : DirichletCharacter ℂ (level (blockPrimes (shortBlockSet i))),
      ((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^power)≤
    ((level (blockPrimes (shortBlockSet i))).totient:ℝ)*(r.mean i power:ℝ) := by
  have hC : 0≤(r.C:ℝ) := by unfold C;push_cast;positivity
  have hH : 0≤(r.H:ℝ) := by unfold H;push_cast;positivity
  have h:=baseMoment_support (s:=blockPrimes (shortBlockSet i)) hC hH
    (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp)) power
  refine h.trans ?_
  have he : (∑ t∈(univ : Finset (blockPrimes (shortBlockSet i))).powerset,
      (supportMultiplicity t:ℝ)*((r.C:ℝ)+(r.H:ℝ)*log (level (blockPrimes t):ℝ))^power)=
      ∑ f∈supportData (blockPrimes (shortBlockSet i)),(f.2:ℝ)*((r.C:ℝ)+(r.H:ℝ)*log (f.1:ℝ))^power := by
    unfold supportData
    rw [sum_image (short_support_injective i)]
  rw [he,short_support_image]
  have hl : ∑ f∈(shortBlockAt i).conductors.toFinset,(f.2:ℝ)*((r.C:ℝ)+(r.H:ℝ)*log (f.1:ℝ))^power≤
      ∑ f∈(shortBlockAt i).conductors.toFinset,(f.2:ℝ)*((r.C:ℝ)+(r.H:ℝ)*(shortLog f.1:ℝ))^power := by
    apply sum_le_sum
    intro f hf
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (add_nonneg hC (mul_nonneg hH (log_natCast_nonneg _))) _ power
    exact add_le_add_right (mul_le_mul_of_nonneg_left (short_log_read (short_conductors_pos i f (List.mem_toFinset.mp hf))) hH) _
  refine hl.trans_eq ?_
  unfold mean
  dsimp only
  rw [short_conductors_count,Rat.cast_div,short_cast_map_sum]
  push_cast
  rw [List.sum_toFinset _ (short_conductors_nodup i)]
  have hpos : 0<(level (blockPrimes (shortBlockSet i))).totient := Nat.totient_pos.mpr (level_pos (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp)))
  field_simp [show ((level (blockPrimes (shortBlockSet i))).totient:ℝ)≠0 by exact_mod_cast hpos.ne']
end
end Second.Frames
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_blockMoment_read (r : ShortBesselRow) (hr : r.good) (power : ℕ) (hp : power=2∨power=4) (t : Finset shortBase) :
    (∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^power)≤
      ((level (blockPrimes t)).totient:ℝ)*(shortBlockMoment r power t)^2 := by
  have hB : 0≤(r.C:ℝ) := by unfold C;push_cast;positivity
  have hJ : 0≤(r.H:ℝ) := by unfold H;push_cast;positivity
  have hk : 0< level (blockPrimes t) := level_pos (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp))
  have hφ : 0<((level (blockPrimes t)).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  by_cases h₃ : (⟨3,by simp [shortBase]⟩ : shortBase)∈t
  · have ht : t∈((univ : Finset shortBase).powerset.filter fun s=>(⟨3,by simp [shortBase]⟩ : shortBase)∈s):=mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h₃⟩
    rw [shortBlockSet_all] at ht
    obtain ⟨i,_,rfl⟩:=mem_image.mp ht
    have h :=short_mean_bound r i power
    have hsum : 0≤∑ ψ : DirichletCharacter ℂ (level (blockPrimes (shortBlockSet i))),((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^power := by
      exact sum_nonneg fun _ _=>pow_nonneg (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _))) _
    have hm : 0≤(r.mean i power:ℝ) := nonneg_of_mul_nonneg_right (hsum.trans h) hφ
    have hroot : √(r.mean i power:ℝ)≤ shortBlockMoment r power (shortBlockSet i) := by
      unfold shortBlockMoment
      rw [ite_eq_left h₃,shortBlockKey_read]
      rcases hp with rfl|rfl
      · simp only [ite_true];exact r.moment2_read hr i hm
      · simp only [show (4:ℕ)≠2 by decide,ite_false];exact r.moment4_read hr i hm
    have hsq :=pow_le_pow_left₀ (sqrt_nonneg _) hroot 2
    rw [sq_sqrt hm] at hsq
    exact h.trans (mul_le_mul_of_nonneg_left hsq hφ.le)
  · have hlev : level (blockPrimes t)≤1155 := by
      have h:=block_level_dvd t
      rw [shortBase_level] at h
      exact Nat.le_of_dvd (by decide) h
    have hsum : (∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),((r.C:ℝ)+(r.H:ℝ)*log (ψ.conductor:ℝ))^power)≤
        (∑ _ψ : DirichletCharacter ℂ (level (blockPrimes t)),((r.C:ℝ)+(r.H:ℝ)*log 1155)^power) := by
      apply sum_le_sum
      intro ψ hψ
      have hc :=Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level hk
      have hcl :=(Nat.le_of_dvd hk ψ.conductor_dvd_level).trans hlev
      have hlog:=log_le_log (by exact_mod_cast hc) (by exact_mod_cast hcl : (ψ.conductor:ℝ)≤1155)
      exact pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _))) (add_le_add_right (mul_le_mul_of_nonneg_left hlog hJ) _) _
    refine hsum.trans_eq ?_
    let : NeZero (level (blockPrimes t)):=⟨hk.ne'⟩
    rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    unfold shortBlockMoment
    rw [ite_eq_right h₃]
    rcases hp with rfl|rfl <;> norm_num
    ring_nf
    simp
end
end Second.Frames
end

/- LoghatFrameCost -/
section
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rawBlockCost {s : Finset ℕ} (J σ β w : ℝ) (R₂ R₄ : Finset s→ℝ) (l : ℕ) : ℝ :=
  ∑ t∈ (univ : Finset s).powerset,blockWeight t*((level (blockPrimes t)).totient:ℝ)*
    (√(σ+β*exp w/((level (blockPrimes t):ℝ)*l)))*middleP J (R₂ t) (R₄ t) (log l)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem rawBlock_eq {s : Finset ℕ} (J σ β w : ℝ) (R₂ R₄ : Finset s → ℝ) (l : ℕ) :
    fullBlockCost J σ β w R₂ R₄ l = 2.42 * rawBlockCost J σ β w R₂ R₄ l := by
  unfold fullBlockCost rawBlockCost
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_moment_floor (r : ShortBesselRow) (h : r.good) (t : Finset shortBase) :
    2*(r.H:ℝ) ≤ shortBlockMoment r 2 t := by
  unfold shortBlockMoment
  simp only [ite_true]
  split
  · exact_mod_cast h.2.2.1 _
  norm_num
  have hH : 0 ≤ (r.H:ℝ) := by unfold H; push_cast; positivity
  exact le_add_of_le_of_nonneg (by exact_mod_cast h.2.1)
    (mul_nonneg hH (log_nonneg (by norm_num)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_cost_blocks (r : ShortBesselRow) (l : ℕ) :
    rawBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) (r.endLog:ℝ) (shortBlockMoment r 2) (shortBlockMoment r 4) l=
    ∑ i : Fin 8,((shortBlockAt i).weight:ℝ)*
      √((r.S:ℝ)+(r.T:ℝ)*exp (r.endLog:ℝ)/(((shortBlockAt i).k:ℕ)*l))*
      middleP (r.H:ℝ) (r.R2 i:ℝ) (r.R4 i:ℝ) (log l) := by
  unfold rawBlockCost
  rw [←sum_filter_add_sum_filter_not (s:=(univ : Finset shortBase).powerset) (p:=fun t=>(⟨3,by simp [shortBase]⟩ : shortBase)∈t)]
  have hz : (∑ t∈(univ : Finset shortBase).powerset.filter (fun t=>(⟨3,by simp [shortBase]⟩ : shortBase)∉t),
      blockWeight t*((level (blockPrimes t)).totient:ℝ)*√((r.S:ℝ)+(r.T:ℝ)*exp (r.endLog:ℝ)/((level (blockPrimes t):ℝ)*l))*
        middleP (r.H:ℝ) (shortBlockMoment r 2 t) (shortBlockMoment r 4 t) (log l))=0 := by
    apply sum_eq_zero
    intro t ht
    rw [shortBlock_zero (mem_filter.mp ht).2]
    simp
  rw [hz,add_zero,shortBlockSet_all,sum_image shortBlockSet_injective.injOn]
  apply sum_congr rfl
  intro i hi
  rw [short_block_coeff,shortBlockSet_level]
  simp only [shortBlockMoment,ite_eq_left (shortBlockSet_three i),shortBlockKey_read,ite_true,show (4:ℕ)≠2 by decide,ite_false]
end
end Second.Frames
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
open SpectralChen.Resolvent.Finite (prec prec_pos)
open SpectralChen.Intervals.Rows.Ordered
variable (r : ShortBesselRow)
set_option maxHeartbeats 2000000 in
theorem short_wave_read (h : r.good) : exp (r.endLog:ℝ) ≤ (r.wave:ℝ) := by
  unfold endLog wave
  push_cast
  exact (exp_lt_integer (by decide : 0 < 64) h.2.2.2).le
set_option maxHeartbeats 2000000 in
theorem short_middleP_read (i : Fin 8) (l : ℕ) (hl : 0< l)
    (hvar : (r.R2 i)^2≤ r.R4 i) :
    middleP (r.H:ℝ) (r.R2 i:ℝ) (r.R4 i:ℝ) (log l)≤
      ((259*(r.R4 i+2*r.R2 i*(r.H*shortLog l)+(r.H*shortLog l)^2)+1296*r.H*(r.R2 i+r.H*shortLog l)+1884*r.H^2)/1000:ℚ) := by
  let J:ℝ:=r.H
  let A:ℝ:=r.R2 i
  let B:ℝ:=r.R4 i
  let x:=J*log l
  let y:=J*(shortLog l:ℝ)
  have hJ : 0≤ J := by unfold J H;push_cast;positivity
  have hA : 0≤ A := by unfold A R2;push_cast;positivity
  have hx : 0≤ x := mul_nonneg hJ (log_natCast_nonneg _)
  have hxy : x≤ y := mul_le_mul_of_nonneg_left (short_log_read hl) hJ
  have hvar' : A^2≤ B := by unfold A B;exact_mod_cast hvar
  have hp : x^2≤ y^2 := pow_le_pow_left₀ hx hxy 2
  unfold middleP Moment.price
  rw [max_eq_right (sub_nonneg.mpr hvar')]
  change 0.259*(A+x)^2+1.296*(A+x)*J+1.884*J^2+0.259*(B-A^2)≤_
  push_cast
  change _≤(259*(B+2*A*y+y^2)+1296*J*(A+y)+1884*J^2)/1000
  nlinarith only [hp,mul_le_mul_of_nonneg_left hxy hA,mul_le_mul_of_nonneg_left hxy hJ]
set_option maxHeartbeats 2000000 in
theorem short_cost_read (h : r.good) (hvar : ∀ i : Fin 8,(r.R2 i)^2≤ r.R4 i) {l : ℕ} (hl : 0< l) :
    rawBlockCost (r.H:ℝ) (r.S:ℝ) (r.T:ℝ) (r.endLog:ℝ) (shortBlockMoment r 2) (shortBlockMoment r 4) l≤(r.cost l:ℝ) := by
  rw [short_cost_blocks]
  have hJ : 0≤(r.H:ℝ) := by unfold H;push_cast;positivity
  have hσ : 0≤(r.S:ℝ) := by unfold S;push_cast;positivity
  have hβ : 0≤(r.T:ℝ) := by unfold T;push_cast;positivity
  have hW :=short_wave_read r h
  have hsum : (∑ i : Fin 8,((shortBlockAt i).weight:ℝ)*
      √((r.S:ℝ)+(r.T:ℝ)*exp (r.endLog:ℝ)/(((shortBlockAt i).k:ℕ)*l))*
      middleP (r.H:ℝ) (r.R2 i:ℝ) (r.R4 i:ℝ) (log l))≤∑ i : Fin 8,(r.costTerm l i:ℝ) := by
    apply sum_le_sum
    intro i hi
    have hk : 0<(shortBlockAt i).k := by fin_cases i <;> decide +kernel
    have hw0 : 0≤((shortBlockAt i).weight:ℝ) := by unfold ShortBlock.weight;push_cast;positivity
    have hA : 0≤(r.R2 i:ℝ) := by unfold R2;push_cast;positivity
    have hP :=middleP_nonneg (R₄:=(r.R4 i:ℝ)) hJ hA (log_natCast_nonneg l)
    have hroot : √((r.S:ℝ)+(r.T:ℝ)*exp (r.endLog:ℝ)/(((shortBlockAt i).k:ℕ)*l))≤
        (shortRootUp (r.S+r.T*r.wave/(l*(shortBlockAt i).k)):ℝ) := by
      have hh : (r.S:ℝ)+(r.T:ℝ)*exp (r.endLog:ℝ)/(((shortBlockAt i).k:ℕ)*l)≤
          (r.S:ℝ)+(r.T:ℝ)*(r.wave:ℝ)/(l*(shortBlockAt i).k) := by
        rw [mul_comm (l:ℝ)]
        exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hβ) (by positivity)) _
      refine (sqrt_le_sqrt hh).trans ?_
      have hpos : 0≤((r.S+r.T*r.wave/(l*(shortBlockAt i).k):ℚ):ℝ) := by
        push_cast
        exact add_nonneg hσ (div_nonneg (mul_nonneg hβ ((exp_pos _).le.trans hW)) (by positivity))
      have hread:=shortRootUp_read hpos
      push_cast at hread
      exact hread
    have hpoly :=short_middleP_read r i l hl (hvar i)
    push_cast at hpoly
    unfold costTerm
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left hroot hw0) hpoly hP (mul_nonneg hw0 ((sqrt_nonneg _).trans hroot))
  refine hsum.trans ?_
  unfold cost
  have h :=shortUp_read (((List.finRange 8).map (r.costTerm l)).sum)
  push_cast at h
  simp only [List.map_map] at h
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at h
  exact h
end
end Second.Frames
end

/- WideRanges -/
section
noncomputable section
namespace ChenLoghat.WindowWide.Space
open Real Finset SignedReflection.Reciprocal.Small SpectralChen.Intervals.Rows.Ordered
lemma interval_low {u n k : ℕ} (hn : 2^k ≤ n) (h : 64*hiLog n k ≤ u*Grid.scale) :
    (n:ℝ) ≤ exp ((u:ℝ)/64) := by
  have hp : 0 < n := (Nat.two_pow_pos k).trans_le hn
  rw [← log_le_iff_le_exp (by positivity)]
  refine (log_hi hn).trans ?_
  rw [div_le_div_iff₀ Grid.scale_pos (by norm_num),mul_comm]
  exact_mod_cast h
lemma interval_high {u n k : ℕ} (hp : 0 < n) (hn : n ≤ 2^k)
    (h : u*Grid.scale < 64*loLog n k) :
    exp ((u:ℝ)/64) < n := by
  rw [← lt_log_iff_exp_lt (by positivity)]
  refine lt_of_lt_of_le ?_ (log_lo hp hn)
  rw [div_lt_div_iff₀ (by norm_num) Grid.scale_pos,mul_comm _ (64:ℝ)]
  exact_mod_cast h
theorem at35 : 19438 ≤ exp (632/64) ∧ exp (632/64) < 19439 := by
  have hl := interval_low (u:=632) (n:=19438) (k:=14) (by decide) (by decide +kernel)
  have hu := interval_high (u:=632) (n:=19439) (k:=15) (by decide) (by decide) (by decide +kernel)
  exact_mod_cast And.intro hl hu
lemma lower35 : 27 ≤ exp (53/16) := by
  have hl := interval_low (u:=212) (n:=27) (k:=4) (by decide) (by decide +kernel)
  norm_num at hl ⊢
  exact hl
theorem floor35 : ⌊exp (632/64)⌋₊ = 19438 := by
  exact (Nat.floor_eq_iff (exp_pos _).le).mpr (by norm_num; simpa only [show (632:ℝ)/64 = 79/8 by norm_num] using at35)
theorem short35 (N : ℕ) : ∀ q ∈ Blend.shortPrimes N (53/16) (632/64),
    q.Prime ∧ 28 ≤ q ∧ q < 19439 := by
  intro q hq
  obtain ⟨hn,hh,_⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hz⟩ := mem_filter.mp hn
  have hu := (log_le_iff_le_exp (by exact_mod_cast hp.pos : 0 < (q:ℝ))).mp hh
  have hl : 27 < q := by exact_mod_cast lower35.trans_lt hz
  exact ⟨hp,hl,by exact_mod_cast hu.trans_lt at35.2⟩
end ChenLoghat.WindowWide.Space
end
end

/- WideMoment -/
section
noncomputable section
namespace ChenLoghat.WindowWide.Bill
open MeasureTheory Real Filter Set SpectralChen.Intervals.Rows.Ordered
def density (C J t : ℝ) := Moment.major C J t ^ 4 / (16+t^2)
lemma density_cont (C J : ℝ) : Continuous (density C J) :=
  ((Moment.major_continuous C J).pow _).div (by fun_prop) (fun _ => by positivity)
lemma density_pos (C J t : ℝ) : 0 ≤ density C J t := by
  unfold density
  positivity
variable {C J : ℝ}
lemma upper_cont {x : ℝ} (h : 0 < x) : ContinuousAt upper x := by
  have ht (c : ℝ) (k : ℕ) : ContinuousAt (fun t => c/t^k) x :=
    continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero k h.ne')
  exact ((((ht 1 2).add (ht 8 3)).add (ht 96 4)).sub (ht 1024 5)).add (ht 2048 6)
lemma half_interval (hJ : 0 ≤ J) (hC : 0 ≤ C) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in 0..T, density C J t) ≤ tail C J 0 := by
  have hc : ContinuousOn (fun t => (V C J t)^4 * upper (4+t)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    intro t ht
    have hz : 0 < 4+t := by linarith only [ht.1]
    apply ContinuousAt.continuousWithinAt
    have h₀ : ContinuousAt (fun u => (4:ℝ)+u) t := continuousAt_const.add continuousAt_id
    have h₁ : ContinuousAt (V C J) t :=
      continuousAt_const.add (continuousAt_const.mul (h₀.log hz.ne'))
    exact (h₁.pow _).mul ((upper_cont hz).comp h₀)
  have hp : (∫ t in 0..T, (V C J t)^4 * upper (4+t)) = -tail C J T - -tail C J 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => tail_deriv C J ?_)
      hc.intervalIntegrable
    rw [uIcc_of_le hT] at ht
    exact ht.1
  refine le_trans (intervalIntegral.integral_mono_on hT
    ((density_cont C J).intervalIntegrable _ _) hc.intervalIntegrable (fun t ht => ?_))
    (hp.trans_le (by linarith only [tail_pos hJ hC hT]))
  rw [density,Moment.major,abs_of_nonneg ht.1,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (upper_le ht.1) (by positivity)
lemma half_integral (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    IntegrableOn (density C J) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), density C J t) ≤ tail C J 0 := by
  have hi : IntegrableOn (density C J) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (tail C J 0) 0
      (fun i => ((density_cont C J).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (density_pos _ _ _)]
    exact half_interval hJ hC hT
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hT => half_interval hJ hC hT)⟩
theorem moment (hJ : 0 ≤ J) (hC : 2*J ≤ C) :
    Integrable (density C J) ∧
    3 * (∫ t, density C J t) ≤ (2*π) * (2.42*Moment.price C J)^2 := by
  obtain ⟨hi,hb⟩ := half_integral hJ (by linarith : 0 ≤ C)
  let g := (Ioi 0).indicator (density C J)
  have hg : Integrable g := hi.integrable_indicator measurableSet_Ioi
  obtain ⟨hn,he⟩ := Moment.reflect_integral hg
  have eq : (fun t => g t + g (-t)) =ᵐ[volume] density C J := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from ae_iff.mpr (by simp)] with t ht
    rcases lt_or_gt_of_ne ht with h|h
    · simp [g,h.not_gt,neg_pos.mpr h,density,Moment.major,abs_neg]
    · simp [g,h,not_lt.mpr (neg_nonpos.mpr h.le)]
  refine ⟨(hg.add hn).congr eq,?_⟩
  rw [← integral_congr_ae eq,integral_add hg hn,he,show g = (Ioi 0).indicator (density C J) from rfl,
    integral_indicator measurableSet_Ioi]
  linarith only [hb,tail_price hJ hC]
end ChenLoghat.WindowWide.Bill
end
end

/- WideHolder -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real MeasureTheory FourierTransform SpectralChen.Intervals.Rows.Ordered
variable {b C J : ℝ}
lemma freq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ t, g (freq t) = (2*π) • ∫ t, g t := by
  unfold freq
  rw [Measure.integral_comp_mul_left,inv_neg,abs_neg,one_div,inv_inv,abs_of_pos (by positivity)]
lemma freq_weight (t : ℝ) : (2*π*freq t)^2 = t^2 := by
  rw [freq]
  have := Real.pi_pos
  field_simp
def spectralNorm (b t : ℝ) := ‖𝓕 (input b) (freq t)‖
def mixedCost (b C J t : ℝ) := Moment.major C J t ^ 2 * spectralNorm b t
lemma mixed_continuous (b C J : ℝ) : Continuous (mixedCost b C J) :=
  ((Moment.major_continuous C J).pow _).mul
    (((cont_fourier (input_joined b).integrable).comp
      (show Continuous freq by unfold freq; fun_prop)).norm)
private lemma scaled_Young (P W x y : ℝ) (hw : 0 < W) :
    6*P*(x^2*y) ≤ P^2*(W*y^2) + 9*(x^4/W) := by
  field_simp
  nlinarith only [sq_nonneg (P*W*y-3*x^2)]
lemma cost_le (b C J P t : ℝ) :
    6*P*mixedCost b C J t ≤ P^2*spectrum b (freq t) + 9*Bill.density C J t := by
  rw [mixedCost,spectrum,freq_weight,Bill.density]
  exact scaled_Young _ _ _ _ (by positivity)
private lemma final_price {P x A D : ℝ} (hP : 0 < P) (h : 6*P*x ≤ P^2*(2*π*A) + 9*D)
    (ha : A ≤ 3) (hd : 3*D ≤ 2*π*P^2) :
    (1/(2*π))*x ≤ P := by
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 6*P)
  linarith only [h,hd,mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*π*P^2 by positivity)]
theorem mixed_cost (hb : 25/12 ≤ b) (hJ : 0 ≤ J) (hC : 2*J ≤ C) :
    Integrable (mixedCost b C J) ∧
    (1/(2*π))*(∫ t, mixedCost b C J t) ≤ 2.42*Moment.price C J := by
  by_cases hz : C = 0
  · have hj : J = 0 := by linarith
    subst C J
    unfold mixedCost
    simp [Moment.major,Moment.price]
  have hc : 0 < C := lt_of_le_of_ne (by linarith) (Ne.symm hz)
  let P := 2.42*Moment.price C J
  have hP : 0 < P := by unfold P Moment.price; positivity
  obtain ⟨hf,h₁⟩ := spectrum_budget hb
  obtain ⟨hd,h₂⟩ := Bill.moment hJ hC
  have hi : Integrable (fun t => spectrum b (freq t)) :=
    hf.comp_mul_left' (neg_ne_zero.mpr (by positivity : (1/(2*π)) ≠ 0))
  have hi' := (hi.const_mul (P^2)).add (hd.const_mul 9)
  have hi'' : Integrable (fun t => 6*P*mixedCost b C J t) := by
    apply hi'.mono' (continuous_const.mul (mixed_continuous _ _ _)).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun t => ?_
    have hx : 0 ≤ 6*P*mixedCost b C J t := mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (norm_nonneg _))
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg hx]
    exact cost_le _ _ _ _ _
  have h₃ := integral_mono hi'' hi' (cost_le b C J P)
  rw [integral_const_mul,integral_add' (hi.const_mul _) (hd.const_mul _),integral_const_mul,
    integral_const_mul,freq_integral,smul_eq_mul] at h₃
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : 6*P ≠ 0))
    (mixedCost b C J)).mp hi'', final_price hP h₃ h₁ h₂⟩
end ChenLoghat.WindowWide
end
end

/- WideEnergy -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real MeasureTheory FourierTransform SpectralChen.Intervals.Rows.Ordered
variable {b : ℝ} {N n : ℕ}
theorem kernel_energy {b : ℝ} {N : ℕ} {C J : ℝ}
    (hb : 25/12 ≤ b) (hN : 0<N) (hJ : 0 ≤ J) (hC : 2*J ≤ C) :
    Integrable (fun τ => Moment.major C J τ ^ 2 * ‖transform b N τ‖) ∧
    ((1/(2*π))*∫ τ, Moment.major C J τ ^ 2 * ‖transform b N τ‖) ≤
      √(N:ℝ)*2.42*Moment.price C J := by
  have he (τ : ℝ) : Moment.major C J τ ^ 2 * ‖transform b N τ‖ =
      √(N:ℝ) * mixedCost b C J τ := by
    rw [norm_transform b hN,mul_left_comm]
    rfl
  obtain ⟨hi,hp⟩ := mixed_cost hb hJ hC
  simp_rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,mul_left_comm,mul_assoc (√(N:ℝ)) 2.42]
  exact mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
lemma input_fourier_integrable (hb : 25/12 ≤ b) : Integrable (𝓕 (input b)) := by
  have hi := (mixed_cost hb (show (0:ℝ) ≤ 0 by norm_num) (show (2:ℝ)*0 ≤ 1 by norm_num)).1
  have hh : Integrable (fun t => ‖𝓕 (input b) (freq t)‖) := by
    unfold mixedCost at hi
    simpa [Moment.major,spectralNorm] using hi
  exact (integrable_norm_iff (cont_fourier (input_joined b).integrable).aestronglyMeasurable).mp
    ((integrable_comp_mul_left_iff (fun t => ‖𝓕 (input b) t‖)
      (neg_ne_zero.mpr (by positivity : (1/(2*π)) ≠ 0))).mp hh)
theorem wave_integrable (hb : 25/12 ≤ b) (hN : 0<N) (hn : 0<n) :
    Integrable (wave b N n) := by
  rw [wave_ret b hN hn]
  exact (ret_integrable (input_fourier_integrable hb) _).comp_mul_left'
    (neg_ne_zero.mpr (by positivity : (1/(2*π)) ≠ 0))
theorem inversion (hb : 25/12 ≤ b) (hN : 0<N) (hn : 0<n) :
    (1/(2*π) : ℝ) • (∫ τ, wave b N n τ) = (kernel b ((n:ℝ)/N) : ℂ) := by
  rw [wave_ret b hN hn,freq_integral,smul_smul,one_div,inv_mul_cancel₀
    (by positivity : 2*π ≠ 0),one_smul]
  exact ret_integral (input_fourier_integrable hb) (by positivity)
end ChenLoghat.WindowWide
end
end

/- LoghatFrameEnergy -/
section
namespace Second.Frames
theorem Board.response (c : Board) : Response c where
  inversion hN hn := ChenLoghat.WindowWide.inversion c.window.bmin.le hN hn
  wave_integrable hN hn := ChenLoghat.WindowWide.wave_integrable c.window.bmin.le hN hn
  kernel_energy hN hJ hC := ChenLoghat.WindowWide.kernel_energy c.window.bmin.le hN hJ hC
end Second.Frames
end
