import Mathlib
import Conjectures.TriangleLogSaving.SN13.Part2
import Conjectures.TriangleLogSaving.SN1V2

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

/-!
For N05b-v2 we use the signed, truncated waves of SN13.  A test against a
linear form on sequences permits a second application in the other argument
of the triangular sum. The small atoms also cover the zero multiplicity
correction, where a uniform pointwise estimate already suffices.
-/
abbrev SeqC := ℕ → ℂ

structure Band where
  N : ℕ
  X : ℝ
  L : ℝ
  η : ℝ
  A : ℝ
  B : ℝ
  Γ : Finset ℝ
  a : ℕ
  b : ℕ
  hN : 200 ≤ N
  hX : X = (N:ℝ)/2
  hL : L = log X
  hL4 : 4 ≤ L
  he : 0 < η
  he1 : η ≤ 1/4
  heX : 1 ≤ η*X
  hA : 10 ≤ A
  hLA : 12 ≤ log A
  hAB : A ≤ B
  hB : B ≤ √N
  hg : ∀ y, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y
  hcap : ((∑ y ∈ Γ, sn13ZnM y:ℕ):ℝ) ≤ √N/4
  hab : a ≤ b
  ha : X*(1-η) ≤ (a:ℝ)
  hb : (b:ℝ) ≤ X*(1+η)
  hI : Icc a b = (Icc 1 N).filter fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η)

def Band.I (p : Band) := Icc p.a p.b
def Band.D (p : Band) := sn13D p.I p.N
def mass (p : Band) (f : SeqC) := ∑ n ∈ p.I, vonMangoldt n * ‖f n‖
def mask (j n : ℕ) : ℝ := if n ≤ j then 1 else 0
def wave (p : Band) (s : ℝ) (u : ℝ → ℂ) (n : ℕ) :=
  ∑ y ∈ p.Γ, u y * sn13P (s*y) ((n:ℝ)/p.X) / (√n:ℂ)
def sectionWave (p : Band) (s : ℝ) (u : ℝ → ℂ) (j : ℕ) (n : ℕ) :=
  (mask j n:ℂ) * wave p s u n
def small (p : Band) := √p.N * log p.N^2
def Atom (p : Band) (f : SeqC) :=
  mass p f ≤ small p ∨
  ∃ (s : ℝ) (u : ℝ → ℂ) (j : ℕ), (s = 1 ∨ s = -1) ∧
    (∀ y ∈ p.Γ, ‖u y‖ ≤ (sn13ZnM y:ℝ)) ∧ f = sectionWave p s u j

/-- Test against linear forms supported in the band. -/
def Cost (p : Band) (f : SeqC) (k : ℝ) :=
  ∀ (l : SeqC →ₗ[ℂ] ℂ) (R : ℝ), 0 ≤ R →
  (∀ f g : SeqC, (∀ n ∈ p.I, f n = g n) → l f = l g) →
  (∀ g, Atom p g → ‖l g‖ ≤ R) → ‖l f‖ ≤ k*R

variable {p : Band} {k t : ℝ} {f g : SeqC}

theorem Band.pos (p : Band) : 0 < (p.N:ℝ) := by have := p.hN; positivity
theorem Band.x (p : Band) : 4 ≤ p.X := by
  rw [p.hX]; linarith [show (200:ℝ) ≤ p.N by exact_mod_cast p.hN]
theorem Band.logs (p : Band) : 4 ≤ log p.N := by
  have := p.x
  exact (p.hL4.trans_eq p.hL).trans (log_le_log (by linarith) (by linarith [p.hX]))
theorem Band.inside (p : Band) {n : ℕ} (hn : n ∈ p.I) :
    p.X*(1-p.η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ p.X*(1+p.η) := by
  rw [Band.I,p.hI] at hn
  exact (mem_filter.mp hn).2

theorem Cost.add (h : Cost p f k) (h' : Cost p g t) : Cost p (f+g) (k+t) := by
  intro l R hr hl ha
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h l R hr hl ha) (h' l R hr hl ha))
theorem Cost.mono (h : Cost p f k) (ht : k ≤ t) : Cost p f t := by
  intro l R hr hl ha
  exact (h l R hr hl ha).trans (mul_le_mul_of_nonneg_right ht hr)
theorem Cost.congr (h : Cost p f k) (he : ∀ n ∈ p.I, g n = f n) : Cost p g k := by
  intro l R hr hl ha
  rw [hl g f he]
  exact h l R hr hl ha
theorem scaled {u : SeqC} (hk : 0 < k) (hu : Atom p ((k:ℂ)⁻¹ • u)) : Cost p u k := by
  intro l R hr hl ha
  have hh := ha _ hu
  rw [map_smul,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hk,inv_mul_le_iff₀ hk] at hh
  exact hh

theorem mask_var (p : Band) (j : ℕ) :
    |mask j p.b| + (∑ n ∈ Ico p.a p.b, |mask j n - mask j (n+1)|) ≤ 1 := by
  have hd (n : ℕ) : 0 ≤ mask j n - mask j (n+1) := by
    unfold mask
    split_ifs <;> norm_num
    omega
  simp_rw [abs_of_nonneg (hd _)]
  have hs := sum_Ico_sub (mask j) p.hab
  rw [sum_sub_distrib] at hs
  rw [sum_sub_distrib,abs_of_nonneg (show 0 ≤ mask j p.b by unfold mask; split <;> norm_num)]
  have hu : mask j p.a ≤ 1 := by unfold mask; split <;> norm_num
  linarith

end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

variable {p : Band} {s : ℝ} {u : ℝ → ℂ} {k : ℝ}

theorem cut_cost (hs : s = 1 ∨ s = -1) (j : ℕ)
    (hk : 0 < k) (hu : ∀ y ∈ p.Γ, ‖u y‖ ≤ k*sn13ZnM y) :
    Cost p (sectionWave p s u j) k := by
  apply scaled hk
  right
  refine ⟨s,fun y => (k:ℂ)⁻¹ * u y,j,hs,?_,?_⟩
  · intro y hy
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,inv_mul_le_iff₀ hk]
    exact hu y hy
  · funext n
    rw [Pi.smul_apply,smul_eq_mul,sectionWave,sectionWave, mul_left_comm,wave,wave,Finset.mul_sum]
    exact congrArg _ (sum_congr rfl fun y _ => by ring)

theorem fixed_cost (hs : s = 1 ∨ s = -1)
    (hu : ∀ y ∈ p.Γ, ‖u y‖ ≤ sn13ZnM y) : Cost p (wave p s u) 1 := by
  refine (cut_cost (p := p) (u := u) hs p.b zero_lt_one
    (fun y hy => by simpa using hu y hy)).congr ?_
  intro n hn
  simp [sectionWave,mask,(mem_Icc.mp hn).2]

def varying (p : Band) (s : ℝ) (v : ℕ → ℝ → ℂ) (n : ℕ) := wave p s (v n) n

/-- Recover the moving coefficient by summing backwards from the right endpoint. -/
theorem telescope (p : Band) (s : ℝ) (v : ℕ → ℝ → ℂ) (n : ℕ) (hn : n ∈ p.I) :
    varying p s v n = (sectionWave p s (v p.b) p.b +
      ∑ j ∈ Ico p.a p.b, sectionWave p s (v j - v (j+1)) j) n := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  let f (j : ℕ) := wave p s (v j) n
  have eq (j : ℕ) : sectionWave p s (v j - v (j+1)) j n =
      if n ≤ j then f j - f (j+1) else 0 := by
    by_cases h : n ≤ j
    · simp only [sectionWave,mask,ite_eq_left h,Complex.ofReal_one,one_mul,f,wave,
        Pi.sub_apply,sub_mul,sub_div,sum_sub_distrib]
    · simp [sectionWave,mask,h]
  simp only [Pi.add_apply, Finset.sum_apply]
  simp_rw [eq]
  have hf : (Ico p.a p.b).filter (fun j => n ≤ j) = Ico n p.b := by
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  rw [← sum_filter,hf,sum_sub_distrib]
  have hh := sum_Ico_sub f hb
  rw [sum_sub_distrib] at hh
  have he : sectionWave p s (v p.b) p.b n = f p.b := by simp [sectionWave,mask,hb,f]
  rw [he]
  change f n = _
  linear_combination hh

theorem variable_cost (hs : s = 1 ∨ s = -1) (v : ℕ → ℝ → ℂ)
    {t : ℝ} (ht : 0 < t) (hk : 0 < k)
    (he : ∀ y ∈ p.Γ, ‖v p.b y‖ ≤ k*sn13ZnM y)
    (hd : ∀ j ∈ Ico p.a p.b, ∀ y ∈ p.Γ,
        ‖v j y - v (j+1) y‖ ≤ t*sn13ZnM y) :
    Cost p (varying p s v) (k + ((p.b:ℝ)-p.a)*t) := by
  refine (Cost.add (cut_cost hs p.b hk he) ?_).congr (telescope p s v)
  intro l R hr hl hg
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (t*R) ?_).trans_eq ?_)
  · intro j hj
    exact cut_cost (p := p) (u := v j - v (j+1)) hs j ht (hd j hj) l R hr hl hg
  rw [nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub p.hab,mul_assoc]

end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

variable {p : Band} {C : ℝ}
def budget (p : Band) (C : ℝ) := (2*C+10^12)*(p.N:ℝ)*log p.N^9

theorem budget_pos (p : Band) (hc : 0 < C) : 0 < budget p C := by
  have := p.pos
  have hl : 0 < log p.N := by linarith [p.logs]
  unfold budget
  positivity

theorem atom_energy (Z : sn13ZnZ) (rh : RiemannHypothesis) (hc : 0 < C)
    (ht : sn13SN10Hyp C) {f : SeqC} (h : Atom p f) :
    (∫ r in sn13I, ‖sn13Z p.I (fun n => (vonMangoldt n:ℂ)*f n) r‖^2 * sn13W p.X r) ≤
      budget p C := by
  rcases h with h | ⟨s,u,j,hs,hu,rfl⟩
  · let g (n : ℕ) := (vonMangoldt n:ℂ)*f n
    have hz (r : ℝ) : ‖sn13Z p.I g r‖ ≤ small p := by
      refine (norm_sum_le _ _).trans (le_trans ?_ h)
      simp [g,mass,sn13Ern,abs_of_nonneg vonMangoldt_nonneg]
    have hi : IntegrableOn (sn13W p.X) sn13I := by
      simpa only [norm_one,one_pow,one_mul] using sn13Wint p.x (fun _ => (1:ℂ)) continuous_const
    have hl : 1 ≤ log p.N := by linarith [p.logs]
    have hx : log p.X ≤ log p.N := log_le_log (by linarith [p.x]) (by linarith [p.x,p.hX])
    have hn := p.pos
    calc
      _ ≤ ∫ r in sn13I, small p ^ 2 * sn13W p.X r := by
        apply setIntegral_mono_on (sn13Wint p.x _ (sn13Zc p.I g)) (hi.const_mul (small p ^ 2)) measurableSet_Icc
        intro r _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz r) 2) (sn13W0 p.x r).1
      _ ≤ small p^2 * (4*log p.N) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((sn13WIntLe p.x).trans (by gcongr)) (sq_nonneg _)
      _ = 4 * (p.N:ℝ) * log p.N^5 := by rw [small,mul_pow,sq_sqrt hn.le]; ring
      _ ≤ budget p C := by
        unfold budget
        gcongr
        all_goals linarith
  · have he := sn13TermEnergy Z rh p.Γ hc ht p.hN p.hX p.hA p.hLA p.hAB p.hB p.he
      p.he1 p.heX p.hg p.hcap p.I p.hI p.a p.b rfl p.ha p.hab p.hb u hu s hs (mask j) (mask_var p j)
    simpa only [one_pow,mul_one,budget,sectionWave,wave] using he

theorem flipD (p : Band) (f g : SeqC) : p.D f g = p.D g f := by
  unfold Band.D sn13D
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm j i,mul_comm (vonMangoldt j) (vonMangoldt i)]
  split <;> ring

def row (p : Band) (f : SeqC) : SeqC →ₗ[ℂ] ℂ where
  toFun := p.D f
  map_add' := by
    intro u v
    simp only [Band.D,sn13D,← sum_add_distrib, Pi.add_apply]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split <;> ring
  map_smul' := by
    intro z u
    simp only [Band.D,sn13D,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    split <;> ring

theorem row_congr (p : Band) (f u v : SeqC) (h : ∀ n ∈ p.I, u n = v n) :
    row p f u = row p f v := by
  change p.D f u = p.D f v
  unfold Band.D sn13D
  refine sum_congr rfl fun _ _ => sum_congr rfl fun i hi => ?_
  rw [h i hi]

theorem bilinear (Z : sn13ZnZ) (rh : RiemannHypothesis) (hc : 0 < C)
    (ht : sn13SN10Hyp C) {f g : SeqC} {k t : ℝ} (hk : 0 ≤ k)
    (hf : Cost p f k) (hg : Cost p g t) : ‖p.D f g‖ ≤ t*(k*(3*budget p C)) := by
  have hp := budget_pos p hc
  apply hg (row p f) _ (by positivity) (row_congr p f)
  intro x hx
  change ‖p.D f x‖ ≤ _
  rw [flipD]
  apply hf (row p x) _ (by positivity) (row_congr p x)
  intro y hy
  have he := sn13D_le_of_energy p.hN p.hX p.I x y (sqrt_pos_of_pos hp) (sqrt_pos_of_pos hp)
    ((atom_energy Z rh hc ht hx).trans_eq (sq_sqrt hp.le).symm)
    ((atom_energy Z rh hc ht hy).trans_eq (sq_sqrt hp.le).symm)
  rw [mul_assoc,mul_self_sqrt hp.le] at he
  exact he

end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

variable {p : Band}

def u (p : Band) (n : ℕ) := log ((n:ℝ)/p.X)
def stepH (p : Band) := 2*π/p.L
def ν (p : Band) (c y : ℝ) := stepH p * ((⌊y/stepH p-c+1/2⌋:ℝ)+c)-y

theorem Band.lower (p : Band) {n : ℕ} (hn : n ∈ p.I) : (p.N:ℝ)/4 ≤ n := by
  nlinarith [p.hX,p.x,p.he1,(p.inside hn).1]

theorem Band.width (p : Band) : (p.b:ℝ)-p.a ≤ p.N*p.η := by
  linarith [p.hb,p.ha,congrArg (fun t => t*p.η) p.hX]

theorem u_eq {n : ℕ} (h : n ∈ p.I) : u p n = log n - p.L := by
  have hx := p.x
  rw [u, log_div (by linarith [p.lower h,p.pos]) (by linarith),p.hL]

theorem u_bd {n : ℕ} (h : n ∈ p.I) : |u p n| ≤ 2*p.η := by
  obtain ⟨ha,hb⟩ := p.inside h
  have hx : 0 < p.X := by linarith [p.x]
  let x := (n:ℝ)/p.X
  have h1 : 1-p.η ≤ x := (le_div_iff₀ hx).mpr (by linarith)
  have h2 : x ≤ 1+p.η := (div_le_iff₀ hx).mpr (by linarith)
  have h3 : 0 < x := by linarith [p.he1]
  have h4 := log_le_sub_one_of_pos (inv_pos.mpr h3)
  rw [log_inv] at h4
  have h5 : x⁻¹ ≤ 1 + 2*p.η := by
    rw [inv_le_iff_one_le_mul₀ h3]
    nlinarith [p.he,p.he1]
  change |log x| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith [p.he,log_le_sub_one_of_pos h3]⟩

theorem u_diff {j : ℕ} (h : j ∈ Ico p.a p.b) : |u p j - u p (j+1)| ≤ 4/p.N := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp h
  have h1 : j ∈ p.I := mem_Icc.mpr ⟨ha,hb.le⟩
  have h2 : j+1 ∈ p.I := mem_Icc.mpr ⟨by omega,hb⟩
  have hn := p.pos
  have hj : 0 < (j:ℝ) := by linarith [p.lower h1]
  rw [u_eq h1,u_eq h2,sub_sub_sub_cancel_right,Nat.cast_add,Nat.cast_one,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (log_le_log hj (by linarith))),
    ← log_div (by positivity) hj.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hj.ne', add_sub_cancel_left, div_le_div_iff₀ hj hn]
  linarith [p.lower h1]

theorem pi_rate (p : Band) : |π / p.L| ≤ 1 := by
  have hl : 0 < p.L := by linarith [p.hL4]
  rw [abs_of_pos (by positivity),div_le_iff₀ hl]
  linarith [pi_lt_four,p.hL4]

theorem round_bd (p : Band) (c y : ℝ) : |ν p c y| ≤ 1 := by
  have hl : 0 < p.L := by linarith [p.hL4]
  have hh : 0 < stepH p := by unfold stepH; positivity
  have hu : stepH p ≤ 2 := by
    unfold stepH
    rw [div_le_iff₀ hl]
    linarith [pi_lt_four,p.hL4]
  let z := y/stepH p-c+1/2
  have h1 := mul_le_mul_of_nonneg_left (Int.floor_le z) hh.le
  have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one z) hh
  change |stepH p * ((⌊z⌋:ℝ)+c)-y| ≤ 1
  have hz : stepH p*z = y-stepH p*c+stepH p/2 := by
    unfold z
    field_simp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem e_add (x y : ℝ) : sn13E (x+y) = sn13E x * sn13E y := by
  simp [sn13E,mul_add,Complex.exp_add]

theorem e_lip (x y : ℝ) : ‖sn13E x-sn13E y‖ ≤ |x-y| := by
  have he : sn13E x-sn13E y = (sn13E (x-y)-1)*sn13E y := by
    rw [sub_mul,← e_add,sub_add_cancel,one_mul]
  rw [he,norm_mul,sn13En,mul_one,sn13E,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : |sin ((x-y)/2)| ≤ |(x-y)/2| := abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith

theorem sinc_int (z : ℝ) : sinc z = ∫ x in (0:ℝ)..1, cos (x*z) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [intervalIntegral.integral_comp_mul_right cos hz,integral_cos,sinc_of_ne_zero hz]
  simp [div_eq_mul_inv,mul_comm]

theorem sinc_lip (x y : ℝ) : |sinc x-sinc y| ≤ |x-y| := by
  rw [sinc_int,sinc_int, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |x-y|) ?_).trans_eq (by simp)
  intro r hr
  rw [Set.uIoc_of_le zero_le_one] at hr
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos hr.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hr.2


end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

variable {p : Band} {s : ℝ}

def taper (p : Band) (x : ℝ) := (sinc (π*x/p.L):ℂ)
def dev (p : Band) (r x : ℝ) := sn13E (r*x) - taper p x
def lead (p : Band) (s : ℝ) := varying p s fun n y => -(sn13ZnM y:ℂ) * taper p (u p n)
def steady (p : Band) (s : ℝ) := wave p s fun y => (sn13ZnM y:ℂ)*sn13E (s*(y*p.L))
def remWave (p : Band) (s c : ℝ) := varying p s fun n y =>
  -(sn13ZnM y:ℂ)*dev p (s*ν p c y) (u p n)

theorem taper_lip (p : Band) (x y : ℝ) : ‖taper p x-taper p y‖ ≤ |x-y| := by
  rw [taper,taper,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (sinc_lip _ _).trans ?_
  rw [show π*x/p.L-π*y/p.L = π/p.L*(x-y) by ring,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (pi_rate p)

theorem dev_lip {r : ℝ} (hr : |r| ≤ 1) (p : Band) (x y : ℝ) :
    ‖dev p r x-dev p r y‖ ≤ 2*|x-y| := by
  have he := e_lip (r*x) (r*y)
  rw [← mul_sub,abs_mul] at he
  have hf := he.trans (mul_le_of_le_one_left (abs_nonneg _) hr)
  unfold dev
  rw [sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hf (taper_lip p x y))

/-- The logarithmic coordinate changes by at most 4/N on each of at most Nη steps. -/
theorem smooth_cost {k : ℝ} (hk : 0 < k) (hs : s = 1 ∨ s = -1)
    (v : ℝ → ℝ → ℂ)
    (hv : ∀ y, ‖v y (u p p.b)‖ ≤ k)
    (hd : ∀ y x z, ‖v y x-v y z‖ ≤ 2*|x-z|) :
    Cost p (varying p s fun n y => -(sn13ZnM y:ℂ)*v y (u p n)) (k+8*p.η) := by
  have hn := p.pos
  apply Cost.mono (k := k + ((p.b:ℝ)-p.a)*(8/p.N))
  · apply variable_cost hs _ (by positivity) hk
    · intro y _
      rw [norm_mul,norm_neg,Complex.norm_natCast,mul_comm]
      gcongr
      exact hv y
    intro j hj y _
    rw [← mul_sub,norm_mul,norm_neg,Complex.norm_natCast,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (hd _ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (u_diff hj) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  apply add_le_add_right
  rw [← mul_div_assoc,div_le_iff₀ hn]
  linarith [p.width]

theorem lead_cost (p : Band) (hs : s = 1 ∨ s = -1) : Cost p (lead p s) 3 := by
  refine (smooth_cost (p := p) zero_lt_one hs (fun _ => taper p) ?_ ?_).mono (by linarith [p.he1])
  · intro _
    rw [taper,Complex.norm_real,Real.norm_eq_abs]
    apply abs_sinc_le_one
  intro _ x z
  linarith [taper_lip p x z,norm_nonneg (taper p x-taper p z)]

theorem steady_cost (p : Band) (hs : s = 1 ∨ s = -1) : Cost p (steady p s) 1 := by
  apply fixed_cost hs
  intro y _
  rw [norm_mul,sn13En,mul_one,Complex.norm_natCast]

theorem rem_cost (p : Band) (c : ℝ) (hs : s = 1 ∨ s = -1) :
    Cost p (remWave p s c) (12*p.η) := by
  have hr (y : ℝ) : |s*ν p c y| ≤ 1 := by
    rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num,one_mul]
    exact round_bd p c y
  have h0 := p.he
  refine (smooth_cost (p := p) (by positivity : 0 < 4*p.η) hs (fun y => dev p (s*ν p c y))
    ?_ (fun y => dev_lip (hr y) p)).mono (by linarith)
  intro y
  have h := dev_lip (hr y) p (u p p.b) 0
  rw [show dev p (s*ν p c y) 0 = 0 by simp [dev,sn13E,taper],sub_zero,sub_zero] at h
  linarith [u_bd (p := p) (n := p.b) (mem_Icc.mpr ⟨p.hab,le_rfl⟩)]

theorem Cost.twist {f : SeqC} {k : ℝ} (h : Cost p f k) (x : ℝ) :
    Cost p (sn13E x • f) k := by
  intro l R hr hl ha
  rw [map_smul,smul_eq_mul,norm_mul,sn13En,one_mul]
  exact h l R hr hl ha


end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section


def corr (p : Band) (c : ℝ) (n : ℕ) : ℂ :=
  ↑(2/(n:ℝ)*(∑ y ∈ p.Γ, (sn13ZnM y:ℝ)^2*(1-cos (ν p c y*log n))))

theorem mult_bd (Z : sn13ZnZ) (rh : RiemannHypothesis) (p : Band)
    (y : ℝ) (hy : y ∈ p.Γ) : (sn13ZnM y:ℝ) ≤ 12*log p.N := by
  have hn : (200:ℝ) ≤ p.N := by exact_mod_cast p.hN
  have hb := p.hB.trans (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have hh := sn13IntervalMult Z rh p.Γ p.hA p.hLA p.hAB hb p.hg
    (u := y-1) (v := y) (by linarith)
  rw [sub_sub_cancel,mul_one] at hh
  exact le_trans (single_le_sum (f := fun z => (sn13ZnM z:ℝ))
    (fun _ _ => by positivity) (mem_filter.mpr ⟨hy,by linarith,le_rfl⟩)) hh

theorem corr_bd (Z : sn13ZnZ) (rh : RiemannHypothesis) (p : Band) (c : ℝ)
    (n : ℕ) (hn : n ∈ p.I) : ‖corr p c n‖ ≤ (48*log p.N*√p.N)/p.N := by
  have hx := p.pos
  have hl : 0 < log p.N := by linarith [p.logs]
  have hj : 0 < (n:ℝ) := by linarith [p.lower hn]
  have hm := p.hcap
  rw [Nat.cast_sum] at hm
  rw [corr,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2/(n:ℝ))]
  have hd : 2/(n:ℝ) ≤ 8/p.N := (div_le_div_iff₀ hj hx).mpr (by linarith [p.lower hn])
  calc
    _ ≤ 8/(p.N:ℝ) * (∑ y ∈ p.Γ, 24*log p.N*(sn13ZnM y:ℝ)) := by
      refine mul_le_mul hd ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (abs_nonneg _) (by positivity)
      intro y hy
      have hm' := mult_bd Z rh p y hy
      have hb (x : ℝ) : |1-cos x| ≤ 2 := by
        exact abs_le.mpr ⟨by linarith [cos_le_one x],by linarith [neg_one_le_cos x]⟩
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) (sn13ZnM y))])
    _ ≤ 8/(p.N:ℝ) * (24*log p.N*(√p.N/4)) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by ring

theorem card_bd (p : Band) : (p.I.card:ℝ) ≤ 2*p.N*p.η := by
  have h : p.a ≤ p.b+1 := Nat.le_succ_of_le p.hab
  rw [Band.I,Nat.card_Icc,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
  have he := p.heX
  rw [p.hX] at he
  linarith [p.width]

theorem corr_cost (Z : sn13ZnZ) (rh : RiemannHypothesis) (p : Band) (c : ℝ) :
    Cost p (corr p c) (96*p.η) := by
  have he := p.he
  have hn := p.pos
  have hl : 0 < log p.N := by linarith [p.logs]
  have hmass : mass p (corr p c) ≤ 96*p.η * small p := by
    let t := (48*log p.N*√p.N)/p.N
    calc
      _ ≤ ∑ _n ∈ p.I, log p.N * t := by
        refine sum_le_sum fun n hi => mul_le_mul ?_ (corr_bd Z rh p c n hi) (norm_nonneg _) hl.le
        have hu := p.inside hi
        have hp : 0 < (n:ℝ) := by linarith [p.lower hi]
        have hN : (n:ℝ) ≤ p.N := by nlinarith [p.x,p.hX,p.he1]
        exact vonMangoldt_le_log.trans (log_le_log hp hN)
      _ ≤ (2*p.N*p.η)*(log p.N*t) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_bd p) (by unfold t; positivity)
      _ = _ := by unfold t small; field_simp; ring
  apply scaled (by positivity)
  left
  unfold mass
  have eq (n : ℕ) : vonMangoldt n * ‖(((↑(96*p.η) : ℂ)⁻¹) • corr p c) n‖ =
      (96*p.η)⁻¹ * (vonMangoldt n * ‖corr p c n‖) := by
    rw [Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 96*p.η),mul_left_comm]
  simp_rw [eq]
  rw [← Finset.mul_sum,inv_mul_le_iff₀ (by positivity)]
  exact hmass

end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

variable {p : Band}

def Δ (p : Band) (c : ℝ) (n : ℕ) : ℂ :=
  ↑(-2/√n * (∑ y ∈ p.Γ, (sn13ZnM y:ℝ) *
    (sn13E ((y+ν p c y)*log n)-sn13E (y*log n)).re)
  + 2/(n:ℝ) * (∑ y ∈ p.Γ, (sn13ZnM y:ℝ)^2*(1-cos (ν p c y*log n))))

/-- Freezing the rounded phases leaves only the modes 0 and ±1. -/
def model (p : Band) (c : ℝ) : SeqC :=
  (sn13E (2*π*c) • lead p 1 + sn13E (-(2*π*c)) • lead p (-1)) +
  (steady p 1 + steady p (-1))
def remAll (p : Band) (c : ℝ) : SeqC :=
  (sn13E (2*π*c) • remWave p 1 c + sn13E (-(2*π*c)) • remWave p (-1) c) + corr p c

theorem e_neg (x : ℝ) : sn13E (-x) = (starRingEnd ℂ) (sn13E x) := by
  simp [sn13E,← Complex.exp_conj]

theorem periodic (x : ℝ) (k : ℤ) : sn13E (x+2*π*k) = sn13E x := by
  rw [e_add]
  have hh : sn13E (2*π*k) = 1 := by
    unfold sn13E
    push_cast
    rw [show Complex.I * (2*(π:ℂ)*↑k) = (k:ℂ)*(2*π*Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hh,mul_one]

theorem shifted (c y : ℝ) {n : ℕ} (hn : n ∈ p.I) :
    sn13E ((y+ν p c y)*log n) =
      sn13E (2*π*c)*sn13E (y*u p n)*sn13E (ν p c y*u p n) := by
  let k : ℤ := ⌊y/stepH p-c+1/2⌋
  have hl : p.L ≠ 0 := by linarith [p.hL4]
  have hv : (y+ν p c y)*p.L = 2*π*c+2*π*k := by
    change (y+(2*π/p.L*((k:ℝ)+c)-y))*p.L = _
    field_simp
    ring
  rw [← e_add,← e_add,← periodic (2*π*c+y*u p n+ν p c y*u p n) k]
  congr 1
  rw [u_eq hn]
  linarith

theorem plain (y : ℝ) {n : ℕ} (hn : n ∈ p.I) :
    sn13E (y*log n) = sn13E (y*p.L)*sn13E (y*u p n) := by
  rw [← e_add,u_eq hn]
  congr 1
  ring

theorem twice_re (x z : ℝ) :
    (2:ℂ)*↑(sn13E x-sn13E z).re =
      sn13E x-sn13E z + (sn13E (-x)-sn13E (-z)) := by
  rw [e_neg,e_neg,← map_sub,Complex.add_conj]
  push_cast
  rfl

theorem complex_term (c y : ℝ) {n : ℕ} (hn : n ∈ p.I) :
    (2:ℂ)*↑(sn13E ((y+ν p c y)*log n)-sn13E (y*log n)).re =
    sn13E (2*π*c)*sn13E (y*u p n)*sn13E (ν p c y*u p n) -
      sn13E (y*p.L)*sn13E (y*u p n) +
    (sn13E (-(2*π*c))*sn13E (-(y*u p n))*sn13E (-(ν p c y*u p n)) -
      sn13E (-(y*p.L))*sn13E (-(y*u p n))) := by
  rw [twice_re,e_neg,e_neg,shifted c y hn,plain y hn]
  simp only [map_mul,← e_neg]

theorem delta_eq (c : ℝ) {n : ℕ} (hn : n ∈ p.I) :
    Δ p c n = (model p c + remAll p c) n := by
  unfold Δ
  rw [Complex.ofReal_add,Pi.add_apply,remAll,Pi.add_apply,← add_assoc]
  apply congrArg (· + corr p c n)
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_natCast,model,lead,steady,remWave,varying,wave,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hs (s : ℝ) : sn13P s ((n:ℝ)/p.X) = sn13E (s*u p n) := rfl
  simp only [hs,dev,one_mul,neg_mul]
  have h := complex_term c y hn
  linear_combination - (sn13ZnM y:ℂ) / (√n:ℂ) * h


end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

theorem model_cost (p : Band) (c : ℝ) : Cost p (model p c) 8 := by
  apply Cost.mono (((((lead_cost p (Or.inl rfl)).twist (2*π*c)).add
    ((lead_cost p (Or.inr rfl)).twist (-(2*π*c))))).add
      ((steady_cost p (Or.inl rfl)).add (steady_cost p (Or.inr rfl))))
  norm_num

theorem point_bd (Z : sn13ZnZ) (rh : RiemannHypothesis) {C : ℝ}
    (hc : 0 < C) (ht : sn13SN10Hyp C) (p : Band) (c : ℝ) :
    ‖p.D (Δ p c) (Δ p c) - p.D (model p c) (model p c)‖ ≤
       20000*p.η*budget p C := by
  have hη := p.he
  have hm := model_cost p c
  have hr : Cost p (remAll p c) (120*p.η) := by
    apply Cost.mono ((((rem_cost p c (Or.inl rfl)).twist (2*π*c)).add
      ((rem_cost p c (Or.inr rfl)).twist (-(2*π*c)))).add (corr_cost Z rh p c))
    linarith
  have hd : Cost p (Δ p c - model p c) (120*p.η) := by
    refine hr.congr fun n hn => ?_
    rw [Pi.sub_apply,delta_eq c hn,Pi.add_apply,add_sub_cancel_left]
  have hf : Cost p (Δ p c) 38 := by
    apply ((hm.add hr).congr (g := Δ p c) (fun _ => delta_eq c)).mono
    linarith [p.he1]
  have he : p.D (Δ p c) (Δ p c) - p.D (model p c) (model p c) =
      row p (Δ p c) (Δ p c - model p c) + row p (model p c) (Δ p c - model p c) := by
    rw [map_sub,map_sub]
    change _ = (p.D _ _ - p.D _ _) + (p.D _ _ - p.D _ _)
    rw [flipD p (Δ p c) (model p c)]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (bilinear Z rh hc ht (by norm_num) hf hd)
    (bilinear Z rh hc ht (by norm_num) hm hd)).trans ?_)
  have hp := budget_pos p hc
  linarith [mul_pos hη hp]

end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

def W := Set.Ico (0:ℝ) 1
def pair (f : ℝ → SeqC) (n m : ℕ) (c : ℝ) := f c n*f c m*sn13E (-4*π*c)

theorem Wfinite : volume W < ⊤ := measure_Ico_lt_top
theorem Wunit : volume.real W = 1 := by simp [W,volume_real_Ico]

theorem ν_meas (p : Band) (y : ℝ) : Measurable (fun c => ν p c y) := by
  have hm : Measurable (fun c : ℝ => y/stepH p-c+1/2) := by fun_prop
  have hf : Measurable (fun c : ℝ => (⌊y/stepH p-c+1/2⌋:ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp hm)
  exact (measurable_const.mul (hf.add measurable_id)).sub_const y

theorem delta_meas (p : Band) (n : ℕ) : Measurable (fun c => Δ p c n) := by
  unfold Δ sn13E
  have h := ν_meas p
  fun_prop

theorem delta_bdd (p : Band) (n : ℕ) : ∃ M : ℝ, ∀ c, ‖Δ p c n‖ ≤ M := by
  let a := ∑ y ∈ p.Γ, (sn13ZnM y:ℝ)*2
  let b := ∑ y ∈ p.Γ, (sn13ZnM y:ℝ)^2*2
  refine ⟨|-2/√n| * a + |2/(n:ℝ)| * b,fun c => ?_⟩
  rw [Δ,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (abs_nonneg _)
    intro y _
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _ |>.trans ?_) (by positivity)
    exact (norm_sub_le _ _).trans (by rw [sn13En,sn13En]; norm_num)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (abs_nonneg _)
  intro y _
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _ |>.trans (by simp; linarith [abs_cos_le_one (ν p c y*log n)] ) : |1 + -cos (ν p c y*log n)| ≤ 2)

theorem integrable_pair (p : Band) (n m : ℕ) : IntegrableOn (pair (Δ p) n m) W := by
  obtain ⟨A,ha⟩ := delta_bdd p n
  obtain ⟨B,hb⟩ := delta_bdd p m
  have hm : Measurable (pair (Δ p) n m) :=
    ((delta_meas p n).mul (delta_meas p m)).mul (by unfold sn13E; fun_prop)
  have hi : IntegrableOn (fun _ : ℝ => A*B) W := integrableOn_const Wfinite.ne
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards with c
  rw [pair,norm_mul,sn13En,mul_one,norm_mul]
  exact mul_le_mul (ha c) (hb c) (norm_nonneg _) ((norm_nonneg _).trans (ha c))

theorem model_int (p : Band) (n m : ℕ) : IntegrableOn (pair (model p) n m) W := by
  have h : Continuous (pair (model p) n m) := by
    unfold pair model
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sn13E]
    fun_prop
  exact h.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self


end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

def tone (k : ℕ) (c : ℝ) := sn13E (-(k:ℝ)*(2*π*c))

theorem tone_int (k : ℕ) (z : ℂ) : IntegrableOn (fun c => z*tone k c) W := by
  have h : Continuous (fun c => z*tone k c) := by unfold tone sn13E; fun_prop
  exact h.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

theorem tone_zero (k : ℕ) (hk : k ≠ 0) (z : ℂ) :
    (∫ c in W, z*tone k c) = 0 := by
  let w : ℂ := -(k:ℂ)*(2*π*Complex.I)
  have h0 : w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hk))
    (mul_ne_zero (by exact mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)) Complex.I_ne_zero)
  have hw : Complex.exp w = 1 := by
    simpa only [Int.cast_neg,Int.cast_natCast,w] using
      Complex.exp_int_mul_two_pi_mul_I (-(k:ℤ))
  have he (c : ℝ) : tone k c = Complex.exp (w*(c:ℂ)) := by
    unfold tone sn13E w
    push_cast
    congr 1
    ring
  rw [integral_const_mul,W,← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  rw [integral_exp_mul_complex h0]
  simp [hw]

theorem tone_pow (k : ℕ) (c : ℝ) : tone k c = sn13E (-(2*π*c))^k := by
  induction k with
  | zero => simp [tone,sn13E]
  | succ k ih =>
    rw [pow_succ,← ih]
    unfold tone
    rw [← e_add]
    congr 1
    push_cast
    ring

theorem mode_mul (a b d : ℂ) (c : ℝ) :
    (sn13E (2*π*c)*a+sn13E (-(2*π*c))*b+d) * sn13E (-(2*π*c)) =
      a+d*sn13E (-(2*π*c))+b*sn13E (-(2*π*c))^2 := by
  have h : sn13E (2*π*c)*sn13E (-(2*π*c)) = 1 := by
    rw [← e_add,add_neg_cancel]
    simp [sn13E]
  linear_combination a*h

/-- Twisting by mode −2 isolates the product of the two positive modes. -/
theorem extract (a b d A B D : ℂ) :
    (∫ c in W, (sn13E (2*π*c)*a+sn13E (-(2*π*c))*b+d) *
      (sn13E (2*π*c)*A+sn13E (-(2*π*c))*B+D)*sn13E (-4*π*c)) = a*A := by
  have eq (c : ℝ) :
      (sn13E (2*π*c)*a+sn13E (-(2*π*c))*b+d) *
      (sn13E (2*π*c)*A+sn13E (-(2*π*c))*B+D)*sn13E (-4*π*c) =
      a*A+(a*D+d*A)*tone 1 c+(a*B+b*A+d*D)*tone 2 c+
        (b*D+d*B)*tone 3 c+(b*B)*tone 4 c := by
    rw [show -4*π*c = -(2*π*c) + -(2*π*c) by ring,e_add,mul_mul_mul_comm,
      mode_mul,mode_mul]
    simp only [tone_pow]
    ring
  simp_rw [eq]
  have h0 : IntegrableOn (fun _ : ℝ => a*A) W := integrableOn_const Wfinite.ne
  have h1 : IntegrableOn (fun c => a*A+(a*D+d*A)*tone 1 c) W := h0.add (tone_int 1 (a*D+d*A))
  have h2 : IntegrableOn (fun c => a*A+(a*D+d*A)*tone 1 c+(a*B+b*A+d*D)*tone 2 c) W :=
    h1.add (tone_int 2 (a*B+b*A+d*D))
  have h3 : IntegrableOn (fun c => a*A+(a*D+d*A)*tone 1 c+(a*B+b*A+d*D)*tone 2 c+
      (b*D+d*B)*tone 3 c) W := h2.add (tone_int 3 (b*D+d*B))
  rw [integral_add h3 (tone_int 4 _),integral_add h2 (tone_int 3 _),
    integral_add h1 (tone_int 2 _),integral_add h0 (tone_int 1 _),
    setIntegral_const,Wunit,one_smul,tone_zero 1 (by decide),tone_zero 2 (by decide),
    tone_zero 3 (by decide),tone_zero 4 (by decide)]
  ring

theorem model_mean (p : Band) (n m : ℕ) :
    (∫ c in W, pair (model p) n m c) = lead p 1 n*lead p 1 m := by
  exact extract (lead p 1 n) (lead p (-1) n) (steady p 1 n+steady p (-1) n)
    (lead p 1 m) (lead p (-1) m) (steady p 1 m+steady p (-1) m)

end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section


def wide (p : Band) := (Icc 1 p.N).filter fun n : ℕ => p.X*(1-p.η) ≤ (n:ℝ)
def triangle (p : Band) (I : Finset ℕ) (h : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ p.N then h n m else 0
def wt (n m : ℕ) := (vonMangoldt n:ℂ)*(vonMangoldt m:ℂ)

theorem narrow (p : Band) (h : ℕ → ℕ → ℂ) :
    triangle p (wide p) h = triangle p p.I h := by
  have hs : p.I ⊆ wide p := by
    rw [Band.I,p.hI]
    intro n hn
    obtain ⟨hi,hl,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,hl⟩
  have hi (n m : ℕ) (hn : n ∈ wide p) (hm : m ∈ wide p) (ht : n+m ≤ p.N) : n ∈ p.I := by
    obtain ⟨hj,hl⟩ := mem_filter.mp hn
    have hu := (mem_filter.mp hm).2
    have hadd : (n:ℝ)+m ≤ p.N := by exact_mod_cast ht
    rw [Band.I,p.hI]
    exact mem_filter.mpr ⟨hj,hl,by linarith [p.hX]⟩
  unfold triangle
  symm
  trans ∑ n ∈ p.I, ∑ m ∈ wide p, if n+m ≤ p.N then h n m else 0
  · refine sum_congr rfl fun n hn => sum_subset hs fun m hm hno => ite_eq_right ?_
    exact fun ht => hno (hi m n hm (hs hn) (by omega))
  refine sum_subset hs fun n hn hno => sum_eq_zero fun m hm => ite_eq_right ?_
  exact fun ht => hno (hi n m hn hm ht)

theorem interchange (p : Band) (f : ℕ → ℕ → ℝ → ℂ)
    (hf : ∀ n m, IntegrableOn (f n m) W) :
    triangle p p.I (fun n m => ∫ c in W, f n m c) =
    ∫ c in W, triangle p p.I (fun n m => f n m c) := by
  let g (n m : ℕ) (c : ℝ) := if n+m ≤ p.N then f n m c else 0
  have hg (n m : ℕ) : IntegrableOn (g n m) W := by
    by_cases h : n+m ≤ p.N
    · simpa only [g,ite_eq_left h] using (show IntegrableOn (fun c => f n m c) W from hf n m)
    simp only [g,ite_eq_right h]
    exact integrableOn_zero
  have hr (n : ℕ) : IntegrableOn (fun c => ∑ m ∈ p.I, g n m c) W :=
    integrable_finsetSum _ fun m _ => hg n m
  unfold triangle
  rw [integral_finsetSum p.I (fun n _ => hr n)]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum p.I (fun m _ => hg n m)]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : n+m ≤ p.N <;> simp [g,h]

theorem tri_bd (Z : sn13ZnZ) (rh : RiemannHypothesis) {C : ℝ}
    (hc : 0 < C) (ht : sn13SN10Hyp C) (p : Band) :
    ‖triangle p (wide p) (fun n m => wt n m *
        ((∫ c in W, pair (Δ p) n m c)-lead p 1 n*lead p 1 m))‖ ≤
       20000*p.η*budget p C := by
  let f (n m : ℕ) (c : ℝ) := wt n m*(pair (Δ p) n m c-pair (model p) n m c)
  have hi (n m : ℕ) : IntegrableOn (f n m) W :=
    ((integrable_pair p n m).sub (model_int p n m)).const_mul _
  have he (n m : ℕ) :
      wt n m*((∫ c in W, pair (Δ p) n m c)-lead p 1 n*lead p 1 m) =
      ∫ c in W, f n m c := by
    unfold f
    rw [integral_const_mul,integral_sub (integrable_pair p n m) (model_int p n m),model_mean]
  rw [narrow]
  simp_rw [he]
  rw [interchange p f hi]
  refine (norm_setIntegral_le_of_norm_le_const (C := 20000*p.η*budget p C) Wfinite ?_).trans_eq
    (by rw [Wunit,mul_one])
  intro c _
  have hh : triangle p p.I (fun n m => f n m c) =
      (p.D (Δ p c) (Δ p c)-p.D (model p c) (model p c))*sn13E (-4*π*c) := by
    simp only [triangle,Band.D,sn13D,← sum_sub_distrib,Finset.sum_mul]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    unfold f pair wt
    rw [Complex.ofReal_mul]
    split <;> ring
  rw [hh,norm_mul,sn13En,mul_one]
  exact point_bd Z rh hc ht p c

end
end TriangleN05

namespace TriangleN05
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
noncomputable section

open Filter

-- The interval and growth lemmas are adapted from the community proof of SN13.
private lemma sn13I_eq {N : ℕ} {X η : ℝ} (hN : (N : ℝ) = 2 * X) (hx : 4 ≤ X)
    (he0 : 0 < η) (he : η ≤ 1 / 4) (hηX : 1 ≤ η * X) :
    let I := (Finset.Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η))
    let a₀ := ⌈X * (1 - η)⌉₊
    let b₀ := ⌊X * (1 + η)⌋₊
    1 ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ N ∧ I = Finset.Icc a₀ b₀ ∧
    X * (1 - η) ≤ (a₀ : ℝ) ∧ (b₀ : ℝ) ≤ X * (1 + η) := by
  intro I a₀ b₀
  have hlo : 1 ≤ X * (1 - η) := by nlinarith
  have hhi : X * (1 + η) ≤ (N : ℝ) := by nlinarith
  have ha1 : 1 ≤ a₀ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hbN : b₀ ≤ N := Nat.floor_le_of_le hhi
  have hab_real : X * (1 - η) + 2 ≤ X * (1 + η) := by nlinarith
  have hab : a₀ ≤ b₀ := by
    have ha_lt : (a₀ : ℝ) < X * (1 - η) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hb_gt : X * (1 + η) - 1 < (b₀ : ℝ) := Nat.sub_one_lt_floor (X * (1 + η))
    have hlt : (a₀ : ℝ) < (b₀ : ℝ) := by linarith
    exact_mod_cast hlt.le
  have hIeq : I = Finset.Icc a₀ b₀ := by
    ext n
    simp only [I, mem_filter, mem_Icc, a₀, b₀]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ha1.trans h1, h2.trans hbN⟩, Nat.ceil_le.mp h1, (Nat.le_floor_iff (by linarith)).mp h2⟩
  exact ⟨ha1, hab, hbN, hIeq, Nat.le_ceil _, Nat.floor_le (by linarith)⟩

private lemma sn13Large (C10 ε : ℝ) (hC10 : 0 < C10) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 200 ≤ N ∧
      let A := (N : ℝ) ^ (1 / 4 : ℝ)
      let X := (N : ℝ) / 2
      let η := (N : ℝ) ^ (-1 / 10 : ℝ)
      10 ≤ A ∧ 12 ≤ Real.log A ∧ A + 10 ≤ Real.sqrt (N : ℝ) / 4 ∧
      4 ≤ X ∧ 4 ≤ Real.log X ∧ 1 ≤ Real.log (N : ℝ) ∧ η ≤ 1 / 4 ∧ 1 ≤ η * X ∧
      (10000 * (2 * C10 + 10 ^ 12)) * η * Real.log (N : ℝ) ^ 6 ≤ ε / 2 := by
  have hCm : 0 < 2 * C10 + 10 ^ 12 := by positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hA : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hn
  have hηX : Tendsto (fun N : ℕ => (N : ℝ) ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by positivity : 0 < (ε / 2) / (10000 * (2 * C10 + 10 ^ 12)))
  filter_upwards [eventually_ge_atTop 200, hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hηX.eventually_ge_atTop 2,
    hn.eventually hs] with N hN ha hal hxl hnl het hxp h
  have h0 : (0 : ℝ) < N := by positivity
  have h1 : (200 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hN, by linarith, hal, by nlinarith, by linarith, hxl, hnl, ?_, ?_, ?_⟩
  · rw [neg_div]
    exact le_of_lt het
  · have hmul : (N : ℝ) ^ (-1 / 10 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) ^ (9 / 10 : ℝ) / 2 := by
      have hpow : (N : ℝ) ^ (-1 / 10 : ℝ) * (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add h0]
        norm_num
      linarith
    rw [hmul]
    linarith
  simp only [Real.norm_eq_abs, show Real.log (N : ℝ) ^ (6 : ℝ) = Real.log (N : ℝ) ^ (6 : ℕ) by
      simp,
    abs_of_pos (by positivity : 0 < Real.log (N : ℝ) ^ 6),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  rw [neg_div, Real.rpow_neg h0.le, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  linarith

theorem lead_eq (p : Band) (n : ℕ) : lead p 1 n =
    ↑(sinc (π*log ((n:ℝ)/p.X)/p.L)) *
       (-(∑ y ∈ p.Γ, (sn13ZnM y:ℂ)*sn13E (y*log ((n:ℝ)/p.X)))/(√n:ℂ)) := by
  simp only [lead,varying,wave,taper,u,one_mul,← sum_neg_distrib,Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold sn13P sn13E
  ring


end
end TriangleN05

open Filter Real Finset MeasureTheory TriangleN05
set_option maxHeartbeats 1000000 in
theorem Conjectures.TriangleLogSaving.N05bV2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let takeBlock : ℝ → ℕ → ℝ → Finset ℝ → Prop := fun A cap B Γ =>
  full (Set.Ioc A B) Γ ∧ B ∈ Γ ∧ (∑ y ∈ Γ, mult y) ≤ cap ∧
  ∃ d : ℝ, B < d ∧ 0 < mult d ∧ (∀ y : ℝ, B < y → y < d → mult y = 0) ∧
    cap < (∑ y ∈ Γ, mult y) + mult d
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let A := (N:ℝ)^(1/4:ℝ)
let x₀ := X*(1-(N:ℝ)^(-1/10:ℝ))
let cap := ⌊Real.sqrt x₀/4⌋₊
∃ (B : ℝ) (Γ : Finset ℝ), takeBlock A cap B Γ ∧
let Z : ℝ → ℂ := fun u => ∑ y ∈ Γ, (mult y:ℂ)*e (y*Real.log u)
let f : ℕ → ℂ := fun a => -Z ((a:ℝ)/X)/(Real.sqrt a:ℂ)
let sinc : ℝ → ℝ := fun u => if u = 0 then 1 else Real.sin u/u
let φ : ℕ → ℂ := fun a => (sinc (Real.pi*Real.log ((a:ℝ)/X)/L):ℂ)*f a
let I := (Finset.Icc 1 N).filter (fun a : ℕ => x₀ ≤ (a:ℝ))
let T : (ℕ → ℕ → ℂ) → ℂ := fun h =>
  ∑ a ∈ I, ∑ b ∈ I, if a+b ≤ N then h a b else 0
let h := 2*Real.pi/L
let ν : ℝ → ℝ → ℝ := fun c y => h*((⌊y/h-c+1/2⌋:ℝ)+c)-y
let Δ : ℝ → ℕ → ℝ := fun c a =>
  -2/Real.sqrt a * (∑ y ∈ Γ, (mult y:ℝ) *
    (e ((y+ν c y)*Real.log a)-e (y*Real.log a)).re)
  + 2/(a:ℝ) * (∑ y ∈ Γ, (mult y:ℝ)^2*(1-Real.cos (ν c y*Real.log a)))
let W := Set.Ico (0:ℝ) 1
let mang : ℕ → ℂ := fun a => (ArithmeticFunction.vonMangoldt a:ℂ)
let D : ℕ → ℕ → ℝ → ℂ := fun a b c => (Δ c a:ℂ)*(Δ c b:ℂ)*e (-4*Real.pi*c)
(∀ a ∈ I, ∀ b ∈ I, a+b ≤ N → MeasureTheory.IntegrableOn (D a b) W) ∧
‖T (fun a b => mang a * mang b * ((∫ c in W, D a b c)-φ a*φ b))‖ ≤ ε*(N:ℝ)*(Real.log N)^3) := by
  intro rh ρ mult full takeBlock e ε hε
  have zc : sn13ZnZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  obtain ⟨C9,hC9,t9⟩ := Conjectures.TriangleLogSaving.SN9 rh
  obtain ⟨C,hC,t10⟩ := Conjectures.TriangleLogSaving.SN10 ⟨C9,hC9,t9⟩
  have ht : sn13SN10Hyp C := by
    intro X t a b hX ha hab hb ht
    exact (t10 X t t a b hX ⟨ha,hab,hb,ht⟩ ⟨ha,hab,hb,ht⟩).1
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (sn13Large C ε hC hε)
  obtain ⟨N₁,h100,hh⟩ := Conjectures.TriangleLogSaving.SN1V2 rh
  refine ⟨max N₀ N₁, le_trans h100 (le_max_right _ _), ?_⟩
  intro N hN X L A x₀ cap
  obtain ⟨h200,ha,hla,hc,hx,hl4,hlog,he1,hex,heps⟩ := hN₀ N ((le_max_left _ _).trans hN)
  obtain ⟨B,⟨Γ,hg,hB,hm,hnext⟩,_⟩ := (hh N ((le_max_right _ _).trans hN)).1
  refine ⟨B,Γ,⟨hg,hB,hm,hnext⟩,?_⟩
  intro Z f sinc φ I T h ν Δ W mang D
  let η := (N:ℝ)^(-1/10:ℝ)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/4 := he1
  have hX : X = (N:ℝ)/2 := rfl
  have hx' : 4 ≤ X := hx
  have hx0 : x₀ = X*(1-η) := rfl
  have hAB : A ≤ B := ((hg B).mp hB).1.1.le
  have hg' : ∀ y, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y := by
    intro y
    rw [hg y]
    exact and_assoc
  have hcap : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ √N/4 := by
    have h1 : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ cap := Nat.cast_le.mpr hm
    have h2 : (cap:ℝ) ≤ √x₀/4 := Nat.floor_le (by positivity)
    have h3 : √x₀ ≤ √N := sqrt_le_sqrt (by nlinarith)
    linarith
  have hb := sn13YnCap zc rh Γ ha hla hAB hg' hcap hc
  obtain ⟨_,hab,_,hi,ha₀,hb₀⟩ :=
    sn13I_eq (show (N:ℝ) = 2*X by rw [hX]; ring) hx' he he' hex
  let p : Band := ⟨N,X,L,η,A,B,Γ,⌈X*(1-η)⌉₊,⌊X*(1+η)⌋₊,h200,hX,rfl,hl4,he,he',hex,
    ha,hla,hAB,hb,hg',hcap,hab,ha₀,hb₀,hi.symm⟩
  constructor
  · intro n _ m _ _
    exact integrable_pair p n m
  have hφ : φ = lead p 1 := funext fun n => (lead_eq p n).symm
  rw [hφ]
  refine (tri_bd zc rh hC ht p).trans ?_
  change 20000*η*((2*C+10^12)*(N:ℝ)*log N^9) ≤ _
  have hs : 10000*(2*C+10^12)*η*log N^6 ≤ ε/2 := heps
  have hl : 0 < log N := by linarith
  calc
    _ = (2*(10000*(2*C+10^12)*η*log N^6))*((N:ℝ)*log N^3) := by ring
    _ ≤ ε*((N:ℝ)*log N^3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
