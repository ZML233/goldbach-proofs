import Conjectures.Cuts.Refute7e056058e0767656293a7779.P002
import Conjectures.Cuts.Refute7e056058e0767656293a7779.P007

/-! Singleton density caps and refreshed pair kernels. -/
noncomputable section
open scoped Classical
open Finset
namespace R3
open Params Opt
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

lemma Opt.within_marg {P : Prob (I → V)} {S : Finset I} {x : I → V}
    (hx : 0 < P.within S x) {i : I} (hi : i ∈ S) :
    0 < (P.marg i).w (x i) := by
  rw [Prob.marg, Prob.map_w]
  exact hx.trans_le (P.mass_mono fun _ h => h i hi)

lemma OptProblem.single_scope (A : OptProblem I V) (i : I) :
    ({i} : Finset I) ∈ A.scopes := mem_union_right _ (mem_image.mpr ⟨i,mem_univ i,rfl⟩)

lemma OptProblem.pair_scope (A : OptProblem I V) {e : Finset I} (he : e ∈ A.edges) :
    e ∈ A.scopes := mem_union_left _ he

namespace OptResult
variable (Z : OptResult A)

theorem q_dom (h : OptScaled p k Z) (b : OptBudget p k Z) (i : I) :
    (Z.Q.marg i).dom (sc p 700 / A.α i) (A.π i) := by
  intro a
  rcases ((Z.Q.marg i).nn a).eq_or_lt with hz|hx
  · rw [← hz]
    exact mul_nonneg (Real.exp_pos _).le ((A.π i).nn _)
  have hp := Prob.ac_pos (ac_marg Z.ac i) hx
  have he : Z.Q.within {i} (fun _ => a) = (Z.Q.marg i).w a := by
    rw [Prob.marg, Prob.map_w, Prob.within]
    simp
  have hd := Z.density h b {i} (A.single_scope _) (fun _ => a) (he.symm ▸ hx)
  rw [he,sum_singleton] at hd
  rw [← Real.log_le_log_iff hx (mul_pos (Real.exp_pos _) hp),
    Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp,
    ← sub_le_iff_le_add,le_div_iff₀ (Z.good.small i).1]
  linarith only [hd,b.init]

theorem nu_lower (i : I) (v : V) : A.γ * (A.π i).w v ≤ (Z.ν i).w v :=
  le_add_of_nonneg_left (mul_nonneg (by linarith [Z.good.refresh_rate.2]) ((Z.Q.marg i).nn _))

theorem q_lower (i : I) (v : V) : (1-A.γ) * (Z.Q.marg i).w v ≤ (Z.ν i).w v :=
  le_add_of_nonneg_right (mul_nonneg Z.good.refresh_rate.1.le ((A.π i).nn _))

theorem nu_pos {i : I} {v : V} (h : 0 < (A.π i).w v) : 0 < (Z.ν i).w v :=
  (mul_pos Z.good.refresh_rate.1 h).trans_le (Z.nu_lower _ _)

theorem nu_dom (h : OptScaled p k Z) (b : OptBudget p k Z) (i : I) :
    (Z.ν i).dom (sc p 700 / A.α i) (A.π i) := by
  intro v
  let M := Real.exp (sc p 700 / A.α i)
  have hm : 1 ≤ M := Real.one_le_exp_iff.mpr (div_nonneg (sc_pos _ _).le (Z.good.small _).1.le)
  have h₀ := mul_le_mul_of_nonneg_left (Z.q_dom h b i v)
    (show 0 ≤ 1-A.γ by linarith [Z.good.refresh_rate.2])
  have h₁ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ((A.π i).nn v) hm)
    Z.good.refresh_rate.1.le
  change (1-A.γ)*_ + A.γ*_ ≤ _
  unfold M at h₁
  linarith only [h₀,h₁]

private theorem log_share (b : OptBudget p k Z) (i : I) (v : V) (hq : 0 < (Z.Q.marg i).w v) :
    A.α i * Real.log ((A.π i).w v) +
      (A.β-A.α i) * Real.log ((Z.Q.marg i).w v) ≤
      A.β * Real.log ((Z.ν i).w v) + 2 * A.β := by
  have hp := Prob.ac_pos (ac_marg Z.ac i) hq
  have hγ := Z.good.refresh_rate
  have hm : 0 < 1-A.γ := by linarith [hγ.2]
  have h₀ := Real.log_le_log (mul_pos hγ.1 hp) (Z.nu_lower _ _)
  have h₁ := Real.log_le_log (mul_pos hm hq) (Z.q_lower _ _)
  rw [Real.log_mul hγ.1.ne' hp.ne'] at h₀
  rw [Real.log_mul hm.ne' hq.ne'] at h₁
  have h₂ : -Real.log (1-A.γ) ≤ 1 := (log_near hγ.1.le hγ.2).trans (by linarith [hγ.2])
  have h₃ : 0 ≤ A.β - A.α i := by linarith [Z.good.beta.1,(Z.good.small i).2]
  linarith only [mul_le_mul_of_nonneg_left h₀ (Z.good.small i).1.le,
    mul_le_mul_of_nonneg_left h₁ h₃,mul_le_mul_of_nonneg_left h₂ h₃,
    b.ref_small i,(Z.good.small i).1]

theorem cap_raw (h : OptScaled p k Z) (b : OptBudget p k Z) {i j : I}
    (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ A.edges) (x : I → V) :
    Z.Q.within {i,j} x ≤ Real.exp (cap p-4)*((Z.ν i).w (x i)*(Z.ν j).w (x j)) := by
  rcases (Z.Q.mass_nonneg (fun y => ∀ v ∈ ({i,j}:Finset I), y v = x v)).eq_or_lt with hz|hx
  · exact hz.symm.le.trans (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg ((Z.ν i).nn _) ((Z.ν j).nn _)))
  change 0 < Z.Q.within {i,j} x at hx
  have hi := within_marg hx (mem_insert_self _ _)
  have hj := within_marg hx (mem_insert_of_mem (mem_singleton_self _))
  have hu := Z.nu_pos (Prob.ac_pos (ac_marg Z.ac _) hi)
  have hv := Z.nu_pos (Prob.ac_pos (ac_marg Z.ac _) hj)
  have ht := Z.density h b _ (A.pair_scope he) x hx
  rw [sum_insert (by simpa using hij),sum_singleton] at ht
  rw [← Real.log_le_log_iff hx (mul_pos (Real.exp_pos _) (mul_pos hu hv)),
    Real.log_mul (Real.exp_pos _).ne' (mul_pos hu hv).ne', Real.log_exp,
    Real.log_mul hu.ne' hv.ne']
  apply le_of_mul_le_mul_left _ Z.good.beta.1
  linarith only [Z.log_share b _ _ hi, Z.log_share b _ _ hj, ht,b.cap_margin,Z.good.beta.1]

private theorem cap_const (b : OptBudget p k Z) :
    Real.exp (cap p - 4) + 1 ≤ Real.exp (cap p) := by
  have h₀ : 0 ≤ optInitial p k := by
    unfold optInitial oldCap
    exact add_nonneg (by linarith [b.dpos]) (mul_nonneg (sq_nonneg _) (sc_pos _ _).le)
  have h₁ : 4 ≤ cap p := by
    apply le_of_mul_le_mul_left _ Z.good.beta.1
    linarith only [b.cap_margin,Z.good.beta.1,h₀]
  have h₂ : 2 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have he := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (cap p-4)).le
  rw [← Real.exp_add,sub_add_cancel] at he
  linarith [Real.one_le_exp_iff.mpr (by linarith : 0 ≤ cap p-4)]

theorem cap_smooth (h : OptScaled p k Z) (b : OptBudget p k Z)
    (e : Finset I) (he : e ∈ A.edges) (x : I → V) :
    Z.Qtilde.within e x ≤ Real.exp (cap p) * ∏ i ∈ e, (Z.ν i).w (x i) := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp he).1).2
  rw [prod_insert (by simpa using hij), prod_singleton]
  have hγ := Z.good.refresh_rate
  have h₀ : (1-A.γ)^2 * Z.Q.within {i,j} x ≤ Z.Q.within {i,j} x :=
    mul_le_of_le_one_left (Z.Q.mass_nonneg _) (by nlinarith [hγ.1,hγ.2])
  have hu : Z.Qtilde.within {i,j} x ≤
      Z.Q.within {i,j} x + (Z.ν i).w (x i) * (Z.ν j).w (x j) := by
    rw [Z.smooth_eq _ _ hij]
    simp only [ν]
    have hp := mul_nonneg (sq_nonneg (1-A.γ))
      (mul_nonneg ((Z.Q.marg i).nn (x i)) ((Z.Q.marg j).nn (x j)))
    linarith only [h₀,hp]
  have h₁ := mul_le_mul_of_nonneg_right (Z.cap_const b)
    (mul_nonneg ((Z.ν i).nn (x i)) ((Z.ν j).nn (x j)))
  rw [add_mul,one_mul] at h₁
  exact hu.trans ((add_le_add_left (Z.cap_raw h b hij he x) _).trans h₁)

theorem bounded (h : OptScaled p k Z) (b : OptBudget p k Z) :
    BoundedFac Z.K A.edges (cap p) := by
  intro e he
  rw [show Z.K e = kernel Z.Qtilde e from funext fun _ => ite_eq_left he]
  refine ⟨kernel_dep _ _,fun x => ⟨kernel_nn _ _ _,?_⟩⟩
  rw [kernel, funext Z.Qtilde_marg]
  have ht := prod_nonneg (s:=e) (f:=fun i => (Z.ν i).w (x i)) fun i _ => (Z.ν i).nn _
  rcases ht.eq_or_lt with hz|h₀
  · rw [← hz, div_zero]
    exact (Real.exp_pos _).le
  exact (div_le_iff₀ h₀).mpr (Z.cap_smooth h b e he x)

end OptResult
end R3

end

/-! Scale bookkeeping and the interfaces used at a minimum and along one
retained path. See §§3 to 5 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
open Params

def KernelReady : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    {Q : Prob (I → V)} {O : Finset I} {E : Finset (Finset I)} {m M : ℝ},
    Setup Q O E m M → Ready Q O E m M

section
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

lemma ku_lower {ν : I → Prob V} {K : Fac I V} {e : Finset I}
    {l l' H H' : ℝ} (h : KU ν K e l H) (hl : l ≤ l') (hH : H' ≤ H) :
    KU ν K e l' H' := by
  intro u hu
  exact (h u hu).trans (add_le_add
    (mul_le_mul_of_nonneg_right hl (prod_nonneg fun i hi =>
      (ν i).avg_nonneg fun x => (hu i hi x).1))
    (Real.exp_le_exp.mpr (neg_le_neg hH)))

lemma dom_kernel {Q : Prob (I → V)} {M : ℝ} (h : Q.dom M (Prob.pi Q.marg))
    (S : Finset I) (x : I → V) : kernel Q S x ≤ Real.exp M := by
  rw [kernel,← Prob.within_pi]
  rcases (within_nn (Prob.pi Q.marg) S x).eq_or_lt with he|he
  · rw [← he,div_zero];exact (Real.exp_pos _).le
  apply (div_le_iff₀ he).mpr
  rw [Prob.within,Prob.within,Prob.mass_eq_sum,Prob.mass_eq_sum,mul_sum]
  exact sum_le_sum fun z _ => h z

end

section
variable {m M : ℝ}

lemma Scale.auxpath (s : Scale m M) :
    M * Real.exp (-(8*M)) ≤ Real.exp (-(2*M))^2 ∧
    M * Real.exp (-(2*M)) ≤ m⁻¹ ∧
    Real.exp (-(2*M))^2 * Real.exp M ≤ m⁻¹ := by
  have h0 := s.Mp
  have h1 : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have h2 := s.mp
  have h3 : Real.exp (-M) ≤ m⁻¹ := by
    rw [Real.exp_neg,← one_div,← one_div]
    exact one_div_le_one_div_of_le h2 (s.mM.trans h1)
  constructor
  · refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [sq,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,show M + -(2*M) = -M by ring]
    exact h3
  · rw [sq,← Real.exp_add,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith : -(2*M) + -(2*M) + M ≤ -M)).trans h3

lemma Scale.costpath (s : Scale m M) {w t ζ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ M)
    (hw : 0 < w) (hw' : w ≤ 1) (hlog : Real.log (2+Real.log (1/w)) ≤ M)
    (hz : 8*m⁻¹ ≤ ζ) :
    m⁻¹ + Real.exp (-(2*M))^2 * (1+Real.log (1/w)) +
      t*(3*Real.exp (-(2*M)) + Real.exp (-(2*M))^2*M) +
      Real.exp (-(2*M))^2*m⁻¹ ≤ ζ := by
  let u := Real.exp (-(2*M))
  have um : 0 ≤ u := (Real.exp_pos _).le
  have u1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [s.Mp])
  have h0 : 0 ≤ Real.log (1/w) := Real.log_nonneg ((le_div_iff₀ hw).mpr (by simpa))
  have he : 1+Real.log (1/w) ≤ Real.exp M :=
    le_trans (by linarith : 1+Real.log (1/w) ≤ 2+Real.log (1/w))
      ((Real.log_le_iff_le_exp (by linarith : 0 < 2+Real.log (1/w))).mp hlog)
  have h1 : u^2*(1+Real.log (1/w)) ≤ m⁻¹ :=
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans s.auxpath.2.2
  have hinv : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s.mo
  have hp := inv_nonneg.mpr s.mp.le
  have h2 : u^2*M ≤ u := by
    calc
      _ = u*(M*u) := by ring
      _ ≤ u := mul_le_of_le_one_right um (s.auxpath.2.1.trans hinv)
  have h3 : t*(3*u+u^2*M) ≤ M*(4*u) :=
    mul_le_mul ht' (by linarith) (by nlinarith [s.Mp,sq_nonneg u]) s.Mp.le
  have h4 : u^2*m⁻¹ ≤ m⁻¹ :=
    mul_le_of_le_one_left hp (by simpa using pow_le_pow_left₀ um u1 2)
  change m⁻¹ + u^2 * (1+Real.log (1/w)) + t*(3*u+u^2*M) + u^2*m⁻¹ ≤ ζ
  have h5 : M*u ≤ m⁻¹ := s.auxpath.2.1
  linarith

end

theorem kernel_fit (core : KernelReady) :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I]
      [Nonempty I] [Fintype V] [Nonempty V],
    Fintype.card I ≤ scN p 3 →
    ∀ i : ℕ, i = 95 ∨ i = 175 →
    ∀ (Q : Prob (I → V)) (E : Finset (Finset I)), E ⊆ pairs univ →
    BoundedFac (kernel Q) E (sc p 400) →
    (∀ e ∈ E, KU Q.marg (kernel Q) e (1 + (sc p (i+5))⁻¹) (sc p 780)) →
    ∃ A : Prob (I → V), Fitted Q A ∅ E (sc p i)⁻¹ ((Real.exp (-sc p 740))^3) := by
  filter_upwards [eventually_ge_atTop 500,sc_large (by decide : 1 ≤ 3) 100]
    with p hp hm I V _ _ _ _ _ hn i hi Q E he hc hku
  have h1 : 1 ≤ p := by omega
  have hs : Scale (sc p i) (sc p 740) :=
    ⟨hm.trans (sc_mono h1 (by omega)), sc_pow_le h1 (by omega) hp⟩
  have hsize : (Fintype.card I:ℝ) ≤ sc p i :=
    (show (Fintype.card I:ℝ) ≤ sc p 3 by unfold sc; exact_mod_cast hn).trans (sc_mono h1 (by omega))
  have hsetup : Setup Q ∅ E (sc p i) (sc p 740) := by
    refine ⟨hs,empty_frame he,hsize,Or.inl rfl,?_,?_⟩
    · intro S hS
      have hmem : S = ∅ ∨ S ∈ E := by simp [pairs] at hS; grind
      refine ⟨Opt.kernel_dep _ _,fun x => ⟨Opt.kernel_nn _ _ _,?_⟩⟩
      rcases hmem with rfl|h
      · simp [kernel,within_empty,Real.one_le_exp_iff,(sc_pos p 740).le]
      exact ((hc S h).2 x).2.trans (Real.exp_le_exp.mpr (sc_mono h1 (by decide)))
    · intro S hS
      have he' : S ∈ E := by simp [pairs] at hS; grind
      apply ku_lower (hku S he') _ (sc_pow_le h1 (by decide) (by omega))
      have le : (sc p i)^200 ≤ sc p (i+5) := sc_pow_le h1 (by omega) (by omega)
      exact add_le_add_right (inv_anti₀ (pow_pos hs.mp _) le) _
  obtain ⟨A,hA⟩ := hsetup.output (core hsetup)
  obtain ⟨hT,hV⟩ := hA.to_fitted
  refine ⟨A,fun S hS => (hT S hS).trans ?_,hV⟩
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by norm_num;linarith [sc_pos p 740])

theorem kernel_path (core : KernelReady) :
    ∀ᶠ p : ℕ in atTop, ∀ (I V : Type) [Fintype I] [DecidableEq I]
      [Fintype V] [Nonempty V],
    Fintype.card I ≤ scN p 4 →
    ∀ (O : Finset I) (E : Finset (Finset I)),
    (O = ∅ ∨ (univ \ O).card = 1) → E ⊆ pairs univ → (∀ e ∈ E, ¬e ⊆ O) →
    ∀ (Q : Prob (I → V)), Q.dom (sc p 499) (Prob.pi Q.marg) →
    (∀ e ∈ E ∪ pairs O, KU Q.marg (kernel Q) e (1 + (sc p 175)⁻¹) (sc p 500)) →
    ∀ w ζ : ℝ, 0 < w → w ≤ 1 → Real.log (2+Real.log (1/w)) ≤ sc p 499 →
      (sc p 162)⁻¹ ≤ ζ → ζ ≤ 1/10 →
    ∀ (P P₀ : Prob (I → V)) (A u : (I → V) → ℝ),
    (∀ x, 0 ≤ A x) → (∀ x, 0 < P.w x → 0 < A x) →
    (∀ x, w * Q.w x ≤ u x * P.w x) →
    (∀ x, P₀.w x = base P₀ O x) →
    (∃ G : Fac I V, BoundedFac G (insert O (scopes O E)) (sc p 499) ∧
      ∀ x, A x * u x = P₀.w x * mulF G (insert O (scopes O E)) x) →
    Q.avg (fun x => Real.log (Q.w x / graph Q O E x)) ≤
      Q.avg (fun x => Real.log (P.w x / A x)) +
      (∑ x, A x * u x)/w - 1 + ζ := by
  filter_upwards [eventually_ge_atTop 500,sc_large (by decide : 1 ≤ 4) 100,
    sc_absorb_one (by decide : 162 < 163) 8]
    with p hp hm h8 I V _ _ _ _ hn O E ho he hfree Q hdom hku
  have h1 : 1 ≤ p := by omega
  have hs : Scale (sc p 163) (sc p 499) :=
    ⟨hm.trans (sc_mono h1 (by decide)),sc_pow_le h1 (by decide) hp⟩
  have hsize : (Fintype.card I:ℝ) ≤ sc p 163 :=
    (show (Fintype.card I:ℝ) ≤ sc p 4 by unfold sc; exact_mod_cast hn).trans (sc_mono h1 (by decide))
  have hsetup : Setup Q O E (sc p 163) (sc p 499) := by
    refine ⟨hs,⟨he,hfree⟩,hsize,ho,fun S _ => ⟨Opt.kernel_dep _ _,
      fun x => ⟨Opt.kernel_nn _ _ _,dom_kernel hdom _ _⟩⟩,?_⟩
    intro S hS
    apply ku_lower (hku S hS) _ (sc_pow_le h1 (by decide) (by omega))
    have le : (sc p 163)^200 ≤ sc p 175 := sc_pow_le h1 (by decide) (by omega)
    exact add_le_add_right (inv_anti₀ (pow_pos hs.mp _) le) _
  intro w ζ hw hw' hlog hz _ P P₀ F u _ hF hd hbase hG
  obtain ⟨G,hcap,hg⟩ := hG
  obtain ⟨A,hA⟩ := hsetup.output (core hsetup)
  have hc : Carrier O E (insert O (scopes O E)) := Or.inl rfl
  have hnum : ((insert O (scopes O E)).card : ℝ) ≤ sc p 499 :=
    (Nat.cast_le.mpr (card_le_card hc.sub)).trans
      (hsetup.root_count.trans (hs.pw (by decide)))
  have hsmall : (insert O (scopes O E)).card * Real.exp (-(8*sc p 499)) ≤
      Real.exp (-(2*sc p 499))^2 :=
    (mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le).trans hs.auxpath.1
  have hz' : 8*(sc p 163)⁻¹ ≤ ζ := by
    have hp1 := sc_pos p 162
    have hp2 := sc_pos p 163
    exact le_trans (b := (sc p 162)⁻¹) (by field_simp;assumption) hz
  exact (path_compare hc hsetup.toFrame hA.at_extra hbase hw hw' hd hF hs.Mp.le
    hcap hg (Real.exp_pos _) hsmall).trans
      (add_le_add_right (hs.costpath (Nat.cast_nonneg _) hnum hw hw' hlog hz') _)

end R3.Fitting

end

/-! Replacing marginals in an independent base. This supports the
linear estimates prior to the fit in §3, Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

abbrev independent (Q : Prob (I → V)) := Prob.pi Q.marg

def mix (ν : I → Prob V) (S : Finset I) (f : (I → V) → ℝ) (x : I → V) :=
  (Prob.pi ν).avg fun y => f (splice S x y)

variable {Q : Prob (I → V)} {S T R : Finset I} {f g : (I → V) → ℝ}

omit [Fintype I] [Fintype V] in
lemma dep_mul_union (hf : Depends S f) (hg : Depends T g) :
    Depends (S ∪ T) (fun x => f x*g x) :=
  dep_mul (dep_mono hf subset_union_left) (dep_mono hg subset_union_right)

lemma mix_dep (ν : I → Prob V) (S : Finset I) (g : (I → V) → ℝ) :
    Depends S (mix ν S g) := by
  intro x y he
  apply avg_congr
  intro z _
  apply congrArg g
  funext i
  by_cases hi : i ∈ S
  · simp [splice,hi,he i hi]
  simp [splice,hi]

lemma mix_eq (ν : I → Prob V) (hf : Depends S f) (hg : Depends T g) :
    (Prob.pi ν).avg (fun x => f x*g x) =
    (Prob.pi ν).avg (fun x => f x*mix ν (S ∩ T) g x) := by
  rw [← Prob.avg_pi_splice ν S (fun x => f x*g x)]
  apply avg_congr
  intro x _
  rw [mix,← Prob.avg_const_mul]
  apply avg_congr
  intro y _
  rw [hf (splice S x y) x (by intro i hi;simp [splice,hi])]
  exact congrArg (f x * ·) (hg _ _ (by intro i hi;simp [splice,hi]))

lemma mix_test (ν : I → Prob V) (hf : Depends S f) (g : (I → V) → ℝ) :
    (Prob.pi ν).avg (fun x => f x*g x) =
    (Prob.pi ν).avg (fun x => f x*mix ν S g x) := by
  have hg : Depends univ g := by
    intro x y he
    exact congrArg g (funext fun i => he i (mem_univ _))
  simpa only [inter_univ] using mix_eq ν hf hg

lemma independent_within (Q : Prob (I → V)) (S : Finset I) (x : I → V) :
    (independent Q).within S x = ∏ i ∈ S, (Q.marg i).w (x i) :=
  Prob.within_pi _ _ _

lemma ker_one (Q : Prob (I → V)) {x : I → V} (hx : 0 < (independent Q).w x)
    (hs : S.card ≤ 1) : kernel Q S x = 1 := by
  have h : Q.within S x = (independent Q).within S x := by
    rcases S.eq_empty_or_nonempty with he|hn
    · rw [he,within_empty,within_empty]
    obtain ⟨i,hi⟩ := card_eq_one.mp (hs.antisymm hn.card_pos)
    rw [hi,within_singleton,independent_within,prod_singleton]
  rw [kernel,← independent_within,h,div_self ((independent Q).within_pos S hx).ne']

lemma ker_test (Q : Prob (I → V)) (hf : Depends S f) :
    (independent Q).avg (fun x => kernel Q S x * f x) = Q.avg f := by
  have h : Supported (independent Q) S Q.w := by
    intro x hx
    exact Prob.within_pos _ _ (Prob.ac_pos (Opt.ac_pi_marg Q)
      ((Q.nn x).lt_of_ne (Ne.symm hx)))
  have he : kernel Q S = dens (independent Q) S Q.w := by
    funext x
    rw [dens,slice_prob,independent_within,kernel]
  rw [he,dens_test h hf]
  rfl

lemma small_avg (Q : Prob (I → V)) (hf : Depends S f) (hs : S.card ≤ 1) :
    Q.avg f = (independent Q).avg f := by
  rw [← ker_test Q hf]
  exact avg_congr _ fun x hx => by rw [ker_one Q hx hs,one_mul]

lemma ker_shrink (Q : Prob (I → V)) (T : Finset I) (hf : Depends S f) :
    (independent Q).avg (fun x => kernel Q T x * f x) =
    (independent Q).avg (fun x => kernel Q (T ∩ S) x * f x) := by
  rw [mix_eq Q.marg (Opt.kernel_dep Q T) hf,
    mix_test Q.marg (Opt.kernel_dep Q (T ∩ S)) f]
  rw [ker_test Q (dep_mono (mix_dep _ _ _) inter_subset_left),
    ker_test Q (mix_dep _ _ _)]

lemma ker_cross (Q : Prob (I → V)) (hf : Depends S f) (hg : Depends T g)
    (hc : (S ∩ T).card ≤ 1) :
    (independent Q).avg (fun x => (kernel Q S x*f x)*(kernel Q T x*g x)) =
    Q.avg (fun x => f x * CE Q (S ∩ T) g x) := by
  let D := S ∩ T
  let k x := kernel Q T x * g x
  let y := mix Q.marg D k
  let z := CE Q D f
  have hy : Depends D y := mix_dep _ _ _
  have hz : Depends D z := CE_dep _ _ _
  have he : Depends S (fun x => f x*y x) := dep_mul hf (dep_mono hy inter_subset_left)
  calc
    _ = (independent Q).avg (fun x => (kernel Q S x*f x)*y x) :=
      mix_eq Q.marg (dep_mul (Opt.kernel_dep Q S) hf) (dep_mul (Opt.kernel_dep Q T) hg)
    _ = Q.avg (fun x => f x*y x) := by simp only [mul_assoc,ker_test Q he]
    _ = Q.avg (fun x => z x*y x) := (CE_test Q f hy).symm
    _ = (independent Q).avg (fun x => z x*y x) := small_avg Q (dep_mul hz hy) hc
    _ = (independent Q).avg (fun x => z x*k x) := (mix_test Q.marg hz k).symm
    _ = Q.avg (fun x => z x*g x) := by
      have h' := ker_test Q (dep_mul (dep_mono hz (inter_subset_right : D ⊆ T)) hg)
      simp only [k,mul_left_comm (z _)]
      exact h'
    _ = _ := CE_symm Q D f g

lemma graph_repr (Q : Prob (I → V)) (O : Finset I) (E : Finset (Finset I))
    (x : I → V) :
    graph Q O E x =
      (independent Q).w x * (kernel Q O x * mulF (kernel Q) E x) := by
  have hp : (independent Q).w x =
      (∏ i ∈ O, (Q.marg i).w (x i)) * (∏ i ∈ univ \ O, (Q.marg i).w (x i)) := by
    rw [mul_comm,prod_sdiff (subset_univ O)]
    rfl
  have hd : Q.within O x ≠ 0 → (∏ i ∈ O, (Q.marg i).w (x i)) ≠ 0 := by
    intro hx
    have hpos := (within_nn Q O x).lt_of_ne (Ne.symm hx)
    refine (prod_pos (fun i hi => ?_)).ne'
    rw [← within_singleton]
    exact hpos.trans_le (within_mono _ (singleton_subset_iff.mpr hi) _)
  rw [graph,base,hp,kernel]
  by_cases hz : Q.within O x = 0
  · simp [hz]
  have hd' := hd hz
  field_simp

lemma W_graph (Q : Prob (I → V)) (O : Finset I) (E : Finset (Finset I))
    (f : (I → V) → ℝ) :
    W (graph Q O E) f = (independent Q).avg
      (fun x => kernel Q O x * mulF (kernel Q) E x * f x) := by
  unfold W Prob.avg
  apply sum_congr rfl
  intro x _
  rw [graph_repr,mul_assoc]

end R3.Fitting

end

/-! Simultaneous control of old-edge prices and both raw and
refreshed mixed kernels by a single nonnegative random variable. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.OptResult
open Params
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

namespace Caps
variable (Z : OptResult A)

def ratio (x : I → V) (i : I) : ℝ := (Z.ν i).w (x i) / (Z.Q.marg i).w (x i)
def old (x : I → V) : ℝ :=
  A.g * (∑ e ∈ pairs A.old, max 0 (Real.log (Z.K e x)))
def cost (x : I → V) : ℝ :=
  A.β * (old Z x + 3 + 2 * ∑ i, ratio Z x i) + ∑ e ∈ A.edges, max 0 (Z.d e x)

lemma ratio_nn (x : I → V) (i : I) : 0 ≤ ratio Z x i :=
  div_nonneg ((Z.ν i).nn _) ((Z.Q.marg i).nn _)

lemma old_nn (x : I → V) : 0 ≤ old Z x :=
  mul_nonneg Z.good.gap.1.le (sum_nonneg fun _ _ => le_max_left _ _)

lemma ratio_avg (i : I) : Z.Q.avg (fun x => ratio Z x i) ≤ 1 := by
  let g := fun y : V => (Z.ν i).w y / (Z.Q.marg i).w y
  change Z.Q.avg (fun x => g (x i)) ≤ 1
  rw [← Z.Q.avg_map (fun x => x i) g]
  change (Z.Q.marg i).avg g ≤ 1
  rw [← (Z.ν i).total]
  apply sum_le_sum
  intro y _
  unfold g
  by_cases hy : (Z.Q.marg i).w y = 0
  · rw [hy,zero_mul]
    exact (Z.ν i).nn _
  rw [mul_div_cancel₀ _ hy]

lemma arm {i y : I} (hi : i ∈ A.old) (hy : y ∈ A.future) :
    ({i,y} : Finset I) ∈ A.edges ∧ i ≠ y ∧ A.c {i,y} = A.β := by
  have hu := (mem_sdiff.mp hi).2
  have hne : i ≠ y := by rintro rfl; exact hu hy
  have hold : ¬({i,y} : Finset I) ⊆ A.old :=
    fun h => (mem_sdiff.mp (h (by simp : y ∈ ({i,y}:Finset I)))).2 hy
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [hne]⟩,?_⟩,
    hne,by rw [OptProblem.c,ite_eq_right hold]⟩
  have hs : ({i,y} : Finset I) ∩ A.future ⊆ {y} := by
    intro a ha
    obtain ⟨he,hf⟩ := mem_inter.mp ha
    rcases mem_insert.mp he with rfl | ht
    · exact (hu hf).elim
    exact ht
  exact (card_le_card hs).trans_eq (card_singleton _)

lemma ratio_log {x : I → V} (hx : 0 < Z.Q.w x) (i : I) :
    Real.log ((Z.ν i).w (x i)) - Real.log ((Z.Q.marg i).w (x i)) ≤ ratio Z x i := by
  have hm := hx.trans_le (Z.Q.marg_ge i x)
  have hν := (mul_pos (by linarith [Z.good.refresh_rate.2] : 0 < 1 - A.γ) hm).trans_le
    (Z.q_lower i _)
  rw [← Real.log_div hν.ne' hm.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hν hm)).trans (sub_le_self _ zero_le_one)

lemma raw_arm {x : I → V} (hx : 0 < Z.Q.w x)
    {i y : I} (hi : i ∈ A.old) (hy : y ∈ A.future) :
    Real.log (kernel Z.Q {i,y} x) ≤
      Real.log (Z.K {i,y} x) + 1 + 2 * ∑ j, ratio Z x j := by
  obtain ⟨he,hne,_⟩ := arm hi hy
  have h₁ := Z.Q.within_pos {i,y} hx
  have h₂ : 0 < Z.Qtilde.within {i,y} x := by
    linarith only [h₁,Z.smooth_le _ he x]
  have h₃ := Real.log_le_log h₁ (Z.smooth_le _ he x)
  rw [Real.log_mul (by norm_num) h₂.ne'] at h₃
  have h₄ (j : I) (hj : j ∈ ({i,y} : Finset I)) : 0 < (Z.Qtilde.marg j).w (x j) :=
    Opt.within_marg h₂ hj
  have h₅ := h₄ i (by simp)
  have h₆ := h₄ y (by simp)
  have h₇ := hx.trans_le (Z.Q.marg_ge i x)
  have h₈ := hx.trans_le (Z.Q.marg_ge y x)
  have h₉ (a : I) : ratio Z x a ≤ ∑ j, ratio Z x j :=
    single_le_sum (fun j _ => ratio_nn Z x j) (mem_univ a)
  rw [K, ite_eq_left he, kernel, kernel, prod_pair hne, prod_pair hne,
    Real.log_div h₁.ne' (mul_pos h₇ h₈).ne', Real.log_mul h₇.ne' h₈.ne',
    Real.log_div h₂.ne' (mul_pos h₅ h₆).ne', Real.log_mul h₅.ne' h₆.ne',
    Z.Qtilde_marg, Z.Qtilde_marg]
  linarith only [h₃, Real.log_two_lt_d9, h₉ i, h₉ y, ratio_log Z hx i, ratio_log Z hx y]

private lemma for_old {o t n C b : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (hl : b * (o+3+2*t) + n ≤ b * C) : o ≤ C := by
  apply le_of_mul_le_mul_left _ hb
  exact (mul_le_mul_of_nonneg_left (by linarith : o ≤ o+3+2*t) hb.le).trans
    ((le_add_of_nonneg_right hn).trans hl)

private lemma envelope {o t n C b x y m L : ℝ}
    (hb : 0 < b) (ho : 0 ≤ o) (ht : 0 ≤ t)
    (hl : b * (o+3+2*t) + n ≤ b * C) (hh : b*x - b*m ≤ n)
    (hk : m ≤ L+2) (hy : y ≤ x+1+2*t) : x ≤ L+C ∧ y ≤ L+C := by
  have H : x+1+2*t ≤ L+C := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hl,hh,mul_le_mul_of_nonneg_left hk hb.le,mul_nonneg hb.le ho]
  exact ⟨by linarith only [H,ht], hy.trans H⟩

lemma cost_event (C : ℝ)
    (hcap : ∀ e ∈ A.edges, ∀ x, 0 < Z.Q.w x → Real.log (Z.Mdagger e x) ≤ A.L e + 2)
    {x : I → V} (hx : 0 < Z.Q.w x) (hl : cost Z x ≤ A.β * C) : Z.capEvent C x := by
  have ht : 0 ≤ ∑ j, ratio Z x j := sum_nonneg fun j _ => ratio_nn Z x j
  have hd : 0 ≤ ∑ e ∈ A.edges, max 0 (Z.d e x) :=
    sum_nonneg fun _ _ => le_max_left _ _
  have ho := old_nn Z x
  have hβ := Z.good.beta.1
  unfold cost at hl
  constructor
  · change old Z x ≤ C
    exact for_old hβ ht hd hl
  intro i hi y hy
  obtain ⟨he,_,hc⟩ := arm hi hy
  have hh : Z.d {i,y} x ≤ ∑ e ∈ A.edges, max 0 (Z.d e x) :=
    (le_max_right (0:ℝ) (Z.d {i,y} x)).trans
      (single_le_sum (f:=fun e => max (0:ℝ) (Z.d e x)) (fun _ _ => le_max_left _ _) he)
  have heq : Z.d {i,y} x = A.β * Real.log (Z.K {i,y} x) -
      A.β * Real.log (Z.Mdagger {i,y} x) := by unfold OptResult.d; rw [hc]
  rw [heq] at hh
  exact envelope hβ ho ht hl hh (hcap _ he x hx) (raw_arm Z hx hi hy)

lemma mass_from_cost (C : ℝ)
    (hcap : ∀ e ∈ A.edges, ∀ x, 0 < Z.Q.w x → Real.log (Z.Mdagger e x) ≤ A.L e + 2) :
    A.β * C * Z.Q.mass (fun x => ¬ Z.capEvent C x) ≤ Z.Q.avg (cost Z) := by
  rw [Prob.mass,← Prob.avg_const_mul]
  apply Z.Q.avg_mono_w
  intro x hx
  split
  next h =>
    rw [mul_one]
    exact le_of_not_ge fun hl => h (cost_event Z C hcap hx hl)
  next =>
    rw [mul_zero]
    unfold cost
    exact add_nonneg (mul_nonneg Z.good.beta.1.le (add_nonneg
      (add_nonneg (old_nn Z x) (by norm_num))
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ratio_nn Z _ _))))
      (sum_nonneg fun _ _ => le_max_left _ _)

lemma sum_scores (hneg : ∀ e ∈ A.edges, Z.Q.avg (fun x => max 0 (-Z.d e x)) ≤ 2*A.β) :
    Z.Q.avg (fun x => ∑ e ∈ A.edges, max 0 (Z.d e x)) ≤
      (∑ e ∈ A.edges, Z.Q.avg (Z.d e)) + (A.t:ℝ)^2 * (2*A.β) := by
  rw [Prob.avg_sum]
  have hb := mul_le_mul_of_nonneg_right (Opt.edge_card A Z.good)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Z.good.beta.1.le)
  apply le_trans _ (add_le_add_right hb _)
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  apply le_trans _ (add_le_add_right (hneg e he) _)
  rw [← Prob.avg_add]
  apply Z.Q.avg_mono
  intro x
  exact max_le (by linarith only [le_max_right (0:ℝ) (-Z.d e x)])
    (le_add_of_nonneg_right (le_max_left _ _))

lemma sum_ratios : Z.Q.avg (fun x => ∑ i, ratio Z x i) ≤ A.t := by
  rw [Prob.avg_sum]
  apply (sum_le_sum (s := univ) (fun i _ => ratio_avg Z i)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,mul_one]
  exact_mod_cast Nat.le_of_succ_le Z.good.size

private lemma numerical {b t d : ℝ} (hb : 0 < b) (hb' : b < 1/4)
    (ht : 1 ≤ t) (hd : 2 ≤ d) :
    b*(d+1+3+2*t) + (d+1+t^2*(2*b)) ≤ 10^4*t^5*(d+2) := by
  have h0 : 0 ≤ t := by linarith
  have h1 := pow_le_pow_right₀ ht (by decide : 2 ≤ 5)
  have h2 := one_le_pow₀ (n:=5) ht
  have h3 := pow_le_pow_right₀ ht (by decide : 1 ≤ 5)
  have h4 := mul_le_of_le_one_left (show 0 ≤ d+1+3+2*t by linarith) (show b ≤ 1 by linarith)
  have h5 := mul_le_of_le_one_right (sq_nonneg t) (show 2*b ≤ 1 by linarith)
  have h6 := le_mul_of_one_le_left (show 0 ≤ d by linarith) h2
  linarith

lemma total (h : OptScaled p k Z) (b : OptBudget p k Z)
    (hprice : Z.R + ∑ e ∈ A.edges, Z.Q.avg (Z.d e) ≤ Z.E + optPrec p A)
    (hold : Z.R + A.g * (∑ e ∈ pairs A.old,
      Z.Q.avg (fun x => max 0 (Real.log (Z.K e x)))) ≤
      Z.E + 2 * (A.t:ℝ)^2 * A.g + optPrec p A)
    (hneg : ∀ e ∈ A.edges, Z.Q.avg (fun x => max 0 (-Z.d e x)) ≤ 2*A.β) :
    Z.Q.avg (cost Z) ≤ 10^4 * (t p:ℝ)^5 * (energy p k + 2) := by
  have ht : 1 ≤ (A.t:ℝ) := by exact_mod_cast Z.good.t_pos
  have ha : 2 * (A.t:ℝ)^2 * A.g + optPrec p A ≤ 1 := by
    apply le_trans _ b.old_floor
    rw [h.sz, h.gap]
    gcongr
    · exact Z.good.gap.1.le.trans_eq h.gap
    · linarith
  have h₁ : Z.Q.avg (old Z) ≤ energy p k + 1 := by
    unfold old
    rw [Prob.avg_const_mul, Prob.avg_sum]
    linarith only [Z.R_nonneg,hold,ha,h.cost]
  have h₂ : Z.Q.avg (fun x => ∑ e ∈ A.edges, max 0 (Z.d e x)) ≤
      energy p k + 1 + (A.t:ℝ)^2 * (2*A.β) := by
    apply (sum_scores Z hneg).trans
    apply add_le_add_left
    linarith only [Z.R_nonneg,hprice,h.cost,b.prec_small.2]
  rw [← h.sz]
  apply le_trans _ (numerical Z.good.beta.1 Z.good.beta.2 ht b.dpos)
  unfold cost
  rw [Prob.avg_add,Prob.avg_const_mul,Prob.avg_add,Prob.avg_add,Prob.avg_const,
    Prob.avg_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left h₁ _) (mul_le_mul_of_nonneg_left (sum_ratios Z)
      (by norm_num))) Z.good.beta.1.le) h₂

end Caps

theorem inputcaps (Z : OptResult A) (h : OptScaled p k Z) (b : OptBudget p k Z)
    (hprice : Z.R + ∑ e ∈ A.edges, Z.Q.avg (Z.d e) ≤ Z.E + optPrec p A)
    (hold : Z.R + A.g * (∑ e ∈ pairs A.old,
      Z.Q.avg (fun x => max 0 (Real.log (Z.K e x)))) ≤
      Z.E + 2 * (A.t:ℝ)^2 * A.g + optPrec p A)
    (hneg : ∀ e ∈ A.edges, Z.Q.avg (fun x => max 0 (-Z.d e x)) ≤ 2*A.β)
    (hcap : ∀ e ∈ A.edges, ∀ x, 0 < Z.Q.w x → Real.log (Z.Mdagger e x) ≤ A.L e + 2) :
    Z.Q.mass (fun x => ¬ Z.capEvent (sc p 165) x) ≤ ((sc p 164)⁻¹)^2 := by
  have h₁ := (Caps.mass_from_cost Z (sc p 165) hcap).trans (Caps.total Z h b hprice hold hneg)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (sc p 164))).trans b.arm_loss
  have hpos := mul_pos Z.good.beta.1 (sc_pos p 165)
  rw [mul_assoc] at h₂
  have hs := le_of_mul_le_mul_left (h₂.trans_eq (mul_one _).symm) hpos
  rw [inv_pow,← one_div]
  exact (le_div_iff₀ (pow_pos (sc_pos p 164) 2)).mpr hs

end R3.OptResult

end

/-! Control of products of indicator masks on active scopes. -/
noncomputable section
open scoped Classical
open Finset
namespace R3
open Opt Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

def Factored (A : OptProblem I V) (U : (I → V) → Prop) : Prop :=
  ∃ B : Fac I V, A.field B ∧ ∀ x, mulF B A.scopes x = if U x then 1 else 0

theorem Factored.single {S : Finset I} (hs : S ∈ A.scopes) {U : (I → V) → Prop}
    (h : Depends S U) : Factored A U := by
  let B : Fac I V := fun e x => if e = S then (if U x then 1 else 0) else 1
  refine ⟨B,?_,?_⟩
  · intro e _
    constructor
    · intro x y he
      by_cases hc : e = S
      · subst e
        simp [B,h x y he]
      · simp [B,hc]
    · intro x
      unfold B
      split_ifs <;> simp
  · intro x
    rw [mulF,prod_eq_single_of_mem S hs (fun e _ h => by simp [B,h])]
    simp [B]

theorem Factored.and {U T : (I → V) → Prop} (h : Factored A U) (g : Factored A T) :
    Factored A (fun x => U x ∧ T x) := by
  obtain ⟨B,hB,hx⟩ := h
  obtain ⟨C,hC,hy⟩ := g
  refine ⟨fun e x => B e x * C e x,?_,?_⟩
  · intro e he
    obtain ⟨h₁,h₂⟩ := hB e he
    obtain ⟨h₃,h₄⟩ := hC e he
    exact ⟨fun x y hxy => congrArg₂ (·*·) (h₁ x y hxy) (h₃ x y hxy),
      fun x => ⟨mul_nonneg (h₂ x).1 (h₄ x).1,
        (mul_le_of_le_one_right (h₂ x).1 (h₄ x).2).trans (h₂ x).2⟩⟩
  · intro x
    rw [mulF,prod_mul_distrib]
    change mulF B A.scopes x * mulF C A.scopes x = _
    rw [hx,hy]
    split_ifs <;> simp_all

theorem Factored.all {α : Type} (s : Finset α) (U : α → (I → V) → Prop)
    (h : ∀ i ∈ s, Factored A (U i)) :
    Factored A (fun x => ∀ i ∈ s, U i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, A.one_field, by simp [mulF]⟩
  | @insert i s hi ih =>
    simp only [forall_mem_insert]
    exact (h i (mem_insert_self _ _)).and (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Opt.marg_event {P : Prob (I → V)} (i : I) (S : V → Prop)
    (h : ∀ x, 0 < P.w x → S (x i)) : ∀ z, 0 < (P.marg i).w z → S z := by
  intro z hz
  by_contra hn
  apply hz.ne'
  rw [Prob.marg, Prob.map_w, Prob.mass, Prob.avg]
  refine sum_eq_zero fun x _ => ?_
  rcases (P.nn x).eq_or_lt with he|hx
  · rw [← he,zero_mul]
  have hne : x i ≠ z := fun he => hn (he ▸ h x hx)
  simp [hne]

namespace OptResult
variable (Z : OptResult A)

theorem log_mask {U : (I → V) → Prop} (h : Factored A U) (hu : 0 < Z.Q.mass U)
    (S : Finset I) (B : I → V → Prop) (hb : ∀ x, U x → ∀ i ∈ S, B i (x i)) :
    (1-A.β)*(1-A.η)*(-Real.log (Z.W.mass U)) +
      (∑ i ∈ S, (A.β-A.α i)*(-Real.log ((Z.Q.marg i).mass (B i)))) ≤
        -Real.log (Z.Q.mass U) + A.u₀ := by
  let P := restricted Z.Q U hu
  have hp : P.ac Z.Q := res_ac hu
  obtain ⟨F,hF,hU⟩ := h
  have htrue (x) (hx : 0 < P.w x) (e) (he : e ∈ A.scopes) : F e x = 1 := by
    have hm : (∏ e ∈ A.scopes, F e x) = 1 := by
      change mulF F A.scopes x = 1
      rw [hU,ite_eq_left (res_pos hx)]
    have hs : ∏ e ∈ A.scopes.erase e, F e x ≤ 1 :=
      prod_le_one₀ (fun i hi => ((hF i (mem_of_mem_erase hi)).2 x).1)
        (fun i hi => ((hF i (mem_of_mem_erase hi)).2 x).2)
    rw [← mul_prod_erase _ _ he] at hm
    exact le_antisymm ((hF e he).2 x).2
      (hm.symm.le.trans (mul_le_of_le_one_right ((hF e he).2 x).1 hs))
  have hcmp := Z.mask_compare hp hF htrue
  rw [show mulF F A.scopes = _ from funext hU] at hcmp
  have hkl : KL P Z.Q = -Real.log (Z.Q.mass U) := res_entropy hu
  rw [hkl] at hcmp
  refine le_trans (add_le_add (le_refl _) ?_) hcmp
  have hn (i : I) : 0 ≤ A.β-A.α i := by linarith [Z.good.beta.1,(Z.good.small i).2]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => mul_nonneg (hn i) (KL_nonneg (Prob.ac_map hp (fun x => x i)))))
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hn i)
  have hv : (P.marg i).ac (Z.Q.marg i) := Prob.ac_map hp _
  exact (event_cost hv (marg_event i (B i) fun x hx => hb x (res_pos hx) i hi)).2

include Z in
theorem u₀_nn : 0 ≤ A.u₀ :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) Z.good.omega

end OptResult

private lemma power_real {q a b w B u η x y : ℝ}
    (hq : 0 < q) (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hw : 0 < w) (hB : 0 < B) (hB₁ : B < 1/4)
    (hu : 0 ≤ u) (hη : 0 < η) (hη₁ : η < 1/10)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : (1-η)*w ≤ q)
    (hm : (1-B)*(1-η)*(-Real.log w) +
        ((B-x)*(-Real.log a)+(B-y)*(-Real.log b)) ≤ -Real.log q + u) :
    q ≤ Real.exp ((u+2*η)/B) * a^(1-(x+η)/B) * b^(1-(y+η)/B) := by
  let m := (1-B)*(1-η)
  let j := 1-m
  have hp : 0 ≤ m := mul_nonneg (by linarith) (by linarith)
  have hj : B ≤ j := by
    unfold j m
    nlinarith
  have ht : j ≤ B+η := by unfold j m; nlinarith
  have hcost (z : ℝ) (hz : 0 ≤ z) : j*(1-(z+η)/B) ≤ B-z := by
    have hn := mul_le_mul_of_nonneg_right hj (div_nonneg (add_nonneg hz hη.le) hB.le)
    rw [mul_div_cancel₀ _ hB.ne'] at hn
    linarith
  have hsub : Real.log w ≤ Real.log q + 2*η := by
    have ha' : 0 < 1-η := by linarith
    have hd' := Real.log_le_log (mul_pos ha' hw) hd
    rw [Real.log_mul ha'.ne' hw.ne'] at hd'
    linarith [log_near hη.le hη₁]
  have he := mul_le_mul_of_nonneg_right hj
    (show 0 ≤ (u + 2*η)/B by positivity)
  rw [mul_div_cancel₀ _ hB.ne'] at he
  rw [← Real.log_le_log_iff hq
    (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ha _)) (Real.rpow_pos_of_pos hb _)),
    Real.log_mul (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ha _)).ne'
      (Real.rpow_pos_of_pos hb _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos ha _).ne',
    Real.log_exp, Real.log_rpow ha, Real.log_rpow hb]
  apply le_of_mul_le_mul_left _ (hB.trans_le hj)
  have h₁ := mul_le_mul_of_nonpos_right (hcost x hx) (Real.log_nonpos ha.le ha₁)
  have h₂ := mul_le_mul_of_nonpos_right (hcost y hy) (Real.log_nonpos hb.le hb₁)
  have h₃ := mul_le_mul_of_nonneg_left hsub hp
  have h₄ : 0 ≤ j*η := mul_nonneg (hB.trans_le hj).le hη.le
  unfold j m at *
  linarith only [hm,h₁,h₂,h₃,h₄,he]

namespace OptResult
variable (Z : OptResult A)

theorem raw_rect (e : Finset I) (he : e ∈ A.edges) :
    PairPower Z.Q e A.deficit (Real.exp ((A.u₀+2*A.η)/A.β)) := by
  intro i j hij hij' U Vv
  subst e
  let T := fun x : I → V => U (x i) ∧ Vv (x j)
  have hd : Depends ({i,j} : Finset I) T := by
    intro x y hh
    simp only [T, hh i (by simp), hh j (by simp)]
  rcases (Z.Q.mass_nonneg T).eq_or_lt with hz|hq
  · rw [← hz]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg ((Z.Q.marg i).mass_nonneg _) _))
      (Real.rpow_nonneg ((Z.Q.marg j).mass_nonneg _) _)
  have ha : 0 < (Z.Q.marg i).mass U := by
    rw [Prob.marg,Prob.mass,Prob.avg_map]
    exact hq.trans_le (Z.Q.mass_mono fun _ h => h.1)
  have hb : 0 < (Z.Q.marg j).mass Vv := by
    rw [Prob.marg,Prob.mass,Prob.avg_map]
    exact hq.trans_le (Z.Q.mass_mono fun _ h => h.2)
  have hw := mass_pos_of_ac Z.ac_W hq
  let B := fun k => if k=i then U else Vv
  have hx : ∀ x, T x → ∀ a ∈ ({i,j}:Finset I), B a (x a) := by
    intro x h a ha'
    rcases mem_insert.mp ha' with rfl|ha'
    · simp [B,h.1]
    · rw [mem_singleton.mp ha']
      simpa [B,hij.symm] using h.2
  have hm := Z.log_mask (Factored.single (A.pair_scope he) hd) hq _ B hx
  rw [sum_insert (by simpa using hij),sum_singleton] at hm
  simp only [B,ite_true,ite_eq_right hij.symm] at hm
  exact power_real hq ha ((Z.Q.marg i).mass_le_one U) hb ((Z.Q.marg j).mass_le_one Vv)
    hw Z.good.beta.1 Z.good.beta.2 Z.u₀_nn Z.good.eta.1 Z.good.eta.2
    (Z.good.small i).1.le (Z.good.small j).1.le (Z.dual_upper _ (A.pair_scope he) T hd) hm

end OptResult
end R3

end

/-! Incidence charges and change of the prior. -/
noncomputable section
open scoped Classical
open Finset
namespace R3
open Opt Params
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}
variable {p k : ℕ}

theorem Opt.sum_incident (A : OptProblem I V) (h : A.Good) (i : I) :
    (∑ e ∈ A.edges, if i ∈ e then A.b i else 0) ≤ A.α i := by
  let E := A.edges.filter fun e => i ∈ e
  have he : E ⊆ univ.image (fun j : I => ({i,j} : Finset I)) := by
    intro e h₀
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h₀
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp h₁).1).2
    rcases mem_insert.mp h₂ with rfl|h₂
    · exact mem_image.mpr ⟨y,mem_univ _,rfl⟩
    · rw [mem_singleton.mp h₂]
      exact mem_image.mpr ⟨x,mem_univ _,pair_comm _ _⟩
  have hn : E.card ≤ A.t := (card_le_card he).trans
    (card_image_le.trans (card_univ.trans_le (Nat.le_of_lt h.size)))
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (E.card:ℝ) ≤ A.t by exact_mod_cast hn)
    (h.b_pos i).le).trans_eq ?_
  exact mul_div_cancel₀ _ (show (A.t:ℝ) ≠ 0 by exact_mod_cast h.t_pos.ne')

namespace OptResult
variable (Z : OptResult A)

theorem mdagger_pos {x} (hx : 0 < Z.Q.w x) {e} (he : e ∈ A.edges) :
    0 < Z.Mdagger e x := mul_pos (Z.pos x hx e he) (Real.exp_pos _)

theorem mdagger_log {x} (hx : 0 < Z.Q.w x) {e} (he : e ∈ A.edges) :
    A.c e * Real.log (Z.Mdagger e x) = A.c e * Real.log (Z.M e x) -
      ∑ i ∈ e, A.b i * Real.log ((Z.ν i).w (x i)/(A.π i).w (x i)) := by
  rw [Mdagger,rebase,Real.log_mul (Z.pos x hx e he).ne' (Real.exp_pos _).ne',
    Real.log_exp,← sub_eq_add_neg,mul_sub,mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ => by rw [← mul_assoc,
    mul_div_cancel₀ _ (Z.good.c_pos e).ne'])

theorem mdagger_dep {e} (he : e ∈ A.edges) : Depends e (Z.Mdagger e) := by
  intro x y hxy
  rw [Mdagger,rebase,rebase,(Z.price e he).1 x y hxy]
  exact congrArg (fun r => Z.M e y * Real.exp (-r))
    (sum_congr rfl fun i hi => by rw [hxy i hi])

theorem mdagger_nn {e} (he : e ∈ A.edges) (x) : 0 ≤ Z.Mdagger e x :=
  mul_nonneg ((Z.price e he).2.1 x).1 (Real.exp_pos _).le

theorem mdagger_price {e} (he : e ∈ A.edges) : Price Z.ν e (A.c e) A.b (Z.Mdagger e) :=
  (Z.price e he).2.2.rebased (Z.good.c_pos e) Z.nu_ac

theorem mdagger_avg {e} (he : e ∈ A.edges) : (Prob.pi Z.ν).avg (Z.Mdagger e) ≤ 1 :=
  (Z.mdagger_price he).avg_le_one (Z.good.c_pos _) (fun i _ => Z.good.b_le i e) (Z.mdagger_nn he)

end OptResult
end R3

end

/-! Quantitative graph deletion against three bounded masks.
One-sided upper tests as in §2 and §3 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting

variable {m M : ℝ}

lemma Scale.inv_small (s : Scale m M) {i : ℕ} (hi : 1 ≤ i) :
    (m^i)⁻¹ ≤ 1/100 := by
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  exact s.big.trans (le_self_pow₀ s.mo (by omega))

lemma Scale.inv_le (s : Scale m M) {i j : ℕ} (h : i ≤ j) :
    (m^j)⁻¹ ≤ (m^i)⁻¹ := inv_anti₀ (pow_pos s.mp _) (pow_le_pow_right₀ s.mo h)

lemma Scale.inv_factor (s : Scale m M) {i j : ℕ} (h : i < j) {c : ℝ}
    (hc : c ≤ 100) : c*(m^j)⁻¹ ≤ (m^i)⁻¹ := by
  have hp := s.mp
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  exact s.small_pow h hc

lemma exp_of_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/100) :
    Real.exp x ≤ 1+2*x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith

lemma Scale.del_mult (s : Scale m M) {d : ℕ} (hd : (d:ℝ) ≤ m^2) :
    (1+(m^200)⁻¹)^d ≤ 1+(m^120)⁻¹ := by
  have hp := s.mp
  let a := (d:ℝ)*(m^200)⁻¹
  have hn : 0 ≤ a := by unfold a;positivity
  have ha : a ≤ (m^198)⁻¹ := by
    exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (m^200)⁻¹)).trans_eq
      (by field_simp)
  have hu := ha.trans (s.inv_small (by decide))
  have hb : 2*a ≤ (m^120)⁻¹ := (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans
    (s.inv_factor (by decide) (by norm_num))
  calc
    _ ≤ Real.exp ((m^200)⁻¹)^d := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp ((m^200)⁻¹)]) _
    _ = Real.exp a := (Real.exp_nat_mul _ _).symm
    _ ≤ 1+2*a := exp_of_small hn hu
    _ ≤ _ := add_le_add_right hb _

lemma Scale.del_add (s : Scale m M) {d e : ℕ}
    (hd : (d:ℝ) ≤ m^2) (he : (e:ℝ) ≤ m^2) :
    (1+(m^200)⁻¹)^d * ((d:ℝ)*Real.exp ((e:ℝ)*M-M^200)) * (Real.exp M)^3 ≤
      Real.exp (-(M^40)) := by
  have hp := s.Mp
  have hsq : m^2 ≤ M := s.pw (by decide)
  have hd' := hd.trans hsq
  have hm : (1+(m^200)⁻¹)^d ≤ Real.exp M := by
    linarith [s.del_mult hd,s.inv_small (by decide : 1 ≤ 120),s.big,s.mM,Real.add_one_le_exp M]
  have hde := hd'.trans (show M ≤ Real.exp M by linarith [Real.add_one_le_exp M])
  calc
    _ ≤ Real.exp M * (Real.exp M * Real.exp (M*M-M^200)) * (Real.exp M)^3 := by
      have hh := he.trans hsq
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      norm_num
      have h1 := s.large_pow (by decide : 1 < 200) (by norm_num : (20:ℝ) ≤ 100)
      have h2 := s.large_pow (by decide : 2 < 200) (by norm_num : (4:ℝ) ≤ 100)
      have h3 := s.large_pow (by decide : 40 < 200) (by norm_num : (4:ℝ) ≤ 100)
      linarith

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {O S T D : Finset I} {E A A₀ : Finset (Finset I)}

def Cap (L : ℝ) (S : Finset I) (f : (I → V) → ℝ) : Prop :=
  Depends S f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ Real.exp L

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma cap_of_mask {f : (I → V) → ℝ} (h : 0 ≤ M) (hf : Depends S f) (hm : Mask f) :
    Cap M S f := ⟨hf,fun x => ⟨(hm _).1, (hm x).2.trans (Real.one_le_exp_iff.mpr h)⟩⟩

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma cap_const (h : 0 ≤ M) : Cap (V:=V) M (∅ : Finset I) (fun _ => 1) :=
  cap_of_mask h (dep_const _ _) (fun _ => ⟨zero_le_one,le_rfl⟩)

def integral3 (Q : Prob (I → V)) (A : Finset (Finset I)) (f g u : (I → V) → ℝ) :=
  (independent Q).avg (fun x => mulF (kernel Q) A x * (f x*g x*u x))

lemma integral3_nn {f g u : (I → V) → ℝ}
    (hf : Cap M S f) (hg : Cap M T g) (hu : Cap M D u) :
    0 ≤ integral3 Q A f g u :=
  (independent Q).avg_nonneg fun _ => mul_nonneg
    (prod_nonneg fun _ _ => Opt.kernel_nn _ _ _)
    (mul_nonneg (mul_nonneg (hf.2 _).1 (hg.2 _).1) (hu.2 _).1)

lemma Setup.all_two (s : Setup Q O E m M) {e : Finset I} (he : e ∈ E ∪ pairs O) :
    e.card = 2 := (mem_union.mp he).elim s.toFrame.two (fun h => (mem_powersetCard.mp h).2)

lemma Setup.num_le (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O) :
    (A.card:ℝ) ≤ m^2 := by
  have hc : A ⊆ pairs univ := fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _,s.all_two (ha he)⟩
  have h := (empty_frame hc).card_edge
  exact (show (A.card:ℝ) ≤ (Fintype.card I:ℝ)^2 by exact_mod_cast h).trans
    (pow_le_pow_left₀ (by positivity) s.size _)

lemma Setup.remove [Nonempty V] (s : Setup Q O E m M)
    (ha : A ⊆ E ∪ pairs O) (hsub : A₀ ⊆ A)
    {f g u : (I → V) → ℝ} (hf : Cap M S f) (hg : Cap M T g) (hu : Cap M D u)
    (hs : ∀ e ∈ A \ A₀, ¬e ⊆ S ∧ ¬e ⊆ T ∧ ¬e ⊆ D) :
    integral3 Q A f g u ≤
      (1+(m^120)⁻¹)*integral3 Q A₀ f g u + Real.exp (-(M^40)) := by
  let U : Fin 3 → Finset I := ![S,T,D]
  let F : Fin 3 → (I → V) → ℝ := ![f,g,u]
  let w : Fin 3 → (I → V) → ℝ := fun j x => F j x/Real.exp M
  have hw (j) : Depends (U j) (w j) ∧ Mask (w j) := by
    have h : Cap M (U j) (F j) := by
      fin_cases j
      · exact hf
      · exact hg
      · exact hu
    exact ⟨dep_fun h.1 (· / Real.exp M),fun x =>
      ⟨div_nonneg (h.2 x).1 (Real.exp_pos _).le,(div_le_one (Real.exp_pos _)).mpr (h.2 x).2⟩⟩
  have hh (j : Fin 3) (e : Finset I) (he : e ∈ A \ A₀) : ¬e ⊆ U j := by
    fin_cases j
    · exact (hs e he).1
    · exact (hs e he).2.1
    · exact (hs e he).2.2
  have hp := s.toScale.mp
  have hq := s.toScale.Mp
  have hd := graph_delete Q.marg (kernel Q) A A₀ (1+(m^200)⁻¹) M (M^200)
    U w hsub (fun _ he => s.all_two (ha he))
    (fun _ he => s.kc _ (mem_insert_of_mem (ha he))) (by simp;positivity) hq.le
    (fun _ he => s.ku _ (ha (mem_sdiff.mp he).1)) hw hh
  have heq (C : Finset (Finset I)) :
      (Prob.pi Q.marg).avg (fun x => mulF (kernel Q) C x * ∏ j, w j x) * (Real.exp M)^3 =
        integral3 Q C f g u := by
    rw [← Prob.avg_mul]
    apply avg_congr
    intro x _
    simp [Fin.prod_univ_three,w,F]
    field_simp
  have he := s.num_le ha
  have hc := s.num_le ((sdiff_subset (s:=A) (t:=A₀)).trans ha)
  rw [← heq A]
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (Real.exp M)^3)).trans ?_
  rw [mul_add,add_mul,mul_assoc,heq]
  exact add_le_add (mul_le_mul_of_nonneg_right (s.toScale.del_mult hc)
    (integral3_nn hf hg hu)) (s.toScale.del_add hc he)

end R3.Fitting

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}

def OptUpper (p : ℕ) (Z : OptResult A) : Prop :=
  ∀ h : (I → V) → ℝ, Mask h →
    Z.W.avg h ≤ (1 + optPrec p A) * (Prob.pi Z.ν).avg
      (fun x => mulF Z.K A.edges x * h x) + Real.exp (-sc p 720)

def OptFaceUpper (p k : ℕ) (Z : OptResult A) (ν : I → Prob V) : Prop :=
  ∀ f ∈ A.faces, FU ν Z.K (Z.F (energy p k)) f (1 + (sc p 50)⁻¹) (middle p) (sharp p)

def OptFaceLower (p k : ℕ) (Z : OptResult A) (ν : I → Prob V) (ε : ℝ) : Prop :=
  ∀ f ∈ A.faces, 1 - ε ≤ (Prob.pi ν).avg
    (fun x => kg Z.K f x * Z.F (energy p k) f x)

def OptFuAt (p : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (k : ℕ), 1 ≤ k → k ≤ p → ∀ (A : OptProblem I V) (Z : OptResult A),
      OptScaled p k Z → OptBudget p k Z → OptUpper p Z →
      OptFaceUpper p k Z Z.ν ∧
        ∀ (i : I) (L : ℝ), 0 ≤ L → A.α i * L ≤ 1 / vbase p ^ 2 →
          ∃ S : V → Prop, 1 - delta p / 2 ≤ (Z.ν i).mass S ∧
            ∀ ξ : Prob V, ξ.dom L (Z.ν i) → (∀ x, 0 < ξ.w x → S x) →
            OptFaceUpper p k Z (Function.update Z.ν i ξ)

def OptScreenAt (p : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (k : ℕ), 1 ≤ k → k ≤ p → ∀ (A : OptProblem I V) (Z : OptResult A),
      OptScaled p k Z → OptBudget p k Z →
      OptFaceUpper p k Z Z.ν → OptFaceLower p k Z Z.ν ((sc p 50)⁻¹) →
      ∀ i : I, ∃ S : V → Prop, 1 - delta p / 2 ≤ (Z.ν i).mass S ∧
        ∀ ξ : Prob V, (∀ x, 0 < ξ.w x → S x) →
          OptFaceLower p k Z (Function.update Z.ν i ξ) (delta p)

end R3

end

/-! The sharp shifted rectangle bound, before passing to the coarser family. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.OptResult
open Params
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {p k : ℕ}

theorem full_shift (Z : OptResult A) (h : OptScaled p k Z) (b : OptBudget p k Z)
    (e : Finset I) (he : e ∈ A.edges) (i : I) (L : ℝ) (hL : 0 ≤ L)
    (hl : A.α i * L ≤ 1 / vbase p ^ 2) (ξ : Prob V) (hξ : ξ.dom L (Z.ν i)) :
    KU (Function.update Z.ν i ξ) Z.K e (1 + optTol p A) (sc p 780) :=
  (Z.rect_strong h b e he (Z.raw_rect e he)).2 i L hL hl ξ hξ

end R3.OptResult

end

/-! Pair score exponential moments. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.OptResult
open Opt Params
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}
variable (Z : OptResult A)

theorem ac_nu : Z.Q.ac (Prob.pi Z.ν) := by
  refine ac_trans Z.ac (pi_ac fun i => ac_iff.mpr fun a ha => ?_)
  exact Z.nu_pos ha

theorem K_pos {x} (hx : 0 < Z.Q.w x) {e} (he : e ∈ A.edges) : 0 < Z.K e x := by
  rw [K,ite_eq_left he,kernel]
  have ht : 0 < Z.Qtilde.within e x := by
    linarith only [Z.Q.within_pos e hx, Z.smooth_le e he x]
  exact div_pos ht (prod_pos fun i _ => by rw [Z.Qtilde_marg]; exact pi_pos (Prob.ac_pos Z.ac_nu hx) i)

theorem K_dep (e : Finset I) : Depends e (Z.K e) := by
  intro x y hxy
  simp only [K,kernel_dep _ e x y hxy]

theorem K_nonneg (e : Finset I) (x : I → V) : 0 ≤ Z.K e x := by
  unfold K
  split
  · exact kernel_nn _ _ _
  · exact zero_le_one

theorem K_moment {e} (he : e ∈ A.edges) {f : (I → V) → ℝ}
    (hf : Depends e f) (hn : ∀ x, 0 ≤ f x) (hu : (Prob.pi Z.ν).avg f ≤ 1) :
    Z.Q.avg (fun x => f x / Z.K e x) ≤ 1 + 4*A.γ := by
  have hγ := Z.good.refresh_rate
  have h0 : 1 ≤ (1+4*A.γ)*(1-A.γ)^2 := by
    nlinarith [hγ.1,hγ.2,pow_pos hγ.1 3]
  have h1 : 0 ≤ 1+4*A.γ := by linarith [hγ.1]
  have hS : e.card ≤ 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2.le
  have hq (x : I → V) :
      Z.Q.within e x / (Prob.pi Z.ν).within e x ≤ (1+4*A.γ) * Z.K e x := by
    rw [Prob.within_pi,K,ite_eq_left he,kernel,funext Z.Qtilde_marg,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (prod_nonneg fun i _ => (Z.ν i).nn _)
    have h₂ : 0 ≤ Z.Q.within e x := Z.Q.mass_nonneg _
    exact (le_mul_of_one_le_left h₂ h0).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Z.smooth_dom e hS _) h1)
  have hd : Depends e (fun x => f x / Z.K e x) := fun x y hxy =>
    congrArg₂ (· / ·) (hf x y hxy) (Z.K_dep e x y hxy)
  rw [← disintegrate Z.ac_nu e hd]
  refine le_trans ?_ ((Prob.avg_const_mul _ (1+4*A.γ) f).trans_le (mul_le_of_le_one_right h1 hu))
  apply Prob.avg_mono
  intro x
  apply (mul_le_mul_of_nonneg_right (hq x) (div_nonneg (hn x) (Z.K_nonneg e x))).trans
  rcases (Z.K_nonneg e x).eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul]
    exact mul_nonneg h1 (hn x)
  rw [mul_assoc,mul_div_cancel₀ _ h.ne']

theorem d_moment (e : Finset I) (he : e ∈ A.edges) :
    Z.Q.avg (fun x => Real.exp (-Z.d e x / A.β)) ≤ 2 := by
  let r := A.c e / A.β
  let M := Z.Mdagger e
  let f := fun x => r*M x + (1-r)*1
  have hb := Z.good.beta.1
  have hr : 0 ≤ r := (div_pos (Z.good.c_pos e) hb).le
  have hs : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hb).mpr (Z.good.c_le e))
  have hv : Depends e f := by
    intro x y h
    simp only [f,M,Z.mdagger_dep he x y h]
  have h0 (x) : 0 ≤ f x := add_nonneg (mul_nonneg hr (Z.mdagger_nn he _)) (by positivity)
  have h1 : (Prob.pi Z.ν).avg f ≤ 1 := by
    unfold f M
    rw [Prob.avg_add,Prob.avg_const_mul,Prob.avg_const]
    linarith only [mul_le_mul_of_nonneg_left (Z.mdagger_avg he) hr]
  refine le_trans ?_ ((Z.K_moment he hv h0 h1).trans (by linarith [Z.good.refresh_rate.2]))
  refine Prob.avg_mono_w _ fun x hx => ?_
  have hk := Z.K_pos hx he
  have hm : 0 < M x := Z.mdagger_pos hx he
  rw [show -Z.d e x / A.β = r*Real.log (M x)+(1-r)*0 - Real.log (Z.K e x) by
    unfold r M d
    field_simp
    ring,Real.exp_sub,Real.exp_log hk]
  have hh := convexOn_exp.2 (Set.mem_univ (Real.log (M x))) (Set.mem_univ (0:ℝ))
    hr hs (by ring)
  simp only [smul_eq_mul,Real.exp_log hm,Real.exp_zero] at hh
  exact div_le_div_of_nonneg_right hh hk.le

end R3.OptResult

end

/-! Upper estimates on any two prescribed scopes. Retaining an old marginal
can leave one extra edge between the two scopes, requiring a second deletion.
See §3 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {m M : ℝ}

lemma Scale.exp_shrink (s : Scale m M) {i j : ℕ} (hi : 1 ≤ i) (hj : i < j)
    {c : ℝ} (hc : c ≤ M) :
    c * Real.exp (-(M^j)) ≤ Real.exp (-(M^i)) := by
  refine (mul_le_mul_of_nonneg_right (hc.trans (by linarith [Real.add_one_le_exp M] :
    M ≤ Real.exp M)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [s.large_pow hj (by norm_num : (2:ℝ) ≤ 100),le_self_pow₀ s.Mo (by omega : i ≠ 0)]

lemma Scale.delete_twice (s : Scale m M) {a b c : ℝ}
    (hc : 0 ≤ c) (h1 : a ≤ (1+(m^120)⁻¹)*b+Real.exp (-(M^40)))
    (h2 : b ≤ (1+(m^120)⁻¹)*c+Real.exp (-(M^40))) :
    a ≤ (1+(m^110)⁻¹)*c+Real.exp (-(M^39)) := by
  have hp := s.mp
  have hx := s.inv_small (by decide : 1 ≤ 120)
  have ha : 0 ≤ (m^120)⁻¹ := by positivity
  have he := s.exp_shrink (by decide : 1 ≤ 39) (by decide : 39 < 40)
    (by linarith [s.big,s.mM] : 3 ≤ M)
  have hm : (1+(m^120)⁻¹)^2 ≤ 1+(m^110)⁻¹ := by
    have h := s.inv_factor (by decide : 110 < 120) (by norm_num : (3:ℝ) ≤ 100)
    nlinarith only [h,hx,ha]
  have hu := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+(m^120)⁻¹)
  have hv := mul_le_mul_of_nonneg_right (show 1+(m^120)⁻¹ ≤ 2 by linarith only [hx])
    (Real.exp_pos (-(M^40))).le
  linarith only [h1,hu,hv,he,mul_le_mul_of_nonneg_right hm hc]

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {O S T : Finset I} {E : Finset (Finset I)}
  {f g : (I → V) → ℝ}

lemma Frame.edge_eq (G : Frame O E) {e : Finset I} (he : e ∈ E)
    (hS : S ∈ roots O E) (h : e ⊆ S) : e = S := by
  rcases rt_cases hS with rfl|rfl|⟨i,rfl⟩|hs
  · have := card_le_card h
    rw [G.two he,card_empty] at this
    omega
  · exact (G.free e he h).elim
  · have := card_le_card h
    rw [G.two he,card_singleton] at this
    omega
  · exact eq_of_subset_of_card_le h ((G.two hs).trans (G.two he).symm).le

lemma Frame.root_old (G : Frame O E) (hS : S ∈ roots O E) (hs : S ≠ O) :
    (O ∩ S).card ≤ 1 := by
  rcases rt_cases hS with rfl|he|⟨i,rfl⟩|he
  · simp
  · exact (hs he).elim
  · exact (card_le_card inter_subset_right).trans (by simp)
  · have hn : O ∩ S ≠ S := by
      intro h
      exact G.free S he (inter_eq_right.mp h)
    have hc := card_lt_card (show O ∩ S ⊂ S from ⟨inter_subset_right,fun h => hn (Subset.antisymm inter_subset_right h)⟩)
    rw [G.two he] at hc
    omega

lemma Frame.root_inter (G : Frame O E) (hS : S ∈ roots O E) (hT : T ∈ roots O E)
    (hst : S ≠ T) : (S ∩ T).card ≤ 1 := by
  by_cases hs : S = O
  · subst S
    exact G.root_old hT (Ne.symm hst)
  by_cases ht : T = O
  · subst T
    rw [inter_comm]
    exact G.root_old hS hst
  rcases rt_cases hS with rfl|he|⟨i,rfl⟩|he
  · simp
  · exact (hs he).elim
  · exact (card_le_card inter_subset_left).trans (by simp)
  have hn : S ∩ T ≠ S := by
    intro h
    exact hst (G.edge_eq he hT (inter_eq_left.mp h))
  have hc := card_lt_card (show S ∩ T ⊂ S from ⟨inter_subset_left,fun h => hn (Subset.antisymm inter_subset_left h)⟩)
  rw [G.two he] at hc
  omega

def localK (Q : Prob (I → V)) (E : Finset (Finset I)) (S : Finset I)
    (x : I → V) := if S ∈ E then kernel Q S x else 1

lemma Frame.localK_other (_G : Frame O E) (hS : S ∈ roots O E) (hs : S ≠ O)
    {x : I → V} (hx : 0 < (independent Q).w x) : localK Q E S x = kernel Q S x := by
  unfold localK
  by_cases he : S ∈ E
  · rw [ite_eq_left he]
  rw [ite_eq_right he]
  apply (ker_one Q hx _).symm
  rcases rt_cases hS with rfl|he'|⟨i,rfl⟩|he'
  · simp
  · contradiction
  · simp
  contradiction

lemma Frame.recover_root (G : Frame O E) (hS : S ∈ roots O E)
    {x : I → V} (hx : 0 < (independent Q).w x) :
    kernel Q (O ∩ S) x * localK Q E S x = kernel Q S x := by
  by_cases hs : S = O
  · subst S
    simp [localK,G.no_old]
  rw [ker_one Q hx (G.root_old hS hs),one_mul,G.localK_other hS hs hx]

omit [Fintype I] [Fintype V] in
def keep (E : Finset (Finset I)) (S T : Finset I) :=
  E.filter fun e => e = S ∨ e = T

omit [Fintype I] in
lemma keep_sub (E : Finset (Finset I)) (S T : Finset I) : keep E S T ⊆ E :=
  filter_subset _ _

lemma keep_equal (Q : Prob (I → V)) (E : Finset (Finset I)) (S : Finset I) :
    mulF (kernel Q) (keep E S S) = localK Q E S := by
  funext x
  simp [keep,mulF,prod_filter,localK]

lemma keep_ne (Q : Prob (I → V)) (E : Finset (Finset I)) (hst : S ≠ T) (x : I → V) :
    mulF (kernel Q) (keep E S T) x = localK Q E S x * localK Q E T x := by
  have he : keep E S T = keep E S S ∪ keep E T T := by ext;simp [keep];tauto
  have hd : Disjoint (keep E S S) (keep E T T) := by
    rw [disjoint_left]
    intro e h1 h2
    simp [keep] at h1 h2
    exact hst (h1.2.symm.trans h2.2)
  rw [he, mulF,prod_union hd]
  exact congrArg₂ (· * ·) (congrFun (keep_equal Q E S) x) (congrFun (keep_equal Q E T) x)

lemma localK_dep (Q : Prob (I → V)) (E : Finset (Finset I)) (S : Finset I) :
    Depends S (localK Q E S) := by
  intro x y h
  rw [localK,localK,Opt.kernel_dep Q S x y h]

lemma Setup.local_cap (s : Setup Q O E m M) (hm : Mask f) (hf : Depends S f) :
    Cap M S (fun x => localK Q E S x * f x) := by
  refine ⟨dep_mul (localK_dep _ _ _) hf,fun x => ?_⟩
  have hk : 0 ≤ localK Q E S x ∧ localK Q E S x ≤ Real.exp M := by
    unfold localK
    split
    next he => exact (s.kc _ (mem_insert_of_mem (mem_union_left _ he))).2 x
    next => exact ⟨zero_le_one,Real.one_le_exp_iff.mpr s.toScale.Mp.le⟩
  exact ⟨mul_nonneg hk.1 (hm x).1,(mul_le_of_le_one_right hk.1 (hm x).2).trans hk.2⟩

lemma Setup.first_delete [Nonempty V] (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (hT : T ∈ roots O E)
    (hf : Depends S f) (hg : Depends T g) (hfm : Mask f) (hgm : Mask g) :
    W (graph Q O E) (fun x => f x * g x) ≤
      (1+(m^120)⁻¹)*integral3 Q (keep E S T) f g (kernel Q O) + Real.exp (-(M^40)) := by
  have hk : Cap M O (kernel Q O) := s.kc _ (mem_insert_self ..)
  have hd := s.remove (A := E) subset_union_left (keep_sub E S T)
    (cap_of_mask s.toScale.Mp.le hf hfm) (cap_of_mask s.toScale.Mp.le hg hgm) hk
    (fun e he => by
      obtain ⟨he,hn⟩ := mem_sdiff.mp he
      exact ⟨fun h => hn (mem_filter.mpr ⟨he,Or.inl (s.edge_eq he hS h)⟩),
        fun h => hn (mem_filter.mpr ⟨he,Or.inr (s.edge_eq he hT h)⟩),s.free _ he⟩)
  rw [W_graph]
  refine le_trans (le_of_eq ?_) hd
  apply avg_congr
  intro x _
  ring

lemma pair_mean_nn (Q : Prob (I → V)) (S T : Finset I) (hfm : Mask f) (hgm : Mask g) :
    0 ≤ Q.avg (fun x => f x*CE Q (S ∩ T) g x) :=
  Q.avg_nonneg fun x => mul_nonneg (hfm x).1 (div_nonneg
    (cell_nonneg _ (fun y => mul_nonneg (Q.nn _) (hgm y).1) _) (within_nn _ _ _))

lemma retained_equal (G : Frame O E) (hS : S ∈ roots O E)
    (hf : Depends S f) (hg : Depends S g) (Q : Prob (I → V)) :
    integral3 Q (keep E S S) f g (kernel Q O) =
      Q.avg (fun x => f x * CE Q (S ∩ S) g x) := by
  have hD := dep_mul (localK_dep Q E S) (dep_mul hf hg)
  calc
    _ = (independent Q).avg (fun x => kernel Q O x * (localK Q E S x*(f x*g x))) := by
      apply avg_congr
      intro x _
      rw [keep_equal]
      ring
    _ = (independent Q).avg (fun x => kernel Q (O ∩ S) x * (localK Q E S x*(f x*g x))) :=
      ker_shrink Q O hD
    _ = (independent Q).avg (fun x => kernel Q S x * (f x*g x)) := by
      apply avg_congr
      intro x hx
      rw [← mul_assoc,G.recover_root hS hx]
    _ = Q.avg (fun x => f x*g x) := ker_test Q (dep_mul hf hg)
    _ = _ := by
      apply avg_congr
      intro x hx
      rw [inter_self,CE_same Q hg (Q.within_pos _ hx)]

lemma retained_ne (Q : Prob (I → V)) (E : Finset (Finset I)) (O : Finset I)
    (hst : S ≠ T) (hf : Depends S f) (hg : Depends T g) :
    integral3 Q (keep E S T) f g (kernel Q O) =
    (independent Q).avg (fun x => kernel Q (O ∩ (S ∪ T)) x *
      ((localK Q E S x*f x)*(localK Q E T x*g x))) := by
  rw [← ker_shrink Q O (dep_mul_union (dep_mul (localK_dep Q E S) hf)
    (dep_mul (localK_dep Q E T) hg))]
  apply avg_congr
  intro x _
  rw [keep_ne Q E hst]
  ring

lemma retained_point (G : Frame O E) (hS : S ∈ roots O E) (hT : T ∈ roots O E)
    (hst : S ≠ T) (hc : (O ∩ (S ∪ T)).card ≤ 1 ∨ S = O ∨ T = O)
    {x : I → V} (hx : 0 < (independent Q).w x) :
    kernel Q (O ∩ (S ∪ T)) x * ((localK Q E S x*f x)*(localK Q E T x*g x)) =
      (kernel Q S x*f x)*(kernel Q T x*g x) := by
  by_cases hs : S = O
  · subst S
    rw [inter_eq_left.mpr subset_union_left,G.localK_other hT (Ne.symm hst) hx]
    rw [localK,ite_eq_right G.no_old]
    ring
  by_cases ht : T = O
  · subst T
    rw [inter_eq_left.mpr subset_union_right,G.localK_other hS hst hx]
    rw [localK,ite_eq_right G.no_old]
    ring
  have hh := hc.resolve_right (not_or.mpr ⟨hs,ht⟩)
  rw [G.localK_other hS hs hx,G.localK_other hT ht hx,ker_one Q hx hh,one_mul]

lemma Setup.second_delete [Nonempty V] (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (hT : T ∈ roots O E) (hs : S ≠ O) (ht : T ≠ O)
    (hgt : ¬(O ∩ (S ∪ T)).card ≤ 1)
    (hf : Depends S f) (hg : Depends T g) (hfm : Mask f) (hgm : Mask g) :
    (independent Q).avg (fun x => kernel Q (O ∩ (S ∪ T)) x *
      ((localK Q E S x*f x)*(localK Q E T x*g x))) ≤
      (1+(m^120)⁻¹) * (independent Q).avg
        (fun x => (kernel Q S x*f x)*(kernel Q T x*g x)) + Real.exp (-(M^40)) := by
  let C := O ∩ (S ∪ T)
  have hs' := s.toFrame.root_old hS hs
  have ht' := s.toFrame.root_old hT ht
  have hc : C.card = 2 := by
    have h : C = (O ∩ S) ∪ (O ∩ T) := by ext; simp [C];tauto
    have hh := card_union_le (O ∩ S) (O ∩ T)
    change ¬C.card ≤ 1 at hgt
    rw [h] at hgt ⊢
    omega
  have hm : C ∈ E ∪ pairs O :=
    mem_union_right _ (mem_powersetCard.mpr ⟨inter_subset_left,hc⟩)
  have hd (e) (he : e ∈ ({C} : Finset (Finset I)) \ ∅) :
      ¬e ⊆ S ∧ ¬e ⊆ T ∧ ¬e ⊆ (∅ : Finset I) := by
    have he' : e = C := by simpa using he
    subst e
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have := card_le_card (subset_inter (show C ⊆ O from inter_subset_left) h)
      omega
    · have := card_le_card (subset_inter (show C ⊆ O from inter_subset_left) h)
      omega
    · have := card_le_card h
      rw [card_empty] at this
      omega
  have hp := s.remove (singleton_subset_iff.mpr hm) (empty_subset _)
    (s.local_cap hfm hf) (s.local_cap hgm hg) (cap_const s.toScale.Mp.le) hd
  simp only [integral3,mulF,prod_empty,prod_singleton,mul_one,one_mul] at hp
  refine hp.trans_eq ?_
  congr 2
  apply avg_congr
  intro x hx
  rw [s.toFrame.localK_other hS hs hx,s.toFrame.localK_other hT ht hx]

lemma Setup.mask_upper [Nonempty V] (s : Setup Q O E m M)
    (hS : S ∈ roots O E) (hT : T ∈ roots O E)
    (hf : Depends S f) (hg : Depends T g) (hfm : Mask f) (hgm : Mask g) :
    W (graph Q O E) (fun x => f x * g x) ≤
      (1+(m^110)⁻¹)*Q.avg (fun x => f x * CE Q (S ∩ T) g x) + Real.exp (-(M^39)) := by
  have hp := pair_mean_nn Q S T hfm hgm
  have hu := s.first_delete hS hT hf hg hfm hgm
  refine s.toScale.delete_twice hp hu ?_
  have htr : Q.avg (fun x => f x * CE Q (S ∩ T) g x) ≤
      (1+(m^120)⁻¹)*Q.avg (fun x => f x * CE Q (S ∩ T) g x) + Real.exp (-(M^40)) := by
    have := s.toScale.mp
    exact le_trans (le_mul_of_one_le_left hp (by simp;positivity))
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  by_cases he : S = T
  · subst T
    exact (retained_equal s.toFrame hS hf hg Q).trans_le htr
  rw [retained_ne Q E O he hf hg]
  have heq := ker_cross Q hf hg (s.toFrame.root_inter hS hT he)
  by_cases h : (O ∩ (S ∪ T)).card ≤ 1 ∨ S = O ∨ T = O
  · refine le_trans (le_of_eq ?_) htr
    exact (avg_congr _ fun _ hx => retained_point s.toFrame hS hT he h hx).trans heq
  · push Not at h
    rw [← heq]
    exact s.second_delete hS hT h.2.1 h.2.2 (not_le.mpr h.1) hf hg hfm hgm

end R3.Fitting

end

noncomputable section
open scoped Classical
open Finset Filter

namespace R3
open Params

def OptFaceLowerAt (p : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (k : ℕ), 1 ≤ k → k ≤ p → ∀ (A : OptProblem I V) (Z : OptResult A),
      OptScaled p k Z → OptBudget p k Z → OptUpper p Z →
      (∀ e ∈ A.edges, Z.Q.avg (fun x => Real.exp (-Z.d e x / A.β)) ≤ 2) →
      OptFaceLower p k Z Z.ν ((sc p 50)⁻¹)

end R3

end

/-! The capped density on a triple is bounded by the actual marginal.
In particular its deficit on a set of rows is controlled by one marginal. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.OptResult
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} (Z : OptResult A)

theorem kg_nonneg (f : Finset I) (x : I → V) : 0 ≤ kg Z.K f x := by
  apply prod_nonneg
  intro e _
  unfold K
  split
  · exact Opt.kernel_nn _ _ _
  · exact zero_le_one

theorem face_kg_dep (f : Finset I) : Depends f (kg Z.K f) := by
  intro x y he
  apply prod_congr rfl
  intro e h
  unfold K
  split
  · exact Opt.kernel_dep _ _ x y fun i hi => he i ((mem_powersetCard.mp h).1 hi)
  · rfl

theorem face_density_dep (D : ℝ) (f : Finset I) :
    Depends f (fun x => kg Z.K f x * Z.F D f x) := by
  intro x y h
  have hk := Z.face_kg_dep f x y h
  have hΓ : Z.Γ f x = Z.Γ f y := by
    unfold Γ
    rw [hk, show (∏ i ∈ f, (Z.ν i).w (x i)) = ∏ i ∈ f, (Z.ν i).w (y i) from
      prod_congr rfl fun i hi => congrArg (Z.ν i).w (h _ hi)]
  dsimp only
  rw [hk,F,F,hΓ,Opt.within_dep Z.Q f x y h]

theorem face_dom_point (D : ℝ) (f : Finset I) (hf : f ∈ A.faces) (x : I → V) :
    Z.Γ f x * Z.F D f x ≤ Z.Q.within f x := by
  have hΓ : 0 ≤ Z.Γ f x := mul_nonneg (prod_nonneg fun i _ => (Z.ν i).nn _)
    (Z.kg_nonneg f x)
  rcases hΓ.eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul]
    exact Z.Q.mass_nonneg _
  rw [F,ite_eq_left hf]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) h₀.le).trans_eq (mul_div_cancel₀ _ h₀.ne')

theorem face_dom (D : ℝ) (f : Finset I) (hf : f ∈ A.faces)
    (Φ : (I → V) → ℝ) (hφ : Depends f Φ) (hn : ∀ x, 0 ≤ Φ x) :
    (Prob.pi Z.ν).avg (fun x => kg Z.K f x * Z.F D f x * Φ x) ≤ Z.Q.avg Φ := by
  have ha : Z.Q.ac (Prob.pi Z.ν) := Opt.ac_iff.mpr fun x hx => by
    apply prod_pos
    intro i _
    exact (mul_pos (by linarith [Z.good.refresh_rate.2] : 0 < 1-A.γ)
      (hx.trans_le (Z.Q.marg_ge i x))).trans_le (Z.q_lower i _)
  rw [← Opt.disintegrate ha f hφ]
  apply Prob.avg_mono_w
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (hn x)
  rw [le_div_iff₀ ((Prob.pi Z.ν).within_pos f hx), mul_comm, ← mul_assoc, Prob.within_pi]
  exact Z.face_dom_point D f hf x

end R3.OptResult

end

/-! Soft singleton and pair masks in the triple test of Hexagon 2612.02598v2.
A tilted law and marginal Gibbs inequalities give the log comparison directly. -/

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.FaceTest
open Opt Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V} {f : Finset I} {u : I → V → ℝ} {v : Fac I V}

def fieldProduct (A : OptProblem I V) (φ : (I → V) → ℝ) : Prop :=
  ∃ B : Fac I V, A.field B ∧ mulF B A.scopes = φ

lemma single {S : Finset I} (hs : S ∈ A.scopes) {g : (I → V) → ℝ}
    (hg : Depends S g) (hm : Mask g) : fieldProduct A g := by
  let B : Fac I V := fun e x => if e = S then g x else 1
  refine ⟨B,?_,?_⟩
  · intro e _
    by_cases he : e = S
    · subst e
      simpa only [B,ite_true] using And.intro hg hm
    · simp only [B,ite_eq_right he]
      exact ⟨fun _ _ _ => rfl, fun _ => ⟨zero_le_one,le_rfl⟩⟩
  · funext x
    rw [mulF,prod_eq_single_of_mem S hs (fun e _ h => by simp [B,h])]
    simp [B]

lemma combine {g h : (I → V) → ℝ} (hg : fieldProduct A g) (hh : fieldProduct A h) :
    fieldProduct A (fun x => g x * h x) := by
  obtain ⟨B,hB,rfl⟩ := hg
  obtain ⟨C,hC,rfl⟩ := hh
  refine ⟨fun e x => B e x * C e x,?_,?_⟩
  · intro e he
    obtain ⟨hd,hm⟩ := hB e he
    obtain ⟨hd',hm'⟩ := hC e he
    exact ⟨fun x y h => congrArg₂ (·*·) (hd x y h) (hd' x y h),
      fun x => ⟨mul_nonneg (hm x).1 (hm' x).1,
        (mul_le_of_le_one_right (hm x).1 (hm' x).2).trans (hm x).2⟩⟩
  · funext x
    exact prod_mul_distrib

lemma many {J : Type} (s : Finset J) (g : J → (I → V) → ℝ)
    (hg : ∀ j ∈ s, fieldProduct A (g j)) : fieldProduct A (fun x => ∏ j ∈ s, g j x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, A.one_field, by funext x; simp [mulF]⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact combine (hg i (mem_insert_self ..)) (ih fun j hj => hg j (mem_insert_of_mem hj))

lemma pairs_inside (hf : f ∈ A.faces) : pairs f ⊆ A.edges := by
  intro e he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  exact (card_le_card (inter_subset_inter hs (Subset.refl _))).trans (mem_filter.mp hf).2

def test (f : Finset I) (u : I → V → ℝ) (v : Fac I V) (x : I → V) : ℝ :=
  maskOne f u x * kg v f x

structure Valid (f : Finset I) (u : I → V → ℝ) (v : Fac I V) : Prop where
  unary : ∀ i ∈ f, Mask (u i)
  binary : ∀ e ∈ pairs f, Depends e (v e) ∧ Mask (v e)

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma Valid.mask (h : Valid f u v) : Mask (test f u v) := by
  intro x
  have hu : 0 ≤ maskOne f u x := prod_nonneg fun i hi => (h.unary i hi _).1
  have hv : 0 ≤ kg v f x := prod_nonneg fun e he => ((h.binary e he).2 _).1
  refine ⟨mul_nonneg hu hv, (mul_le_of_le_one_right hu ?_).trans ?_⟩
  · exact prod_le_one₀ (fun _ he => ((h.binary _ he).2 _).1)
      (fun _ he => ((h.binary _ he).2 _).2)
  exact prod_le_one₀ (fun _ hi => (h.unary _ hi _).1) (fun _ hi => (h.unary _ hi _).2)

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma Valid.dep (h : Valid f u v) : Depends f (test f u v) := by
  intro x y he
  exact congrArg₂ (·*·) (prod_congr rfl fun i hi => congrArg (u i) (he i hi))
    (prod_congr rfl fun e hs => (h.binary e hs).1 _ _
      fun i hi => he i ((mem_powersetCard.mp hs).1 hi))

lemma Valid.field (h : Valid f u v) (hf : f ∈ A.faces) : fieldProduct A (test f u v) := by
  apply combine
  · exact many f (fun i x => u i (x i)) fun i hi =>
      single (A.single_scope i) (fun x y h => congrArg (u i) (h i (mem_singleton_self _)))
        (fun _ => h.unary i hi _)
  exact many (pairs f) v fun e he =>
    single (A.pair_scope (pairs_inside hf he)) (h.binary e he).1 (h.binary e he).2

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma pos_part {s : Finset I} {g : I → ℝ} (h : 0 < ∏ i ∈ s, g i)
    (hn : ∀ i ∈ s, 0 ≤ g i) (i : I) (hi : i ∈ s) : 0 < g i := by
  refine (hn i hi).lt_of_ne ?_
  intro hz
  exact h.ne' (prod_eq_zero hi hz.symm)

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma Valid.pos (h : Valid f u v) (x : I → V) (hx : 0 < test f u v x) :
    0 < maskOne f u x ∧ ∀ i ∈ f, 0 < u i (x i) := by
  have ht := pos_of_mul_pos_left hx
    (show 0 ≤ kg v f x from prod_nonneg fun e he => ((h.binary e he).2 _).1)
  exact ⟨ht,pos_part ht (fun i hi => (h.unary i hi _).1)⟩

section
variable (Z : OptResult A) {P : Prob (I → V)} {φ : (I → V) → ℝ}

lemma soft_comparison (ha : P.ac Z.Q) (hc : fieldProduct A φ)
    (hp : ∀ x, 0 < P.w x → 0 < φ x) :
    (1-A.β)*(1-A.η)*(-Real.log (Z.W.avg φ)) +
      (∑ i, (A.β-A.α i)*KL (P.marg i) (Z.Q.marg i)) +
      (1-A.β)*P.avg (fun x => Real.log (φ x)) ≤ KL P Z.Q + A.u₀ := by
  obtain ⟨B,hB,rfl⟩ := hc
  have hpos (x) (hx : 0 < P.w x) : ∀ S ∈ A.scopes, 0 < B S x :=
    pos_part (I := Finset I) (hp x hx) (fun i hi => ((hB i hi).2 _).1)
  obtain ⟨H,hH,he⟩ := Z.field_comparison ha hB hpos
  have hz : P.avg (fun x => Real.log (mulF B A.scopes x)) = P.avg (A.logH B) :=
    avg_eq fun x hx => Real.log_prod (fun e he => (hpos x hx e he).ne')
  rw [hz]
  have hcmp := Z.var_le ha hH
  rw [he] at hcmp
  have hv := Z.remainder ha
  have hu : P.avg Z.grad ≤ Z.E + 2*(A.t:ℝ)^2*A.ω :=
    (P.avg_mono_w (g := fun _ => Z.E + 2*(A.t:ℝ)^2*A.ω)
      fun x hx => Z.grad_upper x (Prob.ac_pos ha hx)).trans_eq (P.avg_const _)
  have hw : 0 ≤ A.penalty Z.Q :=
    mul_nonneg Z.good.omega (sum_nonneg fun _ _ => tv_ge _ _ _)
  unfold OptProblem.valueAt at hcmp hv
  unfold OptProblem.u₀
  linarith only [hcmp,hv,hu,hw,Z.penalty_lt P,mul_nonneg (sq_nonneg (A.t:ℝ)) Z.good.omega]

lemma soft_lower (ha : P.ac Z.Q) (h : Valid f u v)
    (hp : ∀ x, 0 < P.w x → 0 < test f u v x) :
    A.β*P.avg (fun x => Real.log (test f u v x)) -
      ∑ i ∈ f, (A.β-A.α i)*Real.log ((Z.Q.marg i).avg (u i)) ≤
      ∑ i, (A.β-A.α i)*KL (P.marg i) (Z.Q.marg i) := by
  have hb (i : I) : 0 ≤ A.β-A.α i := by linarith [Z.good.beta.1,(Z.good.small i).2]
  have hl : P.avg (fun x => Real.log (test f u v x)) ≤
      P.avg (fun x => ∑ i ∈ f, Real.log (u i (x i))) := by
    apply P.avg_mono_w
    intro x hx
    obtain ⟨hm,hu⟩ := h.pos x (hp x hx)
    rw [← Real.log_prod (fun i hi => (hu i hi).ne')]
    apply Real.log_le_log (hp x hx)
    exact mul_le_of_le_one_right hm.le (prod_le_one₀
      (fun _ he => ((h.binary _ he).2 _).1) (fun _ he => ((h.binary _ he).2 _).2))
  rw [P.avg_sum] at hl
  apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hl Z.good.beta.1.le) le_rfl)
  rw [mul_sum, ← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ f)
    (fun i _ _ => mul_nonneg (hb i) (KL_nonneg (Prob.ac_map ha (fun x => x i)))))
  apply sum_le_sum
  intro i hi
  have hi' := gibbs_log (Prob.ac_map ha (fun x => x i)) (u i)
    (fun y => (h.unary i hi y).1) (marg_event i (fun y => 0 < u i y)
      fun x hx => (h.pos x (hp x hx)).2 i hi)
  rw [Prob.avg_map] at hi'
  have hn : P.avg (fun x => Real.log (u i (x i))) ≤ 0 :=
    P.avg_le fun x => Real.log_nonpos (h.unary i hi _).1 (h.unary i hi _).2
  have hα := mul_nonpos_of_nonneg_of_nonpos (Z.good.small i).1.le hn
  change _ - Real.log ((Z.Q.marg i).avg (u i)) ≤ KL (P.marg i) (Z.Q.marg i) at hi'
  linarith only [mul_le_mul_of_nonneg_left hi' (hb i), hα]

lemma soft_log (hf : f ∈ A.faces) (h : Valid f u v)
    (hq : 0 < Z.Q.avg (test f u v)) :
    0 < Z.W.avg (test f u v) ∧ (∀ i ∈ f, 0 < (Z.Q.marg i).avg (u i)) ∧
    Real.log (Z.Q.avg (test f u v)) ≤
      (1-A.β)*(1-A.η)*Real.log (Z.W.avg (test f u v)) +
      (∑ i ∈ f, (A.β-A.α i)*Real.log ((Z.Q.marg i).avg (u i))) + A.u₀ := by
  let g := test f u v
  let P : Prob (I → V) :=
    { w := fun x => Z.Q.w x * g x / Z.Q.avg g
      nn := fun x => div_nonneg (mul_nonneg (Z.Q.nn _) (h.mask x).1) hq.le
      total := by rw [← sum_div]; exact div_self hq.ne' }
  have ha : P.ac Z.Q := by intro x hx; simp [P,hx]
  have hp (x) (hx : 0 < P.w x) : 0 < g x :=
    pos_of_mul_pos_right (by simpa using (lt_div_iff₀ hq).mp hx) (Z.Q.nn _)
  refine ⟨Z.mass_pos_avg ha g (fun x => (h.mask x).1) hp,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx⟩ := P.pos_some
    refine sum_pos' (fun y _ => mul_nonneg ((Z.Q.marg i).nn y) (h.unary i hi y).1)
      ⟨x i,mem_univ _,mul_pos ((Prob.ac_pos ha hx).trans_le (Z.Q.marg_ge _ _))
        ((h.pos _ (hp _ hx)).2 _ hi)⟩
  have hkl : KL P Z.Q = P.avg (fun x => Real.log (g x)) - Real.log (Z.Q.avg g) := by
    rw [← P.avg_const (Real.log (Z.Q.avg g)),← P.avg_sub]
    apply avg_eq
    intro x hx
    have hz := Prob.ac_pos ha hx
    rw [show P.w x / Z.Q.w x = g x / Z.Q.avg g by
      change _ * _ / _ / _ = _
      field_simp, Real.log_div (hp _ hx).ne' hq.ne']
  have hi := soft_comparison Z ha (h.field hf) hp
  have hj := soft_lower Z ha h hp
  change KL P Z.Q = P.avg (fun x => Real.log (test f u v x)) -
    Real.log (Z.Q.avg (test f u v)) at hkl
  rw [hkl] at hi
  linarith only [hi,hj]

end
end R3.FaceTest

end

/-! Lower bounds on the discounted charges, and local tails. -/
noncomputable section
open scoped Classical
open Finset
namespace R3.OptResult
open Opt Params
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}
variable {p k : ℕ} (Z : OptResult A)

theorem d_neg (e : Finset I) (he : e ∈ A.edges) :
    Z.Q.avg (fun x => max 0 (-Z.d e x)) ≤ 2*A.β := by
  refine le_trans ?_ ((Z.Q.avg_mul _ A.β).trans_le
    (mul_le_mul_of_nonneg_right (Z.d_moment e he) Z.good.beta.1.le))
  apply Z.Q.avg_mono
  intro x
  have ha := Real.add_one_le_exp (-Z.d e x / A.β)
  exact max_le (mul_nonneg (Real.exp_pos _).le Z.good.beta.1.le)
    ((div_le_iff₀ Z.good.beta.1).mp (by linarith))

theorem mdagger_cap (b : OptBudget p k Z) (e : Finset I) (he : e ∈ A.edges)
    (x) (hx : 0 < Z.Q.w x) : Real.log (Z.Mdagger e x) ≤ A.L e + 2 := by
  have hc := Z.good.c_pos e
  have hb : A.β/2 ≤ A.c e := by
    unfold OptProblem.c
    split <;> linarith [Z.good.gap.2,Z.good.beta.1]
  have ht : 2 ≤ (A.t:ℝ) := by
    have h : 2 ≤ A.t := Z.good.futures.trans
      ((card_le_univ _).trans (Nat.le_of_lt Z.good.size))
    exact_mod_cast h
  have hu (i : I) : -A.c e ≤ A.b i * Real.log ((Z.ν i).w (x i)/(A.π i).w (x i)) := by
    have hv := pi_pos (Prob.ac_pos Z.ac hx) i
    have hl := Real.log_le_log Z.good.refresh_rate.1 ((le_div_iff₀ hv).mpr (Z.nu_lower _ _))
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (Z.good.b_pos i).le)
    rw [OptProblem.b,div_mul_eq_mul_div,le_div_iff₀ (show 0 < (A.t:ℝ) by linarith)]
    linarith only [mul_le_mul_of_nonneg_left ht hc.le,hb,b.ref_small i]
  have hsum := sum_le_sum (s:=e) fun i _ => hu i
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp (mem_filter.mp he).1).2] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  have hm := Real.log_le_log (Z.pos x hx e he) ((Z.price e he).2.1 x).2
  rw [Real.log_exp] at hm
  apply le_of_mul_le_mul_left _ hc
  rw [Z.mdagger_log hx he]
  linarith only [mul_le_mul_of_nonneg_left hm hc.le,hsum]

theorem log_ratio {e} (he : e ∈ A.edges) :
    Z.Q.avg (fun x => Real.log (Z.Mdagger e x / Z.K e x)) ≤ 4*A.γ := by
  have ht := log_bound (P:=Z.Q) (fun x => Z.Mdagger e x / Z.K e x)
    fun _ hx => div_pos (Z.mdagger_pos hx he) (Z.K_pos hx he)
  linarith only [ht,Z.K_moment he (Z.mdagger_dep he) (Z.mdagger_nn he) (Z.mdagger_avg he)]

theorem logK_pospart {e} (he : e ∈ A.edges) :
    Z.Q.avg (fun x => max 0 (Real.log (Z.K e x))) ≤
      Z.Q.avg (fun x => Real.log (Z.K e x)) + 2 := by
  have hm := Z.K_moment he (f:=fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
    (Prob.pi Z.ν).avg_one.le
  refine le_trans ?_ (add_le_add (le_refl _) (hm.trans (by linarith [Z.good.refresh_rate.2])))
  rw [← Prob.avg_add]
  refine Z.Q.avg_mono_w fun x hx => ?_
  have hk := Z.K_pos hx he
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hk)
  rw [Real.log_inv] at hl
  rw [one_div]
  exact max_le (by linarith) (le_add_of_nonneg_right (inv_nonneg.mpr hk.le))

theorem score_tail {e} (he : e ∈ A.edges) :
    (A.β - A.c e) * Z.Q.avg (fun x => max 0 (Real.log (Z.K e x))) ≤
      Z.Q.avg (Z.d e) + (2*A.g + 4*A.γ) := by
  have heq : Z.Q.avg (Z.d e) =
      (A.β-A.c e)*Z.Q.avg (fun x => Real.log (Z.K e x)) -
        A.c e * Z.Q.avg (fun x => Real.log (Z.Mdagger e x / Z.K e x)) := by
    rw [← Prob.avg_const_mul,← Prob.avg_const_mul,← Prob.avg_sub]
    refine avg_eq fun x hx => ?_
    rw [d,Real.log_div (Z.mdagger_pos hx he).ne' (Z.K_pos hx he).ne']
    ring
  have hn := sub_nonneg.mpr (Z.good.c_le e)
  have hg : A.β - A.c e ≤ A.g := by
    unfold OptProblem.c
    split <;> linarith [Z.good.gap.1]
  have hc : A.c e ≤ 1 := (Z.good.c_le e).trans (by linarith [Z.good.beta.2])
  have h₁ := mul_le_mul_of_nonneg_left (Z.logK_pospart he) hn
  have h₂ := mul_le_mul_of_nonneg_left (Z.log_ratio he) (Z.good.c_pos e).le
  linarith only [heq,hg,h₁,h₂,mul_le_mul_of_nonneg_right hc Z.good.refresh_rate.1.le]

theorem score_tail_sum :
    A.g * (∑ e ∈ pairs A.old, Z.Q.avg (fun x => max 0 (Real.log (Z.K e x)))) ≤
      (∑ e ∈ A.edges, Z.Q.avg (Z.d e)) + (A.t:ℝ)^2 * (2*A.g+4*A.γ) := by
  have ho : A.edges.filter (fun e => e ⊆ A.old) = pairs A.old := by
    ext e
    simp only [OptProblem.edges,mem_filter,pairs,mem_powersetCard]
    refine ⟨fun h => ⟨h.2,h.1.1.2⟩,fun h => ⟨⟨⟨subset_univ _,h.2⟩,?_⟩,h.1⟩⟩
    have hh : e ∩ A.future = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      (mem_sdiff.mp (h.1 (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2
    simp [OptProblem.allowed,hh]
  have hn : 0 ≤ 2*A.g+4*A.γ := by linarith [Z.good.gap.1,Z.good.refresh_rate.1]
  have hs := sum_le_sum (s:=A.edges) (fun _ he => Z.score_tail he)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  refine le_trans ?_ (hs.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (edge_card A Z.good) hn)))
  rw [← ho,mul_sum,sum_filter]
  refine sum_le_sum fun e _ => ?_
  unfold OptProblem.c
  split <;> simp

end R3.OptResult

end

/-! From nonnegative local tests to signed fields with controlled
integrated error. See the marginal fitting step of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {E A : Finset (Finset I)} {S T O : Finset I}
  {m M : ℝ} {f g : (I → V) → ℝ}

def Low (Q : Prob (I → V)) (O : Finset I) (E : Finset (Finset I)) (m M : ℝ) : Prop :=
  ∀ S ∈ roots O E, ∀ f : (I → V) → ℝ, Depends S f → Mask f →
    (1-(m^40)⁻¹)*Q.avg f - Real.exp (-(M^10)) ≤ W (graph Q O E) f

lemma Setup.factor_upper (s : Setup Q O E m M)
    (h : A ⊆ E) (x : I → V) :
    mulF (kernel Q) A x ≤ Real.exp (M^2) := by
  calc
    _ ≤ ∏ _e ∈ A, Real.exp M :=
      Finset.prod_le_prod₀ (fun _ _ => Opt.kernel_nn _ _ _) (fun _ he =>
        ((s.kc _ (mem_insert_of_mem (mem_union_left _ (h he)))).2 x).2)
    _ = Real.exp ((A.card:ℝ)*M) := by rw [prod_const,Real.exp_nat_mul]
    _ ≤ _ := by
      rw [Real.exp_le_exp,sq]
      exact mul_le_mul_of_nonneg_right ((s.num_le (h.trans subset_union_left)).trans
        (s.toScale.pw (by decide))) s.toScale.Mp.le

lemma Setup.factor_root (s : Setup Q O E m M) (hS : S ∈ roots O E)
    {x : I → V} (hx : 0 < (independent Q).w x) :
    kernel Q O x * mulF (kernel Q) E x ≤ kernel Q S x * Real.exp (M+M^2) := by
  have hu := ((s.kc O (mem_insert_self ..)).2 x).2
  have he := s.factor_upper (Subset.rfl : E ⊆ E) x
  have hf : 0 ≤ mulF (kernel Q) E x := prod_nonneg fun _ _ => Opt.kernel_nn _ _ _
  have hg := mul_le_mul hu he hf (Real.exp_pos _).le
  by_cases hs : S = O
  · subst S
    exact mul_le_mul_of_nonneg_left (he.trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left s.toScale.Mp.le))) (Opt.kernel_nn _ _ _)
  rw [Real.exp_add]
  by_cases h : S ∈ E
  · rw [mulF,← mul_prod_erase _ _ h,← mul_assoc,mul_comm (kernel Q O x),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hu (s.factor_upper (erase_subset S E) x)
      (prod_nonneg fun _ _ => Opt.kernel_nn _ _ _) (Real.exp_pos _).le) (Opt.kernel_nn _ _ _)
  have hh := s.toFrame.localK_other hS hs hx
  rw [localK,ite_eq_right h] at hh
  rw [← hh,one_mul]
  exact hg

lemma Setup.slice_cap (s : Setup Q O E m M) (hS : S ∈ roots O E) (x : I → V) :
    4 * slice S (graph Q O E) x ≤ Real.exp (M^4)*Q.within S x := by
  let f : (I → V) → ℝ := fun y => if proj S y = proj S x then 1 else 0
  have hf : Depends S f := by
    intro y z hyz
    simp only [f,proj_eq.mpr hyz]
  have he : Q.avg f = Q.within S x := by
    rw [Prob.within_res,Prob.res,Prob.map_w]
    apply avg_congr
    intro y _
    unfold f
    split <;> split <;> first | rfl | contradiction
  have hw : slice S (graph Q O E) x = W (graph Q O E) f := by
    simp only [f,W,slice,cell,mul_ite,mul_one,mul_zero]
  have haux : 4*Real.exp (M+M^2) ≤ Real.exp (M^4) := by
    calc
      _ ≤ Real.exp M * Real.exp (M+M^2) :=
        mul_le_mul_of_nonneg_right (by linarith [s.big,s.toScale.mM,Real.add_one_le_exp M])
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have h1 := s.toScale.large_pow (by decide : 2 < 4) (by norm_num : (3:ℝ) ≤ 100)
        nlinarith [s.big,s.toScale.mM]
  have hb : W (graph Q O E) f ≤ Real.exp (M+M^2)*Q.within S x := by
    rw [W_graph,← he,← ker_test Q hf,← Prob.avg_const_mul]
    apply Prob.avg_mono_w
    intro y hy
    exact (mul_le_mul_of_nonneg_right (s.factor_root hS hy)
      (by unfold f;split <;> norm_num : 0 ≤ f y)).trans_eq (by ring)
  rw [hw]
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right haux (within_nn _ _ _)

lemma cell_avg_add (Q : Prob (I → V)) (S : Finset I) (f g : (I → V) → ℝ)
    (x : I → V) : CE Q S (fun y => f y+g y) x = CE Q S f x+CE Q S g x := by
  simp only [CE,dens,slice,mul_add,cell_add,add_div]

lemma cell_avg_div (Q : Prob (I → V)) (S : Finset I) (f : (I → V) → ℝ)
    (x : I → V) (c : ℝ) : CE Q S (fun y => f y/c) x = CE Q S f x/c := by
  unfold CE dens slice
  rw [div_right_comm]
  simp only [cell,Finset.sum_div,mul_div_assoc,ite_div,zero_div]

lemma cell_avg_neg (Q : Prob (I → V)) (S : Finset I) (g : (I → V) → ℝ)
    (x : I → V) : CE Q S (fun y => -g y) x = -CE Q S g x := by
  simp only [CE,dens,slice,cell,mul_neg]
  rw [← neg_div,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp

lemma scaled_error (s : Scale m M) :
    8*Real.exp (M^4)*Real.exp (-(M^10)) ≤ Real.exp (-(M^6)) := by
  have h1 := s.large_pow (by decide : 4 < 10) (by norm_num : (4:ℝ) ≤ 100)
  have h2 := s.large_pow (by decide : 6 < 10) (by norm_num : (4:ℝ) ≤ 100)
  have h3 := s.large_pow (by decide : 1 < 10) (by norm_num : (4:ℝ) ≤ 100)
  rw [pow_one] at h3
  have h4 : 8 ≤ Real.exp M := by linarith [Real.add_one_le_exp M,s.big,s.mM]
  calc
    _ ≤ Real.exp M * Real.exp (M^4) * Real.exp (-(M^10)) := by gcongr
    _ ≤ _ := by rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp];linarith [s.Mp]

private lemma signed_calc {t a b c d e k : ℝ}
    (ht : 0 ≤ t) (hb : b ≤ t)
    (h1 : (a+c)/2 ≤ (1+d)*((b+t)/2)+e)
    (h2 : (1-k)*t-e ≤ c)
    (hd : 0 ≤ d) (hk : d ≤ k) (he : 0 ≤ e) :
    a-b ≤ 4*k*t+4*e := by
  nlinarith [mul_le_mul_of_nonneg_left hb hd, mul_le_mul_of_nonneg_right hk ht]

lemma Setup.positive_signed [Nonempty V] (s : Setup Q O E m M) (hl : Low Q O E m M)
    (hS : S ∈ roots O E) (hT : T ∈ roots O E)
    (hf : Depends S f) (hg : Depends T g) (hfm : Mask f) (hgm : ∀ x, |g x| ≤ 1) :
    W (graph Q O E) (fun x => f x * g x) -
      Q.avg (fun x => f x * CE Q (S ∩ T) g x) ≤
        4*(m^40)⁻¹*Q.avg f + 4*Real.exp (-(M^10)) := by
  let g' := fun x => (g x+1)/2
  have hg' : Depends T g' := dep_fun hg (fun y => (y+1)/2)
  have hm' : Mask g' := by
    intro x
    unfold g'
    constructor <;> linarith [abs_le.mp (hgm x)]
  have hb := s.mask_upper hS hT hf hg' hfm hm'
  have hce (x : I → V) (hx : 0 < Q.w x) :
      CE Q (S ∩ T) g' x = (CE Q (S ∩ T) g x + 1)/2 := by
    unfold g'
    rw [cell_avg_div,cell_avg_add,CE_same Q (dep_const (S ∩ T) 1) (Q.within_pos _ hx)]
  have he : Q.avg (fun x => f x * CE Q (S ∩ T) g' x) =
      (Q.avg (fun x => f x * CE Q (S ∩ T) g x) + Q.avg f)/2 := by
    rw [← Prob.avg_add,div_eq_mul_inv,← Prob.avg_mul]
    exact avg_congr _ fun x hx => by rw [hce x hx];ring
  have hw : W (graph Q O E) (fun x => f x*g' x) =
      (W (graph Q O E) (fun x => f x*g x) + W (graph Q O E) f)/2 := by
    rw [← W_add,div_eq_mul_inv,← W_mul]
    exact W_congr fun _ _ => by unfold g';ring
  rw [he,hw] at hb
  have hp := s.toScale.mp
  have hs := s.toScale
  have herr : Real.exp (-(M^39)) ≤ Real.exp (-(M^10)) :=
    Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ hs.Mo (by decide)))
  have hb' := hb.trans (add_le_add le_rfl herr)
  refine signed_calc (t := Q.avg f) (a := W (graph Q O E) (fun x => f x*g x))
    (c := W (graph Q O E) f) (b := Q.avg (fun x => f x * CE Q (S ∩ T) g x))
    (d := (m^110)⁻¹) (k := (m^40)⁻¹) (e := Real.exp (-(M^10)))
    (Q.avg_nonneg fun x => (hfm x).1) ?_
    hb' (hl S hS f hf hfm)
    (by positivity) (hs.inv_le (by decide)) (Real.exp_pos _).le
  · apply Q.avg_mono
    intro x
    exact mul_le_of_le_one_right (hfm x).1
      ((le_abs_self _).trans (CE_abs Q _ zero_le_one hgm x))



lemma Setup.mask_signed [Nonempty V] (s : Setup Q O E m M) (hl : Low Q O E m M)
    (hS : S ∈ roots O E) (hT : T ∈ roots O E)
    (hf : Depends S f) (hg : Depends T g) (hfm : Mask f) (hgm : ∀ x, |g x| ≤ 1) :
    |W (graph Q O E) (fun x => f x * g x) -
      Q.avg (fun x => f x * CE Q (S ∩ T) g x)| ≤
        4*(m^40)⁻¹*Q.avg f + 4*Real.exp (-(M^10)) := by
  refine abs_le.mpr ⟨?_,s.positive_signed hl hS hT hf hg hfm hgm⟩
  have h := s.positive_signed hl hS hT hf (dep_fun hg Neg.neg) hfm
    (fun x => by simpa using hgm x)
  simp only [cell_avg_neg,mul_neg,W,Prob.avg,sum_neg_distrib] at h
  unfold W Prob.avg
  linarith only [h]

lemma Setup.signed [Nonempty V] (s : Setup Q O E m M) (hl : Low Q O E m M)
    (hS : S ∈ roots O E) (hT : T ∈ roots O E)
    (hf : Depends S f) (hg : Depends T g) (hfm : ∀ x, |f x| ≤ Real.exp (M^4))
    (hgm : ∀ x, |g x| ≤ 1) :
    |W (graph Q O E) (fun x => f x * g x) -
      Q.avg (fun x => f x * CE Q (S ∩ T) g x)| ≤
      (m^24)⁻¹ * Q.avg (fun x => |f x|) + Real.exp (-(M^6)) := by
  let B := Real.exp (M^4)
  have hb : 0 < B := Real.exp_pos _
  let p := fun x => max (f x) 0 / B
  let q := fun x => max (-f x) 0 / B
  have hp : Mask p := fun x => ⟨div_nonneg (le_max_right ..) hb.le,
    (div_le_one hb).mpr (max_le ((abs_le.mp (hfm x)).2) hb.le)⟩
  have hq : Mask q := fun x => ⟨div_nonneg (le_max_right ..) hb.le,
    (div_le_one hb).mpr (max_le ((neg_le_abs _).trans (hfm x)) hb.le)⟩
  have h1 := s.mask_signed hl hS hT (dep_fun hf (fun u => max u 0/B)) hg hp hgm
  have h2 := s.mask_signed hl hS hT (dep_fun hf (fun u => max (-u) 0/B)) hg hq hgm
  have hd (x : I → V) : f x = B*(p x-q x) := by
    unfold p q
    rw [← sub_div,mul_div_cancel₀ _ hb.ne']
    grind
  have ha (x : I → V) : |f x| = B*(p x+q x) := by
    unfold p q
    rw [← add_div,mul_div_cancel₀ _ hb.ne',abs_eq_max_neg]
    grind
  let c := fun u : (I → V) → ℝ => W (graph Q O E) (fun x => u x*g x) -
    Q.avg (fun x => u x * CE Q (S ∩ T) g x)
  have hsub : c f = B*(c p-c q) := by
    have he (v : (I → V) → ℝ) (x : I → V) :
        f x*v x = B*(p x*v x-q x*v x) := by rw [← sub_mul,← mul_assoc,← hd]
    unfold c
    simp only [he,W_cmul,W_sub,Q.avg_const_mul,Q.avg_sub]
    ring
  have hsum : Q.avg (fun x => |f x|) = B*(Q.avg p+Q.avg q) := by
    simp only [ha,Q.avg_const_mul,Q.avg_add]
  change |c f| ≤ _
  rw [hsub,abs_mul,abs_of_pos hb]
  have hh : |c p-c q| ≤
      (4*(m^40)⁻¹*Q.avg p+4*Real.exp (-(M^10))) +
      (4*(m^40)⁻¹*Q.avg q+4*Real.exp (-(M^10))) :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  refine (mul_le_mul_of_nonneg_left hh hb.le).trans ?_
  have hre := mul_le_mul_of_nonneg_right
    (s.toScale.inv_factor (by decide : 24 < 40) (by norm_num : (4:ℝ) ≤ 100))
    (Q.avg_nonneg (f := fun x => |f x|) fun _ => abs_nonneg _)
  have he : 8*B*Real.exp (-(M^10)) ≤ Real.exp (-(M^6)) := scaled_error s.toScale
  rw [hsum] at hre ⊢
  linarith only [hre,he]

lemma Setup.ready [Nonempty V] (s : Setup Q O E m M) (hl : Low Q O E m M) :
    Ready Q O E m M := by
  refine ⟨graph_nn _ _ _,?_,fun _ hs => s.slice_cap hs,?_⟩
  · intro U hu x hx
    have hpos := (graph_nn Q O E x).lt_of_ne (Ne.symm hx)
    obtain ⟨S,hS,hsub⟩ := fit_extra_scopes O E U hu
    exact (graph_positives (O := O) (E := E) (T := insert O (scopes O E))
      (Or.inl rfl) hpos S hS).trans_le (within_mono _ hsub _)
  · exact fun _ hs _ ht _ _ hf hg hb hc => s.signed hl hs ht hf hg hb hc

end R3.Fitting

end

/-! Isolating a vertex in a product of pair factors. This is the
independent product version of the rooted estimate in §§2–3 of
Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {Q : Prob (I → V)} {O S T : Finset I} {E A : Finset (Finset I)}
  {m M : ℝ} {i j : I}

def link (Q : Prob (I → V)) (i j : I) (w y : V) : ℝ :=
  kernel Q {i,j} (fun l => if l = j then y else w)

lemma link_eq (Q : Prob (I → V)) (i j : I) (x : I → V) :
    link Q i j (x i) (x j) = kernel Q {i,j} x := by
  apply Opt.kernel_dep
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  split <;> grind

lemma link_avg (Q : Prob (I → V)) (hij : i ≠ j) (f : V → V → ℝ) :
    (independent Q).avg (fun x => f (x i) (x j)) =
      (Q.marg i).avg (fun w => (Q.marg j).avg (f w)) := by
  rw [← Prob.avg_pi_splice Q.marg {i} (fun x => f (x i) (x j))]
  rw [← Prob.avg_pi_apply Q.marg i (fun w => (Q.marg j).avg (f w))]
  apply avg_congr
  intro x _
  rw [← Prob.avg_pi_apply Q.marg j (f (x i))]
  apply avg_congr
  intro y _
  simp [splice, Ne.symm hij]

lemma link_degree (Q : Prob (I → V)) (hij : i ≠ j) {y : V} (hy : 0 < (Q.marg j).w y) :
    (Q.marg i).avg (fun w => link Q i j w y) = 1 := by
  let f : (I → V) → ℝ := fun x => if x j = y then 1 else 0
  have hf : Depends {i,j} f := fun x z h => by unfold f;rw [h j (by simp)]
  have he : Q.avg f = (Q.marg j).w y := by
    rw [Prob.marg,Prob.map_w]
    unfold f Prob.mass
    exact avg_congr _ fun x _ => by split <;> rfl
  have h1 := ker_test Q hf
  have h2 := link_avg Q hij (fun w z => link Q i j w z * (if z = y then 1 else 0))
  simp only [link_eq] at h2
  unfold f at h1 he
  rw [he, h2] at h1
  have hc (w : V) :
      (Q.marg j).avg (fun z => link Q i j w z * (if z = y then 1 else 0)) =
        link Q i j w y * (Q.marg j).w y := by
    simp [Prob.avg,mul_comm]
  simp only [hc,Prob.avg_mul] at h1
  exact (mul_right_cancel₀ hy.ne' (h1.trans (one_mul _).symm))

lemma link_ku (Q : Prob (I → V)) (hij : i ≠ j) {lam H : ℝ}
    (ku : KU Q.marg (kernel Q) {i,j} lam H) (u v : V → ℝ) (hu : Mask u) (hv : Mask v) :
    (Q.marg i).avg (fun w => (Q.marg j).avg (fun y => link Q i j w y * u w * v y)) ≤
      lam * (Q.marg i).avg u * (Q.marg j).avg v + Real.exp (-H) := by
  let b (l : I) := if l = i then u else v
  have hb (l) (_ : l ∈ ({i,j} : Finset I)) : Mask (b l) := by
    unfold b
    split <;> assumption
  have h := ku b hb
  rw [← link_avg Q hij (fun w z => link Q i j w z * u w * v z)]
  simp only [maskOne,prod_insert (show i ∉ ({j} : Finset I) by simp [hij]),prod_singleton,
    b,ite_true,ite_eq_right (Ne.symm hij)] at h
  simpa only [link_eq,mul_assoc] using h

def leaves (A : Finset (Finset I)) (i : I) := univ.filter fun j => ({i,j}:Finset I) ∈ A

def without (A : Finset (Finset I)) (i : I) := A.filter fun e => i ∉ e

def row (Q : Prob (I → V)) (A : Finset (Finset I)) (i : I) (j : I) (w y : V) :=
  if j ∈ leaves A i then link Q i j w y else 1

lemma leaf_iff : j ∈ leaves A i ↔ ({i,j}:Finset I) ∈ A := by simp [leaves]

lemma Setup.leaf_ne (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O)
    (hj : j ∈ leaves A i) : i ≠ j := by
  intro he
  subst j
  have h := s.all_two (ha (leaf_iff.mp hj))
  simp at h

lemma Setup.row_cap (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O) (i : I) :
    PairStar.Cap (row Q A i) M := by
  intro j w y
  unfold row
  split
  next hj =>
    exact (s.kc _ (mem_insert_of_mem (ha (leaf_iff.mp hj)))).2 _
  next => exact ⟨zero_le_one,Real.one_le_exp_iff.mpr s.toScale.Mp.le⟩

lemma Setup.row_upper (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O) (i : I) :
    PairStar.Upper (Q.marg i) Q.marg (row Q A i) ((m^200)⁻¹) (M^200) := by
  intro j u v hu hv
  by_cases hj : j ∈ leaves A i
  · simp only [row,hj,ite_true]
    exact link_ku Q (s.leaf_ne ha hj) (s.ku _ (ha (leaf_iff.mp hj))) _ _ hu hv
  · simp only [row,hj,ite_false,one_mul,Prob.avg_const_mul,Prob.avg_mul]
    have h1 := (Q.marg i).avg_nonneg (f:=u) fun _ => (hu _).1
    have h2 := (Q.marg j).avg_nonneg (f:=v) fun _ => (hv _).1
    have hp := s.toScale.mp
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left h1 (by simp;positivity)) h2)
      (le_add_of_nonneg_right (Real.exp_pos _).le)

lemma Setup.degree (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O) (i : I)
    {x : I → V} (hx : 0 < (independent Q).w x) (j : I) :
    (Q.marg i).avg (fun w => row Q A i j w (x j)) = 1 := by
  by_cases hj : j ∈ leaves A i
  · simp only [row,hj,ite_true]
    exact link_degree Q (s.leaf_ne ha hj) (Opt.pi_pos hx j)
  · simp [row,hj,Prob.avg_one]

lemma Setup.exposed (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O) (i : I) :
    A.filter (fun e => i ∈ e) = (leaves A i).image (fun j => ({i,j} : Finset I)) := by
  ext e
  constructor
  · intro h
    obtain ⟨he,hi⟩ := mem_filter.mp h
    obtain ⟨j,k,_,rfl⟩ := card_eq_two.mp (s.all_two (ha he))
    rcases mem_insert.mp hi with h|h
    · subst i
      exact mem_image.mpr ⟨k,leaf_iff.mpr he,rfl⟩
    · have : i = k := mem_singleton.mp h
      subst i
      exact mem_image.mpr ⟨j,leaf_iff.mpr (by rw [pair_comm];exact he),pair_comm _ _⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨leaf_iff.mp hj,mem_insert_self ..⟩

lemma Setup.incident (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O) (i : I)
    (x : I → V) :
    mulF (kernel Q) A x =
      mulF (kernel Q) (without A i) x * PairStar.val (row Q A i) (leaves A i) x (x i) := by
  have he := prod_filter_mul_prod_filter_not (s:=A) (fun e => i ∈ e) (fun e => kernel Q e x)
  rw [s.exposed ha i,prod_image] at he
  · rw [mulF,← he,mul_comm]
    refine congrArg (fun y => mulF (kernel Q) (without A i) x * y) ?_
    apply prod_congr rfl
    intro j hj
    rw [row,ite_eq_left hj,link_eq]
  · intro j hj k _ heq
    change ({i,j}:Finset I) = {i,k} at heq
    have h : j ∈ ({i,k} : Finset I) := by rw [← heq];simp
    exact mem_singleton.mp ((mem_insert.mp h).resolve_left (Ne.symm (s.leaf_ne ha hj)))

lemma without_dep (Q : Prob (I → V)) (A : Finset (Finset I)) (i : I) :
    Depends (univ.erase i) (mulF (kernel Q) (without A i)) := by
  intro x y hxy
  apply prod_congr rfl
  intro e he
  apply Opt.kernel_dep
  intro j hj
  have h : i ∉ e := (mem_filter.mp he).2
  exact hxy j (mem_erase.mpr ⟨fun heq => h (heq ▸ hj),mem_univ _⟩)

lemma Setup.row_update (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O) (i : I)
    (x y : I → V) :
    mulF (kernel Q) A (splice {i} y x) =
      mulF (kernel Q) (without A i) x * PairStar.val (row Q A i) (leaves A i) x (y i) := by
  rw [s.incident ha i,without_dep Q A i (splice {i} y x) x
    (fun j hj => by simp [splice,(mem_erase.mp hj).1])]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro j hj
  simp [splice,Ne.symm (s.leaf_ne ha hj)]

lemma Setup.row_integral (s : Setup Q O E m M) (ha : A ⊆ E ∪ pairs O)
    {f : (I → V) → ℝ} (hf : Depends S f) (hi : i ∉ S) :
    (independent Q).avg (fun x => mulF (kernel Q) A x * f x) =
    (independent Q).avg (fun x =>
      mulF (kernel Q) (without A i) x * f x *
        PairStar.Z (Q.marg i) (row Q A i) (leaves A i) x) := by
  rw [← Prob.avg_pi_splice Q.marg {i} (fun x => mulF (kernel Q) A x * f x)]
  rw [Prob.avg_comm]
  apply avg_congr
  intro x _
  rw [PairStar.Z,← Prob.avg_pi_apply Q.marg i,← Prob.avg_const_mul]
  apply avg_congr
  intro y _
  rw [s.row_update ha i,hf (splice {i} y x) x
    (fun j hj => by simp [splice, (show j ≠ i from fun h => hi (h ▸ hj))])]
  ring

end R3.Fitting

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

def OptTestsAt (p : ℕ) : Prop :=
  OptFuAt p → OptFaceLowerAt p →
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (k : ℕ), 1 ≤ k → k ≤ p → ∀ (A : OptProblem I V) (Z : OptResult A),
      OptScaled p k Z → OptBudget p k Z → OptUpper p Z →
      BoundedFac (Z.F (energy p k)) A.faces (faceCap p k) ∧
      OptTests p k Z Z.ν ∧
      ∀ (i : I) (L : ℝ), 0 ≤ L → A.α i * L ≤ 1 / vbase p ^ 2 →
        ∃ S : V → Prop, 1 - delta p ≤ (Z.ν i).mass S ∧
          ∀ ξ : Prob V, ξ.dom L (Z.ν i) → (∀ x, 0 < ξ.w x → S x) →
          OptTests p k Z (Function.update Z.ν i ξ)

end R3

end
