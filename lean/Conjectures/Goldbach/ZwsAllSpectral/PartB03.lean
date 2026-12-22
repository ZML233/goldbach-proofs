import Conjectures.Goldbach.ZwsAllSpectral.PartB02
import Conjectures.Goldbach.ZwsAll.Batch21
import Conjectures.Goldbach.ZwsAllSpectral.PartB01
import Conjectures.Goldbach.ZwsAllSpectral.Blend01

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatFrameJoint -/
section
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
variable (c : Board) (N : ℕ)
def jointMoment (s d e : Finset ℕ)
    (ψ : LocalFamily s) (χ : Family d e) : ℂ :=
  ∑ i ∈ c.sample N, (c.density N i : ℂ) *
    localEval s ψ (prod i) * tensorEval d e χ (prod i)
def principalOrdered (d : Finset ℕ) : ℝ :=
  principalMass (c.sample N) (c.density N) prod d / ((N:ℝ)/6)
def jointGram (s d e : Finset ℕ) : ℝ :=
  gram (c.sample N) (maskedWeight c N (level s) (baseAlpha s N))
    (fun d i => column N d (prod i)) d e
theorem principalOrdered_le {M : ℝ} (d : Finset ℕ) (hM : c.L N (fun _ => 1)/((N:ℝ)/6) ≤ M) :
    principalOrdered c N d ≤ M := by
  unfold principalOrdered
  refine (div_le_div_of_nonneg_right
    (principalMass_le (c.sample N) (c.density N) prod d (fun i _ => c.density_nonneg N i))
    (by positivity)).trans ?_
  simpa [Board.L] using hM
theorem joint_gram_expansion {s d e : Finset ℕ} {U : ℕ} (hN : 0 < N)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hα : 0 < baseAlpha s N)
    (hunit : ∀ i ∈ c.sample N, (prod i).Coprime (level s)) :
    ((baseAlpha s N*((N:ℝ)/6)*jointGram c N s d e : ℝ):ℂ) =
      ∑ ψ : LocalFamily s, ∑ χ : Family d e,
        baseTensorCoeff s N ψ * tensorCoeff d e N χ * jointMoment c N s d e ψ χ := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold jointGram gram jointMoment
  rw [mul_sum, Complex.ofReal_sum]
  simp only [mul_sum]
  simp_rw [sum_comm (t := c.sample N)]
  apply sum_congr rfl
  intro i hi
  have hscale : baseAlpha s N*((N:ℝ)/6)*maskedWeight c N (level s) (baseAlpha s N) i =
      c.density N i * baseMask s N (prod i) := by
    unfold maskedWeight baseMask
    split_ifs
    · field_simp [hα.ne', hN'.ne']
    · ring
  rw [← mul_assoc, ← mul_assoc, hscale, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul]
  by_cases hn : prod i ≤ N
  · have hcols : (column N d (prod i) : ℂ) * (column N e (prod i) : ℂ) =
        ∑ χ : Family d e, tensorCoeff d e N χ * tensorEval d e χ (prod i) := by
      rw [← Complex.ofReal_mul, tensor_expansion hd he hn]
    rw [show (c.density N i : ℂ) * (baseMask s N (prod i) : ℂ) *
          (column N d (prod i):ℂ) * (column N e (prod i):ℂ) =
        (c.density N i : ℂ) * (baseMask s N (prod i):ℂ) *
          ((column N d (prod i):ℂ) * (column N e (prod i):ℂ)) by ring,
      baseTensor_expansion hs hn (hunit i hi), hcols]
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro ψ _
    apply sum_congr rfl
    intro χ _
    ring
  · have hz := c.density_zero hN (not_le.mp hn).le
    simp [hz]
theorem joint_principal_value {s d e : Finset ℕ} {U : ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hunit : ∀ i ∈ c.sample N, (prod i).Coprime (level s)) :
    baseTensorCoeff s N (fun _ => 1) * tensorCoeff d e N (tensorPrincipal d e) *
      jointMoment c N s d e (fun _ => 1) (tensorPrincipal d e) =
        (baseAlpha s N : ℂ) *
          ((if d=e then principalMass (c.sample N) (c.density N) prod d else 0 : ℝ):ℂ) := by
  rw [baseTensorCoeff_principal hs, tensor_principal_coeff]
  by_cases h : d=e
  · subst e
    simp only [ite_true, mul_one]
    unfold jointMoment principalMass
    rw [Complex.ofReal_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [← toCharacter_eval hs, toCharacter_principal,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hunit i hi)),
      mul_one, tensor_principal_eval hd hd, union_self]
    split_ifs <;> simp
  · simp [h]
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
variable (c : Board) (N : ℕ)
theorem joint_nonprincipal_weighted {s d e : Finset ℕ} {U : ℕ} (hN : 0 < N)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (hα : 0 < baseAlpha s N)
    (hunit : ∀ i ∈ c.sample N, (prod i).Coprime (level s))
    (h3 : ∀ p∈ s,3≤ p) :
    |jointGram c N s d e - (if d=e then principalOrdered c N d else 0)| ≤
      singleWeight d e/((N:ℝ)/6) *
        ∑ ψ : LocalFamily s, majorBase s ψ *
          ∑ χ ∈ univ.filter (fun χ : Family d e =>
            ψ ≠ (fun _ => 1) ∨ χ ≠ tensorPrincipal d e),
            ‖jointMoment c N s d e ψ χ‖ := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  let α := baseAlpha s N
  let X := (N:ℝ)/6
  have hX : 0 < X := by dsimp [X]; positivity
  let principal : LocalFamily s := fun _ => 1
  let entry (ψ : LocalFamily s) (χ : Family d e) :=
    baseTensorCoeff s N ψ * tensorCoeff d e N χ * jointMoment c N s d e ψ χ
  have h := joint_gram_expansion c N hN hs hd he hα hunit
  change ((((α*X*jointGram c N s d e):ℝ):ℂ)) =
    ∑ ψ : LocalFamily s, ∑ χ : Family d e, entry ψ χ at h
  have hsplit : (∑ ψ : LocalFamily s, ∑ χ : Family d e, entry ψ χ) =
      entry principal (tensorPrincipal d e) +
      ∑ ψ : LocalFamily s, ∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ := by
    have hinner (ψ : LocalFamily s) :
        (∑ χ : Family d e, entry ψ χ) =
          (if ψ=principal then entry principal (tensorPrincipal d e) else 0) +
          ∑ χ ∈ univ.filter (fun χ : Family d e =>
            ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ := by
      by_cases hψ : ψ=principal
      · subst ψ
        simp only [ite_true, ne_eq, not_true_eq_false, false_or]
        have hf : (univ.filter (fun χ : Family d e => ¬ χ = tensorPrincipal d e)) =
            univ.erase (tensorPrincipal d e) := by
          ext χ
          simp
        rw [hf, add_sum_erase _ _ (mem_univ _)]
      · simp [hψ]
    rw [sum_congr rfl (fun ψ _ => hinner ψ), sum_add_distrib]
    simp
  rw [hsplit] at h
  have hp := joint_principal_value c N hs hd he hunit
  change entry principal (tensorPrincipal d e) = _ at hp
  rw [hp] at h
  have hscale : α * X * (if d=e then principalOrdered c N d else 0) =
      α*(if d=e then principalMass (c.sample N) (c.density N) prod d else 0) := by
    unfold principalOrdered X
    split_ifs
    · field_simp
    · ring
  have hrem : (((α*X*(jointGram c N s d e -
       (if d=e then principalOrdered c N d else 0)) : ℝ):ℂ)) =
      ∑ ψ : LocalFamily s, ∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ := by
    rw [mul_sub, hscale, Complex.ofReal_sub, Complex.ofReal_mul α, h]
    ring
  have hsweight : 0≤ singleWeight d e := by
    unfold singleWeight colH
    exact prod_nonneg fun _ _ => by unfold localH; positivity
  have herr : ‖(∑ ψ : LocalFamily s, ∑ χ ∈ univ.filter (fun χ : Family d e =>
        ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), entry ψ χ : ℂ)‖ ≤
      α*singleWeight d e*(∑ ψ : LocalFamily s, majorBase s ψ *
        ∑ χ ∈ univ.filter (fun χ : Family d e =>
          ψ ≠ principal ∨ χ ≠ tensorPrincipal d e), ‖jointMoment c N s d e ψ χ‖) := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro ψ hψ
    refine (norm_sum_le _ _).trans ?_
    rw [←mul_assoc,mul_sum]
    apply sum_le_sum
    intro χ hχ
    unfold entry
    rw [norm_mul,norm_mul]
    have h1 := baseTensor_major N hs h3 ψ
    have h2 := tensorCoeff_norm hd he χ
    have h3' : 0≤ majorBase s ψ := by
      unfold majorBase
      exact prod_nonneg fun p hp=>majorLocal_nonneg (h3 p.val p.property) (ψ p)
    have h := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hα.le h3')
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)
  rw [←hrem,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hα hX)] at herr
  apply le_of_mul_le_mul_left _ (mul_pos hα hX)
  convert herr using 1
  field_simp [hX.ne']
  ring
end
end Second.Frames
end
end

/- LoghatFrameJointSum -/
section
section
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
variable (c : Board)
theorem jointMoment_eq {s d e : Finset ℕ} {N U : ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (ψ : LocalFamily s) (χ : Family d e) :
    jointMoment c N s d e ψ χ =
      complexMass c N (fun n => toCharacter s ψ n * toCharacter (d∪e) χ n) := by
  unfold jointMoment complexMass tensorEval
  apply sum_congr rfl
  intro i hi
  change _ = (c.density N i : ℂ) * (toCharacter s ψ (prod i) * toCharacter (d∪e) χ (prod i))
  rw [toCharacter_eval hs, toCharacter_eval (union_primes hd he)]
  unfold localEval
  ring
theorem sum_jointMoment_eq {s d e : Finset ℕ} {N U : ℕ}
    (hs : ∀ p ∈ s, p.Prime)
    (hd : d ∈ labels (level s) N U) (he : e ∈ labels (level s) N U)
    (ψ : LocalFamily s) :
    (∑ χ ∈ univ.filter (fun χ : Family d e =>
      ψ ≠ (fun _ => 1) ∨ χ ≠ tensorPrincipal d e),
      ‖jointMoment c N s d e ψ χ‖) =
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (level (d∪e)) =>
      toCharacter s ψ ≠ 1 ∨ χ ≠ 1),
      ‖complexMass c N (fun n => toCharacter s ψ n * χ n)‖ := by
  let E := completeCharacters (union_primes hd he)
  rw [sum_filter, sum_filter]
  symm
  calc
    _ = ∑ χ : Family d e,
      if toCharacter s ψ ≠ 1 ∨ E χ ≠ 1 then
        ‖complexMass c N (fun n => toCharacter s ψ n * E χ n)‖ else 0 := by
      exact (Equiv.sum_comp E (fun χ =>
        if toCharacter s ψ ≠ 1 ∨ χ ≠ 1 then
          ‖complexMass c N (fun n => toCharacter s ψ n * χ n)‖ else 0)).symm
    _ = _ := by
      apply sum_congr rfl
      intro χ hχ
      change (if toCharacter s ψ ≠ 1 ∨ toCharacter (d∪e) χ ≠ 1 then
        ‖complexMass c N (fun n => toCharacter s ψ n * toCharacter (d∪e) χ n)‖ else 0) = _
      have hψ : toCharacter s ψ ≠ 1 ↔ ψ ≠ (fun _ => 1) :=
        not_congr (toCharacter_eq_one hs ψ)
      have hχ' : toCharacter (d∪e) χ ≠ 1 ↔ χ ≠ tensorPrincipal d e :=
        not_congr (toCharacter_eq_one (union_primes hd he) χ)
      simp only [hψ, hχ', jointMoment_eq c hs hd he]
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor)
variable (c : Board) {s d e : Finset ℕ} {N U : ℕ}
theorem jointMoment_block {t : Finset s} (hs : ∀ p∈ s,p.Prime)
    (hd : d∈ labels (level s) N U) (he : e∈ labels (level s) N U)
    (hunit : ∀ i∈ c.sample N,(prod i).Coprime (level s))
    (ψ : BlockFamily t) (χ : Family d e) :
    jointMoment c N s d e (extendBlock t ψ) χ = complexMass c N (fun n=>
      tensor (toCharacter (blockPrimes t) (blockToLocal t ψ)) (toCharacter (d∪e) χ) n) := by
  unfold jointMoment complexMass tensorEval
  apply sum_congr rfl
  intro i hi
  change _=(c.density N i:ℂ)*tensor (toCharacter (blockPrimes t) (blockToLocal t ψ)) (toCharacter (d∪e) χ) (prod i)
  rw [tensor_eval,toCharacter_eval (fun p hp=>hs p (blockPrimes_subset t hp)),
    toCharacter_eval (union_primes hd he),block_eval t ψ (hunit i hi)]
  unfold localEval
  ring
theorem block_level_dvd (t : Finset s) : level (blockPrimes t)∣ level s := by
  exact prod_dvd_prod_of_subset _ _ (fun p=>p) (blockPrimes_subset t)
theorem block_level_coprime {t : Finset s} (hd : d∈ labels (level s) N U) (he : e∈ labels (level s) N U) :
    (level (blockPrimes t)).Coprime (level (d∪e)) :=
  (union_level_coprime hd he).of_dvd_left (block_level_dvd t)
theorem complete_joint_block {t : Finset s} (hs : ∀ p∈ s,p.Prime)
    (hd : d∈ labels (level s) N U) (he : e∈ labels (level s) N U)
    (hunit : ∀ i∈ c.sample N,(prod i).Coprime (level s)) :
    (∑ ψ : BlockFamily t,∑ χ∈ univ.filter (fun χ : Family d e=>
      extendBlock t ψ≠(fun _=>1)∨χ≠tensorPrincipal d e),‖jointMoment c N s d e (extendBlock t ψ) χ‖)=
    ∑ χ∈ (univ : Finset (DirichletCharacter ℂ (level (blockPrimes t)*level (d∪e)))).erase 1,
      ‖complexMass c N (fun n=>χ n)‖ := by
  let k:=level (blockPrimes t)
  let l:=level (d∪e)
  have hks : ∀ p∈ blockPrimes t,p.Prime := fun p hp=>hs p (blockPrimes_subset t hp)
  have hls:=union_primes hd he
  let : NeZero k:=⟨(level_pos hks).ne'⟩
  let : NeZero l:=⟨(level_pos hls).ne'⟩
  let : NeZero (k*l):=⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let Ak := (blockToLocal t).trans (completeCharacters hks)
  let Al := completeCharacters hls
  let F (χ : DirichletCharacter ℂ (k*l)) : ℝ := if χ≠1 then ‖complexMass c N (fun n=>χ n)‖ else 0
  have hkl : k.Coprime l := block_level_coprime hd he
  calc
    _ = ∑ ψ : BlockFamily t,∑ χ : Family d e,F (tensor (Ak ψ) (Al χ)) := by
      apply sum_congr rfl
      intro ψ hψ
      rw [sum_filter]
      apply sum_congr rfl
      intro χ hχ
      have hA : Ak ψ=1 ↔ extendBlock t ψ=(fun _=>1) := by
        change toCharacter (blockPrimes t) (blockToLocal t ψ)=1 ↔ _
        rw [toCharacter_eq_one hks,extendBlock_one_iff,←blockToLocal_principal]
        exact (blockToLocal t).injective.eq_iff
      have hB : Al χ=1 ↔ χ=tensorPrincipal d e := toCharacter_eq_one hls χ
      have hC : tensor (Ak ψ) (Al χ)≠1 ↔ extendBlock t ψ≠(fun _=>1)∨χ≠tensorPrincipal d e := by
        rw [ne_eq,tensor_eq_one_iff hkl,hA,hB,not_and_or]
      unfold F
      by_cases h : extendBlock t ψ≠(fun _=>1)∨χ≠tensorPrincipal d e
      · rw [ite_eq_left h,ite_eq_left (hC.mpr h),jointMoment_block c hs hd he hunit]
        rfl
      · rw [ite_eq_right h,ite_eq_right (mt hC.mp h)]
    _ = ∑ ψ : DirichletCharacter ℂ k,∑ χ : DirichletCharacter ℂ l,F (tensor ψ χ) := by
      calc
        _ = ∑ ψ : BlockFamily t,∑ χ : DirichletCharacter ℂ l,F (tensor (Ak ψ) χ) := by
          apply sum_congr rfl
          intro ψ hψ
          exact Equiv.sum_comp Al (fun χ=>F (tensor (Ak ψ) χ))
        _ = _ := Equiv.sum_comp Ak (fun ψ=>∑ χ : DirichletCharacter ℂ l,F (tensor ψ χ))
    _ = ∑ χ,F χ := complete_pair_sum hkl F
    _ = _ := by
      rw [←sum_filter]
      have hh : univ.filter (fun χ : DirichletCharacter ℂ (k*l)=>χ≠1)=univ.erase 1 := by ext χ; simp
      rw [hh]
end
end Second.Frames
end
end

/- LoghatFramePrice -/
section
section
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem base_fourth_mean (C : ι→ℝ) (_hC : ∀ i,0≤ C i) {R₂ R₄ x : ℝ}
    (h₂ : 0≤ R₂) (h₄ : 0≤ R₄) (hx : 0≤ x)
    (h2 : (∑ i,C i^2)≤ (Fintype.card ι:ℝ)*R₂^2)
    (h4 : (∑ i,C i^4)≤ (Fintype.card ι:ℝ)*R₄^2) :
    (∑ i,(C i+x)^4)≤ (Fintype.card ι:ℝ)*(R₄+2*R₂*x+x^2)^2 := by
  let n:ℝ:=Fintype.card ι
  have hn : 0<n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α:=ι))
  have h1 : (∑ i,C i)≤ n*R₂ := by
    have h:=sum_mul_sq_le_sq_mul_sq (univ : Finset ι) C (fun _=>1:ι→ℝ)
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have he : (∑ i,C i)^2≤ (n*R₂)^2 := by
      exact h.trans ((mul_le_mul_of_nonneg_right h2 hn.le).trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by positivity))
  have h3 : (∑ i,C i^3)≤ n*R₂*R₄ := by
    have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) C (fun i=>C i^2)
    simp_rw [←pow_succ',show ∀ y:ℝ,(y^2)^2=y^4 by intro y; ring] at h
    have he : (∑ i,C i^3)^2≤ (n*R₂*R₄)^2 := by
      exact h.trans ((mul_le_mul h2 h4 (sum_nonneg fun i _=>by positivity) (by positivity)).trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by positivity))
  have h2' : (∑ i,C i^2)≤ n*R₄ := by
    have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset ι) (fun i=>C i^2) (fun _=>1:ι→ℝ)
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    simp_rw [show ∀ y:ℝ,(y^2)^2=y^4 by intro y; ring] at h
    have he : (∑ i,C i^2)^2≤ (n*R₄)^2 := by
      exact h.trans ((mul_le_mul_of_nonneg_right h4 hn.le).trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le he).trans_eq (Real.sqrt_sq (by positivity))
  have hsum : (∑ i,(C i+x)^4) = (∑ i,C i^4)+4*x*(∑ i,C i^3)+6*x^2*(∑ i,C i^2)+4*x^3*(∑ i,C i)+n*x^4 := by
    simp only [mul_sum,←sum_add_distrib]
    have hn' : n*x^4=∑ i:ι,x^4 := by simp [n,nsmul_eq_mul]
    rw [hn',←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  have h22 : 4*x^2*(∑ i,C i^2)≤ 4*x^2*n*R₂^2 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h2 (show 0≤ 4*x^2 by positivity)
  have h24 : 2*x^2*(∑ i,C i^2)≤ 2*x^2*n*R₄ := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h2' (show 0≤ 2*x^2 by positivity)
  have h11 := mul_le_mul_of_nonneg_left h1 (show 0≤ 4*x^3 by positivity)
  have h33 := mul_le_mul_of_nonneg_left h3 (show 0≤ 4*x by positivity)
  change _≤ n*(R₄+2*R₂*x+x^2)^2
  rw [hsum]
  nlinarith only [h4,h22,h24,h11,h33]
end
end Second.Frames
end
section
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
open SpectralChen.Intervals.Rows.Quadratic.Local (tensor)
variable (c : Board) {k l N : ℕ} [NeZero k] [NeZero l] [NeZero (k*l)]
theorem tensor_long_individual (hl : ∀ r∈ c.long,r.Coprime (k*l))
    (ψ : DirichletCharacter ℂ k) (χ : DirichletCharacter ℂ l) (hp : tensor ψ χ≠1) (τ : ℝ)
    {J B : ℝ} (hJ : 0≤ J) (ht : c.T5 (k*l) J B) :
    ‖twist c.long (c.smooth τ) (tensor ψ χ)‖≤
      B+J*log (ψ.conductor:ℝ)+J*(log l+log (4+|τ|)) := by
  let η:=tensor ψ χ
  have hη : η.conductor∈ (k*l).divisors.erase 1 := mem_erase.mpr
    ⟨mt eq_one_iff_conductor_eq_one.mpr hp, Nat.mem_divisors.mpr ⟨η.conductor_dvd_level,NeZero.ne _⟩⟩
  have hc:=ht τ η.conductor hη η.primitiveCharacter (mem_filter.mpr ⟨mem_univ _,η.primitiveCharacter_isPrimitive⟩)
  have he:=Rectangle.twist_changeLevel η.conductor_dvd_level η.primitiveCharacter hl (c.smooth τ)
  rw [changeLevel_primitiveCharacter] at he
  change ‖twist c.long (c.smooth τ) η‖≤ _
  rw [he]
  have hdiv : η.conductor∣ ψ.conductor*l := lift_conductor_dvd ψ χ ψ.conductor (dvd_refl _)
  have hp0 : 0<ψ.conductor := Nat.pos_of_dvd_of_pos ψ.conductor_dvd_level (NeZero.pos k)
  have hη0 : 0<η.conductor := Nat.pos_of_mem_divisors (mem_erase.mp hη).2
  have hle : η.conductor≤ ψ.conductor*l := Nat.le_of_dvd (Nat.mul_pos hp0 (NeZero.pos l)) hdiv
  have hlog:=log_le_log (mul_pos (by exact_mod_cast hη0) (by positivity : (0:ℝ)<4+|τ|))
    (mul_le_mul_of_nonneg_right (show (η.conductor:ℝ)≤ (ψ.conductor:ℝ)*l by exact_mod_cast hle) (by positivity : 0≤ 4+|τ|))
  have hpR : (0:ℝ)<ψ.conductor := by exact_mod_cast hp0
  have heR : (0:ℝ)<η.conductor := by exact_mod_cast hη0
  have hlR : (0:ℝ)<l := by exact_mod_cast NeZero.pos l
  have htR : (0:ℝ)<4+|τ| := by positivity
  rw [log_mul heR.ne' htR.ne',log_mul (mul_pos hpR hlR).ne' htR.ne',log_mul hpR.ne' hlR.ne'] at hlog
  rw [log_mul heR.ne' htR.ne'] at hc
  exact hc.trans (by linarith only [mul_le_mul_of_nonneg_left hlog hJ])
theorem complete_group_price (law : Response c) (hN : 0<N) (hz : 2≤ c.z) (hkl : k.Coprime l) (hodd : Odd (k*l))
    (hl : ∀ r∈ c.long,r.Coprime (k*l)) {J B R₂ R₄ : ℝ}
    (hJ : 0≤ J) (hB : 0≤ B) (h2J : 2*J ≤ R₂) (h₂ : 0≤ R₂) (h₄ : 0≤ R₄)
    (ht : c.T5 (k*l) J B)
    (h2 : (∑ ψ : DirichletCharacter ℂ k,(B+J*log (ψ.conductor:ℝ))^2)≤ (k.totient:ℝ)*R₂^2)
    (h4 : (∑ ψ : DirichletCharacter ℂ k,(B+J*log (ψ.conductor:ℝ))^4)≤ (k.totient:ℝ)*R₄^2) :
    (∑ χ∈ (univ : Finset (DirichletCharacter ℂ (k*l))).erase 1,‖complexMass c N (fun n=>χ n)‖)≤
      c.b/4*((k*l).totient:ℝ)*c.cost N (k*l)*(√(N:ℝ)*
      (Moment.price (R₂+J*log l) J+0.259*max 0 (R₄-R₂^2))) := by
  let F := pairCharacters hkl
  let C (ψ : DirichletCharacter ℂ k) := B+J*log (ψ.conductor:ℝ)
  let x (τ : ℝ) := J*(log l+log (4+|τ|))
  let R (τ : ℝ) (χ : DirichletCharacter ℂ (k*l)) := (C (F.symm χ).1+x τ)^2
  let E:=max 0 (R₄-R₂^2)
  have hx (τ : ℝ) : 0≤ x τ := by
    unfold x
    exact mul_nonneg hJ (add_nonneg (log_natCast_nonneg l) (log_nonneg (by linarith [abs_nonneg τ])))
  have hC (ψ : DirichletCharacter ℂ k) : 0≤ C ψ := by unfold C; exact add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _))
  have hR (τ : ℝ) (χ : DirichletCharacter ℂ (k*l)) (hχ : χ≠1) : ‖twist c.long (c.smooth τ) χ‖^2≤ R τ χ := by
    let ψ:=(F.symm χ).1
    let η:=(F.symm χ).2
    have he : tensor ψ η=χ := F.apply_symm_apply χ
    have ht' := tensor_long_individual c hl ψ η (by rwa [he]) τ hJ ht
    rw [he] at ht'
    exact pow_le_pow_left₀ (norm_nonneg _) (show ‖twist c.long (c.smooth τ) χ‖≤ C ψ+x τ from ht') 2
  have hmoment (τ : ℝ) : (∑ χ : DirichletCharacter ℂ (k*l),(R τ χ)^2)≤ ((k*l).totient:ℝ)*(groupedMajor (R₂+J*log l) J E τ)^2 := by
    have he : (∑ χ : DirichletCharacter ℂ (k*l),(R τ χ)^2)=
        (l.totient:ℝ)*(∑ ψ : DirichletCharacter ℂ k,(C ψ+x τ)^4) := by
      rw [←Equiv.sum_comp F]
      simp only [R,Equiv.symm_apply_apply]
      simp_rw [show ∀ y:ℝ,(y^2)^2=y^4 by intro y; ring]
      rw [Fintype.sum_prod_type]
      simp only [sum_const,nsmul_eq_mul]
      have hc : Fintype.card (DirichletCharacter ℂ l)=l.totient := by
        rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      rw [card_univ,hc,mul_sum]
    rw [he]
    have hc : Fintype.card (DirichletCharacter ℂ k)=k.totient := by
      rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have h2' : (∑ ψ,C ψ^2)≤ (Fintype.card (DirichletCharacter ℂ k):ℝ)*R₂^2 := by rw [hc]; exact h2
    have h4' : (∑ ψ,C ψ^4)≤ (Fintype.card (DirichletCharacter ℂ k):ℝ)*R₄^2 := by rw [hc]; exact h4
    have M:=base_fourth_mean C hC h₂ h₄ (hx τ) h2' h4'
    rw [hc] at M
    have htot : ((k*l).totient:ℝ)=(k.totient:ℝ)*(l.totient:ℝ) := by rw [Nat.totient_mul hkl,Nat.cast_mul]
    have he' : R₄+2*R₂*x τ+(x τ)^2≤ groupedMajor (R₂+J*log l) J E τ := by
      unfold groupedMajor Moment.major x E
      have h:=le_max_right 0 (R₄-R₂^2)
      nlinarith only [h]
    have hx0:=hx τ
    have hs :=pow_le_pow_left₀ (show 0≤ R₄+2*R₂*x τ+(x τ)^2 by positivity) he' 2
    exact (mul_le_mul_of_nonneg_left M (Nat.cast_nonneg _)).trans (by rw [htot]; nlinarith only [mul_le_mul_of_nonneg_left hs (show 0≤ (k.totient:ℝ)*(l.totient:ℝ) by positivity)])
  exact grouped_T8_T9 c law hN hz hodd (le_add_of_le_of_nonneg h2J (mul_nonneg hJ (log_natCast_nonneg _))) hJ (le_max_left _ _) R hR hmoment
end
end Second.Frames
end
end

/- LoghatFrameFull -/
section
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell
open SpectralChen.Intervals.Fourier
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def middleP (J R₂ R₄ x : ℝ) : ℝ := Moment.price (R₂+J*x) J+0.259*max 0 (R₄-R₂^2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem middleP_nonneg {J R₂ R₄ x : ℝ} (hJ : 0≤ J) (h₂ : 0≤ R₂) (hx : 0≤ x) : 0 ≤ middleP J R₂ R₄ x := by
  unfold middleP Moment.price
  positivity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def fullBlockCost {s : Finset ℕ} (J σ β w : ℝ) (R₂ R₄ : Finset s→ℝ) (l : ℕ) : ℝ :=
  ∑ t∈ (univ : Finset s).powerset,blockWeight t*((level (blockPrimes t)).totient:ℝ)*
    (2.42*√(σ+β*exp w/((level (blockPrimes t):ℝ)*l)))*middleP J (R₂ t) (R₄ t) (log l)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fullBlockCost_nonneg {s : Finset ℕ} (h3 : ∀ p∈ s,3≤ p) {J σ β w : ℝ} (hJ : 0≤ J)
    {R₂ R₄ : Finset s→ℝ} (h₂ : ∀ t,0≤ R₂ t) (l : ℕ) : 0≤ fullBlockCost (s:=s) J σ β w R₂ R₄ l := by
  unfold fullBlockCost
  apply sum_nonneg
  intro t ht
  exact mul_nonneg (mul_nonneg (mul_nonneg (blockWeight_nonneg h3 t) (by positivity)) (by positivity))
    (middleP_nonneg hJ (h₂ t) (log_natCast_nonneg l))
variable (c : Board)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem full_joint_bound (law : Response c) {s d e : Finset ℕ} {N U : ℕ} (hN : 0< N) (hs : ∀ p∈ s,p.Prime) (h3 : ∀ p∈ s,3≤ p)
    (hd : d∈ labels (level s) N U) (he : e∈ labels (level s) N U) (hz : 2≤ c.z) {a B J σ β : ℝ}
    (ha : a≤ log N) (hB : 0≤ B) (hJ : 0≤ J) (_hσ : 0≤ σ) (_hβ : 0≤ β)
    (R₂ R₄ : Finset s→ℝ) (h2J : ∀ t, 2*J ≤ R₂ t) (h₂ : ∀ t,0≤ R₂ t) (h₄ : ∀ t,0≤ R₄ t)
    (hm2 : ∀ t : Finset s,(∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),(B+J*log (ψ.conductor:ℝ))^2)≤ ((level (blockPrimes t)).totient:ℝ)*(R₂ t)^2)
    (hm4 : ∀ t : Finset s,(∑ ψ : DirichletCharacter ℂ (level (blockPrimes t)),(B+J*log (ψ.conductor:ℝ))^4)≤ ((level (blockPrimes t)).totient:ℝ)*(R₄ t)^2)
    (hunit : ∀ i∈ c.sample N,(prod i).Coprime (level s))
    (hLong : ∀ r∈ c.long,r.Coprime (level s*level (d∪e))) (hT : ∀ m,c.T5 m J B)
    (hmass : mass (c.short N)≤ σ) (hspace : spacing (c.short N) c.Q≤ β*exp (c.endpoint)) :
    |jointGram c N s d e-(if d=e then principalOrdered c N d else 0)|≤
      singleWeight d e*(3*c.b/2)*exp (-a/2)*((level (d∪e)).totient:ℝ)*fullBlockCost J σ β (c.endpoint) R₂ R₄ (level (d∪e)) := by
  let l:=level (d∪e)
  have hl:=level_pos (union_primes hd he)
  let : NeZero l:=⟨hl.ne'⟩
  have hα:0< baseAlpha s N:=by
    unfold baseAlpha
    apply prod_pos
    intro p hp
    have hh : (3:ℝ)≤ p:=by exact_mod_cast h3 p hp
    unfold maskAlpha
    split_ifs
    · apply sub_pos.mpr; exact (div_lt_one (by linarith)).mpr (by linarith)
    · norm_num
  have hmat:=joint_nonprincipal_weighted c N hN hs hd he hα hunit h3
  let F (ψ : LocalFamily s) := ∑ χ∈ univ.filter (fun χ : Family d e=>ψ≠(fun _=>1)∨χ≠tensorPrincipal d e),‖jointMoment c N s d e ψ χ‖
  change _≤ singleWeight d e/((N:ℝ)/6)*(∑ ψ : LocalFamily s,majorBase s ψ*F ψ) at hmat
  rw [majorBase_complete_blocks] at hmat
  have hentry (t : Finset s) (ht : t∈ (univ : Finset s).powerset) :
      blockWeight t*(∑ ψ : BlockFamily t,F (extendBlock t ψ))≤
      c.b/4*√(N:ℝ)*(l.totient:ℝ)*(blockWeight t*((level (blockPrimes t)).totient:ℝ)*
        (2.42*√(σ+β*exp (c.endpoint)/((level (blockPrimes t):ℝ)*l)))*middleP J (R₂ t) (R₄ t) (log l)) := by
    let k:=level (blockPrimes t)
    let : NeZero k:=⟨(level_pos (fun p hp=> hs p (blockPrimes_subset t hp))).ne'⟩
    let : NeZero (k*l):=⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have hkl : k.Coprime l :=block_level_coprime hd he
    have ho : Odd k := by
      have hodd : ∀ p∈ blockPrimes t,Odd p := fun p hp=>(hs p (blockPrimes_subset t hp)).odd_of_ne_two (by have h:=h3 p (blockPrimes_subset t hp);omega)
      unfold k level
      apply Finset.prod_induction _ Odd
      · exact fun _ _ ha hb=> ha.mul hb
      · exact odd_one
      exact hodd
    have hlong : ∀ r∈ c.long,r.Coprime (k*l) := fun r hr=>
      (hLong r hr).of_dvd_right (mul_dvd_mul (block_level_dvd t) (dvd_refl l))
    have h:=complete_group_price (k:=k) (l:=l) (N:=N) c law hN hz hkl (ho.mul (union_level_odd hd he))
      hlong hJ hB (h2J t) (h₂ t) (h₄ t) (hT _) (hm2 t) (hm4 t)
    have hcost : c.cost N (k*l)≤ (2.42*√(σ+β*exp (c.endpoint)/((k:ℝ)*l))) := by
      unfold Board.cost Board.rawCost
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      push_cast
      exact sqrt_le_sqrt (add_le_add hmass (div_le_div_of_nonneg_right hspace (by positivity)))
    have hp:=middleP_nonneg (R₄:=R₄ t) hJ (h₂ t) (log_natCast_nonneg l)
    dsimp [F]
    rw [complete_joint_block c hs hd he hunit]
    have hbound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcost (show 0≤ c.b/4*((k*l).totient:ℝ) by have:=c.bpos;positivity))
      (mul_nonneg (sqrt_nonneg (N:ℝ)) hp)
    have h' :=h.trans (by simpa only [middleP] using hbound)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h' (blockWeight_nonneg h3 t)).trans_eq ?_)
    · apply congrArg (blockWeight t * ·)
      apply sum_congr
      · ext χ; simp
      intro χ _
      rfl
    rw [Nat.totient_mul hkl,Nat.cast_mul]
    simp only [k,middleP]
    ring
  have hsum:=sum_le_sum hentry
  simp only [←mul_sum] at hsum
  have hS : 0≤ singleWeight d e := by unfold singleWeight colH;exact prod_nonneg fun _ _=> by unfold localH;positivity
  have hN0 : (0:ℝ)< N := by exact_mod_cast hN
  have hroot : √(N:ℝ)/((N:ℝ)/6)≤ 6*exp (-a/2) := by
    have he : √(N:ℝ)=exp (log N/2) := by
      apply (sq_eq_sq₀ (by positivity) (exp_pos _).le).1
      rw [sq_sqrt hN0.le,pow_two,←exp_add,show log (N:ℝ)/2+log N/2=log N by ring,exp_log hN0]
    have hp : -log (N:ℝ)/2≤ -a/2 := by linarith only [ha]
    have hh : √(N:ℝ)/((N:ℝ)/6)=6*exp (-log N/2) := by
      rw [neg_div,exp_neg,←he]
      field_simp [hN0.ne',show √(N:ℝ)≠0 by positivity]
      nlinarith only [sq_sqrt hN0.le]
    rw [hh]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hp) (by norm_num)
  refine hmat.trans ((mul_le_mul_of_nonneg_left hsum (div_nonneg hS (by positivity))).trans ?_)
  have hcost0 : 0≤ fullBlockCost J σ β (c.endpoint) R₂ R₄ l :=fullBlockCost_nonneg h3 hJ h₂ l
  have hh:=mul_le_mul_of_nonneg_right hroot (show 0≤ singleWeight d e*(c.b/4)*(l.totient:ℝ)*fullBlockCost J σ β (c.endpoint) R₂ R₄ l by have:=c.bpos;positivity)
  change singleWeight d e/((N:ℝ)/6)*(c.b/4*√(N:ℝ)*(l.totient:ℝ)*fullBlockCost J σ β (c.endpoint) R₂ R₄ l)≤
    singleWeight d e*(3*c.b/2)*exp (-a/2)*(l.totient:ℝ)*fullBlockCost J σ β (c.endpoint) R₂ R₄ l
  convert hh using 1 <;> ring
end
end Second.Frames
end

/- LoghatFrameSupport -/
section
open scoped BigOperators Classical
open Finset Real DirichletCharacter
namespace Second.Frames
noncomputable section
variable {s : Finset ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def activeSupport (ψ : LocalFamily s) : Finset s := univ.filter fun p=>ψ p≠1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
abbrev ActiveFamily (t : Finset s) := ∀ p : t,{χ : DirichletCharacter ℂ p.val.val // χ≠1}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def extendActive (t : Finset s) (χ : ActiveFamily t) : LocalFamily s :=
  extendBlock t fun p=>(χ p).val
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem extendActive_support (t : Finset s) (χ : ActiveFamily t) : activeSupport (extendActive t χ)=t := by
  ext p
  simp only [activeSupport,mem_filter,mem_univ,true_and,extendActive,extendBlock]
  by_cases hp:p∈t
  · simp [hp,(χ ⟨p,hp⟩).property]
  · simp [hp]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem extendActive_injective (t : Finset s) : Function.Injective (extendActive t) := by
  intro χ η h
  have hh :=extendBlock_injective t h
  funext p
  exact Subtype.ext (congrFun hh p)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem active_image (t : Finset s) :
    (univ : Finset (ActiveFamily t)).image (extendActive t)=univ.filter (fun ψ=> activeSupport ψ=t) := by
  ext ψ
  simp only [mem_image,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨χ,rfl⟩;exact extendActive_support t χ
  · intro h
    let χ : ActiveFamily t:=fun p=>⟨ψ p.val,(mem_filter.mp (h.symm ▸ p.property : p.val∈activeSupport ψ)).2⟩
    refine ⟨χ,?_⟩
    funext p
    by_cases hp:p∈t
    · simp [extendActive,extendBlock,hp,χ]
    · have hψ : ψ p=1 := by
        by_contra! hnot
        have hmem:p∈activeSupport ψ:=mem_filter.mpr ⟨mem_univ _,hnot⟩
        exact hp (h ▸ hmem)
      simp [extendActive,extendBlock,hp,hψ]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def supportMultiplicity (t : Finset s) : ℕ := ∏ p∈t,(p.val-2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem activeFamily_card (t : Finset s) (hp : ∀ p∈s,p.Prime) :
    Fintype.card (ActiveFamily t)=supportMultiplicity t := by
  unfold supportMultiplicity
  rw [Fintype.card_pi,←prod_coe_sort t (fun p : s=> p.val-2)]
  apply prod_congr rfl
  intro p hmem
  let : NeZero p.val.val:=⟨(hp p.val.val p.val.property).ne_zero⟩
  let : DecidableEq (DirichletCharacter ℂ p.val.val) := Classical.decEq _
  have hcard : Fintype.card (DirichletCharacter ℂ p.val.val)=p.val.val.totient := by
    rw [←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hprincipal : Fintype.card {χ : DirichletCharacter ℂ p.val.val // χ=1}=1 := by simp
  have h : Fintype.card {χ : DirichletCharacter ℂ p.val.val // χ≠1}=p.val.val.totient-1 := by
    rw [Fintype.card_subtype_compl,hprincipal,hcard]
  calc
    _ = p.val.val.totient-1 := h
    _ = _ := by rw [Nat.totient_prime (hp p.val.val p.val.property)]; omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem activeSupport_card (t : Finset s) (hp : ∀ p∈s,p.Prime) :
    (univ.filter (fun ψ : LocalFamily s=> activeSupport ψ=t)).card=supportMultiplicity t := by
  rw [←active_image,card_image_of_injective _ (extendActive_injective t),card_univ]
  exact activeFamily_card t hp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem activeConductor_support (ψ : LocalFamily s) :
    activeConductor s ψ=level (blockPrimes (activeSupport ψ)) := by
  unfold activeConductor activeSupport level blockPrimes
  rw [prod_image (fun a ha b hb h=> Subtype.ext h),prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases h : ψ p=1 <;> simp [h]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem baseMoment_support {B J : ℝ} (hB : 0≤ B) (hJ : 0≤ J) (hp : ∀ p∈s,p.Prime) (i : ℕ) :
    (∑ ψ : DirichletCharacter ℂ (level s),(B+J*log (ψ.conductor:ℝ))^i)≤
    ∑ t∈(univ : Finset s).powerset,(supportMultiplicity t:ℝ)*(B+J*log (level (blockPrimes t):ℝ))^i := by
  rw [←Equiv.sum_comp (completeCharacters hp)]
  calc
    _ ≤ ∑ ψ : LocalFamily s,(B+J*log (activeConductor s ψ:ℝ))^i := by
      apply sum_le_sum
      intro ψ hψ
      have h:=toCharacter_conductor_le hp ψ
      have hpos : 0<(toCharacter s ψ).conductor := Nat.pos_of_dvd_of_pos (toCharacter s ψ).conductor_dvd_level (level_pos hp)
      have hlog:=log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h : ((toCharacter s ψ).conductor:ℝ)≤ activeConductor s ψ)
      change (B+J*log ((toCharacter s ψ).conductor:ℝ))^i≤(B+J*log (activeConductor s ψ:ℝ))^i
      exact pow_le_pow_left₀ (add_nonneg hB (mul_nonneg hJ (log_natCast_nonneg _))) (add_le_add_right (mul_le_mul_of_nonneg_left hlog hJ) B) i
    _ = _ := by
      rw [←sum_fiberwise_of_maps_to (t:=(univ : Finset s).powerset) (g:=activeSupport) (fun ψ hψ=> mem_powerset.mpr (subset_univ _))]
      apply sum_congr rfl
      intro t ht
      have he : (∑ ψ∈univ.filter (fun ψ=> activeSupport ψ=t),(B+J*log (activeConductor s ψ:ℝ))^i)=
          ∑ _ψ∈univ.filter (fun ψ : LocalFamily s=> activeSupport ψ=t),(B+J*log (level (blockPrimes t):ℝ))^i := by
        exact sum_congr rfl fun ψ hψ=> by rw [activeConductor_support,(mem_filter.mp hψ).2]
      rw [he,sum_const,nsmul_eq_mul,activeSupport_card _ hp]
end
end Second.Frames
end

/- LoghatFrameCeil -/
section
open Real
namespace Second.Frames
noncomputable section
open SignedReflection.Reciprocal.Window.Fast (logval logval_bound D D_pos)
abbrev middleScale : ℕ := 1000000000000
theorem ceilNat_upper {a b : ℕ} (hb : 0<b) : (a:ℝ)/b≤((a/b+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)]
  have h : a<(a/b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le
def middleLog (n : ℕ) : ℕ :=
  middleScale*(n.log2*logval 1 2+logval (2^n.log2) n)/D+1
theorem middleLog_read {n : ℕ} (hn : 0< n) : log (n:ℝ)≤(middleLog n:ℝ)/middleScale := by
  let j:=n.log2
  let a:=2^j
  have ha : 0< a := by unfold a; positivity
  have han : a≤ n := Nat.log2_self_le hn.ne'
  have hl:=logval_bound ha han
  have h2:=logval_bound (a:=1) (b:=2) (by decide) (by decide)
  norm_num at h2
  have hlog : log (a:ℝ)=(j:ℝ)*log 2 := by unfold a; push_cast; rw [log_pow]
  have he : log (n:ℝ)=log (a:ℝ)+log ((n:ℝ)/a) := by
    rw [log_div (by positivity) (by positivity)]; ring
  have hh:=add_le_add (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) j)) hl
  have hscale : (0:ℝ)< middleScale := by norm_num
  have hceil:=ceilNat_upper (a:=middleScale*(j*logval 1 2+logval a n)) (b:=D) (show 0< D by exact_mod_cast D_pos)
  rw [he,hlog]
  refine hh.trans ?_
  calc
    _ = ((middleScale*(j*logval 1 2+logval a n):ℕ):ℝ)/D/middleScale := by
      push_cast
      field_simp [hscale.ne',D_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hceil hscale.le
end
end Second.Frames
open Real
namespace Second.Frames
open SpectralChen.Resolvent.Finite (prec prec_pos squares squares_le)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
def negLower (a b : ℕ) : ℕ := squares 72 (prec-(a*prec/(b*2^72)+1))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem negLower_le (a : ℕ) {b : ℕ} (hb : 0<b) :
    (negLower a b:ℝ)≤prec*exp (-(a:ℝ)/b) := by
  let d:=b*2^72
  let x:=a*prec/d+1
  let z:ℝ:=-(a:ℝ)/d
  have hd : 0<d := by dsimp [d]; positivity
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hc : ((a*prec:ℕ):ℝ)/d≤(x:ℝ) := by
    rw [div_le_iff₀ hd']
    have h : a*prec < x*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    exact_mod_cast h.le
  have hbase : ((prec-x:ℕ):ℝ)≤prec*exp z := by
    by_cases h : x≤prec
    · rw [Nat.cast_sub h]
      have h0 := mul_le_mul_of_nonneg_left (add_one_le_exp z) prec_pos.le
      push_cast at hc
      have he : (prec:ℝ)*(1+z)=prec-(a:ℝ)*prec/d := by unfold z; ring
      rw [add_comm,he] at h0
      linarith only [hc,h0]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),Nat.cast_zero]
      positivity
  have h := squares_le 72 hbase
  change (negLower a b:ℝ)≤prec*exp _ at h
  refine h.trans_eq ?_
  unfold z d
  push_cast
  congr 2
  field_simp [show (b:ℝ)≠0 by exact_mod_cast hb.ne']
  norm_num
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem exp_lt_integer {a b n : ℕ} (hb : 0<b) (h : prec<n*negLower a b) :
    exp ((a:ℝ)/b)<(n:ℝ) := by
  have h1 : (prec:ℝ)<(n:ℝ)*(negLower a b:ℝ) := by exact_mod_cast h
  have h2:=h1.trans_le (mul_le_mul_of_nonneg_left (negLower_le a hb) (Nat.cast_nonneg n))
  have h3 : (1:ℝ)<(n:ℝ)*exp (-(a:ℝ)/b) := by
    have h : (prec:ℝ)*1<(prec:ℝ)*((n:ℝ)*exp (-(a:ℝ)/b)) := by convert h2 using 1 <;> ring
    exact lt_of_mul_lt_mul_left h prec_pos.le
  rw [neg_div,exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _)] at h3
  exact h3
end Second.Frames
end

/- LoghatFrameSeries -/
section
namespace Second.Early
open Second.Frames
open SpectralChen.Resolvent.Finite (prec lower)
abbrev shortScale : ℕ := 1000000000000
structure ShortBlock where
  k : ℕ
  wNum : ℕ
  wDen : ℕ
  conductors : List (ℕ×ℕ)
  deriving DecidableEq, Inhabited
def shortBlocks : Array ShortBlock := #[
  ⟨3,128,135,[(1,1),(3,1)]⟩,
  ⟨15,256,135,[(1,1),(3,1),(5,3),(15,3)]⟩,
  ⟨21,64,45,[(1,1),(3,1),(7,5),(21,5)]⟩,
  ⟨33,32,27,[(1,1),(3,1),(11,9),(33,9)]⟩,
  ⟨105,128,45,[(1,1),(3,1),(5,3),(15,3),(7,5),(21,5),(35,15),(105,15)]⟩,
  ⟨165,64,27,[(1,1),(3,1),(5,3),(15,3),(11,9),(33,9),(55,27),(165,27)]⟩,
  ⟨231,16,9,[(1,1),(3,1),(7,5),(21,5),(11,9),(33,9),(77,45),(231,45)]⟩,
  ⟨1155,32,9,[(1,1),(3,1),(5,3),(15,3),(7,5),(21,5),(35,15),(105,15),(11,9),(33,9),(55,27),(165,27),(77,45),(231,45),(385,135),(1155,135)]⟩]
def shortBlockAt (i : Fin 8) : ShortBlock := shortBlocks[i.val]!
def ShortBlock.weight (s : ShortBlock) : ℚ := (s.wNum:ℚ)/s.wDen
def shortEligible (X : ℕ) : List ℕ :=
  (List.range (X+1)).filter (fun p=> decide (11<p ∧ p.Prime))
def shortRootUp (x : ℚ) : ℚ := ((Nat.sqrt ⌊x*(shortScale:ℚ)^2⌋₊+1:ℕ):ℚ)/shortScale
def shortUp (x : ℚ) : ℚ := (⌈x*(shortScale:ℚ)⌉₊:ℚ)/shortScale
def shortLog (n : ℕ) : ℚ := (middleLog n:ℚ)/shortScale
def shortExpInv (a b : ℕ) : ℚ := (prec:ℚ)/lower a b
structure ShortBesselRow where
  tick : ℕ
  horizon : ℕ
  sigma : ℕ
  beta : ℕ
  J : ℕ
  B : ℕ
  e2 : Array ℕ
  e4 : Array ℕ
  deriving DecidableEq, Inhabited
namespace ShortBesselRow
def endLog (r : ShortBesselRow) : ℚ := (r.tick:ℚ)/64
def wave (r : ShortBesselRow) : ℚ := r.horizon
def S (r : ShortBesselRow) : ℚ := (r.sigma:ℚ)/10^9
def T (r : ShortBesselRow) : ℚ := (r.beta:ℚ)/10^9
def C (r : ShortBesselRow) : ℚ := (r.B:ℚ)/10^9
def H (r : ShortBesselRow) : ℚ := (r.J:ℚ)/10^9
def R2 (r : ShortBesselRow) (i : Fin 8) : ℚ := (r.e2[i.val]?.getD 0:ℚ)/shortScale
def R4 (r : ShortBesselRow) (i : Fin 8) : ℚ := (r.e4[i.val]?.getD 0:ℚ)/shortScale
def mean (r : ShortBesselRow) (i : Fin 8) (power : ℕ) : ℚ :=
  let ls := (shortBlockAt i).conductors
  (ls.map (fun f=> (f.2:ℚ)*(r.C+r.H*shortLog f.1)^power)).sum / (ls.map Prod.snd).sum
def costTerm (r : ShortBesselRow) (d : ℕ) (i : Fin 8) : ℚ :=
  let s := shortBlockAt i
  let x := r.H*shortLog d
  let q := (259*(r.R4 i+2*r.R2 i*x+x^2)+1296*r.H*(r.R2 i+x)+1884*r.H^2)/1000
  s.weight*shortRootUp (r.S+r.T*r.wave/(d*s.k))*q
def cost (r : ShortBesselRow) (d : ℕ) : ℚ :=
  shortUp ((List.finRange 8).map (r.costTerm d)).sum
def moments (r : ShortBesselRow) : Prop := ∀ i : Fin 8,
  shortRootUp (r.mean i 2)≤r.R2 i ∧ shortRootUp (r.mean i 4)≤r.R4 i ∧ (r.R2 i)^2≤r.R4 i
instance (r : ShortBesselRow) : Decidable r.moments := by unfold moments; infer_instance
def good (r : ShortBesselRow) : Prop :=
  r.moments ∧ 2*r.H ≤ r.C ∧ (∀ i : Fin 8, 2*r.H ≤ r.R2 i) ∧
  prec < r.horizon * Second.Frames.negLower r.tick 64
instance (r : ShortBesselRow) : Decidable r.good := by unfold good; infer_instance
end ShortBesselRow
end Second.Early
namespace Second.Early
noncomputable section
open Real Finset Second.Frames
open SpectralChen.Resolvent.Finite (prec lower prec_pos inverse_bound lower_le)
open scoped Classical
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem shortEligible_spec {X p : ℕ} : p∈shortEligible X ↔ 11<p ∧ p.Prime ∧ p≤X := by
  simp only [shortEligible,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
  tauto
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem shortEligible_nodup (X : ℕ) : (shortEligible X).Nodup := List.Nodup.filter _ List.nodup_range
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem shortRootUp_read {x : ℚ} (_hx : 0≤(x:ℝ)) : √(x:ℝ)≤(shortRootUp x:ℝ) := by
  let n:=⌊x*(shortScale:ℚ)^2⌋₊
  let s:=Nat.sqrt n
  have hn : x*(shortScale:ℚ)^2<(n:ℚ)+1 := Nat.lt_floor_add_one _
  have hs : n<(s+1)^2 := Nat.lt_succ_sqrt' _
  have hn' : (x:ℝ)*(shortScale:ℝ)^2<(n:ℝ)+1 := by exact_mod_cast hn
  have hs' : (n:ℝ)+1≤((s+1:ℕ):ℝ)^2 := by exact_mod_cast hs
  have h0 : (0:ℝ)<shortScale := by norm_num
  have hsq : (x:ℝ)≤(((s+1:ℕ):ℝ)/shortScale)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos h0)]
    linarith only [hn',hs']
  unfold shortRootUp
  push_cast
  change √(x:ℝ)≤((s:ℝ)+1)/shortScale
  rw [Nat.cast_add,Nat.cast_one] at hsq
  exact (sqrt_le_iff).mpr ⟨by positivity,hsq⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem shortUp_read (x : ℚ) : (x:ℝ)≤(shortUp x:ℝ) := by
  have h := Nat.le_ceil (x*(shortScale:ℚ))
  have hr : (x:ℝ)*(shortScale:ℝ)≤(⌈x*(shortScale:ℚ)⌉₊:ℝ) := by exact_mod_cast h
  unfold shortUp
  push_cast
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<shortScale)).mpr hr
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem shortExpInv_read {a b : ℕ} (hb : 0<b) (h : 0<lower a b) :
    exp (-((a:ℝ)/b))≤(shortExpInv a b:ℝ) := by
  unfold shortExpInv
  push_cast
  apply (le_div_iff₀ (by exact_mod_cast h : (0:ℝ)<lower a b)).mpr
  rw [mul_comm]
  exact inverse_bound hb (by rw [Nat.mul_comm])
namespace ShortBesselRow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem moment2_read {r : ShortBesselRow} (h : r.good) (i : Fin 8) (hx : 0≤(r.mean i 2:ℝ)) :
    √(r.mean i 2:ℝ)≤(r.R2 i:ℝ) :=
  (shortRootUp_read hx).trans (by exact_mod_cast (h.1 i).1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem moment4_read {r : ShortBesselRow} (h : r.good) (i : Fin 8) (hx : 0≤(r.mean i 4:ℝ)) :
    √(r.mean i 4:ℝ)≤(r.R4 i:ℝ) :=
  (shortRootUp_read hx).trans (by exact_mod_cast (h.1 i).2.1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem variance_read {r : ShortBesselRow} (h : r.good) (i : Fin 8) : (r.R2 i:ℝ)^2≤(r.R4 i:ℝ) := by
  exact_mod_cast (h.1 i).2.2
end ShortBesselRow
end
end Second.Early
namespace Second.Frames
open Finset
def shortBase : Finset ℕ := {3,5,7,11}
theorem shortBase_level : level shortBase=1155 := by norm_num [shortBase,level,prod_insert]
theorem shortBase_primes : ∀ p∈shortBase,p.Prime := by
  intro p hp
  simp only [shortBase,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide
theorem shortBase_three : ∀ p∈shortBase,3≤ p := by
  intro p hp
  simp only [shortBase,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide
end Second.Frames
end

/- LoghatSlopeCore -/
section
noncomputable section
namespace ChenLoghat.Wide.Allowance
open Real Finset Second.Frames
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (prec)
open Prices (Term)
variable {N q : ℕ} {z : ℝ} {w : Plan} {c : Cell}
set_option maxHeartbeats 1500000 in
structure SlopeCell where
  entry : Term
  k : ℕ
namespace SlopeCell
set_option maxHeartbeats 1500000 in
def p (r : SlopeCell) := r.entry.p
set_option maxHeartbeats 1500000 in
def a (r : SlopeCell) := r.k*r.entry.a
set_option maxHeartbeats 1500000 in
def b (r : SlopeCell) := r.k*r.entry.b
set_option maxHeartbeats 1500000 in
def valid (w : Plan) (r : SlopeCell) :=
  farValid w false r.entry && decide (r.k ≤ 2816 ∧
    prec < r.p * negLower (778*64-r.k) 4096)
end SlopeCell
set_option maxHeartbeats 1500000 in
def slopeDebit (N : ℕ) (z : ℝ) (c : Cell) (q : ℕ) :=
  2816*((1-Blend.ramp c q)*hS N z q)
set_option maxHeartbeats 1500000 in
lemma tilt {k p : ℕ} (hy : c.Y=778/64) (hh : c.h=44/64)
    (hp : p.Prime) (hk : k ≤ 2816) (h : prec < p*negLower (778*64-k) 4096) :
    2816*(1-Blend.ramp c p) ≤ (k:ℝ) := by
  have he := exp_lt_integer (b:=4096) (by decide) h
  have hx := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0<(p:ℝ))).mpr he
  rw [Nat.cast_sub (by omega : k ≤ 778*64)] at hx
  push_cast at hx
  have hi : 1-(k:ℝ)/2816 ≤ Blend.ramp c p := by
    rw [Blend.ramp,hy,hh]
    exact le_trans (le_min (by have := Nat.cast_nonneg (α:=ℝ) k;linarith)
      (by linarith only [hx])) (le_max_right _ _)
  linarith only [hi]
set_option maxHeartbeats 1500000 in
lemma Good.slopeEntry {r : SlopeCell} (F : Good w z) (h : SlopeCell.valid w r = true)
    (hp : r.p.Prime) (hL : 30 ≤ log N) (hz : z ≤ exp (log N/8))
    (hy : c.Y=778/64) (hh : c.h=44/64) :
    slopeDebit N z c r.p ≤ bill N z r.a r.b := by
  rw [SlopeCell.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : hS N z r.p ≤ bill N z r.entry.a r.entry.b := F.farEntry h.1 hp hL hz
  rw [slopeDebit,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (tilt hy hh hp h.2.1 h.2.2)
    (hS_nonneg _ _ _)).trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_)
  simp only [SlopeCell.a,SlopeCell.b,bill,Nat.cast_mul]
  exact le_of_eq (by ring)
variable {xs : List SlopeCell} {L M H A A' D D' : ℕ}
set_option maxHeartbeats 1500000 in
theorem slopeCollect {s : Finset ℕ} (F : Good w z) (hL : 30 ≤ log N) (hz : z ≤ exp (log N/8))
    (hy : c.Y=778/64) (hh : c.h=44/64)
    (hv : ∀ t ∈ xs, SlopeCell.valid w t = true) (hp : ∀ q ∈ s, q.Prime)
    (hc : ∀ q ∈ s, q ∈ xs.map SlopeCell.p) :
    ∑ q ∈ s, slopeDebit N z c q ≤ bill N z (xs.map SlopeCell.a).sum (xs.map SlopeCell.b).sum := by
  induction xs generalizing s with
  | nil =>
    have h : s = ∅ := eq_empty_of_forall_notMem (fun q h => by simpa using hc q h)
    simp [h,bill]
  | cons a xs ih =>
    have hm : ∀ q ∈ s.erase a.p, q ∈ xs.map SlopeCell.p := by
      intro q hq
      have h := hc q (mem_erase.mp hq).2
      rw [List.map_cons,List.mem_cons] at h
      exact h.resolve_left (mem_erase.mp hq).1
    have H₀ := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      (fun q hq => hp q (mem_erase.mp hq).2) hm
    apply le_trans (b:=bill N z a.a a.b +
      bill N z (xs.map SlopeCell.a).sum (xs.map SlopeCell.b).sum)
    · by_cases h : a.p ∈ s
      · rw [←add_sum_erase _ _ h]
        exact add_le_add (F.slopeEntry (hv a List.mem_cons_self) (hp _ h) hL hz hy hh) H₀
      rw [erase_eq_of_notMem h] at H₀
      apply H₀.trans
      apply le_add_of_nonneg_left
      apply mul_nonneg (B_pos (le_trans (by decide) (start_size (N:=N) (by linarith only [hL]))) _ _).le
      unfold rho
      positivity
    simp only [List.map_cons,List.sum_cons,bill,Nat.cast_add]
    exact le_of_eq (by ring)
set_option maxHeartbeats 1500000 in
def slopeCheck (w : Plan) (l h A D : ℕ) (xs : List SlopeCell) :=
  xs.all (SlopeCell.valid w) &&
    (List.range' l (h-l)).all (fun q => reject q || (xs.map SlopeCell.p).contains q) &&
    decide ((xs.map SlopeCell.a).sum = A ∧ (xs.map SlopeCell.b).sum = D)
set_option maxHeartbeats 1500000 in
def SlopeSpan (w : Plan) (l h A D : ℕ) : Prop :=
  ∀ {N : ℕ} {z : ℝ}, Good w z → 30 ≤ log N → z ≤ exp (log N/8) →
    ∀ c : Cell, c.Y=778/64 → c.h=44/64 →
    ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ l ≤ q ∧ q < h) →
      ∑ q ∈ s, slopeDebit N z c q ≤ bill N z A D
set_option maxHeartbeats 1500000 in
theorem slopePaid (h : slopeCheck w L H A D xs = true) : SlopeSpan w L H A D := by
  simp only [slopeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hh⟩,rfl,rfl⟩ := h
  intro N z F hL hz c hy hw s hc
  apply slopeCollect F hL hz hy hw (List.all_eq_true.mp hv) (fun _ h => (hc _ h).1)
  intro q hq
  obtain ⟨hp,hl,hu⟩ := hc q hq
  have hmem : q ∈ List.range' L (H-L) := by simp;omega
  have e := List.all_eq_true.mp hh q hmem
  simpa [allowed hp] using e
set_option maxHeartbeats 1500000 in
theorem SlopeSpan.join (f : SlopeSpan w L M A D) (g : SlopeSpan w M H A' D') :
    SlopeSpan w L H (A+A') (D+D') := by
  intro N z F hL hz c hy hw s hc
  rw [←sum_filter_add_sum_filter_not s (fun q => q < M)]
  refine le_trans (add_le_add (f F hL hz c hy hw _ ?_) (g F hL hz c hy hw _ ?_)) ?_
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,(hc q hq).2.1,hm⟩
  · intro q hq
    obtain ⟨hq,hm⟩ := mem_filter.mp hq
    exact ⟨(hc q hq).1,not_lt.mp hm,(hc q hq).2.2⟩
  · simp only [bill,Nat.cast_add]
    exact le_of_eq (by ring)
end ChenLoghat.Wide.Allowance
end
end

/- LoghatFrameIndex -/
section
open scoped BigOperators Classical
open Finset Real
namespace Second.Frames
noncomputable section
open Second.Early
open ShortBesselRow
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
abbrev p₃ : shortBase := ⟨3,by simp [shortBase]⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def shortBlockSet (i : Fin 8) : Finset shortBase :=
  univ.filter fun p=>p.val∣(shortBlockAt i).k
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def shortBlockKey (t : Finset shortBase) : Fin 8 :=
  ⟨((List.finRange 8).findIdx fun i=>decide (shortBlockSet i=t)) % 8,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shortBlockKey_read (i : Fin 8) : shortBlockKey (shortBlockSet i)=i := by
  fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shortBlockSet_level (i : Fin 8) : level (blockPrimes (shortBlockSet i))=(shortBlockAt i).k := by
  fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shortBlockSet_three (i : Fin 8) : p₃∈shortBlockSet i := by
  fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shortBlockSet_injective : Function.Injective shortBlockSet := by
  intro i j h
  simpa only [shortBlockKey_read] using congrArg shortBlockKey h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shortBlockSet_all : ((univ : Finset shortBase).powerset.filter fun t=>p₃∈t)=
    univ.image shortBlockSet := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shortBlock_zero {t : Finset shortBase} (h : p₃∉t) : blockWeight t=0 := by
  unfold blockWeight
  have hp : p₃∈(univ\t) := mem_sdiff.mpr ⟨mem_univ _,h⟩
  rw [prod_eq_zero hp (by norm_num [p₃]),mul_zero]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def blockCoeffRat (t : Finset shortBase) : ℚ :=
  (∏ p∈t,1/((p.val:ℚ)-2)) * (∏ p∈(univ\t),((p.val:ℚ)-3)/((p.val:ℚ)-2))*
    (∏ p∈blockPrimes t,(p-1):ℕ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem blockCoeffRat_real (t : Finset shortBase) : (blockCoeffRat t:ℝ)=
    blockWeight t*((level (blockPrimes t)).totient:ℝ) := by
  unfold blockCoeffRat blockWeight
  rw [card_level (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp))]
  push_cast
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.totient_prime (shortBase_primes p (blockPrimes_subset _ hp))]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_block_coeff (i : Fin 8) : blockWeight (shortBlockSet i)*
    ((level (blockPrimes (shortBlockSet i))).totient:ℝ)=((shortBlockAt i).weight:ℝ) := by
  rw [←blockCoeffRat_real]
  have h : blockCoeffRat (shortBlockSet i)=(shortBlockAt i).weight := by
    fin_cases i <;> decide +kernel
  rw [h]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def supportData (s : Finset ℕ) : Finset (ℕ×ℕ) :=
  (univ : Finset s).powerset.image fun t=>(level (blockPrimes t),supportMultiplicity t)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_support_image (i : Fin 8) : supportData (blockPrimes (shortBlockSet i))=
    (shortBlockAt i).conductors.toFinset := by fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_support_injective (i : Fin 8) : Set.InjOn (fun t : Finset (blockPrimes (shortBlockSet i))=>
    (level (blockPrimes t),supportMultiplicity t)) ↑((univ : Finset (blockPrimes (shortBlockSet i))).powerset) := by
  intro a ha b hb heq
  have hp (t : Finset (blockPrimes (shortBlockSet i))) : (level (blockPrimes t)).primeFactors=blockPrimes t :=
    Nat.primeFactors_prod (fun p hp=>shortBase_primes p (blockPrimes_subset _ (blockPrimes_subset _ hp)))
  have hlev := congrArg Prod.fst heq
  have hpr := congrArg Nat.primeFactors hlev
  rw [hp a,hp b] at hpr
  exact image_injective Subtype.val_injective hpr
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_conductors_nodup (i : Fin 8) : (shortBlockAt i).conductors.Nodup := by fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_conductors_count (i : Fin 8) : ((shortBlockAt i).conductors.map Prod.snd).sum=
    (level (blockPrimes (shortBlockSet i))).totient := by
  rw [card_level (fun p hp=>shortBase_primes p (blockPrimes_subset _ hp))]
  fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_conductors_pos (i : Fin 8) (p : ℕ×ℕ) (hp : p∈(shortBlockAt i).conductors) : 0< p.1 := by
  have h : ∀ f∈(shortBlockAt i).conductors,0<f.1 := by fin_cases i <;> decide +kernel
  exact h p hp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_log_read {n : ℕ} (hn : 0< n) : log (n:ℝ)≤(shortLog n:ℝ) := by
  unfold shortLog
  push_cast
  exact middleLog_read hn
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def shortBlockMoment (r : ShortBesselRow) (power : ℕ) (t : Finset shortBase) : ℝ :=
  if p₃∈t then if power=2 then (r.R2 (shortBlockKey t):ℝ) else (r.R4 (shortBlockKey t):ℝ)
  else ((r.C:ℝ)+(r.H:ℝ)*log 1155)^(power/2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shortBlockMoment_nonneg (r : ShortBesselRow) (power : ℕ) (t : Finset shortBase) :
    0≤ shortBlockMoment r power t := by
  unfold shortBlockMoment
  split_ifs <;> simp only [R2,R4,C,H] <;> push_cast <;> positivity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_cast_map_sum {α : Type*} (xs : List α) (f : α→ℚ) :
    (((xs.map f).sum:ℚ):ℝ)=(xs.map (fun a=>(f a:ℝ))).sum := by
  simp only [Rat.cast_list_sum,List.map_map]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem short_cast_map_prod {α : Type*} (xs : List α) (f : α→ℚ) :
    (((xs.map f).prod:ℚ):ℝ)=(xs.map (fun a=>(f a:ℝ))).prod := by
  simp only [Rat.cast_list_prod,List.map_map]
  rfl
end
end Second.Frames
end
