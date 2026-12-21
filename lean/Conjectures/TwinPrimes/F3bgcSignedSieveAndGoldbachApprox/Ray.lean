import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Linear
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction

/-
SPDX-License-Identifier: Apache-2.0
Dirichlet characters, signed weights and the unsigned progression estimates.
-/
namespace Paired
open Polynomial hiding map_div
open Finset Chowla02 Chowla05
open scoped Classical ComplexConjugate
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
noncomputable section

abbrev Field3 := ZMod 3
abbrev Mang := polyMangoldt Field3
abbrev Modulus := {g : R3 // g.Monic}
abbrev Char (g : Modulus) := (AdjoinRoot g.val)ˣ →* ℂˣ

abbrev finiteResidue (g : Modulus) : Fintype (AdjoinRoot g.val) :=
  Fintype.ofEquiv (Fin g.val.natDegree → Field3) (AdjoinRoot.powerBasisAux' g.property).equivFun.toEquiv.symm

abbrev finiteUnits (g : Modulus) : Fintype (AdjoinRoot g.val)ˣ := by
  letI := finiteResidue g
  exact Fintype.ofFinite _

def chars (g : Modulus) : Finset (Char g) := by
  let := finiteUnits g
  exact @univ _ (Fintype.ofFinite _)

def volume (g : Modulus) : ℝ := @Fintype.card _ (finiteUnits g)

variable {g : Modulus} {χ : Char g} {P Q D E M f a b h : R3} {n d e x y j i s r k p L N : ℕ}
variable {lam : Field3}

theorem volume_one (g : Modulus) : 1 ≤ volume g := by
  let := finiteUnits g
  unfold volume
  exact_mod_cast Fintype.card_pos (α := (AdjoinRoot g.val)ˣ)

theorem volume_pos (g : Modulus) : 0 < volume g := zero_lt_one.trans_le (volume_one g)

theorem mem_chars (χ : Char g) : χ ∈ chars g := by
  let := finiteUnits g
  exact @mem_univ _ (Fintype.ofFinite _) _

def ray (χ : Char g) (f : R3) : ℂ :=
  if hc : IsCoprime f g.val then (χ (residueUnit Field3 f g.val hc) : ℂ) else 0

theorem ray_ok (χ : Char g) (hc : IsCoprime f g.val) :
    ray χ f = ↑(χ (residueUnit Field3 f g.val hc)) :=
  dite_eq_left hc

theorem ray_bad (χ : Char g) (hc : ¬IsCoprime f g.val) : ray χ f = 0 :=
  dite_eq_right hc

theorem ray_norm (χ : Char g) (f : R3) : ‖ray χ f‖ ≤ 1 := by
  let := finiteUnits g
  by_cases hc : IsCoprime f g.val
  · rw [ray_ok χ hc, norm_eval_character]
  rw [ray_bad χ hc, norm_zero]
  exact zero_le_one

theorem ray_principal (f : R3) : ray (1:Char g) f = if IsCoprime f g.val then 1 else 0 := by
  by_cases h : IsCoprime f g.val
  · rw [ray_ok _ h,ite_eq_left h];rfl
  rw [ray_bad _ h,ite_eq_right h]

theorem ray_mul (χ : Char g) (a b : R3) : ray χ (a*b) = ray χ a*ray χ b := by
  by_cases h : IsCoprime (a*b) g.val
  · obtain ⟨ha,hb⟩ := IsCoprime.mul_left_iff.mp h
    have he : residueUnit Field3 (a*b) g.val h =
        residueUnit Field3 a g.val ha * residueUnit Field3 b g.val hb := by
      apply Units.ext
      rw [Units.val_mul,residueUnit_val,residueUnit_val,residueUnit_val,map_mul]
    rw [ray_ok χ h,ray_ok χ ha,ray_ok χ hb,he,map_mul,Units.val_mul]
  rw [IsCoprime.mul_left_iff] at h
  rw [ray_bad χ (mt IsCoprime.mul_left_iff.mp h)]
  by_cases ha : IsCoprime a g.val
  · rw [ray_bad χ (fun hb => h ⟨ha,hb⟩),mul_zero]
  rw [ray_bad χ ha,zero_mul]

theorem ray_one (χ : Char g) : ray χ 1 = 1 := by
  have he : residueUnit Field3 1 g.val isCoprime_one_left = 1 := by
    apply Units.ext
    rw [residueUnit_val,map_one];rfl
  rw [ray_ok _ isCoprime_one_left,he,map_one];rfl

def lift (χ : Char g) : (AdjoinRoot g.val)ˣ × ↥(unitsAt Field3 0) →* ℂˣ :=
  χ.comp (MonoidHom.fst _ _)

theorem lift_ne (hχ : χ ≠ 1) : lift χ ≠ 1 := by
  intro h
  exact hχ (MonoidHom.ext (fun u => DFunLike.congr_fun h (u,1)))

theorem ray_lift (χ : Char g) (hf : f.Monic) :
    ray χ f = rayWeight Field3 g.val 0 (lift χ) f := by
  by_cases hc : IsCoprime f g.val
  · rw [ray_ok _ hc,rayWeight,dite_eq_left (show f.Monic ∧ IsCoprime f g.val from ⟨hf,hc⟩)]
    rfl
  rw [ray_bad _ hc,rayWeight,dite_eq_right (show ¬(f.Monic ∧ IsCoprime f g.val) from fun h => hc h.2)]

theorem orth_units (u v : (AdjoinRoot g.val)ˣ) :
    (∑ χ ∈ chars g, conj (χ u : ℂ) * (χ v : ℂ)) = if v = u then (volume g : ℂ) else 0 := by
  let := finiteUnits g
  have h : ∀ χ : Char g, conj (χ u : ℂ) * (χ v : ℂ) = (χ (v / u) : ℂ) := by
    intro χ
    rw [map_div, Units.val_div_eq_div_val, div_eq_mul_inv,
      Complex.inv_eq_conj (norm_eval_character χ u), mul_comm]
  simp_rw [h]
  rw [volume,Complex.ofReal_natCast]
  simpa only [div_eq_one] using! dual_orthogonality (v / u)

theorem chars_card (g : Modulus) : ((chars g).card : ℝ) = volume g := by
  have ht := orth_units (g := g) 1 1
  simp only [map_one,Units.val_one,map_one,mul_one,sum_const,nsmul_eq_mul,ite_true,mul_one] at ht
  exact_mod_cast ht

theorem orth (ha : IsCoprime a g.val) (f : R3) :
    (∑ χ ∈ chars g, conj (ray χ a)*ray χ f) = if g.val ∣ f-a then (volume g : ℂ) else 0 := by
  by_cases hf : IsCoprime f g.val
  · simp only [ray_ok _ ha,ray_ok _ hf]
    have he : residueUnit Field3 f g.val hf = residueUnit Field3 a g.val ha ↔ g.val ∣ f-a := by
      rw [← AdjoinRoot.mk_eq_mk]
      rw [Units.ext_iff,residueUnit_val,residueUnit_val]
    rw [orth_units]
    simp only [he]
  have hh : ¬g.val ∣ f-a := by
    rintro ⟨u,hu⟩
    apply hf
    rw [sub_eq_iff_eq_add.mp hu, IsCoprime.mul_add_left_left_iff]
    exact ha
  simp [ray_bad _ hf,hh]

theorem orth_bound (g : Modulus) (a b : R3) :
    ‖∑ χ ∈ chars g, conj (ray χ a)*ray χ b‖ ≤ if g.val ∣ b-a then volume g else 0 := by
  by_cases ha : IsCoprime a g.val
  · rw [orth ha]
    split
    · rw [Complex.norm_real,Real.norm_of_nonneg (volume_pos _).le]
    simp
  simp only [ray_bad _ ha,map_zero,zero_mul,sum_const_zero,norm_zero]
  split
  · exact (volume_pos _).le
  exact le_rfl

theorem md_eq (n : ℕ) : monicDegreePolys Field3 n = box n := by
  ext P
  rw [mem_monicDegreePolys_iff,box_spec]

def root (n : ℕ) := Real.sqrt ((3:ℝ)^n)
theorem root_nonneg (n : ℕ) : 0 ≤ root n := Real.sqrt_nonneg _
theorem root_pos (n : ℕ) : 0 < root n := Real.sqrt_pos.mpr (by positivity)
theorem root_sq (n : ℕ) : root n^2 = 3^n := Real.sq_sqrt (by positivity)
theorem root_mul (n m : ℕ) : root (n+m) = root n*root m := by
  unfold root;rw [pow_add,Real.sqrt_mul (by positivity)]
theorem root_le (hi : i ≤ j) : root i ≤ root j :=
  Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hi)
theorem root_one (n : ℕ) : 1 ≤ root n :=
  (by simp [root] : 1 ≤ root 0).trans (root_le (Nat.zero_le n))

theorem mang_mass (hn : 0 < n) : (∑ f ∈ box n, Mang f) = 3^n := by
  have h := monic_mangoldt_mass Field3 n hn
  rw [md_eq,Nat.card_eq_fintype_card,show Fintype.card Field3 = 3 from ZMod.card 3] at h
  exact h

theorem mang_ray (hχ : χ ≠ 1) (hn : 0 < n) :
    ‖∑ f ∈ box n, (Mang f : ℂ) * ray χ f‖ ≤ (g.val.natDegree:ℝ)*root n := by
  have h := FHayes.actual_hayes g.val g.property 0 n hn (lift χ) (lift_ne hχ)
  rw [mixedLambda_eq_monic,md_eq,show Fintype.card Field3 = 3 from ZMod.card 3,Nat.cast_ofNat,
    Nat.add_zero] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le g.val.natDegree 1) (root_nonneg _)))
  exact sum_congr rfl fun _ hf => by rw [ray_lift _ (box_spec.mp hf).1]
theorem power_mass {n : ℕ} (hn : 0 < n) :
    (∑ P ∈ (box n).filter (fun P => ¬Irreducible P), (polyMangoldt Field3 P : ℝ)) ≤
      (n : ℝ) * Real.sqrt ((3 : ℝ) ^ n) := by
  have h := properPower_mass_le_sum Field3 n hn
  rw [md_eq, Nat.card_eq_fintype_card, show Fintype.card Field3 = 3 from ZMod.card 3] at h
  calc
    _ ≤ ∑ d ∈ Icc 1 (n / 2), (3 : ℝ) ^ d := by exact_mod_cast h
    _ ≤ ∑ _d ∈ Icc 1 (n / 2), Real.sqrt ((3 : ℝ) ^ n) := by
      refine sum_le_sum fun d hd => ?_
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by have := mem_Icc.mp hd; omega)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (Real.sqrt_nonneg _)

theorem mang_prime (hm : P.Monic) (hi : Irreducible P) : Mang P = P.natDegree :=
  polyMangoldt_eq_natDegree_of_irreducible hm hi

theorem prime_mass (hn : 0 < n) : n*(primes n).card ≤ 3^n := by
  rw [← mang_mass hn]
  have he : ∑ P ∈ primes n, Mang P = n*(primes n).card := by
    rw [sum_congr rfl (fun P hp =>
      (mang_prime (prime_mem.mp hp).1 (prime_mem.mp hp).2.1).trans (prime_mem.mp hp).2.2)]
    rw [sum_const,smul_eq_mul,mul_comm]
  rw [← he]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem mass_diff (hn : 0 < n) :
    (3:ℝ)^n - n*(primes n).card ≤ n*root n := by
  have he : (∑ P ∈ primes n, (Mang P:ℝ)) = n*((primes n).card:ℝ) := by
    rw [sum_congr rfl (fun P hp => congrArg (Nat.cast (R := ℝ))
      ((mang_prime (prime_mem.mp hp).1 (prime_mem.mp hp).2.1).trans (prime_mem.mp hp).2.2))]
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have hv := sum_filter_add_sum_filter_not (box n) Irreducible (fun P => (Mang P:ℝ))
  have hu : (∑ P ∈ box n, (Mang P:ℝ)) = 3^n := by exact_mod_cast mang_mass hn
  rw [hu] at hv
  rw [← he,primes,← hv,add_sub_cancel_left]
  exact power_mass hn

theorem power_dvd_max (hp : P ≠ 0) (hg : ¬P ∣ f)
    (hd : P^i ∣ P^k*f) : i ≤ k := by
  by_contra! h
  have hh := (pow_dvd_pow P h).trans hd
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at hh
  contradiction

theorem mang_step (hp : P.Monic) (hi : Irreducible P) (hf : f.Monic) :
    ∑ D ∈ divs (P*f), Mang D = P.natDegree + ∑ D ∈ divs f, Mang D := by
  obtain ⟨u,t,hp',he⟩ := WfDvdMonoid.max_power_factor hf.ne_zero hi
  let B := P^(u+1)
  have hb : B ∣ P*f := by rw [he,← mul_assoc,← pow_succ'];exact dvd_mul_right _ _
  have hn : B ∉ divs f := by
    intro h
    have hh := ((divs_mem hf).mp h).2
    rw [he] at hh
    exact (Nat.lt_succ_self u).not_ge (power_dvd_max hp.ne_zero hp' hh)
  have hs : insert B (divs f) ⊆ divs (P*f) := by
    intro D h
    rw [divs_mem (hp.mul hf)]
    rcases mem_insert.mp h with rfl|hd
    · exact ⟨hp.pow _,hb⟩
    obtain ⟨hm,hd⟩ := (divs_mem hf).mp hd
    exact ⟨hm,hd.mul_left _⟩
  have hB : Mang B = P.natDegree := polyMangoldt_eq_of_pow hp hi (Nat.succ_pos _)
  rw [← hB,← sum_insert hn]
  symm
  refine sum_subset hs fun D hd hn => ?_
  obtain ⟨hm,hd⟩ := (divs_mem (hp.mul hf)).mp hd
  by_contra h0
  obtain ⟨Q,hq,hqi,i,hi',rfl⟩ := (polyMangoldt_ne_zero_iff _).mp h0
  by_cases heq : Q=P
  · subst Q
    rw [he,← mul_assoc,← pow_succ'] at hd
    have hx := power_dvd_max hp.ne_zero hp' hd
    by_cases hh : i=u+1
    · exact hn (mem_insert.mpr (.inl (congrArg (P^·) hh)))
    exact hn (mem_insert.mpr (.inr ((divs_mem hf).mpr
      ⟨hm,by rw [he];exact (pow_dvd_pow _ (by omega : i ≤ u)).trans (dvd_mul_right _ _)⟩)))
  have hc : IsCoprime Q P := hqi.coprime_iff_not_dvd.mpr
    (fun h => heq (eq_of_monic_of_associated hq hp (hqi.associated_of_dvd hi h)))
  exact hn (mem_insert.mpr (.inr ((divs_mem hf).mpr ⟨hm,(hc.pow_left (m := i)).dvd_of_dvd_mul_left hd⟩)))

theorem mang_one : Mang 1 = 0 := Nat.eq_zero_of_le_zero
  ((polyMangoldt_le_natDegree _).trans (natDegree_one.le))

theorem mang_divisor {f : R3} (hf : f.Monic) : ∑ D ∈ divs f, Mang D = f.natDegree := by
  by_cases h : IsUnit f
  · rw [hf.eq_one_of_isUnit h,divs,Selberg.div_one,sum_singleton,mang_one,natDegree_one]
  obtain ⟨P,hp,hi,g,he⟩ := exists_monic_irreducible_factor f h
  have hg := hp.of_mul_monic_left (show (P*g).Monic from he ▸ hf)
  rw [he,hp.natDegree_mul hg,mang_step hp hi hg,mang_divisor hg]
termination_by f.natDegree
decreasing_by
  rw [he,hp.natDegree_mul hg]
  have := hp.natDegree_pos_of_not_isUnit hi.not_isUnit
  omega

def twist (χ : Char g) (f : R3) := parity f * ray χ f
def psi (χ : Char g) (n : ℕ) := ∑ f ∈ box n, (Mang f:ℂ) * twist χ f
def total (χ : Char g) (n : ℕ) := ∑ f ∈ box n, twist χ f

theorem twist_mul (χ : Char g) (ha : a.Monic) (hb : b.Monic) :
    twist χ (a*b) = twist χ a * twist χ b := by
  rw [twist,parity_mul ha hb,ray_mul,twist,twist]
  ring

theorem twist_le (χ : Char g) (f : R3) : ‖twist χ f‖ ≤ 1 := by
  rw [twist,norm_mul,parity_norm,one_mul]
  exact ray_norm _ _

theorem total_le (χ : Char g) (n : ℕ) : ‖total χ n‖ ≤ 3^n := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun f _ => twist_le χ f)).trans_eq ?_)
  rw [nsmul_eq_mul,mul_one,box_real]

theorem psi_le (χ : Char g) (hn : 0 < n) : ‖psi χ n‖ ≤ 3^n := by
  refine (norm_sum_le _ _).trans ?_
  have h : (∑ f ∈ box n, (Mang f:ℝ)) = 3^n := by exact_mod_cast mang_mass hn
  rw [← h]
  refine sum_le_sum fun f _ => ?_
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (twist_le _ _)

theorem lambda_identity (χ : Char g) (n : ℕ) :
    (n:ℂ) * total χ n = ∑ i ∈ Icc 1 n, psi χ i * total χ (n-i) := by
  let W := fun D f => (Mang D:ℂ)*twist χ D*twist χ f
  have h : (n:ℂ) * total χ n = ∑ f ∈ box n, ∑ D ∈ divs f, W D (f /ₘ D) := by
    rw [total,mul_sum]
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨hm,hx⟩ := box_spec.mp hf
    have hv : (n:ℂ) = ∑ D ∈ divs f, (Mang D:ℂ) := by rw [← Nat.cast_sum,mang_divisor hm,hx]
    rw [hv,sum_mul]
    refine sum_congr rfl fun D hd => ?_
    obtain ⟨hD,hdiv⟩ := (divs_mem hm).mp hd
    unfold W
    rw [mul_assoc,← twist_mul _ hD (div_monic hm hD hdiv),mul_quot hD hdiv]
  rw [h,split_sum_full]
  symm
  trans ∑ i ∈ Icc 1 n, ∑ D ∈ box i, ∑ f ∈ box (n-i), W D f
  · simp only [psi,total,W,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_comm
  refine sum_subset (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)) ?_
  intro i hi hn
  have : i=0 := by
    have := mem_range.mp hi
    rw [mem_Icc] at hn
    omega
  simp [this,show countMonicBox 0 = {1} from zero_box,W,mang_one]

theorem psi_ray (hχ : χ ≠ 1) (hn : 0 < n) :
    ‖psi χ n‖ ≤ ((g.val.natDegree:ℝ)+2*n)*root n := by
  let A := fun f => (Mang f:ℂ)*ray χ f
  let B := fun f => (Mang f:ℂ)*twist χ f
  have he : psi χ n + ∑ f ∈ box n, A f =
      ∑ f ∈ (box n).filter (fun f => ¬ Irreducible f), (B f+A f) := by
    rw [psi,← sum_add_distrib,sum_filter]
    refine sum_congr rfl fun f _ => ?_
    by_cases hi : Irreducible f
    · simp [twist,A,hi,parity_prime hi]
    exact (ite_eq_left hi).symm
  have hb (f : R3) : ‖B f+A f‖ ≤ 2*(Mang f:ℝ) := by
    refine (norm_add_le _ _).trans ?_
    rw [show B f=(Mang f:ℂ)*twist χ f from rfl,show A f=(Mang f:ℂ)*ray χ f from rfl,
      norm_mul,norm_mul,Complex.norm_natCast,two_mul]
    exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) (twist_le _ _))
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (ray_norm _ _))
  have ht : ‖psi χ n+∑ f ∈ box n, A f‖ ≤ 2*(n*root n) := by
    rw [he]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun f _ => hb f).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (power_mass hn) (by norm_num)
  have hu : ‖∑ f ∈ box n, A f‖ ≤ (g.val.natDegree:ℝ)*root n := mang_ray hχ hn
  have h := norm_sub_le (psi χ n + ∑ f ∈ box n, A f) (∑ f ∈ box n, A f)
  rw [add_sub_cancel_right] at h
  linarith

variable {q : ℝ}

def price (χ : Char g) (q : ℝ) (i : ℕ) := ‖psi χ i‖ / (root i*q^i)

theorem price_low (χ : Char g) (hq : 1 < q) (hi : 0 < i) : price χ q i ≤ 3^i := by
  exact (div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (root_one i) (one_le_pow₀ hq.le))).trans (psi_le χ hi)

theorem price_high (hχ : χ ≠ 1) (hq : 1 < q) (hi : 0 < i) (hd : g.val.natDegree ≤ n)
    (hin : i ≤ n) : price χ q i ≤ 3*n*(q⁻¹)^i := by
  have hq₀ : 0 < q := by linarith
  rw [price,inv_pow,← div_eq_mul_inv,div_mul_eq_div_div]
  have hu : ‖psi χ i‖ / root i ≤ 3*n := by
    rw [div_le_iff₀ (root_pos _)]
    refine (psi_ray hχ hi).trans (mul_le_mul_of_nonneg_right ?_ (root_nonneg _))
    exact_mod_cast (by omega : g.val.natDegree+2*i ≤ 3*n)
  exact div_le_div_of_nonneg_right hu (by positivity)

def tailControl (s : ℕ) (q : ℝ) (m : ℕ) :=
    6*(s:ℝ)*((q⁻¹)^m/(1-q⁻¹)) ≤ 1

theorem tail_choose (s : ℕ) (q : ℝ) (hq : 1 < q) : ∃ m, tailControl s q m := by
  have h₀ := inv_lt_one_of_one_lt₀ hq
  have h₁ : 0 < q := by linarith
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h₀).div_const (1-q⁻¹)
  have hh := he.const_mul (6*(s:ℝ))
  rw [zero_div,mul_zero] at hh
  obtain ⟨m,hm⟩ := (hh.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨m,hm.le⟩

theorem price_sum {m : ℕ} (hχ : χ ≠ 1) (hq : 1 < q) (ht : tailControl s q m)
    (hd : g.val.natDegree ≤ n) (hx : x ≤ n) (hl : 2*(m*3^m) ≤ x) (hs : n ≤ s*x) :
    ∑ i ∈ Icc 1 x, price χ q i ≤ x := by
  let I := (Icc 1 x).filter (· < m)
  let J := (Icc 1 x).filter (fun i => ¬i < m)
  have hI : I.card ≤ m := (card_le_card (t := range m)
    (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range m)
  have h₁ : 2*(∑ i ∈ I, price χ q i) ≤ x := by
    have hb : ∑ i ∈ I, price χ q i ≤ m*(3:ℝ)^m := by
      refine (sum_le_card_nsmul _ _ (3^m:ℝ) (fun i hi =>
        (price_low χ hq (mem_Icc.mp (mem_filter.mp hi).1).1).trans
          (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hi).2.le))).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans (by exact_mod_cast hl)
  have hq₀ : 0 < q := by linarith
  have hu : 0 < 1-q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hJ : J ⊆ Ico m (x+1) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨le_of_not_gt h,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩
  have h₂ : 2*(∑ i ∈ J, price χ q i) ≤ x := by
    have hv : ∑ i ∈ J, price χ q i ≤ 3*(n:ℝ)*((q⁻¹)^m/(1-q⁻¹)) := by
      refine (sum_le_sum (s := J) fun i hi => price_high hχ hq
        (mem_Icc.mp (mem_filter.mp hi).1).1 hd ((mem_Icc.mp (mem_filter.mp hi).1).2.trans hx)).trans ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => by positivity)).trans
        (geom_sum_Ico_le_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq))
    have hn : (n:ℝ) ≤ s*(x:ℝ) := by exact_mod_cast hs
    unfold tailControl at ht
    have hb := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) x)
    have hc := mul_le_mul_of_nonneg_right hn (show (0:ℝ) ≤ (q⁻¹)^m/(1-q⁻¹) by positivity)
    linarith
  rw [← sum_filter_add_sum_filter_not (Icc 1 x) (price χ q) (p := (· < m))]
  linarith

def growth (q : ℝ) (x : ℕ) := root x*q^x

theorem growth_mul (q : ℝ) (x y : ℕ) : growth q (x+y) = growth q x * growth q y := by
  rw [growth,growth,growth,root_mul,pow_add];ring

theorem growth_one (hq : 1 < q) (x : ℕ) : 1 ≤ growth q x :=
  one_le_mul_of_one_le_of_one_le (root_one _) (one_le_pow₀ hq.le)

theorem growth_step (hq : 1 < q) (hi : i ≤ x) (χ : Char g)
    (hh : ‖total χ (x-i)‖ ≤ growth q (x-i)*3^p) :
    ‖psi χ i * total χ (x-i)‖ ≤ price χ q i * (growth q x*3^p) := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq ?_
  have he : growth q x = growth q i*growth q (x-i) := by rw [← growth_mul,Nat.add_sub_of_le hi]
  have hx : 0 < growth q i := zero_lt_one.trans_le (growth_one hq _)
  rw [he,price,← growth]
  field_simp

theorem total_induction {m : ℕ} (hχ : χ ≠ 1) (hq : 1 < q) (ht : tailControl s q m)
    (hd : g.val.natDegree ≤ n) (hp : 2*(m*3^m) ≤ p) (hs : n ≤ s*p)
    (hx : x ≤ n) : ‖total χ x‖ ≤ growth q x*3^p := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases he : x ≤ p
    · exact (total_le _ _).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) he).trans
        (le_mul_of_one_le_left (by positivity) (growth_one hq _)))
    have hbig : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hh := price_sum hχ hq ht hd hx (hp.trans (by omega))
      (hs.trans (Nat.mul_le_mul_left s (by omega)))
    apply le_of_mul_le_mul_left _ hbig
    rw [← Complex.norm_natCast,← norm_mul,lambda_identity,Complex.norm_natCast]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => growth_step hq (mem_Icc.mp hi).2 χ
      (ih (x-i) (by have := mem_Icc.mp hi;omega) (by omega))).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hh (mul_nonneg (zero_le_one.trans (growth_one hq _))
      (by positivity))

theorem nonprincipal (s : ℕ) (hs : 0 < s) : ∃ N, ∀ n p : ℕ, N ≤ n → n ≤ s*p →
    ∀ (g : Modulus), g.val.natDegree ≤ n → ∀ χ : Char g, χ ≠ 1 →
      ∀ x ≤ n, ‖total χ x‖ ≤ root x*3^(2*p) := by
  let q := (3:ℝ)^((s:ℝ)⁻¹)
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨m,hm⟩ := tail_choose s q hq
  refine ⟨s*(2*(m*3^m)),?_⟩
  intro n p hn hp g hd χ hχ x hx
  have hb := Nat.le_of_mul_le_mul_left (hn.trans hp) hs
  refine (total_induction hχ hq hm hd hb hp hx).trans ?_
  have he : q^x ≤ 3^p := calc
    q^x ≤ q^(s*p) := pow_le_pow_right₀ hq.le (hx.trans hp)
    _ = 3^p := by rw [pow_mul,show q^s=3 from Real.rpow_inv_natCast_pow (by norm_num) hs.ne']
  rw [growth,two_mul,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity)) (root_nonneg _)

theorem parity_sum (n : ℕ) : ‖∑ f ∈ box n, parity f‖ ≤ 3*root n := by
  have hm : box n = Wave152A.MD n := by ext f;rw [box_spec,Wave152A.mem_MD]
  have he : ∑ f ∈ box n, parity f = ((∑ f ∈ Wave152A.MD (F := ZMod 3) n, Wave152A.liou f : ℤ):ℂ) := by
    rw [hm,Int.cast_sum]
    exact sum_congr rfl fun _ _ => by simp [parity,Wave152A.liou]
  rw [he,Wave152A.liou_total,show Fintype.card (ZMod 3) = 3 from ZMod.card 3]
  have ht (j : ℕ) (hj : j ≤ (n+1)/2) : (3:ℝ)^j ≤ 3*root n := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (root_nonneg _))
    rw [mul_pow,root_sq,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  split <;> push_cast <;> simp only [norm_neg,norm_pow,Complex.norm_ofNat] <;> exact ht _ (by omega)

theorem parity_multiples (hd : D.Monic) (n : ℕ) :
    ‖∑ f ∈ box n, if D ∣ f then parity f else 0‖ ≤ 3*root n := by
  rw [← sum_filter]
  by_cases hn : D.natDegree ≤ n
  · have he : ∑ f ∈ (box n).filter (D ∣ ·), parity f =
        parity D * ∑ f ∈ box (n-D.natDegree), parity f := by
      rw [mul_sum]
      symm
      have hD : D ∈ box D.natDegree := box_spec.mpr ⟨hd,rfl⟩
      refine sum_bij (fun v _ => D*v) ?_ ?_ ?_ ?_
      · exact fun _ hv => mem_filter.mpr
          ⟨by simpa only [Nat.add_sub_of_le hn] using box_mul hD hv,dvd_mul_right _ _⟩
      · exact fun _ _ _ _ he => mul_left_cancel₀ hd.ne_zero he
      · exact fun _ hf => ⟨_,div_box (mem_filter.mp hf).1 hD (mem_filter.mp hf).2,
          mul_quot hd (mem_filter.mp hf).2⟩
      exact fun _ hv => (parity_mul hd (box_spec.mp hv).1).symm
    rw [he,norm_mul,parity_norm,one_mul]
    exact (parity_sum _).trans (mul_le_mul_of_nonneg_left (root_le (Nat.sub_le _ _)) (by norm_num))
  have he : (box n).filter (D ∣ ·) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun f hf => hn ?_
    obtain ⟨hf,he⟩ := mem_filter.mp hf
    exact (natDegree_le_of_dvd he (box_spec.mp hf).1.ne_zero).trans_eq (box_spec.mp hf).2
  rw [he,sum_empty,norm_zero]
  exact mul_nonneg (by positivity) (root_nonneg _)

theorem ray_inclusion (g : Modulus) (f : R3) :
    ray (1:Char g) f = ∑ D ∈ divs g.val, if D ∣ f then (mob D:ℂ) else 0 := by
  have hm : (gcd f g.val).Monic :=
    (normalize_eq_self_iff_monic (gcd_ne_zero_of_right g.property.ne_zero)).mp (normalize_gcd _ _)
  have he : (divs g.val).filter (· ∣ f) = divs (gcd f g.val) := by
    ext D
    rw [mem_filter,divs_mem g.property,divs_mem hm]
    exact ⟨fun h => ⟨h.1.1,dvd_gcd h.2 h.1.2⟩,fun h => ⟨⟨h.1,h.2.trans (gcd_dvd_right _ _)⟩,h.2.trans (gcd_dvd_left _ _)⟩⟩
  rw [ray_principal,← sum_filter,he,mob_divisor hm]
  have hc : IsCoprime f g.val ↔ gcd f g.val = 1 := by
    exact ⟨fun h => hm.eq_one_of_isUnit
      (h.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)),
      fun h => (show IsRelPrime f g.val from fun _ hx hy => isUnit_of_dvd_one ((dvd_gcd hx hy).trans (dvd_of_eq h))).isCoprime⟩
  by_cases h : IsCoprime f g.val
  · rw [ite_eq_left h,ite_eq_left (hc.mp h)]
  rw [ite_eq_right h,ite_eq_right (mt hc.mpr h)]

theorem principal (g : Modulus) (n : ℕ) :
    ‖total (1:Char g) n‖ ≤ tau g.val*(3*root n) := by
  simp only [total,twist,ray_inclusion,mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (3*root n) ?_).trans_eq
    (by rw [nsmul_eq_mul];rfl))
  intro D hd
  have he (f : R3) :
      parity f*(if D ∣ f then (mob D:ℂ) else 0) = (mob D:ℂ)*(if D ∣ f then parity f else 0) := by
    split <;> simp [mul_comm]
  simp only [he,← mul_sum,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mu_bound mob_ok _)).trans
    (parity_multiples ((divs_mem g.property).mp hd).1 n)

structure RayBound (n p : ℕ) : Prop where
  div : ∀ D : R3, D.Monic → D.natDegree ≤ n → tau D ≤ 3^p
  total : ∀ g : Modulus, g.val.natDegree ≤ n → ∀ χ : Char g, ∀ x ≤ n,
    ‖Paired.total χ x‖ ≤ root x*3^(2*p)

theorem ray_large (s : ℕ) (hs : 0 < s) : ∃ N, ∀ n p : ℕ, N ≤ n → n ≤ s*p →
    RayBound n p := by
  obtain ⟨N,hN⟩ := nonprincipal s hs
  refine ⟨N+divThreshold 1 s+1,?_⟩
  intro n p hn hp
  have h₁ := Sparse.divCap_of_threshold (C := 1) (m := n) (by decide) hs (by omega)
  have h₂ : n/s ≤ p := by
    rw [Nat.div_le_iff_le_mul hs,mul_comm];omega
  have hu (D : R3) (hm : D.Monic) (hd : D.natDegree ≤ n) : tau D ≤ 3^p :=
    (divCap_tau h₁ hm (by omega)).trans (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 3) h₂))
  refine ⟨hu,?_⟩
  intro g hd χ x hx
  by_cases hc : χ = 1
  · subst χ
    refine (principal g x).trans ?_
    rw [mul_comm (3:ℝ),mul_left_comm]
    have hp₀ : 1 ≤ p := by by_contra! h;rw [show p=0 by omega,mul_zero] at hp;omega
    refine mul_le_mul_of_nonneg_left ?_ (root_nonneg _)
    calc
      _ ≤ 3^p*3 := mul_le_mul_of_nonneg_right (hu g.val g.property hd) (by norm_num)
      _ = 3^(p+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  exact hN n p (by omega) hp g hd χ hc x hx

def packet (y : ℕ) (c : R3 → ℂ) (χ : Char g) := ∑ M ∈ box y, c M * ray χ M

theorem count_res (g : Modulus) (P : R3) (y : ℕ) :
    ((box y).filter (fun Q => g.val ∣ Q-P)).card ≤ 3^(y-g.val.natDegree) := by
  refine le_trans ?_ (countFiber g.property.ne_zero y (P-X^y))
  refine card_le_card_of_injOn (· - X^y) ?_ (fun _ _ _ _ h => sub_left_injective h)
  intro Q hq
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  rw [mem_coe,mem_filter,basisBox_mem,sub_sub_sub_cancel_right]
  exact ⟨(monic_degree_iff_sub_lt (monic_X_pow y) (natDegree_X_pow y) _).mp
    (box_spec.mp hq),hd⟩

variable {c : R3 → ℂ}

theorem packet_expand (g : Modulus) (y : ℕ) (c : R3 → ℂ) :
    ((∑ χ ∈ chars g, ‖packet y c χ‖^2 : ℝ):ℂ) =
      ∑ M ∈ box y, ∑ Q ∈ box y, conj (c M)*c Q *
        ∑ χ ∈ chars g, conj (ray χ M)*ray χ Q := by
  rw [Complex.ofReal_sum]
  have hh (χ : Char g) : ((‖packet y c χ‖^2:ℝ):ℂ) =
      ∑ M ∈ box y, ∑ Q ∈ box y, conj (c M)*c Q * (conj (ray χ M)*ray χ Q) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',mul_comm,packet,map_sum,sum_mul]
    refine sum_congr rfl fun M _ => ?_
    rw [mul_sum,map_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem packet_energy (g : Modulus) (hc : light y c) :
    (∑ χ ∈ chars g, ‖packet y c χ‖^2) ≤ 3^y*(3^(y-g.val.natDegree)*volume g) := by
  rw [← Real.norm_of_nonneg (sum_nonneg (s := chars g) (fun χ _ =>
    sq_nonneg ‖packet y c χ‖)),← Complex.norm_real,packet_expand]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (3^(y-g.val.natDegree)*volume g)
    ?_).trans_eq (by rw [nsmul_eq_mul,box_real]))
  intro M hm
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun Q =>
    if g.val ∣ Q-M then volume g else 0) ?_).trans ?_)
  · intro Q hq
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left
      (norm_nonneg _) (hc _ hm)).trans (hc _ hq))).trans (orth_bound _ _ _)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_res g M y) (volume_pos _).le

def pattern (g : Modulus) (a : R3) (y N : ℕ) (c : R3 → ℂ) :=
  ∑ M ∈ box y, ∑ V ∈ box N, if g.val ∣ M*V-a then c M * parity V else 0

theorem projection (ha : IsCoprime a g.val) (y N : ℕ) (c : R3 → ℂ) :
    (volume g:ℂ) * pattern g a y N c =
      ∑ χ ∈ chars g, conj (ray χ a) * packet y c χ * total χ N := by
  rw [pattern,mul_sum]
  simp only [packet,total,mul_sum,sum_mul]
  rw [sum_comm (s := box y)]
  rw [sum_comm (s := chars g)]
  refine sum_congr rfl fun V _ => ?_
  rw [sum_comm (s := chars g)]
  refine sum_congr rfl fun M _ => ?_
  have he : (volume g:ℂ)*(if g.val ∣ M*V-a then c M * parity V else 0) =
      (c M*parity V)*∑ χ ∈ chars g, conj (ray χ a)*ray χ (M*V) := by
    rw [orth ha];split <;> simp [mul_comm]
  rw [he,mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [ray_mul,twist]
  ring

theorem RayBound.pattern (H : RayBound n p) (hd : g.val.natDegree ≤ n)
    (ha : IsCoprime a g.val) (hN : N ≤ n) (hc : light y c) :
    ‖Paired.pattern g a y N c‖^2 ≤ (3:ℝ)^(N+4*p+y+(y-g.val.natDegree)) := by
  have he : volume g * ‖Paired.pattern g a y N c‖ ≤
      (∑ χ ∈ chars g, ‖packet y c χ‖) * (root N*3^(2*p)) := by
    rw [← Real.norm_of_nonneg (volume_pos g).le,← Complex.norm_real,← norm_mul,
      projection ha,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (ray_norm _ _))
      (H.total _ hd χ N hN) (norm_nonneg _) (norm_nonneg _)
  have h₀ := volume_pos g
  have hh := pow_le_pow_left₀ (mul_nonneg h₀.le (norm_nonneg _)) he 2
  rw [mul_pow,mul_pow] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h₀)
  refine hh.trans ?_
  have ht := sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (packet_energy g hc) (Nat.cast_nonneg _))
  rw [chars_card] at ht
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
  rw [mul_pow,root_sq,← pow_mul,show 2*p*2 = 4*p by omega,pow_add,pow_add,pow_add]
  ring

def cleanRay (y : ℕ) (h : R3) (c : R3 → ℂ) := ∀ M ∈ box y, c M ≠ 0 → IsCoprime M h

theorem reduce_pattern {B T : R3} (hB : B ∈ box i) (hT : T.Monic) (hi : i ≤ N)
    (hc : cleanRay y (B*a) c) :
    pattern ⟨B*T,(box_spec.mp hB).1.mul hT⟩ (B*a) y N c =
      parity B * pattern ⟨T,hT⟩ a y (N-i) c := by
  have hb := (box_spec.mp hB).1
  rw [pattern,pattern,mul_sum]
  refine sum_congr rfl fun M hM => ?_
  by_cases h₀ : c M = 0
  · simp [h₀]
  have hm := (IsCoprime.mul_right_iff.mp (hc M hM h₀)).1.symm
  rw [← sum_filter,← sum_filter,mul_sum]
  symm
  have he (V : R3) : B*T ∣ M*(B*V)-B*a ↔ T ∣ M*V-a := by
    rw [mul_left_comm,← mul_sub,mul_dvd_mul_iff_left hb.ne_zero]
  refine sum_bij (fun V _ => B*V) ?_ (fun _ _ _ _ h => mul_left_cancel₀ hb.ne_zero h) ?_ ?_
  · intro V hv
    obtain ⟨hv,hd⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨by simpa only [Nat.add_sub_of_le hi] using box_mul hB hv,
      (he _).mpr hd⟩
  · intro Z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have hz' : B ∣ Z := hm.dvd_of_dvd_mul_left
      ((dvd_sub_left (dvd_mul_right B a)).mp ((dvd_mul_right B T).trans hd))
    exact ⟨_,mem_filter.mpr ⟨div_box hz hB hz',(he _).mp (by rwa [mul_quot hb hz'])⟩,
      mul_quot hb hz'⟩
  · intro V hv
    rw [parity_mul hb (box_spec.mp (mem_filter.mp hv).1).1]
    ring

theorem RayBound.bottom (H : RayBound n p) (hd : D ∈ box d)
    (hc : light y c) (hh : cleanRay y h c) (h₁ : 2*d+8*p ≤ n) (h₂ : d+y+8*p ≤ n) :
    3^d * 3^p * ‖Paired.pattern ⟨D,(box_spec.mp hd).1⟩ h y (n-y) c‖ * 3^p ≤ (3:ℝ)^n := by
  obtain ⟨B,T,A,hB,hT,rfl,rfl,hc'⟩ := PairedLinear.factor_pair (box_spec.mp hd).1.ne_zero h
  have ht := hB.of_mul_monic_left (box_spec.mp hd).1
  have hdeg := (box_spec.mp hd).2
  rw [natDegree_mul hB.ne_zero hT] at hdeg
  have hb : B ∈ box B.natDegree := box_spec.mpr ⟨hB,rfl⟩
  rw [reduce_pattern hb ht (by omega) hh,norm_mul,parity_norm,one_mul]
  have hw := H.pattern (g := ⟨T,ht⟩) (N := n-y-B.natDegree) (by dsimp;omega)
    hc'.symm (by omega) hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
    (by positivity)).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by dsimp;omega)

theorem shift_back (hl : lam=1 ∨ lam= -1) (f D h : R3) :
    D ∣ shift lam (opposite lam h) f ↔ D ∣ f-h := by
  rw [shift,opposite,← sub_eq_add_neg,← mul_sub]
  exact ⟨fun hd => by simpa only [sign_mul hl] using hd.mul_left (C lam),fun hd => hd.mul_left _⟩

variable {u : R3 → ℂ}

theorem cross_sum (H : Shifted n lam h) (hy : y ≤ n) (u c : R3 → ℂ) (d : ℕ) :
    corr n lam h (divisor d u) (signedDiv y c) =
    ∑ D ∈ box d, u D * ∑ M ∈ box y, ∑ V ∈ box (n-y),
      if D ∣ M*V-h then (c M * parity M)*parity V else 0 := by
  rw [corr_flip H,signed_sum hy]
  simp only [remnant,divisor,slice,mul_sum]
  rw [sum_comm (s := box d)]
  refine sum_congr rfl fun M hm => ?_
  rw [sum_comm (s := box d)]
  refine sum_congr rfl fun V hv => sum_congr rfl fun D _ => ?_
  rw [shift_back H.1,parity_mul (box_spec.mp hm).1 (box_spec.mp hv).1]
  split <;> ring

theorem RayBound.cross (T : RayBound n p) (H : Shifted n lam h)
    (hu : mild d u) (hc : light y c) (hh : cleanRay y h c)
    (h₁ : 2*d+8*p ≤ n) (h₂ : d+y+8*p ≤ n) (ht : (n+1)^L ≤ 3^p) :
    saving n L (corr n lam h (divisor d u) (signedDiv y c)) := by
  let w := fun M => c M * parity M
  have hw : light y w := fun M hM => by
    rw [show w M = _ from rfl,norm_mul,parity_norm,mul_one]
    exact hc _ hM
  have hw' : cleanRay y h w := fun M hM h₀ => hh _ hM (left_ne_zero_of_mul h₀)
  rw [cross_sum H (by omega)]
  unfold saving
  have hs : tax n L ≤ 3^p := by unfold tax;exact_mod_cast ht
  refine (mul_le_mul (norm_sum_le _ _) hs (tax_pos _ _).le (by positivity)).trans ?_
  rw [sum_mul]
  apply le_trans (b := ∑ _D ∈ box d, (3:ℝ)^n/3^d)
  · refine sum_le_sum fun D hd => ?_
    rw [le_div_iff₀ (by positivity),mul_comm _ ((3:ℝ)^d),norm_mul,← mul_assoc,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((hu _ hd).trans (T.div D (box_spec.mp hd).1 (by rw [(box_spec.mp hd).2];omega)))
      (by positivity)) (norm_nonneg _)) (by positivity)).trans (T.bottom hd hw hw' h₁ h₂)
  rw [sum_const,nsmul_eq_mul,box_real,mul_div_cancel₀ _ (by positivity)]

theorem SignedSetup.divisor_full {a₁ b₁ : ℕ} (S : SignedSetup n a₁ b₁ p L) (T : RayBound n p)
    (H : Shifted n lam h) (hy : y ≤ b₁) (hg : light y c) (hh : cleanRay y h c)
    (hfact : factorable b₁ y c) (ha : roughWeight a₁ d u) (hd : 2*d+10*p ≤ n) :
    saving n L (corr n lam h (sift a₁ (Paired.divisor d u)) (signedDiv y c)) := by
  refine S.divisor H hy hg hfact ha fun i hi v hv => T.cross H hv hg hh (by omega)
    (by have := S.hb;omega) (S.power3 _ (by unfold loss;omega))

abbrev Batch := Finset R3
abbrev PList (S : Batch) := PrimeList S
abbrev combined (S : Batch) := primeSetPoly S
abbrev size (S : Batch) := primeSetDegree S

theorem combined_monic {S : Batch} (hs : PList S) : (combined S).Monic :=
  monic_prod_of_monic _ _ (fun P hp => (hs P hp).1)

def density (P : R3) : ℝ := 1/(3^P.natDegree-1)

theorem volume_formula {S : Batch} (hs : PList S) :
    1 / volume ⟨combined S,combined_monic hs⟩ = ∏ P ∈ S, density P := by
  let e := primeSetCRT S hs
  let _ (p:S) : Fact (Irreducible p.val) := ⟨(hs p.val p.property).2⟩
  let _ (p:S) : Fintype (AdjoinRoot p.val) := finiteResidue ⟨p.val,(hs p.val p.property).1⟩
  let R := AdjoinRoot (combined S)
  have hu : volume ⟨combined S,combined_monic hs⟩ = (Nat.card Rˣ:ℝ) := by
    let := finiteUnits ⟨combined S,combined_monic hs⟩
    exact congrArg Nat.cast Nat.card_eq_fintype_card.symm
  have hc : Nat.card Rˣ=∏p:S,Nat.card (AdjoinRoot p.val)ˣ := by
    have ec := (Units.mapEquiv e.toMulEquiv).toEquiv.trans
      (MulEquiv.piUnits.toEquiv : ((p:S) → AdjoinRoot p.val)ˣ ≃ ((p:S) → (AdjoinRoot p.val)ˣ))
    rw [Nat.card_congr ec,Nat.card_pi]
  have hcard (p:S) : (Nat.card (AdjoinRoot p.val)ˣ :ℝ)=(3:ℝ)^p.val.natDegree-1 := by
    have he : Nat.card (AdjoinRoot p.val)=3^p.val.natDegree := by
      rw [Module.natCard_eq_pow_finrank (K:=Field3),Nat.card_eq_fintype_card,
        show Fintype.card Field3 = 3 from ZMod.card 3]
      congr 1
      exact (AdjoinRoot.powerBasis (hs p.val p.property).1.ne_zero).finrank
    have hpos := Nat.card_pos (α:=AdjoinRoot p.val)
    rw [Nat.card_units,Nat.cast_sub (by omega : 1≤Nat.card (AdjoinRoot p.val)),he,Nat.cast_pow,
      Nat.cast_one,Nat.cast_ofNat]
  rw [hu,hc,Nat.cast_prod]
  simp_rw [hcard]
  rw [one_div,← prod_inv_distrib]
  simpa only [one_div,density] using prod_coe_sort S (fun P => 1/((3:ℝ)^P.natDegree-1))

def primeRay (χ : Char g) (d : ℕ) := ∑ P ∈ primes d, ray χ P

theorem prime_nonpr (hχ : χ ≠ 1) (hd : 0 < d) :
    ‖primeRay χ d‖ ≤ (g.val.natDegree+1:ℝ)*root d := by
  let A := fun f => (Mang f:ℂ)*ray χ f
  have he : (d:ℂ)*primeRay χ d = ∑ f ∈ box d, A f -
      ∑ f ∈ (box d).filter (fun f => ¬ Irreducible f), A f := by
    rw [← sum_filter_add_sum_filter_not _ Irreducible,add_sub_cancel_right,primeRay,mul_sum]
    refine sum_congr (show primes d = _ from rfl) fun P hp => ?_
    obtain ⟨hm,hi,hx⟩ := prime_mem.mp hp
    rw [show A P = (Mang P:ℂ)*ray χ P from rfl,mang_prime hm hi,hx]
  have hh : ‖∑ f ∈ (box d).filter (fun f => ¬ Irreducible f), A f‖ ≤ d*root d := by
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (power_mass hd))
    intro f _
    rw [show A f = (Mang f:ℂ)*ray χ f from rfl,norm_mul,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (ray_norm _ _)
  have h₀ : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by linarith)
  rw [← Complex.norm_natCast (n := d),← norm_mul,he,Complex.norm_natCast]
  refine (norm_sub_le _ _).trans ((add_le_add (mang_ray hχ hd) hh).trans ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (mul_nonneg (Nat.cast_nonneg g.val.natDegree) (root_nonneg d))]

theorem prime_count_bad {S : Batch} (hs : PList S) (hf : f ≠ 0) :
    (S.filter (· ∣ f)).card ≤ f.natDegree := by
  have h : (S.filter (· ∣ f)).card ≤ f.natDegree / 1 :=
    band_prime_card (by decide) hf (fun P hp =>
      ⟨(hs _ hp).1,(hs _ hp).2,(hs _ hp).1.natDegree_pos_of_not_isUnit (hs _ hp).2.not_isUnit⟩)
  simpa using h

theorem prime_pr (g : Modulus) (hd : 0 < d) :
    ‖primeRay (1:Char g) d - ((3:ℂ)^d/d)‖ ≤ (g.val.natDegree+1:ℝ)*root d := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hs : PList (primes d) := fun _ hp => ⟨(prime_mem.mp hp).1,(prime_mem.mp hp).2.1⟩
  have h := prime_count_bad hs g.property.ne_zero
  have hc : primeRay (1:Char g) d = ((primes d).card:ℂ) - ((primes d).filter (· ∣ g.val)).card := by
    have ht := sum_filter_add_sum_filter_not (primes d) (· ∣ g.val) (fun _ => (1:ℂ))
    rw [sum_const,nsmul_eq_mul,mul_one,sum_const (s := primes d),nsmul_eq_mul,mul_one,add_comm,sum_filter] at ht
    rw [eq_sub_iff_add_eq,primeRay,← ht]
    exact congrArg (· + _) (sum_congr rfl fun P hp => by
      rw [ray_principal,(hs P hp).2.coprime_iff_not_dvd]; congr 1)
  rw [hc]
  have hu : (d:ℝ)*(primes d).card ≤ 3^d := by exact_mod_cast prime_mass hd
  have h₁ : ((primes d).card:ℝ) ≤ 3^d/d := (le_div_iff₀ hd').mpr (by rwa [mul_comm])
  have h₂ : 3^d/(d:ℝ) - (primes d).card ≤ root d := by
    rw [sub_le_iff_le_add,div_le_iff₀ hd'];linarith [mass_diff hd]
  have h₃ := mul_le_mul_of_nonneg_left (root_one d) (Nat.cast_nonneg (α := ℝ) g.val.natDegree)
  have h₄ : (((primes d).filter (· ∣ g.val)).card:ℝ) ≤ g.val.natDegree := by exact_mod_cast h
  have hu' := Nat.cast_nonneg (α := ℝ) ((primes d).filter (· ∣ g.val)).card
  have hx := show |((primes d).card:ℝ) - ((primes d).filter (· ∣ g.val)).card -
      3^d/d| ≤ (g.val.natDegree+1:ℝ)*root d by
    rw [abs_of_nonpos (by linarith)]
    linarith
  rw [← Real.norm_eq_abs,← Complex.norm_real] at hx
  push_cast at hx
  exact hx

open UniqueFactorizationMonoid
open Unbal (primeIn)
variable {S T : Batch} {A m : ℕ}

def factors (f : R3) : Batch := (normalizedFactors f).toFinset
def degs (f : R3) := (normalizedFactors f).map natDegree
abbrev om (f : R3) := (normalizedFactors f).card

theorem fac_mem (hf : f.Monic) : P ∈ factors f ↔ primeIn P f := by
  rw [factors,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff hf.ne_zero,Unbal.primeIn]
  tauto

theorem p_factors (hf : f.Monic) : PList (factors f) :=
  fun _ h => ⟨((fac_mem hf).mp h).1,((fac_mem hf).mp h).2.1⟩

theorem combined_nf (hs : PList S) : normalizedFactors (combined S) = S.val := by
  change normalizedFactors (S.prod id) = _
  rw [← Finset.prod_val]
  rw [normalizedFactors_prod_eq _ (fun P hp => (hs P hp).2)]
  exact (Multiset.map_congr (g := id) rfl (fun P hp => (hs P hp).1.normalize_eq_self)).trans
    (Multiset.map_id _)

theorem combined_sf (hs : PList S) : Squarefree (combined S) := by
  rw [squarefree_iff_nodup_normalizedFactors (combined_monic hs).ne_zero,combined_nf hs]
  exact S.nodup

theorem degree_combined (hs : PList S) : (combined S).natDegree = size S :=
  natDegree_prod_of_monic S id (fun _ hp => (hs _ hp).1)

theorem factors_combined (hs : PList S) : factors (combined S) = S := by
  rw [factors,combined_nf hs]
  ext; simp

theorem combined_eq (hf : f.Monic) (hs : Squarefree f) : combined (factors f) = f := by
  change (normalizedFactors f).toFinset.prod id = _
  rw [← Finset.prod_val]
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hs),
    prod_normalizedFactors_eq hf.ne_zero,hf.normalize_eq_self]

theorem degs_sum (hf : f.Monic) : (degs f).sum = f.natDegree := by
  have hz : 0 ∉ normalizedFactors f := fun h =>
    ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp h).1.ne_zero rfl
  rw [degs,← natDegree_multiset_prod _ hz,prod_normalizedFactors_eq hf.ne_zero,hf.normalize_eq_self]

theorem degs_card (f : R3) : (degs f).card = om f := Multiset.card_map _ _

theorem degs_mul (ha : a.Monic) (hb : b.Monic) : degs (a*b) = degs a + degs b := by
  rw [degs,normalizedFactors_mul ha.ne_zero hb.ne_zero,Multiset.map_add]
  rfl

theorem om_mul (ha : a.Monic) (hb : b.Monic) : om (a*b) = om a + om b := by
  rw [om,normalizedFactors_mul ha.ne_zero hb.ne_zero,Multiset.card_add]

theorem om_prime (hi : Irreducible P) : om P = 1 := by
  rw [om,normalizedFactors_irreducible hi,Multiset.card_singleton]

theorem degs_prime (hp : P ∈ primes d) : degs P = {d} := by
  obtain ⟨hm,hi,h⟩ := prime_mem.mp hp
  rw [degs,normalizedFactors_irreducible hi,hm.normalize_eq_self,Multiset.map_singleton,h]

theorem om_zero (hf : f.Monic) : om f = 0 ↔ f = 1 := by
  rw [om,Multiset.card_eq_zero,normalizedFactors_eq_zero_iff hf.ne_zero]
  exact ⟨hf.eq_one_of_isUnit,by rintro rfl;exact isUnit_one⟩

theorem fac_card (hf : f.Monic) (hs : Squarefree f) : (factors f).card = om f :=
  Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hs)

theorem degs_rough (hf : f.Monic) (hr : rough A f) :
    ∀ d ∈ degs f, A < d := by
  intro d hd
  obtain ⟨P,hp,rfl⟩ := Multiset.mem_map.mp hd
  exact hr _ ((fac_mem hf).mp (Multiset.mem_toFinset.mpr hp))

theorem sf_rough (hf : f.Monic) (hr : rough A f) (hc : clean A f) : Squarefree f := by
  rw [squarefree_iff_nodup_normalizedFactors hf.ne_zero,Multiset.nodup_iff_count_le_one]
  intro P
  by_contra! h
  have hp := (fac_mem hf).mp (Multiset.mem_toFinset.mpr
    (Multiset.count_pos.mp (Nat.zero_lt_of_lt h)))
  exact hc ⟨P,hp.1,(hr _ hp).le,(tail05_count_iff hf hp.1 hp.2.1).mpr h⟩

def census : ℕ → R3 → ℝ
  | 0, f => if f=1 then 1 else 0
  | j+1, f => (∑ P ∈ factors f, census j (f /ₘ P)) / (j+1:ℝ)

theorem om_div (hf : f.Monic) (hp : P ∈ factors f) : om f = om (f /ₘ P) + 1 := by
  obtain ⟨hm,hi,hd⟩ := (fac_mem hf).mp hp
  have h := om_mul hm (div_monic hf hm hd)
  rwa [mul_quot hm hd,om_prime hi,add_comm] at h

theorem census_zero (hf : f.Monic) (hj : om f ≠ j) : census j f = 0 := by
  induction j generalizing f with
  | zero => rw [census,ite_eq_right (mt (om_zero hf).mpr hj)]
  | succ j ih =>
    rw [census,sum_eq_zero,zero_div]
    intro P hp
    have h := (fac_mem hf).mp hp
    exact ih (div_monic hf h.1 h.2.2) (by have := om_div hf hp;omega)

theorem census_nonneg (j : ℕ) (f : R3) : 0 ≤ census j f := by
  induction j generalizing f with
  | zero => rw [census];split <;> norm_num
  | succ j ih => rw [census];exact div_nonneg (sum_nonneg fun _ _ => ih _) (by positivity)

theorem census_le (hf : f.Monic) (j : ℕ) : census j f ≤ 1 := by
  induction j generalizing f with
  | zero => rw [census];split <;> norm_num
  | succ j ih =>
    by_cases hj : om f = j+1
    · rw [census,div_le_iff₀ (by positivity),one_mul]
      refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
      · intro P hp
        have h := (fac_mem hf).mp hp
        exact ih (div_monic hf h.1 h.2.2)
      rw [nsmul_eq_mul,mul_one]
      exact_mod_cast (Multiset.toFinset_card_le _).trans hj.le
    rw [census_zero hf hj];exact zero_le_one

theorem census_sf (hf : f.Monic) (hs : Squarefree f) (hj : om f = j) :
    census j f = 1 := by
  induction j generalizing f with
  | zero => rw [census,ite_eq_left ((om_zero hf).mp hj)]
  | succ j ih =>
    have he (P : R3) (hp : P ∈ factors f) : census j (f /ₘ P) = 1 := by
      have h := (fac_mem hf).mp hp
      exact ih (div_monic hf h.1 h.2.2) (hs.squarefree_of_dvd
        (dvd_of_mul_left_eq _ (mul_quot h.1 h.2.2))) (by have := om_div hf hp;omega)
    rw [census,sum_congr rfl he,sum_const,nsmul_eq_mul,fac_card hf hs,hj,
      Nat.cast_add,Nat.cast_one,mul_one,div_self (by positivity)]

abbrev Profile := Multiset ℕ → ℝ
def front (w : Profile) (d : ℕ) : Profile := fun s => w (d ::ₘ s)

def gridMass (A : ℕ) : ℕ → ℕ → Profile → ℝ
  | 0, n, w => if n=0 then w 0 else 0
  | j+1, n, w => (∑ d ∈ Ioc A n, gridMass A j (n-d) (front w d) / d) / (j+1:ℝ)

def rowWeight (A j : ℕ) (w : Profile) (f : R3) : ℝ :=
  if rough A f then census j f * w (degs f) else 0

def rayRow (χ : Char g) (A j n : ℕ) (w : Profile) :=
  ∑ f ∈ box n, (rowWeight A j w f:ℂ)*ray χ f

variable {w : Profile}

theorem row_prime (hf : f ∈ box n) (A j : ℕ) (w : Profile) :
    rowWeight A (j+1) w f =
    (∑ d ∈ Ioc A n, ∑ P ∈ degreePrimes d f, rowWeight A j (front w d) (f /ₘ P))/(j+1:ℝ) := by
  have hm := (box_spec.mp hf).1
  by_cases hr : rough A f
  · have hx (P : R3) (hp : P ∈ factors f) : P.natDegree ∈ Ioc A n := by
      have h := (fac_mem hm).mp hp
      exact mem_Ioc.mpr ⟨hr _ h,(natDegree_le_of_dvd h.2.2 hm.ne_zero).trans_eq (box_spec.mp hf).2⟩
    rw [rowWeight,ite_eq_left hr,census,div_mul_eq_mul_div,sum_mul,← sum_fiberwise_of_maps_to hx]
    refine congrArg (· / (j+1:ℝ)) (sum_congr rfl fun d _ => sum_congr ?_ fun P hp => ?_)
    · ext P;rw [mem_filter,fac_mem hm,layer_mem]
    obtain ⟨⟨hP,hi,hdiv⟩,hd⟩ := layer_mem.mp hp
    have he := degs_mul hP (div_monic hm hP hdiv)
    rw [mul_quot hP hdiv,degs_prime (prime_mem.mpr ⟨hP,hi,hd⟩),Multiset.singleton_add] at he
    rw [he,rowWeight,ite_eq_left (rough_dvd (dvd_of_mul_left_eq _ (mul_quot hP hdiv)) hr)]
    rfl
  rw [rowWeight,ite_eq_right hr]
  symm
  rw [sum_eq_zero,zero_div]
  refine fun d hd => sum_eq_zero fun P hp => ?_
  obtain ⟨⟨hP,hi,hdiv⟩,hx⟩ := layer_mem.mp hp
  have h : ¬rough A (f /ₘ P) := by
    intro hh
    have hh' := rough_mul.mpr ⟨rough_prime hP hi (hx.symm ▸ (mem_Ioc.mp hd).1),hh⟩
    exact hr (mul_quot hP hdiv ▸ hh')
  exact ite_eq_right h

theorem sum_primes {V : Type} [AddCommMonoid V] (hd : d ≤ n) (w : R3 → R3 → V) :
    (∑ f ∈ box n, ∑ P ∈ degreePrimes d f, w P (f /ₘ P)) =
      ∑ P ∈ primes d, ∑ Z ∈ box (n-d), w P Z := by
  have h := split_sum n d hd (fun P Z => if Irreducible P then w P Z else 0)
  simp only [← sum_filter] at h
  rw [primes,sum_filter]
  have ht (P : R3) : (if Irreducible P then ∑ Z ∈ box (n-d), w P Z else 0) =
      ∑ Z ∈ box (n-d), if Irreducible P then w P Z else 0 := by
    by_cases hi : Irreducible P <;> simp [hi]
  simp_rw [ht]
  simp only [← sum_filter]
  refine Eq.trans ?_ h
  refine sum_congr rfl fun f hf => sum_congr ?_ (fun _ _ => rfl)
  ext P
  simp only [layer_mem,mem_filter,mem_monicDivisors05 (box_spec.mp hf).1.ne_zero,Unbal.primeIn]
  tauto

theorem rayRow_succ (χ : Char g) (A j n : ℕ) (w : Profile) :
    rayRow χ A (j+1) n w =
    (∑ d ∈ Ioc A n, primeRay χ d * rayRow χ A j (n-d) (front w d)) / (j+1:ℂ) := by
  unfold rayRow
  rw [sum_congr rfl (fun f hf => congrArg (fun r : ℝ => (r:ℂ)*ray χ f) (row_prime hf A j w))]
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]
  refine congrArg (· / (j+1:ℂ)) (sum_congr rfl fun d hd => ?_)
  let W := fun P Z => (rowWeight A j (front w d) Z:ℂ)*ray χ (P*Z)
  trans ∑ f ∈ box n, ∑ P ∈ degreePrimes d f, W P (f /ₘ P)
  · refine sum_congr rfl fun f _ => sum_congr rfl fun P hp => ?_
    have h := (layer_mem.mp hp).1
    unfold W
    rw [mul_quot h.1 h.2.2]
  rw [sum_primes (mem_Ioc.mp hd).2,primeRay,sum_mul]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun Z _ => by unfold W;rw [ray_mul];ring

def capProf (j N : ℕ) (w : Profile) := ∀ U : Multiset ℕ, U.card=j → |w U| ≤ N+1
theorem capProf.front (hw : capProf (j+1) N w) (d : ℕ) : capProf j N (Paired.front w d) :=
  fun U hu => hw _ (by rw [Multiset.card_cons,hu])

theorem rayRow_zero (χ : Char g) (A n : ℕ) (w : Profile) :
    rayRow χ A 0 n w = if n=0 then (w 0:ℂ) else 0 := by
  have ha (f : R3) : (rowWeight A 0 w f:ℂ)*ray χ f = if f=1 then (w 0:ℂ) else 0 := by
    by_cases h : f=1
    · subst f
      simp [rowWeight,census,rough_one,degs,ray_one]
    simp [rowWeight,census,h]
  simp only [rayRow,ha]
  by_cases hn : n=0
  · subst n;simp [show box 0 = {1} from zero_box]
  have he : (box n).filter (· = 1) = ∅ := by
    ext f;simp only [mem_filter,notMem_empty,iff_false]
    rintro ⟨hh,rfl⟩
    exact hn ((box_spec.mp hh).2.symm.trans natDegree_one)
  rw [← sum_filter,he,sum_empty,ite_eq_right hn]

theorem abs_gridMass (hw : capProf j N w) (hn : n ≤ N) (A : ℕ) :
    |gridMass A j n w| ≤ tax N (j+1) := by
  induction j generalizing n w with
  | zero =>
    rw [gridMass,tax,zero_add,pow_one]
    split
    · exact hw 0 rfl
    rw [abs_zero];positivity
  | succ j ih =>
    rw [gridMass,abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)+1)]
    refine (div_le_self (abs_nonneg _) (by simp)).trans ?_
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (tax N (j+1)) ?_).trans ?_)
    · intro d hd
      have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := mem_Ioc.mp hd;omega)
      rw [abs_div,abs_of_pos (by linarith : (0:ℝ)<d)]
      exact (div_le_self (abs_nonneg _) h).trans (ih (hw.front d) (by omega))
    rw [nsmul_eq_mul,Nat.card_Ioc,tax,tax,pow_succ' _ (j+1)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n-A≤N+1)) (by positivity)

theorem prime_sized (hg : g.val.natDegree ≤ N) (hχ : χ ≠ 1) (hd : 0 < d) :
    ‖primeRay χ d‖ ≤ (N+1:ℝ)*root d :=
  (prime_nonpr hχ hd).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ hg) (root_nonneg _))

theorem prime_small (χ : Char g) (d : ℕ) : ‖primeRay χ d‖ ≤ (3:ℝ)^d := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun P _ => ray_norm χ P)).trans ?_)
  rw [nsmul_eq_mul,mul_one,← box_real]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem row_nonpr (hχ : χ ≠ 1) (hg : g.val.natDegree ≤ N) (hw : capProf j N w)
    (hn : n ≤ N) (A : ℕ) : ‖rayRow χ A j n w‖ ≤ tax N (2*j+1)*root n := by
  induction j generalizing n w with
  | zero =>
    rw [rayRow_zero,tax,mul_zero,zero_add,pow_one]
    split
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact (hw 0 rfl).trans (le_mul_of_one_le_right (by positivity) (root_one _))
    rw [norm_zero]
    exact mul_nonneg (by positivity) (root_nonneg _)
  | succ j ih =>
    rw [rayRow_succ,norm_div]
    have hden : (1:ℝ) ≤ ‖(j:ℂ)+1‖ := by
      rw [← Nat.cast_one (R := ℂ),← Nat.cast_add,Complex.norm_natCast];simp
    refine (div_le_self (norm_nonneg _) hden).trans ?_
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (tax N (2*j+1+1)*root n)
      ?_).trans ?_)
    · intro d hd
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hd
      rw [norm_mul]
      refine (mul_le_mul (prime_sized hg hχ (Nat.zero_lt_of_lt ha))
        (ih (hw.front d) (by omega : n-d ≤ N)) (norm_nonneg _)
        (mul_nonneg (by positivity) (root_nonneg _))).trans_eq ?_
      rw [mul_mul_mul_comm,← root_mul,Nat.add_sub_of_le hb,tax,tax,pow_succ' _ (2*j+1)]
    rw [nsmul_eq_mul,Nat.card_Ioc,← mul_assoc,tax,tax,
      show 2*(j+1)+1 = 2*j+1+1+1 by omega,pow_succ' _ (2*j+1+1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : n-A≤N+1)) (by positivity)) (root_nonneg _)

def nominal (A j n : ℕ) (w : Profile) : ℂ := 3^n*(gridMass A j n w : ℂ)

theorem nominal_norm (hw : capProf j N w) (hn : n ≤ N) (A : ℕ) :
    ‖nominal A j n w‖ ≤ 3^n * tax N (j+1) := by
  rw [nominal,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_gridMass hw hn A) (by positivity)

theorem nominal_succ (A j n : ℕ) (w : Profile) :
    nominal A (j+1) n w =
    (∑ d ∈ Ioc A n, (3:ℂ)^d/d * nominal A j (n-d) (front w d))/(j+1:ℂ) := by
  rw [nominal,gridMass]
  push_cast
  rw [← mul_div_assoc,mul_sum]
  refine congrArg (· / (j+1:ℂ)) (sum_congr rfl fun d hd => ?_)
  have he : (3:ℂ)^d*3^(n-d)=3^n := by rw [← pow_add,Nat.add_sub_of_le (mem_Ioc.mp hd).2]
  rw [nominal,← he]
  ring

theorem root_scaled (hd : 2*p ≤ d) : (3:ℝ)^p*root d ≤ 3^d := by
  have hu := root_le hd
  rw [two_mul,root_mul,← sq,root_sq] at hu
  exact (mul_le_mul_of_nonneg_right hu (root_nonneg d)).trans_eq ((sq _).symm.trans (root_sq d))

theorem prime_scaled (hg : g.val.natDegree ≤ N) (hd : 0 < d) (hp : 2*p ≤ d) :
    (3:ℝ)^p * ‖primeRay (1:Char g) d - (3:ℂ)^d/d‖ ≤ (N+1:ℝ)*3^d := by
  refine (mul_le_mul_of_nonneg_left (prime_pr g hd) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hg) (root_scaled hp)
    (mul_nonneg (by positivity) (root_nonneg d)) (by positivity)

theorem row_term {z : ℂ} (hw : capProf j N w) (hd : d ≤ n) (hd₀ : 0 < d) (hp : 2*p ≤ d)
    (hg : g.val.natDegree ≤ N) (hn : n ≤ N) (hN : 1 ≤ N)
    (hz : (3:ℝ)^p * ‖z - nominal A j (n-d) w‖ ≤ 3^(n-d)*tax N (3*j+1)) :
    (3:ℝ)^p * ‖primeRay (1:Char g) d * z - ((3:ℂ)^d/d) * nominal A j (n-d) w‖ ≤
      3^n * tax N (3*j+1+2) := by
  let x := primeRay (1:Char g) d
  let y := (3:ℂ)^d/d
  let b := nominal A j (n-d) w
  have he : (3:ℝ)^d*3^(n-d) = 3^n := by rw [← pow_add,Nat.add_sub_of_le hd]
  have h₁ : (3:ℝ)^p * ‖x*(z-b)‖ ≤ 3^n * tax N (3*j+1+1) := by
    rw [norm_mul,mul_left_comm]
    refine (mul_le_mul (prime_small _ _) hz (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc,he]
    exact mul_le_mul_of_nonneg_left (tax_mono _ (by omega)) (by positivity)
  have h₂ : (3:ℝ)^p * ‖(x-y)*b‖ ≤ 3^n * tax N (3*j+1+1) := by
    rw [norm_mul,← mul_assoc]
    refine (mul_le_mul (prime_scaled hg hd₀ hp) (nominal_norm hw (by omega : n-d ≤ N) A)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_comm ((N:ℝ)+1),mul_mul_mul_comm,he,mul_comm ((N:ℝ)+1),← tax_succ]
    exact mul_le_mul_of_nonneg_left (tax_mono _ (by omega)) (by positivity)
  change 3^p * ‖x*z-y*b‖ ≤ _
  rw [show x*z-y*b = x*(z-b)+(x-y)*b by ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_two,tax_succ _ (3*j+1+1),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (tax_big hN) (mul_nonneg (by positivity) (tax_pos _ _).le)

theorem row_pr (hg : g.val.natDegree ≤ N) (hw : capProf j N w) (hn : n ≤ N)
    (hN : 1 ≤ N) (hp : 2*p ≤ A) :
    (3:ℝ)^p * ‖rayRow (1:Char g) A j n w - nominal A j n w‖ ≤ 3^n*tax N (3*j+1) := by
  induction j generalizing n w with
  | zero =>
    have he : rayRow (1:Char g) A 0 n w = nominal A 0 n w := by
      rw [rayRow_zero,nominal,gridMass];by_cases h : n=0 <;> simp [h]
    rw [he,sub_self,norm_zero,mul_zero];exact mul_nonneg (by positivity) (tax_pos _ _).le
  | succ j ih =>
    have he (u v t : ℂ) : u/t-v/t=(u-v)/t := by ring
    rw [rayRow_succ,nominal_succ,he,← sum_sub_distrib,norm_div]
    have hden : (1:ℝ) ≤ ‖(j:ℂ)+1‖ := by
      rw [← Nat.cast_one (R := ℂ),← Nat.cast_add,Complex.norm_natCast];simp
    refine (mul_le_mul_of_nonneg_left ((div_le_self (norm_nonneg _) hden).trans (norm_sum_le _ _))
      (by positivity)).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ (3^n * tax N (3*j+1+2)) ?_).trans ?_
    · intro d hd
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hd
      exact row_term (hw.front d) hb (by omega) (by omega) hg hn hN (ih (hw.front d) (by omega))
    rw [nsmul_eq_mul,Nat.card_Ioc,mul_comm,show 3*(j+1)+1 = 3*j+1+2+1 by omega,tax_succ _ (3*j+1+2),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n-A ≤ N+1))
      (mul_nonneg (by positivity) (tax_pos _ _).le)

def gmass (S : Batch) := ∏ P ∈ S, density P

theorem combined_dvd (ht : T ⊆ S) : combined T ∣ combined S :=
  prod_dvd_prod_of_subset _ _ id ht

theorem p_sub (hs : PList S) (ht : T ⊆ S) : PList T := fun _ hp => hs _ (ht hp)

theorem card_tau (hs : PList S) : (2:ℝ)^S.card ≤ tau (combined S) := by
  have hu : S.powerset.card ≤ (divs (combined S)).card := by
    refine card_le_card_of_injOn combined ?_ (primeSetPoly_injOn S hs)
    exact fun _ ht => (divs_mem (combined_monic hs)).mpr
      ⟨combined_monic (p_sub hs (mem_powerset.mp ht)),combined_dvd (mem_powerset.mp ht)⟩
  rw [card_powerset] at hu
  unfold tau;exact_mod_cast hu

theorem density_bound {P : R3} (hm : P.Monic) (hi : Irreducible P) :
    0 < density P ∧ density P*3^P.natDegree ≤ 2 := by
  have hq : 3 ≤ (3:ℝ)^P.natDegree := by
    simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (3:ℝ)) (hm.natDegree_pos_of_not_isUnit hi.not_isUnit)
  rw [density,div_mul_eq_mul_div]
  constructor
  · exact div_pos one_pos (by linarith)
  rw [div_le_iff₀ (by linarith)];linarith

theorem gmass_pos (hs : PList S) : 0 < gmass S :=
  prod_pos fun P hp => (density_bound (hs P hp).1 (hs P hp).2).1

theorem gmass_tau (hs : PList S) : gmass S * 3^(size S) ≤ tau (combined S) := by
  refine le_trans ?_ (card_tau hs)
  rw [gmass,size,primeSetDegree,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  rw [← prod_const]
  refine prod_le_prod₀ (fun P hp => mul_nonneg (density_bound (hs P hp).1 (hs P hp).2).1.le (by positivity)) ?_
  exact fun P hp => (density_bound (hs P hp).1 (hs P hp).2).2

def progression (D a : R3) (n : ℕ) (U : R3 → ℝ) :=
  ∑ f ∈ box n, if D ∣ f-a then U f else 0

theorem project_row (ha : IsCoprime a g.val) (n A j : ℕ) (w : Profile) :
    (volume g:ℂ) * (progression g.val a n (rowWeight A j w):ℂ) =
      ∑ χ ∈ chars g, conj (ray χ a)*rayRow χ A j n w := by
  rw [progression,Complex.ofReal_sum,mul_sum]
  simp only [rayRow,mul_sum]
  rw [sum_comm (s := chars g)]
  refine sum_congr rfl fun f _ => ?_
  trans (rowWeight A j w f:ℂ)*∑ χ ∈ chars g, conj (ray χ a)*ray χ f
  · rw [orth ha]
    split <;> simp [mul_comm]
  rw [mul_sum]
  exact sum_congr rfl fun χ _ => by ring

def rayOthers (g : Modulus) (a : R3) (n A j : ℕ) (w : Profile) :=
  ∑ χ ∈ (chars g).erase 1, conj (ray χ a)*rayRow χ A j n w

theorem others_le (hg : g.val.natDegree ≤ n) (hw : capProf j n w) (a : R3) (A : ℕ) :
    ‖rayOthers g a n A j w‖ ≤ volume g * (tax n (2*j+1) * root n) := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (tax n (2*j+1)*root n) ?_).trans ?_)
  · intro χ hχ
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ray_norm _ _)).trans
      (row_nonpr (mem_erase.mp hχ).1 hg hw le_rfl A)
  rw [nsmul_eq_mul,← chars_card]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
    (mul_nonneg (tax_pos _ _).le (root_nonneg _))

theorem row_diff (ha : IsCoprime a g.val) (hg : g.val.natDegree ≤ n) (hw : capProf j n w)
    (A : ℕ) :
    |progression g.val a n (rowWeight A j w) - (1/volume g)*(3^n * gridMass A j n w)| ≤
      tax n (2*j+1) * root n + (1/volume g)*‖rayRow (1:Char g) A j n w - nominal A j n w‖ := by
  have h₀ := volume_pos g
  apply le_of_mul_le_mul_left _ h₀
  rw [mul_add,← mul_assoc (volume g) (1/_),mul_one_div_cancel h₀.ne',one_mul,
    ← abs_of_pos h₀,← abs_mul,abs_of_pos h₀,mul_sub,← mul_assoc (volume g),mul_one_div_cancel h₀.ne',one_mul,
    ← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rw [project_row ha,← add_sum_erase _ _ (mem_chars (1:Char g))]
  simp only [ray_principal,ite_eq_left ha,map_one,one_mul]
  rw [add_comm,add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add (others_le hg hw a A) le_rfl)

theorem RayBound.row (T : RayBound n p) (hn : 1 ≤ n)
    (ht : tax n (3*j+L+2) ≤ 3^p) (hw : capProf j n w) (hp : 4*p ≤ A)
    (hs : PList S) (hd : 2*size S+2*p ≤ n) (ha : IsCoprime a (combined S)) :
    |progression (combined S) a n (rowWeight A j w) - gmass S*(3^n * gridMass A j n w)| *
      3^(size S) * tax n L ≤ 3^n := by
  let g : Modulus := ⟨combined S,combined_monic hs⟩
  have hg : g.val.natDegree ≤ n := (degree_combined hs).le.trans (by omega)
  have hgm : 1/volume g = gmass S := volume_formula hs
  have hb := row_diff (g := g) ha hg hw A
  rw [hgm] at hb
  let Y := ‖rayRow (1:Char g) A j n w - nominal A j n w‖
  have h₁ : tax n (2*j+1)*root n * 3^(size S) * tax n (L+1) ≤ 3^n := by
    rw [show tax n (2*j+1)*root n*3^(size S)*tax n (L+1) =
      tax n (2*j+1+(L+1)) * 3^(size S)*root n by rw [tax_add _ (2*j+1) (L+1)];ring]
    refine le_trans ?_ (root_scaled (show 2*(p+size S) ≤ n by omega))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((tax_mono n (by omega : 2*j+1+(L+1) ≤ 3*j+L+2)).trans ht) (by positivity)) (root_nonneg _)
  have h₂ : gmass S*Y*3^(size S)*tax n (L+1) ≤ 3^n := by
    apply le_of_mul_le_mul_left _ (tax_pos n (3*j+1))
    rw [show tax n (3*j+1)*(gmass S*Y*3^(size S)*tax n (L+1)) =
        ((gmass S*3^(size S))*tax n (3*j+L+2))*Y by
      rw [show 3*j+L+2=3*j+1+(L+1) by omega,tax_add _ (3*j+1) (L+1)];ring,mul_comm _ ((3:ℝ)^n)]
    refine le_trans ?_ (row_pr (p := 2*p) hg hw le_rfl hn (by omega : 2*(2*p) ≤ A))
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((gmass_tau hs).trans
      (T.div _ (combined_monic hs) hg)) ht (tax_pos _ _).le (by positivity)) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
      (tax_pos _ _).le).trans ?_
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 2)
  rw [mul_assoc _ (tax n L),add_mul,add_mul,mul_two ((3:ℝ)^n)]
  have hx : tax n L * 2 ≤ tax n (L+1) := by
    rw [tax_succ];exact mul_le_mul_of_nonneg_left (tax_big hn) (tax_pos _ _).le
  exact add_le_add ((mul_le_mul_of_nonneg_left hx (mul_nonneg
    (mul_nonneg (tax_pos _ _).le (root_nonneg _)) (by positivity))).trans h₁)
    ((mul_le_mul_of_nonneg_left hx (mul_nonneg
      (mul_nonneg (gmass_pos hs).le (norm_nonneg _)) (by positivity))).trans h₂)

def mean (n : ℕ) (u : R3 → ℝ) := (∑ f ∈ box n, u f)/(3:ℝ)^n

def joint (n : ℕ) (lam : Field3) (h : R3) (u v : R3 → ℝ) :=
  mean n (fun f => u f * v (shift lam h f))

def tests (S : Batch) (f : R3) : ℝ := if combined S ∣ f then 1 else 0

def Distribution (n b L : ℕ) (lam : Field3) (h : R3) (U : R3 → ℝ) (Z : ℝ) :=
  ∀ S : Batch, PList S → size S ≤ b → IsCoprime (combined S) h →
    |joint n lam h U (tests S) - Z * gmass S| * 3^(size S) * tax n L ≤ 1

theorem shift_fwd (hl : lam=1 ∨ lam= -1) (f D h : R3) :
    D ∣ shift lam h f ↔ D ∣ f-opposite lam h := by
  have he : opposite lam (opposite lam h) = h := by
    rw [opposite,opposite,mul_neg,neg_neg,sign_mul hl]
  simpa only [he] using shift_back hl f D (opposite lam h)

variable {b₁ : ℕ}

theorem RayBound.distribution (T : RayBound n p) (hn : 1 ≤ n)
    (ht : tax n (3*j+L+2) ≤ 3^p) (hw : capProf j n w) (hp : 4*p ≤ A)
    (hd : 2*b₁+2*p ≤ n) (hl : lam=1 ∨ lam= -1) (h : R3) :
    Distribution n b₁ L lam h (rowWeight A j w) (gridMass A j n w) := by
  intro S hs hb hc
  have hh : IsCoprime (opposite lam h) (combined S) :=
    ((isCoprime_mul_unit_left_right (sign_unit hl) _ _).mpr hc).neg_right.symm
  have he : joint n lam h (rowWeight A j w) (tests S) =
      progression (combined S) (opposite lam h) n (rowWeight A j w) / 3^n := by
    simp only [joint,mean,tests,progression,shift_fwd hl,mul_ite,mul_one,mul_zero]
  have h₃ : 0 < (3:ℝ)^n := by positivity
  rw [he,div_sub' h₃.ne',abs_div,abs_of_pos h₃,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ h₃,one_mul,show 3^n * (gridMass A j n w * gmass S) = gmass S*(3^n*gridMass A j n w) by ring]
  exact T.row hn ht hw hp hs (by omega) hh
