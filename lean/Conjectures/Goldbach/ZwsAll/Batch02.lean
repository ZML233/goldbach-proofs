import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.ZwsAll.Batch01

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Characters.GlobalCharacterSpacing -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset
open scoped Classical ComplexConjugate

variable {s : Finset ℕ} {a b f D : ℕ}

def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, 1 / (p : ℝ)

def spacing (s : Finset ℕ) (D : ℕ) : ℝ :=
  2 * ∑ p ∈ s, (Real.sqrt ((D : ℝ) / p) - 1)

def collision (f a b : ℕ) : ℝ :=
  if (a : ZMod f) = b then (1 / Real.sqrt a) * (1 / Real.sqrt b) else 0

private theorem odd_distance (hf : Odd f) (ha : Odd a) (hb : Odd b)
    (hab : a < b) (he : (a : ZMod f) = b) : a + 2*f ≤ b := by
  have h₂ : a ≡ b [MOD 2] := (Nat.odd_iff.mp ha).trans (Nat.odd_iff.mp hb).symm
  have hdiv := (Nat.coprime_two_left.mpr hf).mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' hab.le).mp h₂)
    ((Nat.modEq_iff_dvd' hab.le).mp ((ZMod.natCast_eq_natCast_iff a b f).mp he))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hdiv
  omega

private theorem sqrt_step (h : a + 2*f ≤ b) (hf : 0 < f) :
    (f : ℝ) * (1 / Real.sqrt b) ≤ Real.sqrt b - Real.sqrt a := by
  have hb : 0 < b := by omega
  have hb' : 0 < Real.sqrt b := by positivity
  have h' : (a : ℝ) + 2*f ≤ b := by exact_mod_cast h
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hb']
  nlinarith [Real.sq_sqrt (show 0 ≤ (a:ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (b:ℝ) by positivity),
    sq_nonneg (Real.sqrt b - Real.sqrt a)]

theorem sqrt_progression (hf : Odd f) (ha : Odd a) (had : a ≤ D)
    (hs : ∀ b ∈ s, Odd b ∧ a < b ∧ b ≤ D ∧ (a : ZMod f) = b) :
    (f : ℝ) * (∑ b ∈ s, 1 / Real.sqrt b) ≤ Real.sqrt D - Real.sqrt a := by
  induction s using Finset.induction_on_max generalizing D with
  | empty =>
    simp only [sum_empty, mul_zero]
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast had))
  | insert b s hlt ih =>
    obtain ⟨hb, hab, hbd, he⟩ := hs b (mem_insert_self _ _)
    have h := odd_distance hf ha hb hab he
    have h₁ := ih (D := b - 2*f) (by omega) (by
      intro c hc
      obtain ⟨hc', hac, _, he'⟩ := hs c (mem_insert_of_mem hc)
      have := odd_distance hf hc' hb (hlt c hc) (he'.symm.trans he)
      exact ⟨hc', hac, by omega, he'⟩)
    have h₂ := sqrt_step (a := b-2*f) (b := b) (f := f) (by omega)
      (by obtain ⟨k,hk⟩ := hf; omega)
    rw [sum_insert (show b ∉ s from fun h => (hlt b h).false),mul_add]
    linarith [Real.sqrt_le_sqrt (show (b:ℝ) ≤ D by exact_mod_cast hbd)]

private def above (f a b : ℕ) : ℝ :=
  if a < b ∧ (a : ZMod f) = b then (1 / Real.sqrt a) * (1 / Real.sqrt b) else 0

private theorem above_bound (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    (ha : a ∈ s) :
    (∑ b ∈ s, above f a b) ≤ (Real.sqrt ((D:ℝ) / a) - 1) / f := by
  have hf' : 0 < f := by obtain ⟨k,hk⟩ := hf; omega
  have ha' : 0 < a := by obtain ⟨k,hk⟩ := hs a ha; omega
  have hra : 0 < Real.sqrt a := by positivity
  have h := sqrt_progression (s := s.filter (fun b => a < b ∧ (a : ZMod f) = b))
    hf (hs a ha) (hd a ha) (by
      intro b hb
      obtain ⟨hb',hab,he⟩ := mem_filter.mp hb
      exact ⟨hs _ hb',hab,hd _ hb',he⟩)
  unfold above
  rw [← sum_filter, ← mul_sum, Real.sqrt_div (by positivity)]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < f)).mpr
  rw [mul_assoc, one_div, inv_mul_eq_div, show Real.sqrt D / Real.sqrt a - 1 = (Real.sqrt D - Real.sqrt a) / Real.sqrt a by rw [sub_div, div_self hra.ne']]
  exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact h) hra.le

theorem collision_bound (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D) :
    (∑ a ∈ s, ∑ b ∈ s, collision f a b) ≤ mass s + spacing s D / f := by
  have he (a b : ℕ) : collision f a b =
      (if a = b then 1 / (a:ℝ) else 0) + above f a b + above f b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp [collision, above, h, h.ne, not_lt.mpr h.le]
    · subst b
      simp [collision, above]
      rw [← sq, inv_pow, Real.sq_sqrt (by positivity)]
    · simp [collision, above, h, h.ne', not_lt.mpr h.le, eq_comm, mul_comm]
  have h₀ : (∑ a ∈ s, ∑ b ∈ s, above f a b) ≤
      ∑ a ∈ s, (Real.sqrt ((D:ℝ)/a)-1)/f :=
    sum_le_sum fun _ ha => above_bound hf hs hd ha
  rw [← sum_div] at h₀
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun a b => above f b a)]
  have hdiag : (∑ a ∈ s, ∑ b ∈ s, if a=b then 1 / (a : ℝ) else 0) = mass s := by
    apply sum_congr rfl
    intro a ha
    simp [ha]
  rw [hdiag, spacing, mul_div_assoc]
  linarith

end SpectralChen.Intervals.Fourier
end
end

/- SpectralChen.Characters.GlobalCharacterMoment -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

variable {s : Finset ℕ} {f D : ℕ} [NeZero f]

def twist (s : Finset ℕ) (w : ℕ → ℂ) (χ : DirichletCharacter ℂ f) :=
  ∑ a ∈ s, w a * χ a

def matchUnit (f a b : ℕ) : Prop :=
  IsUnit (a : ZMod f) ∧ (a : ZMod f) = b

theorem delta (a b : ℕ) :
    (∑ χ : DirichletCharacter ℂ f, conj (χ a) * χ b) =
      if matchUnit f a b then (f.totient : ℂ) else 0 := by
  by_cases ha : IsUnit (a : ZMod f)
  · have hinv : Ring.inverse (a : ZMod f) = (a : ZMod f)⁻¹ := by
      generalize (a : ZMod f) = x at *
      obtain ⟨u, rfl⟩ := ha
      rw [Ring.inverse_unit, ZMod.inv_coe_unit]
    have conj_eq (χ : DirichletCharacter ℂ f) :
        conj (χ a) = χ⁻¹ a := MulChar.star_apply' χ a
    simp_rw [conj_eq, MulChar.inv_apply, hinv, matchUnit, and_iff_right ha]
    exact sum_char_inv_mul_char_eq ℂ ha _
  · simp [matchUnit, ha, fun (χ : DirichletCharacter ℂ f) => MulChar.map_nonunit χ ha]

theorem raw_pairs (s : Finset ℕ) (w : ℕ → ℂ) :
    ((∑ χ : DirichletCharacter ℂ f, ‖twist s w χ‖ ^ 2 : ℝ) : ℂ) =
      (f.totient : ℂ) * ∑ a ∈ s, ∑ b ∈ s,
        if matchUnit f a b then conj (w a) * w b else 0 := by
  have hex (χ : DirichletCharacter ℂ f) :
      ((‖twist s w χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, (conj (χ a) * χ b) * (conj (w a) * w b) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, twist, map_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_mul]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hex]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul, delta]
  split <;> simp

theorem second_moment (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p) :
    (∑ χ : DirichletCharacter ℂ f, ‖twist s w χ‖ ^ 2) ≤
      (f.totient : ℝ) * (mass s + spacing s D / f) := by
  have h := congrArg (fun z : ℂ => ‖z‖) (raw_pairs (f := f) s w)
  rw [Complex.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _), norm_mul,
    Complex.norm_natCast] at h
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (collision_bound hf hs hd)
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun a ha => ?_
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun b hb => ?_
  split
  · next hab =>
      rw [norm_mul, Complex.norm_conj, collision, ite_eq_left hab.2]
      exact mul_le_mul (hw a ha) (hw b hb) (norm_nonneg _) (by positivity)
  · rw [norm_zero, collision]
    split <;> positivity

theorem second_moment_mean (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p) :
    (∑ χ : DirichletCharacter ℂ f, ‖twist s w χ‖ ^ 2) / (f.totient : ℝ) ≤
      mass s + spacing s D / f := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  rw [div_le_iff₀ ht,mul_comm]
  exact second_moment hf hs hd hw

theorem subset_bound (hf : Odd f) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p)
    (C : Finset (DirichletCharacter ℂ f)) :
    (∑ χ ∈ C, ‖twist s w χ‖) ≤
      Real.sqrt ((C.card : ℝ) * (f.totient : ℝ)) *
        Real.sqrt (mass s + spacing s D / f) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) (fun χ => ‖twist s w χ‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ C)
    (fun _ _ _ => sq_nonneg _)).trans (second_moment hf hs hd hw)

theorem weighted_subset_bound (hf : Odd f) (hs : ∀ p ∈ s, Odd p)
    (hd : ∀ p ∈ s, p ≤ D) {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p)
    (C : Finset (DirichletCharacter ℂ f)) (A R : DirichletCharacter ℂ f → ℂ)
    {u v : ℝ} (hu : 0 ≤ u) (hA : ∀ χ ∈ C, ‖A χ‖ ≤ u) (hR : ∀ χ ∈ C, ‖R χ‖ ≤ v) :
    ‖∑ χ ∈ C, A χ * R χ ^ 2 * twist s w χ‖ ≤
      u * v ^ 2 * (Real.sqrt ((C.card : ℝ) * (f.totient : ℝ)) *
        Real.sqrt (mass s + spacing s D / f)) := by
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (subset_bound hf hs hd hw C) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun χ hχ => ?_
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hA χ hχ) (pow_le_pow_left₀ (norm_nonneg _) (hR χ hχ) 2)
      (sq_nonneg _) hu) (norm_nonneg _)

end SpectralChen.Intervals.Fourier
end
end

/- SpectralChen.Characters.GlobalCharacterConductor -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

variable {n d : ℕ}

def primitives (n : ℕ) : Finset (DirichletCharacter ℂ n) := univ.filter IsPrimitive

def packet (n d : ℕ) : Finset (DirichletCharacter ℂ n) := univ.filter (fun χ => χ.conductor = d)

theorem packet_sum [NeZero n] {M : Type*} [AddCommMonoid M] (hd : d ∣ n)
    (F : DirichletCharacter ℂ n → M) :
    (∑ χ ∈ packet n d, F χ) =
      ∑ ξ ∈ primitives d, F (changeLevel hd ξ) := by
  symm
  apply sum_bij (fun ξ _ => changeLevel hd ξ)
  · intro ξ hξ
    have hp : ξ.IsPrimitive := (mem_filter.mp hξ).2
    exact mem_filter.mpr ⟨mem_univ _,(conductor_changeLevel ..).trans hp⟩
  · exact fun _ _ _ _ he => changeLevel_injective hd he
  · intro χ hχ
    have he := (mem_filter.mp hχ).2
    subst d
    exact ⟨χ.primitiveCharacter,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩,
      χ.changeLevel_primitiveCharacter⟩
  · exact fun _ _ => rfl

theorem packet_decomposition [NeZero n] {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ n → M) :
    (∑ χ, F χ) = ∑ d ∈ n.divisors, ∑ χ ∈ packet n d, F χ := by
  unfold packet
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  have he : χ.conductor ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  simp [he]

theorem primitives_sum [NeZero n] :
    ∑ d ∈ n.divisors, (primitives d).card = n.totient := by
  have h := packet_decomposition (n := n) (fun _ => (1 : ℕ))
  rw [sum_const, card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity] at h
  rw [h]
  refine sum_congr rfl fun d hd => ?_
  rw [packet_sum (Nat.dvd_of_mem_divisors hd)]
  simp

theorem squarefree_product (h : Squarefree n) {R : Type*} [CommSemiring R] (g : ℕ → R) :
    (∏ p ∈ n.primeFactors, (1 + g p)) =
      ∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, g p := by
  rw [prod_one_add]
  have hs (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  refine sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ hs ?_ ?_
  · intro s ht
    have hd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp ht)
    exact Nat.mem_divisors.mpr ⟨hd.trans n.prod_primeFactors_dvd,h.ne_zero⟩
  · exact fun _ hd => mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h.ne_zero)
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree
      (h.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro s ht
    rw [hs s ht]

theorem squarefree_totient (h : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree h,
    Nat.div_self (Nat.pos_of_ne_zero h.ne_zero), one_mul]

theorem primitives_card (h : Squarefree n) :
    (primitives n).card = ∏ p ∈ n.primeFactors, (p-2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have : NeZero n := ⟨h.ne_zero⟩
    have h₀ : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,h.ne_zero⟩
    have he : (∑ d ∈ n.divisors, (primitives d).card) =
        ∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, (p-2) := by
      rw [primitives_sum, squarefree_totient h, ← squarefree_product h (fun p => p-2)]
      refine prod_congr rfl fun p hp => ?_
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    have hm : (∑ d ∈ n.divisors.erase n, (primitives d).card) =
        ∑ d ∈ n.divisors.erase n, ∏ p ∈ d.primeFactors, (p-2) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hne,hdiv⟩ := mem_erase.mp hd
      have hd' := Nat.dvd_of_mem_divisors hdiv
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos n) hd') hne)
        (h.squarefree_of_dvd hd')
    rw [← add_sum_erase _ _ h₀, ← add_sum_erase _ (fun d => ∏ p ∈ d.primeFactors, (p-2)) h₀,
      hm] at he
    exact Nat.add_right_cancel he

def survival (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 - 1 / ((p : ℝ) - 1))

theorem primitives_density (h : Squarefree n) :
    ((primitives n).card : ℝ) = (n.totient : ℝ) * survival n := by
  rw [primitives_card h, squarefree_totient h, Nat.cast_prod, Nat.cast_prod, survival,
    ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h₂ := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast h₂
  rw [Nat.cast_sub h₂, Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  have h₀ : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem survival_nonneg (h : Squarefree n) : 0 ≤ survival n := by
  have hφ : 0 < (n.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h.ne_zero)
  apply nonneg_of_mul_nonneg_right _ hφ
  rw [← primitives_density h]
  positivity

theorem primitive_bound [NeZero n] (hn : Odd n) (hsq : Squarefree n)
    {s : Finset ℕ} {D : ℕ} (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D)
    {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p)
    (N : ℕ) (c : ℂ) (R : DirichletCharacter ℂ n → ℂ)
    {v : ℝ} (hR : ∀ χ ∈ primitives n, ‖R χ‖ ≤ v) :
    ‖c * ∑ χ ∈ primitives n, conj (χ N) * R χ ^ 2 * twist s w χ‖ ≤
      (n.totient : ℝ) * ‖c‖ * Real.sqrt (survival n) *
        Real.sqrt (mass s + spacing s D / n) * v ^ 2 := by
  have h := weighted_subset_bound hn hs hd hw (primitives n)
    (fun χ => conj (χ N)) R (show (0:ℝ) ≤ 1 by norm_num)
    (fun χ _ => by rw [Complex.norm_conj]; exact χ.norm_le_one _) hR
  rw [primitives_density hsq, mul_right_comm (n.totient : ℝ), ← sq,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at h
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg c)).trans_eq ?_
  ring

end SpectralChen.Intervals.Fourier
end
end

/- SpectralChen.Characters.GlobalCharacterPlancherel -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

variable {f D : ℕ} [NeZero f]

def residueSignal (s : Finset ℕ) (w : ℕ → ℂ) (c : ZMod f) : ℂ :=
  ∑ a ∈ s, if (a : ZMod f) = c ∧ IsUnit (a : ZMod f) then w a else 0

theorem residue_gram (s : Finset ℕ) (w : ℕ → ℂ) :
    ((∑ c : ZMod f, ‖residueSignal s w c‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, if matchUnit f a b then conj (w a) * w b else 0 := by
  have expand (c : ZMod f) :
      ((‖residueSignal s w c‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s,
        if (a : ZMod f) = c ∧ matchUnit f a b then conj (w a) * w b else 0 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
      residueSignal, map_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases ha : (a : ZMod f) = c
    · subst c
      by_cases hb : (b : ZMod f) = a
      · by_cases hu : IsUnit (a : ZMod f) <;> simp [hb, hu, matchUnit]
      · simp [hb, Ne.symm hb, matchUnit]
    · simp [ha]
  rw [Complex.ofReal_sum]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : matchUnit f a b <;> simp [h]

theorem residue_parseval (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ f, ‖twist s w χ‖ ^ 2) =
      (f.totient : ℝ) * ∑ c : ZMod f, ‖residueSignal s w c‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [raw_pairs, Complex.ofReal_mul, Complex.ofReal_natCast, residue_gram]

def centeredEnergy (s : Finset ℕ) (w : ℕ → ℂ) (f : ℕ) [NeZero f] : ℝ :=
  (∑ c : ZMod f, ‖residueSignal s w c‖ ^ 2) -
    ‖twist s w (1 : DirichletCharacter ℂ f)‖ ^ 2 / (f.totient : ℝ)

theorem nonprincipal_parseval (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ f), ‖twist s w χ‖ ^ 2) =
      (f.totient : ℝ) * centeredEnergy s w f := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  rw [centeredEnergy, mul_sub, mul_div_cancel₀ _ ht.ne', ← residue_parseval,
    ← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ f)), add_sub_cancel_right]

theorem centeredEnergy_le {s : Finset ℕ} (hf : Odd f) (hs : ∀ p ∈ s, Odd p)
    (hd : ∀ p ∈ s, p ≤ D) {w : ℕ → ℂ} (hw : ∀ p ∈ s, ‖w p‖ ≤ 1 / Real.sqrt p) :
    centeredEnergy s w f ≤ mass s + spacing s D / f := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  have h := second_moment hf hs hd hw
  rw [residue_parseval] at h
  exact (sub_le_self _ (by positivity)).trans (le_of_mul_le_mul_left h ht)

theorem centeredEnergy_nonneg (s : Finset ℕ) (w : ℕ → ℂ) :
    0 ≤ centeredEnergy s w f := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  apply nonneg_of_mul_nonneg_right _ ht
  rw [← nonprincipal_parseval]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem nonprincipal_mean (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ f), ‖twist s w χ‖) ≤
      (f.totient : ℝ) * Real.sqrt ((1 - 1 / (f.totient : ℝ)) * centeredEnergy s w f) := by
  have ht : 0 < (f.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos f)
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase (1 : DirichletCharacter ℂ f))
    (fun _ => (1 : ℝ)) (fun χ => ‖twist s w χ‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, nonprincipal_parseval,
    card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity] at h
  rw [Nat.cast_sub (Nat.totient_pos.mpr (NeZero.pos f)), Nat.cast_one] at h
  rw [← div_le_iff₀' ht]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by field_simp)

end SpectralChen.Intervals.Fourier
end
end

/- SpectralChen.Characters.GlobalCharacterSigned -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset
open scoped Classical

namespace Signed

variable {F Q T : Finset ℕ} {k : ℕ}

def truncated (g : ℕ → ℂ) (R : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ S ∈ R.powerset with S.card ≤ k, ∏ p ∈ S, g p

def constrained (g : ℕ → ℂ) (Q T : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ S ∈ Q.powerset with (S ∩ T).card ≤ k, ∏ p ∈ S, g p

theorem split (g : ℕ → ℂ) (Q T : Finset ℕ) (k : ℕ) :
    constrained g Q T k =
      (∏ p ∈ Q \ T, (1+g p)) * truncated g (Q ∩ T) k := by
  rw [constrained,prod_one_add,truncated,sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun S _ => (S \ T, S ∩ T)) (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h,hc⟩ := mem_filter.mp hS
    have hh := mem_powerset.mp h
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hh (Subset.refl _)),
      mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_inter hh (Subset.refl _)),hc⟩⟩
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    have he : (A ∪ B) ∩ T = B := by
      ext p
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.elim (fun h₁ => ((mem_sdiff.mp (ha' h₁)).2 h.2).elim) id,
        fun h₁ => ⟨Or.inr h₁,(mem_inter.mp (hb' h₁)).2⟩⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      (ha'.trans sdiff_subset) (hb'.trans inter_subset_left)),?_⟩
    exact he.symm ▸ hc
  · exact fun _ _ => sdiff_union_inter _ _
  · rintro ⟨A,B⟩ h
    have ha := mem_powerset.mp (mem_product.mp h).1
    have hb := mem_powerset.mp (mem_filter.mp (mem_product.mp h).2).1
    apply Prod.ext
    · ext p
      change p ∈ (A ∪ B) \ T ↔ p ∈ A
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.elim id (fun h₁ => (h.2 (mem_inter.mp (hb h₁)).2).elim),
        fun h₁ => ⟨Or.inl h₁,(mem_sdiff.mp (ha h₁)).2⟩⟩
    · ext p
      change p ∈ (A ∪ B) ∩ T ↔ p ∈ B
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.1.elim (fun h₁ => ((mem_sdiff.mp (ha h₁)).2 h.2).elim) id,
        fun h₁ => ⟨Or.inr h₁,(mem_inter.mp (hb h₁)).2⟩⟩
  · intro S _
    simpa only [sdiff_union_inter] using
      (prod_union (disjoint_sdiff_inter S T) (f := g))

def forced (g : ℕ → ℂ) (Q T F : Finset ℕ) (k : ℕ) : ℂ :=
  ∑ S ∈ Q.powerset with F ⊆ S ∧ (S ∩ T).card ≤ k, ∏ p ∈ S, g p

theorem extract (g : ℕ → ℂ) (h : F ⊆ Q) (hk : (F ∩ T).card ≤ k) :
    forced g Q T F k = (∏ p ∈ F, g p) *
      constrained g (Q \ F) T (k - (F ∩ T).card) := by
  rw [forced,constrained,mul_sum]
  have hc (A : Finset ℕ) (ha : Disjoint F A) :
      ((F ∪ A) ∩ T).card = (F ∩ T).card + (A ∩ T).card := by
    have he : (F ∪ A) ∩ T = F ∩ T ∪ A ∩ T := by
      ext p
      simp only [mem_inter,mem_union]
      tauto
    rw [he,card_union_of_disjoint (ha.mono inter_subset_left inter_subset_left)]
  symm
  refine sum_bij' (fun A _ => F ∪ A) (fun S _ => S \ F) ?_ ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨ha,hk'⟩ := mem_filter.mp ha
    have hd := mem_powerset.mp ha
    have hj : Disjoint F A := disjoint_left.mpr fun _ hp ha => (mem_sdiff.mp (hd ha)).2 hp
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h (hd.trans sdiff_subset)),
      subset_union_left, by rw [hc _ hj]; omega⟩
  · intro S hs
    obtain ⟨hs,hf,hk'⟩ := mem_filter.mp hs
    have h₁ := hc (S \ F) (disjoint_left.mpr fun _ hp ha => (mem_sdiff.mp ha).2 hp)
    rw [union_sdiff_of_subset hf] at h₁
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hs)
      (Subset.refl _)),by omega⟩
  · intro A ha
    have h₁ := mem_powerset.mp (mem_filter.mp ha).1
    ext p
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h,(mem_sdiff.mp (h₁ h)).2⟩⟩
  · exact fun _ hs => union_sdiff_of_subset (mem_filter.mp hs).2.1
  · intro A ha
    have h₁ := mem_powerset.mp (mem_filter.mp ha).1
    exact (prod_union (disjoint_left.mpr fun _ hp ha => (mem_sdiff.mp (h₁ ha)).2 hp)).symm

end Signed
end SpectralChen.Intervals.Fourier
end
end

/- SpectralChen.Characters.GlobalCharacterRectangle -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

structure Rectangle where
  short : Finset ℕ
  long : Finset ℕ
  u : ℕ → ℂ
  v : ℕ → ℂ

namespace Rectangle

variable (X : Rectangle) {N n d : ℕ}

def UnitsAt (n : ℕ) : Prop :=
  (∀ p ∈ X.short, p.Coprime n) ∧ ∀ p ∈ X.long, p.Coprime n

def original (N n : ℕ) : ℂ :=
  ∑ q ∈ X.short, ∑ r ∈ X.long, ∑ s ∈ X.long,
    if (N : ZMod n) = ((q*r*s : ℕ) : ZMod n) then X.u q * X.v r * X.v s else 0

def wave (N : ℕ) (χ : DirichletCharacter ℂ n) : ℂ :=
  conj (χ N) * twist X.long X.v χ ^ 2 * twist X.short X.u χ

def spectrum (N n : ℕ) : ℂ := ∑ χ ∈ primitives n, X.wave N χ

theorem wave_expand (N : ℕ) (χ : DirichletCharacter ℂ n) :
    X.wave N χ = ∑ q ∈ X.short, ∑ r ∈ X.long, ∑ s ∈ X.long,
      (conj (χ N) * χ ((q*r*s : ℕ) : ZMod n)) * (X.u q * X.v r * X.v s) := by
  rw [wave, sq, twist, twist, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_comm _ (X.u q * χ q), ← mul_assoc, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  simp only [Nat.cast_mul, map_mul]
  ring

theorem orthogonality [NeZero n] (hN : N.Coprime n) :
    (∑ χ : DirichletCharacter ℂ n, X.wave N χ) = (n.totient : ℂ) * X.original N n := by
  have hN' := (ZMod.isUnit_iff_coprime N n).mpr hN
  simp_rw [wave_expand]
  rw [original,sum_comm,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul,delta,matchUnit,and_iff_right hN']
  split <;> simp

theorem changeLevel_unit (h : d ∣ n) (χ : DirichletCharacter ℂ d)
    {m : ℕ} (hm : m.Coprime n) : changeLevel h χ m = χ m := by
  have hu := (ZMod.isUnit_iff_coprime m n).mpr hm
  have he := changeLevel_eq_cast_of_dvd χ h hu.unit
  rw [IsUnit.unit_spec,ZMod.cast_natCast h] at he
  exact he

theorem twist_changeLevel (h : d ∣ n) (χ : DirichletCharacter ℂ d)
    {s : Finset ℕ} (hs : ∀ m ∈ s, m.Coprime n) (w : ℕ → ℂ) :
    twist s w (changeLevel h χ) = twist s w χ := by
  refine sum_congr rfl fun m hm => ?_
  rw [changeLevel_unit h χ (hs m hm)]

theorem wave_changeLevel (h : d ∣ n) (χ : DirichletCharacter ℂ d)
    (hN : N.Coprime n) (hu : X.UnitsAt n) :
    X.wave N (changeLevel h χ) = X.wave N χ := by
  rw [wave,changeLevel_unit h χ hN,twist_changeLevel h χ hu.1,twist_changeLevel h χ hu.2,wave]

theorem level [NeZero n] (hN : N.Coprime n) (hu : X.UnitsAt n) :
    X.original N n = (∑ d ∈ n.divisors, X.spectrum N d) / (n.totient : ℂ) := by
  have ht : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  rw [eq_div_iff ht,mul_comm,← orthogonality X hN,packet_decomposition]
  refine sum_congr rfl fun d hd => ?_
  rw [packet_sum (Nat.dvd_of_mem_divisors hd),spectrum]
  exact sum_congr rfl fun χ _ => X.wave_changeLevel _ χ hN hu

def coefficient (T : Finset ℕ) (a : ℕ → ℂ) (f : ℕ) : ℂ :=
  ∑ n ∈ T with f ∣ n, a n / (n.totient : ℂ)

theorem grouped {Q : ℕ} (hQ : Q ≠ 0) (hN : N.Coprime Q) (hu : X.UnitsAt Q)
    {T : Finset ℕ} (hT : ∀ n ∈ T, n ∣ Q) (a : ℕ → ℂ) :
    (∑ n ∈ T, a n * X.original N n) =
      ∑ f ∈ Q.divisors, coefficient T a f * X.spectrum N f := by
  unfold coefficient
  simp_rw [sum_filter,sum_mul]
  rw [sum_comm (s := Q.divisors)]
  refine sum_congr rfl fun n hn => ?_
  have h := hT n hn
  have : NeZero n := ⟨ne_zero_of_dvd_ne_zero hQ h⟩
  have hx : X.UnitsAt n := ⟨fun m hm => (hu.1 _ hm).of_dvd_right h,
    fun m hm => (hu.2 _ hm).of_dvd_right h⟩
  rw [level X (hN.of_dvd_right h) hx, sum_div, mul_sum]
  have he : Q.divisors.filter (fun f => f ∣ n) = n.divisors := by
    ext f
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun hf => ⟨hf.2,NeZero.ne _⟩,fun hf => ⟨⟨hf.1.trans h,hQ⟩,hf.1⟩⟩
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,he]
  refine sum_congr rfl fun f _ => ?_
  ring

theorem principal (N : ℕ) : X.spectrum N 1 = X.original N 1 := by
  have h := X.level (Nat.coprime_one_right N) ⟨fun _ _ => Nat.coprime_one_right _,
    fun _ _ => Nat.coprime_one_right _⟩
  simpa using h.symm

theorem grouped_bound {Q D : ℕ} (hQ : Squarefree Q) (ho : Odd Q)
    (hN : N.Coprime Q) (hu : X.UnitsAt Q)
    {T : Finset ℕ} (hT : ∀ n ∈ T, n ∣ Q) (a : ℕ → ℂ)
    (hs : ∀ p ∈ X.short, Odd p) (hd : ∀ p ∈ X.short, p ≤ D)
    (hw : ∀ p ∈ X.short, ‖X.u p‖ ≤ 1 / Real.sqrt p)
    (V : ℕ → ℝ) (hV : ∀ f ∈ Q.divisors.erase 1, ∀ χ ∈ primitives f,
        ‖twist X.long X.v χ‖ ≤ V f) :
    ‖(∑ n ∈ T, a n * X.original N n) - coefficient T a 1 * X.original N 1‖ ≤
      ∑ f ∈ Q.divisors.erase 1,
        (f.totient : ℝ) * ‖coefficient T a f‖ * Real.sqrt (survival f) *
          Real.sqrt (mass X.short + spacing X.short D / f) * V f ^ 2 := by
  have h₁ : 1 ∈ Q.divisors := Nat.mem_divisors.mpr ⟨one_dvd Q,hQ.ne_zero⟩
  rw [grouped X hQ.ne_zero hN hu hT, ← add_sum_erase _ _ h₁,principal,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
  have h := Nat.dvd_of_mem_divisors (mem_erase.mp hf).2
  have : NeZero f := ⟨ne_zero_of_dvd_ne_zero hQ.ne_zero h⟩
  have oddf : Odd f := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ho).of_dvd_right h)
  exact primitive_bound oddf (hQ.squarefree_of_dvd h) hs hd hw N
    (coefficient T a f) (twist X.long X.v) (hV f hf)

end Rectangle
end SpectralChen.Intervals.Fourier
end
end

/- SpectralChen.Characters.GlobalCharacterMellin -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier
open Finset DirichletCharacter
open scoped Classical ComplexConjugate

def mellin (τ : ℝ) (p : ℕ) : ℂ := 1 / (p : ℂ) ^ ((1:ℂ)/2 + Complex.I * τ)

theorem mellin_norm (τ : ℝ) (p : ℕ) : ‖mellin τ p‖ = 1 / Real.sqrt p := by
  have he : ((1:ℂ)/2 + Complex.I * τ).re = 1/2 := by norm_num
  rw [mellin,norm_div,norm_one,Complex.norm_natCast_cpow_of_re_ne_zero p
    (by rw [he]; norm_num),he,Real.sqrt_eq_rpow]

theorem mellin_second_moment {s : Finset ℕ} {n D : ℕ} [NeZero n]
    (hn : Odd n) (hs : ∀ p ∈ s, Odd p) (hd : ∀ p ∈ s, p ≤ D) (τ : ℝ) :
    (∑ χ : DirichletCharacter ℂ n, ‖twist s (mellin τ) χ‖ ^ 2) /
      (n.totient : ℝ) ≤ mass s + spacing s D / n :=
  second_moment_mean hn hs hd (fun p _ => (mellin_norm τ p).le)

namespace Rectangle

variable (X : Rectangle) {N n D : ℕ}

def main (n : ℕ) : ℂ :=
  (∑ r ∈ X.long, X.v r) ^ 2 * (∑ p ∈ X.short with p.Coprime n, X.u p) /
    (n.totient : ℂ)

theorem principal_wave (hN : N.Coprime n) (hl : ∀ p ∈ X.long, p.Coprime n) :
    X.wave N (1 : DirichletCharacter ℂ n) =
      (∑ r ∈ X.long, X.v r) ^ 2 * (∑ p ∈ X.short with p.Coprime n, X.u p) := by
  have hp (p : ℕ) (h : p.Coprime n) : (1 : DirichletCharacter ℂ n) p = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime p n).mpr h)
  have hr : twist X.long X.v (1 : DirichletCharacter ℂ n) = ∑ r ∈ X.long, X.v r := by
    refine sum_congr rfl fun p h => ?_
    rw [hp p (hl p h),mul_one]
  rw [wave,hp _ hN,map_one,one_mul,hr,sum_filter]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  split
  · next h => rw [hp p h,mul_one]
  · next h =>
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p n).mp h),mul_zero]

theorem centered_bound [NeZero n] (hN : N.Coprime n)
    (hl : ∀ p ∈ X.long, p.Coprime n)
    {V : ℝ} (hV : ∀ f ∈ n.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist X.long X.v χ‖ ≤ V) :
    ‖X.original N n - X.main n‖ ≤
      Real.sqrt ((1 - 1 / (n.totient : ℝ)) * centeredEnergy X.short X.u n) * V ^ 2 := by
  have ht : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have identity : (n.totient : ℂ) * (X.original N n - X.main n) =
      ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ n), X.wave N χ := by
    have hu : (n.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
    rw [mul_sub, ← X.orthogonality hN, main, mul_div_cancel₀ _ hu, ← X.principal_wave hN hl,
      ← add_sum_erase _ (X.wave N) (mem_univ 1), add_sub_cancel_left]
  have long_bound (χ : DirichletCharacter ℂ n) (hχ : χ ≠ 1) : ‖twist X.long X.v χ‖ ≤ V := by
    have hc : χ.conductor ∈ n.divisors.erase 1 :=
      mem_erase.mpr ⟨mt eq_one_iff_conductor_eq_one.mpr hχ,
        Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩⟩
    have he := twist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hl X.v
    rw [changeLevel_primitiveCharacter] at he
    rw [he]
    exact hV _ hc _ (mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩)
  apply le_of_mul_le_mul_left _ ht
  rw [← Complex.norm_natCast (n.totient), ← norm_mul, identity, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (nonprincipal_mean _ _) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun χ hχ => ?_
  rw [wave, norm_mul, norm_mul, norm_pow, Complex.norm_conj, mul_comm ‖twist X.short X.u χ‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)).trans
    (by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (long_bound χ (mem_erase.mp hχ).1) 2)

theorem actual_bound [NeZero n] (hn : Odd n) (hN : N.Coprime n)
    (hl : ∀ p ∈ X.long, p.Coprime n) (hs : ∀ p ∈ X.short, Odd p)
    (hd : ∀ p ∈ X.short, p ≤ D)
    (hw : ∀ p ∈ X.short, ‖X.u p‖ ≤ 1 / Real.sqrt p)
    {V : ℝ} (_hv : 0 ≤ V)
    (hV : ∀ f ∈ n.divisors.erase 1, ∀ χ ∈ primitives f, ‖twist X.long X.v χ‖ ≤ V) :
    ‖X.original N n - X.main n‖ ≤
      Real.sqrt (mass X.short + spacing X.short D / n) * V ^ 2 := by
  refine (X.centered_bound hN hl hV).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ?_) (sq_nonneg _))
  exact (mul_le_of_le_one_left (centeredEnergy_nonneg _ _)
    (sub_le_self _ (by positivity))).trans (centeredEnergy_le hn hs hd hw)

theorem actual_sum_bound {T : Finset ℕ} (hn : ∀ n ∈ T, Odd n) (hN : ∀ n ∈ T, N.Coprime n)
    (hl : ∀ n ∈ T, ∀ p ∈ X.long, p.Coprime n) (hs : ∀ p ∈ X.short, Odd p)
    (hd : ∀ p ∈ X.short, p ≤ D)
    (hw : ∀ p ∈ X.short, ‖X.u p‖ ≤ 1 / Real.sqrt p)
    (a : ℕ → ℂ) (V : ℕ → ℝ) (hv : ∀ n ∈ T, 0 ≤ V n)
    (hV : ∀ n ∈ T, ∀ f ∈ n.divisors.erase 1,
      ∀ χ ∈ primitives f, ‖twist X.long X.v χ‖ ≤ V n) :
    ‖(∑ n ∈ T, a n * X.original N n) - ∑ n ∈ T, a n * X.main n‖ ≤
      ∑ n ∈ T, ‖a n‖ * (Real.sqrt (mass X.short + spacing X.short D / n) * V n ^ 2) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n h => ?_)
  have : NeZero n := ⟨by obtain ⟨k,hk⟩ := hn n h; omega⟩
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (X.actual_bound (hn n h) (hN n h) (hl n h) hs hd hw (hv n h) (hV n h)) (norm_nonneg _)

end Rectangle
end SpectralChen.Intervals.Fourier
end
end

/- SpectralChen.Characters.GlobalCharacterCoefficient -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier.Signed
open Finset
open scoped Classical

variable {Q f d : ℕ}

def localWeight (p : ℕ) : ℂ := (-1 : ℂ) / ((p : ℂ) - 1)

def monomial (T : Finset ℕ) (k d : ℕ) : ℂ :=
  if (d.primeFactors ∩ T).card ≤ k then (-1:ℂ) ^ d.primeFactors.card else 0

theorem monomial_ratio (h : Squarefree d) (T : Finset ℕ) (k : ℕ) :
    monomial T k d / (d.totient : ℂ) =
      if (d.primeFactors ∩ T).card ≤ k then ∏ p ∈ d.primeFactors, localWeight p else 0 := by
  unfold monomial
  split
  · rw [squarefree_totient h, Nat.cast_prod]
    have he : (∏ p ∈ d.primeFactors, ((p-1:ℕ) : ℂ)) =
        ∏ p ∈ d.primeFactors, ((p:ℂ)-1) := by
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [he]
    simp only [localWeight,prod_div_distrib,prod_const]
  · exact zero_div _

theorem signed_coefficient (h : Squarefree Q) (hf : f ∣ Q) (T : Finset ℕ) (k : ℕ) :
    Rectangle.coefficient Q.divisors (monomial T k) f =
      forced localWeight Q.primeFactors T f.primeFactors k := by
  have hs (s : Finset ℕ) (hs : s ⊆ Q.primeFactors) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (hs hp)
  have hv {n d : ℕ} (hn : Squarefree n) (hd : d ≠ 0) :
      n ∣ d ↔ n.primeFactors ⊆ d.primeFactors := by
    rw [← Nat.prod_primeFactors_dvd_iff hd, Nat.prod_primeFactors_of_squarefree hn]
  rw [Rectangle.coefficient,sum_filter,forced,sum_filter]
  symm
  refine sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s ht
    have hd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp ht)
    exact Nat.mem_divisors.mpr ⟨hd.trans Q.prod_primeFactors_dvd,h.ne_zero⟩
  · exact fun _ hd => mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h.ne_zero)
  · exact fun _ ht => hs _ (mem_powerset.mp ht)
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree
      (h.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro s ht
    have hd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp ht)).trans
      Q.prod_primeFactors_dvd
    have hd' := h.squarefree_of_dvd hd
    simp only [monomial_ratio hd', hv (h.squarefree_of_dvd hf) hd'.ne_zero, hs s (mem_powerset.mp ht)]
    split_ifs <;> tauto

theorem evaluation (h : Squarefree Q) (hf : f ∣ Q) (T : Finset ℕ) (k : ℕ) :
    Rectangle.coefficient Q.divisors (monomial T k) f =
      if (f.primeFactors ∩ T).card ≤ k then
        (∏ p ∈ f.primeFactors, localWeight p) *
        ((∏ p ∈ (Q.primeFactors \ f.primeFactors) \ T, (1+localWeight p)) *
        truncated localWeight ((Q.primeFactors \ f.primeFactors) ∩ T)
          (k-(f.primeFactors ∩ T).card)) else 0 := by
  rw [signed_coefficient h hf]
  split
  · next hk =>
      rw [extract localWeight (Nat.primeFactors_mono hf h.ne_zero) hk,split]
  · next hk =>
      apply sum_eq_zero
      intro S hS
      obtain ⟨hf',hc⟩ := (mem_filter.mp hS).2
      exact (hk ((card_le_card (inter_subset_inter hf' (Subset.refl T))).trans hc)).elim

theorem truncated_zero (g : ℕ → ℂ) (R : Finset ℕ) : truncated g R 0 = 1 := by
  have he : R.powerset.filter (fun S => S.card ≤ 0) = {∅} := by
    ext S
    simp
    rintro rfl
    exact empty_subset _
  rw [truncated,he,sum_singleton,prod_empty]

theorem truncated_succ (g : ℕ → ℂ) (R : Finset ℕ) (k : ℕ) :
    truncated g R (k+1) = truncated g R k + ∑ S ∈ R.powersetCard (k+1), ∏ p ∈ S, g p := by
  have he : R.powerset.filter (fun S => S.card ≤ k+1) =
      (R.powerset.filter (fun S => S.card ≤ k)) ∪ R.powersetCard (k+1) := by
    ext S
    simp only [mem_union,mem_powersetCard,mem_filter,mem_powerset]
    grind
  have hd : Disjoint (R.powerset.filter (fun S => S.card ≤ k)) (R.powersetCard (k+1)) := by
    apply disjoint_left.mpr
    intro S h₁ h₂
    have := (mem_filter.mp h₁).2
    have := (mem_powersetCard.mp h₂).2
    omega
  rw [truncated,he,sum_union hd,truncated]

theorem truncated_one (g : ℕ → ℂ) (R : Finset ℕ) :
    truncated g R 1 = 1 + ∑ p ∈ R, g p := by
  rw [truncated_succ g R 0,truncated_zero]
  congr 1
  symm
  refine sum_bij (fun p _ => {p}) ?_ ?_ ?_ ?_
  · intro p hp
    simp [mem_powersetCard,hp]
  · exact fun _ _ _ _ he => singleton_inj.mp he
  · intro A hA
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    obtain ⟨p,rfl⟩ := card_eq_one.mp hc
    exact ⟨p,hs (mem_singleton_self _),rfl⟩
  · simp

theorem truncated_two (g : ℕ → ℂ) (R : Finset ℕ) :
    truncated g R 2 = 1 + (∑ p ∈ R, g p) + ∑ S ∈ R.powersetCard 2, ∏ p ∈ S, g p := by
  rw [truncated_succ g R 1,truncated_one]

end SpectralChen.Intervals.Fourier.Signed
end
end

/- SpectralChen.Characters.GlobalCharacterBound -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier.Signed
open Finset
open scoped Classical

variable {f Q D N : ℕ}

def weight (Q : ℕ) (T : Finset ℕ) (k f : ℕ) : ℝ :=
  if (f.primeFactors ∩ T).card ≤ k then
    (∏ p ∈ (Q.primeFactors \ f.primeFactors) \ T, (1 - 1 / ((p : ℝ) - 1))) *
      ‖truncated localWeight ((Q.primeFactors \ f.primeFactors) ∩ T)
        (k-(f.primeFactors ∩ T).card)‖ else 0

private lemma local_norm {p : ℕ} (hp : p.Prime) :
    ((p-1:ℕ) : ℝ) * ‖localWeight p‖ = 1 ∧
    ‖1 + localWeight p‖ = 1 - 1 / ((p:ℝ) - 1) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 1 ≤ (p:ℝ)-1 := by linarith
  have h₀ : 0 < (p:ℝ)-1 := by linarith
  have hg : 0 ≤ 1 - 1 / ((p:ℝ)-1) := sub_nonneg.mpr ((div_le_one h₀).mpr h)
  have he : localWeight p = (((-1:ℝ) / ((p:ℝ)-1) : ℝ) : ℂ) := by
    simp [localWeight]
  constructor
  · rw [he,Complex.norm_real,norm_div,norm_neg,norm_one,Real.norm_of_nonneg h₀.le,
      Nat.cast_sub hp.one_le,Nat.cast_one,mul_div_cancel₀ _ h₀.ne']
  · have he' : 1 + localWeight p = ((1 - 1 / ((p:ℝ)-1) : ℝ) : ℂ) := by
      simp [localWeight,neg_div,sub_eq_add_neg]
    rw [he',Complex.norm_of_nonneg hg]

theorem norm_coefficient (h : Squarefree Q) (hf : f ∣ Q) (T : Finset ℕ) (k : ℕ) :
    (f.totient : ℝ) * ‖Rectangle.coefficient Q.divisors (monomial T k) f‖ =
      weight Q T k f := by
  rw [evaluation h hf,weight]
  split
  · rw [norm_mul,norm_mul,norm_prod,norm_prod,← mul_assoc,squarefree_totient
      (h.squarefree_of_dvd hf),Nat.cast_prod,← prod_mul_distrib]
    have he : (∏ p ∈ f.primeFactors, ((p-1:ℕ) : ℝ) * ‖localWeight p‖) = 1 :=
      prod_eq_one fun _ hp => (local_norm (Nat.prime_of_mem_primeFactors hp)).1
    rw [he,one_mul]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    exact (local_norm (Nat.prime_of_mem_primeFactors
      (mem_sdiff.mp (mem_sdiff.mp hp).1).1)).2
  · simp

theorem bound (X : Rectangle) (hQ : Squarefree Q) (ho : Odd Q)
    (hN : N.Coprime Q) (hu : X.UnitsAt Q) (T : Finset ℕ) (k : ℕ)
    (hs : ∀ p ∈ X.short, Odd p) (hd : ∀ p ∈ X.short, p ≤ D)
    (τ : ℝ) (hw : ∀ p ∈ X.short, X.u p = mellin τ p)
    (V : ℕ → ℝ) (hV : ∀ f ∈ Q.divisors.erase 1, ∀ χ ∈ primitives f,
        ‖twist X.long X.v χ‖ ≤ V f) :
    ‖(∑ n ∈ Q.divisors, monomial T k n * X.original N n) -
      Rectangle.coefficient Q.divisors (monomial T k) 1 * X.original N 1‖ ≤
      ∑ f ∈ Q.divisors.erase 1, weight Q T k f * Real.sqrt (survival f) *
        Real.sqrt (mass X.short + spacing X.short D / f) * V f ^ 2 := by
  have h := X.grouped_bound hQ ho hN hu
    (fun _ h => Nat.dvd_of_mem_divisors h) (monomial T k) hs hd
    (fun p hp => by rw [hw p hp,mellin_norm]) V hV
  refine h.trans_eq (sum_congr rfl fun f hf => ?_)
  rw [norm_coefficient hQ (Nat.dvd_of_mem_divisors (mem_erase.mp hf).2)]

end SpectralChen.Intervals.Fourier.Signed
end
end

/- SpectralChen.Characters.GlobalCharacterProjection -/
section
noncomputable section
namespace SpectralChen.Intervals.Fourier.Signed
open Finset
open scoped Classical

variable {Q d N D m : ℕ}

def hit (N m p : ℕ) : Prop := (N : ZMod p) = m

def sign (N m p : ℕ) : ℂ := if hit N m p then -1 else 0

def hits (R : Finset ℕ) (N m : ℕ) : ℕ := (R.filter (hit N m)).card

def projection (Q : ℕ) (T : Finset ℕ) (k N m : ℕ) : ℂ :=
  (if hits (Q.primeFactors \ T) N m = 0 then 1 else 0) *
    ∑ j ∈ range (k+1), (-1 : ℂ)^j * ((hits (Q.primeFactors ∩ T) N m).choose j : ℂ)

private theorem modEq_factors (hd : Squarefree d) (h : N ≤ m) :
    N ≡ m [MOD d] ↔ ∀ p ∈ d.primeFactors, N ≡ m [MOD p] := by
  rcases h.eq_or_lt with e|e
  · subst m
    simp [Nat.ModEq]
  simp_rw [Nat.modEq_iff_dvd' e.le]
  constructor
  · exact fun he _ hp => (Nat.dvd_of_mem_primeFactors hp).trans he
  · intro hf
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff
      (Nat.sub_pos_of_lt e).ne']
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hf p hp,
      (Nat.sub_pos_of_lt e).ne'⟩

theorem hit_iff (hd : Squarefree d) (N m : ℕ) :
    hit N m d ↔ ∀ p ∈ d.primeFactors, hit N m p := by
  simp only [hit,ZMod.natCast_eq_natCast_iff]
  rcases le_total N m with h|h
  · exact modEq_factors hd h
  · exact ⟨fun he p hp => ((modEq_factors hd h).mp he.symm p hp).symm,
      fun he => ((modEq_factors hd h).mpr (fun p hp => (he p hp).symm)).symm⟩

theorem sign_product (hd : Squarefree d) (N m : ℕ) :
    (∏ p ∈ d.primeFactors, sign N m p) =
      if hit N m d then (-1:ℂ)^d.primeFactors.card else 0 := by
  split
  · next h =>
      rw [← prod_const]
      exact prod_congr rfl fun p hp => ite_eq_left ((hit_iff hd N m).mp h p hp)
  · next h =>
      rw [hit_iff hd] at h
      push Not at h
      obtain ⟨p,hp,hn⟩ := h
      exact prod_eq_zero hp (ite_eq_right hn)

private theorem signed_sum (R : Finset ℕ) (N m k : ℕ) :
    (∑ S ∈ R.powersetCard k, ∏ p ∈ S, sign N m p) =
      (-1:ℂ)^k * ((hits R N m).choose k : ℂ) := by
  rw [hits,← card_powersetCard, mul_comm,← nsmul_eq_mul,← sum_const]
  have hsub : (R.filter (hit N m)).powersetCard k ⊆ R.powersetCard k := by
    intro S hS
    obtain ⟨h,hc⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨h.trans (filter_subset _ _),hc⟩
  rw [← sum_subset hsub (by
    intro S hS hn
    obtain ⟨h,hc⟩ := mem_powersetCard.mp hS
    have hh : ¬ ∀ p ∈ S, hit N m p := fun ht => hn (mem_powersetCard.mpr
      ⟨fun p hp => mem_filter.mpr ⟨h hp,ht p hp⟩,hc⟩)
    push Not at hh
    obtain ⟨p,hp,hh⟩ := hh
    exact prod_eq_zero hp (ite_eq_right hh))]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨h,hc⟩ := mem_powersetCard.mp hS
  rw [← hc,← prod_const]
  exact prod_congr rfl fun p hp => ite_eq_left (mem_filter.mp (h hp)).2

theorem truncated_hits (R : Finset ℕ) (N m k : ℕ) :
    truncated (sign N m) R k = ∑ j ∈ range (k+1),
      (-1 : ℂ)^j * ((hits R N m).choose j : ℂ) := by
  induction k with
  | zero => simp [truncated_zero]
  | succ k ih => rw [truncated_succ,ih,signed_sum,sum_range_succ _ (k+1)]

theorem no_hits (R : Finset ℕ) (N m : ℕ) :
    (∏ p ∈ R, (1 + sign N m p)) = if hits R N m = 0 then 1 else 0 := by
  split
  · next h =>
      apply prod_eq_one
      intro p hp
      have h' : ¬hit N m p := fun he => (card_pos.mpr
        (show (R.filter (hit N m)).Nonempty from ⟨p,mem_filter.mpr ⟨hp,he⟩⟩)).ne' h
      simp [sign,h']
  · next h =>
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact prod_eq_zero (mem_filter.mp hp).1 (by simp [sign,(mem_filter.mp hp).2])

theorem projection_eq (h : Squarefree Q) (T : Finset ℕ) (k N m : ℕ) :
    projection Q T k N m =
      ∑ d ∈ Q.divisors, if hit N m d then monomial T k d else 0 := by
  rw [projection,← no_hits,← truncated_hits,← Signed.split,constrained,sum_filter]
  have hs (s : Finset ℕ) (hs : s ∈ Q.primeFactors.powerset) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  refine sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ hs ?_ ?_
  · intro s ht
    have hd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp ht)
    exact Nat.mem_divisors.mpr ⟨hd.trans Q.prod_primeFactors_dvd,h.ne_zero⟩
  · exact fun _ hd => mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h.ne_zero)
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree
      (h.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro S hS
    have hd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.mp hS)).trans
      Q.prod_primeFactors_dvd
    have ht := sign_product (h.squarefree_of_dvd hd) N m
    rw [hs S hS] at ht
    simp only [monomial,hs S hS,ht]
    split_ifs <;> rfl

def projected (X : Rectangle) (Q : ℕ) (T : Finset ℕ) (k N : ℕ) : ℂ :=
  ∑ q ∈ X.short, ∑ r ∈ X.long, ∑ s ∈ X.long,
    projection Q T k N (q*r*s) * (X.u q * X.v r * X.v s)

theorem expanded (X : Rectangle) (h : Squarefree Q) (T : Finset ℕ) (k N : ℕ) :
    projected X Q T k N = ∑ d ∈ Q.divisors, monomial T k d * X.original N d := by
  unfold projected Rectangle.original
  simp_rw [projection_eq h,sum_mul,mul_sum]
  rw [sum_comm (s := Q.divisors)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := Q.divisors)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := Q.divisors)]
  refine sum_congr rfl fun s _ => ?_
  exact sum_congr rfl fun d _ => by simp [hit,ite_mul,mul_ite]

theorem projected_bound (X : Rectangle) (hQ : Squarefree Q) (ho : Odd Q)
    (hN : N.Coprime Q) (hu : X.UnitsAt Q) (T : Finset ℕ) (k : ℕ)
    (hs : ∀ p ∈ X.short, Odd p) (hd : ∀ p ∈ X.short, p ≤ D)
    (τ : ℝ) (hw : ∀ p ∈ X.short, X.u p = mellin τ p)
    (V : ℕ → ℝ) (hV : ∀ f ∈ Q.divisors.erase 1, ∀ χ ∈ primitives f,
        ‖twist X.long X.v χ‖ ≤ V f) :
    ‖projected X Q T k N -
      ((∏ p ∈ Q.primeFactors \ T, (1 + localWeight p)) *
        truncated localWeight (Q.primeFactors ∩ T) k) * X.original N 1‖ ≤
      ∑ f ∈ Q.divisors.erase 1, weight Q T k f * Real.sqrt (survival f) *
        Real.sqrt (mass X.short + spacing X.short D / f) * V f ^ 2 := by
  rw [expanded X hQ]
  have h := bound X hQ ho hN hu T k hs hd τ hw V hV
  rw [evaluation hQ (one_dvd Q)] at h
  simpa using h

theorem quadratic (Q : ℕ) (T : Finset ℕ) (N m : ℕ) :
    projection Q T 2 N m =
      (if hits (Q.primeFactors \ T) N m = 0 then 1 else 0) *
      (1 - (hits (Q.primeFactors ∩ T) N m : ℂ) +
       ((hits (Q.primeFactors ∩ T) N m).choose 2 : ℂ)) := by
  simp [projection,sum_range_succ,sub_eq_add_neg]

end SpectralChen.Intervals.Fourier.Signed

end
end

/- SpectralChen.Reflection.GlobalOrderedTest -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real Fourier.Signed
open scoped Classical
variable (c : Cell) {N : ℕ} {D ξ a M : ℝ} {F : ℕ → ℝ}

def Target (N : ℕ) (D : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ t ∈ rows .first N c.z, D < (t:ℝ) → 0 < triples c.y (N-t) → F (N-t) = 1

theorem nonnegative_test (hl : log N ≤ c.b) (hD : 0 ≤ D)
    (hF : ∀ u, 0 ≤ F u) (ht : c.Target N D F) :
    tripleWeight .first N c.z c.y ≤ c.b * D + c.L N F := by
  refine le_trans ?_ (add_le_add (c.small_rows hD N) (c.sum_mass hF N))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t h => ?_
  by_cases hs : (t:ℝ) ≤ D
  · rw [ite_eq_left hs]
    exact (c.charge_small hl h).trans
      (le_add_of_nonneg_right (mul_nonneg (c.mass_nonneg _ _) (hF _)))
  rw [ite_eq_right hs,zero_add]
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.mass_nonneg _ _) (hF _)
  rw [ht t h (not_le.mp hs) hp,mul_one]
  exact c.charge_le hl h

def negative (F : ℕ → ℝ) (u : ℕ) := max (-F u) 0

theorem T1 (hl : log N ≤ c.b) (hD : 0 ≤ D) (ht : c.Target N D F) :
    tripleWeight .first N c.z c.y ≤ c.b * D + c.L N F + c.L N (negative F) := by
  have hF : ∀ u, 0 ≤ F u + negative F u := fun u => by
    unfold negative
    linarith [le_max_left (-F u) 0]
  have hh : c.Target N D (fun u => F u + negative F u) := by
    intro t h hs hp
    simp [negative,ht t h hs hp]
  simpa only [L,mul_add,sum_add_distrib,add_assoc] using c.nonnegative_test hl hD hF hh

def primes (D : ℝ) := (range (⌊D⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ 3 ≤ p

def avoid (N : ℕ) (D : ℝ) (u : ℕ) : ℝ :=
  if Fourier.Signed.hits (primes D) N u = 0 then 1 else 0

theorem no_hit {t : ℕ} (hp : t.Prime) (hn : t ≤ N) (hs : D < (t:ℝ)) :
    Fourier.Signed.hits (primes D) N (N-t) = 0 := by
  by_contra he
  obtain ⟨p,h⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨hm,hh⟩ := mem_filter.mp h
  obtain ⟨hr,hp',_⟩ := mem_filter.mp hm
  rw [hit,ZMod.natCast_eq_natCast_iff] at hh
  have hd := (Nat.modEq_iff_dvd' (Nat.sub_le N t)).mp hh.symm
  rw [Nat.sub_sub_self hn] at hd
  have hpt := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hd
  have hl := Nat.lt_succ_iff.mp (mem_range.mp hr)
  by_cases hD : 0 ≤ D
  · exact hs.not_ge (hpt ▸ (Nat.le_floor_iff hD).mp hl)
  rw [Nat.floor_of_nonpos (not_le.mp hD).le] at hl
  exact hp'.ne_zero (Nat.eq_zero_of_le_zero hl)

theorem avoid_target (N : ℕ) (D : ℝ) : c.Target N D (avoid N D) := by
  intro t h hs _
  obtain ⟨hn,hp,_⟩ := mem_rows.mp h
  exact ite_eq_left (no_hit hp hn.le hs)

def μ (N : ℕ) (M : ℝ) (F : ℕ → ℝ) := c.L N F / ((N:ℝ)/6 * M)

theorem F1 (hn : 4 ≤ N) (ha : a ≤ log N) (hl : log N ≤ c.b) (hM : 0 < M) (ξ : ℝ) :
    tripleWeight .first N c.z c.y / B .first N c.z ≤
      6*c.b*exp (ξ-a) / V N c.z + M*c.μ N M (avoid N (exp ξ)) / V N c.z := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hv := V_pos N c.z
  have h := c.nonnegative_test hl (exp_pos ξ).le
    (fun u => by unfold avoid; split <;> norm_num) (c.avoid_target N (exp ξ))
  refine (div_le_div_of_nonneg_right h (B_pos hn _ _).le).trans ?_
  rw [add_div]
  apply add_le_add
  · have he : exp a ≤ N := (le_log_iff_exp_le hn').mp ha
    rw [B,exp_sub]
    have := c.bpos
    field_simp
    exact he
  · rw [B,μ]
    apply le_of_eq
    field_simp

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedLattice -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real
variable (c : Cell) {N p k : ℕ} {D : ℝ} {F : ℕ → ℝ}

def P (D : ℝ) := ∏ p ∈ primes D, p

theorem prime_unit (hD : 2 ≤ D) (hp : p.Prime) (hl : D < p) :
    p.Coprime (2 * P D) := by
  rw [Nat.coprime_mul_iff_right,P,Nat.coprime_prod_right_iff]
  have h : ∀ r : ℕ, r.Prime → (r:ℝ) ≤ D → p.Coprime r := by
    intro r hr hle
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hl.not_ge ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd ▸ hle)
  refine ⟨h 2 Nat.prime_two (by simpa),fun r hr => ?_⟩
  obtain ⟨hm,hr',_⟩ := mem_filter.mp hr
  exact h r hr' ((Nat.le_floor_iff (by linarith : 0 ≤ D)).mp
    (Nat.lt_succ_iff.mp (mem_range.mp hm)))

theorem long_gt (hp : p ∈ c.long) : exp (c.Y-c.h) < p := by
  obtain ⟨_,hpr,hl,_⟩ := mem_filter.mp hp
  exact (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : 0 < (p:ℝ))).mp hl

theorem sample_unit (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    {i : Triple} (hi : i ∈ c.sample N) : 0 < prod i ∧ (prod i).Coprime (2 * P c.z) := by
  obtain ⟨hq,hm⟩ := mem_product.mp hi
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  obtain ⟨_,hq',hz',_⟩ := mem_filter.mp hq
  have h (r : ℕ) (h : r ∈ c.long) := prime_unit hz (mem_filter.mp h).2.1
    ((exp_le_exp.mpr ha).trans_lt (c.long_gt h))
  refine ⟨Nat.mul_pos (Nat.mul_pos hq'.pos (mem_filter.mp hr).2.1.pos)
    (mem_filter.mp hs).2.1.pos,?_⟩
  rw [prod,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
  exact ⟨⟨prime_unit hz hq' hz',h _ hr⟩,h _ hs⟩

def lattice (N : ℕ) (D : ℝ) := (range N).filter fun u : ℕ =>
  0 < u ∧ u.Coprime (2 * P D)

def latticeSum (N : ℕ) (D : ℝ) (F : ℕ → ℝ) :=
  ∑ u ∈ lattice N D, w ((u:ℝ)/N) * F u

theorem density_zero (hn : 0 < N) {i : Triple} (hi : N ≤ prod i) :
    c.density N i = 0 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hu : 1 ≤ (prod i:ℝ)/N := (one_le_div hn').mpr (by exact_mod_cast hi)
  have hw : w ((prod i:ℝ)/N) = 0 := by
    unfold w
    split
    · rename_i h
      rw [le_antisymm h.2 hu]
      norm_num
    rfl
  exact le_antisymm (by simpa [hw] using c.density_le N i) (c.density_nonneg N i)

theorem lattice_bound (hn : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hk : ∀ u, (c.fiber N u).card ≤ k) (hF : ∀ u, 0 ≤ F u) :
    c.L N F ≤ (k:ℝ) * (c.b/4) * latticeSum N c.z F := by
  let A := (c.sample N).filter fun i => prod i < N
  have hs : A ⊆ c.sample N := filter_subset _ _
  have hm : ∀ i ∈ A, prod i ∈ lattice N c.z := fun i hi =>
    mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hi).2,c.sample_unit hz ha (hs hi)⟩
  unfold L latticeSum
  rw [← sum_subset hs (by
    intro i hi h
    have hle : N ≤ prod i := le_of_not_gt (fun ht => h (mem_filter.mpr ⟨hi,ht⟩))
    rw [c.density_zero hn hle,zero_mul]),← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun u _ => ?_
  let T := A.filter (fun i => prod i = u)
  have hc : T.card ≤ k := (card_le_card (show T ⊆ c.fiber N u from fun _ h =>
    mem_filter.mpr ⟨hs (mem_filter.mp h).1,(mem_filter.mp h).2⟩)).trans (hk u)
  have hw := (c.W_bounds ((u:ℝ)/N)).1.trans (c.W_bounds _).2
  have hb : 0 ≤ c.b/4 := by have := c.bpos; positivity
  calc
    _ ≤ ∑ _i ∈ T, c.b/4 * w ((u:ℝ)/N) * F u := by
      refine sum_le_sum fun i hi => ?_
      have hd := c.density_le N i
      rw [(mem_filter.mp hi).2] at hd ⊢
      exact mul_le_mul_of_nonneg_right hd (hF u)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb) hw) (hF u)

theorem separated_test (hn : 0 < N) (hl : log N ≤ c.b) (hz : 2 ≤ c.z)
    (ha : c.Z ≤ c.Y-c.h) (hs : c.b - 2*c.Y ≤ c.Y-c.h)
    (hD : 0 ≤ D) (ht : c.Target N D F) :
    tripleWeight .first N c.z c.y ≤ c.b * D + c.L N F +
      c.b/2 * latticeSum N c.z (negative F) := by
  refine (c.T1 hl hD ht).trans (add_le_add le_rfl ?_)
  have h := c.lattice_bound hn hz ha (c.fiber_two hs N)
    (show ∀ u, 0 ≤ negative F u from fun u => le_max_right _ _)
  convert h using 1
  push_cast
  ring

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end
