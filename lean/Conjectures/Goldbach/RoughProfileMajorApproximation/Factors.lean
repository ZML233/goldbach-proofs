import Conjectures.Goldbach.RoughProfileMajorApproximation.Slice

/-! # Prime factorizations, multiplicities and square divisors -/

section RPNWeightPart

/- The prime-list argument follows PrimeShape in RoughOneSidedShapeLimit. -/
noncomputable section
open Finset Filter Real
open scoped Classical
namespace RPM

lemma f_nonneg (i n : ℕ) : 0 ≤ f i n := by
  unfold f
  split
  · split
    · exact sq_nonneg _
    · exact le_rfl
  · split
    · exact le_max_right _ _
    · exact le_rfl

lemma f_rank {i n : ℕ} (hf : f i n ≠ 0) : rank n = rnk i + 1 := by
  unfold f at hf
  unfold rnk
  split_ifs at * <;> grind

namespace NT

variable {k n : ℕ} {p : Fin (k+1) → ℕ}

lemma inj (hp : ∀ j, (p j).Prime) (he : ∏ j, p j = n) (hs : Squarefree n) :
    Function.Injective p := by
  have h : List.Perm (List.ofFn p) n.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · rwa [Fin.prod_ofFn]
    · exact List.forall_mem_ofFn_iff.mpr hp
  exact List.nodup_ofFn.mp
    (h.symm.nodup ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs))

lemma pf (hp : ∀ j, (p j).Prime) (hi : Function.Injective p) (s : Finset (Fin (k+1))) :
    (∏ j ∈ s, p j).primeFactors = s.image p := by
  rw [← prod_image (f := fun a : ℕ => a) hi.injOn]
  apply Nat.primeFactors_prod
  intro a ha
  obtain ⟨j, -, rfl⟩ := mem_image.mp ha
  exact hp j

lemma weight (hp : ∀ j, (p j).Prime) (he : ∏ j, p j = n) (hs : Squarefree n) :
    max (v (PrimeShape.shape k p)) 0 = W n := by
  have hi := inj hp he hs
  have hd (s : Finset (Fin (k+1))) : (∏ j ∈ s, p j) ∣ n :=
    he ▸ prod_dvd_prod_of_subset _ _ p (subset_univ s)
  unfold v W
  congr 1
  apply sum_bij (fun s _ => ∏ j ∈ s, p j)
  · exact fun s _ => Nat.mem_divisors.mpr ⟨hd s, hs.ne_zero⟩
  · intro s _ t _ h
    apply image_injective hi
    rw [← pf hp hi, ← pf hp hi, h]
  · intro d h
    have hd' := Nat.dvd_of_mem_divisors h
    have hsub := Nat.primeFactors_mono hd' hs.ne_zero
    have hu := pf hp hi univ
    rw [he] at hu
    rw [hu] at hsub
    let s := univ.filter fun j => p j ∈ d.primeFactors
    have hsi : s.image p = d.primeFactors := by
      ext r
      constructor
      · intro hr
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
        exact (mem_filter.mp hj).2
      · intro hr
        obtain ⟨j,hj,rfl⟩ := mem_image.mp (hsub hr)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hr⟩,rfl⟩
    refine ⟨s,mem_powerset.mpr (subset_univ _),?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hd'), ← hsi,
      prod_image hi.injOn]
  · intro s _
    have hsq := hs.squarefree_of_dvd (hd s)
    have hc : ArithmeticFunction.cardFactors (∏ j ∈ s, p j) = s.card := by
      rw [ArithmeticFunction.cardFactors_apply,
        ← List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList
          hsq.ne_zero).mp hsq)]
      change (∏ j ∈ s, p j).primeFactors.card = _
      rw [pf hp hi, card_image_of_injective _ hi]
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, hc, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Nat.cast_prod, Real.log_prod (fun j _ => by
        exact_mod_cast (hp j).ne_zero)]
    unfold PrimeShape.shape
    rw [he, ← Finset.sum_div, mul_div_assoc]

end NT
end RPM
end

end RPNWeightPart

section RPNShapePart

noncomputable section
open Finset Filter Real
open scoped Classical
namespace RPM.NT

variable {k n X : ℕ} {p : Fin (k+1) → ℕ}

lemma lower (hn : 2 ≤ n) (hp : ∀ j, (p j).Prime) (he : ∏ j, p j = n)
    (hs : Squarefree n) :
    univ.inf' univ_nonempty (PrimeShape.shape k p) = log n.minFac / log n := by
  have hu := pf hp (inj hp he hs) univ
  rw [he] at hu
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨j,hj,hpj⟩ := mem_image.mp (hu ▸ (show n.minFac ∈ n.primeFactors from
    Nat.mem_primeFactors.mpr ⟨hm,Nat.minFac_dvd n,hs.ne_zero⟩) :
    n.minFac ∈ univ.image p)
  unfold PrimeShape.shape
  rw [he]
  apply le_antisymm
  · exact (inf'_le _ hj).trans (by rw [hpj])
  · apply le_inf'
    intro i hi
    apply div_le_div_of_nonneg_right _ (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    apply log_le_log (by exact_mod_cast hm.pos)
    exact_mod_cast Nat.minFac_le_of_dvd (hp i).two_le
      (Nat.mem_primeFactors.mp (hu.symm ▸ (mem_image.mpr ⟨i,hi,rfl⟩ : p i ∈ univ.image p))).2.1

lemma upper (hn : 2 ≤ n) (hp : ∀ j, (p j).Prime) (he : ∏ j, p j = n)
    (hs : Squarefree n) :
    (∃ j, 1 / 2 ≤ PrimeShape.shape k p j) ↔ big n := by
  have hu := pf hp (inj hp he hs) univ
  rw [he] at hu
  have hlog : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have ht (j) : 1 / 2 ≤ PrimeShape.shape k p j ↔ n ≤ (p j)^2 := by
    have hpos : 0 < (p j:ℝ) := by exact_mod_cast (hp j).pos
    unfold PrimeShape.shape
    rw [he, le_div_iff₀ hlog, ← Nat.cast_le (α := ℝ), Nat.cast_pow,
      ← log_le_log_iff (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega)) (by positivity),
      log_pow, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith
  unfold big
  rw [hu]
  constructor
  · rintro ⟨j,hj⟩
    exact (ht j).mp hj |>.trans (Nat.pow_le_pow_left (le_sup (f := id)
      (mem_image.mpr ⟨j,mem_univ _,rfl⟩ : p j ∈ univ.image p)) 2)
  · intro h
    obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup (univ.image p)
      (univ_nonempty.image _) id
    obtain ⟨j, -, rfl⟩ := mem_image.mp ha
    rw [ea] at h
    exact ⟨j,(ht j).mpr h⟩

lemma shape_eq {i : ℕ} (hi : i ≤ 3) (hk : k = rnk i)
    (hp : p ∈ PrimeShape.fiber k a₀ X n) (hs : Squarefree n) :
    shape i (PrimeShape.shape k p) = f i n := by
  have hn := (PrimeShape.support k X n a₀ (by unfold a₀; norm_num)).mp ⟨p,hp⟩
  have hr : rank n = rnk i + 1 := hk ▸ hn.2.2.1
  obtain ⟨ht,he⟩ := mem_filter.mp hp
  obtain ⟨-,hpr,-,hx⟩ := mem_filter.mp ht
  unfold shape f
  simp only [hx,lower hn.1 hpr he hs,upper hn.1 hpr he hs,weight hpr he hs,hr]
  interval_cases i <;> simp [rnk,J,jfun]

end RPM.NT
end

end RPNShapePart

section RPNGroupPart

noncomputable section
open Finset Filter Real
open scoped Classical
namespace RPM.NT

variable {k n X i : ℕ} {p : Fin (k+1) → ℕ}

lemma shape_le (hk : k ≤ 2) {x : Fin (k+1) → ℝ} (hx : x ∈ PrimeShape.U k) :
    |shape i x| ≤ 8 := by
  have hj : |jfun (univ.inf' univ_nonempty x)| ≤ 8 := by
    obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty x
    have h1 : x j ≤ 1 := (single_le_sum (f := x) (fun a _ => (hx.1 a).le)
      (mem_univ j)).trans_eq hx.2
    rw [hj, jfun, abs_of_nonneg (sq_nonneg _)]
    have h0 := hx.1 j
    have ht : 0 ≤ min (x j / 0.249) 1 := by positivity
    have hu := min_le_right (x j / 0.249) 1
    nlinarith [show 0.2 * min (x j / 0.249) 1 + 1.6 * x j ≤ 2 by linarith]
  have hv : |max (v x) 0| ≤ 8 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by norm_num)
    unfold v
    apply le_trans (b := ∑ _s ∈ (univ : Finset (Fin (k+1))).powerset, (1:ℝ))
    · apply sum_le_sum
      intro s _
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (sq_nonneg _)]
      have hp : 0 ≤ ∑ j ∈ s, x j := sum_nonneg fun j _ => (hx.1 j).le
      have ht : max (1-2*(∑ j ∈ s, x j)) 0 ≤ 1 := max_le (by linarith) zero_le_one
      exact (pow_le_pow_left₀ (le_max_right _ _) ht 2).trans (by norm_num)
    · simp only [sum_const,nsmul_eq_mul,mul_one,card_powerset,card_univ,Fintype.card_fin]
      interval_cases k <;> norm_num
  unfold shape
  split_ifs <;> first | exact hj | exact hv | norm_num

def group (k i X n : ℕ) (B : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ p ∈ PrimeShape.fiber k a₀ (2*X) n, if P (∏ j, p j) then part i X B p else 0

lemma tu_eq (k i X : ℕ) (B : ℝ) (P : ℕ → Prop) :
    Tu k i X B P = ∑ n ∈ Icc 2 (2*X), group k i X n B P := by
  rw [Tu,sum_filter]
  symm
  apply sum_fiberwise_of_maps_to (g := fun p : Fin (k+1) → ℕ => ∏ j, p j)
  intro p hp
  have h := (PrimeShape.support k (2*X) (∏ j, p j) a₀ (by unfold a₀; norm_num)).mp
    ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  exact mem_Icc.mpr ⟨h.1,h.2.1⟩

lemma group_le (hk : k ≤ 2) (i X n : ℕ) (B : ℝ) (P : ℕ → Prop) :
    |group k i X n B P| ≤ 8 := by
  have hfac : 0 < ((k+1).factorial:ℝ) := by positivity
  unfold group
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _p ∈ PrimeShape.fiber k a₀ (2*X) n, (8:ℝ)/(k+1).factorial)
  · apply sum_le_sum
    intro p hp
    have h := shape_le (i := i) hk (PrimeShape.shapeMem k (2*X) a₀ p (mem_filter.mp hp).1).2
    simp only [part]
    split_ifs
    · rw [abs_div,abs_of_pos hfac]
      exact div_le_div_of_nonneg_right h hfac.le
    all_goals rw [abs_zero]; positivity
  · rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hfac,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (PrimeShape.fibers k (2*X) n a₀).1)
      (by norm_num)

lemma group_eq (hi : i ≤ 3) (hk : k = rnk i) (hs : Squarefree n)
    (hne : (PrimeShape.fiber k a₀ (2*X) n).Nonempty) (B : ℝ) (P : ℕ → Prop) :
    group k i X n B P =
    if mid X < log n ∧ log n ≤ B ∧ P n then f i n else 0 := by
  have hfac : ((k+1).factorial:ℝ) ≠ 0 := by positivity
  unfold group
  trans ∑ _p ∈ PrimeShape.fiber k a₀ (2*X) n,
    (if mid X < log n ∧ log n ≤ B ∧ P n then f i n else 0) / (k+1).factorial
  · apply sum_congr rfl
    intro p hp
    simp only [part,(mem_filter.mp hp).2,shape_eq hi hk hp hs]
    split_ifs <;> simp_all only [zero_div] <;> grind
  · rw [sum_const,nsmul_eq_mul,(PrimeShape.fibers k (2*X) n a₀).2 hs hne,
      mul_div_cancel₀ _ hfac]

end RPM.NT
end

end RPNGroupPart

section RPNDiffPart

noncomputable section
open Finset Filter Real
open scoped Classical
namespace RPM.NT

def term (i n : ℕ) (B : ℝ) (P : ℕ → Prop) :=
  if (Squarefree n ∧ (n:ℝ)^a₀ ≤ (n.minFac:ℝ)) ∧ log n ≤ B ∧ P n then f i n else 0

def bad (X n : ℕ) : Prop := ¬Squarefree n ∧ exp (bot X) ≤ n.minFac

lemma nt_eq (i X : ℕ) (B : ℝ) (P : ℕ → Prop) :
    Nt i X B P = ∑ n ∈ Icc 2 (2*X), term i n B P := by
  have ha : (0.000001:ℝ) = a₀ := by unfold a₀; norm_num
  simp only [Nt,atoms,ha,filter_filter,sum_filter,term]

lemma mid_le {X n : ℕ} (hn : 2 ≤ n) (hl : mid X < log n) (hm : (n:ℝ)^a₀ ≤ n.minFac) :
    exp (bot X) ≤ n.minFac := by
  apply le_trans _ hm
  rw [rpow_def_of_pos (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega)),exp_le_exp]
  unfold bot a₀
  unfold mid at hl
  have := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  linarith

lemma local_diff {X n k i : ℕ} (hi : i ≤ 3) (hk : k = rnk i)
    (hn : n ∈ Icc 2 (2*X)) (B : ℝ) (P : ℕ → Prop) :
    |term i n B P - group k i X n B P| ≤
      (if log n ≤ mid X then (8:ℝ) else 0) + (if bad X n then (8:ℝ) else 0) := by
  have hk2 : k ≤ 2 := hk.trans_le (rnk_le i)
  have h0 : 0 ≤ (if log n ≤ mid X then (8:ℝ) else 0) + (if bad X n then (8:ℝ) else 0) := by
    split_ifs <;> norm_num
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hiff := PrimeShape.support k (2*X) n a₀ (by unfold a₀; norm_num)
  by_cases hne : (PrimeShape.fiber k a₀ (2*X) n).Nonempty
  · have hm := (hiff.mp hne).2.2.2
    by_cases hs : Squarefree n
    · rw [group_eq hi hk hs hne]
      obtain ⟨p,hp⟩ := hne
      have hh := shape_le (i:=i) hk2 (PrimeShape.shapeMem k (2*X) a₀ p (mem_filter.mp hp).1).2
      rw [shape_eq hi hk hp hs] at hh
      have hb : ¬bad X n := fun h => h.1 hs
      simp only [term,hs,hm,hb,ite_false,add_zero,true_and]
      by_cases hl : log n ≤ mid X
      · simp only [hl,not_lt.mpr hl,ite_false,ite_true,false_and,sub_zero]
        split <;> first | exact hh | norm_num
      · simp [hl,lt_of_not_ge hl]
    · have ht : term i n B P = 0 := by simp [term,hs]
      rw [ht,zero_sub,abs_neg]
      by_cases hl : mid X < log n
      · have hb : bad X n := ⟨hs,mid_le hn1 hl hm⟩
        simpa [hb,not_le.mpr hl] using group_le hk2 i X n B P
      · have hg : group k i X n B P = 0 := by
          apply sum_eq_zero
          intro p hp
          simp [part,(mem_filter.mp hp).2,hl]
        rwa [hg,abs_zero]
  · have hg : group k i X n B P = 0 := by simp [group,not_nonempty_iff_eq_empty.mp hne]
    have ht : term i n B P = 0 := by
      unfold term
      split
      next h =>
        by_contra hf
        exact hne (hiff.mpr ⟨hn1,hn2,by rw [hk];exact f_rank hf,h.1.2⟩)
      next => rfl
    rwa [ht,hg,sub_zero,abs_zero]

lemma total_diff {X k i : ℕ} (hi : i ≤ 3) (hk : k = rnk i) (B : ℝ) (P : ℕ → Prop) :
    |Nt i X B P - Tu k i X B P| ≤
    ((Icc 2 (2*X)).filter fun n : ℕ => log n ≤ mid X).card * (8:ℝ) +
    ((Icc 2 (2*X)).filter fun n => bad X n).card * (8:ℝ) := by
  rw [nt_eq,tu_eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n hn => local_diff hi hk hn B P).trans ?_)
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]

end RPM.NT
end

end RPNDiffPart

section RPNCountPart

noncomputable section
open Finset Filter Real
open scoped Classical
namespace RPM.NT

lemma small_card (X : ℕ) :
    (((Icc 2 (2*X)).filter fun n : ℕ => log n ≤ mid X).card:ℝ) ≤ exp (mid X) := by
  apply le_trans _ (Nat.floor_le (exp_pos (mid X)).le)
  apply Nat.cast_le.mpr
  apply le_trans (b := (Icc 1 ⌊exp (mid X)⌋₊).card)
  · apply card_le_card
    intro n hn
    obtain ⟨hn,hl⟩ := mem_filter.mp hn
    have hn1 := (mem_Icc.mp hn).1
    refine mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
    exact (log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega))).mp hl
  · simp

lemma step (X p : ℕ) (hp : 0 < p) :
    ((2*X / (p*p) : ℕ):ℝ) ≤ 4 * (X:ℝ) / p - 4 * (X:ℝ) / ((p+1:ℕ):ℝ) := by
  refine Nat.cast_div_le.trans ?_
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  push_cast
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (X:ℝ) by positivity) (sub_nonneg.mpr hp1)]

lemma bad_card (X : ℕ) :
    (((Icc 2 (2*X)).filter fun n => bad X n).card : ℝ) ≤ 4 * (X:ℝ) / exp (bot X) := by
  let R := ⌈exp (bot X)⌉₊
  let M := 2*X + 1 + R
  let hits (p : ℕ) := (range (2*X).succ).filter fun n => n ≠ 0 ∧ p*p ∣ n
  have hR : 0 < R := Nat.ceil_pos.mpr (exp_pos _)
  have hM : R ≤ M := by unfold M; omega
  have hsub : ((Icc 2 (2*X)).filter fun n => bad X n) ⊆ (Ico R M).biUnion hits := by
    intro n hn
    obtain ⟨hn,hs,hl⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    have hpn : p ∣ n := dvd_trans (dvd_mul_right _ _) hd
    have hpn' := Nat.le_of_dvd (show 0 < n by omega) hpn
    have hrp : R ≤ p := (Nat.ceil_le.mpr hl).trans (Nat.minFac_le_of_dvd hp.two_le hpn)
    exact mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨hrp,by unfold M; omega⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hd⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  let g (p : ℕ) := 4 * (X:ℝ) / p
  apply le_trans (b := ∑ p ∈ Ico R M, (g p - g (p+1)))
  · apply sum_le_sum
    intro p hp
    unfold hits
    rw [Nat.card_multiples']
    exact step X p (hR.trans_le (mem_Ico.mp hp).1)
  · rw [sum_Ico_eq_sub _ hM,sum_range_sub',sum_range_sub',sub_sub_sub_cancel_left]
    apply (sub_le_self _ (show 0 ≤ g M by unfold g; positivity)).trans
    exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) (Nat.le_ceil _)

end RPM.NT
end

end RPNCountPart

section RPNPart

noncomputable section
open Finset Filter Real
open scoped Classical
namespace RPM

lemma NT.small_exp {X : ℕ} (hX : 0 < X) (hl : 0 ≤ log X) :
    exp (mid X) ≤ X * exp (-bot X) := by
  have h : mid X ≤ log X + (-bot X) := by unfold mid bot; linarith
  have he := exp_le_exp.mpr h
  rwa [exp_add,exp_log (show 0 < (X:ℝ) by exact_mod_cast hX)] at he

theorem nat_tuple (n : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ k i : ℕ, i ≤ 3 → k = rnk i →
    ∀ (B : ℝ) (P : ℕ → Prop), |Nt i X B P - Tu k i X B P| ≤ (X:ℝ) / Real.log (X:ℝ)^n := by
  have h := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (exp_saving (1/3000000) (by norm_num) (n+1))
  filter_upwards [h, log_large 40,eventually_gt_atTop (0:ℕ)] with X hs hl hx
  have hl0 : 0 < log X := by linarith
  change log X ^ (n+1) * exp (-(1/3000000) * log X) ≤ 1 at hs
  rw [show -(1/3000000) * log X = -bot X by unfold bot; ring,pow_succ] at hs
  have hs' : 40 * exp (-bot X) * log X ^ n ≤ 1 := by
    calc
      _ ≤ log X * exp (-bot X) * log X ^ n := by gcongr
      _ = log X ^ n * log X * exp (-bot X) := by ring
      _ ≤ 1 := hs
  intro k i hi hk B P
  refine (NT.total_diff hi hk B P).trans ?_
  have hsmall := (NT.small_card X).trans (NT.small_exp hx hl0.le)
  have hbad := NT.bad_card X
  rw [div_eq_mul_inv,← exp_neg] at hbad
  calc
    _ ≤ X * exp (-bot X) * 8 + 4 * X * exp (-bot X) * 8 := by gcongr
    _ ≤ (X:ℝ) / log X ^ n := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = (X:ℝ) * (40 * exp (-bot X) * log X ^ n) := by ring
        _ ≤ (X:ℝ) := mul_le_of_le_one_right (by positivity) hs'

end RPM
end

end RPNPart
