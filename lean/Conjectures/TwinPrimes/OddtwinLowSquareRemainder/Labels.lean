import Mathlib
import Conjectures.Goldbach.DswLeastPrimeSignedBand
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Support
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Model

section

section
open OddCarrier OddGoldbach Polynomial Finset Filter
open scoped Classical
noncomputable section
namespace RemainderLift
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
def series (h : Poly) : ℝ :=
  ∏' π : {P : Poly // P.Monic ∧ Irreducible P},
    if π.val ∣ h then (1 - ((𝓺 : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
    else 1 - ((𝓺 : ℝ) ^ π.val.natDegree - 1)⁻¹ ^ 2
def vec (n : ℕ) (x : Fin n → 𝓚) : Poly :=
  ∑ i : Fin n, C (x i) * X ^ i.val
def y (κ : ℝ) (n : ℕ) := min ⌊κ * n⌋₊ (n-1)
def four (b : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
def L (c : ℝ) (n : ℕ) := RemainderModel.low c n
def signed (c : ℝ) (n : ℕ) (m : Multiset ℕ) := (-1:ℝ)^m.card * RoughDecay.W c n m
def emp (κ : ℝ) (n : ℕ) (s : 𝓚ˣ) (h : Poly) (f g : Multiset ℕ → ℝ) :=
  (n:ℝ)^2 / ((𝓺:ℝ)^n * series h) * ∑ x : Fin n → 𝓚,
    let A := X^n + vec n x
    let B := C (s:𝓚)*A+h
    if B.Monic ∧ B.natDegree=n ∧ Squarefree (A*B) ∧
        (∀ j ∈ DswLeastPrime.degType A, y κ n < j) ∧ (∀ j ∈ DswLeastPrime.degType B, y κ n < j)
    then f (DswLeastPrime.degType A) * g (DswLeastPrime.degType B) else 0
end RemainderLift
end
end
end

section

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul
  squarefree_iff_nodup_normalizedFactors)

theorem degType_sum {G : Poly} (hG : G.Monic) : (degType G).sum = G.natDegree := by
  have h := congrArg Polynomial.natDegree (monic_factorization hG)
  rw [natDegree_multiset_prod_of_monic _ (fun _ hP => factor_monic hP)] at h
  exact h

theorem liftMark {l r : ℝ} {y n : ℕ} {h G : Poly} (hn : 0 < n) (hr : r < 1/2)
    (hG : G ∈ monics n) (hsq : Squarefree G) (hrough : OddGoldbach.rough y G)
    (hcop : IsCoprime G h) (w : Multiset ℕ → ℝ)
    (hw : ∀ m, w m ≠ 0 → (m.sum:ℝ)/n ∈ Set.Icc l r) :
    (-1:ℝ)^(degType G).card * RemainderLift.tr w (degType G) =
      ∑ u' ∈ degRange l r n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
        w (degType D) * OddGoldbach.μ (G /ₘ D) := by
  obtain ⟨hGm, hGd⟩ := mem_monics.mp hG
  let A := (dswUpto n).filter (fun D => D ∣ G)
  have hval : (factors G).val = normalizedFactors G := by
    unfold factors
    rw [Multiset.toFinset_val, ((squarefree_iff_nodup_normalizedFactors hGm.ne_zero).mp hsq).dedup]
  have hsum : (-1:ℝ)^(degType G).card * RemainderLift.tr w (degType G) =
      ∑ D ∈ A, w (degType D) * OddGoldbach.μ (G /ₘ D) := by
    have ht := RemainderLift.tr_as Polynomial.natDegree (factors G) w
    rw [hval] at ht
    change RemainderLift.tr w (degType G) = _ at ht
    rw [ht, mul_sum]
    have div (T : Finset Poly) (hT : T ∈ (factors G).powerset) : T.val.prod ∣ G := by
      have hle : T.val ≤ normalizedFactors G := by
        rw [← hval]
        exact (Multiset.le_iff_subset T.nodup).mpr (mem_powerset.mp hT)
      exact (Multiset.prod_dvd_prod_of_le hle).trans (monic_factorization hGm).dvd
    refine sum_bij (fun T _ => T.val.prod) ?_ ?_ ?_ ?_
    · intro T ht
      have hd := div T ht
      refine mem_filter.mpr ⟨mem_dswUpto_iff.mpr ⟨factor_choice_monic (mem_powerset.mp ht),?_⟩,hd⟩
      exact (natDegree_le_of_dvd hd hGm.ne_zero).trans hGd.le
    · intro T ht V hv he
      have e := congrArg normalizedFactors he
      rw [factor_choice (mem_powerset.mp ht),factor_choice (mem_powerset.mp hv)] at e
      exact Finset.val_injective e
    · intro D hd
      obtain ⟨hm,hdv⟩ := mem_filter.mp hd
      have hdm := (mem_dswUpto_iff.mp hm).1
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hdm.ne_zero hGm.ne_zero).mp hdv
      have hsub : factors D ⊆ factors G :=
        fun _ hp => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
      refine ⟨factors D,mem_powerset.mpr hsub,?_⟩
      have hd' := (squarefree_iff_nodup_normalizedFactors hdm.ne_zero).mp
        (Squarefree.squarefree_of_dvd hdv hsq)
      unfold factors
      rw [Multiset.toFinset_val,hd'.dedup,monic_factorization hdm]
    · intro T ht
      have htm := factor_choice_monic (mem_powerset.mp ht)
      obtain ⟨Y,hY⟩ := div T ht
      have hy : G /ₘ T.val.prod = Y := by rw [hY,mul_divByMonic_cancel_left Y htm]
      have hym : Y.Monic := htm.of_mul_monic_left (hY ▸ hGm)
      have hsqy : Squarefree Y := Squarefree.squarefree_of_dvd
        ⟨T.val.prod, by rw [mul_comm, ← hY]⟩ hsq
      have hnodup := (squarefree_iff_nodup_normalizedFactors hym.ne_zero).mp hsqy
      have hc : (degType G).card = (normalizedFactors Y).card + T.card := by
        unfold degType
        rw [Multiset.card_map,hY,normalizedFactors_mul htm.ne_zero hym.ne_zero,
          factor_choice (mem_powerset.mp ht),Multiset.card_add,add_comm]
        all_goals rfl
      rw [hy,hc,pow_add]
      unfold OddGoldbach.μ degType
      rw [if_pos hnodup,factor_choice (mem_powerset.mp ht)]
      have hs : (-1:ℝ)^T.card * (-1:ℝ)^T.card = 1 := by rw [← mul_pow]; norm_num
      linear_combination ((-1:ℝ)^(normalizedFactors Y).card * w (T.val.map Polynomial.natDegree)) * hs
  rw [hsum]
  set T := (dswUpto n).filter fun D =>
    D ∣ G ∧ l * (n : ℝ) ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * (n : ℝ)
  have hmaps : ∀ D ∈ T, D.natDegree ∈ degRange l r n := by
    intro D hD
    obtain ⟨hDup, _, hlo, hhi⟩ := mem_filter.mp hD
    obtain ⟨_, hDdeg⟩ := mem_dswUpto_iff.mp hDup
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hlo, hhi⟩
  have hfib : ∀ u' ∈ degRange l r n,
      T.filter (fun D => D.natDegree = u') = (Slice.marks y u' h).filter (· ∣ G) := by
    intro u' hu'
    obtain ⟨hu'r, hlo, hhi⟩ := mem_filter.mp hu'
    ext D
    simp only [T, Slice.marks, Pattern.Degree.mem_modelSet, mem_filter, mem_dswUpto_iff]
    constructor
    · rintro ⟨⟨⟨hDm, _⟩, hDdvd, _, _⟩, hDdeg⟩
      have hDr : OddGoldbach.rough y D := fun P hP hPD => hrough P hP (hPD.trans hDdvd)
      have hDsq : Squarefree D := Squarefree.squarefree_of_dvd hDdvd hsq
      have hDnodup : (normalizedFactors D).Nodup :=
        (squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp hDsq
      have hDcop : IsCoprime D h := hcop.of_isCoprime_of_dvd_left hDdvd
      exact ⟨⟨⟨hDm, hDdeg, hDr, hDnodup⟩, hDcop⟩, hDdvd⟩
    · rintro ⟨⟨⟨hDm, hDdeg, _, _⟩, _⟩, hDdvd⟩
      have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp hu'r)
      exact ⟨⟨⟨hDm, by omega⟩, hDdvd, by rwa [hDdeg], by rwa [hDdeg]⟩, hDdeg⟩
  have hsub : T ⊆ A := by
    intro D hd
    obtain ⟨ha,hb,_,_⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨ha,hb⟩
  have hz : ∀ D ∈ A, D ∉ T → w (degType D) * OddGoldbach.μ (G /ₘ D) = 0 := by
    intro D hd hnT
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    have hm := (mem_dswUpto_iff.mp ha).1
    by_cases he : w (degType D) = 0
    · rw [he,zero_mul]
    have hI := hw (degType D) he
    rw [degType_sum hm] at hI
    have hn' : 0 < (n:ℝ) := by positivity
    exact False.elim (hnT (mem_filter.mpr ⟨ha,hb,(le_div_iff₀ hn').mp hI.1,
      (div_le_iff₀ hn').mp hI.2⟩))
  rw [← sum_subset hsub hz,← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro u' hu'
  rw [hfib u' hu']

end
end DswLeastPrime
end
end

section
section
open Finset TPLowSq
open scoped Classical
noncomputable section
namespace RemainderLift

lemma signed_W (c : ℝ) (n : ℕ) (m : Multiset ℕ) :
    signed c n m = (-1:ℝ)^m.card * W c n m := by
  have he := W_as (len m) univ n c
  rw [stored] at he
  unfold signed
  rw [he]
  all_goals rfl

lemma L_tr (c : ℝ) (n : ℕ) (m : Multiset ℕ) :
    L c n m = (-1:ℝ)^m.card * tr (band c n) m := by
  let U := (univ : Finset ↥(marks m))
  have ht := tr_alt (len m) U (band c n)
  have hs : U.val.map (len m) = m := stored m
  have hc := congrArg Multiset.card hs
  rw [Multiset.card_map] at hc
  change U.card = m.card at hc
  rw [hs] at ht
  rw [ht,← hc,← mul_assoc,← mul_pow]
  rw [show (-1:ℝ)*(-1) = 1 by norm_num, one_pow,one_mul]
  have hu : U.powerset = univ := by ext T; simp only [U,mem_powerset,subset_univ,mem_univ]
  rw [hu]
  unfold L RemainderModel.low
  apply sum_congr rfl
  intro T _
  have he : Tᶜ.card = U.card - T.card := by
    rw [Finset.compl_eq_univ_sdiff,card_sdiff_of_subset (subset_univ T)]
  have hw : (∑ x ∈ T, (x.1.1:ℝ) / n) = ((T.val.map (len m)).sum:ℝ) / n := by
    rw [← sum_div, ← Nat.cast_sum]
    all_goals rfl
  simp only [hw,he,band]
  split
  next h =>
    have h' := h.2
    rw [if_neg (by linarith),one_mul,mul_comm]
  next => rw [mul_zero]

lemma tr_bound (c : ℝ) (hc : 0<c) (n : ℕ) (m : Multiset ℕ) (hm : m.sum ≤ n) :
    |tr (W c n) m| ≤ (1+c)*8^m.card := by
  let U := (univ : Finset ↥(marks m))
  let d := len m
  let f := fun i => (d i:ℝ) / n
  have hf (i) : 0 ≤ f i := by unfold f; positivity
  have hs : U.val.map d = m := stored m
  have hc' := congrArg Multiset.card hs
  rw [Multiset.card_map] at hc'
  change U.card = m.card at hc'
  have hmass : (∑ x ∈ U, f x) ≤ 1 := by
    have e : (∑ x ∈ U, f x) = (m.sum:ℝ)/n := by
      unfold f
      rw [← sum_div,← Nat.cast_sum]
      exact congrArg (fun k : Multiset ℕ => (k.sum:ℝ)/n) hs
    rw [e]
    exact div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  have ha (V : Finset ↥(marks m)) : (LowSquareSupport.alt f V)^2 ≤ 4^m.card := by
    have h : |LowSquareSupport.alt f V| ≤ (2:ℝ)^m.card := by
      unfold LowSquareSupport.alt
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _T ∈ V.powerset, (1:ℝ) := by
          apply sum_le_sum
          intro T _
          rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
            abs_of_nonneg (by positivity)]
          exact min_le_left _ _
        _ = (2:ℝ)^V.card := by simp
        _ ≤ _ := by
          rw [← hc']
          exact pow_le_pow_right₀ (by norm_num) (card_le_card (subset_univ V))
    calc
      _ = |LowSquareSupport.alt f V|^2 := (sq_abs _).symm
      _ ≤ ((2:ℝ)^m.card)^2 := by gcongr
      _ = _ := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
  have hv (V : Finset ↥(marks m)) :
      |W c n (V.val.map d)| ≤ (1+c)*4^m.card := by
    rw [W_as]
    change |c * (LowSquareSupport.alt f V)^2 +
      ∑ i ∈ V, if f i ≤ 24/1000 then f i * (LowSquareSupport.alt f (V.erase i))^2 else 0| ≤ _
    have hsum : (∑ i ∈ V, if f i ≤ 24/1000 then f i * (LowSquareSupport.alt f (V.erase i))^2 else 0)
        ≤ (4:ℝ)^m.card := by
      calc
        _ ≤ ∑ i ∈ V, f i * 4^m.card := by
          apply sum_le_sum
          intro i _
          split
          · exact mul_le_mul_of_nonneg_left (ha _) (hf i)
          · exact mul_nonneg (hf i) (by positivity)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left (by positivity)
            ((sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun i _ _ => hf i)).trans hmass)
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hc.le (sq_nonneg _))
      (sum_nonneg (fun i _ => by split; exact mul_nonneg (hf i) (sq_nonneg _); exact le_rfl)))]
    rw [add_mul,one_mul,add_comm ((4:ℝ)^m.card)]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha V) hc.le) hsum
  have he := tr_as d U (W c n)
  rw [hs] at he
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _V ∈ U.powerset, (1+c)*4^m.card := by
      apply sum_le_sum
      intro V _
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact hv V
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset,hc']
      push_cast
      rw [mul_left_comm,← mul_pow]
      norm_num

end RemainderLift
end
end
end

section
open Finset Filter DswLeastPrime.Weighted
open scoped Classical
noncomputable section
namespace RemainderLift

def comp (c : ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if 24/1000 < (m.sum:ℝ)/n ∧ m.sum ≤ n ∧ m.card ≤ ⌊1/κ⌋₊
  then tr (W c n) m / ((1+c)*scale κ) else 0

lemma comp_bound {c : ℝ} (hc : 0 < c) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |comp c κ n m| ≤ 1 ∧ |comp c κ n m| ≤ (8:ℝ)^m.card / scale κ := by
  have sk := scale_pos κ
  unfold comp
  split
  next h =>
    rw [abs_div,abs_of_pos (by positivity : 0 < (1+c)*scale κ)]
    have h2 : |tr (W c n) m| / ((1+c)*scale κ) ≤ (8:ℝ)^m.card / scale κ := by
      rw [div_le_div_iff₀ (by positivity) sk]
      exact (mul_le_mul_of_nonneg_right (tr_bound c hc n m h.2.1) sk.le).trans_eq (by ring)
    exact ⟨h2.trans (div_le_one_of_le₀ (by unfold scale; exact pow_le_pow_right₀ (by norm_num) h.2.2) sk.le),h2⟩
  · rw [abs_zero]
    constructor <;> positivity

lemma comp_supp (c κ : ℝ) (n : ℕ) (m : Multiset ℕ) (h : comp c κ n m ≠ 0) :
    (m.sum:ℝ)/n ∈ Set.Icc (24/1000:ℝ) (184/1000) := by
  unfold comp at h
  split at h
  next ht =>
    refine ⟨ht.1.le,?_⟩
    by_contra! hh
    rw [W_high c n m hh,zero_div] at h
    exact h rfl
  · contradiction

def line (c : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if 24/1000 < (m.sum:ℝ)/n ∧ (m.sum:ℝ)/n < 6/25 then (m.sum:ℝ)/n - c else 0

lemma line_split (c κ : ℝ) (hc : 0 < c) (n : ℕ) (m : Multiset ℕ)
    (hm : m.sum ≤ n) (hk : m.card ≤ ⌊1/κ⌋₊) :
    L c n m + signed c n m = (-1:ℝ)^m.card *
        (tr (line c n) m + (1+c)*scale κ * tr (comp c κ n) m) := by
  rw [L_tr,signed_W,← mul_add,← centered]
  congr 1
  have sk := scale_pos κ
  have eq (f : Multiset ℕ → ℝ) :
      tr f m = ∑ V ∈ (univ : Finset ↥(TPLowSq.marks m)).powerset, (-1:ℝ)^V.card *
        f (V.val.map (TPLowSq.len m)) := by
    simpa only [TPLowSq.stored] using tr_as (TPLowSq.len m) univ f
  rw [eq,eq (line c n),eq (comp c κ n),mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro V hV
  let T := V.val.map (TPLowSq.len m)
  have ht : T ≤ m := by
    calc
      _ ≤ (univ : Finset ↥(TPLowSq.marks m)).val.map (TPLowSq.len m) :=
        Multiset.map_le_map (Finset.val_le_iff.mpr (mem_powerset.mp hV))
      _ = m := TPLowSq.stored m
  have h1 : T.sum ≤ n := by
    obtain ⟨s, hs⟩ := exists_add_of_le ht
    have e := congrArg Multiset.sum hs
    rw [Multiset.sum_add] at e
    omega
  have h2 := (Multiset.card_le_card ht).trans hk
  by_cases h : 24/1000 < (T.sum:ℝ)/n
  · have hb : line c n T = band c n T := by
      by_cases hl : (T.sum:ℝ)/n < 6/25
      · rw [line,band,if_pos (And.intro h hl),if_pos (show (T.sum:ℝ)/n ∈ Set.Ico (0:ℝ) (6/25)
          from ⟨by positivity,hl⟩)]
      · unfold line band
        rw [if_neg (show ¬ (24/1000 < (T.sum:ℝ)/n ∧ (T.sum:ℝ)/n < 6/25)
          from fun h' => hl h'.2),if_neg (show (T.sum:ℝ)/n ∉ Set.Ico (0:ℝ) (6/25)
          from fun h' => hl h'.2)]
    rw [hb,comp,if_pos ⟨h,h1,h2⟩,rem]
    field_simp <;> ring
  · have hl : line c n T = 0 := if_neg (fun hh => h hh.1)
    have hv : comp c κ n T = 0 := if_neg (fun hh => h hh.1)
    rw [rem_low c hc n T (le_of_not_gt h),hl,hv]
    ring

lemma four_le (b : ℝ) (n : ℕ) (m : Multiset ℕ) : |four b n m| ≤ 1 := by
  unfold four
  split <;> norm_num

lemma smallprime (b : ℝ) (n : ℕ) (hn : 0 < n) (m : Multiset ℕ)
    (hm : m.sum = n) (hf : four b n m ≠ 0) :
    ∃ j ∈ m, (j:ℝ) < (251/1000:ℝ)*n := by
  unfold four at hf
  split at hf
  next ha =>
    by_contra! h
    let U := (univ : Finset ↥(TPLowSq.marks m))
    have hv : U.val.map (TPLowSq.len m) = m := TPLowSq.stored m
    have hc := congrArg Multiset.card hv
    rw [Multiset.card_map,ha.1] at hc
    have hl : ∑ _i ∈ U, (251/1000:ℝ)*n ≤ ∑ i ∈ U, (TPLowSq.len m i:ℝ) := by
      have mem : ∀ a ∈ U.val.map (TPLowSq.len m), a ∈ m := by
        rw [hv]
        exact fun _ ha => ha
      exact sum_le_sum fun i hi => h _ (mem _ (Multiset.mem_map_of_mem (TPLowSq.len m)
        (show i ∈ U.val from hi)))
    have he : ∑ i ∈ U, TPLowSq.len m i = n := (congrArg Multiset.sum hv).trans hm
    rw [sum_const,nsmul_eq_mul,show U.card = 4 from hc,← Nat.cast_sum,he] at hl
    norm_num at hl
    linarith [show (0:ℝ) < n by positivity]
  · contradiction
end RemainderLift
end
end

section
section
open OddCarrier OddGoldbach Polynomial Finset Filter DswLeastPrime DswCartierPellet
open scoped Classical
noncomputable section
namespace RemainderLift
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

def lo (n i : ℕ) : ℝ :=
  (max (⌊(24/1000:ℝ)*n⌋₊ + 1) (i+1) : ℕ) / (n:ℝ)
def hi (n : ℕ) : ℝ :=
  (⌈(6/25:ℝ)*n⌉₊ - 1 : ℕ) / (n:ℝ)

lemma lo_ge (n i : ℕ) (hn : 0 < n) : (24/1000:ℝ) ≤ lo n i := by
  unfold lo
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Nat.cast_le.mpr (le_max_left _ _))
  push_cast
  exact (Nat.lt_floor_add_one _).le

lemma hi_le (n : ℕ) (hn : 0 < n) : hi n ≤ (24/100:ℝ) := by
  unfold hi
  have ht : (0:ℝ) < 6/25*n := by positivity
  have hp : 0 < ⌈(6/25:ℝ)*n⌉₊ := Nat.ceil_pos.mpr ht
  have hh : ((⌈(6/25:ℝ)*n⌉₊-1 : ℕ):ℝ) < 6/25*n :=
    Nat.lt_ceil.mp (by omega)
  rw [div_le_iff₀ (by positivity)]
  linarith

def box (n i : ℕ) (m : Multiset ℕ) : ℝ :=
  if (m.sum:ℝ)/n ∈ Set.Icc (lo n i) (hi n) then 1 else 0

lemma box_eq (n i : ℕ) (hn : 0 < n) (m : Multiset ℕ) :
    box n i m = if 24/1000 < (m.sum:ℝ)/n ∧ (m.sum:ℝ)/n < 6/25 ∧ i < m.sum then 1 else 0 := by
  have hn' : (0:ℝ) < n := by positivity
  have hl : 24/1000 < (m.sum:ℝ)/n ↔ ⌊(24/1000:ℝ)*n⌋₊ < m.sum := by
    rw [lt_div_iff₀ hn', Nat.floor_lt (by positivity)]
  have hh : (m.sum:ℝ)/n < 6/25 ↔ m.sum < ⌈(6/25:ℝ)*n⌉₊ := by
    rw [div_lt_iff₀ hn',Nat.lt_ceil]
  have hp : 0 < ⌈(6/25:ℝ)*n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have he : (m.sum:ℝ)/n ∈ Set.Icc (lo n i) (hi n) ↔
      24/1000 < (m.sum:ℝ)/n ∧ (m.sum:ℝ)/n < 6/25 ∧ i < m.sum := by
    rw [Set.mem_Icc,lo,hi,div_le_div_iff_of_pos_right hn',div_le_div_iff_of_pos_right hn',
      Nat.cast_le,Nat.cast_le,hl,hh]
    omega
  simp only [box,he]

lemma line_sum (n : ℕ) (hn : 0 < n) (c : ℝ) (m : Multiset ℕ) :
    line c n m = (∑ i ∈ range n, box n i m) / n - c * box n 0 m := by
  by_cases h : 24/1000 < (m.sum:ℝ)/n ∧ (m.sum:ℝ)/n < 6/25
  · have hp : 0 < m.sum := by
      by_contra! hi
      have e : m.sum = 0 := by omega
      have ht := h.1
      rw [e] at ht
      norm_num at ht
    have hs : m.sum ≤ n := by
      have hlt := (div_lt_iff₀ (show (0:ℝ)<n by positivity)).mp h.2
      exact_mod_cast (show (m.sum:ℝ) ≤ (n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have eq : (range n).filter (fun i => i < m.sum) = range m.sum := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    simp only [line,if_pos h,box_eq n _ hn,h.1,h.2,true_and,if_pos hp,mul_one]
    rw [← sum_filter,eq]
    simp
  · have hz (i) : box n i m = 0 := by
      rw [box_eq n i hn,if_neg (fun ht => h ⟨ht.1,ht.2.1⟩)]
    rw [line,if_neg h]
    simp only [hz,sum_const_zero,zero_div,mul_zero,sub_zero]

lemma box_mark {y n : ℕ} {h G : Poly} (hn : 0 < n) (hG : G ∈ monics n)
    (hsq : Squarefree G) (hrough : OddGoldbach.rough y G) (hcop : IsCoprime G h)
    (i : ℕ) :
    (-1:ℝ)^(degType G).card * tr (box n i) (degType G) = Z_real (lo n i) (hi n) n G := by
  have hr : hi n < 1/2 := by linarith [hi_le n hn]
  have hs (m : Multiset ℕ) (hm : box n i m ≠ 0) :
      (m.sum:ℝ)/n ∈ Set.Icc (lo n i) (hi n) := by
    by_contra hx
    exact hm (if_neg hx)
  rw [liftMark hn hr hG hsq hrough hcop (box n i) hs,
    Z_real_eq_sum_marks hn hr hG hsq hrough hcop]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro D hd
  obtain ⟨hdm,hdd⟩ := OddGoldbach.Critical.Slice.marks_monic (mem_filter.mp hd).1
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hj
  have he : ((degType D).sum:ℝ)/n ∈ Set.Icc (lo n i) (hi n) := by
    rw [degType_sum hdm,hdd]
    exact ⟨(le_div_iff₀ (by positivity)).mpr hl,(div_le_iff₀ (by positivity)).mpr hu⟩
  rw [box,if_pos he,one_mul]

lemma line_eq {y n : ℕ} {h G : Poly} (hn : 0 < n) (hG : G ∈ monics n)
    (hsq : Squarefree G) (hrough : OddGoldbach.rough y G) (hcop : IsCoprime G h) (c : ℝ) :
    (-1:ℝ)^(degType G).card * tr (line c n) (degType G) =
      (∑ i ∈ range n, Z_real (lo n i) (hi n) n G) / n - c * Z_real (lo n 0) (hi n) n G := by
  have hb := box_mark hn hG hsq hrough hcop
  simp_rw [← hb]
  let m := degType G
  let U := (univ : Finset ↥(TPLowSq.marks m))
  have ht (f : Multiset ℕ → ℝ) : tr f (degType G) =
      ∑ T ∈ U.powerset, (-1:ℝ)^T.card * f (T.val.map (TPLowSq.len m)) := by
    rw [← tr_as]
    exact congrArg (tr f) (TPLowSq.stored m).symm
  simp only [ht,mul_sum]
  rw [sum_comm (s := range n),Finset.sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  rw [line_sum n hn,← mul_sum,← mul_sum]
  ring

end RemainderLift
end
end
end

