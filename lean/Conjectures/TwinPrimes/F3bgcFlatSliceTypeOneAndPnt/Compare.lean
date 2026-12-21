import Conjectures.TwinPrimes.F3bgcFlatSliceTypeOneAndPnt.Full

/-
SPDX-License-Identifier: Apache-2.0
Comparing the squarefree divisor sums. On the slice the square
condition removes a cube, so both local densities are identical.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace FlatThree

variable {s : Finset R} {p : Pt} {J F d e a : R} {D m n k j i r H : ℕ}

def sqMult (s : Finset R) (J : R) := s.filter fun F => J^2 ∣ F
def mult (s : Finset R) (d : R) := s.filter fun F => d ∣ F
def block (s : Finset R) (D : ℕ) : ℝ :=
  ∑ d ∈ sfM D, mu d * ((mult s d).card : ℝ)

theorem mult_res (s : Finset R) (d : R) : mult s d = residue s d 0 := by
  ext F
  rw [mult,residue,mem_filter,mem_filter,sub_zero]

theorem block_flip (s : Finset R) (D : ℕ) :
    block s D = ∑ F ∈ s, ∑ d ∈ sfM D, if d ∣ F then mu d else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem low_expand (hs : ∀ F ∈ s, F ∈ M n) (D : ℕ) :
    lowPiece s D = ∑ j ∈ range (n/2+1), ∑ J ∈ sfM j, mu J * block (sqMult s J) D := by
  have hh (F : R) (hF : F ∈ s) (d : R) :
      (if d ∣ F then sfFlag F else 0) =
      ∑ j ∈ range (n/2+1), ∑ J ∈ sfM j, if J^2 ∣ F ∧ d ∣ F then mu J else 0 := by
    by_cases h : d ∣ F
    · simp only [h,↓reduceIte,and_true,sf_expand (hs F hF)]
    simp [h]
  have ht (d : R) :
      mu d * (∑ F ∈ s, if d ∣ F then sfFlag F else 0) =
      ∑ j ∈ range (n/2+1), ∑ J ∈ sfM j, mu J * (mu d * (mult (sqMult s J) d).card) := by
    rw [sum_congr rfl (fun F hF => hh F hF d),sum_comm,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mult,sqMult,filter_filter]
    ring
  rw [lowPiece,sum_congr rfl (fun d _ => ht d),sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem flat_mono (n : ℕ) : flat n ⊆ M n := filter_subset _ _

theorem block_small (hs : Small n k) (h : s ⊆ M n) (D : ℕ) :
    |block s D| ≤ (s.card:ℝ) * (3:ℝ)^k := by
  rw [block_flip]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun F hF => ?_
  rw [← sum_filter]
  refine (abs_sum_card _ _ (fun _ _ => mu_le _)).trans ?_
  obtain ⟨hm,hd⟩ := mMem.mp (h hF)
  have hh : ((sfM D).filter fun d => d ∣ F) ⊆ divs F := by
    intro d hd
    obtain ⟨he,hh⟩ := mem_filter.mp hd
    exact (div_mem hm.ne_zero).mpr ⟨(mMem.mp (sfMem.mp he).1).1,hh⟩
  exact_mod_cast (card_le_card hh).trans (hs.div F hm.ne_zero (by omega))

theorem flat_factor (hJ : Squarefree J) (h : J^2 ∣ G p) :
    ∃ q : Pt, G p = J^3*G q := by
  have hy : J ∣ p.2 := by
    apply hJ.isRadical 3
    have hh := wr_dvd h 1
    simpa [wr,deriv_G] using hh
  have hx : J ∣ p.1 := by
    apply hJ.isRadical 3
    have hh := dvd_sub ((dvd_pow_self J (by decide : (2:ℕ) ≠ 0)).trans h)
      (dvd_mul_of_dvd_right (hy.trans (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0))) X)
    rwa [G,add_sub_cancel_right] at hh
  have hc : J ∣ common p := dvd_gcd hx hy
  exact ⟨part J p,(part_G hJ.ne_zero hc).symm⟩

theorem sq_fibre (hJ : J ∈ sfM j) (hF : F ∈ sqMult (flat n) J) :
    3*j ≤ n ∧ ∃ A ∈ flat (n-3*j), J^3*A = F := by
  obtain ⟨hJ,hs⟩ := sfMem.mp hJ
  obtain ⟨hm,hj⟩ := mMem.mp hJ
  obtain ⟨hF,hd⟩ := mem_filter.mp hF
  obtain ⟨hF,hc⟩ := fMem.mp hF
  obtain ⟨p,rfl⟩ := exists_G hc
  obtain ⟨q,he⟩ := flat_factor hs hd
  obtain ⟨hn,hdeg⟩ := mMem.mp hF
  rw [he] at hn hdeg
  have hq := (hm.pow 3).of_mul_monic_left hn
  rw [(hm.pow 3).natDegree_mul hq,natDegree_pow,hj] at hdeg
  exact ⟨by omega,G q,fMem.mpr ⟨mMem.mpr ⟨hq,by omega⟩,G_flat q⟩,he.symm⟩

theorem sq_flat (hJ : J ∈ sfM j) (h : 3*j ≤ n) :
    sqMult (flat n) J = (flat (n-3*j)).image (J^3 * ·) := by
  ext F
  rw [mem_image]
  refine ⟨fun hF => (sq_fibre hJ hF).2,?_⟩
  rintro ⟨A,hA,rfl⟩
  obtain ⟨hA,hc⟩ := fMem.mp hA
  obtain ⟨hm,hj⟩ := mMem.mp (sfMem.mp hJ).1
  refine mem_filter.mpr ⟨fMem.mpr ⟨?_,?_⟩,
    dvd_mul_of_dvd_left (pow_dvd_pow J (by decide)) _⟩
  · have hh : J^3 ∈ M (3*j) := mMem.mpr ⟨hm.pow 3,by rw [natDegree_pow,hj]⟩
    simpa only [Nat.add_sub_of_le h] using mMul hh hA
  · obtain ⟨p,rfl⟩ := exists_G hc
    rw [← G_scale]
    exact G_flat _

theorem sq_full (hJ : J ∈ sfM j) (h : 2*j ≤ n) :
    sqMult (M n) J = (M (n-2*j)).image (J^2 * ·) := by
  obtain ⟨hm,hj⟩ := mMem.mp (sfMem.mp hJ).1
  rw [sqMult,full_mult (hm.pow 2) (by rw [natDegree_pow,hj]; exact h),natDegree_pow,hj]

theorem ok_sub (ho : ok n) (h : 3*j ≤ n) : ok (n-3*j) := by unfold ok at *; omega

theorem size_sub (h : 3*j ≤ n) : size (n-3*j)+2*j = size n := by
  unfold size
  split_ifs <;> omega

theorem size_le (n : ℕ) : size n ≤ n := by unfold size; split <;> omega

def co (n : ℕ) : ℝ := (3:ℝ)^(n-size n)
theorem co_pos (n : ℕ) : 0 < co n := by unfold co; positivity

theorem sq_flat_card (ho : ok n) (hJ : J ∈ sfM j) (h : 2*j ≤ n) :
    co n * ((sqMult (flat n) J).card:ℝ) ≤ 3^(n-2*j) := by
  by_cases h₃ : 3*j ≤ n
  · have hn := (mMem.mp (sfMem.mp hJ).1).1.ne_zero
    have hin : Function.Injective (J^3 * ·) := fun _ _ => mul_left_cancel₀ (pow_ne_zero _ hn)
    rw [sq_flat hJ h₃,card_image_of_injective _ hin,flat_card (ok_sub ho h₃),co]
    push_cast
    rw [← pow_add]
    exact rPow (by have := size_le n; have := size_sub h₃; omega)
  have he : sqMult (flat n) J = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun _ hF => h₃ (sq_fibre hJ hF).1)
  rw [he,card_empty,Nat.cast_zero,mul_zero]
  positivity

theorem sq_full_card (hJ : J ∈ sfM j) (h : 2*j ≤ n) :
    (sqMult (M n) J).card = 3^(n-2*j) := by
  have hn := (mMem.mp (sfMem.mp hJ).1).1.ne_zero
  rw [sq_full hJ h,card_image_of_injective _ (fun _ _ => mul_left_cancel₀ (pow_ne_zero _ hn)),mCard]

def overlap (d J : R) := common (d,J)
def rest (d J : R) := d/overlap d J

theorem overlap_monic (hd : d.Monic) (J : R) : (overlap d J).Monic :=
  common_mon (fun h => hd.ne_zero (congrArg Prod.fst h))

theorem rest_props (hd : d ∈ sfM D) (J : R) :
    rest d J ∈ sfM (D-(overlap d J).natDegree) ∧ overlap d J * rest d J = d := by
  obtain ⟨hd',hs⟩ := sfMem.mp hd
  have hm := (mMem.mp hd').1
  have h₀ := overlap_monic hm J
  have h₁ : overlap d J ∣ d := gcd_dvd_left _ _
  have h₂ := EuclideanDomain.mul_div_cancel' h₀.ne_zero h₁
  exact ⟨sfMem.mpr ⟨mDiv hd' (mMem.mpr ⟨h₀,rfl⟩) h₁,
    Squarefree.squarefree_of_dvd ⟨_,h₂.symm.trans (mul_comm _ _)⟩ hs⟩,h₂⟩

theorem rest_cop (hd : d ∈ sfM D) (hJ : J.Monic) :
    IsCoprime (rest d J) J := by
  have hm := overlap_monic (mMem.mp (sfMem.mp hd).1).1 J
  have h₁ : IsCoprime (rest d J) (J/overlap d J) :=
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hm.ne_zero
  have hh := (sfMem.mp hd).2
  have hs : Squarefree (overlap d J * rest d J) := by rw [(rest_props hd J).2]; exact hh
  have he := ((squarefree_mul_iff.mp hs).1.symm.isCoprime).mul_right h₁
  rwa [(mon_div hJ hm (gcd_dvd_right _ _)).2.1] at he

theorem rest_equiv (hd : d ∈ sfM D) (hJ : J.Monic) (hi : i ≠ 0) (F : R) :
    d ∣ J^i*F ↔ rest d J ∣ F := by
  have ho := (rest_props hd J).2
  constructor
  · intro h
    exact (rest_cop hd hJ).pow_right.dvd_of_dvd_mul_left
      ((show rest d J ∣ d from ⟨_,ho.symm.trans (mul_comm _ _)⟩).trans h)
  · intro h
    have hh : overlap d J ∣ J := gcd_dvd_right _ _
    exact ho ▸ mul_dvd_mul (hh.trans (dvd_pow_self _ hi)) h

theorem mult_image (hd : d ∈ sfM D) (hJ : J.Monic) (hi : i ≠ 0) (s : Finset R) :
    (mult (s.image (J^i * ·)) d).card = (mult s (rest d J)).card := by
  rw [mult,filter_image,card_image_of_injective _
    (fun _ _ => mul_left_cancel₀ (pow_ne_zero _ hJ.ne_zero))]
  congr 1
  ext F
  rw [mult,mem_filter,mem_filter,rest_equiv hd hJ hi F]

def localError (m : ℕ) (e : R) :=
  |((mult (flat m) e).card : ℝ) - (3:ℝ)^(size m-e.natDegree)|

theorem compare_one (hJ : J ∈ sfM j) (hd : d ∈ sfM D)
    (h : 3*j ≤ n) (hh : D ≤ size (n-3*j)) :
    |co n * ((mult (sqMult (flat n) J) d).card : ℝ) -
      ((mult (sqMult (M n) J) d).card : ℝ)| = co n * localError (n-3*j) (rest d J) := by
  have hm := (mMem.mp (sfMem.mp hJ).1).1
  obtain ⟨he,hdeg⟩ := mMem.mp (sfMem.mp (rest_props hd J).1).1
  have hs := size_sub h
  have := size_le n
  have hd' : (rest d J).natDegree ≤ n-2*j := by omega
  rw [sq_flat hJ h,sq_full hJ (by omega),mult_image hd hm (by decide),mult_image hd hm (by decide),
    show (mult (M (n-2*j)) (rest d J)).card = _ from full_count he hd',localError]
  have hpow : ((3^(n-2*j-(rest d J).natDegree) : ℕ) : ℝ) =
      co n * 3^(size (n-3*j)-(rest d J).natDegree) := by
    unfold co
    push_cast
    rw [← pow_add,show n-size n+(size (n-3*j)-(rest d J).natDegree) =
      n-2*j-(rest d J).natDegree by omega]
  rw [hpow,← mul_sub,abs_mul,abs_of_pos (co_pos _)]

theorem Small.shrink (hs : Small n k) (hm : 0 < m) (hh : m ≤ n) : Small m k :=
  ⟨hs.big,hm,(Nat.add_le_add_right hh _).trans hs.poly,
    fun p hp hd => hs.div _ hp (by omega)⟩

theorem local_sum (ho : ok m) (hs : Small m k) (hd : D+300*k ≤ 2*(m/3)) :
    ∑ e ∈ sfM D, localError m e ≤ (3:ℝ)^(size m-10*k) := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (unsigned ho hs hd (fun _ => 0))
  intro e he
  rw [localError,mult_res,(mMem.mp (sfMem.mp he).1).2]

theorem rest_sum (ho : ok m) (hs : Small m k) (hd : D+300*k ≤ 2*(m/3))
    (hJ : J.Monic) (hc : (divs J).card ≤ 3^k) :
    ∑ d ∈ sfM D, localError m (rest d J) ≤ (3:ℝ)^(size m-9*k) := by
  have hmap (d : R) (h : d ∈ sfM D) : overlap d J ∈ divs J :=
    (div_mem hJ.ne_zero).mpr ⟨overlap_monic (mMem.mp (sfMem.mp h).1).1 _,gcd_dvd_right _ _⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^(size m-10*k)) ?_).trans ?_
  · intro a _
    let s := (sfM D).filter fun d => overlap d J = a
    have ht (d : R) (h : d ∈ s) : rest d J ∈ sfM (D-a.natDegree) ∧ a*rest d J = d := by
      obtain ⟨hd,he⟩ := mem_filter.mp h
      rw [← he]
      exact rest_props hd J
    have hi : Set.InjOn (fun d => rest d J) (s : Set R) :=
      fun d h e h' he => (ht d h).2.symm.trans ((congrArg (a * ·) he).trans (ht e h').2)
    have hh : s.image (fun d => rest d J) ⊆ sfM (D-a.natDegree) :=
      image_subset_iff.mpr fun d h => (ht d h).1
    refine le_trans ?_ (local_sum ho hs (D := D-a.natDegree) (by omega))
    refine le_trans (le_of_eq (sum_image (f := localError m) hi).symm) ?_
    exact sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => abs_nonneg _)
  · rw [nsmul_eq_mul]
    have hh : ((divs J).card : ℝ) ≤ 3^k := by exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    rw [← pow_add]
    exact rPow (by have := size_low m; omega)

theorem block_light (ho : ok n) (hs : Small n k) (hn : 100000*k ≤ n) (hD : D ≤ n/2)
    (hJ : J ∈ sfM j) (hj : j < 20*k) :
    |co n * block (sqMult (flat n) J) D - block (sqMult (M n) J) D| ≤ (3:ℝ)^(n-j-9*k) := by
  have hk := hs.big
  have h₃ : 3*j ≤ n := by omega
  have hd : D+300*k ≤ 2*((n-3*j)/3) := by omega
  have hh := size_low (n-3*j)
  have hs' := hs.shrink (m := n-3*j) (by omega) (by omega)
  obtain ⟨hm,hdeg⟩ := mMem.mp (sfMem.mp hJ).1
  have hsum := rest_sum (ok_sub ho h₃) hs' hd hm (hs.div _ hm.ne_zero (by omega))
  rw [block,block,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (le_trans (mul_le_mul_of_nonneg_left hsum (co_pos n).le) ?_))
  · rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mul_left_comm (co n),← mul_sub]
    exact reduce_unit (mu_le _) (compare_one hJ hd h₃ (by omega)).le
  · rw [co,← pow_add]
    exact rPow (by have := size_sub h₃; have := size_le n; omega)

theorem block_heavy (ho : ok n) (hs : Small n k) (D : ℕ)
    (hJ : J ∈ sfM j) (hj : 20*k ≤ j) (h₂ : 2*j ≤ n) :
    |co n * block (sqMult (flat n) J) D - block (sqMult (M n) J) D| ≤ (3:ℝ)^(n-j-9*k) := by
  have ha := block_small hs (show sqMult (flat n) J ⊆ M n from
    (filter_subset _ _).trans (flat_mono n)) D
  have hb := block_small hs (show sqMult (M n) J ⊆ M n from filter_subset _ _) D
  rw [sq_full_card hJ h₂,Nat.cast_pow,Nat.cast_ofNat] at hb
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (co_pos _)]
  have he := mul_le_mul_of_nonneg_left ha (co_pos n).le
  rw [← mul_assoc] at he
  refine (add_le_add (he.trans (mul_le_mul_of_nonneg_right
    (sq_flat_card ho hJ h₂) (by positivity))) hb).trans ?_
  rw [← pow_add]
  exact double_rPow (by have := hs.big; omega)

theorem low_piece_bound (ho : ok n) (hs : Small n k) (hn : 100000*k ≤ n) (hD : D ≤ n/2) :
    |co n * lowPiece (flat n) D - lowPiece (M n) D| ≤ (3:ℝ)^(n-8*k) := by
  rw [low_expand (n := n) (fun _ h => flat_mono _ h),low_expand (n := n) (fun _ h => h),
    mul_sum,← sum_sub_distrib]
  refine abs_sum_bound (i := k) (j := n-9*k) ?_ ?_ (by omega)
  · rw [card_range]
    exact le_trans (by omega) hs.poly
  intro j hj
  have := mem_range.mp hj
  rw [mul_sum,← sum_sub_distrib]
  refine abs_sum_bound ((card_le_card (show sfM j ⊆ M j from filter_subset _ _)).trans (mCard j).le)
    (j := n-j-9*k) ?_ (by omega)
  intro J hJ
  rw [mul_left_comm (co n),← mul_sub]
  refine reduce_unit (mu_le _) ?_
  by_cases h : j < 20*k
  · exact block_light ho hs hn hD hJ h
  · exact block_heavy ho hs D hJ (by omega) (by omega)

theorem low_bound (ho : ok n) (hs : Small n k) (hn : 100000*k ≤ n) :
    |co n * lowTotal n (flat n) - lowTotal n (M n)| ≤ (3:ℝ)^(n-6*k) := by
  rw [lowTotal,lowTotal,mul_sum,← sum_sub_distrib]
  refine abs_sum_bound (i := k) (j := k+(n-8*k)) ?_ ?_ (by omega)
  · rw [card_range]
    exact le_trans (by omega) hs.poly
  intro D hD
  have hd := Nat.le_of_lt_succ (mem_range.mp hD)
  have hdn : (D:ℝ) ≤ n := by exact_mod_cast (show D ≤ n by omega)
  rw [mul_left_comm (co n),← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hdn),pow_add]
  exact mul_le_mul ((sub_le_self _ (Nat.cast_nonneg _)).trans (poly_real hs le_rfl))
    (low_piece_bound ho hs hn hd) (abs_nonneg _) (by positivity)

theorem high_slice (ho : ok n) (hl : Level n D r k H) :
    |highPiece (flat n) D| ≤ (3:ℝ)^(size n-8*k) := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (signed ho hl (fun _ => 0) false))
  refine sum_le_sum fun d _ => reduce_unit (mu_le _) ?_
  rw [← sum_filter,← mult_res]
  exact le_rfl

theorem high_scaled (ho : ok n) (hs : Small n k) (hn : 100000*k ≤ n)
    (hl : ∀ D ≤ n/2, Level n D r k H) :
    |co n * highTotal n (flat n)| ≤ (3:ℝ)^(n-6*k) := by
  have hh : 8*k ≤ size n := by have := size_low n; omega
  rw [abs_mul,abs_of_pos (co_pos n)]
  refine (mul_le_mul_of_nonneg_left (high_bound hs hh
    (fun D hD => high_slice ho (hl D hD))) (co_pos _).le).trans ?_
  rw [co,← pow_add]
  exact rPow (by have := size_le n; omega)

theorem flat_prime (ho : ok n) (hs : Small n k) (hn : 100000*k ≤ n)
    (hl : ∀ D ≤ n/2, Level n D r k H) :
    |(n:ℝ) * (primeSet (flat n)).card - 3^(size n)| ≤ (3:ℝ)^(size n-4*k) := by
  have hp := full_prime hs hn
  have h₁ := low_bound ho hs hn
  have h₂ := high_scaled ho hs hn hl
  have h₃ := high_bound hs (m := n) (by omega) (fun _ => full_high hs hn)
  have he : co n * (3:ℝ)^(size n) = 3^n := by
    rw [co,← pow_add,Nat.sub_add_cancel (size_le n)]
  apply (mul_le_mul_iff_right₀ (co_pos n)).mp
  rw [← abs_of_pos (co_pos n),← abs_mul,abs_of_pos (co_pos n),mul_sub,he,
    prime_identity hs.pos (fun _ h => flat_mono n h),mul_add]
  rw [prime_identity hs.pos (fun _ h => h)] at hp
  have hb : 4*(3:ℝ)^(n-6*k) ≤ co n * (3:ℝ)^(size n-4*k) := by
    rw [co,← pow_add]
    refine le_trans ?_ (rPow (show n-6*k+2 ≤ n-size n+(size n-4*k) by
      have := size_low n; have := size_le n; have := hs.big; omega))
    rw [pow_add]
    linarith [show (0:ℝ) ≤ 3^(n-6*k) by positivity]
  rw [abs_le] at hp h₁ h₂ h₃ ⊢
  constructor <;> linarith

end FlatThree
