import Mathlib

/-! # Uniform quantitative stability after erasing one cut

Normalize the difference by its mass in absolute value. Scale the sum by the
minimum size one wants to detect. Only clipped coordinates of this second
vector are compact. On their positive limit support, a right inverse corrects
the small residual of the finitely many active measurements exactly.
Outside that support discarded coordinates tend to zero. The resulting
kernel vector either contradicts regularity, or can be perturbed in both
directions to contradict recovery. Conversely a singular direction can be
realized on the simplex by adding a common absolute-value correction.
-/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace StableCuts
variable {D U E S : Finset ℕ} {H J : Finset (Finset ℕ)} {a t : ℝ} {strong : Bool}


abbrev Vec := ℕ → ℝ
def good (D : Finset ℕ) (p : Vec) :=
  (∀ x ∈ D, 0 ≤ p x) ∧ 3 ≤ (D.filter fun x => 0 < p x).card
def input (D : Finset ℕ) (a : ℝ) (w : Vec) :=
  good D w ∧ (∑ x ∈ D, w x) = 1 ∧ 3 ≤ (D.filter fun x => a ≤ w x).card
def N (D : Finset ℕ) (z : Vec) := ∑ i ∈ D, |z i|
def mass (D : Finset ℕ) : Vec →ₗ[ℝ] ℝ where
  toFun p := ∑ i ∈ D, p i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' t x := by simp [mul_sum]

def L (D U : Finset ℕ) : Vec →ₗ[ℝ] ℝ where
  toFun p := ∑ i ∈ D, if i ∈ U then -p i else p i
  map_add' x y := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' t x := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> ring

def cp (D : Finset ℕ) : Vec →ₗ[ℝ] Vec where
  toFun p i := if i ∈ D then p i else 0
  map_add' x y := by ext i; by_cases hi : i ∈ D <;> simp [hi]
  map_smul' t x := by ext i; by_cases hi : i ∈ D <;> simp [hi]

def Robust (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ∀ E ∈ H, ∀ w v, good D w → good D v →
    (∀ U ∈ H.erase E, L D U w ^2 = L D U v ^2) → ∀ i ∈ D, w i = v i
def Kill (D : Finset ℕ) (J : Finset (Finset ℕ)) (p z : Vec) :=
  ∀ U ∈ J, L D U p ≠ 0 → L D U z = 0
def Reg (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ∀ E ∈ H, ∀ p z, good D p → mass D p = 1 → mass D z = 0 →
    Kill D (H.erase E) p z → ∀ i ∈ D, z i = 0
def Block (D : Finset ℕ) (J : Finset (Finset ℕ)) (strong : Bool) :=
  ∀ p z, good D p → mass D z = 0 → N D z = 1 →
    (strong = false → ∀ i ∈ D, z i ≠ 0 → 0 < p i) → Kill D J p z → False

lemma L_le (D U : Finset ℕ) (z : Vec) : |L D U z| ≤ N D z := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  split <;> simp

lemma N_pos {z : Vec} (h : ∃ i ∈ D, z i ≠ 0) : 0 < N D z := by
  obtain ⟨i,hi,hn⟩ := h
  exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i,hi,abs_pos.mpr hn⟩

lemma N_zero {z : Vec} (h : ∀ i ∈ D, z i = 0) : N D z = 0 :=
  sum_eq_zero (fun i hi => by rw [h i hi,abs_zero])

lemma Nscale (D : Finset ℕ) (z : Vec) {t : ℝ} (ht : 0 ≤ t) :
    N D (t • z) = t * N D z := by simp [N,abs_mul,abs_of_nonneg ht,mul_sum]


def A (D S : Finset ℕ) (J : Finset (Finset ℕ)) : Vec →ₗ[ℝ] (↥J → ℝ) :=
  LinearMap.pi (fun U : ↥J => (L D U.val).comp (cp S))

lemma correction (p : ℕ → Vec)
    (hl : ∀ U ∈ J, Tendsto (fun n => L D U (cp S (p n))) atTop (𝓝 0)) :
    ∃ w : ℕ → Vec, (∀ i, Tendsto (fun n => w n i) atTop (𝓝 0)) ∧
      ∀ n, ∀ U ∈ J, L D U (cp S (p n - w n)) = 0 := by
  let T := A D S J
  obtain ⟨R,hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hzero : Tendsto (fun n => T.rangeRestrict (p n)) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng,tendsto_pi_nhds]
    intro U
    exact hl U U.property
  have hc := R.continuous_of_finiteDimensional
  refine ⟨fun n => R (T.rangeRestrict (p n)),?_,?_⟩
  · have hv := (hc.tendsto 0).comp hzero
    rw [map_zero, tendsto_pi_nhds] at hv
    exact hv
  · intro n U hu
    have he : T.rangeRestrict (p n - R (T.rangeRestrict (p n))) = 0 := by
      rw [map_sub,← LinearMap.comp_apply,hR,LinearMap.id_apply,sub_self]
    exact congrFun (congrArg Subtype.val he) (⟨U,hu⟩ : ↥J)

lemma pad (D : Finset ℕ) (z : Vec) (i : ℕ) :
    cp D z i = if i ∈ D then z i else 0 := rfl

lemma Ltend (p : ℕ → Vec) (q : Vec)
    (hp : ∀ i ∈ D, Tendsto (fun n => p n i) atTop (𝓝 (q i))) (U : Finset ℕ) :
    Tendsto (fun n => L D U (p n)) atTop (𝓝 (L D U q)) := by
  change Tendsto (fun n => ∑ i ∈ D, if i ∈ U then -p n i else p n i) atTop
    (𝓝 (∑ i ∈ D, if i ∈ U then -q i else q i))
  apply tendsto_finsetSum
  intro i hi
  by_cases h : i ∈ U
  · simpa only [h,ite_true] using (hp i hi).neg
  · simpa only [h,ite_false] using hp i hi


lemma liftPositive (Y : ℕ → Vec) (b : Vec)
    (hn : ∀ i ∈ D, 0 ≤ b i)
    (hy : ∀ i ∈ D, Tendsto (fun n => min 1 (Y n i)) atTop (𝓝 (b i)))
    (hl : ∀ U ∈ J, Tendsto (fun n => L D U (Y n)) atTop (𝓝 0)) :
    ∃ p : Vec, (∀ i ∈ D, 0 ≤ p i) ∧ (∀ i ∈ D, 0 < b i → 0 < p i) ∧
      ∀ U ∈ J, L D U p = 0 := by
  let S := D.filter (fun i => 0 < b i)
  have tail (i : ℕ) (hi : i ∈ D) :
      Tendsto (fun n => (Y n - cp S (Y n)) i) atTop (𝓝 ((0:Vec) i)) := by
    by_cases hs : i ∈ S
    · simp [pad,hs]
    have hb : b i = 0 := by
      simp only [S,mem_filter,hi,true_and,not_lt] at hs
      exact le_antisymm hs (hn i hi)
    have ht := hy i hi
    rw [hb] at ht
    apply ht.congr'
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hx
    have hx' : Y n i < 1 := (min_lt_iff.mp hx).resolve_left (lt_irrefl _)
    simp [pad,hs,hx'.le]
  have hy' (U : Finset ℕ) (hu : U ∈ J) :
      Tendsto (fun n => L D U (cp S (Y n))) atTop (𝓝 0) := by
    have hh := Ltend _ _ tail U
    simp only [map_zero,map_sub] at hh
    simpa only [sub_sub_cancel,sub_zero] using (hl U hu).sub hh
  obtain ⟨w,hw,hk⟩ := correction Y hy'
  have hh : ∀ᶠ n in atTop, ∀ i ∈ S, w n i < Y n i := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨hd,hb⟩ := mem_filter.mp hi
    have he := ((hy i hd).sub (hw i)).eventually (lt_mem_nhds (by linarith : 0 < b i - 0))
    filter_upwards [he] with n hx
    exact (sub_pos.mp hx).trans_le (min_le_right _ _)
  obtain ⟨n,h⟩ := hh.exists
  refine ⟨cp S (Y n - w n),?_,?_,hk n⟩
  · intro i _
    rw [pad]
    split
    next hs => exact sub_nonneg.mpr (h i hs).le
    next => exact le_rfl
  · intro i hi hb
    have hs : i ∈ S := mem_filter.mpr ⟨hi,hb⟩
    rw [pad,ite_eq_left hs]
    exact sub_pos.mpr (h i hs)


def Valid (D : Finset ℕ) (strong : Bool) (p z : Vec) :=
  (∀ i ∈ D, 0 ≤ p i) ∧ 3 ≤ (D.filter (fun i => 1 ≤ p i)).card ∧
  mass D z = 0 ∧ N D z = 1 ∧ (strong = false → ∀ i ∈ D, |z i| ≤ p i)

lemma capCompact (Y Z : ℕ → Vec) (hv : ∀ n, Valid D strong (Y n) (Z n)) :
    ∃ (b z : Vec) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i ∈ D, Tendsto (fun n => min 1 (Y (φ n) i)) atTop (𝓝 (b i))) ∧
      ∀ i ∈ D, Tendsto (fun n => Z (φ n) i) atTop (𝓝 (z i)) := by
  let u : Vec := fun _ => 1
  let seq (n : ℕ) := (cp D (fun i => min 1 (Y n i)), cp D (Z n))
  have hc : IsCompact (Set.Icc (0:Vec) u ×ˢ Set.Icc (-u) u) := isCompact_Icc.prod isCompact_Icc
  have hseq (n : ℕ) : seq n ∈ Set.Icc (0:Vec) u ×ˢ Set.Icc (-u) u := by
    have h1 (i : ℕ) : (0:ℝ) ≤ (seq n).1 i := by
      simp only [seq,pad]
      split
      next hi => exact le_min zero_le_one ((hv n).1 i hi)
      next => exact le_rfl
    have h2 (i : ℕ) : (seq n).1 i ≤ 1 := by
      simp only [seq,pad]
      split
      next => exact min_le_left _ _
      next => norm_num
    have h3 (i : ℕ) : |(seq n).2 i| ≤ 1 := by
      simp only [seq,pad]
      split
      next hi =>
        apply le_trans _ (hv n).2.2.2.1.le
        exact single_le_sum (f:=fun j => |Z n j|) (fun _ _ => abs_nonneg _) hi
      next => simp
    exact ⟨⟨h1,h2⟩,fun i => (abs_le.mp (h3 i)).1, fun i => (abs_le.mp (h3 i)).2⟩
  obtain ⟨⟨b,z⟩,_,φ,hφ,hl⟩ := hc.tendsto_subseq hseq
  refine ⟨b,z,φ,hφ,?_,?_⟩
  · intro i hi
    simpa only [Function.comp_apply,seq,pad,ite_eq_left hi] using (tendsto_pi_nhds.mp hl.fst_nhds i)
  · intro i hi
    simpa only [Function.comp_apply,seq,pad,ite_eq_left hi] using (tendsto_pi_nhds.mp hl.snd_nhds i)


lemma quoZero {x y : ℕ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hx : Tendsto x atTop (𝓝 r)) (hp : Tendsto (fun n => y n * x n) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  have h := hp.div hx hr
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [hx.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hr)] with n hn
  exact mul_div_cancel_right₀ _ hn

lemma impossible (hb : Block D J strong) (Y Z : ℕ → Vec) (b z : Vec)
    (hv : ∀ n, Valid D strong (Y n) (Z n))
    (hy : ∀ i ∈ D, Tendsto (fun n => min 1 (Y n i)) atTop (𝓝 (b i)))
    (hz : ∀ i ∈ D, Tendsto (fun n => Z n i) atTop (𝓝 (z i)))
    (h0 : ∀ U ∈ J, Tendsto (fun n => L D U (Y n) * L D U (Z n)) atTop (𝓝 0)) : False := by
  have hn (i : ℕ) (hi : i ∈ D) : 0 ≤ b i :=
    ge_of_tendsto (hy i hi) (Eventually.of_forall fun n => le_min zero_le_one ((hv n).1 i hi))
  have hmass : mass D z = 0 := by
    have hh : Tendsto (fun n => mass D (Z n)) atTop (𝓝 (mass D z)) := tendsto_finsetSum D hz
    have he : ∀ n, mass D (Z n) = 0 := fun n => (hv n).2.2.1
    simp_rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hnorm : N D z = 1 := by
    have hh : Tendsto (fun n => N D (Z n)) atTop (𝓝 (N D z)) := by
      unfold N
      exact tendsto_finsetSum _ (fun i hi => (hz i hi).abs)
    have he : ∀ n, N D (Z n) = 1 := fun n => (hv n).2.2.2.1
    simp_rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  let J' := J.filter (fun U => L D U z ≠ 0)
  have hl (U : Finset ℕ) (hu : U ∈ J') : Tendsto (fun n => L D U (Y n)) atTop (𝓝 0) :=
    quoZero (mem_filter.mp hu).2 (Ltend _ _ hz U) (h0 U (mem_filter.mp hu).1)
  obtain ⟨p,hp,hbp,hk⟩ := liftPositive Y b hn hy hl
  have he : ∀ᶠ n in atTop, ∀ i ∈ D, 1 ≤ Y n i → 0 < p i := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hi' : 0 < b i
    · exact Eventually.of_forall (fun n _ => hbp i hi hi')
    filter_upwards [(hy i hi).eventually (gt_mem_nhds (by linarith : b i < 1))] with n hh
    intro hh'
    exact False.elim (not_lt_of_ge (le_min le_rfl hh') hh)
  obtain ⟨n,hh⟩ := he.exists
  have h3 : good D p := by
    refine ⟨hp,(hv n).2.1.trans (card_le_card ?_)⟩
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,hh i h1 h2⟩
  refine hb p z h3 hmass hnorm ?_ ?_
  · intro h i hi hne
    have ht : min 1 |z i| ≤ b i :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.min (hz i hi).abs) (hy i hi)
        (Eventually.of_forall fun k => min_le_min le_rfl ((hv k).2.2.2.2 h i hi))
    exact hbp i hi (lt_of_lt_of_le (lt_min zero_lt_one (abs_pos.mpr hne)) ht)
  · intro U hu hne
    by_contra hnz
    exact hne (hk U (mem_filter.mpr ⟨hu,hnz⟩))


def Lower (D : Finset ℕ) (J : Finset (Finset ℕ)) (strong : Bool) (c : ℝ) :=
  ∀ y z, Valid D strong y z → ∃ U ∈ J, c ≤ |L D U y * L D U z|

lemma lower (hb : Block D J strong) : ∃ c > (0:ℝ), Lower D J strong c := by
  by_contra h
  unfold Lower at h
  push Not at h
  have hh (n : ℕ) := h (1/((n:ℝ)+1)) (by positivity)
  choose Y Z hv ht using hh
  obtain ⟨b,z,φ,hφ,hy,hz⟩ := capCompact Y Z hv
  apply impossible hb (Y ∘ φ) (Z ∘ φ) b z (fun n => hv (φ n)) hy hz
  intro U hu
  rw [tendsto_iff_dist_tendsto_zero]
  have hl : Tendsto (fun n : ℕ => 1 / ((φ n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun n => dist_nonneg) ?_
  intro n
  simp only [Real.dist_eq,sub_zero,Function.comp_apply]
  exact (ht (φ n) U hu).le

lemma smallConst {α : Type} (s : Finset α) (P : α → ℝ → Prop)
    (hp : ∀ i ∈ s, ∃ c > (0:ℝ), P i c)
    (hm : ∀ i ∈ s, ∀ a b, 0 < a → a ≤ b → P i b → P i a) :
    ∃ c > (0:ℝ), ∀ i ∈ s, P i c := by
  by_cases hs : s.Nonempty
  · have hh (i : ↥s) := hp i i.property
    choose C hC hP using hh
    obtain ⟨j,_,hj⟩ := exists_min_image univ C (univ_nonempty_iff.mpr hs.to_subtype)
    exact ⟨C j,hC j,fun i hi => hm i hi _ _ (hC j) (hj ⟨i,hi⟩ (mem_univ _)) (hP ⟨i,hi⟩)⟩
  · exact ⟨1,zero_lt_one,fun i hi => False.elim (hs ⟨i,hi⟩)⟩

lemma allLower (hb : ∀ E ∈ H, Block D (H.erase E) strong) :
    ∃ c > (0:ℝ), ∀ E ∈ H, Lower D (H.erase E) strong c := by
  apply smallConst H (fun E c => Lower D (H.erase E) strong c) (fun E hE => lower (hb E hE))
  intro E _ a b _ hab hh y z hv
  obtain ⟨U,hu,hs⟩ := hh y z hv
  exact ⟨U,hu,hab.trans hs⟩


lemma anypos {p : Vec} (hp : good D p) : ∃ i ∈ D, 0 < p i := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hp.2)
  exact ⟨i,mem_filter.mp hi⟩

lemma masspos {p : Vec} (hp : good D p) : 0 < mass D p := sum_pos' hp.1 (anypos hp)

lemma scaledGood {p : Vec} (hp : good D p) (ht : 0 < t) : good D (t • p) := by
  refine ⟨fun i hi => mul_nonneg ht.le (hp.1 i hi),hp.2.trans (card_le_card ?_)⟩
  intro i hi
  obtain ⟨hd,hp'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hd,mul_pos ht hp'⟩

lemma regular (hr : Reg D H) (he : E ∈ H) : Block D (H.erase E) true := by
  intro p z hp hz hn _ hk
  have ht := masspos hp
  have hu := inv_pos.mpr ht
  have hs : mass D ((mass D p)⁻¹ • p) = 1 := by
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  have h1 := hr E he _ z (scaledGood hp hu) hs hz
  have heq : N D z = 0 := by
    apply N_zero
    apply h1
    intro U hU hne
    apply hk U hU
    exact fun hzero => hne (by rw [map_smul,hzero,smul_zero])
  linarith

lemma robust (hr : Robust D H) (he : E ∈ H) : Block D (H.erase E) false := by
  intro p z hp _ hn hs hk
  let P := D.filter (fun i => 0 < p i)
  have hh : ∃ t > (0:ℝ), ∀ i ∈ P, t * |z i| < p i := by
    apply smallConst P (fun i t => t * |z i| < p i)
    · intro i hi
      have ht := (mem_filter.mp hi).2
      refine ⟨p i / (|z i|+1),by positivity,?_⟩
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith
    · intro i _ a b _ hab h
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab (abs_nonneg _)) h
  obtain ⟨t,ht,hu⟩ := hh
  have both (i : ℕ) (hi : i ∈ P) : 0 < (p+t • z) i ∧ 0 < (p-t • z) i := by
    have h := hu i hi
    have hj : |t * z i| < p i := by rwa [abs_mul,abs_of_pos ht]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith [(abs_lt.mp hj).1,(abs_lt.mp hj).2]
  have both' (i : ℕ) (hi : i ∈ D) : 0 ≤ (p+t • z) i ∧ 0 ≤ (p-t • z) i := by
    by_cases h : 0 < p i
    · have ha := both i (mem_filter.mpr ⟨hi,h⟩)
      exact ⟨ha.1.le,ha.2.le⟩
    have ez : z i = 0 := by by_contra hz; exact h (hs rfl i hi hz)
    simpa [ez] using hp.1 i hi
  have hw : good D (p+t • z) := ⟨fun i hi => (both' i hi).1,
    hp.2.trans (card_le_card fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(both i hi).1⟩)⟩
  have hv : good D (p-t • z) := ⟨fun i hi => (both' i hi).2,
    hp.2.trans (card_le_card fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(both i hi).2⟩)⟩
  have hm : ∀ i ∈ D, (p+t • z) i = (p-t • z) i := by
    apply hr E he _ _ hw hv
    intro U hU
    rw [map_add,map_sub,map_smul,smul_eq_mul]
    by_cases h : L D U p = 0
    · rw [h]; ring
    · rw [hk U hU h]; ring
  have heq : N D z = 0 := by
    apply N_zero
    intro i hi
    have ha := hm i hi
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ha
    exact (mul_eq_zero.mp (show t * z i = 0 by linarith)).resolve_left ht.ne'
  linarith


lemma validPair {w v : Vec} (hw : input D a w) (hv : input D a v)
    {b : ℝ} (hb : 0 < b) (ha : b ≤ a) (hd : 0 < N D (w-v))
    (hh : strong = false → b ≤ N D (w-v)) :
    Valid D strong (b⁻¹ • (w+v)) ((N D (w-v))⁻¹ • (w-v)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    exact mul_nonneg (inv_pos.mpr hb).le (add_nonneg (hw.1.1 i hi) (hv.1.1 i hi))
  · apply hw.2.2.trans
    apply card_le_card
    intro i hi
    obtain ⟨hI,h⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨hI,?_⟩
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,inv_mul_eq_div,one_le_div hb]
    linarith [hv.1.1 i hI]
  · have hw' : mass D w = 1 := hw.2.1
    have hv' : mass D v = 1 := hv.2.1
    rw [map_smul,map_sub,hw',hv',sub_self,smul_zero]
  · rw [Nscale D _ (inv_pos.mpr hd).le,inv_mul_cancel₀ hd.ne']
  · intro h i hi
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,abs_mul,
      inv_mul_eq_div,abs_div,abs_of_pos hd]
    have hi' := hw.1.1 i hi
    have hi'' := hv.1.1 i hi
    refine div_le_div₀ (add_nonneg hi' hi'') ?_ hb (hh h)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma usable {w v : Vec} {b c : ℝ} (hl : Lower D (H.erase E) strong c)
    (hw : input D a w) (hv : input D a v) (he : E ∈ H) (hH : 2 ≤ H.card)
    (ha : b ≤ a) (hd : 0 < N D (w-v) → 0 < b)
    (hh : strong = false → b ≤ N D (w-v)) :
    ∃ U ∈ H.erase E, c * (N D (w-v)*b) ≤ |L D U w ^2 - L D U v ^2| := by
  let d := N D (w-v)
  by_cases ht : 0 < d
  · have hb := hd ht
    obtain ⟨U,hU,hc⟩ := hl _ _ (validPair hw hv hb ha ht hh)
    rw [map_smul,map_smul,map_add,map_sub,smul_eq_mul,smul_eq_mul] at hc
    refine ⟨U,hU, (mul_le_mul_of_nonneg_right hc (mul_pos ht hb).le).trans_eq ?_⟩
    change |b⁻¹ * _ * (d⁻¹ * _)| * (d*b) = _
    rw [← abs_of_pos (mul_pos ht hb),← abs_mul]
    congr 1
    field_simp
    <;> ring
  · have hm : d = 0 := le_antisymm (le_of_not_gt ht) (sum_nonneg (fun _ _ => abs_nonneg _))
    obtain ⟨U,hU⟩ := card_pos.mp (show 0 < (H.erase E).card by rw [card_erase_of_mem he];omega)
    exact ⟨U,hU,by rw [show N D (w-v) = 0 from hm,zero_mul,mul_zero];exact abs_nonneg _⟩


def rad (z : Vec) (i : ℕ) := |z i|
def core (D : Finset ℕ) (p z : Vec) (t : ℝ) :=
  (1 - t * N D z) • p + t • rad z

lemma pert {p z : Vec} (hp : good D p) (hm : mass D p = 1)
    (hz : mass D z = 0) (ht : 0 < t) (ht' : t * N D z ≤ 1/2)
    (ha : ∀ i ∈ D.filter (fun x => 0 < p x), a ≤ p i / 2) :
    input D a (core D p z t + t • z) ∧ input D a (core D p z t - t • z) := by
  let w := core D p z t + t • z
  let v := core D p z t - t • z
  have hl (i : ℕ) (hi : i ∈ D) : p i / 2 ≤ w i ∧ p i / 2 ≤ v i := by
    dsimp only [w,v,core,rad,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right ht' (hp.1 i hi),
      mul_le_mul_of_nonneg_left (le_abs_self (z i)) ht.le,
      mul_le_mul_of_nonneg_left (neg_le_abs (z i)) ht.le]
  have hc : mass D (core D p z t) = 1 := by
    rw [core,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hm,
      show mass D (rad z) = N D z from rfl]
    ring
  have mk (f : Vec) (hf : ∀ i ∈ D, p i/2 ≤ f i) (hmf : mass D f = 1) : input D a f := by
    refine ⟨⟨fun i hi => le_trans (div_nonneg (hp.1 i hi) (by norm_num)) (hf i hi),hp.2.trans (card_le_card ?_)⟩,
      hmf,hp.2.trans (card_le_card ?_)⟩
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h1,(half_pos h2).trans_le (hf i h1)⟩
    · intro i hi
      have h1 := (mem_filter.mp hi).1
      exact mem_filter.mpr ⟨h1,(ha i hi).trans (hf i h1)⟩
  exact ⟨mk w (fun i hi => (hl i hi).1) (by unfold w;rw [map_add,map_smul,hc,hz,smul_zero,add_zero]),
    mk v (fun i hi => (hl i hi).2) (by unfold v;rw [map_sub,map_smul,hc,hz,smul_zero,sub_zero])⟩

lemma pertDist (D : Finset ℕ) (p z : Vec) (ht : 0 < t) :
    N D ((core D p z t + t • z) - (core D p z t - t • z)) = 2*t * N D z := by
  rw [show (core D p z t + t • z) - (core D p z t - t • z) = (2*t) • z by
    ext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring]
  exact Nscale D z (by positivity)

lemma pertQuad {p z : Vec} (hk : Kill D J p z) (U : Finset ℕ) (hU : U ∈ J) (ht : 0 < t) :
    |L D U (core D p z t + t • z)^2 - L D U (core D p z t - t • z)^2| ≤
      (2*t*N D z)^2 := by
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  by_cases ha : L D U p = 0
  · rw [core,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ha,mul_zero,zero_add]
    rw [show (t * L D U (rad z) + t * L D U z)^2 - (t * L D U (rad z) - t * L D U z)^2 =
      4*t^2 * (L D U (rad z) * L D U z) by ring]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*t^2),abs_mul]
    have hn : N D (rad z) = N D z := by simp [N,rad]
    have hb := L_le D U (rad z)
    rw [hn] at hb
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hb (L_le D U z) (abs_nonneg _)
      ((abs_nonneg _).trans hb)) (by positivity : 0 ≤ 4*t^2)).trans_eq ?_
    ring
  · rw [hk U hU ha,mul_zero,add_zero,sub_zero,sub_self,abs_zero]
    exact sq_nonneg _


def unstable (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ∃ a C : ℝ, 0 < a ∧ a ≤ 1/6 ∧ 0 < C ∧ ∃ E ∈ H, ∀ ε : ℝ, 0 < ε →
    ∃ w v, input D a w ∧ input D a v ∧ 0 < N D (w-v) ∧ N D (w-v) < ε ∧
      ∀ U ∈ H.erase E, |L D U w ^2 - L D U v ^2| ≤ C * N D (w-v)^2

lemma converse (h : ¬Reg D H) : unstable D H := by
  unfold Reg at h
  push Not at h
  obtain ⟨E,he,p,z,hp,hm,hz,hk,i,hi,hne⟩ := h
  have hn := N_pos (D:=D) (z:=z) ⟨i,hi,hne⟩
  let S := D.filter (fun j => 0 < p j)
  have ha : ∃ a > (0:ℝ), ∀ i ∈ S, a ≤ p i / 2 := by
    apply smallConst S (fun i a => a ≤ p i / 2)
    · intro i hi
      exact ⟨_,half_pos (mem_filter.mp hi).2,le_rfl⟩
    · intro i _ a b _ hab hh
      exact hab.trans hh
  obtain ⟨a,ha,hb⟩ := ha
  refine ⟨min a (1/6),1,lt_min ha (by norm_num),min_le_right _ _,zero_lt_one,E,he,?_⟩
  intro ε hε
  let t := min 1 ε / (4*N D z)
  have ht : 0 < t := div_pos (lt_min zero_lt_one hε) (by positivity)
  have heq : t * N D z = min 1 ε / 4 := by unfold t; field_simp
  obtain ⟨hw,hv⟩ := pert hp hm hz ht (by linarith [min_le_left (1:ℝ) ε])
    (fun i hi => (min_le_left a (1/6)).trans (hb i hi))
  refine ⟨_,_,hw,hv,?_,?_,?_⟩
  · rw [pertDist _ _ _ ht]
    positivity
  · rw [pertDist _ _ _ ht]
    linarith [min_le_right (1:ℝ) ε]
  · intro U hU
    rw [pertDist _ _ _ ht,one_mul]
    exact pertQuad hk U hU ht

end StableCuts
end

open Finset
open StableCuts in

theorem Conjectures.TriangleLogSaving.Jx15 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let normed := fun (D : Finset ℕ) (a : ℝ) (w : ℕ → ℝ) =>
  good D w ∧ (∑ x ∈ D, w x) = 1 ∧ 3 ≤ (D.filter fun x => a ≤ w x).card
let lin := fun (D U : Finset ℕ) (z : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -z i else z i
let dist := fun (D : Finset ℕ) (w v : ℕ → ℝ) => ∑ i ∈ D, |w i - v i|
∀ n : ℕ, 3 ≤ n →
  let D := Finset.range n
  ∀ H : Finset (Finset ℕ), H ⊆ D.powerset → 2 ≤ H.card → robust D H →
    let R := ∀ E ∈ H, ∀ p z : ℕ → ℝ, good D p → (∑ i ∈ D, p i) = 1 →
      (∑ i ∈ D, z i) = 0 → (∀ U ∈ H.erase E, lin D U p ≠ 0 → lin D U z = 0) →
      ∀ i ∈ D, z i = 0
    let bound := fun (f : ℝ → ℝ → ℝ) =>
      ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ 1/6 →
        ∀ E ∈ H, ∀ w v : ℕ → ℝ, normed D a w → normed D a v →
          ∃ U ∈ H.erase E, c * f a (dist D w v) ≤ |sq D U w - sq D U v|
    bound (fun a d => d * min a d) ∧ (R → bound (fun a d => a*d)) ∧
    (¬R → ∃ a C : ℝ, 0 < a ∧ a ≤ 1/6 ∧ 0 < C ∧ ∃ E ∈ H, ∀ ε : ℝ, 0 < ε →
      ∃ w v : ℕ → ℝ, normed D a w ∧ normed D a v ∧ 0 < dist D w v ∧ dist D w v < ε ∧
        ∀ U ∈ H.erase E, |sq D U w - sq D U v| ≤ C * (dist D w v)^2)) := by
  classical
  dsimp only
  intro n _ H _ hH hr
  have hrob : Robust (range n) H := hr
  refine ⟨?_,?_,fun hn => converse (D:=range n) (H:=H) hn⟩
  · obtain ⟨c,hc,hb⟩ := allLower (fun E hE => robust hrob (E:=E) hE)
    refine ⟨c,hc,?_⟩
    intro a ha _ E hE w v hw hv
    exact usable (hb E hE) (w:=w) (v:=v) (a:=a) hw hv hE hH (min_le_left _ _)
      (fun h => lt_min ha h) (fun _ => min_le_right _ _)
  · intro h
    have hreg : Reg (range n) H := h
    obtain ⟨c,hc,hb⟩ := allLower (fun E hE => regular hreg (E:=E) hE)
    refine ⟨c,hc,?_⟩
    intro a ha _ E hE w v hw hv
    rw [mul_comm a]
    exact usable (hb E hE) (w:=w) (v:=v) (a:=a) hw hv hE hH le_rfl (fun _ => ha)
      (fun h => by contradiction)
