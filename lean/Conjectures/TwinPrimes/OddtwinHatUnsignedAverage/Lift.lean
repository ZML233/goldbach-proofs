import Conjectures.TwinPrimes.OddtwinHatUnsignedAverage.Hat
import Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare
import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell.Bridge
open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
open DswCubicOT.WeightedBox MinimalCell
namespace HatBox
open RemainderLift
noncomputable section

def clip (f : ℕ → M → ℝ) (κ : ℝ) (n : ℕ) (m : M) : ℝ :=
  if m.card ≤ ⌊1/κ⌋₊ then tr (f n) m else 0

lemma clip_eq (f : ℕ → M → ℝ) {R : ℝ} (hf : ∀ (n : ℕ) (m : M), R < (m.sum:ℝ)/n → tr (f n) m = 0)
    {κ : ℝ} {n : ℕ} (hk : 0 < κ) (hk1 : κ < 1) (hn : 0 < n)
    (m : M) (hs : m.sum = n) (hr : ∀ d ∈ m, roughCutoff κ n < d) :
    f n m = multiMark n R (clip f κ n) m := by
  have hcard : m.card ≤ ⌊1/κ⌋₊ := by
    have hsum : m.card * (roughCutoff κ n + 1) ≤ m.sum := by
      clear hs
      induction m using Multiset.induction_on with
      | empty => simp
      | cons x m ih =>
        rw [Multiset.card_cons, Nat.succ_mul, Multiset.sum_cons, add_comm x]
        exact Nat.add_le_add (ih (fun d h => hr d (Multiset.mem_cons_of_mem h))) (hr x (Multiset.mem_cons_self _ _))
    rw [hs] at hsum
    have hR : (m.card:ℝ)*((roughCutoff κ n:ℝ)+1) ≤ n := by exact_mod_cast hsum
    have hlt : κ*(n:ℝ) < (roughCutoff κ n:ℝ)+1 := by
      rw [roughCutoff_eq_floor hk1 hn]
      exact Nat.lt_floor_add_one _
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hk]
    have hm := (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg m.card)).trans hR
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    nlinarith
  let d := fun x : ↥(partLabels m) => x.1.1
  let U := (Finset.univ : Finset ↥(partLabels m))
  have hs' : U.val.map d = m := OddtwinHalfOddPeelingProof.mLabels_map_fst m
  have heq := tr_as d U (tr (f n))
  rw [hs',RemainderLift.inv] at heq
  unfold multiMark
  rw [heq]
  have huniv : U.powerset = Finset.univ := by
    ext S
    exact iff_of_true (Finset.mem_powerset.mpr (Finset.subset_univ S)) (Finset.mem_univ S)
  rw [huniv]
  refine Finset.sum_congr rfl fun S _ => ?_
  let t := S.val.map d
  have ht : t ≤ m := by
    have hle : t ≤ U.val.map d := Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
    exact hle.trans_eq hs'
  have htn : t.sum ≤ n := by
    obtain ⟨z,hz⟩ := Multiset.le_iff_exists_add.mp ht
    rw [hz,Multiset.sum_add] at hs
    omega
  have hm : (t.sum:ℝ)/n = mass (partWeight n m) S := by
    change ((∑ x ∈ S, d x : ℕ):ℝ)/n = _
    rw [Nat.cast_sum, Finset.sum_div]
    rfl
  change (-1:ℝ)^S.card * tr (f n) t = if mass (partWeight n m) S ≤ R then
    (-1:ℝ)^S.card * clip f κ n t else 0
  split
  next h =>
    rw [clip, if_pos ((Multiset.card_le_card ht).trans hcard)]
  next h =>
    rw [hf n t (by rw [hm]; exact lt_of_not_ge h), mul_zero]
private theorem vanishesUniformly_add {F : Type*} [Field F] [Fintype F]
    {T₁ T₂ : ℝ → ℕ → Fˣ → F[X] → ℝ}
    (h₁ : VanishesUniformly T₁) (h₂ : VanishesUniformly T₂) :
    VanishesUniformly (fun κ n slope h => T₁ κ n slope h + T₂ κ n slope h) := by
  intro ε hε
  obtain ⟨κ₁, hκ₁, H₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨κ₂, hκ₂, H₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H₁ κ hκ0 (hκle.trans (min_le_left _ _)),
    H₂ κ hκ0 (hκle.trans (min_le_right _ _))] with n hn₁ hn₂ slope h hh
  exact (abs_add_le _ _).trans (by linarith [hn₁ slope h hh, hn₂ slope h hh])

lemma vanishSum {ι : Type} {F : Type} [Field F] [Fintype F]
    (T : ι → ℝ → ℕ → Fˣ → F[X] → ℝ) (hT : ∀ i, VanishesUniformly (T i)) (s : Finset ι) :
    VanishesUniformly (fun κ n slope h => ∑ i ∈ s, T i κ n slope h) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨1, one_pos, fun κ _ _ => ?_⟩
    filter_upwards with n slope h hh
    simpa using hε.le
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact vanishesUniformly_add (hT i) ih

lemma vanishBundle {F : Type} [Field F] [Fintype F] (hq3 : 3 ≤ Fintype.card F)
    {R C : ℝ} (hR : 0 ≤ R) (hR' : R < 1/2) (hC : 0 ≤ C)
    (f g : ℕ → M → ℝ)
    (hf : ∀ (n : ℕ) (m : M), R < (m.sum:ℝ)/n → tr (f n) m = 0)
    (hb : ∀ (n : ℕ) (m : M), |tr (f n) m| ≤ 8^m.card)
    (hg : ∀ (n : ℕ) (m : M), |g n m| ≤ C * 2^m.card) :
    VanishesUniformly (F := F) (fun κ n s h =>
      empRaw κ n s h (f n) (g n) - modelMeasure κ n (f n) * modelMeasure κ n (g n)) := by
  have hv := vanishes_weighted (F := F) hq3 (c := R)
    (B := 1) (C₁ := 0) (C₂ := C) hR hR' zero_le_one le_rfl hC
    (clip f) (fun κ n m => by
      rw [one_mul,clip]
      split
      next h => exact (hb n m).trans (pow_le_pow_right₀ (by norm_num) h)
      next => rw [abs_zero]; positivity)
    (fun κ n m => by rw [one_mul,clip]; split; exact hb n m; rw [abs_zero]; positivity)
    g (fun n _ m _ _ => by rw [zero_add]; exact hg n m)
  intro ε hε
  obtain ⟨k,hk,H⟩ := hv ε hε
  refine ⟨min k (1/2), by positivity, fun κ hk0 hle => ?_⟩
  have hk1 : κ < 1 := lt_of_le_of_lt (hle.trans (min_le_right _ _)) (by norm_num)
  filter_upwards [H κ hk0 (hle.trans (min_le_left _ _)), eventually_ge_atTop (1:ℕ)] with n hn hn1 s h hh
  rw [raw_bridge]
  have he : directedRoughDiscrepancy F κ n s h (f n) (g n) =
      directedRoughDiscrepancy F κ n s h (multiMark n R (clip f κ n)) (g n) :=
    directedRoughDiscrepancy_congr_left F fun _ m hs hr => clip_eq f hf hk0 hk1 hn1 m hs hr
  specialize hn s h hh
  rw [← he] at hn
  exact hn

end
end HatBox
