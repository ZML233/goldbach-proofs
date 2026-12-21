import Mathlib
import Conjectures.TwinPrimes.OddtwinLowWeightedParityModel
import Conjectures.TwinPrimes.OddtwinLowSquareCoefficient
import Conjectures.Goldbach.DswLeastPrimeSignedBand
import Conjectures.TwinPrimes.OddtwinLowFourModel
import Conjectures.TwinPrimes.OddtwinLowEmptyPair
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Uniform
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Labels
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Cell

section
open OddCarrier OddGoldbach Polynomial Finset Filter DswLeastPrime DswCartierPellet
open scoped Classical
noncomputable section
namespace RemainderLift
open DswLeastPrime.Weighted
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

lemma size_bound (κ : ℝ) (hk : 0 < κ) (n : ℕ) (hn : 1 ≤ n)
    (m : Multiset ℕ) (hm : m.sum = n) (hr : ∀ j ∈ m, ⌊κ*(n:ℝ)⌋₊ < j) :
    m.card ≤ ⌊1/κ⌋₊ := by
  let y := ⌊κ*(n:ℝ)⌋₊
  apply le_trans _ (floor_div_le_Q hk hn)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < y+1)).mpr
  rw [← hm]
  clear hm
  change ∀ j ∈ m, y < j at hr
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons j m ih =>
    have hj := hr j (by simp)
    have h := ih (fun i hi => hr i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.card_cons,Multiset.sum_cons,add_mul,one_mul]
    omega

def raw (a : 𝓚) (h : Poly) (n y : ℕ) (f g : Multiset ℕ → ℝ) :=
  ∑ F ∈ monics n, if dswRough y (F * dswG a h F)
    then f (degType F) * g (degType (dswG a h F)) else 0

lemma empirical (κ : ℝ) (n : ℕ) (s : 𝓚ˣ) (h : Poly)
    (ht : h - C (1-(s:𝓚))*X^n ∈ vectors n) (f g : Multiset ℕ → ℝ) :
    emp κ n s h f g = (n:ℝ)^2 / ((𝓺:ℝ)^n * series h) *
      raw (s:𝓚) h n (y κ n) f g := by
  unfold emp raw
  congr 1
  rw [← dswM_eq_monics,dswM,sum_image (by
    intro x _ z _ e
    exact add_left_cancel e)]
  change _ = ∑ x ∈ univ.image (vec n), _
  rw [sum_image (show Function.Injective (vec (baseChar:=baseChar) n)
    from EmptyPair.vec_inj n).injOn]
  apply sum_congr rfl
  intro x _
  let A := X^n + vec n x
  let B := dswG (s:𝓚) h A
  have hv : vec n x ∈ vectors n := by
    rw [← dswV_eq_vectors]
    exact mem_image_of_mem (vec n) (mem_univ x)
  have ha : monicAt n A := monicAt_add (monicAt_x n) (mem_vectors.mp hv)
  have hb : monicAt n B := mem_monics.mp (G_mem_monics ht (mem_monics.mpr ha))
  have iffR : (B.Monic ∧ B.natDegree = n ∧ Squarefree (A*B) ∧
      (∀ j ∈ degType A, y κ n < j) ∧ (∀ j ∈ degType B, y κ n < j)) ↔
        dswRough (y κ n) (A*B) :=
    ⟨fun t => (EmptyPair.clean_pair ha.1.ne_zero hb.1.ne_zero _).mp t.2.2,
     fun t => ⟨hb.1,hb.2,(EmptyPair.clean_pair ha.1.ne_zero hb.1.ne_zero _).mpr t⟩⟩
  dsimp only
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  exact propext iffR

def plain (b : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) (i : ℕ) :=
  DswLeastPrime.targetRealSum (251/1000) (lo n i) (hi n) y n a h (four b n)
def shaped (b c κ : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) :=
  Weighted.targetRealSum (fun D => comp c κ n (degType D))
    (251/1000) (24/1000) (184/1000) y n a h (four b n)

set_option maxHeartbeats 1200000 in
lemma decompose (b c κ : ℝ) (hc : 0 < c) (hk : 0 < κ) {n : ℕ} (hn : 0 < n)
    (a : 𝓚) (ha : a ≠ 0) (h : Poly) (ht : h - C (1-a)*X^n ∈ vectors n) :
    let z := ⌊κ*(n:ℝ)⌋₊
    raw a h n z (four b n) (L c n) + raw a h n z (four b n) (signed c n) =
    (∑ i ∈ range n, plain b z n a h i) / n - c * plain b z n a h 0 +
      (1+c)*scale κ * shaped b c κ z n a h := by
  intro z
  unfold raw plain shaped DswLeastPrime.targetRealSum Weighted.targetRealSum
  rw [sum_comm (s:=range n),sum_div,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun F hF => ?_
  let G := dswG a h F
  have hg := G_mem_monics ht hF
  dsimp only
  by_cases hr : dswRough z (F * dswG a h F)
  · by_cases hf : four b n (degType F) = 0
    · simp [hf]
    have he := smallprime b n hn (degType F)
      ((degType_sum (mem_monics.mp hF).1).trans (mem_monics.mp hF).2) hf
    simp only [hr,he,true_and,ite_true]
    obtain ⟨hsq,rough⟩ := (dswRough_iff z (F*G)).mp hr
    obtain ⟨_,hcop,_,_,hs⟩ := coprime_of_squarefree_mul_affine ha hsq
    have hg' := (rough_mul.mp rough).2
    have hsum := (degType_sum (mem_monics.mp hg).1).trans (mem_monics.mp hg).2
    have hsz := size_bound κ hk n hn (degType G) hsum
      ((EmptyPair.clean (mem_monics.mp hg).1.ne_zero z).mpr hg')
    have ha' := line_eq hn hg hs hg' hcop c
    have hb' := liftMark hn (by norm_num : (184/1000:ℝ) < 1/2) hg hs hg' hcop
      (comp c κ n) (comp_supp c κ n)
    rw [← mul_add,line_split c κ hc n (degType G) hsum.le hsz,mul_add ((-1:ℝ)^_),
      mul_left_comm ((-1:ℝ)^_) ((1+c)*scale κ),ha',hb']
    simp only [muw,← mul_sum]
    ring
  · simp [hr]

def vol (n z : ℕ) (h : Poly) := (𝓺:ℝ)^n * ((z:ℝ)+1)^2 * OddGoldbach.avoid z h / (n:ℝ)^2

lemma volume {n z : ℕ} (hn : 0 < n) (hz : 1 ≤ z) (h : Poly) (hh : h ≠ 0) :
    0 ≤ (n:ℝ)^2 / ((𝓺:ℝ)^n * series h) ∧
    ((n:ℝ)^2 / ((𝓺:ℝ)^n * series h)) * vol n z h ≤ 2 := by
  have htail : 5/8 * singular z h ≤ series h := by
    change _ ≤ EmptyPair.series h
    rw [EmptyPair.series_eq h hh (singular_tendsto hh)]
    exact above_cutoff hh hz
  have he := euler_upper z
  have he0 := euler_pos z
  have hs := singular_pos z h
  have hq := order_pos_real (baseChar:=baseChar)
  have hc : 0 < series h := by linarith
  refine ⟨by positivity,?_⟩
  unfold vol
  rw [avoid_eq]
  have hh' : (((z:ℝ)+1) * euler z)^2 ≤ 1 := by
    have h1 : ((z:ℝ)+1)*euler z ≤ 1 := by
      rw [mul_comm]
      exact he
    nlinarith [show 0 ≤ ((z:ℝ)+1)*euler z by positivity]
  have aux := mul_le_mul_of_nonneg_left hh' hs.le
  rw [mul_pow] at aux
  field_simp
  nlinarith

set_option maxHeartbeats 1500000 in
theorem direct (c : ℝ) (hc : 0 < c) (b : ℝ) (hb : 238/1000 ≤ b) (_hb' : b < 1/4)
    (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        |emp κ n s h (four b n) (L c n) + emp κ n s h (four b n) (signed c n)| ≤ ε := by
  let δ := ε/(4*(1+c))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk,ht⟩ := main_real_odd_carrier_uniform (baseChar:=baseChar)
    (251/1000) (24/1000) (24/100) δ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hδ
  obtain ⟨k',hk',ht'⟩ := main_weighted (baseChar:=baseChar)
    (251/1000) (24/1000) (184/1000) δ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ
  refine ⟨min (min (k/2) (k'/2)) (1/2),by positivity,?_⟩
  intro κ hκ hκ'
  rw [le_min_iff,le_min_iff] at hκ'
  obtain ⟨N,hN⟩ := ht κ hκ (by linarith [hκ'.1.1])
  obtain ⟨M,hM⟩ := ht' κ hκ (by linarith [hκ'.1.2])
  obtain ⟨A,hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop A] with n hn hm hna
  intro s h hgood
  obtain ⟨hh,htop⟩ := hgood
  have hd : h - C (1-(s:𝓚))*X^n ∈ vectors n :=
    mem_vectors.mpr (mem_degreeLT.mp htop)
  let z := ⌊κ*(n:ℝ)⌋₊
  have hz : 1 ≤ z := by
    apply Nat.le_floor
    have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hna)
    rw [div_lt_iff₀ hκ] at u
    rw [Nat.cast_one,mul_comm]
    exact u.le
  have hsmall : 2*z ≤ n := by
    have hv : (z:ℝ) ≤ κ*n := Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hκ'.2 (Nat.cast_nonneg (α:=ℝ) n)
    exact_mod_cast (show (2:ℝ)*z ≤ n by linarith)
  have hy : y κ n = z := min_eq_left (show z ≤ n-1 by omega)
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  have hv (i : ℕ) : |plain b z n (s:𝓚) h i| ≤ δ * vol n z h :=
    (hN n hn (lo n i) (hi n) (lo_ge n i hn0) (hi_le n hn0) s s.ne_zero h hh hd
      (four b n) (four_le b n)).trans_eq (by unfold vol; ring)
  have hcut (j : ℕ) (m : Multiset ℕ) (hj : (j:ℝ) < 238/1000 * n) :
      four b n (j ::ₘ m) = 0 := by
    apply if_neg
    intro t
    exact (not_le_of_gt hj) ((mul_le_mul_of_nonneg_right hb hp.le).trans (t.2 j (by simp)))
  have hcut' (D : Poly) : |comp c κ n (degType D)| ≤
      (8:ℝ)^(UniqueFactorizationMonoid.normalizedFactors D).card / scale κ := by
    simpa only [degType,Multiset.card_map] using (comp_bound hc κ n (degType D)).2
  have hw : |shaped b c κ z n (s:𝓚) h| ≤ δ/scale κ * vol n z h :=
    (hM n hm s s.ne_zero h hh hd (four b n) (four_le b n) hcut
      (fun D => comp c κ n (degType D)) (fun D => (comp_bound hc κ n (degType D)).1)
      hcut').trans_eq (by unfold vol; ring)
  have hsum : |(∑ i ∈ range n, plain b z n (s:𝓚) h i) / n| ≤ δ * vol n z h := by
    rw [abs_div,Nat.abs_cast,div_le_iff₀ hp]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hv i).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  have sk := scale_pos κ
  have hs := volume hn0 hz h hh
  rw [empirical κ n s h hd,empirical κ n s h hd,hy,← mul_add,
    decompose b c κ hc hκ hn0 (s:𝓚) s.ne_zero h hd,abs_mul,abs_of_nonneg hs.1]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add hsum (show |c * plain b z n (s:𝓚) h 0| ≤ c*(δ*vol n z h) by
        rw [abs_mul,abs_of_pos hc]; exact mul_le_mul_of_nonneg_left (hv 0) hc.le)))
      (show |(1+c)*scale κ * shaped b c κ z n (s:𝓚) h| ≤ (1+c)*scale κ *
        (δ/scale κ * vol n z h) by
        rw [abs_mul,abs_of_pos (by positivity : 0 < (1+c)*scale κ)]
        exact mul_le_mul_of_nonneg_left hw (by positivity)))) hs.1) ?_
  have ht' := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ ε/2 by positivity)
  rw [div_mul_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] at ht'
  refine le_trans (le_of_eq ?_) ht'
  unfold δ
  field_simp
  ring
end RemainderLift
end
end

section
section
open OddCarrier OddGoldbach DswCartierPellet DswLeastPrime Polynomial Finset Filter
open scoped Classical
noncomputable section
namespace RemainderLift
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

theorem vec_inj (n : ℕ) : Function.Injective (vec (baseChar:=baseChar) n) := by
  have hc (x : Fin n → 𝓚) (i : Fin n) : (vec n x).coeff i.val = x i := by
    rw [vec, finsetSum_coeff, sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [hne]
    · simp
  intro x z hx
  funext i
  exact (hc x i).symm.trans ((congrArg (fun p : Poly => p.coeff i.val) hx).trans (hc z i))

theorem vector_sum (n : ℕ) (w : Poly → ℝ) :
    (∑ x : Fin n → 𝓚, w (X^n + vec n x)) = ∑ A ∈ monics n, w A := by
  rw [← dswM_eq_monics,dswM]
  have inj : Function.Injective (fun x : Poly => X^n + x) :=
    fun _ _ h => add_left_cancel h
  rw [sum_image inj.injOn]
  change _ = ∑ x ∈ univ.image (vec n), w (X^n + x)
  rw [sum_image (vec_inj n).injOn]

def eval (κ : ℝ) (n : ℕ) (f g : Multiset ℕ → ℝ) (A B : Poly) :=
  if B.Monic ∧ B.natDegree=n ∧ Squarefree (A*B) ∧
      (∀ j ∈ degType A, y κ n < j) ∧ (∀ j ∈ degType B, y κ n < j)
  then f (degType A) * g (degType B) else 0

lemma emp_poly (κ : ℝ) (n : ℕ) (s : 𝓚ˣ) (h : Poly) (f g : Multiset ℕ → ℝ) :
    emp κ n s h f g = (n:ℝ)^2 / ((𝓺:ℝ)^n * series h) *
      ∑ A ∈ monics n, eval κ n f g A (dswG (s:𝓚) h A) := by
  rw [← vector_sum]
  all_goals rfl

def rev (s : 𝓚ˣ) (h : Poly) := C (-(↑(s⁻¹):𝓚)) * h

lemma rev_good {n : ℕ} (s : 𝓚ˣ) (h : Poly)
    (hh : h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n) :
    rev s h ≠ 0 ∧ rev s h - C (1-(↑(s⁻¹):𝓚))*X^n ∈ degreeLT 𝓚 n := by
  have hi : C (↑(s⁻¹):𝓚) * C (s:𝓚) = (1 : Poly) := by rw [← C_mul]; simp
  refine ⟨mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (s⁻¹).ne_zero)) hh.1,?_⟩
  have e : rev s h - C (1-(↑(s⁻¹):𝓚))*X^n =
      C (-(↑(s⁻¹):𝓚)) * (h - C (1-(s:𝓚))*X^n) := by
    unfold rev
    simp only [map_neg,map_sub,map_one]
    linear_combination X^n * hi
  rw [e]
  exact mem_degreeLT.mpr (mem_vectors.mp
    (scale_mem_vectors _ (mem_vectors.mpr (mem_degreeLT.mp hh.2))))

lemma series_rev (s : 𝓚ˣ) (h : Poly) : series (rev s h) = series h := by
  have e (P : Poly) : P ∣ rev s h ↔ P ∣ h := by
    constructor
    · intro hh
      have h' := dvd_mul_of_dvd_right hh (C (-(s:𝓚)))
      unfold rev at h'
      rw [← mul_assoc, ← C_mul,neg_mul_neg] at h'
      simpa using h'
    · exact fun hh => dvd_mul_of_dvd_right hh _
  unfold series
  simp_rw [e]

lemma swap (κ : ℝ) (n : ℕ) (s : 𝓚ˣ) (h : Poly) (f g : Multiset ℕ → ℝ)
    (hh : h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n) :
    emp κ n s h g f = emp κ n s⁻¹ (rev s h) f g := by
  rw [emp_poly,emp_poly,series_rev]
  congr 1
  have hm := mem_vectors.mpr (mem_degreeLT.mp hh.2)
  have hm' := mem_vectors.mpr (mem_degreeLT.mp (rev_good s h hh).2)
  have rt (A : Poly) : dswG (↑(s⁻¹):𝓚) (rev s h) (dswG (s:𝓚) h A) = A := by
    have hi : C (↑(s⁻¹):𝓚) * C (s:𝓚) = (1 : Poly) := by rw [← C_mul]; simp
    unfold dswG rev
    rw [map_neg]
    linear_combination A * hi
  refine sum_bij (fun A _ => dswG (s:𝓚) h A) (fun _ hA => G_mem_monics hm hA)
    (fun _ _ _ _ he => G_inj s.ne_zero h he) ?_ ?_
  · intro B hB
    refine ⟨_,G_mem_monics hm' hB,?_⟩
    have hi : C (s:𝓚) * C (↑(s⁻¹):𝓚) = (1 : Poly) := by rw [← C_mul]; simp
    unfold dswG rev
    rw [map_neg]
    linear_combination (B-h) * hi
  · intro A hA
    obtain ⟨ham,had⟩ := mem_monics.mp hA
    obtain ⟨hbm,hbd⟩ := mem_monics.mp (G_mem_monics hm hA)
    rw [rt]
    simp only [eval,ham,had,hbm,hbd,true_and,mul_comm (dswG (s:𝓚) h A) A,
      and_comm, mul_comm (g (degType A))]

theorem both (c : ℝ) (hc : 0 < c) (b : ℝ) (hb : 238/1000 ≤ b) (hb' : b < 1/4)
    (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
      h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
      |emp κ n s h (four b n) (L c n) + emp κ n s h (four b n) (signed c n)| ≤ ε ∧
      |emp κ n s h (L c n) (four b n) + emp κ n s h (signed c n) (four b n)| ≤ ε := by
  obtain ⟨k,hk,hk'⟩ := direct (baseChar:=baseChar) c hc b hb hb' ε he
  refine ⟨k,hk,?_⟩
  intro κ hκ hκ'
  filter_upwards [hk' κ hκ hκ'] with n hn
  intro s h hh
  refine ⟨hn s h hh,?_⟩
  rw [swap κ n s h (four b n) (L c n) hh,swap κ n s h (four b n) (signed c n) hh]
  exact hn s⁻¹ (rev s h) (rev_good s h hh)
end RemainderLift
end
end


set_option maxHeartbeats 3000000 in
theorem Conjectures.TwinPrimes.OddtwinLowSquareRemainder : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    ∀ b : ℝ, 238/1000 ≤ b → b < 1/4 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let four := fun (n : ℕ) (m : Multiset ℕ) =>
      if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
    let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
    let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
    let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
        then wt n m x * (alt n m (V.erase x))^2 else 0
    let pos := fun (n : ℕ) (m : Multiset ℕ) => W n m Finset.univ
    let signed := fun (n : ℕ) (m : Multiset ℕ) => (-1:ℝ)^m.card * pos n m
    vanish (fun κ n s h => D κ n s h (four n) (L n) + D κ n s h (four n) (signed n))) := by
  classical
  intro F _ _ h2 c hc b hb hb' q sing enc good labels wt Z Zc y typ emp vanish model dir D L four g alt W pos signed ε he
  have hp : 3 ≤ ringChar F := by
    have h := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have he := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at he
      simpa using he
    omega
  let _ : OddCarrier.Data (ringChar F) := DswLeastPrime.mkOddData3 F _ hp
  have he4 : 0 < ε/4 := by positivity
  obtain ⟨k,hk,hK⟩ := RemainderLift.both (baseChar:=ringChar F) c hc b hb hb' (ε/4) he4
  obtain ⟨d,hd,hD⟩ := RemainderModel.small c hc b hb hb' (ε/4) he4
  refine ⟨min k d,lt_min hk hd,?_⟩
  intro κ hκ hκ'
  filter_upwards [hK κ hκ (hκ'.trans (min_le_left _ _)),
    hD κ hκ (hκ'.trans (min_le_right _ _))] with n hn hm
  intro s h hgood
  have hlow : L n = RemainderModel.low c n := RemainderModel.onSet_eq c n
  have hrow : |emp κ n s h (four n) (L n) + emp κ n s h (four n) (signed n)| ≤ ε/4 ∧
      |emp κ n s h (L n) (four n) + emp κ n s h (signed n) (four n)| ≤ ε/4 :=
    by rw [hlow]; exact hn s h hgood
  have hmodel : |model κ n (four n) * model κ n (L n)| ≤ ε/4 ∧
      |model κ n (four n) * model κ n (signed n)| ≤ ε/4 := hm
  obtain ⟨h1,h2'⟩ := abs_le.mp hrow.1
  obtain ⟨h3,h4⟩ := abs_le.mp hrow.2
  obtain ⟨h5,h6⟩ := abs_le.mp hmodel.1
  obtain ⟨h7,h8⟩ := abs_le.mp hmodel.2
  dsimp only [D,dir]
  exact abs_le.mpr ⟨by linarith only [h1,h3,h6,h8,he],by linarith only [h2',h4,h5,h7,he]⟩
end

